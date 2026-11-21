#!/usr/bin/env python3
"""Умный холодильник — интерактивная консольная программа.

Запускается один раз и работает, пока не введёшь `exit`. Время может течь
само (команда `auto`), уведомления прилетают прямо в консоль.
Состояние сохраняется в ~/.smartfridge.json и подхватывается при следующем запуске.

    python3 smart_fridge.py            # продолжить с сохранённого состояния
    python3 smart_fridge.py --fresh    # начать с нового холодильника
"""
from __future__ import annotations

import argparse
import cmd
import difflib
import json
import os
import random
import re
import shlex
import sys
import threading
import uuid
from dataclasses import asdict, dataclass, field
from datetime import datetime, timedelta
from pathlib import Path

try:
    import readline
except ImportError:  # например, Windows без pyreadline
    readline = None

# ───────────────────────────── данные ─────────────────────────────

STATE_VERSION = 1
TS_FMT = "%Y-%m-%d %H:%M:%S"
AMBIENT_TEMP = 22.0      # температура в комнате (для открытой двери)
MIN_STOCK_KG = 0.3       # меньше этого — продукт считается закончившимся
DELIVERY_QTY = 1.0       # сколько кг каждой позиции привозит доставка
COURIER_SECONDS = 10.0   # через сколько реальных секунд курьер привозит заказ
SPOIL_TOLERANCE_C = 1.0  # до такого перегрева продукты портятся как обычно
SPOIL_DOUBLE_C = 5.0     # каждые +5 °C сверх допуска порча ускоряется вдвое
SPOIL_MAX_RATE = 8.0
SEAL_LEAK_C = 3.0        # на сколько градусов зона теплее при повреждённом уплотнителе

ZONE_PROFILES = {
    "meat":      {"name": "Мясная зона",   "temp": -1.0, "humidity": 85.0, "categories": ["meat", "fish"]},
    "vegetable": {"name": "Овощная зона",  "temp": 4.0,  "humidity": 90.0, "categories": ["vegetable", "fruit"]},
    "dairy":     {"name": "Молочная зона", "temp": 3.0,  "humidity": 70.0, "categories": ["dairy", "egg"]},
    "general":   {"name": "Общая зона",    "temp": 4.0,  "humidity": 75.0, "categories": []},
}
CATEGORY_ZONE = {c: zid for zid, p in ZONE_PROFILES.items() for c in p["categories"]}
# идеальная температура по категории; зона подстраивается под самый «требовательный» продукт
CATEGORY_TEMP = {"meat": -1.0, "fish": -1.0, "vegetable": 4.0, "fruit": 4.0,
                 "dairy": 3.0, "egg": 3.0, "drink": 6.0, "other": 4.0}

PRODUCTS_DB = {
    "Курица охлаждённая": ("meat", 5),
    "Говяжий фарш": ("meat", 2),
    "Лосось филе": ("fish", 3),
    "Колбаса варёная": ("meat", 14),
    "Помидоры": ("vegetable", 7),
    "Огурцы": ("vegetable", 7),
    "Яблоки": ("fruit", 21),
    "Салат листовой": ("vegetable", 4),
    "Молоко": ("dairy", 5),
    "Кефир": ("dairy", 7),
    "Сыр твёрдый": ("dairy", 30),
    "Сметана": ("dairy", 7),
    "Яйца куриные": ("egg", 25),
    "Сок апельсиновый": ("drink", 10),
    "Соус томатный": ("other", 90),
}

RECIPES_DB = [
    {"name": "Салат «Цезарь»", "ingredients": ["Курица охлаждённая", "Салат листовой", "Сыр твёрдый", "Яйца куриные"]},
    {"name": "Овощной салат", "ingredients": ["Помидоры", "Огурцы", "Сметана"]},
    {"name": "Окрошка на кефире", "ingredients": ["Кефир", "Огурцы", "Яйца куриные", "Колбаса варёная"]},
    {"name": "Яичница с помидорами", "ingredients": ["Яйца куриные", "Помидоры"]},
    {"name": "Запечённый лосось", "ingredients": ["Лосось филе"]},
    {"name": "Котлеты домашние", "ingredients": ["Говяжий фарш", "Яйца куриные"]},
    {"name": "Курица со сметаной", "ingredients": ["Курица охлаждённая", "Сметана"]},
]

DELIVERY_SERVICES = ["Яндекс.Лавка", "Самокат", "ВкусВилл"]

# ───────────────────────────── вывод ─────────────────────────────

def _detect_color(mode: str = "auto") -> bool:
    if mode == "never":
        return False
    if mode == "always":
        return True
    if "NO_COLOR" in os.environ:
        return False
    if os.environ.get("FORCE_COLOR") or os.environ.get("PYCHARM_HOSTED"):   # консоль PyCharm не tty, но ANSI понимает
        return True
    return sys.stdout.isatty() and os.environ.get("TERM") != "dumb"


USE_COLOR = _detect_color()
_COLORS = {"bold": "1", "dim": "2", "blink": "5",
           "red": "31", "green": "32", "yellow": "33", "blue": "34", "magenta": "35", "cyan": "36",
           "grey": "90", "white": "97", "bg_red": "41"}
ZONE_COLORS = {"meat": "red", "vegetable": "green", "dairy": "blue", "general": "magenta"}


def paint(text, style: str = "") -> str:
    """style — стили через пробел: 'bold red', 'bold white bg_red'."""
    if not USE_COLOR or not style:
        return str(text)
    codes = ";".join(_COLORS[s] for s in style.split())
    return f"\033[{codes}m{text}\033[0m"


def spoil_rate(zone) -> float:
    """Во сколько раз быстрее обычного портятся продукты в зоне из-за перегрева."""
    excess = zone.temp - zone.target_temp - SPOIL_TOLERANCE_C
    return 1.0 if excess <= 0 else min(SPOIL_MAX_RATE, 2 ** (excess / SPOIL_DOUBLE_C))


def temp_style(temp: float, target: float) -> str:
    dev = abs(temp - target)
    return "green" if dev <= 1.0 else "yellow" if dev <= 2.0 else "bold red"


class FridgeError(Exception):
    """Ожидаемая ошибка (неверный ввод, пустой холодильник и т.п.)."""


# ───────────────────────────── модель ─────────────────────────────

@dataclass
class Product:
    name: str
    category: str
    quantity: float
    added_at: datetime
    expires_at: datetime
    zone: str
    identified: bool = True
    id: str = field(default_factory=lambda: uuid.uuid4().hex[:8])

    def days_left(self, now: datetime) -> float:
        return (self.expires_at - now).total_seconds() / 86400.0

    def status(self, now: datetime, threshold_days: float) -> str:
        left = self.days_left(now)
        if left < 0:
            return "expired"
        if left <= threshold_days:
            return "expiring"
        return "ok"

    def to_dict(self) -> dict:
        d = asdict(self)
        d["added_at"] = self.added_at.isoformat(timespec="seconds")
        d["expires_at"] = self.expires_at.isoformat(timespec="seconds")
        return d

    @classmethod
    def from_dict(cls, d: dict) -> "Product":
        d = dict(d)
        d["added_at"] = datetime.fromisoformat(d["added_at"])
        d["expires_at"] = datetime.fromisoformat(d["expires_at"])
        return cls(**d)


class Notifier:
    COLORS = {"INFO": "bold cyan", "WARN": "bold yellow", "CRITICAL": "bold white bg_red"}
    MSG = {"INFO": "", "WARN": "yellow", "CRITICAL": "bold red"}
    MAX_LOG = 200

    def __init__(self, clock):
        self.clock = clock          # время холодильника, а не реальное
        self.log: list[list[str]] = []

    def push(self, message: str, kind: str = "INFO") -> None:
        kind = kind.upper()
        self.log.append([self.clock().strftime(TS_FMT), kind, message])
        del self.log[:-self.MAX_LOG]
        tag = paint(f" {kind} ", self.COLORS.get(kind, "bold cyan"))
        print(f"{tag} {paint(message, self.MSG.get(kind, ''))}")

    def critical(self, message: str) -> None:
        self.push(message, "CRITICAL")
        print(paint(">>> Световой индикатор: МИГАЕТ КРАСНЫМ | Звуковой сигнал: БИП-БИП-БИП", "bold red blink"))


class ComputerVisionService:
    def __init__(self, failure_rate: float = 0.15):
        self.failure_rate = failure_rate

    def recognize(self, force_fail: bool = False):
        if force_fail or random.random() < self.failure_rate:
            return None, 0.0
        return random.choice(list(PRODUCTS_DB)), round(random.uniform(0.2, 2.0), 1)


class ClimateZone:
    def __init__(self, zone_id: str, temp=None, humidity=None, target_temp=None):
        profile = ZONE_PROFILES[zone_id]
        self.zone_id = zone_id
        self.name = profile["name"]
        self.default_temp = profile["temp"]
        self.target_temp = self.default_temp if target_temp is None else target_temp
        self.target_humidity = profile["humidity"]
        self.temp = self.target_temp + random.uniform(-0.5, 0.5) if temp is None else temp
        self.humidity = self.target_humidity + random.uniform(-3, 3) if humidity is None else humidity

    def to_dict(self) -> dict:
        return {"temp": round(self.temp, 2), "humidity": round(self.humidity, 2),
                "target_temp": self.target_temp}

    def adapt(self, products: list[Product], notifier: Notifier) -> None:
        if products:
            new_target = min(CATEGORY_TEMP.get(p.category, self.default_temp) for p in products)
        else:
            new_target = self.default_temp
        if abs(new_target - self.target_temp) > 0.01:
            self.target_temp = new_target
            notifier.push(f"Климат-контроль: зона «{self.name}» — новая целевая температура {new_target:+.1f} °C")

    def stabilize(self, door_open: bool = False, offset: float = 0.0) -> None:
        """offset — на сколько градусов зона «не дотягивает» до цели (дефекты уплотнителя/компрессора)."""
        goal = AMBIENT_TEMP if door_open else self.target_temp + offset
        self.temp += (goal - self.temp) * 0.3 + random.uniform(-0.15, 0.15)
        self.humidity += (self.target_humidity - self.humidity) * 0.3 + random.uniform(-1.0, 1.0)


class Diagnostics:
    def __init__(self, door_closed=True, door_sealed=True, filter_resource=None, compressor_health=None):
        self.door_closed = door_closed
        self.door_sealed = door_sealed
        self.filter_resource = random.randint(30, 100) if filter_resource is None else filter_resource
        self.compressor_health = random.randint(75, 100) if compressor_health is None else compressor_health

    def to_dict(self) -> dict:
        return {"door_closed": self.door_closed, "door_sealed": self.door_sealed,
                "filter_resource": self.filter_resource, "compressor_health": self.compressor_health}

    def check(self, zones: dict, notifier: Notifier, seen: set | None = None) -> list[str]:
        """seen — уже озвученные проблемы (фоновый режим: не сигналим повторно, пока проблема не исчезнет)."""
        issues: list[str] = []
        active: set[str] = set()

        def report(key: str, msg: str, critical: bool = False) -> None:
            issues.append(msg)
            active.add(key)
            if seen is not None and key in seen:
                return
            if critical:
                notifier.critical(msg)
            else:
                notifier.push(msg, "WARN")

        if not self.door_closed:
            report("door", "Дверь холодильника не закрыта!", True)
        if not self.door_sealed:
            report("seal", "Нарушена герметичность уплотнителя двери — проверьте прилегание")
        if self.filter_resource < 20:
            report("filter", f"Фильтр воды требует замены (ресурс {self.filter_resource}%)")
        if self.compressor_health < 50:
            report("compressor-crit", f"Компрессор в критическом состоянии ({self.compressor_health}%) — вызовите сервис", True)
        elif self.compressor_health < 80:
            report("compressor-warn", f"Компрессор: повышенный износ ({100 - self.compressor_health}%), "
                                      "рекомендуется диагностика")
        for zid, zone in zones.items():
            if abs(zone.temp - zone.target_temp) > 2.0:
                report(f"zone:{zid}", f"Зона «{zone.name}»: температура {zone.temp:+.1f} °C "
                                      f"при цели {zone.target_temp:+.1f} °C", True)
        if seen is not None:
            seen.clear()
            seen.update(active)
        return issues

    def wear(self, days: int = 1) -> None:
        for _ in range(days):
            self.filter_resource = max(0, self.filter_resource - random.randint(0, 2))
            self.compressor_health = max(0, self.compressor_health - random.randint(0, 1))


def resolve_product_name(query: str) -> str:
    """Название из каталога по точному совпадению или уникальной подстроке."""
    q = query.strip().lower()
    names = list(PRODUCTS_DB)
    exact = [n for n in names if n.lower() == q]
    if exact:
        return exact[0]
    part = [n for n in names if q and q in n.lower()]
    if len(part) == 1:
        return part[0]
    if len(part) > 1:
        raise FridgeError(f"Название «{query}» неоднозначно: " + ", ".join(part))
    msg = f"Неизвестный продукт «{query}»."
    hint = difflib.get_close_matches(query.strip().capitalize(), names, n=3, cutoff=0.5)
    if hint:
        msg += " Возможно: " + ", ".join(hint) + "."
    raise FridgeError(msg + " Полный список: catalog")


STATUS_VIEW = {"ok": ("OK", "green"), "expiring": ("СКОРО ИСТЕЧЁТ", "yellow"), "expired": ("ПРОСРОЧЕН", "red")}


class SmartFridge:
    def __init__(self, now: datetime | None = None):
        self.now = now or datetime.now().replace(microsecond=0)
        self.notifier = Notifier(lambda: self.now)
        self.cv = ComputerVisionService()
        self.zones = {zid: ClimateZone(zid) for zid in ZONE_PROFILES}
        self.products: list[Product] = []
        self.diagnostics = Diagnostics()
        self.wear_hours = 0.0
        self.autodiscard = False                      # выбрасывать просрочку автоматически
        self.pending_deliveries: list[dict] = []      # {'due': iso, 'service': str, 'items': [названия]}
        self.threshold_days = 2.0
        self.delivery_service = DELIVERY_SERVICES[0]
        self.users = ["Владелец"]
        self.current_user = "Владелец"
        self.error_log: list[list[str]] = []
        self.expiry_notified: dict[str, str] = {}   # id -> последний статус, о котором уже сообщили

    def reset(self) -> None:
        self.__init__()

    # ── сериализация ──

    def to_dict(self) -> dict:
        return {
            "version": STATE_VERSION,
            "now": self.now.isoformat(timespec="seconds"),
            "zones": {zid: z.to_dict() for zid, z in self.zones.items()},
            "products": [p.to_dict() for p in self.products],
            "diagnostics": self.diagnostics.to_dict(),
            "threshold_days": self.threshold_days,
            "delivery_service": self.delivery_service,
            "users": self.users,
            "current_user": self.current_user,
            "error_log": self.error_log,
            "notifications": self.notifier.log,
            "expiry_notified": self.expiry_notified,
            "wear_hours": self.wear_hours,
            "autodiscard": self.autodiscard,
            "pending_deliveries": self.pending_deliveries,
        }

    @classmethod
    def from_dict(cls, d: dict) -> "SmartFridge":
        f = cls(now=datetime.fromisoformat(d["now"]))
        f.zones = {zid: ClimateZone(zid, **d["zones"][zid]) for zid in ZONE_PROFILES}
        f.products = [Product.from_dict(p) for p in d["products"]]
        f.diagnostics = Diagnostics(**d["diagnostics"])
        f.threshold_days = d["threshold_days"]
        f.delivery_service = d["delivery_service"]
        f.users = d["users"]
        f.current_user = d["current_user"]
        f.error_log = d.get("error_log", [])
        f.notifier.log = d.get("notifications", [])
        f.expiry_notified = d.get("expiry_notified", {})
        f.wear_hours = d.get("wear_hours", 0.0)
        f.autodiscard = d.get("autodiscard", False)
        f.pending_deliveries = d.get("pending_deliveries", [])
        return f

    # ── поиск ──

    def find_product(self, target: str) -> Product:
        t = target.strip().lower()
        cands = ([p for p in self.products if p.id.startswith(t)]
                 or [p for p in self.products if t in p.name.lower()])
        if not cands:
            raise FridgeError(f"Продукт «{target}» не найден (ID и названия: status).")
        if len(cands) > 1:
            raise FridgeError("Подходит несколько продуктов, укажите ID:\n"
                              + "\n".join(f"  {p.id}  {p.name}" for p in cands))
        return cands[0]

    def unidentified(self) -> list[Product]:
        return [p for p in self.products if not p.identified]

    # ── продукты ──

    def put(self, name: str | None = None, quantity: float | None = None, unknown: bool = False) -> Product:
        if name and unknown:
            raise FridgeError("--unknown нельзя совмещать с названием продукта.")
        if quantity is not None and quantity <= 0:
            raise FridgeError("Количество должно быть положительным.")
        if name:
            name = resolve_product_name(name)
            quantity = 1.0 if quantity is None else quantity
        else:
            name, cv_qty = self.cv.recognize(force_fail=unknown)
            quantity = quantity if quantity is not None else (cv_qty or 1.0)

        if name is None:
            p = Product("Неопознанный продукт", "other", quantity, self.now,
                        self.now + timedelta(days=3), "general", identified=False)
            self.products.append(p)
            self.notifier.push("Продукт не идентифицирован (плохое освещение/перекрытие камеры). "
                               f"Уточните: identify {p.id} НАЗВАНИЕ", "WARN")
            return p

        category, shelf_days = PRODUCTS_DB[name]
        zone = CATEGORY_ZONE.get(category, "general")
        p = Product(name, category, quantity, self.now, self.now + timedelta(days=shelf_days), zone)
        self.products.append(p)
        self.notifier.push(f"Распознано: {name} ({quantity} кг) → {self.zones[zone].name}, "
                           f"годен до {p.expires_at:%d.%m.%Y} [ID {p.id}]")
        self.adapt_climate()
        return p

    def take(self, target: str | None = None) -> Product:
        if not self.products:
            raise FridgeError("Холодильник пуст.")
        p = random.choice(self.products) if target is None else self.find_product(target)
        self.products.remove(p)
        self.expiry_notified.pop(p.id, None)
        self.notifier.push(f"Извлечено: {p.name} из {self.zones[p.zone].name} [ID {p.id}]")
        self.adapt_climate()
        return p

    def identify(self, target: str, name: str) -> Product:
        p = self.find_product(target)
        if p.identified:
            raise FridgeError(f"Продукт {p.id} («{p.name}») уже опознан.")
        name = resolve_product_name(name)
        category, shelf_days = PRODUCTS_DB[name]
        p.name, p.category = name, category
        p.expires_at = p.added_at + timedelta(days=shelf_days)
        p.zone = CATEGORY_ZONE.get(category, "general")
        p.identified = True
        self.expiry_notified.pop(p.id, None)
        self.notifier.push(f"Продукт {p.id} вручную определён как «{name}»")
        self.adapt_climate()
        return p

    def adapt_climate(self) -> None:
        for zid, zone in self.zones.items():
            zone.adapt([p for p in self.products if p.zone == zid], self.notifier)

    # ── сроки годности ──

    def recipes_for(self, product_name: str) -> list[dict]:
        return [r for r in RECIPES_DB if product_name in r["ingredients"]]

    def spoil(self, dt_hours: float) -> None:
        """Тепло ускоряет порчу: срок годности продукта сгорает быстрее обычного."""
        for p in self.products:
            rate = spoil_rate(self.zones[p.zone])
            if rate > 1.0 and p.expires_at > self.now:
                p.expires_at -= timedelta(hours=dt_hours * (rate - 1.0))

    def discard_expired(self) -> int:
        expired = [p for p in self.products if p.status(self.now, self.threshold_days) == "expired"]
        for p in expired:
            self.products.remove(p)
            self.expiry_notified.pop(p.id, None)
        if expired:
            self.notifier.push("Выброшено просроченных: " + ", ".join(p.name for p in expired))
            self.adapt_climate()
        return len(expired)

    def deliver(self, order: dict, when: datetime | None = None) -> None:
        """Привезти заказ: разложить продукты по зонам (when — момент доставки, по умолчанию из заказа)."""
        if order not in self.pending_deliveries:
            return
        self.pending_deliveries.remove(order)
        at = when or datetime.fromisoformat(order["due"])
        for name in order["items"]:
            category, shelf_days = PRODUCTS_DB[name]
            self.products.append(Product(name, category, DELIVERY_QTY, at, at + timedelta(days=shelf_days),
                                         CATEGORY_ZONE.get(category, "general")))
        self.notifier.push(f"Доставка «{order['service']}» прибыла: {len(order['items'])} поз. разложены по зонам")
        self.adapt_climate()

    def process_deliveries(self) -> None:
        """Заказы, чей срок (по времени холодильника) уже наступил, например после wait."""
        for order in [o for o in self.pending_deliveries if datetime.fromisoformat(o["due"]) <= self.now]:
            self.deliver(order)

    def check_expiry(self, force: bool = False) -> int:
        """force=True — сообщить обо всём, иначе только об изменившихся статусах."""
        alerts = 0
        for p in self.products:
            st = p.status(self.now, self.threshold_days)
            if st == "ok":
                self.expiry_notified.pop(p.id, None)
                continue
            if not force and self.expiry_notified.get(p.id) == st:
                continue
            self.expiry_notified[p.id] = st
            alerts += 1
            if st == "expired":
                self.notifier.push(f"СРОК ГОДНОСТИ ИСТЁК: {p.name} (был годен до {p.expires_at:%d.%m.%Y})", "WARN")
            else:
                left = max(0.0, p.days_left(self.now))
                self.notifier.push(f"Скоро истечёт срок: {p.name} — осталось {left:.1f} сут.")
                recipes = self.recipes_for(p.name)
                if recipes:
                    print(paint("  Предложения рецептов: " + "; ".join(r["name"] for r in recipes), "magenta"))
        if force and not alerts:
            print(paint("Со сроками годности всё в порядке.", "green"))
        return alerts

    # ── время и железо ──

    def advance_time(self, hours: float, quiet: bool = False) -> None:
        if not 0 < hours <= 24 * 365:
            raise FridgeError("Часы: число больше 0 и не больше 8760.")
        self.now += timedelta(hours=hours)
        door_open = not self.diagnostics.door_closed
        d = self.diagnostics
        offset = (0.0 if d.door_sealed else SEAL_LEAK_C) + max(0.0, (50 - d.compressor_health) / 10)
        steps = max(1, min(int(hours), 200))
        for _ in range(steps):
            for zone in self.zones.values():
                zone.stabilize(door_open, offset)
            self.spoil(hours / steps)
        self.wear_hours += hours
        self.diagnostics.wear(int(self.wear_hours // 24))
        self.wear_hours %= 24
        if not quiet:
            print(paint(f"--- Прошло {hours:g} ч. Текущее время: {self.now:%d.%m.%Y %H:%M} ---", "bold blue"))
        self.process_deliveries()
        self.check_expiry()
        if self.autodiscard:
            self.discard_expired()

    def set_door(self, action: str) -> None:
        d = self.diagnostics
        if action == "open":
            d.door_closed = False
            self.notifier.push("Дверь открыта", "WARN")
        elif action == "close":
            d.door_closed = True
            self.notifier.push("Дверь закрыта")
        elif action == "break-seal":
            d.door_sealed = False
            self.notifier.push("Уплотнитель двери повреждён (имитация)", "WARN")
        elif action == "fix-seal":
            d.door_sealed = True
            self.notifier.push("Уплотнитель двери восстановлен")

    def service(self, part: str) -> None:
        if part == "filter":
            self.diagnostics.filter_resource = 100
            self.notifier.push("Фильтр воды заменён (ресурс 100%)")
        else:
            self.diagnostics.compressor_health = 100
            self.notifier.push("Компрессор обслужен (состояние 100%)")

    def log_error(self, description: str) -> None:
        self.error_log.append([self.now.strftime(TS_FMT), description])
        self.notifier.critical(f"Сбой контроллера зафиксирован в журнале: {description}")

    # ── отчёты ──

    def snapshot(self) -> dict:
        zones = []
        for zid, z in self.zones.items():
            items = []
            for p in self.products:
                if p.zone == zid:
                    d = p.to_dict()
                    d["status"] = p.status(self.now, self.threshold_days)
                    items.append(d)
            zones.append({"id": zid, "name": z.name,
                          "temp": round(z.temp, 1), "target_temp": z.target_temp,
                          "humidity": round(z.humidity), "target_humidity": z.target_humidity,
                          "products": items})
        return {"time": self.now.isoformat(timespec="seconds"), "zones": zones}

    def render_status(self) -> None:
        print(paint(f"=== СОДЕРЖИМОЕ ХОЛОДИЛЬНИКА · {self.now:%d.%m.%Y %H:%M} ===", "bold"))
        for zid, zone in self.zones.items():
            temp = paint(f"{zone.temp:+.1f} °C", temp_style(zone.temp, zone.target_temp))
            goal = paint(f"(цель {zone.target_temp:+.1f})", "dim")
            hum = paint(f"{zone.humidity:.0f}%", "cyan")
            hum_goal = paint(f"(цель {zone.target_humidity:.0f}%)", "dim")
            rate = spoil_rate(zone)
            warn = paint(f"  ⚠ порча ×{rate:.1f}", "bold red") if rate > 1.05 else ""
            print(f"\n{paint(zone.name, 'bold ' + ZONE_COLORS[zid])}: {temp} {goal}, влажность {hum} {hum_goal}{warn}")
            items = [p for p in self.products if p.zone == zid]
            if not items:
                print(paint("  (пусто)", "dim"))
            for p in items:
                label, color = STATUS_VIEW[p.status(self.now, self.threshold_days)]
                name = p.name + ("" if p.identified else " [?]")
                name_s = paint(f"{name:<24}", "" if p.identified else "bold yellow")
                date_s = paint(f"{p.expires_at:%d.%m.%Y}", "dim" if label == "OK" else color)
                print(f"  {paint(p.id, 'grey')}  {name_s} {p.quantity:>4.1f} кг  до {date_s}  [{paint(label, color)}]")
        for o in self.pending_deliveries:
            due = datetime.fromisoformat(o["due"])
            print(paint(f"\nДоставка в пути: «{o['service']}», {len(o['items'])} поз., к {due:%d.%m %H:%M}", "cyan"))

    def run_diagnostics(self) -> list[str]:
        issues = self.diagnostics.check(self.zones, self.notifier)
        if not issues:
            print(paint("Самодиагностика: все системы в норме.", "green"))
        return issues

    def missing_products(self) -> list[str]:
        counts: dict[str, float] = {}
        for p in self.products:
            if p.identified and p.status(self.now, self.threshold_days) != "expired":
                counts[p.name] = counts.get(p.name, 0) + p.quantity
        return [n for n in PRODUCTS_DB if counts.get(n, 0) < MIN_STOCK_KG]

    def shopping_list(self, export: str | None = None) -> list[str]:
        missing = self.missing_products()
        print(paint("=== СПИСОК ПОКУПОК (заканчиваются/отсутствуют) ===", "bold yellow"))
        if not missing:
            print(paint("Всё в наличии.", "green"))
            return missing
        for m in missing:
            print(f"  {paint('•', 'bold yellow')} {m}")
        if export:
            text = "Список покупок:\n" + "\n".join(f"- {m}" for m in missing) + "\n"
            try:
                Path(export).expanduser().write_text(text, encoding="utf-8")
            except OSError as e:
                raise FridgeError(f"Не удалось записать {export}: {e.strerror or e}")
            print(paint(f"Экспортировано в файл: {export}", "green"))
        return missing

    def pending_items(self) -> set[str]:
        return {n for o in self.pending_deliveries for n in o["items"]}

    def order_delivery(self, service: str | None = None) -> bool:
        pending = self.pending_items()
        missing = [m for m in self.missing_products() if m not in pending]
        if not missing:
            print("Заказ уже в пути." if pending else "Всё в наличии — заказывать нечего.")
            return True
        service = self.match_service(service) if service else self.delivery_service
        if random.random() > 0.1:
            due = self.now + timedelta(minutes=random.randint(30, 60))
            self.pending_deliveries.append({"due": due.isoformat(timespec="seconds"), "service": service,
                                            "items": missing})
            print(paint(f"Заказ оформлен через «{service}»: {len(missing)} поз. "
                        f"Курьер приедет через ~{COURIER_SECONDS:g} с.", "bold green"))
            for m in missing:
                print(f"  {paint('•', 'bold yellow')} {m}")
            return True
        others = ", ".join(s for s in DELIVERY_SERVICES if s != service)
        self.notifier.push(f"Сервис «{service}» недоступен. Попробуйте другой: {others}", "WARN")
        return False

    # ── настройки и пользователи ──

    @staticmethod
    def match_service(query: str) -> str:
        q = query.strip().lower()
        if q.isdigit() and 1 <= int(q) <= len(DELIVERY_SERVICES):
            return DELIVERY_SERVICES[int(q) - 1]
        for s in DELIVERY_SERVICES:
            if s.lower() == q:
                return s
        raise FridgeError(f"Неизвестный сервис «{query}». Доступны: " + ", ".join(DELIVERY_SERVICES))

    def set_threshold(self, days: float) -> None:
        if days <= 0:
            raise FridgeError("Порог должен быть больше 0.")
        self.threshold_days = days
        self.expiry_notified.clear()
        print(f"Порог уведомления о сроке годности: {days:g} сут.")

    def set_delivery(self, query: str) -> None:
        self.delivery_service = self.match_service(query)
        print(f"Сервис доставки: {self.delivery_service}")

    def add_user(self, name: str) -> None:
        name = name.strip()
        if not name:
            raise FridgeError("Укажите имя пользователя.")
        if name in self.users:
            raise FridgeError(f"Пользователь «{name}» уже существует.")
        self.users.append(name)
        self.notifier.push(f"Добавлен пользователь «{name}» с общим доступом к холодильнику")

    def switch_user(self, who: str) -> None:
        who = who.strip()
        if who.isdigit() and 1 <= int(who) <= len(self.users):
            who = self.users[int(who) - 1]
        if who not in self.users:
            raise FridgeError(f"Нет такого пользователя: «{who}» (список: user list).")
        self.current_user = who
        print(f"Текущий пользователь: {who}")


# ───────────────────────────── хранилище ─────────────────────────────

class Storage:
    def __init__(self, path: str | None = None):
        default = Path.home() / ".smartfridge.json"
        self.path = Path(path or os.environ.get("SMARTFRIDGE_STATE") or default).expanduser()

    def load(self) -> SmartFridge:
        if not self.path.exists():
            return SmartFridge()
        try:
            return SmartFridge.from_dict(json.loads(self.path.read_text(encoding="utf-8")))
        except (OSError, ValueError, KeyError, TypeError) as e:
            raise FridgeError(f"Файл состояния {self.path} повреждён ({type(e).__name__}: {e}). "
                              "Удалите его, чтобы начать заново.")

    def save(self, fridge: SmartFridge) -> None:
        tmp = self.path.with_name(self.path.name + ".tmp")
        tmp.write_text(json.dumps(fridge.to_dict(), ensure_ascii=False, indent=2), encoding="utf-8")
        os.replace(tmp, self.path)


# ───────────────────────────── интерактивная оболочка ─────────────────────────────

def _num(s: str) -> float:
    try:
        return float(s.replace(",", "."))
    except ValueError:
        raise FridgeError(f"Ожидалось число, получено «{s}».")


def _opts(tokens: list[str], valued: tuple = (), flags: tuple = ()):
    """Разбор «позиционные + опции». Возвращает (позиционные, {опция: значение})."""
    pos, opts, i = [], {}, 0
    while i < len(tokens):
        t = tokens[i]
        if t in valued:
            if i + 1 >= len(tokens):
                raise FridgeError(f"Опции {t} нужно значение.")
            opts[t] = tokens[i + 1]
            i += 2
            continue
        if t in flags:
            opts[t] = True
        elif t.startswith("-") and len(t) > 1 and not t[1].isdigit():
            raise FridgeError(f"Неизвестная опция {t}")
        else:
            pos.append(t)
        i += 1
    return pos, opts


class FridgeShell(cmd.Cmd):
    intro = ("Умный холодильник запущен. 'help' — список команд, 'auto on' — пустить время, "
             "'exit' — выход.")
    ruler = ""
    COMMANDS = ("put", "take", "identify", "catalog", "status", "expiry", "discard", "diag", "door", "service",
                "shop", "order", "wait", "auto", "config", "user", "log", "demo", "reset", "help", "exit")

    def __init__(self, fridge: SmartFridge, storage: Storage):
        super().__init__()
        self.fridge = fridge
        self.storage = storage
        self.lock = threading.RLock()       # команды и фоновый тикер не работают одновременно
        self.auto_cfg: tuple[float, float] | None = None
        self._ticker: threading.Thread | None = None
        self._stop = threading.Event()
        self._seen_alarms: set[str] = set()
        self._save_warned = False
        self._tty = sys.stdout.isatty()
        self._update_prompt()

    # ── служебное ──

    def _update_prompt(self) -> None:
        f = self.fridge
        parts = [paint(f.current_user, "bold cyan"), paint(f"{f.now:%d.%m %H:%M}", "yellow")]
        if self.auto_cfg:
            parts.append(paint("auto", "bold green"))
        if not f.diagnostics.door_closed:
            parts.append(paint(" ДВЕРЬ ОТКРЫТА ", "bold white bg_red"))
        sep = paint(" · ", "grey")
        prompt = paint("[", "grey") + sep.join(parts) + paint("] ", "grey") + paint("fridge>", "bold green") + " "
        if USE_COLOR and readline and sys.stdin.isatty():   # readline должен знать, что escape-коды не занимают места
            prompt = re.sub(r"\033\[[0-9;]*m", lambda m: "\001" + m.group(0) + "\002", prompt)
        self.prompt = prompt

    def _save(self) -> None:
        with self.lock:
            try:
                self.storage.save(self.fridge)
            except OSError as e:
                if not self._save_warned:
                    self._save_warned = True
                    print(paint(f"Не удалось сохранить состояние: {e}", "red"))

    @staticmethod
    def _args(arg: str) -> list[str]:
        try:
            return shlex.split(arg)
        except ValueError as e:
            raise FridgeError(f"Ошибка разбора: {e}")

    def onecmd(self, line):
        with self.lock:
            try:
                return super().onecmd(line)
            except FridgeError as e:
                print(paint(f"Ошибка: {e}", "red"))
            except Exception as e:          # неожиданный сбой → журнал ошибок контроллера
                self.fridge.log_error(f"{type(e).__name__}: {e}")
            finally:
                self._update_prompt()
                self._save()

    def emptyline(self):                    # по умолчанию cmd повторяет прошлую команду — не надо
        pass

    def default(self, line):
        print(paint(f"Неизвестная команда: {line.split()[0]}. Список: help", "red"))

    def run(self) -> None:
        if readline:
            if "libedit" in (readline.__doc__ or ""):      # macOS: Tab через libedit
                readline.parse_and_bind("bind ^I rl_complete")
            else:
                readline.parse_and_bind("tab: complete")
        intro = (paint("Умный холодильник запущен.", "bold cyan")
                 + paint(" 'help' — список команд, 'auto on' — пустить время, 'exit' — выход.", "dim"))
        for o in self.fridge.pending_deliveries:      # заказы, не доехавшие до прошлого выхода
            self._schedule_courier(o)
        try:
            while True:
                try:
                    self.cmdloop(intro)
                    break
                except KeyboardInterrupt:
                    print("\n(Ctrl-C) Для выхода: exit или Ctrl-D")
                    intro = ""
        finally:
            self._stop.set()
            if self._ticker:
                self._ticker.join(timeout=1)
            self._save()

    # ── фоновое время ──

    def _tick_loop(self, stop: threading.Event, step: float, interval: float) -> None:
        while not stop.wait(interval):
            with self.lock:
                if stop.is_set():
                    break
                f = self.fridge
                if self._tty:
                    sys.stdout.write("\r\033[K")
                try:
                    f.advance_time(step, quiet=True)
                    f.diagnostics.check(f.zones, f.notifier, seen=self._seen_alarms)
                except Exception as e:
                    f.log_error(f"{type(e).__name__}: {e}")
                self._update_prompt()
                if self._tty:
                    buf = readline.get_line_buffer() if readline else ""
                    sys.stdout.write(self.prompt.replace("\001", "").replace("\002", "") + buf)
                    sys.stdout.flush()

    def _start_ticker(self, step: float, interval: float) -> None:
        self._stop.set()                    # старый тикер (если был) сам завершится
        self._stop = threading.Event()
        self.auto_cfg = (step, interval)
        self._ticker = threading.Thread(target=self._tick_loop, args=(self._stop, step, interval), daemon=True)
        self._ticker.start()

    def _schedule_courier(self, order: dict) -> None:
        t = threading.Timer(COURIER_SECONDS, self._courier_arrives, args=(order,))
        t.daemon = True
        t.start()

    def _courier_arrives(self, order: dict) -> None:
        with self.lock:
            if order not in self.fridge.pending_deliveries:     # уже доставлен (wait/auto) или был reset
                return
            if self._tty:
                sys.stdout.write("\r\033[K")
            try:
                self.fridge.deliver(order, when=self.fridge.now)
            except Exception as e:
                self.fridge.log_error(f"{type(e).__name__}: {e}")
            self._update_prompt()
            if self._tty:
                buf = readline.get_line_buffer() if readline else ""
                sys.stdout.write(self.prompt.replace("\001", "").replace("\002", "") + buf)
                sys.stdout.flush()
            self._save()

    # ── команды ──

    def do_help(self, arg):
        """help [КОМАНДА] — справка"""
        name = arg.strip()
        if name:
            fn = getattr(self, "do_" + name, None)
            if not fn or not fn.__doc__:
                raise FridgeError(f"Нет такой команды: {name}")
            print(fn.__doc__.strip().replace("\n    ", "\n"))
            return
        for n in self.COMMANDS:
            head, _, desc = getattr(self, "do_" + n).__doc__.strip().splitlines()[0].partition(" — ")
            name, _, args = head.partition(" ")
            print(f"  {paint(f'{name:<9}', 'bold cyan')}{paint(f'{args:<40}', 'yellow')} {paint(desc, 'dim')}")

    def do_put(self, arg):
        """put [название] [-q КГ] [--unknown] — положить продукт (без названия определяет камера)
        --unknown — имитация сбоя камеры, продукт окажется неопознанным."""
        pos, o = _opts(self._args(arg), valued=("-q", "--qty"), flags=("--unknown",))
        qty = o.get("-q") or o.get("--qty")
        self.fridge.put(" ".join(pos) or None, _num(qty) if qty else None, bool(o.get("--unknown")))

    def do_take(self, arg):
        """take [ID|часть названия] — достать продукт (без аргумента — случайный)"""
        self.fridge.take(arg.strip() or None)

    def do_identify(self, arg):
        """identify [ID НАЗВАНИЕ] — вручную опознать продукт (без аргументов — список неопознанных)"""
        t = self._args(arg)
        if not t:
            unknown = self.fridge.unidentified()
            if not unknown:
                print("Неопознанных продуктов нет.")
                return
            for p in unknown:
                print(f"  {p.id}  добавлен {p.added_at:%d.%m.%Y %H:%M}")
            print("Уточнить: identify ID НАЗВАНИЕ   (названия: catalog)")
            return
        if len(t) < 2:
            raise FridgeError("identify ID НАЗВАНИЕ (названия: catalog)")
        self.fridge.identify(t[0], " ".join(t[1:]))

    def do_catalog(self, arg):
        """catalog — известные продукты и сроки годности"""
        print(paint(f"{'Продукт':<22} {'Категория':<10} Срок, сут.", "bold"))
        for name, (cat, days) in PRODUCTS_DB.items():
            cat_s = paint(f"{cat:<10}", ZONE_COLORS[CATEGORY_ZONE.get(cat, "general")])
            print(f"{name:<22} {cat_s} {days}")

    def do_status(self, arg):
        """status — содержимое и климат по зонам"""
        self.fridge.render_status()

    def do_expiry(self, arg):
        """expiry — проверить сроки годности"""
        self.fridge.check_expiry(force=True)

    def do_discard(self, arg):
        """discard — выбросить все просроченные продукты (автоматически: config autodiscard on)"""
        if not self.fridge.discard_expired():
            print("Просроченных продуктов нет.")

    def do_diag(self, arg):
        """diag — самодиагностика"""
        self.fridge.run_diagnostics()

    DOOR = ("open", "close", "break-seal", "fix-seal")

    def do_door(self, arg):
        """door open|close|break-seal|fix-seal — управление дверью (open: зоны греются, продукты портятся быстрее)"""
        if arg.strip() not in self.DOOR:
            raise FridgeError("door " + "|".join(self.DOOR))
        self.fridge.set_door(arg.strip())

    def complete_door(self, text, line, b, e):
        return [c for c in self.DOOR if c.startswith(text)]

    PARTS = ("filter", "compressor")

    def do_service(self, arg):
        """service filter|compressor — обслуживание: сбросить износ"""
        if arg.strip() not in self.PARTS:
            raise FridgeError("service filter|compressor")
        self.fridge.service(arg.strip())

    def complete_service(self, text, line, b, e):
        return [c for c in self.PARTS if c.startswith(text)]

    def do_shop(self, arg):
        """shop [-o ФАЙЛ] — список покупок (-o: сохранить в текстовый файл)"""
        _, o = _opts(self._args(arg), valued=("-o", "--export"))
        self.fridge.shopping_list(o.get("-o") or o.get("--export"))

    def do_order(self, arg):
        """order [СЕРВИС] — заказать недостающее; курьер приедет сам через ~10 с (или раньше, если промотать время)"""
        before = list(self.fridge.pending_deliveries)
        self.fridge.order_delivery(arg.strip() or None)
        for o in self.fridge.pending_deliveries:
            if o not in before:
                self._schedule_courier(o)

    def do_wait(self, arg):
        """wait [ЧАСЫ] — промотать время (по умолчанию 24 ч)"""
        self.fridge.advance_time(_num(arg) if arg.strip() else 24.0)

    def do_auto(self, arg):
        """auto [on [ЧАСОВ [СЕКУНД]] | off] — само текущее время: ЧАСОВ симуляции каждые СЕКУНД реальных
        (по умолчанию 1 ч раз в 3 с). Уведомления появляются прямо в консоли."""
        t = self._args(arg)
        if not t:
            if self.auto_cfg:
                print(paint(f"Авто-режим включён: {self.auto_cfg[0]:g} ч каждые {self.auto_cfg[1]:g} с.", "green"))
            else:
                print(paint("Авто-режим выключен.", "yellow"))
        elif t[0] == "on":
            step = _num(t[1]) if len(t) > 1 else 1.0
            interval = _num(t[2]) if len(t) > 2 else 3.0
            if step <= 0 or interval < 0.2:
                raise FridgeError("ЧАСОВ > 0, СЕКУНД ≥ 0.2")
            self._start_ticker(step, interval)
            print(paint(f"Авто-режим: {step:g} ч каждые {interval:g} с.", "bold green"))
        elif t[0] == "off":
            self._stop.set()
            self.auto_cfg = None
            print(paint("Авто-режим выключен.", "yellow"))
        else:
            raise FridgeError("auto [on [ЧАСОВ [СЕКУНД]] | off]")

    def complete_auto(self, text, line, b, e):
        return [c for c in ("on", "off") if c.startswith(text)]

    def do_config(self, arg):
        """config [threshold ДНЕЙ | delivery СЕРВИС | autodiscard on|off] — настройки (без аргументов — показать)"""
        t, f = self._args(arg), self.fridge
        if not t:
            print(f"Порог уведомлений о сроке: {f.threshold_days:g} сут.")
            print(f"Сервис доставки: {f.delivery_service}  (доступны: {', '.join(DELIVERY_SERVICES)})")
            print(f"Автовыброс просроченных: {'включён' if f.autodiscard else 'выключен'}")
        elif t[0] == "threshold" and len(t) == 2:
            f.set_threshold(_num(t[1]))
        elif t[0] == "delivery" and len(t) >= 2:
            f.set_delivery(" ".join(t[1:]))
        elif t[0] == "autodiscard" and len(t) == 2 and t[1] in ("on", "off"):
            f.autodiscard = t[1] == "on"
            print(paint("Автовыброс просроченных: " + ("включён" if f.autodiscard else "выключен"), "green"))
        else:
            raise FridgeError("config [threshold ДНЕЙ | delivery СЕРВИС | autodiscard on|off]")

    def do_user(self, arg):
        """user [list | add ИМЯ | switch ИМЯ|НОМЕР] — пользователи"""
        t, f = self._args(arg), self.fridge
        if not t or t[0] == "list":
            for i, u in enumerate(f.users, 1):
                print(f" {paint('*', 'green') if u == f.current_user else ' '} {i}. {u}")
        elif t[0] == "add" and len(t) > 1:
            f.add_user(" ".join(t[1:]))
        elif t[0] == "switch" and len(t) > 1:
            f.switch_user(" ".join(t[1:]))
        else:
            raise FridgeError("user [list | add ИМЯ | switch ИМЯ|НОМЕР]")

    def do_log(self, arg):
        """log [-e] [-n N] — журнал уведомлений (-e: журнал ошибок контроллера, N: последние N, 0 — все)"""
        _, o = _opts(self._args(arg), valued=("-n",), flags=("-e", "--errors"))
        n = int(_num(o["-n"])) if "-n" in o else 20
        f = self.fridge
        if o.get("-e") or o.get("--errors"):
            title, empty = "=== ЖУРНАЛ ОШИБОК КОНТРОЛЛЕРА ===", "(сбоев не зафиксировано)"
            rows = [f"{paint(ts, 'grey')} {paint(desc, 'red')}" for ts, desc in f.error_log]
        else:
            title, empty = "=== ЖУРНАЛ УВЕДОМЛЕНИЙ ===", "(пусто)"
            rows = [f"{paint(ts, 'grey')} {paint(f' {kind} ', Notifier.COLORS.get(kind, 'bold cyan'))} "
                    f"{paint(msg, Notifier.MSG.get(kind, ''))}" for ts, kind, msg in f.notifier.log]
        if n > 0:
            rows = rows[-n:]
        print(paint(title, "bold"))
        print("\n".join(rows) if rows else empty)

    def do_demo(self, arg):
        """demo — демонстрация на временной копии (основное состояние не трогает)"""
        sim = SmartFridge()
        print(paint("Демо на временной копии.\n", "dim"))
        for _ in range(6):
            sim.put()
        sim.advance_time(24)
        print()
        sim.render_status()
        print()
        sim.check_expiry(force=True)
        sim.run_diagnostics()
        print()
        sim.shopping_list()
        print(paint("\n=== Демонстрация завершена ===", "bold"))

    def do_reset(self, arg):
        """reset — сбросить холодильник в начальное состояние"""
        try:
            ok = input("Стереть всё состояние холодильника? [y/N] ").strip().lower() in ("y", "yes", "д", "да")
        except EOFError:
            ok = False
        if ok:
            self.fridge.reset()
            self._seen_alarms.clear()
            print(paint("Состояние сброшено.", "bold green"))
        else:
            print(paint("Отменено.", "dim"))

    def do_exit(self, arg):
        """exit — выйти (состояние сохраняется)"""
        return True

    do_quit = do_exit

    def do_EOF(self, arg):                  # Ctrl-D
        print()
        return True


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(prog="fridge", description="Умный холодильник — интерактивный симулятор.")
    ap.add_argument("--state", metavar="ФАЙЛ", help="файл состояния (по умолчанию ~/.smartfridge.json)")
    ap.add_argument("--fresh", action="store_true", help="начать с нового холодильника (старое состояние перезапишется)")
    ap.add_argument("--seed", type=int, help="seed генератора случайных чисел")
    ap.add_argument("--color", choices=["auto", "always", "never"], default="auto",
                    help="цветной вывод (в консоли PyCharm включается сам; always — принудительно)")
    args = ap.parse_args(argv)
    global USE_COLOR
    USE_COLOR = _detect_color(args.color)
    if args.seed is not None:
        random.seed(args.seed)

    storage = Storage(args.state)
    try:
        fridge = SmartFridge() if args.fresh else storage.load()
    except FridgeError as e:
        print(paint(f"Ошибка: {e}", "red"), file=sys.stderr)
        return 1
    FridgeShell(fridge, storage).run()
    return 0


if __name__ == "__main__":
    sys.exit(main())
