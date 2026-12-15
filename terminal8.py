#!/usr/bin/env python3
"""
Chakrounview - terminal de trading style TradingView, avec des données réelles.

  Crypto                       : Binance (temps réel)
  Or et argent (XAUUSD/XAGUSD) : OKX (temps réel, contrats XAU/USDT et XAG/USDT)
  Forex, actions, indices      : Yahoo Finance
  Comptes                      : MetaTrader 5 et Binance (Binance en lecture seule), bouton « Comptes »
  Trading                      : MetaTrader 5 seulement, désactivé par défaut (bouton « Trader »)
  Plusieurs graphiques         : menu « Grilles » (2, 4, 6 ou 8 graphiques indépendants)
  En cas de problème           : http://127.0.0.1:8050/diagnostic

Installation :  pip install flask requests yfinance
MetaTrader 5 :  pip install MetaTrader5   (puis ouvrir MT5 et se connecter à son compte)
Lancement    :  python terminal.py
Adresse      :  http://127.0.0.1:8050  (s'ouvre tout seul)

Aucun ordre ne part tant que tu n'as pas activé le trading toi-même et confirmé chaque ordre.
"""
import hashlib
import hmac
import html
import json
import math
import re
import sys
import threading
import time
import webbrowser
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from urllib.parse import urlencode

try:
    import requests
    import yfinance as yf
    from flask import Flask, Response, abort, jsonify, request
except ImportError as e:
    print(f"\nModule manquant : {e.name}\nInstalle les dépendances avec :\n\n"
          f"    {sys.executable} -m pip install flask requests yfinance\n")
    sys.exit(1)

try:
    import MetaTrader5 as mt5          # facultatif, Windows uniquement
except ImportError:
    mt5 = None

PORT = 8050
BINANCE_HOSTS = ["https://data-api.binance.vision", "https://api.binance.com"]
SECOND_TF = ["10s", "15s", "30s", "45s"]
TIMEFRAMES = [*SECOND_TF, "1m", "5m", "15m", "30m", "1h", "4h", "1d", "1w"]
SECONDS = {"10s": 10, "15s": 15, "30s": 30, "45s": 45, "1m": 60, "5m": 300, "15m": 900, "30m": 1800, "1h": 3600, "4h": 14400, "1d": 86400, "1w": 604800}
# périodes des indicateurs (modifiables dans les réglages)
PERIODS = {"sma20": 20, "sma50": 50, "sma200": 200, "ema9": 9, "ema21": 21, "rsi": 14,
           "bb": 20, "bbm": 2.0, "macd_fast": 12, "macd_slow": 26, "macd_signal": 9,
           "vol_ma": 20, "mfi": 14, "cmf": 20, "force": 13}
# timeframe -> (intervalle Yahoo, profondeur d'historique)
YAHOO_TF = {
    "1m": ("1m", "5d"), "5m": ("5m", "1mo"), "15m": ("15m", "60d"), "30m": ("30m", "60d"),
    "1h": ("1h", "6mo"), "4h": ("1h", "2y"), "1d": ("1d", "5y"), "1w": ("1wk", "10y"),
}
ALIASES = {
    "BTC": "BTCUSDT", "BITCOIN": "BTCUSDT", "ETHEREUM": "ETHUSDT", "ETH": "ETHUSDT", "SOL": "SOLUSDT", "XRP": "XRPUSDT",
    "GOLD": "XAUUSD", "OR": "XAUUSD", "XAUUSD=X": "XAUUSD", "SILVER": "XAGUSD", "ARGENT": "XAGUSD", "XAGUSD=X": "XAGUSD",
    "OIL": "CL=F", "WTI": "CL=F", "JPY=X": "USDJPY=X",
    "NAS100": "NQ=F", "US100": "NQ=F", "US30": "YM=F", "US500": "ES=F",
    "SPX": "^GSPC", "CAC40": "^FCHI", "DAX": "^GDAXI",
}
OKX_SYMBOLS = {"XAUUSD": "XAU-USDT-SWAP", "XAGUSD": "XAG-USDT-SWAP"}
OKX_BARS = {"1m": "1m", "5m": "5m", "15m": "15m", "30m": "30m", "1h": "1H", "4h": "4H", "1d": "1Dutc", "1w": "1Wutc"}
CURRENCIES = set("USD EUR GBP JPY CHF CAD AUD NZD SEK NOK DKK PLN HUF CZK TRY ZAR MXN SGD HKD CNH CNY INR BRL THB ILS MAD AED SAR KRW".split())
FOREX_MAIN = "EURUSD GBPUSD USDJPY USDCHF AUDUSD USDCAD NZDUSD EURGBP EURJPY GBPJPY EURCHF AUDJPY".split()
NAMES = {
    "XAUUSD": "Or (temps réel)", "XAGUSD": "Argent (temps réel)",
    "BTCUSDT": "Bitcoin", "ETHUSDT": "Ethereum", "SOLUSDT": "Solana", "PAXGUSDT": "Or tokenisé (PAXG)",
    "GC=F": "Or (contrat à terme)", "SI=F": "Argent (contrat à terme)", "CL=F": "Pétrole WTI",
    "NQ=F": "Nasdaq 100 (future)", "ES=F": "S&P 500 (future)", "YM=F": "Dow Jones (future)",
    "^GSPC": "S&P 500", "^FCHI": "CAC 40", "^GDAXI": "DAX", "AAPL": "Apple", "NVDA": "Nvidia",
    "TSLA": "Tesla", "MSFT": "Microsoft", "MC.PA": "LVMH",
}
NAMES.update({pair + "=X": pair[:3] + "/" + pair[3:] for pair in FOREX_MAIN})


class UnknownSymbol(Exception):
    pass


# --------------------------------------------------------------------------- cache
_cache = {}
_cache_lock = threading.Lock()


def cached(key, ttl, loader):
    now = time.time()
    with _cache_lock:
        hit = _cache.get(key)
    if hit and now - hit[0] < ttl:
        return hit[1]
    value = loader()
    with _cache_lock:
        _cache[key] = (time.time(), value)
        if len(_cache) > 200:
            del _cache[min(_cache, key=lambda k: _cache[k][0])]
    return value


# --------------------------------------------------------------------------- données
http = requests.Session()


def is_pair(s):
    """Paire de devises écrite en 6 lettres : EURUSD, GBPJPY, USDCAD..."""
    return len(s) == 6 and s[:3] in CURRENCIES and s[3:] in CURRENCIES and s[:3] != s[3:]


def normalize(symbol):
    s = (symbol or "").strip()
    if s.upper().startswith("MT5:"):
        name = bridge.find(s[4:])
        if not name:
            raise UnknownSymbol("Symbole MT5 introuvable : connecte MetaTrader 5 dans « Comptes ».")
        return "MT5:" + name
    s = s.upper().replace("/", "")
    s = ALIASES.get(s, s)
    if is_pair(s):
        return s + "=X"
    if not re.fullmatch(r"[A-Z0-9.^=\-]{1,20}", s):
        raise UnknownSymbol("Symbole invalide")
    return s


def is_crypto(symbol):
    return bool(re.fullmatch(r"[A-Z0-9]{2,15}(USDT|USDC|FDUSD)|(BTC|ETH|SOL|BNB|XRP)(EUR|BTC)", symbol))


def source_of(symbol):
    if symbol.startswith("MT5:"):
        return "mt5"
    if symbol in OKX_SYMBOLS:
        return "okx"
    return "binance" if is_crypto(symbol) else "yahoo"


def display_name(symbol):
    if symbol in NAMES:
        return NAMES[symbol]
    if re.fullmatch(r"[A-Z]{6}=X", symbol):
        return symbol[:3] + "/" + symbol[3:6]
    return ""


def binance_get(path, params):
    last_error = None
    for host in BINANCE_HOSTS:
        try:
            r = http.get(host + path, params=params, timeout=8)
            if r.status_code == 400:
                raise UnknownSymbol("Symbole inconnu sur Binance")
            r.raise_for_status()
            return r.json()
        except UnknownSymbol:
            raise
        except Exception as e:
            last_error = e
    raise ConnectionError(f"Binance injoignable : {last_error}")


def binance_candles(symbol, tf):
    rows = binance_get("/api/v3/klines", {"symbol": symbol, "interval": tf, "limit": 1000})
    out = []
    for r in rows:
        c = {"time": r[0] // 1000, "open": float(r[1]), "high": float(r[2]), "low": float(r[3]),
             "close": float(r[4]), "volume": float(r[5])}
        if len(r) > 9:
            c["buy_volume"] = float(r[9])      # volume acheté « au marché » (taker buy)
        out.append(c)
    return out


def resample(candles, seconds):
    out = []
    for c in candles:
        start = c["time"] - c["time"] % seconds
        if out and out[-1]["time"] == start:
            last = out[-1]
            last["high"] = max(last["high"], c["high"])
            last["low"] = min(last["low"], c["low"])
            last["close"] = c["close"]
            last["volume"] += c["volume"]
            if "buy_volume" in c:
                last["buy_volume"] = last.get("buy_volume", 0.0) + c["buy_volume"]
        else:
            out.append({**c, "time": start})
    return out


def yahoo_candles(symbol, tf):
    interval, period = YAHOO_TF[tf]
    df = yf.Ticker(symbol).history(period=period, interval=interval, auto_adjust=False)
    if df is None or df.empty:
        raise UnknownSymbol("Aucune donnée Yahoo Finance pour ce symbole")
    by_time = {}
    for idx, row in df.iterrows():
        o, h, l, c = (float(row[k]) for k in ("Open", "High", "Low", "Close"))
        if any(math.isnan(x) for x in (o, h, l, c)):
            continue
        volume = float(row.get("Volume", 0) or 0)
        if tf in ("1d", "1w"):   # on garde la date de la place de cotation
            t = int(datetime(idx.year, idx.month, idx.day, tzinfo=timezone.utc).timestamp())
        else:
            t = int(idx.timestamp())
        by_time[t] = {"time": t, "open": o, "high": h, "low": l, "close": c,
                      "volume": 0.0 if math.isnan(volume) else volume}
    candles = [by_time[t] for t in sorted(by_time)]
    return resample(candles, 4 * 3600) if tf == "4h" else candles


def okx_get(path, params):
    try:
        r = http.get("https://www.okx.com" + path, params=params, timeout=8)
        r.raise_for_status()
        j = r.json()
    except Exception as e:
        raise ConnectionError(f"OKX injoignable ({type(e).__name__}). Ouvre /diagnostic pour le détail.")
    if j.get("code") != "0" or not j.get("data"):
        raise ConnectionError(f"OKX : {j.get('msg') or 'aucune donnée'}")
    return j["data"]


def okx_page(instrument, tf, after=None):
    """Jusqu'à 300 bougies, de la plus récente à la plus ancienne."""
    params = {"instId": instrument, "bar": OKX_BARS[tf], "limit": 300}
    if after:
        params["after"] = after
    return [{"time": int(r[0]) // 1000, "open": float(r[1]), "high": float(r[2]), "low": float(r[3]),
             "close": float(r[4]), "volume": float(r[5])} for r in okx_get("/api/v5/market/candles", params)]


def okx_history(instrument, tf):
    out, after = [], None
    for _ in range(4):
        try:
            page = okx_page(instrument, tf, after)
        except ConnectionError:
            if out:            # fin de l'historique disponible
                break
            raise
        out += page
        if len(page) < 300:
            break
        after = page[-1]["time"] * 1000
    return out


def okx_candles(instrument, tf):
    older = cached(("okx-history", instrument, tf), 120.0, lambda: okx_history(instrument, tf))
    merged = {c["time"]: c for c in older + okx_page(instrument, tf)}
    return [merged[t] for t in sorted(merged)][-1000:]


# --------------------------------------------------------------------------- bougies en secondes
class SecondStore:
    """Bougies d'une seconde en mémoire (crypto : Binance, or et argent : OKX), regroupées ensuite en 10/15/30/45 s."""
    KEEP = 20000     # secondes conservées

    def __init__(self, source, symbol):
        self.source, self.symbol = source, symbol
        self.page = 1000 if source == "binance" else 300
        self.rows, self.lock, self.updated, self.covered = {}, threading.Lock(), 0.0, None

    def fetch(self, before=None, history=False):
        """Une page de bougies 1 s, se terminant juste avant `before` (secondes)."""
        if self.source == "binance":
            params = {"symbol": self.symbol, "interval": "1s", "limit": 1000}
            if before:
                params["endTime"] = before * 1000 - 1
            return [(r[0] // 1000, *map(float, r[1:6]), *([float(r[9])] if len(r) > 9 else [])) for r in binance_get("/api/v3/klines", params)]
        params = {"instId": OKX_SYMBOLS[self.symbol], "bar": "1s", "limit": 300}
        if before:
            params["after"] = before * 1000
        path = "/api/v5/market/history-candles" if history else "/api/v5/market/candles"
        return [(int(r[0]) // 1000, *map(float, r[1:6])) for r in okx_get(path, params)]

    def add(self, page):
        for row in page:
            self.rows[row[0]] = row

    def backfill(self, wanted_from):
        ends = list(range(self.covered, wanted_from, -self.page))[:18]     # 18 pages au plus (limite des API)
        if not ends:
            return

        def one(end):
            try:
                return self.fetch(before=end, history=True)
            except Exception:
                return None

        with ThreadPoolExecutor(max_workers=5) as pool:
            for end, page in zip(ends, pool.map(one, ends)):      # de la plus récente à la plus ancienne
                if not page:
                    break                                         # on ne laisse pas de trou dans l'historique
                self.add(page)
                self.covered = min(x[0] for x in page)

    def candles(self, step):
        span = min(400 * step, 5400 if self.source == "okx" else 12000)
        with self.lock:
            if time.time() - self.updated >= 0.8:
                page = self.fetch()
                if not page:
                    raise ConnectionError("Aucune donnée à la seconde pour le moment")
                first = min(x[0] for x in page)
                if self.covered is None or first > max(self.rows) + 1:     # premier appel, ou trop longue absence
                    self.rows, self.covered = {}, first
                self.add(page)
                self.updated = time.time()
            end = max(self.rows)
            if self.covered > end - span + self.page // 2:
                self.backfill(end - span)
            if len(self.rows) > self.KEEP + 1000:
                for t in sorted(self.rows)[:-self.KEEP]:
                    del self.rows[t]
                self.covered = max(self.covered, min(self.rows))
            ordered = [self.rows[t] for t in sorted(self.rows) if t >= self.covered]
        candles = resample([{"time": r[0], "open": r[1], "high": r[2], "low": r[3], "close": r[4], "volume": r[5],
                             **({"buy_volume": r[6]} if len(r) > 6 else {})}
                            for r in ordered], step)
        if len(candles) > 1 and ordered[0][0] % step:     # la toute première bougie est incomplète
            candles = candles[1:]
        return candles[-1000:]


class LiveForex:
    """Forex en secondes sans MT5 : cours publics de Swissquote relevés chaque seconde.
    Il n'y a pas d'historique : les bougies se construisent à partir de l'ouverture du symbole."""
    URL = "https://forex-data-feed.swissquote.com/public-quotes/bboquotes/instrument/{}/{}"
    IDLE = 1800      # arrêt du relevé après 30 minutes sans affichage

    def __init__(self, symbol):
        self.base, self.quote = symbol[:3], symbol[3:6]
        self.ticks, self.lock, self.thread, self.used, self.problem = [], threading.Lock(), None, 0.0, ""

    def read(self):
        try:
            r = http.get(self.URL.format(self.base, self.quote), timeout=6)
            r.raise_for_status()
            entry = r.json()[0]
            price = entry["spreadProfilePrices"][0]
            stamp = entry["ts"] / 1000
            mid = round((float(price["bid"]) + float(price["ask"])) / 2, 6)
        except Exception as e:
            self.problem = f"Cours forex à la seconde injoignables ({type(e).__name__})"
            return
        if time.time() - stamp > 120:
            self.problem = "Marché forex fermé : pas de cours en direct pour le moment"
            return
        self.problem = ""
        with self.lock:
            self.ticks.append((int(time.time()), mid))
            del self.ticks[:-20000]

    def run(self):
        while time.time() - self.used < self.IDLE:
            started = time.time()
            self.read()
            time.sleep(max(0.2, 1.0 - (time.time() - started)))

    def candles(self, step):
        self.used = time.time()
        if self.thread is None or not self.thread.is_alive():
            self.read()
            self.thread = threading.Thread(target=self.run, daemon=True)
            self.thread.start()
        with self.lock:
            ticks = list(self.ticks)
        if not ticks:
            raise ConnectionError(self.problem or "En attente du premier cours…")
        return ticks_to_candles(ticks, step)


def ticks_to_candles(ticks, step):
    """[(heure en secondes, prix)] triés -> bougies. Le volume est le nombre de cotations."""
    out = []
    for t, price in ticks:
        start = t - t % step
        if out and out[-1]["time"] == start:
            c = out[-1]
            c["high"], c["low"] = max(c["high"], price), min(c["low"], price)
            c["close"] = price
            c["volume"] += 1
        else:
            out.append({"time": start, "open": price, "high": price, "low": price, "close": price, "volume": 1.0})
    return out[-1000:]


_stores, _stores_lock = {}, threading.Lock()


def second_candles(symbol, tf):
    source, step = source_of(symbol), SECONDS[tf]
    if source == "mt5":
        return bridge.second_candles(symbol[4:], step)
    if source in ("okx", "binance"):
        make = lambda: SecondStore(source, symbol)
    elif symbol.endswith("=X"):
        make = lambda: LiveForex(symbol)
    else:
        raise UnknownSymbol("Les bougies en secondes n'existent pas pour ce symbole (actions, indices, futures). "
                            "Choisis 1m ou plus.")
    with _stores_lock:
        store = _stores.get(symbol) or _stores.setdefault(symbol, make())
    return store.candles(step)


def get_candles(symbol, tf):
    source = source_of(symbol)
    if tf in SECOND_TF:
        return cached(("c", symbol, tf), 0.8, lambda: second_candles(symbol, tf))
    if source == "mt5":
        return cached(("c", symbol, tf), 0.8, lambda: bridge.candles(symbol[4:], tf))
    if source == "okx":
        return cached(("c", symbol, tf), 1.5, lambda: okx_candles(OKX_SYMBOLS[symbol], tf))
    if source == "binance":
        ttl, loader = 1.0, binance_candles
    else:
        ttl, loader = (5.0 if symbol.endswith("=X") else 10.0), yahoo_candles
    candles = cached(("c", symbol, tf), ttl, lambda: loader(symbol, tf))
    if not candles:
        raise UnknownSymbol("Aucune donnée pour ce symbole")
    return candles


# --------------------------------------------------------------------------- indicateurs
def sma(values, n):
    out, total = [None] * len(values), 0.0
    for i, v in enumerate(values):
        total += v
        if i >= n:
            total -= values[i - n]
        if i >= n - 1:
            out[i] = total / n
    return out


def ema(values, n):
    out = [None] * len(values)
    if len(values) < n:
        return out
    k, prev = 2 / (n + 1), sum(values[:n]) / n
    out[n - 1] = prev
    for i in range(n, len(values)):
        prev = values[i] * k + prev * (1 - k)
        out[i] = prev
    return out


def bollinger(values, n=20, mult=2.0):
    mid = sma(values, n)
    up, low = [None] * len(values), [None] * len(values)
    for i in range(n - 1, len(values)):
        sd = math.sqrt(sum((x - mid[i]) ** 2 for x in values[i - n + 1:i + 1]) / n)
        up[i], low[i] = mid[i] + mult * sd, mid[i] - mult * sd
    return up, mid, low


def rsi(values, n=14):
    out = [None] * len(values)
    if len(values) <= n:
        return out
    diffs = [b - a for a, b in zip(values, values[1:])]
    gain = sum(max(d, 0) for d in diffs[:n]) / n
    loss = sum(max(-d, 0) for d in diffs[:n]) / n

    def value():
        if loss == 0:
            return 100.0 if gain > 0 else 50.0
        return 100 - 100 / (1 + gain / loss)

    out[n] = value()
    for i in range(n, len(diffs)):
        gain = (gain * (n - 1) + max(diffs[i], 0)) / n
        loss = (loss * (n - 1) + max(-diffs[i], 0)) / n
        out[i + 1] = value()
    return out


def macd(values, fast=12, slow=26, signal=9):
    f, s = ema(values, fast), ema(values, slow)
    line = [a - b if a is not None and b is not None else None for a, b in zip(f, s)]
    valid = [x for x in line if x is not None]
    sig = [None] * (len(line) - len(valid)) + ema(valid, signal)
    hist = [a - b if a is not None and b is not None else None for a, b in zip(line, sig)]
    return line, sig, hist


def vwap(candles):
    """VWAP remis à zéro chaque jour (UTC)."""
    out, day, pv, vol = [], None, 0.0, 0.0
    for c in candles:
        d = c["time"] // 86400
        if d != day:
            day, pv, vol = d, 0.0, 0.0
        pv += (c["high"] + c["low"] + c["close"]) / 3 * c["volume"]
        vol += c["volume"]
        out.append(pv / vol if vol else None)
    return out


def heikin_ashi(candles):
    out = []
    for c in candles:
        close = (c["open"] + c["high"] + c["low"] + c["close"]) / 4
        open_ = (out[-1]["open"] + out[-1]["close"]) / 2 if out else (c["open"] + c["close"]) / 2
        out.append({"time": c["time"], "open": open_, "close": close,
                    "high": max(c["high"], open_, close), "low": min(c["low"], open_, close)})
    return out


def volume_profile(candles, bins=48, value_area=0.70):
    """Profil de volume : POC, VAH, VAL. Le volume de chaque bougie est réparti sur son range."""
    if not candles:
        return None
    lo = min(c["low"] for c in candles)
    hi = max(c["high"] for c in candles)
    total = sum(c["volume"] for c in candles)
    if total <= 0 or hi <= lo:
        return None
    step = (hi - lo) / bins
    rows = [0.0] * bins
    for c in candles:
        first = min(int((c["low"] - lo) / step), bins - 1)
        last = min(int((c["high"] - lo) / step), bins - 1)
        rng = c["high"] - c["low"]
        if rng <= 0 or first == last:
            rows[first] += c["volume"]
            continue
        for i in range(first, last + 1):
            overlap = min(c["high"], lo + (i + 1) * step) - max(c["low"], lo + i * step)
            rows[i] += c["volume"] * max(overlap, 0) / rng
    poc = max(range(bins), key=rows.__getitem__)
    a = b = poc
    area, target = rows[poc], sum(rows) * value_area
    while area < target and (a > 0 or b < bins - 1):
        below = rows[a - 1] if a > 0 else -1
        above = rows[b + 1] if b < bins - 1 else -1
        if above >= below:
            b += 1
            area += rows[b]
        else:
            a -= 1
            area += rows[a]
    return {"low": lo, "step": step, "rows": rows, "poc": lo + (poc + 0.5) * step,
            "vah": lo + (b + 1) * step, "val": lo + a * step}


def volume_indicators(candles, p):
    """Delta (réel si la source donne le volume acheteur, sinon estimé), CVD, OBV, A/D, CMF, MFI, oscillateur, Force Index."""
    n = len(candles)
    vol = [c["volume"] for c in candles]
    empty = {k: [None] * n for k in ("vol_ma", "delta", "cvd", "obv", "ad", "cmf", "mfi", "vol_osc", "force")}
    if n == 0 or not any(vol):
        return empty
    delta, clv = [], []
    for c in candles:
        rng = c["high"] - c["low"]
        buy = c["buy_volume"] if "buy_volume" in c else (c["volume"] * (c["close"] - c["low"]) / rng if rng > 0 else c["volume"] / 2)
        delta.append(2 * buy - c["volume"])
        clv.append(((c["close"] - c["low"]) - (c["high"] - c["close"])) / rng if rng > 0 else 0.0)
    cvd, obv, ad, total, running, flow = [], [], [], 0.0, 0.0, 0.0
    for i, c in enumerate(candles):
        total += delta[i]
        cvd.append(total)
        if i:
            running += vol[i] if c["close"] > candles[i - 1]["close"] else -vol[i] if c["close"] < candles[i - 1]["close"] else 0
        obv.append(running)
        flow += clv[i] * vol[i]
        ad.append(flow)
    typical = [(c["high"] + c["low"] + c["close"]) / 3 for c in candles]
    pos, neg = [0.0] * n, [0.0] * n
    for i in range(1, n):
        raw = typical[i] * vol[i]
        if typical[i] > typical[i - 1]:
            pos[i] = raw
        elif typical[i] < typical[i - 1]:
            neg[i] = raw
    mfi, cmf = [None] * n, [None] * n
    k = p["mfi"]
    for i in range(k, n):
        a, b = sum(pos[i - k + 1:i + 1]), sum(neg[i - k + 1:i + 1])
        mfi[i] = 50.0 if a + b == 0 else 100.0 if b == 0 else 100 - 100 / (1 + a / b)
    k = p["cmf"]
    for i in range(k - 1, n):
        v = sum(vol[i - k + 1:i + 1])
        cmf[i] = sum(clv[j] * vol[j] for j in range(i - k + 1, i + 1)) / v if v else None
    fast, slow = sma(vol, 5), sma(vol, 10)
    osc = [(f - s) / s * 100 if f is not None and s else None for f, s in zip(fast, slow)]
    moves = [0.0] + [vol[i] * (candles[i]["close"] - candles[i - 1]["close"]) for i in range(1, n)]
    return {"vol_ma": sma(vol, p["vol_ma"]), "delta": delta, "cvd": cvd, "obv": obv, "ad": ad, "cmf": cmf, "mfi": mfi,
            "vol_osc": osc, "force": ema(moves, p["force"])}


def indicators(candles, tf, p=PERIODS):
    close = [c["close"] for c in candles]
    bb_up, bb_mid, bb_low = bollinger(close, p["bb"], p["bbm"])
    line, signal, hist = macd(close, p["macd_fast"], p["macd_slow"], p["macd_signal"])
    return {
        "sma20": sma(close, p["sma20"]), "sma50": sma(close, p["sma50"]), "sma200": sma(close, p["sma200"]),
        "ema9": ema(close, p["ema9"]), "ema21": ema(close, p["ema21"]),
        "bb_up": bb_up, "bb_mid": bb_mid, "bb_low": bb_low,
        "vwap": vwap(candles) if tf not in ("1d", "1w") else [None] * len(candles),
        "rsi": rsi(close, p["rsi"]), "macd": line, "macd_signal": signal, "macd_hist": hist,
        **volume_indicators(candles, p),
    }


# --------------------------------------------------------------------------- MetaTrader 5
class TradeError(Exception):
    pass


class MT5Bridge:
    """Se branche sur un terminal MetaTrader 5 déjà ouvert. Les ordres ne partent que si le trading est activé à la main."""
    TF = {"1m": "TIMEFRAME_M1", "5m": "TIMEFRAME_M5", "15m": "TIMEFRAME_M15", "30m": "TIMEFRAME_M30",
          "1h": "TIMEFRAME_H1", "4h": "TIMEFRAME_H4", "1d": "TIMEFRAME_D1", "1w": "TIMEFRAME_W1"}
    ORDERS = {2: "BUY LIMIT", 3: "SELL LIMIT", 4: "BUY STOP", 5: "SELL STOP", 6: "BUY STOP LIMIT", 7: "SELL STOP LIMIT"}

    def __init__(self):
        self.lock = threading.RLock()
        self.connected = False
        self.error = ""
        self.symbols = {}      # NOM EN MAJUSCULES -> informations du symbole
        self.offset = None     # décalage de l'heure du serveur du broker par rapport à UTC (secondes)
        self.last_tick = {}
        self.trading = False   # ordres autorisés (à activer à la main, jamais mémorisé)
        self.allow_live = False

    def _missing(self):
        self.error = "Module absent. Ferme le terminal, tape : python -m pip install MetaTrader5 puis relance."
        return False

    def _ready(self):
        self.symbols = {x.name.upper(): x for x in (mt5.symbols_get() or [])}
        self.connected, self.error, self.offset, self.last_tick = True, "", None, {}
        return True

    def _fail(self, message):
        self.connected, self.symbols = False, {}
        self.error = f"{message} {mt5.last_error()}"
        return False

    def connect(self):
        """Utilise le compte déjà ouvert dans MetaTrader 5."""
        with self.lock:
            if mt5 is None:
                return self._missing()
            if not mt5.initialize(timeout=30000) or mt5.account_info() is None:
                return self._fail("Aucun compte disponible. Vérifie que MetaTrader 5 est installé et connecté.")
            return self._ready()

    def login(self, login, password, server):
        """Connecte n'importe quel compte MT5. Le mot de passe n'est ni conservé ni écrit par le terminal."""
        with self.lock:
            if mt5 is None:
                return self._missing()
            refused = ("Connexion refusée. Vérifie le numéro, le mot de passe, le nom exact du serveur, "
                       "et que MetaTrader 5 est installé.")
            if mt5.initialize(timeout=30000):
                if not mt5.login(login, password=password, server=server, timeout=30000):
                    return self._fail(refused)
            elif not mt5.initialize(login=login, password=password, server=server, timeout=30000):
                return self._fail(refused)
            return self._ready()

    def disconnect(self):
        with self.lock:
            if mt5 is not None and self.connected:
                mt5.shutdown()
            self.connected, self.symbols, self.error, self.offset = False, {}, "", None
            self.trading = self.allow_live = False

    def find(self, wanted):
        """Nom exact chez le broker, sinon variante avec suffixe (XAUUSD -> XAUUSDm, GOLD...)."""
        if not self.connected:
            return None
        w = wanted.strip().upper()
        for name in (w, {"XAUUSD": "GOLD", "GOLD": "XAUUSD"}.get(w)):
            if name in self.symbols:
                return self.symbols[name].name
        if len(w) >= 6:
            close = sorted((k for k in self.symbols if k.startswith(w) and len(k) - len(w) <= 4), key=len)
            if close:
                return self.symbols[close[0]].name
        return None

    def search(self, query, limit=6):
        if not self.connected:
            return []
        q = query.upper()
        hits = sorted((k for k, x in self.symbols.items() if q in k or q in x.description.upper()),
                      key=lambda k: (not k.startswith(q), len(k)))
        return [{"symbol": "MT5:" + self.symbols[k].name, "name": "MT5 · " + self.symbols[k].description}
                for k in hits[:limit]]

    def info(self, name):
        return self.symbols.get(name.upper())

    def _detect_offset(self, name):
        tick = mt5.symbol_info_tick(name)
        if not tick:
            return
        previous, self.last_tick[name] = self.last_tick.get(name), tick.time
        if previous is None or tick.time == previous:      # marché inactif : on ne peut rien déduire
            return
        diff = tick.time - time.time()
        rounded = round(diff / 1800) * 1800
        if abs(diff - rounded) < 90 and abs(rounded) <= 14 * 3600:
            self.offset = rounded

    def candles(self, name, tf):
        with self.lock:
            mt5.symbol_select(name, True)
            rates = mt5.copy_rates_from_pos(name, getattr(mt5, self.TF[tf]), 0, 1000)
            if rates is None or len(rates) == 0:
                raise ConnectionError(f"MT5 n'a pas renvoyé de données {mt5.last_error()}")
            self._detect_offset(name)
            shift = 0 if tf in ("1d", "1w") else (self.offset or 0)
            return [{"time": int(r["time"]) - shift, "open": float(r["open"]), "high": float(r["high"]),
                     "low": float(r["low"]), "close": float(r["close"]), "volume": float(r["tick_volume"])}
                    for r in rates]

    def second_candles(self, name, step):
        """Bougies en secondes construites avec les ticks de MT5 (prix bid, comme les graphiques MT5)."""
        with self.lock:
            mt5.symbol_select(name, True)
            tick = mt5.symbol_info_tick(name)
            if not tick or not tick.time:
                raise ConnectionError(f"MT5 n'a pas renvoyé de prix {mt5.last_error()}")
            self._detect_offset(name)
            end = int(tick.time) + 1
            ticks = mt5.copy_ticks_range(name, end - min(500 * step, 14400), end, mt5.COPY_TICKS_ALL)
            if ticks is None or len(ticks) == 0:
                raise ConnectionError(f"MT5 n'a pas renvoyé de ticks {mt5.last_error()}")
            shift = self.offset or 0
            return ticks_to_candles([(int(t["time"]) - shift, float(t["bid"] or t["last"]))
                                     for t in ticks if t["bid"] or t["last"]], step)

    # ---- ordres : seulement si le trading a été activé, jamais sur un compte réel sans autorisation explicite
    def set_trading(self, enabled, allow_live):
        with self.lock:
            if not self.connected:
                raise TradeError("MetaTrader 5 n'est pas connecté.")
            self.trading, self.allow_live = bool(enabled), bool(allow_live)
            return "Trading activé" if self.trading else "Trading désactivé"

    def _guard(self):
        if mt5 is None or not self.connected:
            raise TradeError("MetaTrader 5 n'est pas connecté.")
        if not self.trading:
            raise TradeError("Le trading est désactivé : active-le dans « Trader ».")
        a = mt5.account_info()
        if a is None:
            raise TradeError("Compte MT5 indisponible.")
        if a.trade_mode != 0 and not self.allow_live:
            raise TradeError("Compte réel : coche d'abord « Autoriser aussi ce compte RÉEL ».")

    def _send(self, request):
        result = mt5.order_send(request)
        if result is None:
            raise TradeError(f"MT5 n'a pas répondu {mt5.last_error()}")
        if result.retcode not in (getattr(mt5, "TRADE_RETCODE_DONE", 10009), getattr(mt5, "TRADE_RETCODE_DONE_PARTIAL", 10010)):
            raise TradeError(f"Refusé par le broker : {result.comment} (code {result.retcode})")
        return result

    @staticmethod
    def _filling(info):
        if info.filling_mode & 1:
            return mt5.ORDER_FILLING_FOK
        return mt5.ORDER_FILLING_IOC if info.filling_mode & 2 else mt5.ORDER_FILLING_RETURN

    def order(self, name, side, volume, sl, tp):
        with self.lock:
            self._guard()
            if side not in ("buy", "sell"):
                raise TradeError("Sens invalide.")
            info = mt5.symbol_info(name)
            if info is None:
                raise TradeError("Symbole inconnu chez le broker.")
            mt5.symbol_select(name, True)
            step = info.volume_step or 0.01
            volume = round(round(volume / step) * step, 8)
            if not (info.volume_min <= volume <= info.volume_max):
                raise TradeError(f"Volume refusé : entre {info.volume_min} et {info.volume_max} lots (pas {step}).")
            tick = mt5.symbol_info_tick(name)
            if not tick or not tick.ask or not tick.bid:
                raise TradeError("Pas de prix pour ce symbole (marché fermé ?).")
            buy = side == "buy"
            price = tick.ask if buy else tick.bid
            if sl and (sl >= price if buy else sl <= price):
                raise TradeError("Stop loss du mauvais côté du prix.")
            if tp and (tp <= price if buy else tp >= price):
                raise TradeError("Take profit du mauvais côté du prix.")
            self._send({"action": mt5.TRADE_ACTION_DEAL, "symbol": name, "volume": volume, "price": price,
                        "type": mt5.ORDER_TYPE_BUY if buy else mt5.ORDER_TYPE_SELL, "sl": float(sl or 0), "tp": float(tp or 0),
                        "deviation": 20, "magic": 20261214, "comment": "Chakrounview", "type_time": mt5.ORDER_TIME_GTC,
                        "type_filling": self._filling(info)})
            return f"{'Achat' if buy else 'Vente'} {volume} {name} exécuté à {price}"

    def _position(self, ticket):
        found = mt5.positions_get(ticket=int(ticket))
        if not found:
            raise TradeError("Position introuvable (déjà fermée ?).")
        return found[0]

    def modify(self, ticket, sl, tp):
        with self.lock:
            self._guard()
            pos = self._position(ticket)
            self._send({"action": mt5.TRADE_ACTION_SLTP, "position": pos.ticket, "symbol": pos.symbol,
                        "sl": float(sl or 0), "tp": float(tp or 0)})
            return "SL/TP mis à jour"

    def close(self, ticket):
        with self.lock:
            self._guard()
            pos = self._position(ticket)
            tick = mt5.symbol_info_tick(pos.symbol)
            info = mt5.symbol_info(pos.symbol)
            if not tick or info is None:
                raise TradeError("Pas de prix pour fermer cette position.")
            buying = pos.type == 0     # position achetée -> on revend
            self._send({"action": mt5.TRADE_ACTION_DEAL, "symbol": pos.symbol, "volume": pos.volume, "position": pos.ticket,
                        "type": mt5.ORDER_TYPE_SELL if buying else mt5.ORDER_TYPE_BUY, "price": tick.bid if buying else tick.ask,
                        "deviation": 20, "magic": 20261214, "comment": "Chakrounview", "type_time": mt5.ORDER_TIME_GTC,
                        "type_filling": self._filling(info)})
            return "Position fermée"

    def book(self, name):
        """Profondeur de marché du broker (beaucoup de brokers forex ne la fournissent pas)."""
        with self.lock:
            nothing = ConnectionError("Ton broker ne fournit pas la profondeur de marché pour ce symbole.")
            mt5.symbol_select(name, True)
            if not hasattr(mt5, "market_book_add") or not mt5.market_book_add(name):
                raise nothing
            items = mt5.market_book_get(name)
            if not items:
                raise nothing
            bids = sorted(([float(i.price), float(i.volume_dbl or i.volume)] for i in items if i.type == 2), reverse=True)
            asks = sorted([float(i.price), float(i.volume_dbl or i.volume)] for i in items if i.type == 1)
            if not bids or not asks:
                raise nothing
            return bids, asks

    def quote(self, name):
        with self.lock:
            mt5.symbol_select(name, True)
            tick = mt5.symbol_info_tick(name)
            days = mt5.copy_rates_from_pos(name, mt5.TIMEFRAME_D1, 0, 2)
            if days is None or len(days) == 0:
                raise ConnectionError("Pas de prix MT5")
            self._detect_offset(name)
            price = float(tick.bid if tick and tick.bid else days[-1]["close"])
            prev = float(days[-2]["close"] if len(days) > 1 else days[-1]["open"])
            return {"price": price, "change": (price / prev - 1) * 100 if prev else 0.0}

    def account(self):
        with self.lock:
            if not self.connected:
                return {"connected": False, "error": self.error}
            terminal, a = mt5.terminal_info(), mt5.account_info()
            if terminal is None or a is None:
                self.connected, self.error = False, "Connexion à MetaTrader 5 perdue."
                return {"connected": False, "error": self.error}
            positions = [{"ticket": x.ticket, "symbol": "MT5:" + x.symbol, "side": "buy" if x.type == 0 else "sell", "volume": x.volume,
                          "open": x.price_open, "sl": x.sl, "tp": x.tp, "profit": x.profit}
                         for x in (mt5.positions_get() or [])]
            orders = [{"symbol": "MT5:" + x.symbol, "type": self.ORDERS.get(x.type, "ORDRE"),
                       "volume": x.volume_current, "price": x.price_open} for x in (mt5.orders_get() or [])]
            return {"connected": True, "login": a.login, "online": bool(terminal.connected), "broker": a.company, "server": a.server,
                    "demo": a.trade_mode == 0, "currency": a.currency, "balance": a.balance, "equity": a.equity,
                    "margin_free": a.margin_free, "profit": a.profit, "positions": positions, "orders": orders,
                    "trading": {"enabled": self.trading, "allow_live": self.allow_live}}


bridge = MT5Bridge()


# --------------------------------------------------------------------------- compte Binance
class BinanceAccount:
    """Compte Binance en LECTURE SEULE. Les clés restent en mémoire : rien n'est écrit sur le disque."""
    BASE = "https://api.binance.com"

    def __init__(self):
        self.key = self.secret = None
        self.skew, self.warning = 0, ""

    def _signed(self, path, key, secret):
        query = urlencode({"recvWindow": 10000, "timestamp": int(time.time() * 1000) + self.skew})
        signature = hmac.new(secret.encode(), query.encode(), hashlib.sha256).hexdigest()
        try:
            r = http.get(f"{self.BASE}{path}?{query}&signature={signature}", headers={"X-MBX-APIKEY": key}, timeout=10)
        except Exception:
            raise ConnectionError("Binance injoignable")
        try:
            body = r.json()
        except ValueError:
            body = {}
        if r.status_code != 200:
            raise PermissionError(f"Binance : {body.get('msg') or r.status_code}")
        return body

    def login(self, key, secret):
        try:
            server_time = http.get(self.BASE + "/api/v3/time", timeout=8).json()["serverTime"]
        except Exception:
            raise ConnectionError("Binance injoignable")
        self.skew = server_time - int(time.time() * 1000)
        self._signed("/api/v3/account", key, secret)          # échoue si les clés sont mauvaises
        warning = ""
        try:
            rights = self._signed("/sapi/v1/account/apiRestrictions", key, secret)
            if rights.get("enableWithdrawals") or rights.get("enableSpotAndMarginTrading"):
                warning = "Cette clé permet des ordres ou des retraits. Crée plutôt une clé en lecture seule."
        except Exception:
            pass
        self.key, self.secret, self.warning = key, secret, warning

    def logout(self):
        self.key = self.secret = None
        self.warning = ""

    def account(self):
        key, secret = self.key, self.secret
        if not key or not secret:
            return {"connected": False}
        try:
            data = cached(("binance-account", key), 15.0, lambda: self._signed("/api/v3/account", key, secret))
            prices = cached(("binance-prices",), 15.0, lambda: {
                x["symbol"]: float(x["price"]) for x in binance_get("/api/v3/ticker/price", {})})
        except Exception as e:
            return {"connected": True, "error": str(e), "balances": [], "warning": self.warning}
        balances = []
        for b in data.get("balances", []):
            amount = float(b["free"]) + float(b["locked"])
            if amount <= 0:
                continue
            price = 1.0 if b["asset"] in ("USDT", "USDC", "FDUSD") else prices.get(b["asset"] + "USDT")
            balances.append({"asset": b["asset"], "amount": amount, "value": amount * price if price else None})
        balances.sort(key=lambda x: x["value"] or 0, reverse=True)
        return {"connected": True, "error": "", "balances": balances, "warning": self.warning,
                "total": sum(x["value"] or 0 for x in balances)}


binance_account = BinanceAccount()


# --------------------------------------------------------------------------- serveur
app = Flask(__name__)


def error(message, code):
    return jsonify({"error": message}), code


@app.before_request
def local_only():
    # protège les données du compte : seules les pages locales peuvent interroger le terminal
    if request.host.split(":")[0] not in ("127.0.0.1", "localhost"):
        return error("Accès refusé", 403)


def read_periods():
    periods = {}
    for key, default in PERIODS.items():
        if key == "bbm":
            v = request.args.get(key, default, type=float)
            periods[key] = min(max(v, 0.5), 5.0) if math.isfinite(v) else default
        else:
            periods[key] = min(max(request.args.get(key, default, type=int), 2), 500)
    return periods


@app.get("/api/candles")
def api_candles():
    tf = request.args.get("tf", "15m")
    if tf not in TIMEFRAMES:
        return error("Timeframe invalide", 400)
    try:
        symbol = normalize(request.args.get("symbol", "BTCUSDT"))
        candles = get_candles(symbol, tf)
    except UnknownSymbol as e:
        return error(str(e), 404)
    except Exception as e:
        return error(f"Données indisponibles : {e}", 502)
    tail = request.args.get("tail", type=int)
    cut = slice(-tail, None) if tail and tail > 0 else slice(None)
    profile_len = max(20, min(request.args.get("vp", 200, type=int), 1000))
    mt = symbol.startswith("MT5:")
    info = bridge.info(symbol[4:]) if mt else None
    closes_at = candles[-1]["time"] + SECONDS[tf]
    if mt and tf in ("1d", "1w"):
        closes_at -= bridge.offset or 0
    return jsonify({
        "symbol": symbol,
        "name": info.description if info else display_name(symbol),
        "source": "swissquote" if tf in SECOND_TF and symbol.endswith("=X") else source_of(symbol),
        "digits": info.digits if info else None,
        "closes_at": closes_at,
        "shift": (bridge.offset or 0) if mt else 0,
        "offset_known": bridge.offset is not None,
        "delta_real": bool(candles) and all("buy_volume" in c for c in candles),
        "candles": candles[cut],
        "ha": heikin_ashi(candles)[cut],
        "ind": {k: v[cut] for k, v in indicators(candles, tf, read_periods()).items()},
        "profile": volume_profile(candles[-profile_len:]),
    })


_last_quote = {}


def fetch_quote(symbol):
    source = source_of(symbol)
    if source == "mt5":
        return bridge.quote(symbol[4:])
    if source == "okx":
        d = okx_get("/api/v5/market/ticker", {"instId": OKX_SYMBOLS[symbol]})[0]
        price, opened = float(d["last"]), float(d["open24h"])
        return {"price": price, "change": (price / opened - 1) * 100 if opened else 0.0}
    if source == "binance":
        d = binance_get("/api/v3/ticker/24hr", {"symbol": symbol})
        return {"price": float(d["lastPrice"]), "change": float(d["priceChangePercent"])}
    closes = yf.Ticker(symbol).history(period="5d", interval="1d", auto_adjust=False)["Close"].dropna()
    price = float(closes.iloc[-1])
    prev = float(closes.iloc[-2]) if len(closes) > 1 else price
    return {"price": price, "change": (price / prev - 1) * 100 if prev else 0.0}


def one_quote(symbol):
    source = source_of(symbol)
    ttl = {"mt5": 1.0, "okx": 3.0, "binance": 3.0}.get(source, 30.0 if symbol.endswith("=X") else 60.0)   # Yahoo limite le nombre de requêtes

    def load():
        try:
            _last_quote[symbol] = fetch_quote(symbol)
            return _last_quote[symbol]
        except Exception:     # on garde le dernier prix connu, et on ne réessaie qu'après le délai
            old = _last_quote.get(symbol)
            return {**old, "stale": True} if old else None

    return cached(("q", symbol), ttl, load)


@app.get("/api/quotes")
def api_quotes():
    result, wanted = {}, {}
    for raw in request.args.get("symbols", "").split(",")[:40]:
        if not raw:
            continue
        try:
            wanted[raw] = normalize(raw)
        except UnknownSymbol as e:
            result[raw] = {"error": str(e)}
    with ThreadPoolExecutor(max_workers=4) as pool:
        for (raw, symbol), q in zip(wanted.items(), pool.map(one_quote, wanted.values())):
            info = bridge.info(symbol[4:]) if symbol.startswith("MT5:") else None
            result[raw] = {**(q or {"error": "Prix indisponible pour le moment"}),
                           "name": info.description if info else display_name(symbol)}
    return jsonify(result)


NO_FLOW = ("Pas de flux d'ordres public pour ce marché (forex, actions, indices). Le carnet et les gros ordres existent "
           "pour la crypto (Binance), l'or et l'argent (OKX) ; avec MT5, seulement la profondeur si ton broker la donne.")


def split_pair(symbol):
    m = re.fullmatch(r"([A-Z0-9]{2,15}?)(USDT|USDC|FDUSD|EUR|BTC)", symbol)
    return (m.group(1), m.group(2)) if m else (symbol, "")


def okx_ctval(instrument):
    """Quantité d'or / d'argent représentée par un contrat OKX."""
    try:
        return cached(("ctval", instrument), 3600.0,
                      lambda: float(okx_get("/api/v5/public/instruments", {"instType": "SWAP", "instId": instrument})[0]["ctVal"]))
    except Exception:
        return {"XAU-USDT-SWAP": 0.001, "XAG-USDT-SWAP": 0.05}.get(instrument, 1.0)


def order_book(symbol):
    source = source_of(symbol)
    if source == "binance":
        d = binance_get("/api/v3/depth", {"symbol": symbol, "limit": 50})
        return {"bids": [[float(a), float(b)] for a, b in d["bids"]], "asks": [[float(a), float(b)] for a, b in d["asks"]],
                "unit": split_pair(symbol)[0]}
    if source == "okx":
        inst = OKX_SYMBOLS[symbol]
        ct = okx_ctval(inst)
        d = okx_get("/api/v5/market/books", {"instId": inst, "sz": 50})[0]
        return {"bids": [[float(r[0]), float(r[1]) * ct] for r in d["bids"]],
                "asks": [[float(r[0]), float(r[1]) * ct] for r in d["asks"]], "unit": symbol[:3]}
    if source == "mt5":
        bids, asks = bridge.book(symbol[4:])
        return {"bids": bids, "asks": asks, "unit": "lots"}
    raise UnknownSymbol(NO_FLOW)


FLOW_CAP = 300_000          # trades gardés en mémoire par marché
FLOW_GAP_MS = 30            # exécutions du même sens espacées de moins de 30 ms = un seul ordre


def flow_source(symbol):
    source = source_of(symbol)
    if source not in ("binance", "okx"):
        raise UnknownSymbol("Gros ordres et footprint indisponibles : " + NO_FLOW)
    return source


def raw_trades(symbol, mode, ref=None):
    """Exécutions réelles (une par ligne) : (id, ms, prix, quantité de base, sens de l'agresseur 1=achat 0=vente).
    mode : 'latest' (les plus récentes), 'after' (plus récentes que ref), 'before' (plus anciennes que ref)."""
    source = flow_source(symbol)
    if source == "binance":
        if mode == "latest":
            params = {"symbol": symbol, "limit": 1000}
        elif mode == "after":
            params = {"symbol": symbol, "limit": 1000, "fromId": ref + 1}
        else:
            start = max(ref - 1000, 0)
            if ref <= 0:
                return [], 1000
            params = {"symbol": symbol, "limit": min(1000, ref - start), "fromId": start}
        rows = binance_get("/api/v3/aggTrades", params)      # une ligne = un ordre agressif à un prix, sens exact (m)
        return [(int(r["a"]), int(r["T"]), float(r["p"]), float(r["q"]), 0 if r["m"] else 1) for r in rows], 1000
    inst = OKX_SYMBOLS[symbol]
    ct = okx_ctval(inst)
    if mode == "before":
        rows = okx_get("/api/v5/market/history-trades", {"instId": inst, "type": 1, "after": ref, "limit": 100})
        page = 100
    else:
        rows = okx_get("/api/v5/market/trades", {"instId": inst, "limit": 500})
        page = 500
    return [(int(r["tradeId"]), int(r["ts"]), float(r["px"]), float(r["sz"]) * ct, 1 if r["side"] == "buy" else 0)
            for r in rows], page


class Tape:
    """Historique des exécutions d'un marché : alimente les gros ordres et le footprint."""

    def __init__(self, symbol):
        self.symbol = symbol
        self.lock = threading.Lock()
        self.rows = {}                  # id -> (ms, prix, quantité, sens)
        self.quote = split_pair(symbol)[1] if source_of(symbol) == "binance" else "USDT"
        self.newest = None
        self.oldest = None
        self.want_ms = 0
        self.filling = False
        self.exhausted = False
        self.err = ""

    def add(self, rows):
        with self.lock:
            for i, t, p, q, side in rows:
                self.rows[i] = (t, p, q, side)
            if rows:
                ids = [r[0] for r in rows]
                self.newest = max(ids) if self.newest is None else max(self.newest, max(ids))
                self.oldest = min(ids) if self.oldest is None else min(self.oldest, min(ids))
            if len(self.rows) > FLOW_CAP * 1.1:
                for k in sorted(self.rows)[:len(self.rows) - FLOW_CAP]:
                    del self.rows[k]
                self.oldest = min(self.rows)
                self.exhausted = True       # on ne remonte plus : la mémoire est pleine

    def covered_from(self):
        with self.lock:
            return self.rows[self.oldest][0] if self.oldest is not None and self.oldest in self.rows else None

    def refresh(self):
        """Récupère les nouvelles exécutions depuis le dernier appel, sans trou."""
        if self.newest is None:
            self.add(raw_trades(self.symbol, "latest")[0])
            return
        for _ in range(8):
            rows, page = raw_trades(self.symbol, "after", self.newest)
            self.add(rows)
            if len(rows) < page or source_of(self.symbol) == "okx":
                break

    def want(self, since_ms):
        """Demande de couvrir au moins depuis since_ms : remonte l'historique en arrière-plan."""
        cov = self.covered_from()
        if self.filling:
            self.want_ms = min(self.want_ms, since_ms)
            return
        if cov is not None and cov <= since_ms or self.exhausted:
            return
        self.want_ms = since_ms
        self.filling = True
        threading.Thread(target=self._fill, daemon=True).start()

    def _fill(self):
        pages = 0
        try:
            while pages < 600 and not self.exhausted and len(self.rows) < FLOW_CAP * 0.95:
                cov = self.covered_from()
                if cov is None or cov <= self.want_ms:
                    break
                rows, page = raw_trades(self.symbol, "before", self.oldest)
                if not rows:
                    self.exhausted = True
                    break
                self.add(rows)
                pages += 1
                time.sleep(0.12 if source_of(self.symbol) == "okx" else 0.05)
            self.err = ""
        except Exception as e:
            self.err = str(e)
        finally:
            self.filling = False

    def snapshot(self, since_ms=0):
        with self.lock:
            return sorted((i, *v) for i, v in self.rows.items() if v[0] >= since_ms)


_tapes, _tapes_lock = {}, threading.Lock()


def tape_of(symbol):
    flow_source(symbol)
    with _tapes_lock:
        if symbol not in _tapes:
            _tapes[symbol] = Tape(symbol)
        return _tapes[symbol]


def live_tape(symbol):
    tape = tape_of(symbol)
    cached(("tape", symbol), 0.8, lambda: tape.refresh() or True)
    return tape


def merge_orders(snapshot):
    """Regroupe les exécutions consécutives du même sens (balayage du carnet) en un seul ordre."""
    out, cur = [], None
    for i, t, p, q, side in snapshot:
        if cur and cur["side"] == side and t - cur["last"] <= FLOW_GAP_MS:
            cur["q"] += q
            cur["value"] += p * q
            cur["n"] += 1
            cur["last"] = t
            cur["lo"], cur["hi"] = min(cur["lo"], p), max(cur["hi"], p)
        else:
            cur = {"id": i, "t": t, "last": t, "side": side, "q": q, "value": p * q, "n": 1, "lo": p, "hi": p}
            out.append(cur)
    for o in out:
        o["p"] = o["value"] / o["q"] if o["q"] else o["lo"]
        o["side"] = "buy" if o["side"] else "sell"
        del o["last"]
    return out


@app.get("/api/ohlcv")
def api_ohlcv():
    tf = request.args.get("tf", "15m")
    if tf not in TIMEFRAMES:
        return error("Timeframe invalide", 400)
    try:
        symbol = normalize(request.args.get("symbol", "BTCUSDT"))
        candles = get_candles(symbol, tf)
    except UnknownSymbol as e:
        return error(str(e), 404)
    except Exception as e:
        return error(f"Données indisponibles : {e}", 502)
    return jsonify({"symbol": symbol, "tf": tf, "candles": candles[-1000:]})


@app.get("/api/book")
def api_book():
    try:
        symbol = normalize(request.args.get("symbol", ""))
        book = cached(("book", symbol), 0.8, lambda: order_book(symbol))
    except UnknownSymbol as e:
        return error(str(e), 404)
    except Exception as e:
        return error(f"Carnet indisponible : {e}", 502)
    return jsonify({**book, "symbol": symbol})


@app.get("/api/trades")
def api_trades():
    since = request.args.get("since", 0, type=int)
    minimum = request.args.get("min", 0.0, type=float)
    back = min(max(request.args.get("back", 0, type=int), 0), 1440)       # minutes d'historique voulues
    if not math.isfinite(minimum) or minimum < 0:
        minimum = 0.0
    try:
        symbol = normalize(request.args.get("symbol", ""))
        tape = live_tape(symbol)
        if back:
            tape.want(int(time.time() * 1000) - back * 60000)
    except UnknownSymbol as e:
        return error(str(e), 404)
    except Exception as e:
        return error(f"Gros ordres indisponibles : {e}", 502)
    recent = tape.snapshot(0)
    sizes = sorted(o["value"] for o in merge_orders(recent[-30000:]))
    auto = sizes[min(len(sizes) - 1, int(len(sizes) * 0.99))] if sizes else 0.0
    threshold = minimum or auto
    orders = [o for o in merge_orders([r for r in recent if r[1] >= since - 2000]) if o["t"] >= since and o["value"] >= threshold]
    return jsonify({"quote": tape.quote, "threshold": threshold, "auto": minimum <= 0, "trades": orders[-1500:],
                    "from": tape.covered_from(), "filling": tape.filling, "count": len(recent), "err": tape.err,
                    "unit": split_pair(symbol)[0] if source_of(symbol) == "binance" else symbol[:3]})


def nice_step(x):
    if not (x > 0 and math.isfinite(x)):
        return 1.0
    e = 10 ** math.floor(math.log10(x))
    for m in (1, 2, 2.5, 5, 10):
        if x <= m * e * 1.0000001:
            return m * e
    return 10 * e


@app.get("/api/footprint")
def api_footprint():
    tf = request.args.get("tf", "5m")
    bars = min(max(request.args.get("bars", 40, type=int), 1), 120)
    mult = min(max(request.args.get("mult", 1, type=int), 1), 50)
    if tf not in TIMEFRAMES or tf == "1w":
        return error("Footprint disponible de 10 secondes à 1 jour.", 400)
    try:
        symbol = normalize(request.args.get("symbol", ""))
        tape = live_tape(symbol)
        candles = get_candles(symbol, tf)[-bars:]
    except UnknownSymbol as e:
        return error(str(e), 404)
    except Exception as e:
        return error(f"Footprint indisponible : {e}", 502)
    if not candles:
        return error("Pas de bougies", 404)
    sec, first = SECONDS[tf], candles[0]["time"]
    tape.want(first * 1000)
    ranges = sorted(c["high"] - c["low"] for c in candles)
    mid = ranges[len(ranges) // 2] or candles[-1]["close"] * 0.0005
    step = nice_step(mid / 10) * mult
    cells = [dict() for _ in candles]
    for i, t, p, q, side in tape.snapshot(first * 1000):
        k = (t // 1000 - first) // sec
        if 0 <= k < len(candles):
            idx = int(math.floor(p / step + 1e-9))
            cell = cells[k].setdefault(idx, [0.0, 0.0])
            cell[side] += q                          # [vente agressive, achat agressif]
    out = []
    for c, lv in zip(candles, cells):
        rows = sorted(([i, v[0], v[1]] for i, v in lv.items()), reverse=True)
        poc = max(rows, key=lambda r: r[1] + r[2])[0] if rows else None
        buy, sell = sum(r[2] for r in rows), sum(r[1] for r in rows)
        out.append({"t": c["time"], "lv": rows, "poc": poc, "delta": buy - sell, "vol": buy + sell})
    return jsonify({"symbol": symbol, "tf": tf, "step": step, "from": tape.covered_from(), "filling": tape.filling,
                    "err": tape.err, "bars": out, "unit": split_pair(symbol)[0] if source_of(symbol) == "binance" else symbol[:3]})


@app.get("/api/resolve")
def api_resolve():
    """Texte tapé par l'utilisateur -> symbole. MT5 est prioritaire quand il est connecté."""
    raw = request.args.get("symbol", "").strip()
    name = bridge.find(raw.replace("/", "")) if not raw.upper().startswith("MT5:") else None
    if name:
        return jsonify({"symbol": "MT5:" + name})
    try:
        return jsonify({"symbol": normalize(raw)})
    except UnknownSymbol as e:
        return error(str(e), 404)


# --------------------------------------------------------------------------- comptes
def json_body():
    """Accepte uniquement les requêtes envoyées par la page du terminal elle-même."""
    origin = request.headers.get("Origin")
    if not request.is_json or (origin and origin != "http://" + request.host):
        abort(403)
    body = request.get_json(silent=True)
    return body if isinstance(body, dict) else {}


@app.get("/api/accounts")
def api_accounts():
    return jsonify({"mt5": bridge.account(), "binance": binance_account.account()})


@app.post("/api/mt5/login")
def api_mt5_login():
    body = json_body()
    login, password, server = (str(body.get(k, "")) for k in ("login", "password", "server"))
    if not (re.fullmatch(r"\d{1,18}", login.strip()) and password and server.strip()):
        return error("Remplis le numéro de compte (chiffres), le mot de passe et le serveur.", 400)
    bridge.login(int(login), password, server.strip())
    return jsonify(bridge.account())


@app.post("/api/mt5/connect")
def api_mt5_connect():
    json_body()
    bridge.connect()
    return jsonify(bridge.account())


@app.post("/api/mt5/logout")
def api_mt5_logout():
    json_body()
    bridge.disconnect()
    return jsonify(bridge.account())


def _number(v):
    try:
        x = float(v)
    except (TypeError, ValueError):
        return None
    return x if math.isfinite(x) and x > 0 else None


def trade_call(fn, *args):
    try:
        return jsonify({"ok": True, "message": fn(*args)})
    except TradeError as e:
        return error(str(e), 400)
    except Exception as e:
        return error(f"Erreur MT5 : {e}", 500)


@app.post("/api/trade/enable")
def api_trade_enable():
    b = json_body()
    return trade_call(bridge.set_trading, b.get("enabled") is True, b.get("allow_live") is True)


@app.post("/api/trade/order")
def api_trade_order():
    b = json_body()
    volume = _number(b.get("volume"))
    if not volume or not isinstance(b.get("symbol"), str):
        return error("Volume ou symbole invalide.", 400)
    return trade_call(bridge.order, b["symbol"], b.get("side"), volume, _number(b.get("sl")), _number(b.get("tp")))


@app.post("/api/trade/modify")
def api_trade_modify():
    b = json_body()
    return trade_call(bridge.modify, b.get("ticket"), _number(b.get("sl")), _number(b.get("tp")))


@app.post("/api/trade/close")
def api_trade_close():
    return trade_call(bridge.close, json_body().get("ticket"))


@app.get("/grid")
def grid():
    n = request.args.get("n", 4, type=int)
    if n not in (2, 4, 6, 8):
        n = 4
    cols = {2: 2, 4: 2, 6: 3, 8: 4}[n]
    cells = "".join(f'<iframe src="/?cell={i}" title="Graphique {i}"></iframe>' for i in range(1, n + 1))
    links = "".join(f'<a href="{"/" if k == 1 else "/grid?n=%d" % k}"{" class=on" if k == n else ""}>{k}</a>' for k in (1, 2, 4, 6, 8))
    return Response(GRID.replace("__COLS__", str(cols)).replace("__ROWS__", str(n // cols)).replace("__CELLS__", cells).replace("__LINKS__", links),
                    mimetype="text/html")


GRID = """<!doctype html><html lang="fr"><meta charset="utf-8"><title>Chakrounview · grille</title>
<style>
 body{margin:0;height:100vh;display:grid;grid-template-rows:34px 1fr;background:#131722;color:#d1d4dc;font:13px -apple-system,"Segoe UI",Roboto,sans-serif}
 header{display:flex;align-items:center;gap:8px;padding:0 10px;border-bottom:1px solid #2a2e39}
 header a{color:#d1d4dc;text-decoration:none;border:1px solid #2a2e39;border-radius:4px;padding:3px 10px;background:#1e222d}
 header a.on{background:#2962ff;border-color:#2962ff;color:#fff}
 main{display:grid;grid-template-columns:repeat(__COLS__,1fr);grid-template-rows:repeat(__ROWS__,1fr);gap:2px;min-height:0;background:#2a2e39}
 iframe{width:100%;height:100%;border:0;background:#131722;min-height:0}
</style>
<header><b>📈 Chakrounview</b> Graphiques : __LINKS__ <span style="color:#787b86">chaque graphique a son propre symbole, sa propre unité et ses propres réglages</span></header>
<main>__CELLS__</main></html>"""


@app.post("/api/binance/login")
def api_binance_login():
    body = json_body()
    key, secret = (str(body.get(k, "")).strip() for k in ("key", "secret"))
    if not (re.fullmatch(r"[A-Za-z0-9]{16,128}", key) and re.fullmatch(r"[A-Za-z0-9]{16,128}", secret)):
        return error("Clé API ou clé secrète au mauvais format.", 400)
    try:
        binance_account.login(key, secret)
    except Exception as e:
        return error(str(e), 401)
    return jsonify(binance_account.account())


@app.post("/api/binance/logout")
def api_binance_logout():
    json_body()
    binance_account.logout()
    return jsonify(binance_account.account())


@app.get("/api/search")
def api_search():
    q = request.args.get("q", "").strip()[:30]
    if not q:
        return jsonify([])
    needle = q.upper()
    results = [{"symbol": s, "name": n} for s, n in NAMES.items() if needle in s or needle in n.upper()]
    if needle in ALIASES:
        results.insert(0, {"symbol": ALIASES[needle], "name": NAMES.get(ALIASES[needle], needle)})
    try:
        for item in yf.Search(q, max_results=8).quotes:
            results.append({"symbol": item.get("symbol", ""),
                            "name": item.get("shortname") or item.get("longname") or ""})
    except Exception:
        pass
    pair = needle.replace("/", "")
    if is_pair(pair) and pair + "=X" not in NAMES:
        results.insert(0, {"symbol": pair + "=X", "name": pair[:3] + "/" + pair[3:]})
    results = bridge.search(pair) + results
    seen, unique = set(), []
    for r in results:
        if r["symbol"] and r["symbol"] not in seen:
            seen.add(r["symbol"])
            unique.append(r)
    return jsonify(unique[:12])


@app.get("/diagnostic")
def diagnostic():
    """Teste chaque source de données depuis cet ordinateur."""
    def yahoo(symbol):
        df = yf.Ticker(symbol).history(period="5d", interval="1h", auto_adjust=False, raise_errors=True)
        if df.empty:
            raise ValueError("réponse vide")
        return f"{len(df)} bougies, dernier prix {df['Close'].dropna().iloc[-1]:.5f}"

    def module():
        if mt5 is None:
            raise ImportError("pas installé (facultatif) : python -m pip install MetaTrader5")
        return "installé"

    tests = [("Crypto — Binance", lambda: f"BTCUSDT {binance_candles('BTCUSDT', '1m')[-1]['close']}"),
             ("Or — OKX", lambda: f"XAUUSD {okx_page(OKX_SYMBOLS['XAUUSD'], '1m')[0]['close']}"),
             ("Forex — Yahoo EUR/USD", lambda: yahoo("EURUSD=X")),
             ("Forex — Yahoo GBP/JPY", lambda: yahoo("GBPJPY=X")),
             ("Actions — Yahoo Apple", lambda: yahoo("AAPL")),
             ("Module MetaTrader 5", module)]

    def run(test):
        name, check = test
        try:
            return name, "✅", check()
        except Exception as e:
            return name, "❌", f"{type(e).__name__} : {e}"

    with ThreadPoolExecutor(max_workers=3) as pool:
        rows = "".join(f"<tr><td>{html.escape(n)}</td><td>{ok}</td><td>{html.escape(str(d)[:300])}</td></tr>"
                       for n, ok, d in pool.map(run, tests))
    return Response(f"""<!doctype html><meta charset="utf-8"><title>Diagnostic Chakrounview</title>
<body style="font:15px sans-serif;padding:24px;background:#131722;color:#d1d4dc">
<h2>Diagnostic Chakrounview</h2><table cellpadding="8">{rows}</table>
<p>Si une ligne est en ❌, envoie une capture de cette page.</p>""", mimetype="text/html")


@app.get("/")
def index():
    page = PAGE.replace("__TIMEFRAMES__", json.dumps(TIMEFRAMES)).replace("__PERIODS__", json.dumps(PERIODS))
    return Response(page, mimetype="text/html")


# --------------------------------------------------------------------------- interface
PAGE = r"""<!doctype html>
<html lang="fr">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Chakrounview</title>
<link rel="icon" href="data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 64 64'%3E%3Crect width='64' height='64' rx='14' fill='%232962ff'/%3E%3Cpath d='M45 20a17 17 0 1 0 0 24' fill='none' stroke='%23fff' stroke-width='5' stroke-linecap='round'/%3E%3C/svg%3E">
<script src="https://unpkg.com/lightweight-charts@5.0.8/dist/lightweight-charts.standalone.production.js"></script>
<style>
  :root { --bg:#131722; --panel:#1e222d; --line:#2a2e39; --text:#d1d4dc; --dim:#787b86; --blue:#2962ff; --up:#26a69a; --down:#ef5350; }
  body.light { --bg:#ffffff; --panel:#f0f3fa; --line:#e0e3eb; --text:#131722; --dim:#6a6d78; }
  * { box-sizing:border-box; }
  body { margin:0; height:100vh; display:grid; grid-template-rows:auto 1fr 26px; background:var(--bg); color:var(--text);
         font:13px -apple-system,"Segoe UI",Roboto,sans-serif; overflow:hidden; }
  header { display:flex; flex-wrap:wrap; align-items:center; gap:6px; padding:6px 10px; border-bottom:1px solid var(--line); }
  .logo { font-weight:700; margin-right:6px; }
  input, select, button { background:var(--panel); color:var(--text); border:1px solid var(--line); border-radius:4px; padding:5px 9px; font:inherit; }
  button { cursor:pointer; } button:hover { border-color:var(--dim); }
  button.on { background:var(--blue); border-color:var(--blue); color:#fff; }
  .sep { width:1px; height:22px; background:var(--line); margin:0 4px; }
  .drop { position:relative; }
  .menu { display:none; position:absolute; top:32px; left:0; z-index:30; background:var(--panel); border:1px solid var(--line); border-radius:6px; padding:6px; min-width:230px; max-height:70vh; overflow:auto; box-shadow:0 8px 24px #0008; }
  .menu.open { display:block; }
  .menu label, .menu div { display:flex; gap:8px; justify-content:flex-start; padding:5px 8px; cursor:pointer; border-radius:4px; white-space:nowrap; }
  .menu label:hover, .menu div:hover { background:var(--line); }
  .menu small { color:var(--dim); margin-left:auto; padding-left:12px; }
  main { display:grid; grid-template-columns:46px 1fr 290px; min-height:0; }
  nav { border-right:1px solid var(--line); display:flex; flex-direction:column; align-items:center; gap:1px; padding:3px 0; overflow-y:auto; min-height:0; scrollbar-width:thin; }
  nav button { flex:none; width:34px; height:27px; padding:0; display:flex; align-items:center; justify-content:center; background:transparent; border-color:transparent; color:var(--text); }
  nav button:hover { background:var(--panel); }
  nav button.on { background:var(--blue); color:#fff; }
  nav hr { flex:none; width:26px; border:0; border-top:1px solid var(--line); margin:2px 0; }
  #drawMenu { max-height:calc(100vh - 100px); }
  #drawMenu div span { display:flex; align-items:center; }
  #drawMenu hr { border:0; border-top:1px solid var(--line); }
  .logo small { font-weight:400; color:var(--dim); }
  #stage { position:relative; min-width:0; min-height:0; }
  #chart { position:absolute; inset:0; }
  #overlay { position:absolute; top:0; left:0; z-index:3; pointer-events:none; overflow:hidden; }
  #stage { touch-action:none; }
  #stage.drawing #chart * { cursor:crosshair !important; }
  #stage.over #chart * { cursor:move !important; }
  #hint, #styleBar { position:absolute; top:8px; right:90px; z-index:6; display:none; background:var(--panel); border:1px solid var(--line); border-radius:6px; box-shadow:0 4px 14px #0006; }
  #hint { padding:6px 10px; font-size:12px; border-color:var(--blue); pointer-events:none; }
  #styleBar { flex-wrap:wrap; align-items:center; gap:4px; padding:5px 8px; max-width:70%; }
  #styleBar b { margin-right:6px; font-size:12px; }
  #styleBar button { padding:2px 7px; font-size:12px; }
  #styleBar button.swatch { width:18px; height:18px; padding:0; border-radius:50%; border:1px solid #888; }
  #styleBar button.swatch.on { outline:2px solid var(--blue); outline-offset:1px; }
  #styleBar input[type=color] { width:30px; height:22px; padding:1px; cursor:pointer; }
  #textBox { position:absolute; z-index:7; display:none; width:220px; border-color:var(--blue); }
  #legend { position:absolute; top:6px; left:10px; right:90px; z-index:4; pointer-events:none; font-variant-numeric:tabular-nums; line-height:1.7; }
  #legend b { font-size:15px; margin-right:8px; }
  #legend span { margin-right:9px; }
  #countdown { position:absolute; z-index:4; display:none; pointer-events:none; text-align:center; color:#fff; font-size:11px; padding:1px 0; border-radius:2px; font-variant-numeric:tabular-nums; }
  #message { position:absolute; top:45%; left:50%; transform:translate(-50%,-50%); z-index:5; background:var(--panel); border:1px solid var(--down); border-radius:6px; padding:12px 18px; max-width:80%; display:none; }
  aside { border-left:1px solid var(--line); overflow-y:auto; min-height:0; }
  aside h3 { display:flex; justify-content:space-between; align-items:center; margin:0; padding:8px 10px; font-size:11px; color:var(--dim); text-transform:uppercase; border-bottom:1px solid var(--line); border-top:1px solid var(--line); }
  #addBox { display:none; padding:6px 10px; } #addBox.open { display:block; } #addBox input { width:100%; }
  #addBox .menu { left:10px; right:10px; top:40px; }
  .row { display:grid; grid-template-columns:1fr auto 64px 16px; gap:6px; align-items:center; padding:6px 10px; cursor:pointer; font-variant-numeric:tabular-nums; }
  .row:hover, .row.active { background:var(--panel); }
  .row small { display:block; color:var(--dim); font-size:11px; max-width:120px; overflow:hidden; text-overflow:ellipsis; white-space:nowrap; }
  .row .x { color:var(--dim); opacity:.35; font-size:16px; text-align:center; } .row .x:hover { opacity:1; color:var(--down); }
  .num { text-align:right; }
  .up { color:var(--up); } .down { color:var(--down); }
  .block { padding:8px 10px; line-height:1.6; } .block small { color:var(--dim); }
  .kv { display:flex; justify-content:space-between; gap:8px; }
  .badge { font-size:10px; font-weight:700; padding:1px 6px; border-radius:3px; background:var(--blue); color:#fff; }
  .drawer { display:none; position:fixed; z-index:40; right:0; top:47px; bottom:26px; width:320px; overflow-y:auto; background:var(--bg); border-left:1px solid var(--line); box-shadow:-10px 0 30px #0007; padding:0 14px 14px; }
  .drawer.open { display:block; }
  .drawer h4 { margin:18px 0 6px; font-size:11px; color:var(--dim); text-transform:uppercase; }
  .drawer form input, .drawer .wide { display:block; width:100%; margin:6px 0; }
  .drawer small { color:var(--dim); }
  .group { padding:9px 10px 3px; font-size:10px; font-weight:700; letter-spacing:.06em; color:var(--dim); text-transform:uppercase; }
  footer a { color:var(--dim); }
  .field { display:flex; justify-content:space-between; align-items:center; gap:10px; padding:3px 0; }
  .field input[type=color] { width:44px; height:24px; padding:1px; cursor:pointer; }
  .field input[type=number] { width:58px; padding:3px 6px; }
  .inputs { display:flex; gap:4px; align-items:center; }
  .presets { display:flex; flex-wrap:wrap; gap:6px; }
  footer { display:flex; justify-content:space-between; align-items:center; padding:0 10px; border-top:1px solid var(--line); color:var(--dim); font-size:11px; }
  #toasts { position:fixed; right:16px; bottom:40px; z-index:50; display:flex; flex-direction:column; gap:8px; }
  .toast { background:var(--blue); color:#fff; padding:12px 16px; border-radius:6px; box-shadow:0 6px 20px #0008; }
  .menu .mh { color:var(--dim); font-size:10px; text-transform:uppercase; cursor:default; padding-top:8px; } .menu .mh:hover { background:none; }
  .bk { display:grid; grid-template-columns:1fr 1.2fr 1fr; gap:4px; padding:2px 6px; font-size:12px; font-variant-numeric:tabular-nums; } .bk span+span, .bk small+small { text-align:right; }
  #flow .field input { width:90px; }
  body.cell aside, body.cell .gridOnly { display:none; } body.cell main { grid-template-columns:46px 1fr; }
  body.cell header { padding:3px 6px; gap:3px; } body.cell header button, body.cell header select, body.cell header input { padding:2px 5px; font-size:11px; }
  body.cell footer { font-size:10px; white-space:nowrap; overflow:hidden; } body.cell footer > span:last-child { display:none; } body.cell #legend { font-size:11px; line-height:1.4; } body.cell #legend b { font-size:12px; } body.cell .logo { display:none; }
  #splash { position:fixed; inset:0; z-index:100; background:#131722; color:#d1d4dc; display:flex; flex-direction:column; align-items:center; justify-content:center; gap:14px; animation:splashOut .6s ease 1.8s forwards; }
  #splash svg { width:128px; height:128px; animation:splashPop .9s cubic-bezier(.2,.9,.3,1.2); } #splash b { font-size:38px; letter-spacing:.5px; animation:splashPop 1s ease; } #splash b span, .logo .v { color:#26a69a; } #splash small { color:#787b86; }
  @keyframes splashOut { to { opacity:0; visibility:hidden; } } @keyframes splashPop { from { transform:scale(.6); opacity:0; } }
  .logo { display:flex; align-items:center; gap:4px; } .logo .lg { width:22px; height:22px; } body.cell #splash { display:none; }
  @media (max-width:850px) { main { grid-template-columns:46px 1fr; } aside { display:none; } }
</style>
</head>
<body>
<svg style="position:absolute;width:0;height:0" aria-hidden="true"><symbol id="logo" viewBox="0 0 64 64"><defs><linearGradient id="lgG" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="#2962ff"/><stop offset="1" stop-color="#26a69a"/></linearGradient></defs><rect width="64" height="64" rx="14" fill="url(#lgG)"/><path d="M45 20a17 17 0 1 0 0 24" fill="none" stroke="#fff" stroke-width="5" stroke-linecap="round"/><g stroke="#fff" stroke-width="3" stroke-linecap="round"><line x1="26" y1="22" x2="26" y2="43"/><line x1="36" y1="18" x2="36" y2="38"/></g><rect x="22.5" y="28" width="7" height="10" rx="1.5" fill="#fff"/><rect x="32.5" y="22" width="7" height="10" rx="1.5" fill="#fff" fill-opacity=".85"/></symbol></svg>
<div id="splash"><svg><use href="#logo"/></svg><b>Chakroun<span>view</span></b><small>Terminal de trading</small></div>

<header>
  <span class="logo"><svg class="lg"><use href="#logo"/></svg><b>Chakroun<span class="v">view</span></b> <small>v8</small></span>
  <div class="drop">
    <input id="search" placeholder="Symbole : XAUUSD, GBPJPY, BTC…" autocomplete="off" size="20">
    <div class="menu" id="results"></div>
  </div>
  <span class="sep"></span>
  <span id="tfs"></span>
  <span class="sep"></span>
  <select id="type">
    <option value="candles">Bougies</option><option value="heikin">Heikin Ashi</option>
    <option value="bars">Barres</option><option value="line">Ligne</option><option value="area">Aire</option>
  </select>
  <div class="drop"><button id="indBtn">Indicateurs ▾</button><div class="menu" id="indMenu"></div></div>
  <button id="logBtn" title="Échelle logarithmique">Log</button>
  <div class="drop"><button id="drawBtn">✏️ Dessin ▾</button><div class="menu" id="drawMenu"></div></div>
  <button id="alertBtn">🔔 Alerte</button>
  <button id="setBtn">⚙ Réglages</button>
  <button id="accBtn">👤 Comptes</button>
  <button id="flowBtn">📊 Flux</button>
  <button id="tradeBtn">💱 Trader</button>
  <div class="drop gridOnly"><button id="gridBtn">▦ Grilles ▾</button><div class="menu" id="gridMenu"></div></div>
</header>
<main>
  <nav id="tools"></nav>
  <div id="stage">
    <div id="chart"></div>
    <svg id="overlay"></svg>
    <div id="legend"></div>
    <div id="countdown" title="Temps restant avant la clôture de la bougie"></div>
    <div id="hint"></div>
    <div id="styleBar"></div>
    <input id="textBox" placeholder="Ton texte puis Entrée" maxlength="120" autocomplete="off">
    <div id="message"></div>
  </div>
  <aside>
    <h3>Watchlist <button id="addBtn" title="Ajouter un symbole">+ Ajouter</button></h3>
    <div id="addBox" class="drop">
      <input id="addInput" placeholder="Symbole à ajouter puis Entrée" autocomplete="off">
      <div class="menu" id="addResults"></div>
    </div>
    <div id="watch"></div>
    <h3>Mes comptes <span id="accDot">○</span></h3>
    <div id="summary"></div>
    <h3>Alertes</h3>
    <div id="alerts"></div>
  </aside>
</main>
<footer><span id="status">Connexion…</span><span><a href="/diagnostic" target="_blank">Diagnostic</a> · <span id="clock"></span></span></footer>
<div id="settings" class="drawer"></div>
<div id="trade" class="drawer">
  <div class="field"><b>Trading MetaTrader 5</b><button id="tradeClose">Fermer ✕</button></div>
  <div id="tradeBody"></div>
</div>
<div id="flow" class="drawer">
  <div class="field"><b>Flux de marché</b><button id="flowClose">Fermer ✕</button></div>
  <div class="field"><button id="tabBook" class="on">Carnet d'ordres</button><button id="tabTrades">Gros ordres</button><button id="tabFp">Footprint</button></div>
  <div id="bookPane"></div>
  <div id="fpPane" style="display:none">
    <div class="field"><button id="fpOn">Activer le footprint</button></div>
    <div class="field"><span>Regroupement des prix</span><select id="fpMult"><option value="1">auto</option><option value="2">×2</option><option value="4">×4</option><option value="8">×8</option><option value="16">×16</option></select></div>
    <div class="field"><span>Déséquilibre (rapport)</span><select id="fpRatio"><option value="2">2 : 1</option><option value="3">3 : 1</option><option value="4">4 : 1</option><option value="5">5 : 1</option></select></div>
    <div id="fpInfo" class="block"></div>
  </div>
  <div id="tradesPane" style="display:none">
    <div class="field"><span id="minLabel">Seuil</span><input id="flowMin" type="number" min="0" step="any" placeholder="auto"></div>
    <div id="tradesSum" class="block"></div><div id="tradesList"></div>
  </div>
</div>
<div id="accounts" class="drawer">
  <div class="field"><b>Connecter un compte</b><button id="accClose">Fermer ✕</button></div>
  <h4>MetaTrader 5 — forex, or, indices</h4>
  <div id="mt5State"></div>
  <form id="mt5Form" autocomplete="off">
    <input name="login" placeholder="Numéro de compte" inputmode="numeric" required>
    <input name="password" type="password" placeholder="Mot de passe (investisseur = lecture ; principal = trading)" autocomplete="new-password" required>
    <input name="server" placeholder="Serveur, ex. MonBroker-Demo" required>
    <button class="on wide">Se connecter</button>
  </form>
  <button id="mt5Open" class="wide">Utiliser le compte déjà ouvert dans MT5</button>
  <small>MetaTrader 5 doit être installé sur ce PC. Le mot de passe « investisseur » ne permet que de consulter : pour trader, il faut le mot de passe principal.</small>
  <h4>Binance — crypto</h4>
  <div id="bnState"></div>
  <form id="bnForm" autocomplete="off">
    <input name="key" placeholder="Clé API (lecture seule)" autocomplete="off" required>
    <input name="secret" type="password" placeholder="Clé secrète" autocomplete="new-password" required>
    <button class="on wide">Se connecter</button>
  </form>
  <p><small>Binance : lecture seule, aucun ordre. Le terminal n'enregistre ni mot de passe ni clé : il faut les retaper à chaque lancement.</small></p>
</div>
<div id="toasts"></div>

<script>
const $ = id => document.getElementById(id);
const TFS = __TIMEFRAMES__;
const DEFAULT_PERIODS = __PERIODS__;
const SECONDS = {"10s":10,"15s":15,"30s":30,"45s":45,"1m":60,"5m":300,"15m":900,"30m":1800,"1h":3600,"4h":14400,"1d":86400,"1w":604800};
const INDICATOR_GROUPS = [
  ["Tendance", ["sma20","sma50","sma200","ema9","ema21","bb","vwap"]],
  ["Structure", ["fvg","po3"]],
  ["Volume", ["volume","vol_ma","vp","delta","cvd","obv","ad","cmf","mfi","vol_osc","force"]],
  ["Flux (crypto, or, argent)", ["footprint","bigtrades","bookwalls"]],
  ["Oscillateurs", ["rsi","macd"]]];
const INDICATORS = INDICATOR_GROUPS.flatMap(g => g[1]);
const VOLKEYS = ["vol_ma","cvd","obv","ad","force"];
const DEFAULT_STYLE = {theme:"dark", bg:"#131722", grid:"#1f2330", text:"#b2b5be", up:"#26a69a", down:"#ef5350",
  borderUp:"#26a69a", borderDown:"#ef5350", wickUp:"#26a69a", wickDown:"#ef5350", line:"#2962ff",
  borders:false, vgrid:true, hgrid:true, lastLine:true, countdown:true, fvgTf:"", fvgMin:0.3, fvgFilled:false, po3Tf:"1d"};
const DEFAULT_COLORS = {sma20:"#f7a600", sma50:"#2962ff", sma200:"#e040fb", ema9:"#00bcd4", ema21:"#ff7043", bb:"#7e57c2", vwap:"#fbc02d", rsi:"#b388ff", macd:"#2962ff", macd_signal:"#ff6d00", vol_ma:"#ffd54f", cvd:"#4dd0e1", obv:"#81c784", ad:"#ba68c8", cmf:"#4fc3f7", mfi:"#ffb74d", vol_osc:"#90a4ae", force:"#f06292"};
const THEMES = {
  "Sombre":      {theme:"dark",  bg:"#131722", grid:"#1f2330", text:"#b2b5be", up:"#26a69a", down:"#ef5350"},
  "Clair":       {theme:"light", bg:"#ffffff", grid:"#eceff2", text:"#131722", up:"#089981", down:"#f23645"},
  "Noir":        {theme:"dark",  bg:"#000000", grid:"#171717", text:"#c8c8c8", up:"#00e676", down:"#ff1744"},
  "Bleu/Orange": {theme:"dark",  bg:"#131722", grid:"#1f2330", text:"#b2b5be", up:"#2962ff", down:"#ff9800"}
};

const CELL = new URLSearchParams(location.search).get("cell");      // graphique n° N d'une grille (sinon fenêtre principale)
const SHARED = ["style", "colors", "periods", "watch", "alerts", "flowmin", "version"];
const slot = key => (CELL && !SHARED.includes(key) ? "pt_c" + CELL + "_" : "pt_") + key;
const CELL_DEFAULTS = [["XAUUSD","15m"],["EURUSD=X","1h"],["BTCUSDT","5m"],["GBPUSD=X","15m"],["USDJPY=X","1h"],["ETHUSDT","15m"],["XAGUSD","1h"],["GBPJPY=X","15m"]];
const FIRST = CELL ? CELL_DEFAULTS[(+CELL - 1) % 8] : ["XAUUSD", "15m"];
if (CELL) document.body.classList.add("cell");
function load(key, fallback) { try { const v = JSON.parse(localStorage.getItem(slot(key))); return v === null ? fallback : v; } catch { return fallback; } }
function save(key, value) { try { localStorage.setItem(slot(key), JSON.stringify(value)); } catch {} }

const DEFAULT_WATCH = ["XAUUSD","XAGUSD","EURUSD=X","GBPUSD=X","USDJPY=X","AUDUSD=X","USDCAD=X","USDCHF=X","GBPJPY=X",
  "BTCUSDT","ETHUSDT","SOLUSDT","^GSPC","^FCHI","AAPL","NVDA","TSLA"];
if (load("version", 1) < 3) {          // reprend l'ancienne liste en remplaçant le future or par l'or au comptant
  const rename = {"GC=F":"XAUUSD", "JPY=X":"USDJPY=X"};
  save("watch", [...new Set([...DEFAULT_WATCH, ...load("watch", []).map(s => rename[s] || s)])]);
  const last = load("symbol", "XAUUSD"); save("symbol", rename[last] || last); save("version", 3);
}

const state = {
  symbol: load("symbol", FIRST[0]), tf: load("tf", FIRST[1]), type: load("type", "candles"), log: load("log", false),
  on: load("on", {volume:true, ema9:true, ema21:true, rsi:true}),
  watch: load("watch", DEFAULT_WATCH),
  drawings: load("drawings", {}), alerts: load("alerts", []),
  style: {...DEFAULT_STYLE, ...load("style", {})}, colors: {...DEFAULT_COLORS, ...load("colors", {})},
  periods: {...DEFAULT_PERIODS, ...load("periods", {})}
};
let data = null, chart = null, main = null, series = {}, priceLines = [], alertLines = [], tradeLines = [];
let generation = 0, pollTimer = null, hover = null, tool = "", pending = [], mouse = null, lastSvg = "", quotes = {};
let watchRows = new Map(), mt5Info = {connected:false}, bnInfo = {connected:false}, accountsLast = "", redrawTimer;

/* ---------- formats ---------- */
const short = s => s.replace(/^MT5:/, "").replace(/=X$/, "");
const GROUPS = ["Mon broker (MT5)", "Métaux et énergie", "Forex", "Crypto", "Indices et actions"];
function groupOf(s) {
  if (s.startsWith("MT5:")) return GROUPS[0];
  if (/^XA[UG]USD$|^(GC|SI|CL)=F$/.test(s)) return GROUPS[1];
  if (s.endsWith("=X")) return GROUPS[2];
  return /(USDT|USDC|FDUSD)$|^(BTC|ETH|SOL|BNB|XRP)(EUR|BTC)$/.test(s) ? GROUPS[3] : GROUPS[4];
}
const digits = p => { if (data && data.digits != null) return data.digits; const a = Math.abs(p); if (data && data.symbol.endsWith("=X")) return a >= 20 ? 3 : 5; return a >= 50 ? 2 : a >= 1 ? 4 : a >= 0.01 ? 6 : 8; };
const fmt = p => p == null ? "—" : p.toLocaleString("fr-FR", {minimumFractionDigits:digits(p), maximumFractionDigits:digits(p)});
const money = v => v.toLocaleString("fr-FR", {minimumFractionDigits:2, maximumFractionDigits:2});
const compact = v => v.toLocaleString("fr-FR", {notation:"compact", maximumFractionDigits:2});
const daily = () => state.tf === "1d" || state.tf === "1w";
const inSeconds = () => SECONDS[state.tf] < 60;
function timeText(t, full) {
  const d = new Date(t * 1000);
  if (daily()) return d.toLocaleDateString("fr-FR", {timeZone:"UTC", day:"2-digit", month:"short", year:"2-digit"});
  const clock = {hour:"2-digit", minute:"2-digit", ...(inSeconds() ? {second:"2-digit"} : {})};
  return d.toLocaleString("fr-FR", full ? {day:"2-digit", month:"short", ...clock} : clock);
}
function el(tag, text, cls) { const n = document.createElement(tag); if (text != null) n.textContent = text; if (cls) n.className = cls; return n; }
function toast(text, ms = 5000) { const t = el("div", text, "toast"); $("toasts").append(t); setTimeout(() => t.remove(), ms); }
function label(key) {
  const p = state.periods;
  return {volume:"Volume", sma20:`SMA ${p.sma20}`, sma50:`SMA ${p.sma50}`, sma200:`SMA ${p.sma200}`, ema9:`EMA ${p.ema9}`, ema21:`EMA ${p.ema21}`,
    bb:`Bollinger ${p.bb}`, vwap:"VWAP (jour)", vp:"Profil de volume (VAH / VAL / POC)", rsi:`RSI ${p.rsi}`,
    macd:`MACD ${p.macd_fast}-${p.macd_slow}-${p.macd_signal}`,
    fvg:"FVG (déséquilibres)", po3:"PO3 (unité supérieure)", vol_ma:`Moyenne du volume ${p.vol_ma}`,
    delta: data && !data.delta_real ? "Delta du volume (estimé)" : "Delta du volume", cvd:"CVD (delta cumulé)", obv:"OBV", ad:"Accumulation / distribution",
    cmf:`CMF ${p.cmf}`, mfi:`MFI ${p.mfi}`, vol_osc:"Oscillateur de volume", force:`Force Index ${p.force}`,
    footprint:"Footprint (vente x achat par prix)", bigtrades:"Gros ordres (bulles)", bookwalls:"Murs du carnet d'ordres"}[key];
}

/* ---------- graphique ---------- */
const points = key => data.candles.map((c, i) => point(key, i));
function point(key, i) {
  const t = data.candles[i].time, c = data.candles[i], S = state.style;
  if (key === "main") {
    if (state.type === "heikin") return data.ha[i];
    if (state.type === "line" || state.type === "area") return {time:t, value:c.close};
    return c;
  }
  if (key === "volume") return {time:t, value:c.volume, color: (c.close >= c.open ? S.up : S.down) + "66"};
  const v = data.ind[key][i];
  if (v == null) return {time:t};
  if (key === "delta") return {time:t, value:v, color: v >= 0 ? S.up : S.down};
  if (key === "macd_hist") return {time:t, value:v, color: v >= 0 ? S.up : S.down};
  return {time:t, value:v};
}

function buildChart(keepView) {
  const view = keepView && chart ? chart.timeScale().getVisibleLogicalRange() : null;
  if (chart) chart.remove();
  series = {}; priceLines = []; alertLines = []; tradeLines = []; hover = null;
  const LC = LightweightCharts, S = state.style, C = state.colors;
  chart = LC.createChart($("chart"), {
    autoSize: true,
    layout: {background:{color:S.bg}, textColor:S.text, panes:{separatorColor:S.grid}},
    grid: {vertLines:{color:S.grid, visible:S.vgrid}, horzLines:{color:S.grid, visible:S.hgrid}},
    crosshair: {mode: LC.CrosshairMode.Normal},
    rightPriceScale: {borderColor:S.grid, mode: state.log ? 1 : 0},
    timeScale: {borderColor:S.grid, timeVisible:!daily(), secondsVisible:inSeconds(), rightOffset:8,
      tickMarkFormatter: (t, type) => {
        const d = new Date(t * 1000), z = daily() ? {timeZone:"UTC"} : {};
        if (type === 0) return d.toLocaleDateString("fr-FR", {...z, year:"numeric"});
        if (type === 1) return d.toLocaleDateString("fr-FR", {...z, month:"short"});
        if (type === 2 || daily()) return d.toLocaleDateString("fr-FR", {...z, day:"numeric", month:"short"});
        return d.toLocaleTimeString("fr-FR", {hour:"2-digit", minute:"2-digit", ...(inSeconds() ? {second:"2-digit"} : {})});
      }},
    localization: {timeFormatter: t => timeText(t, true)}
  });
  const last = data.candles[data.candles.length - 1].close;
  const priceFormat = {type:"price", precision:digits(last), minMove:Math.pow(10, -digits(last))};
  const candleStyle = {upColor:S.up, downColor:S.down, borderVisible:S.borders, borderUpColor:S.borderUp, borderDownColor:S.borderDown, wickUpColor:S.wickUp, wickDownColor:S.wickDown};
  const kind = {candles:LC.CandlestickSeries, heikin:LC.CandlestickSeries, bars:LC.BarSeries, line:LC.LineSeries, area:LC.AreaSeries}[state.type];
  const style = state.type === "line" ? {color:S.line, lineWidth:2} :
    state.type === "area" ? {lineColor:S.line, topColor:S.line + "55", bottomColor:S.line + "05"} :
    state.type === "bars" ? {upColor:S.up, downColor:S.down} : candleStyle;
  main = chart.addSeries(kind, {...style, priceFormat, priceLineVisible:S.lastLine});
  main.setData(points("main")); series.main = main;

  const add = (key, type, options, pane = 0) => {
    const s = chart.addSeries(type, {priceLineVisible:false, lastValueVisible:false, crosshairMarkerVisible:false, ...options}, pane);
    s.setData(points(key)); series[key] = s; return s;
  };
  const line = (key, color, pane = 0, extra = {}) => add(key, LC.LineSeries, {color, lineWidth:1, priceFormat, ...extra}, pane);
  if (state.on.volume || state.on.vol_ma) {
    if (state.on.volume) add("volume", LC.HistogramSeries, {priceScaleId:"vol", priceFormat:{type:"volume"}});
    if (state.on.vol_ma) add("vol_ma", LC.LineSeries, {priceScaleId:"vol", color:C.vol_ma, lineWidth:1, priceFormat:{type:"volume"}});
    chart.priceScale("vol").applyOptions({scaleMargins:{top:0.82, bottom:0}});
  }
  for (const key of INDICATORS) if (state.on[key] && /^(sma|ema|vwap)/.test(key)) line(key, C[key]);
  if (state.on.bb) { line("bb_up", C.bb); line("bb_mid", C.bb + "77"); line("bb_low", C.bb); }
  let pane = 0;
  if (state.on.rsi) {
    const s = line("rsi", C.rsi, ++pane, {priceFormat:{type:"price", precision:2, minMove:0.01}, lastValueVisible:true});
    for (const level of [70, 30]) s.createPriceLine({price:level, color:"#787b8688", lineStyle:2, axisLabelVisible:true});
  }
  if (state.on.macd) {
    ++pane;
    add("macd_hist", LC.HistogramSeries, {priceFormat}, pane);
    line("macd", C.macd, pane); line("macd_signal", C.macd_signal, pane);
  }
  const volFormat = {type:"volume"}, two = {type:"price", precision:2, minMove:0.01};
  if (state.on.delta) add("delta", LC.HistogramSeries, {priceFormat:volFormat}, ++pane);
  for (const [key, format, levels] of [["cvd", volFormat], ["obv", volFormat], ["ad", volFormat], ["force", volFormat],
      ["mfi", two, [80, 20]], ["cmf", two, [0]], ["vol_osc", two, [0]]]) {
    if (!state.on[key]) continue;
    const s = line(key, C[key], ++pane, {priceFormat:format, lastValueVisible:true});
    for (const level of levels || []) s.createPriceLine({price:level, color:"#787b8688", lineStyle:2, axisLabelVisible:true});
  }
  chart.panes().forEach((p, i) => p.setStretchFactor(i ? 1 : 4));
  chart.subscribeCrosshairMove(p => { hover = p.time == null ? null : data.candles.findIndex(c => c.time === p.time); legend(); });
  drawProfileLines(); drawAlertLines(); drawTradeLines(); legend();
  if (view) chart.timeScale().setVisibleLogicalRange(view);
  else chart.timeScale().setVisibleLogicalRange({from: data.candles.length - 140, to: data.candles.length + 8});
}

function drawProfileLines() {
  priceLines.forEach(l => main.removePriceLine(l)); priceLines = [];
  if (!state.on.vp || !data.profile) return;
  for (const [key, title, color] of [["vah","VAH","#26c6da"], ["poc","POC","#ffa000"], ["val","VAL","#26c6da"]])
    priceLines.push(main.createPriceLine({price:data.profile[key], color, lineWidth:1, lineStyle:2, title}));
}
function drawAlertLines() {
  alertLines.forEach(l => main.removePriceLine(l)); alertLines = [];
  for (const a of state.alerts.filter(a => a.symbol === state.symbol))
    alertLines.push(main.createPriceLine({price:a.price, color:"#ff9800", lineWidth:1, lineStyle:1, title:"🔔"}));
}
function drawTradeLines() {
  if (!main || !data) return;
  tradeLines.forEach(l => main.removePriceLine(l)); tradeLines = [];
  if (!mt5Info.connected) return;
  const add = (price, color, title, lineStyle) => { if (price > 0) tradeLines.push(main.createPriceLine({price, color, title, lineStyle, lineWidth:1})); };
  for (const p of mt5Info.positions.filter(p => p.symbol === state.symbol)) {
    add(p.open, p.side === "buy" ? "#2962ff" : "#e91e63", `${p.side.toUpperCase()} ${p.volume} (${p.profit >= 0 ? "+" : ""}${money(p.profit)})`, 0);
    add(p.sl, "#ef5350", "SL", 2); add(p.tp, "#26a69a", "TP", 2);
  }
  for (const o of mt5Info.orders.filter(o => o.symbol === state.symbol)) add(o.price, "#ff9800", `${o.type} ${o.volume}`, 1);
}

function legend() {
  if (!data) return;
  const n = data.candles.length, i = hover != null && hover >= 0 ? hover : n - 1;
  const c = state.type === "heikin" ? data.ha[i] : data.candles[i];
  const prev = data.candles[Math.max(i - 1, 0)].close, chg = (data.candles[i].close / prev - 1) * 100;
  const color = chg >= 0 ? state.style.up : state.style.down;
  const colored = (text, value) => { const s = el("span", text); s.style.color = value; return s; };
  const first = el("div"); first.append(el("b", short(data.symbol)), el("span", data.name + " · " + state.tf));
  const second = el("div");
  for (const [name, v] of [["O", c.open], ["H", c.high], ["B", c.low], ["C", c.close]]) second.append(colored(name + " " + fmt(v), color));
  second.append(colored((chg >= 0 ? "+" : "") + chg.toFixed(2) + " %", color));
  if (state.on.volume) second.append(el("span", "Vol " + (data.candles[i].volume ? compact(data.candles[i].volume) : "indisponible")));
  const third = el("div");
  for (const key of INDICATORS) {
    if (!state.on[key] || !state.colors[key]) continue;
    const series_ = key === "bb" ? "bb_mid" : key, v = data.ind[series_][i];
    third.append(colored(label(key) + " " + (v == null ? "—" : ["rsi","mfi","cmf","vol_osc"].includes(key) ? v.toFixed(1) : VOLKEYS.includes(key) ? compact(v) : fmt(v)), state.colors[key]));
  }
  $("legend").replaceChildren(first, second, third);
}

/* ---------- compte à rebours ---------- */
function duration(s) {
  s = Math.floor(s);
  const d = Math.floor(s / 86400), h = Math.floor(s % 86400 / 3600), m = Math.floor(s % 3600 / 60), pad = v => String(v).padStart(2, "0");
  if (d) return `${d}j ${pad(h)}h`;
  return h ? `${h}:${pad(m)}:${pad(s % 60)}` : `${pad(m)}:${pad(s % 60)}`;
}
function updateCountdown() {
  const box = $("countdown");
  if (!state.style.countdown || !data || !chart || !chart.panes().length) { box.style.display = "none"; return; }
  const i = data.candles.length - 1, c = state.type === "heikin" ? data.ha[i] : data.candles[i];
  const y = main.priceToCoordinate(c.close), height = chart.panes()[0].getHeight(), width = chart.priceScale("right").width();
  if (y == null || y < 0 || y > height || !width) { box.style.display = "none"; return; }
  const step = SECONDS[state.tf], grace = data.source === "yahoo" ? 1200 : 120;
  let left = data.closes_at - Date.now() / 1000, text = "fermé";
  if (left > -grace) {
    if (left <= 0 || left > step) left = ((left % step) + step) % step;
    text = duration(left);
  }
  if (box.textContent !== text) box.textContent = text;
  Object.assign(box.style, {display:"block", top:(y + 10) + "px", left:($("stage").clientWidth - width) + "px", width:width + "px",
    background: c.close >= c.open ? state.style.up : state.style.down});
}

/* ---------- chargement et temps réel ---------- */
function showMessage(text) { $("message").textContent = text || ""; $("message").style.display = text ? "block" : "none"; }
async function fetchJson(url) {
  const r = await fetch(url); const j = await r.json().catch(() => ({}));
  if (!r.ok) throw new Error(j.error || "Erreur serveur");
  return j;
}
const candlesUrl = extra => "/api/candles?" + new URLSearchParams({symbol:state.symbol, tf:state.tf, ...state.periods, ...extra});
async function reload(keepView) {
  const gen = ++generation; clearTimeout(pollTimer); $("status").textContent = "Chargement…";
  try {
    const fresh = await fetchJson(candlesUrl());
    if (gen !== generation) return;
    data = fresh; state.symbol = data.symbol; save("symbol", state.symbol); showMessage("");
    buildChart(keepView); updateWatch(); setStatus();
  } catch (e) {
    if (gen !== generation) return;
    data = null; if (chart) { chart.remove(); chart = null; main = null; }
    $("legend").replaceChildren(); showMessage(e.message); $("status").textContent = "Hors ligne — nouvel essai dans quelques secondes";
    pollTimer = setTimeout(() => reload(), state.symbol.startsWith("MT5:") || inSeconds() ? 3000 : 10000); return;
  }
  schedule(gen);
}
function setStatus() {
  const source = {binance:"Binance · temps réel", okx:"OKX (contrat en USDT) · temps réel, 24h/24, proche du cours au comptant",
    mt5:"MetaTrader 5 · prix de ton broker",
    swissquote:"Swissquote (cours publics) · forex en direct, l'historique se construit depuis l'ouverture",
    yahoo: data.symbol.endsWith("=X") ? "Yahoo Finance · forex, actualisé toutes les 6 s" : "Yahoo Finance · peut être différé (souvent 10 à 15 min sur les futures et indices)"}[data.source];
  const wait = data.source === "mt5" && !data.offset_known ? " · heure du serveur du broker (marché inactif)" : "";
  $("status").textContent = `● ${source}${wait} · mis à jour à ${new Date().toLocaleTimeString("fr-FR")}`;
}
function schedule(gen) {
  const delay = inSeconds() ? 1000 : {binance:2000, okx:2000, mt5:1000, yahoo: data.symbol.endsWith("=X") ? 6000 : 15000}[data.source];
  pollTimer = setTimeout(() => poll(gen), delay);
}
async function poll(gen) {
  try {
    const u = await fetchJson(candlesUrl({tail:5}));
    if (gen !== generation) return;
    const lastTime = data.candles[data.candles.length - 1].time;
    if (u.shift !== data.shift || u.candles[0].time > lastTime) return reload(true);   // décalage horaire détecté ou trou
    u.candles.forEach((c, k) => {
      const end = data.candles.length - 1, t = data.candles[end].time;
      if (c.time < t) return;
      const i = c.time === t ? end : end + 1;
      data.candles[i] = c; data.ha[i] = u.ha[k];
      for (const key in data.ind) data.ind[key][i] = u.ind[key][k];
      for (const key in series) series[key].update(point(key, i));
    });
    data.profile = u.profile; data.closes_at = u.closes_at; data.offset_known = u.offset_known;
    drawProfileLines(); legend(); setStatus(); updateWatch();
    checkAlerts(state.symbol, data.candles[data.candles.length - 1].close);
  } catch (e) {
    if (gen !== generation) return;
    $("status").textContent = "⚠ Mise à jour impossible : " + e.message;
  }
  schedule(gen);
}

/* ---------- watchlist ---------- */
function setSymbol(s) { state.symbol = s; resetDrawing(); updateWatch(); reload(); }
function renderWatch() {
  watchRows = new Map();
  const nodes = [];
  for (const group of GROUPS) {
    if (group === GROUPS[0] && !mt5Info.connected) continue;   // symboles du broker : seulement s'il est connecté
    const list = state.watch.filter(s => groupOf(s) === group);
    if (list.length) nodes.push(el("div", group, "group"));
    for (const s of list) {
      const row = el("div", null, "row"), name = el("div", short(s)), sub = el("small"), price = el("div", "…", "num"), chg = el("div", "", "num"), x = el("span", "×", "x");
      name.append(sub); x.title = "Retirer"; row.dataset.symbol = s;
      x.onclick = e => { e.stopPropagation(); state.watch = state.watch.filter(w => w !== s); save("watch", state.watch); renderWatch(); };
      row.onclick = () => setSymbol(s); row.append(name, price, chg, x);
      watchRows.set(s, {row, sub, price, chg}); nodes.push(row);
    }
  }
  $("watch").replaceChildren(...nodes);
  updateWatch();
}
function updateWatch() {
  for (const [s, r] of watchRows) {
    const q = {...quotes[s]};
    if (data && data.symbol === s) q.price = data.candles[data.candles.length - 1].close;
    r.row.classList.toggle("active", s === state.symbol);
    r.row.title = q.error || (q.stale ? "Dernier prix connu" : "");
    r.sub.textContent = q.name || "";
    const places = s.endsWith("=X") ? (q.price < 20 ? 5 : 3) : q.price < 10 ? 5 : 2;
    r.price.textContent = q.price != null ? q.price.toLocaleString("fr-FR", {minimumFractionDigits:places, maximumFractionDigits:places}) : q.error ? "n/d" : "…";
    r.chg.textContent = q.change == null ? "" : (q.change >= 0 ? "+" : "") + q.change.toFixed(2) + " %";
    r.chg.className = "num " + (q.change >= 0 ? "up" : "down");
  }
}
const getQuotes = list => fetchJson("/api/quotes?symbols=" + encodeURIComponent(list.join(",")));
async function refreshQuotes() {
  const all = [...new Set([...state.watch, ...state.alerts.map(a => a.symbol)])];
  try {
    if (all.length) quotes = await getQuotes(all);
    updateWatch();
    for (const s of all) if (quotes[s] && quotes[s].price != null) checkAlerts(s, quotes[s].price);
  } catch {}
  setTimeout(refreshQuotes, 4000);
}
const resolve = async s => (await fetchJson("/api/resolve?symbol=" + encodeURIComponent(s))).symbol;
async function addSymbol(s, explicit) {
  try {
    if (!explicit) s = await resolve(s);
    const q = (await getQuotes([s]))[s];
    if (!q || q.price == null) throw new Error((q && q.error) || "Symbole introuvable");
    if (state.watch.includes(s)) return toast(short(s) + " est déjà dans la liste");
    quotes[s] = q; state.watch.unshift(s); save("watch", state.watch); renderWatch(); toast(short(s) + " ajouté à la liste", 2500);
  } catch (e) { toast(e.message); }
}

/* ---------- comptes (lecture seule) ---------- */
async function postJson(url, body = {}) {
  const r = await fetch(url, {method:"POST", headers:{"Content-Type":"application/json"}, body:JSON.stringify(body)});
  const j = await r.json().catch(() => ({}));
  if (!r.ok) throw new Error(j.error || "Erreur serveur");
  return j;
}
function kv(name, value, cls) { const line = el("div", null, "kv"); line.append(el("span", name), el("span", value, cls)); return line; }
function logoutButton(url) {
  const b = el("button", "Déconnecter", "wide");
  b.onclick = async () => {
    try { await postJson(url); } catch (e) { toast(e.message); }
    await refreshAccounts();
    if (url.includes("mt5") && state.symbol.startsWith("MT5:")) setSymbol("XAUUSD");
  };
  return b;
}
function mt5Block() {
  const info = mt5Info, sign = v => v >= 0 ? "up" : "down", block = el("div", null, "block"), title = el("div", info.broker + " ");
  title.append(el("span", info.demo ? "DÉMO" : "RÉEL", "badge")); block.append(title, el("small", `n° ${info.login} · ${info.server}`));
  if (!info.online) block.append(el("div", "⚠ MT5 n'est pas connecté au serveur du broker", "down"));
  for (const [name, value, cls] of [["Solde", info.balance], ["Équité", info.equity], ["Marge libre", info.margin_free], ["P/L en cours", info.profit, sign(info.profit)]])
    block.append(kv(name, money(value) + " " + info.currency, cls));
  return block;
}
function renderAccounts() {
  const mt = mt5Info, bn = bnInfo;
  $("accDot").textContent = mt.connected || bn.connected ? "●" : "○";
  $("accDot").className = mt.connected || bn.connected ? "up" : "";
  // panneau « Comptes » : les formulaires ne sont jamais recréés, seul l'état change
  $("mt5Form").style.display = $("mt5Open").style.display = mt.connected ? "none" : "block";
  $("bnForm").style.display = bn.connected ? "none" : "block";
  $("mt5State").replaceChildren(...(mt.connected ? [mt5Block(), logoutButton("/api/mt5/logout")] : mt.error ? [el("div", mt.error, "down")] : []));
  $("bnState").replaceChildren(...(bn.connected ? [el("div", "Compte Binance connecté", "block up"), logoutButton("/api/binance/logout")] : []));
  // résumé dans la colonne de droite
  const rows = [];
  if (mt.connected) {
    rows.push(mt5Block());
    const trade = (symbol, left, right, cls) => {
      const row = el("div", null, "kv block"); row.style.cursor = "pointer"; row.onclick = () => setSymbol(symbol);
      row.append(el("span", short(symbol) + " · " + left), el("span", right, cls)); return row;
    };
    for (const p of mt.positions) rows.push(trade(p.symbol, `${p.side.toUpperCase()} ${p.volume}`, money(p.profit), p.profit >= 0 ? "up" : "down"));
    for (const o of mt.orders) rows.push(trade(o.symbol, `${o.type} ${o.volume}`, "@ " + o.price.toLocaleString("fr-FR", {maximumFractionDigits:5}), ""));
    if (!mt.positions.length && !mt.orders.length) rows.push(el("div", "Aucune position ouverte.", "block"));
  }
  if (bn.connected) {
    const block = el("div", null, "block"); block.append(el("div", "Binance"));
    if (bn.error) block.append(el("div", bn.error, "down"));
    if (bn.warning) block.append(el("div", "⚠ " + bn.warning, "down"));
    if (bn.total != null) block.append(kv("Total estimé", money(bn.total) + " USDT"));
    for (const b of (bn.balances || []).slice(0, 12))
      block.append(kv(`${b.asset} ${b.amount.toLocaleString("fr-FR", {maximumFractionDigits:8})}`, b.value == null ? "—" : money(b.value) + " $"));
    rows.push(block);
  }
  if (!rows.length) {
    const wrap = el("div", null, "block"), b = el("button", "+ Connecter un compte");
    b.onclick = e => { e.stopPropagation(); openDrawer("accounts"); }; wrap.append(b); rows.push(wrap);
  }
  $("summary").replaceChildren(...rows);
}
async function refreshAccounts() {
  try {
    const info = await fetchJson("/api/accounts"), text = JSON.stringify(info);
    if (text === accountsLast) return;
    const wasConnected = mt5Info.connected;
    accountsLast = text; mt5Info = info.mt5; bnInfo = info.binance; renderAccounts(); drawTradeLines(); renderTrade();
    if (wasConnected !== mt5Info.connected) renderWatch();
    if (mt5Info.connected && !wasConnected && state.symbol.startsWith("MT5:") && !data) reload();
  } catch {}
}
async function accountsLoop() { await refreshAccounts(); setTimeout(accountsLoop, mt5Info.connected ? 2000 : bnInfo.connected ? 15000 : 10000); }
async function addBrokerSymbols() {          // ajoute les symboles principaux du broker à la watchlist
  for (const pair of ["XAUUSD", "EURUSD", "GBPUSD", "USDJPY"]) {
    try { const s = await resolve(pair); if (s.startsWith("MT5:") && !state.watch.includes(s)) state.watch.push(s); } catch {}
  }
  save("watch", state.watch); renderWatch();
}
async function submitAccount(form, url, values, done) {
  const button = form.querySelector("button"); button.disabled = true; button.textContent = "Connexion…";
  try {
    const info = await postJson(url, values);
    if (!info.connected) throw new Error(info.error || "Connexion impossible");
    await refreshAccounts(); await done(info);
  } catch (e) { toast(e.message, 10000); await refreshAccounts(); }
  button.disabled = false; button.textContent = "Se connecter";
}
const mt5Fields = $("mt5Form").elements, bnFields = $("bnForm").elements;
mt5Fields.login.value = load("mt5Login", {}).login || ""; mt5Fields.server.value = load("mt5Login", {}).server || "";
$("mt5Form").onsubmit = e => {
  e.preventDefault();
  const values = {login:mt5Fields.login.value.trim(), password:mt5Fields.password.value, server:mt5Fields.server.value.trim()};
  submitAccount(e.target, "/api/mt5/login", values, async () => {
    save("mt5Login", {login:values.login, server:values.server}); mt5Fields.password.value = "";
    await addBrokerSymbols(); toast("MetaTrader 5 connecté. Tes symboles sont en haut de la watchlist.");
  });
};
$("mt5Open").onclick = async e => {
  e.target.disabled = true;
  try {
    const info = await postJson("/api/mt5/connect");
    if (!info.connected) throw new Error(info.error);
    await refreshAccounts(); await addBrokerSymbols(); toast("MetaTrader 5 connecté.");
  } catch (err) { toast(err.message, 10000); await refreshAccounts(); }
  e.target.disabled = false;
};
$("bnForm").onsubmit = e => {
  e.preventDefault();
  submitAccount(e.target, "/api/binance/login", {key:bnFields.key.value.trim(), secret:bnFields.secret.value.trim()}, () => {
    bnFields.key.value = bnFields.secret.value = ""; toast("Compte Binance connecté.");
  });
};
function openDrawer(id) { for (const d of ["settings", "accounts", "flow", "trade"]) $(d).classList.toggle("open", d === id); }
$("accBtn").onclick = () => openDrawer($("accounts").classList.contains("open") ? "" : "accounts");
$("accClose").onclick = () => openDrawer("");

/* ---------- alertes ---------- */
function renderAlerts() {
  $("alerts").replaceChildren(...state.alerts.map((a, i) => {
    const row = el("div", null, "row"), x = el("span", "×", "x");
    x.onclick = e => { e.stopPropagation(); state.alerts.splice(i, 1); save("alerts", state.alerts); renderAlerts(); if (main && data) drawAlertLines(); };
    row.onclick = () => setSymbol(a.symbol);
    row.append(el("div", short(a.symbol)), el("div", a.above ? "au-dessus de" : "en dessous de"), el("div", String(a.price), "num"), x);
    return row;
  }));
}
function checkAlerts(symbol, price) {
  const hit = state.alerts.filter(a => a.symbol === symbol && (a.above ? price >= a.price : price <= a.price));
  if (!hit.length) return;
  state.alerts = state.alerts.filter(a => !hit.includes(a)); save("alerts", state.alerts); renderAlerts();
  if (main && data) drawAlertLines();
  for (const a of hit) {
    const text = `🔔 ${short(symbol)} a atteint ${a.price}`;
    toast(text, 12000);
    if (window.Notification && Notification.permission === "granted") new Notification(text);
    try { const ac = new AudioContext(), o = ac.createOscillator(); o.connect(ac.destination); o.frequency.value = 880; o.start(); o.stop(ac.currentTime + 0.4); } catch {}
  }
}
$("alertBtn").onclick = () => {
  if (!data) return;
  const current = data.candles[data.candles.length - 1].close;
  const answer = prompt(`Alerte sur ${short(data.symbol)} — à quel prix ?`, current.toFixed(digits(current)));
  const price = parseFloat((answer || "").replace(/\s/g, "").replace(",", "."));
  if (!(price > 0)) return;
  state.alerts.push({symbol:data.symbol, price, above: price > current}); save("alerts", state.alerts);
  if (window.Notification && Notification.permission === "default") Notification.requestPermission();
  renderAlerts(); drawAlertLines();
};

/* ---------- réglages ---------- */
function applyTheme() {
  document.body.classList.toggle("light", state.style.theme === "light");
  $("legend").style.color = state.style.text;
  $("stage").style.background = state.style.bg;
}
function redraw() { clearTimeout(redrawTimer); redrawTimer = setTimeout(() => { applyTheme(); if (data) buildChart(true); }, 40); }
function renderSettings() {
  const S = state.style, box = $("settings");
  const field = (name, ...inputs) => { const row = el("div", null, "field"), group = el("div", null, "inputs"); group.append(...inputs); row.append(el("span", name), group); return row; };
  const color = (value, apply) => { const i = el("input"); i.type = "color"; i.value = value; i.oninput = () => { apply(i.value); redraw(); }; return i; };
  const pickers = {};   // « Hausse / Baisse » mettent aussi à jour les bordures et les mèches affichées
  const styleColor = (name, key, also = []) => {
    pickers[key] = color(S[key], v => { for (const k of [key, ...also]) { S[k] = v; if (pickers[k]) pickers[k].value = v; } save("style", S); });
    return field(name, pickers[key]);
  };
  const check = (name, key) => { const i = el("input"); i.type = "checkbox"; i.checked = S[key]; i.onchange = () => { S[key] = i.checked; save("style", S); redraw(); }; return field(name, i); };
  const period = key => {
    const i = el("input"), decimal = key === "bbm"; i.type = "number"; i.min = decimal ? 0.5 : 2; i.max = decimal ? 5 : 500; i.step = decimal ? 0.1 : 1; i.value = state.periods[key];
    i.title = "Période";
    i.onchange = () => {
      const v = decimal ? parseFloat(i.value) : parseInt(i.value, 10);
      if (!(v >= +i.min && v <= +i.max)) { i.value = state.periods[key]; return; }
      state.periods[key] = v; save("periods", state.periods); renderIndicatorMenu(); reload(true);
    };
    return i;
  };
  const indColor = key => color(state.colors[key], v => { state.colors[key] = v; save("colors", state.colors); });
  const choose = (name, key, options) => { const i = el("select"); for (const [v, t] of options) { const o = el("option", t); o.value = v; i.append(o); } i.value = S[key]; i.onchange = () => { S[key] = i.value; save("style", S); }; return field(name, i); };
  const decimal = (name, key, min, max, step) => { const i = el("input"); i.type = "number"; i.min = min; i.max = max; i.step = step; i.value = S[key]; i.onchange = () => { const v = parseFloat(i.value); if (!(v >= min && v <= max)) { i.value = S[key]; return; } S[key] = v; save("style", S); }; return field(name, i); };
  const presets = el("div", null, "presets");
  for (const [name, theme] of Object.entries(THEMES)) {
    const b = el("button", name);
    b.onclick = () => { Object.assign(S, theme, {borderUp:theme.up, borderDown:theme.down, wickUp:theme.up, wickDown:theme.down}); save("style", S); renderSettings(); redraw(); };
    presets.append(b);
  }
  const reset = el("button", "Tout réinitialiser");
  reset.onclick = () => {
    Object.assign(S, DEFAULT_STYLE); Object.assign(state.colors, DEFAULT_COLORS); Object.assign(state.periods, DEFAULT_PERIODS);
    save("style", S); save("colors", state.colors); save("periods", state.periods); renderSettings(); renderIndicatorMenu(); applyTheme(); reload(true);
  };
  const close = el("button", "Fermer ✕"); close.onclick = () => box.classList.remove("open");
  const h = t => el("h4", t);
  const top = el("div", null, "field"); top.append(el("b", "Réglages du graphique"), close);
  box.replaceChildren(top,
    h("Thèmes"), presets,
    h("Bougies"), styleColor("Hausse", "up", ["borderUp","wickUp"]), styleColor("Baisse", "down", ["borderDown","wickDown"]),
    check("Afficher les bordures", "borders"), styleColor("Bordure hausse", "borderUp"), styleColor("Bordure baisse", "borderDown"),
    styleColor("Mèche hausse", "wickUp"), styleColor("Mèche baisse", "wickDown"),
    h("Fond et affichage"), styleColor("Fond", "bg"), styleColor("Grille", "grid"), styleColor("Texte", "text"), styleColor("Ligne / aire", "line"),
    check("Grille verticale", "vgrid"), check("Grille horizontale", "hgrid"), check("Ligne du dernier prix", "lastLine"), check("Compte à rebours", "countdown"),
    h("Structure (FVG, PO3)"),
    choose("FVG : unité supérieure en plus", "fvgTf", [["", "Aucune"], ["15m", "15 min"], ["1h", "1 h"], ["4h", "4 h"], ["1d", "1 jour"], ["1w", "1 semaine"]]),
    decimal("FVG : taille minimale (× bougie moyenne)", "fvgMin", 0, 5, 0.1), check("FVG : afficher les comblés", "fvgFilled"),
    choose("PO3 : unité supérieure", "po3Tf", [["1h", "1 h"], ["4h", "4 h"], ["1d", "1 jour"], ["1w", "1 semaine"]]),
    h("Indicateurs (période, couleur)"),
    ...["sma20","sma50","sma200","ema9","ema21"].map(k => field(k.startsWith("sma") ? "SMA" : "EMA", period(k), indColor(k))),
    field("Bollinger (période, écart)", period("bb"), period("bbm"), indColor("bb")),
    field("RSI", period("rsi"), indColor("rsi")),
    field("MACD", period("macd_fast"), period("macd_slow"), period("macd_signal")),
    field("MACD / signal", indColor("macd"), indColor("macd_signal")),
    field("VWAP", indColor("vwap")),
    field("Moyenne du volume", period("vol_ma"), indColor("vol_ma")), field("MFI", period("mfi"), indColor("mfi")),
    field("CMF", period("cmf"), indColor("cmf")), field("Force Index", period("force"), indColor("force")),
    field("CVD / OBV", indColor("cvd"), indColor("obv")), field("A/D / oscillateur", indColor("ad"), indColor("vol_osc")),
    h(""), reset);
}
$("setBtn").onclick = () => openDrawer($("settings").classList.contains("open") ? "" : "settings");

/* ---------- dessins ---------- */
const svgIcon = p => `<svg viewBox="0 0 24 24" width="20" height="20" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round">${p}</svg>`;
const dot = (x, y) => `<circle cx="${x}" cy="${y}" r="2.2"/>`;
const TOOLS = {
  "":    {name:"Curseur / sélection", icon:'<path d="M6 3l12 9-5.5 1 3 6-2.5 1.2-3-6-4 3.8z"/>'},
  t:     {name:"Ligne de tendance", n:2, key:"KeyT", icon:'<path d="M6.5 17.5l11-11"/>' + dot(5,19) + dot(19,5)},
  ray:   {name:"Rayon", n:2, icon:'<path d="M6.5 17.5L21 3"/>' + dot(5,19) + dot(12,12)},
  x:     {name:"Ligne étendue", n:2, icon:'<path d="M3 21L21 3"/>' + dot(9,15) + dot(15,9)},
  h:     {name:"Ligne horizontale", n:1, key:"KeyH", icon:'<path d="M2 12h7.5M14.5 12H22"/>' + dot(12,12)},
  v:     {name:"Ligne verticale", n:1, key:"KeyV", icon:'<path d="M12 2v7.5M12 14.5V22"/>' + dot(12,12)},
  c:     {name:"Canal parallèle", n:3, icon:'<path d="M3 15L15 3M9 21L21 9"/>'},
  r:     {name:"Rectangle / zone", n:2, key:"KeyR", icon:'<rect x="4" y="6" width="16" height="12" rx="1"/>'},
  arrow: {name:"Flèche", n:2, icon:'<path d="M5 19L19 5M10 5h9v9"/>'},
  f:     {name:"Retracement de Fibonacci", n:2, key:"KeyF", icon:'<path d="M3 4h18M3 9.5h18M3 14.5h18M3 20h18"/>'},
  long:  {name:"Position achat (long)", n:1, icon:'<path d="M3 3h18v18H3zM3 14h18"/><path d="M12 11V6M9.5 8.5L12 6l2.5 2.5" stroke="#26a69a"/>'},
  short: {name:"Position vente (short)", n:1, icon:'<path d="M3 3h18v18H3zM3 10h18"/><path d="M12 13v5M9.5 15.5L12 18l2.5-2.5" stroke="#ef5350"/>'},
  text:  {name:"Texte", n:1, icon:'<path d="M5 6V4h14v2M12 4v16M9 20h6"/>'},
  brush: {name:"Pinceau", icon:'<path d="M14 4l6 6-9 9-6 1 1-6z"/>'},
  m:     {name:"Mesure", n:2, icon:'<path d="M3 16L16 3l5 5L8 21zM7 12l2 2M10 9l2 2M13 6l2 2"/>'}
};
TOOLS.vp = {name:"Volume profile (plage fixe)", n:2, icon:'<path d="M4 4h6M4 8h12M4 12h9M4 16h15M4 20h7"/>'};
const TOOL_GROUPS = [[""], ["t","ray","x","h","v","c"], ["r","arrow","brush","text"], ["f","long","short","m","vp"]];
const ACTIONS = {
  magnet: {name:"Aimant (colle aux mèches et clôtures)", toggle:true, icon:'<path d="M5 4v8a7 7 0 0 0 14 0V4h-4v8a3 3 0 0 1-6 0V4zM5 8h4M15 8h4"/>'},
  locked: {name:"Verrouiller les dessins", toggle:true, icon:'<rect x="5" y="11" width="14" height="9" rx="1.5"/><path d="M8 11V8a4 4 0 0 1 8 0v3"/>'},
  hidden: {name:"Masquer les dessins", toggle:true, icon:'<path d="M2 12s4-6.5 10-6.5S22 12 22 12s-4 6.5-10 6.5S2 12 2 12z"/><circle cx="12" cy="12" r="3"/>'},
  undo:   {name:"Annuler (Ctrl+Z)", icon:'<path d="M9 14L4 9l5-5M4 9h10a6 6 0 0 1 0 12h-3"/>'},
  redo:   {name:"Rétablir (Ctrl+Y)", icon:'<path d="M15 14l5-5-5-5M20 9H10a6 6 0 0 0 0 12h3"/>'},
  clear:  {name:"Supprimer (la sélection, sinon tout)", icon:'<path d="M4 7h16M10 4h4M6 7l1 13h10l1-13M10 11v5M14 11v5"/>'}
};
const COLORS = ["#2962ff","#26a69a","#ef5350","#ff9800","#e040fb","#ffffff","#000000"];
const DEFAULT_PEN = {f:"#ff9800", long:"#2962ff", short:"#2962ff", text:"#2962ff", m:"#26a69a", brush:"#ff9800"};

const flags = {magnet:false, locked:false, hidden:false, ...load("flags", {})};
const pens = load("pens", {});
const newId = () => Date.now().toString(36) + Math.random().toString(36).slice(2, 7);
// anciens dessins (versions précédentes : points a et b) -> liste de points
for (const sym in state.drawings) {
  state.drawings[sym] = (Array.isArray(state.drawings[sym]) ? state.drawings[sym] : []).map(d =>
    d && d.pts ? d : d && d.a ? {id:newId(), type:d.type, pts:d.b ? [d.a, d.b] : [d.a]} : null).filter(Boolean);
}
save("drawings", state.drawings);

let selected = null, drag = null, swallow = false, styleFor = "", undoStacks = {}, redoStacks = {};
const list = () => state.drawings[state.symbol] ||= [];
const byId = id => list().find(d => d.id === id);
const ready = () => chart && data && data.symbol === state.symbol && chart.panes().length;
const esc = s => String(s).replace(/[&<>"]/g, c => ({"&":"&amp;", "<":"&lt;", ">":"&gt;", '"':"&quot;"}[c]));

/* conversions temps / prix <-> pixels */
function indexOf(t) {
  const c = data.candles, n = c.length, step = SECONDS[state.tf];
  if (t <= c[0].time) return (t - c[0].time) / step;
  if (t >= c[n - 1].time) return n - 1 + (t - c[n - 1].time) / step;
  let lo = 0, hi = n - 1;
  while (hi - lo > 1) { const m = (lo + hi) >> 1; if (c[m].time <= t) lo = m; else hi = m; }
  return lo + (t - c[lo].time) / (c[hi].time - c[lo].time);
}
function timeOf(i) {
  const c = data.candles, n = c.length, step = SECONDS[state.tf];
  if (i <= 0) return c[0].time + i * step;
  if (i >= n - 1) return c[n - 1].time + (i - n + 1) * step;
  const lo = Math.floor(i);
  return c[lo].time + (i - lo) * (c[lo + 1].time - c[lo].time);
}
function xAt(t) {
  const index = indexOf(t), base = Math.floor(index), ts = chart.timeScale();
  const a = ts.logicalToCoordinate(base), b = ts.logicalToCoordinate(base + 1);
  return a == null || b == null ? null : a + (index - base) * (b - a);
}
function logicalAt(x) {      // position fractionnaire (en bougies) sous le pixel x
  const ts = chart.timeScale(), l = ts.coordinateToLogical(x); if (l == null) return null;
  const a = ts.logicalToCoordinate(l), b = ts.logicalToCoordinate(l + 1);
  return a == null || b == null || a === b ? l : l + (x - a) / (b - a);
}
const yAt = p => main.priceToCoordinate(p);
function pointAt(x, y, free) {
  const l = logicalAt(x); if (l == null) return null;
  const i = free ? l : Math.round(l);
  let p = main.coordinateToPrice(y); if (p == null) return null;
  if (flags.magnet && !free && i >= 0 && i < data.candles.length) {
    const c = state.type === "heikin" ? data.ha[i] : data.candles[i];
    let best = 30;
    for (const v of [c.open, c.high, c.low, c.close]) { const gap = Math.abs(yAt(v) - y); if (gap < best) { best = gap; p = v; } }
  }
  return {t:timeOf(i), p};
}

/* forme d'un dessin : image SVG + zones cliquables + poignées */
function geometry(d) {
  const W = +$("overlay").getAttribute("width"), H = +$("overlay").getAttribute("height");
  const src = d.live ? [d.pts[0], {...d.pts[1], t:data.candles[data.candles.length - 1].time}] : d.pts;
  const pts = src.map(q => ({x:xAt(q.t), y:yAt(q.p)}));
  if (!pts.length || pts.some(q => q.x == null || q.y == null)) return null;
  const color = d.color || DEFAULT_PEN[d.type] || "#2962ff", width = d.width || 2;
  const g = {svg:"", segs:[], boxes:[], handles:pts.map((q, k) => [q.x, q.y, k])};
  const [a, b, c] = pts;
  const line = (x1, y1, x2, y2, hit = true, col = color, w = width) => {
    g.svg += `<line x1="${x1}" y1="${y1}" x2="${x2}" y2="${y2}" stroke="${col}" stroke-width="${w}" stroke-linecap="round"${d.dash ? ' stroke-dasharray="7 5"' : ""}/>`;
    if (hit) g.segs.push([x1, y1, x2, y2]);
  };
  const rect = (x, y, w, h, fill, stroke, hit = true) => {
    g.svg += `<rect x="${x}" y="${y}" width="${Math.max(w, 0)}" height="${Math.max(h, 0)}" fill="${fill}" stroke="${stroke}" stroke-width="1"/>`;
    if (hit) g.boxes.push([x, y, w, h]);
  };
  const text = (x, y, s, col = color, size = 11) => g.svg += `<text x="${x}" y="${y}" fill="${col}" font-size="${size}">${esc(s)}</text>`;
  const extend = (p, q) => { const dx = q.x - p.x, dy = q.y - p.y, len = Math.hypot(dx, dy) || 1, k = (W + H + 4000) / len; return {x:q.x + dx * k, y:q.y + dy * k}; };

  if (d.type === "h") { line(0, a.y, W, a.y); text(W - 78, a.y - 5, fmt(d.pts[0].p)); g.handles = [[Math.min(Math.max(a.x, 8), W - 8), a.y, 0]]; }
  else if (d.type === "v") { line(a.x, 0, a.x, H); text(a.x + 5, H - 6, timeText(Math.round(d.pts[0].t), true)); g.handles = [[a.x, Math.min(Math.max(a.y, 8), H - 8), 0]]; }
  else if (d.type === "text") {
    const size = 12 + (d.width || 2) * 2, w = [...(d.text || "")].length * size * 0.58;
    text(a.x, a.y, d.text || "", color, size); g.boxes.push([a.x - 3, a.y - size, w + 6, size + 6]);
  }
  else if (d.type === "brush") {
    g.svg += `<polyline points="${pts.map(q => q.x + "," + q.y).join(" ")}" fill="none" stroke="${color}" stroke-width="${width}" stroke-linejoin="round" stroke-linecap="round"/>`;
    for (let i = 1; i < pts.length; i++) g.segs.push([pts[i-1].x, pts[i-1].y, pts[i].x, pts[i].y]);
    g.handles = [];
  }
  else if (d.type === "vp") { if (b) vpShape(d, g, a, b, W, H, src); }
  else if (!b) return g;                                   // en cours de tracé
  else if (d.type === "t") line(a.x, a.y, b.x, b.y);
  else if (d.type === "ray") { const e = extend(a, b); line(a.x, a.y, e.x, e.y); }
  else if (d.type === "x") { const e = extend(a, b), s = extend(b, a); line(s.x, s.y, e.x, e.y); }
  else if (d.type === "arrow") {
    line(a.x, a.y, b.x, b.y);
    const angle = Math.atan2(b.y - a.y, b.x - a.x), head = 8 + width * 2;
    g.svg += `<polygon points="${b.x},${b.y} ${b.x - head * Math.cos(angle - .45)},${b.y - head * Math.sin(angle - .45)} ${b.x - head * Math.cos(angle + .45)},${b.y - head * Math.sin(angle + .45)}" fill="${color}"/>`;
  }
  else if (d.type === "c") {
    line(a.x, a.y, b.x, b.y);
    if (c) {
      const dy = c.y - (b.x === a.x ? a.y : a.y + (b.y - a.y) * (c.x - a.x) / (b.x - a.x));
      g.svg += `<polygon points="${a.x},${a.y} ${b.x},${b.y} ${b.x},${b.y + dy} ${a.x},${a.y + dy}" fill="${color}1f"/>`;
      line(a.x, a.y + dy, b.x, b.y + dy);
    }
  }
  else if (d.type === "r") rect(Math.min(a.x, b.x), Math.min(a.y, b.y), Math.abs(b.x - a.x), Math.abs(b.y - a.y), color + "26", color);
  else if (d.type === "f") {
    const left = Math.min(a.x, b.x), right = Math.max(a.x, b.x, left + 60);
    line(a.x, a.y, b.x, b.y, true, "#787b86", 1);
    for (const r of [0, .236, .382, .5, .618, .786, 1]) {
      const p = d.pts[1].p + (d.pts[0].p - d.pts[1].p) * r, y = yAt(p);
      line(left, y, right, y, true, color, 1); text(left + 2, y - 3, `${r} — ${fmt(p)}`);
    }
  }
  else if (d.type === "long" || d.type === "short") {
    const [entry, target, stop] = d.pts, x = a.x, w = b.x - a.x;
    const percent = p => ((p / entry.p - 1) * 100).toFixed(2) + " %";
    const ratio = Math.abs(entry.p - stop.p) ? Math.abs(target.p - entry.p) / Math.abs(entry.p - stop.p) : 0;
    rect(x, Math.min(a.y, b.y), w, Math.abs(b.y - a.y), "#26a69a33", "#26a69a");
    rect(x, Math.min(a.y, c.y), w, Math.abs(c.y - a.y), "#ef535033", "#ef5350");
    line(x, a.y, x + w, a.y, true, color, width);
    text(x + 4, b.y + (b.y < a.y ? 13 : -5), `Cible ${fmt(target.p)} (${percent(target.p)})`, "#26a69a");
    text(x + 4, c.y + (c.y < a.y ? 13 : -5), `Stop ${fmt(stop.p)} (${percent(stop.p)})`, "#ef5350");
    text(x + 4, a.y - 5, `${d.type === "long" ? "Achat" : "Vente"} ${fmt(entry.p)} · R/R ${ratio.toFixed(2)}`, color);
    g.handles = [[x, a.y, 0], [x, b.y, 1], [x, c.y, 2], [x + w, a.y, "w"]];
  }
  else if (d.type === "m") {
    const diff = d.pts[1].p - d.pts[0].p, col = diff >= 0 ? "#26a69a" : "#ef5350";
    const bars = Math.round(indexOf(d.pts[1].t) - indexOf(d.pts[0].t)), top = Math.min(a.y, b.y), left = Math.min(a.x, b.x);
    rect(left, top, Math.abs(b.x - a.x), Math.abs(b.y - a.y), col + "33", col);
    line(a.x, a.y, b.x, b.y, false, col, 1);
    text(left + 4, top - 6, `${diff >= 0 ? "+" : ""}${fmt(diff)} (${(diff / d.pts[0].p * 100).toFixed(2)} %) · ${bars} bougies`, col);
  }
  return g;
}
function distance(px, py, [x1, y1, x2, y2]) {
  const dx = x2 - x1, dy = y2 - y1, len = dx * dx + dy * dy;
  const k = len ? Math.max(0, Math.min(1, ((px - x1) * dx + (py - y1) * dy) / len)) : 0;
  return Math.hypot(px - x1 - k * dx, py - y1 - k * dy);
}
function hitTest(x, y) {
  if (flags.hidden || !ready()) return null;
  const chosen = byId(selected), g0 = chosen && geometry(chosen);
  if (g0 && !flags.locked) for (const [hx, hy, k] of g0.handles) if (Math.hypot(x - hx, y - hy) <= 9) return {d:chosen, handle:k};
  for (const d of [...list()].reverse()) {
    const g = geometry(d); if (!g) continue;
    if (g.segs.some(s => distance(x, y, s) <= 7) || g.boxes.some(([bx, by, w, h]) => x >= bx && x <= bx + w && y >= by && y <= by + h)) return {d, handle:null};
  }
  return null;
}
function renderOverlay() {
  requestAnimationFrame(renderOverlay);
  updateCountdown();
  if (!ready()) { if (lastSvg) $("overlay").innerHTML = lastSvg = ""; updateStyleBar(); return; }
  const width = $("chart").clientWidth - chart.priceScale("right").width(), height = chart.panes()[0].getHeight();
  if (!(width > 0 && height > 0)) return;
  $("overlay").setAttribute("width", width); $("overlay").setAttribute("height", height);
  let svg = "";
  const vp = data.profile;
  if (state.on.vp && vp) {
    const max = Math.max(...vp.rows);
    vp.rows.forEach((v, i) => {
      const top = yAt(vp.low + (i + 1) * vp.step), bottom = yAt(vp.low + i * vp.step);
      if (top == null || bottom == null) return;
      const mid = vp.low + (i + .5) * vp.step, len = v / max * width * 0.22;
      svg += `<rect x="${width - len}" y="${top}" width="${len}" height="${Math.max(bottom - top - 1, 1)}" fill="${mid >= vp.val && mid <= vp.vah ? "#26c6da44" : "#787b8633"}"/>`;
    });
  }
  svg += safe(fvgSvg, width) + safe(po3Svg, width) + safe(wallsSvg, width) + safe(fpSvg, width, height) + safe(tapeSvg, width, height);
  if (!flags.hidden) {
    for (const d of list()) {
      const g = geometry(d); if (!g) continue;
      svg += g.svg;
      if (d.id === selected && !flags.locked) svg += g.handles.map(([x, y]) => `<circle class="handle" cx="${x}" cy="${y}" r="5" fill="#fff" stroke="#2962ff" stroke-width="2"/>`).join("");
    }
  }
  if (tool && pending.length && mouse) {
    const g = geometry({type:tool, pts:[...pending, mouse], ...pens[tool]});
    if (g) svg += g.svg;
  }
  if (svg !== lastSvg) $("overlay").innerHTML = lastSvg = svg;
  updateStyleBar();
}

/* historique, sélection, modifications */
function persist() { save("drawings", state.drawings); }
function snapshot() {
  (undoStacks[state.symbol] ||= []).push(JSON.stringify(list()));
  if (undoStacks[state.symbol].length > 60) undoStacks[state.symbol].shift();
  redoStacks[state.symbol] = [];
}
function travel(from, to) {
  const stack = from[state.symbol];
  if (!stack || !stack.length) return;
  (to[state.symbol] ||= []).push(JSON.stringify(list()));
  state.drawings[state.symbol] = JSON.parse(stack.pop()); selected = null; pending = []; persist();
}
const undo = () => travel(undoStacks, redoStacks), redo = () => travel(redoStacks, undoStacks);
function removeDrawings() {
  if (!list().length) return;
  snapshot();
  if (byId(selected)) state.drawings[state.symbol] = list().filter(d => d.id !== selected);
  else { state.drawings[state.symbol] = []; toast("Dessins effacés — Ctrl+Z pour annuler", 3000); }
  selected = null; persist();
}
function addDrawing(type, pts, extra) {
  snapshot();
  const d = {id:newId(), type, pts, ...pens[type], ...extra};
  list().push(d); persist(); return d;
}
function change(id, values) {
  const d = byId(id); if (!d) return;
  snapshot();
  const now = byId(id); Object.assign(now, values);
  if (!("text" in values)) { pens[now.type] = {...pens[now.type], ...values}; save("pens", pens); }
  persist(); styleFor = "";
}
function updateStyleBar() {
  const d = !tool && !flags.hidden && ready() ? byId(selected) : null, bar = $("styleBar");
  const key = d ? [d.id, d.color, d.width, d.dash, d.res].join("|") : "";
  if (key === styleFor) return;
  styleFor = key; bar.style.display = d ? "flex" : "none";
  if (!d) return bar.replaceChildren();
  const button = (label, title, run, on) => { const b = el("button", label, on ? "on" : ""); b.title = title; b.onclick = run; return b; };
  const current = d.color || DEFAULT_PEN[d.type] || "#2962ff";
  const nodes = [el("b", TOOLS[d.type].name)];
  if (d.type === "vp") {
    const sel = el("select");
    for (const [v, t] of [["auto","Précision : auto"],["1m","Données 1 min"],["5m","Données 5 min"],["15m","Données 15 min"],["1h","Données 1 h"],["chart","Unité du graphique"]]) { const o = el("option", t); o.value = v; sel.append(o); }
    sel.value = d.res || "auto"; sel.onchange = () => change(d.id, {res:sel.value}); nodes.push(sel);
  } else if (d.type !== "m") {
    for (const col of COLORS) {
      const s = button("", col, () => change(d.id, {color:col})); s.className = "swatch" + (col === current ? " on" : ""); s.style.background = col; nodes.push(s);
    }
    const custom = el("input"); custom.type = "color"; custom.value = current; custom.title = "Autre couleur"; custom.onchange = () => change(d.id, {color:custom.value}); nodes.push(custom);
    for (const w of [1, 2, 4]) nodes.push(button(d.type === "text" ? ["A-", "A", "A+"][[1,2,4].indexOf(w)] : w + " px", "Épaisseur", () => change(d.id, {width:w}), (d.width || 2) === w));
    if (!["text","brush","r"].includes(d.type)) nodes.push(button("- - -", "Pointillés", () => change(d.id, {dash:!d.dash}), d.dash));
  }
  if (d.type === "text") nodes.push(button("Modifier", "Modifier le texte", () => editText(d)));
  nodes.push(button("🗑", "Supprimer (touche Suppr)", removeDrawings));
  bar.replaceChildren(...nodes);
}
function editText(d, point, x, y) {
  const box = $("textBox");
  if (d) { x = xAt(d.pts[0].t); y = yAt(d.pts[0].p); }
  const sym = state.symbol;
  box.value = d ? d.text : ""; box.style.display = "block";
  box.style.left = Math.max(4, Math.min(x, $("stage").clientWidth - 230)) + "px"; box.style.top = Math.max(4, y - 24) + "px";
  const close = keep => {
    if (box.style.display === "none") return;
    box.style.display = "none"; box.onkeydown = box.onblur = null;
    const value = box.value.trim();
    if (!keep || !value || sym !== state.symbol) return;
    if (d) change(d.id, {text:value}); else selected = addDrawing("text", [point], {text:value}).id;
  };
  box.onkeydown = e => { e.stopPropagation(); if (e.key === "Enter") close(true); if (e.key === "Escape") close(false); };
  box.onblur = () => close(true);
  setTimeout(() => box.focus(), 0);
}

/* outils */
function setTool(t) {
  tool = t; pending = []; mouse = null; drag = null;
  if (t) { selected = null; if (flags.hidden) setFlag("hidden", false); }
  $("stage").classList.toggle("drawing", !!t); $("stage").classList.remove("over");
  document.querySelectorAll("[data-tool]").forEach(b => b.classList.toggle("on", b.dataset.tool === t));
  const n = TOOLS[t].n;
  $("hint").textContent = !t ? "" : TOOLS[t].name + " : " + (t === "brush" ? "maintiens le clic et dessine" : t === "text" ? "clique où écrire" :
    n === 1 ? "clique sur le graphique" : n === 2 ? "clique le 1er point puis le 2e (ou glisse)" : "clique 2 points pour la ligne, puis un 3e pour la largeur") + " · Échap pour annuler";
  $("hint").style.display = t ? "block" : "none";
}
const resetDrawing = () => { selected = null; setTool(""); $("textBox").onblur = null; $("textBox").style.display = "none"; };
function setFlag(name, value) {
  flags[name] = value; save("flags", flags);
  if (name === "hidden" && value) selected = null;
  document.querySelectorAll(`[data-action=${name}]`).forEach(b => b.classList.toggle("on", value));
}
function action(name) {
  if (ACTIONS[name].toggle) return setFlag(name, !flags[name]);
  if (!ready()) return;
  if (name === "undo") undo(); else if (name === "redo") redo(); else removeDrawings();
}
function buildToolbar() {
  const button = (attr, key, info) => {
    const b = el("button"); b.dataset[attr] = key; b.title = info.name; b.setAttribute("aria-label", info.name); b.innerHTML = svgIcon(info.icon);
    b.onclick = () => attr === "tool" ? setTool(key) : action(key);
    if (attr === "tool" ? key === tool : info.toggle && flags[key]) b.classList.add("on");
    return b;
  };
  const nodes = [];
  for (const group of TOOL_GROUPS) nodes.push(...group.map(k => button("tool", k, TOOLS[k])), el("hr"));
  nodes.push(...Object.keys(ACTIONS).map(k => button("action", k, ACTIONS[k])));
  $("tools").replaceChildren(...nodes);
  const entry = (attr, key, info) => {
    const row = el("div"), icon = el("span"); icon.innerHTML = svgIcon(info.icon); row.append(icon, el("span", info.name)); row.dataset[attr === "tool" ? "menuTool" : "menuAction"] = key;
    row.onclick = () => { $("drawMenu").classList.remove("open"); attr === "tool" ? setTool(key) : action(key); };
    return row;
  };
  $("drawMenu").replaceChildren(...Object.keys(TOOLS).map(k => entry("tool", k, TOOLS[k])), el("hr"), ...Object.keys(ACTIONS).map(k => entry("action", k, ACTIONS[k])));
}
buildToolbar();
$("drawBtn").onclick = () => $("drawMenu").classList.toggle("open");

/* souris et tactile : écoutés avant le graphique, pour qu'il ne bouge pas pendant qu'on dessine */
function local(e) { const r = $("overlay").getBoundingClientRect(); return {x:e.clientX - r.left, y:e.clientY - r.top}; }
const inPane = ({x, y}) => x >= 0 && y >= 0 && x <= +$("overlay").getAttribute("width") && y <= +$("overlay").getAttribute("height");
const ours = e => e.target.closest("#styleBar, #textBox, #message");
function grab(e) { e.preventDefault(); e.stopPropagation(); swallow = true; }
function position(type, at) {
  const sign = type === "long" ? 1 : -1, end = pointAt(at.x + 160, at.y, true), entry = pointAt(at.x, at.y);
  const base = yAt(entry.p), target = main.coordinateToPrice(base - sign * 100), stop = main.coordinateToPrice(base + sign * 50);
  return [entry, {t:end.t, p:target}, {t:end.t, p:stop}];
}
$("stage").addEventListener("pointerdown", e => {
  if (ours(e) || !ready()) return;
  if (e.button !== 0) { if (tool) setTool(""); return; }
  const at = local(e); if (!inPane(at)) return;
  if ($("textBox").style.display === "block") { grab(e); $("textBox").blur(); return; }
  if (tool) {
    grab(e);
    const point = pointAt(at.x, at.y, tool === "brush"); if (!point) return;
    mouse = point;
    if (tool === "brush") { pending = [point]; drag = {mode:"brush"}; }
    else if (tool === "text") { setTool(""); editText(null, point, at.x, at.y); }
    else if (tool === "long" || tool === "short") { const type = tool; setTool(""); selected = addDrawing(type, position(type, at)).id; }
    else {
      pending.push(point);
      if (pending.length >= TOOLS[tool].n) finish(); else drag = {mode:"create", from:at};
    }
    return;
  }
  const hit = hitTest(at.x, at.y);
  if (!hit) { selected = null; return; }
  grab(e); selected = hit.d.id;
  if (!flags.locked) drag = {mode:"edit", id:hit.d.id, handle:hit.handle, from:at, start:logicalAt(at.x), pts:hit.d.pts.map(q => ({...q})), moved:false};
}, true);
function finish() {
  const type = tool, pts = pending;
  setTool(""); selected = addDrawing(type, pts).id;
}
for (const name of ["mousedown", "touchstart", "touchmove"])
  $("stage").addEventListener(name, e => { if (swallow && !ours(e)) { e.stopPropagation(); if (e.cancelable) e.preventDefault(); } }, {capture:true, passive:false});
$("stage").addEventListener("dblclick", e => {
  if (tool || ours(e) || !ready()) return;
  const at = local(e), hit = inPane(at) && hitTest(at.x, at.y);
  if (!hit) return;
  e.stopPropagation(); if (hit.d.type === "text" && !flags.locked) editText(hit.d);
}, true);
window.addEventListener("pointermove", e => {
  if (!ready()) return;
  const at = local(e);
  if (tool) {
    const point = pointAt(at.x, at.y, tool === "brush");
    if (point) { mouse = point; if (drag && drag.mode === "brush" && pending.length < 800) pending.push(point); }
    return;
  }
  if (!drag || drag.mode !== "edit") { $("stage").classList.toggle("over", inPane(at) && !ours(e) && !!hitTest(at.x, at.y)); return; }
  if (!drag.moved) { if (Math.hypot(at.x - drag.from.x, at.y - drag.from.y) < 3) return; snapshot(); drag.moved = true; }
  const d = byId(drag.id); if (!d) return;
  if (drag.handle == null) {                     // déplacement de tout le dessin
    const bars = Math.round(logicalAt(at.x) - drag.start), dy = at.y - drag.from.y;
    d.pts = drag.pts.map(q => ({t:timeOf(indexOf(q.t) + bars), p:main.coordinateToPrice(yAt(q.p) + dy)}));
    return;
  }
  const point = pointAt(at.x, at.y); if (!point) return;
  if (d.type === "long" || d.type === "short") {
    const [entry, target, stop] = d.pts, up = d.type === "long";
    const above = (p, ref) => up ? Math.max(p, ref) : Math.min(p, ref), below = (p, ref) => up ? Math.min(p, ref) : Math.max(p, ref);
    if (drag.handle === "w") { const end = timeOf(Math.max(indexOf(point.t), indexOf(entry.t) + 2)); target.t = stop.t = end; }
    else if (drag.handle === 1) target.p = above(point.p, entry.p);
    else if (drag.handle === 2) stop.p = below(point.p, entry.p);
    else { entry.p = above(below(point.p, target.p), stop.p); entry.t = timeOf(Math.min(indexOf(point.t), indexOf(target.t) - 2)); }
  } else d.pts[drag.handle] = point;
});
window.addEventListener("pointerup", e => {
  setTimeout(() => swallow = false, 0);
  if (!drag) return;
  const done = drag; drag = null;
  if (!ready()) return;
  if (done.mode === "brush") { if (pending.length > 1) finish(); else pending = []; }
  else if (done.mode === "create" && tool) {      // tracé en glissant
    const at = local(e);
    if (Math.hypot(at.x - done.from.x, at.y - done.from.y) > 8) {
      const point = pointAt(at.x, at.y);
      if (point) { pending.push(point); if (pending.length >= TOOLS[tool].n) finish(); }
    }
  }
  else if (done.moved) persist();
});
window.addEventListener("pointercancel", () => { drag = null; swallow = false; });
document.addEventListener("keydown", e => {
  if (e.key === "Escape") { resetDrawing(); openDrawer(""); document.querySelectorAll(".menu").forEach(m => m.classList.remove("open")); return; }
  if (e.target.tagName === "INPUT" || e.target.tagName === "SELECT") return;
  const key = e.key.toLowerCase();
  if ((e.ctrlKey || e.metaKey) && key === "z") { e.preventDefault(); e.shiftKey ? action("redo") : action("undo"); }
  else if ((e.ctrlKey || e.metaKey) && key === "y") { e.preventDefault(); action("redo"); }
  else if ((key === "delete" || key === "backspace") && byId(selected)) { e.preventDefault(); removeDrawings(); }
  else if (e.altKey && !e.ctrlKey) { const t = Object.keys(TOOLS).find(k => TOOLS[k].key === e.code); if (t) { e.preventDefault(); setTool(t); } }
});

/* ---------- unités supérieures, FVG, PO3, profils de volume, flux ---------- */
const safe = (fn, ...a) => { try { return fn(...a); } catch (e) { console.error(e); return ""; } };
const qty = v => v >= 100 ? compact(v) : v.toLocaleString("fr-FR", {maximumSignificantDigits:3});
const ohlcCache = {};
function ohlc(tf) {
  if (tf === state.tf && data) return data.candles;
  const e = ohlcCache[state.symbol + "|" + tf] ||= {candles:null, at:0, busy:false};
  if (!e.busy && Date.now() - e.at > 15000) {
    e.busy = true;
    fetchJson("/api/ohlcv?" + new URLSearchParams({symbol:state.symbol, tf})).then(j => { e.candles = j.candles; })
      .catch(() => {}).finally(() => { e.at = Date.now(); e.busy = false; });
  }
  return e.candles;
}

/* FVG : écart entre la mèche de la bougie 1 et celle de la bougie 3 */
const fvgCache = new Map();
function fvgCompute(c) {
  const n = c.length, S = state.style; if (n < 5) return [];
  let sum = 0, cnt = 0;
  for (let i = Math.max(0, n - 50); i < n; i++) { sum += c[i].high - c[i].low; cnt++; }
  const min = sum / cnt * S.fvgMin, out = [];
  for (let i = Math.max(2, n - 300); i < n; i++) {
    const a = c[i - 2], k = c[i], up = k.low > a.high;
    if (!up && !(k.high < a.low)) continue;
    const top = up ? k.low : a.low, bottom = up ? a.high : k.high;
    if (top - bottom < min) continue;
    let rt = top, rb = bottom, filledAt = null;
    for (let j = i + 1; j < n; j++) {
      if (up) { rt = Math.min(rt, c[j].low); if (rt <= bottom) { filledAt = c[j].time; break; } }
      else { rb = Math.max(rb, c[j].high); if (rb >= top) { filledAt = c[j].time; break; } }
    }
    out.push({up, t0:c[i - 1].time, top:filledAt || !up ? top : rt, bottom:filledAt || up ? bottom : rb, filledAt});
  }
  const open = out.filter(g => !g.filledAt).slice(-40), done = S.fvgFilled ? out.filter(g => g.filledAt).slice(-20) : [];
  return [...done, ...open];
}
function fvgOf(candles, tag) {
  const l = candles[candles.length - 1], S = state.style;
  const key = [state.symbol, tag, candles.length, l.time, l.high, l.low, l.close, S.fvgMin, S.fvgFilled].join("|");
  if (!fvgCache.has(key)) { fvgCache.set(key, fvgCompute(candles)); if (fvgCache.size > 12) fvgCache.delete(fvgCache.keys().next().value); }
  return fvgCache.get(key);
}
function fvgSvg(W) {
  if (!state.on.fvg) return "";
  const S = state.style; let svg = "";
  const paint = (candles, tag) => {
    for (const g of fvgOf(candles, tag)) {
      const col = g.up ? S.up : S.down;
      const x1 = xAt(g.t0), x2 = g.filledAt ? xAt(g.filledAt) : W, yT = yAt(g.top), yB = yAt(g.bottom);
      if ([x1, x2, yT, yB].some(v => v == null) || x2 < 0 || x1 > W) continue;
      const mid = (yT + yB) / 2;
      svg += `<rect x="${x1}" y="${yT}" width="${Math.max(x2 - x1, 1)}" height="${Math.max(yB - yT, 1)}" fill="${col}${g.filledAt ? "0d" : tag ? "1c" : "2e"}" stroke="${tag ? col : "none"}" stroke-dasharray="4 3"/>` +
        `<line x1="${x1}" x2="${x2}" y1="${mid}" y2="${mid}" stroke="${col}" stroke-opacity=".5" stroke-dasharray="2 4"/>` +
        `<text x="${Math.max(x1, 0) + 3}" y="${yT + 10}" fill="${col}" font-size="10">FVG${tag ? " " + tag : ""}${g.filledAt ? " (comblé)" : ""}</text>`;
    }
  };
  paint(data.candles, "");
  if (S.fvgTf && SECONDS[S.fvgTf] > SECONDS[state.tf]) { const h = ohlc(S.fvgTf); if (h && h.length) paint(h, S.fvgTf); }
  return svg;
}

/* PO3 : accumulation, manipulation, distribution de la bougie de l'unité supérieure */
function po3Tf() {
  const want = state.style.po3Tf;
  return SECONDS[want] > SECONDS[state.tf] ? want : ["1h", "4h", "1d", "1w"].find(t => SECONDS[t] > SECONDS[state.tf]) || null;
}
function po3Svg(W) {
  if (!state.on.po3) return "";
  const tf = po3Tf(); if (!tf) return "";
  const h = ohlc(tf); if (!h || !h.length) return "";
  const step = SECONDS[tf], c = data.candles, S = state.style, ltf = SECONDS[state.tf];
  const T = (x, y, s, col, size = 10) => `<text x="${x}" y="${y}" fill="${col}" font-size="${size}">${esc(s)}</text>`;
  let svg = "";
  for (const k of h.slice(-3)) {
    const bull = k.close >= k.open, col = bull ? S.up : S.down;
    const x1 = xAt(k.time), x2e = xAt(k.time + step), yH = yAt(k.high), yL = yAt(k.low), yO = yAt(k.open);
    if ([x1, x2e, yH, yL, yO].some(v => v == null)) continue;
    const x2 = Math.min(x2e, W), left = Math.max(x1, 0);
    svg += `<rect x="${x1}" y="${yH}" width="${Math.max(x2 - x1, 1)}" height="${Math.max(yL - yH, 1)}" fill="${col}12" stroke="${col}66" stroke-dasharray="5 4"/>` +
      `<line x1="${x1}" x2="${x2}" y1="${yO}" y2="${yO}" stroke="${col}" stroke-dasharray="6 4"/>` + T(left + 4, yO - 4, "Open " + tf, col);
    const sub = c.filter(q => q.time >= k.time && q.time < k.time + step);
    let note = "";
    if (sub.length >= 3 && sub[0].time <= k.time + ltf) {
      let hi = sub[0], lo = sub[0];
      for (const q of sub) { if (q.high > hi.high) hi = q; if (q.low < lo.low) lo = q; }
      const M = bull ? lo : hi, D = bull ? hi : lo, mp = bull ? M.low : M.high, dp = bull ? D.high : D.low;
      const classic = (bull ? k.low < k.open : k.high > k.open) && M.time <= D.time;
      const px = [xAt(k.time), xAt(M.time), xAt(D.time)], py = [yO, yAt(mp), yAt(dp)];
      if (classic && px.every(v => v != null) && py.every(v => v != null)) {
        svg += `<polyline points="${px.map((x, i) => x + "," + py[i]).join(" ")}" fill="none" stroke="#ffffffaa" stroke-width="1.5"/>` +
          `<circle cx="${px[1]}" cy="${py[1]}" r="4" fill="#ff9800"/><circle cx="${px[2]}" cy="${py[2]}" r="4" fill="${col}"/>` +
          T(left + 4, yO + 13, "A accumulation", "#b2b5be") + T(px[1] + 6, py[1] + (bull ? 14 : -7), "M manipulation", "#ff9800") + T(px[2] + 6, py[2] + (bull ? -7 : 14), "D distribution", col);
      } else note = " · pas de manipulation classique";
    }
    svg += T(left + 4, Math.min(yH, yL) + 12, `PO3 ${tf} · ${bull ? "haussier" : "baissier"}${note}`, col, 11);
  }
  const k = h[h.length - 1], col = k.close >= k.open ? S.up : S.down, cx = W - 26;
  const yO = yAt(k.open), yC = yAt(k.close), yH = yAt(k.high), yL = yAt(k.low);
  if ([yO, yC, yH, yL].every(v => v != null))
    svg += `<line x1="${cx}" x2="${cx}" y1="${yH}" y2="${yL}" stroke="${col}" stroke-width="2"/><rect x="${cx - 7}" y="${Math.min(yO, yC)}" width="14" height="${Math.max(Math.abs(yC - yO), 1)}" fill="${col}"/>` + T(cx - 9, yL + 13, tf, col);
  return svg;
}

/* profil de volume à plage fixe */
function profileOf(c, bins = 64) {
  if (!c.length) return null;
  let lo = Infinity, hi = -Infinity, total = 0;
  for (const k of c) { lo = Math.min(lo, k.low); hi = Math.max(hi, k.high); total += k.volume; }
  if (!(hi > lo)) return null;
  const byTime = !(total > 0), step = (hi - lo) / bins, rows = new Array(bins).fill(0);
  for (const k of c) {
    const w = byTime ? 1 : k.volume; if (!(w > 0)) continue;
    const f = Math.min(Math.floor((k.low - lo) / step), bins - 1), l = Math.min(Math.floor((k.high - lo) / step), bins - 1), rng = k.high - k.low;
    if (rng <= 0 || f === l) { rows[f] += w; continue; }
    for (let i = f; i <= l; i++) rows[i] += w * Math.max(Math.min(k.high, lo + (i + 1) * step) - Math.max(k.low, lo + i * step), 0) / rng;
  }
  let poc = 0; rows.forEach((v, i) => { if (v > rows[poc]) poc = i; });
  let a = poc, b = poc, area = rows[poc]; const target = rows.reduce((s, v) => s + v, 0) * 0.7;
  while (area < target && (a > 0 || b < bins - 1)) {
    const below = a > 0 ? rows[a - 1] : -1, above = b < bins - 1 ? rows[b + 1] : -1;
    if (above >= below) area += rows[++b]; else area += rows[--a];
  }
  return {low:lo, step, rows, poc:lo + (poc + .5) * step, vah:lo + (b + 1) * step, val:lo + a * step, byTime, n:c.length};
}
const vpCache = new Map();
function vpSource(d, tA) {
  const chartStep = SECONDS[state.tf];
  let tf = d.res === "chart" ? state.tf : d.res && d.res !== "auto" ? d.res : null;
  if (!tf) {
    tf = state.tf;
    for (const f of ["1m", "5m", "15m", "30m", "1h", "4h"])
      if (SECONDS[f] < chartStep && (data.candles[data.candles.length - 1].time - tA) / SECONDS[f] <= 900) { tf = f; break; }
  }
  const list = tf === state.tf ? data.candles : ohlc(tf);
  return list && list.length ? {tf, list} : {tf:state.tf, list:data.candles};
}
function vpCompute(d, tA, tB) {
  const {tf, list} = vpSource(d, tA), step = SECONDS[tf];
  const sel = list.filter(c => c.time + step > tA && c.time <= tB), l = sel[sel.length - 1];
  const key = [d.id || "tmp", tA, tB, tf, sel.length, l && l.close, l && l.volume].join("|");
  if (!vpCache.has(key)) { const r = profileOf(sel); if (r) r.tf = tf; vpCache.set(key, r); if (vpCache.size > 80) vpCache.delete(vpCache.keys().next().value); }
  return vpCache.get(key);
}
function vpShape(d, g, a, b, W, H, src) {
  const x1 = Math.min(a.x, b.x), x2 = Math.max(a.x, b.x), vp = vpCompute(d, Math.min(src[0].t, src[1].t), Math.max(src[0].t, src[1].t));
  g.handles = [[a.x, H / 2, 0], [b.x, H / 2, 1]];
  g.svg += `<rect x="${x1}" y="0" width="${x2 - x1}" height="${H}" fill="#2962ff10"/>` +
    [x1, x2].map(x => `<line x1="${x}" x2="${x}" y1="0" y2="${H}" stroke="#2962ff" stroke-dasharray="3 4"/>`).join("");
  g.segs.push([x1, 0, x1, H], [x2, 0, x2, H]);
  if (!vp) { g.svg += `<text x="${x1 + 4}" y="16" fill="#b2b5be" font-size="11">Pas de données dans cette plage</text>`; return; }
  const max = Math.max(...vp.rows), room = Math.max(60, (x2 - x1) * 0.75);
  vp.rows.forEach((v, i) => {
    const top = yAt(vp.low + (i + 1) * vp.step), bottom = yAt(vp.low + i * vp.step), mid = vp.low + (i + .5) * vp.step;
    if (top == null || bottom == null) return;
    g.svg += `<rect x="${x1}" y="${top}" width="${v / max * room}" height="${Math.max(bottom - top - 1, 1)}" fill="${mid >= vp.val && mid <= vp.vah ? "#2962ff77" : "#787b8655"}"/>`;
  });
  for (const [p, name, col] of [[vp.vah, "VAH", "#26c6da"], [vp.poc, "POC", "#ffa000"], [vp.val, "VAL", "#26c6da"]]) {
    const y = yAt(p); if (y == null) continue;
    g.svg += `<line x1="${x1}" x2="${W}" y1="${y}" y2="${y}" stroke="${col}" stroke-dasharray="${name === "POC" ? "" : "5 4"}"/><text x="${W - 70}" y="${y - 3}" fill="${col}" font-size="10">${name} ${fmt(p)}</text>`;
    if (name === "POC") g.segs.push([x1, y, W, y]);
  }
  g.svg += `<text x="${x1 + 4}" y="14" fill="#b2b5be" font-size="10">VP · ${vp.n} bougies ${vp.tf}${vp.byTime ? " · temps passé (pas de volume)" : ""}</text>`;
}
function addVpPresets() {
  const menu = $("drawMenu"); menu.append(el("hr"));
  for (const [name, kind] of [["Profil de volume : jour (UTC)", "day"], ["Profil de volume : semaine", "week"], ["Profil de volume : mois", "month"]]) {
    const row = el("div", name);
    row.onclick = () => {
      menu.classList.remove("open"); if (!ready()) return;
      const last = data.candles[data.candles.length - 1], n = new Date(last.time * 1000), day = Date.UTC(n.getUTCFullYear(), n.getUTCMonth(), n.getUTCDate());
      const start = kind === "day" ? day : kind === "week" ? day - ((n.getUTCDay() + 6) % 7) * 86400000 : Date.UTC(n.getUTCFullYear(), n.getUTCMonth(), 1);
      selected = addDrawing("vp", [{t:start / 1000, p:last.close}, {t:last.time, p:last.close}], {live:true}).id;
    };
    menu.append(row);
  }
}
addVpPresets();

/* flux : carnet d'ordres et gros ordres */
const flow = {tab:"book", min:load("flowmin", 0), book:null, bookErr:"", walls:[], busyBook:false, busyTape:false,
  tape:{symbol:"", map:new Map(), trades:[], since:0, quote:"", unit:"", threshold:0, auto:true, err:"", from:null, filling:false}};
const fp = {mult:load("fpmult", 1), ratio:load("fpratio", 3), data:null, busy:false, err:""};
const flowOpen = () => $("flow").classList.contains("open");
function setTab(t) {
  flow.tab = t;
  $("tabBook").classList.toggle("on", t === "book"); $("tabTrades").classList.toggle("on", t === "trades"); $("tabFp").classList.toggle("on", t === "fp");
  $("bookPane").style.display = t === "book" ? "block" : "none"; $("tradesPane").style.display = t === "trades" ? "block" : "none"; $("fpPane").style.display = t === "fp" ? "block" : "none";
  renderBook(); renderTrades(); renderFpInfo(); pollBook(); pollTape(); pollFp();
}
$("tabBook").onclick = () => setTab("book"); $("tabTrades").onclick = () => setTab("trades"); $("tabFp").onclick = () => setTab("fp");
$("flowBtn").onclick = () => { openDrawer(flowOpen() ? "" : "flow"); if (flowOpen()) setTab(flow.tab); };
$("flowClose").onclick = () => openDrawer("");
$("flowMin").value = flow.min || "";
$("flowMin").onchange = () => {
  const v = parseFloat($("flowMin").value.replace(",", "."));
  flow.min = v > 0 ? v : 0; save("flowmin", flow.min); flow.tape.symbol = ""; pollTape();
};
async function pollBook() {
  if (!(state.on.bookwalls || flowOpen() && flow.tab === "book") || flow.busyBook || !data) return;
  const sym = state.symbol; flow.busyBook = true;
  try {
    const j = await fetchJson("/api/book?symbol=" + encodeURIComponent(sym));
    if (sym === state.symbol) {
      flow.book = j; flow.bookErr = "";
      const wall = (levels, side) => {
        if (!levels.length) return null;
        const avg = levels.reduce((s, l) => s + l[1], 0) / levels.length, m = levels.reduce((x, y) => y[1] > x[1] ? y : x);
        return m[1] >= 2.5 * avg ? {p:m[0], size:m[1], side} : null;
      };
      flow.walls = [wall(j.bids, "bid"), wall(j.asks, "ask")].filter(Boolean);
    }
  } catch (e) { if (sym === state.symbol) { flow.book = null; flow.walls = []; flow.bookErr = e.message; } }
  finally { flow.busyBook = false; }
  renderBook();
}
function renderBook() {
  if (!flowOpen() || flow.tab !== "book") return;
  const box = $("bookPane"), B = flow.book;
  if (!B) { box.replaceChildren(el("div", flow.bookErr || "Chargement du carnet…", "block")); return; }
  const N = 14, asks = B.asks.slice(0, N), bids = B.bids.slice(0, N);
  const cum = list => { let s = 0; return list.map(l => (s += l[1])); };
  const ca = cum(asks), cb = cum(bids), top = Math.max(ca[ca.length - 1] || 0, cb[cb.length - 1] || 0) || 1;
  const avg = list => list.reduce((s, l) => s + l[1], 0) / (list.length || 1);
  const row = (l, c, side, big) => {
    const r = el("div", null, "bk"), pct = c / top * 100, rgb = side === "ask" ? "239,83,80" : "38,166,154";
    r.style.background = `linear-gradient(to left, rgba(${rgb},.28) ${pct}%, transparent ${pct}%)`;
    const p = el("span", fmt(l[0])); p.className = side === "ask" ? "down" : "up";
    const s = el("span", qty(l[1]) + (big ? " ◀ mur" : "")); if (big) s.style.fontWeight = "700";
    r.append(p, s, el("span", qty(c))); return r;
  };
  const sa = ca[ca.length - 1] || 0, sb = cb[cb.length - 1] || 0, aa = avg(asks), ab = avg(bids);
  const mid = el("div", `Écart ${fmt(B.asks[0][0] - B.bids[0][0])} · acheteurs ${(sb / ((sa + sb) || 1) * 100).toFixed(0)} %`, "block");
  const head = el("div", null, "bk"); head.append(el("small", "Prix"), el("small", "Taille (" + B.unit + ")"), el("small", "Cumul"));
  box.replaceChildren(head, ...asks.map((l, i) => row(l, ca[i], "ask", l[1] >= 2.5 * aa)).reverse(), mid, ...bids.map((l, i) => row(l, cb[i], "bid", l[1] >= 2.5 * ab)));
}
async function pollTape() {
  if (!(state.on.bigtrades || flowOpen() && flow.tab === "trades") || flow.busyTape || !data) return;
  const sym = state.symbol;
  if (flow.tape.symbol !== sym) flow.tape = {symbol:sym, map:new Map(), trades:[], since:0, quote:"", unit:"", threshold:0, auto:true, err:"", from:null, filling:false};
  const T = flow.tape; flow.busyTape = true;
  try {
    const rng = chart.timeScale().getVisibleLogicalRange();
    const back = rng ? Math.min(1440, Math.max(15, Math.ceil((Date.now() / 1000 - timeOf(Math.max(rng.from, 0))) / 60) + 5)) : 60;
    const j = await fetchJson("/api/trades?" + new URLSearchParams({symbol:sym, since:T.since, min:flow.min || 0, back}));
    if (T === flow.tape) {
      const deeper = T.from != null && j.from != null && j.from < T.from - 500;
      T.err = j.err || ""; T.quote = j.quote; T.unit = j.unit; T.threshold = j.threshold; T.auto = j.auto; T.from = j.from; T.filling = j.filling;
      for (const x of j.trades) T.map.set(x.id, x);
      T.trades = [...T.map.values()].sort((a, b) => a.t - b.t || a.id - b.id);
      if (T.trades.length > 1500) for (const x of T.trades.splice(0, T.trades.length - 1500)) T.map.delete(x.id);
      T.since = deeper || !T.trades.length ? 0 : T.trades[T.trades.length - 1].t - 5000;
    }
  } catch (e) { if (T === flow.tape) T.err = e.message; }
  finally { flow.busyTape = false; }
  renderTrades();
}
const clock = t => { const d = new Date(t); return d.toLocaleTimeString("fr-FR") + "." + String(d.getMilliseconds()).padStart(3, "0"); };
function renderTrades() {
  if (!flowOpen() || flow.tab !== "trades") return;
  const T = flow.tape, shown = T.trades.filter(x => x.value >= T.threshold);
  $("minLabel").textContent = `Seuil en ${T.quote || "USDT"} (vide = auto)`;
  if (T.err && !shown.length) { $("tradesSum").textContent = T.err; $("tradesList").replaceChildren(); return; }
  let buy = 0, sell = 0; for (const x of shown) x.side === "buy" ? buy += x.value : sell += x.value;
  const sum = el("div"); sum.append(el("div", `Seuil : ${qty(T.threshold)} ${T.quote}${T.auto ? " (auto : les 1 % les plus gros)" : ""}`),
    Object.assign(el("div", `Achats ${qty(buy)}`), {className:"up"}), Object.assign(el("div", `Ventes ${qty(sell)}`), {className:"down"}),
    Object.assign(el("div", `Net ${buy >= sell ? "+" : "−"}${qty(Math.abs(buy - sell))}`), {className:buy >= sell ? "up" : "down"}),
    el("small", T.from ? `Ordres exacts depuis ${clock(T.from).slice(0, 8)}${T.filling ? " · historique en cours de chargement…" : ""}` : "Chargement…"),
    el("small", "Un ordre = toutes les exécutions du même sens à moins de 30 ms (balayage du carnet). Survole une ligne pour le détail."));
  $("tradesSum").replaceChildren(sum);
  $("tradesList").replaceChildren(...shown.slice(-60).reverse().map(x => {
    const r = el("div", null, "bk"), s = el("span", fmt(x.p)); s.className = x.side === "buy" ? "up" : "down";
    r.title = `${x.side === "buy" ? "ACHAT" : "VENTE"} agressif · ${qty(x.q)} ${T.unit} · ${x.n} exécution(s) · de ${fmt(x.lo)} à ${fmt(x.hi)}`;
    r.append(el("span", clock(x.t)), s, el("span", qty(x.value))); return r;
  }));
}
function wallsSvg(W) {
  if (!state.on.bookwalls || !flow.book || flow.book.symbol !== data.symbol) return "";
  return flow.walls.map(w => {
    const y = yAt(w.p), col = w.side === "bid" ? "#26a69a" : "#ef5350";
    return y == null ? "" : `<line x1="0" x2="${W}" y1="${y}" y2="${y}" stroke="${col}" stroke-width="2" stroke-opacity=".6"/><text x="6" y="${y - 4}" fill="${col}" font-size="11">Mur ${w.side === "bid" ? "acheteur" : "vendeur"} ${qty(w.size)} ${flow.book.unit}</text>`;
  }).join("");
}
function tapeSvg(W, H) {
  const T = flow.tape;
  if (!state.on.bigtrades || T.symbol !== state.symbol || !T.threshold) return "";
  let svg = "";
  for (const x of T.trades.slice(-400)) {
    if (x.value < T.threshold) continue;
    const cx = xAt(x.t / 1000), cy = yAt(x.p);
    if (cx == null || cy == null || cx < 0 || cx > W || cy < 0 || cy > H) continue;
    const r = Math.min(5 + Math.sqrt(x.value / T.threshold) * 4, 34), col = x.side === "buy" ? "#26a69a" : "#ef5350";
    svg += `<circle cx="${cx}" cy="${cy}" r="${r}" fill="${col}59" stroke="${col}" stroke-width="1.5"/>`;
    if (r >= 12) svg += `<text x="${cx}" y="${cy + 3.5}" text-anchor="middle" fill="#fff" font-size="${Math.min(11, r * .62)}" font-weight="700">${compact(x.value)}</text>`;
  }
  return svg;
}

/* footprint : volume vendu (gauche) et acheté (droite) à chaque prix, bougie par bougie */
async function pollFp() {
  if (!state.on.footprint || fp.busy || !data || !chart) return;
  const sym = state.symbol, tf = state.tf; fp.busy = true;
  try {
    const rng = chart.timeScale().getVisibleLogicalRange(), n = data.candles.length;
    const bars = rng ? Math.min(120, Math.max(10, n - Math.floor(Math.max(rng.from, 0)))) : 40;
    const j = await fetchJson("/api/footprint?" + new URLSearchParams({symbol:sym, tf, bars, mult:fp.mult}));
    if (sym === state.symbol && tf === state.tf) { fp.data = j; fp.err = ""; }
  } catch (e) { if (sym === state.symbol && tf === state.tf) { fp.data = null; fp.err = e.message; } }
  finally { fp.busy = false; }
  renderFpInfo();
}
function renderFpInfo() {
  if (!flowOpen() || flow.tab !== "fp") return;
  $("fpOn").textContent = state.on.footprint ? "Désactiver le footprint" : "Activer le footprint";
  $("fpMult").value = String(fp.mult); $("fpRatio").value = String(fp.ratio);
  const F = fp.data, box = el("div");
  if (!state.on.footprint) box.append(el("div", "Le footprint est désactivé."));
  else if (fp.err) box.append(el("div", fp.err));
  else if (!F) box.append(el("div", "Chargement des exécutions…"));
  else box.append(el("div", `Cellule : ${F.step} ${data ? short(data.symbol).replace(/USDT$/, "") : ""}`), el("div", F.from ? `Exécutions réelles depuis ${clock(F.from).slice(0, 8)}${F.filling ? " · historique en cours de chargement…" : ""}` : "Chargement…"));
  box.append(el("small", "Chaque prix montre le volume vendu (gauche, rouge) et acheté (droite, vert) par les agresseurs. Jaune : déséquilibre diagonal. Cadre jaune : POC de la bougie. Zoome pour lire les chiffres."));
  $("fpInfo").replaceChildren(box);
}
$("fpOn").onclick = () => { state.on.footprint = !state.on.footprint; save("on", state.on); renderIndicatorMenu(); if (data) buildChart(true); pollFp(); renderFpInfo(); };
$("fpMult").onchange = () => { fp.mult = +$("fpMult").value; save("fpmult", fp.mult); fp.data = null; pollFp(); };
$("fpRatio").onchange = () => { fp.ratio = +$("fpRatio").value; save("fpratio", fp.ratio); };
function fpSvg(W, H) {
  if (!state.on.footprint) return "";
  const F = fp.data, S = state.style, note = t => `<text x="${W - 8}" y="14" text-anchor="end" fill="${S.text}" font-size="11">${esc(t)}</text>`;
  if (!F || F.symbol !== state.symbol || F.tf !== state.tf) return note(fp.err || "Footprint : chargement des exécutions…");
  const c = data.candles, n = c.length, xa = xAt(c[n - 1].time), xb = xAt(c[n - 2].time);
  if (xa == null || xb == null) return "";
  const cw = Math.abs(xa - xb), half = cw * .46, text = cw >= 56, step = F.step;
  let max = 0; for (const b of F.bars) for (const r of b.lv) max = Math.max(max, r[1] + r[2]);
  if (!max) return note("Footprint : aucune exécution pour ces bougies");
  const dec = max >= 100 ? 0 : max >= 10 ? 1 : max >= 1 ? 2 : max >= .1 ? 3 : 4;
  const q = v => v <= 0 ? "·" : v >= 10000 ? compact(v) : v.toFixed(dec);
  const up = S.up, down = S.down, ratio = fp.ratio;
  let svg = "", partial = false;
  for (const b of F.bars) {
    const cx = xAt(b.t); if (cx == null || cx < -cw || cx > W + cw || !b.lv.length) continue;
    const old = F.from && b.t * 1000 < F.from; if (old) partial = true;
    const byIdx = new Map(b.lv.map(r => [r[0], r])), barMax = Math.max(...b.lv.map(r => r[1] + r[2]));
    const top = yAt((b.lv[0][0] + 1) * step), bottom = yAt(b.lv[b.lv.length - 1][0] * step);
    if (top == null || bottom == null) continue;
    svg += `<g opacity="${old ? .4 : 1}"><rect x="${cx - half - 1}" y="${top}" width="${half * 2 + 2}" height="${Math.max(bottom - top, 1)}" fill="${S.bg}d9"/>`;
    let runB = 0, runS = 0, botB = 0, botS = 0;
    for (const r of [...b.lv].reverse()) {           // du bas vers le haut
      const [idx, sell, buy] = r, y1 = yAt((idx + 1) * step), y0 = yAt(idx * step); if (y1 == null || y0 == null) continue;
      const h = Math.max(y0 - y1 - 1, 1);
      const lower = byIdx.get(idx - 1), upper = byIdx.get(idx + 1), floor = barMax * .08;
      const impB = buy >= floor && buy >= ratio * (lower ? lower[1] : 0), impS = sell >= floor && sell >= ratio * (upper ? upper[2] : 0);
      if (impB) { if (!runB) botB = y0; runB++; } else runB = 0;
      if (impS) { if (!runS) botS = y0; runS++; } else runS = 0;
      svg += `<rect x="${cx - half}" y="${y1}" width="${half - 1}" height="${h}" fill="${down}" fill-opacity="${.1 + .6 * sell / max}"/>` +
             `<rect x="${cx + 1}" y="${y1}" width="${half - 1}" height="${h}" fill="${up}" fill-opacity="${.1 + .6 * buy / max}"/>`;
      if (runB >= 3) svg += `<rect x="${cx + half + 1}" y="${y1}" width="3" height="${botB - y1}" fill="${up}"/>`;
      if (runS >= 3) svg += `<rect x="${cx - half - 4}" y="${y1}" width="3" height="${botS - y1}" fill="${down}"/>`;
      if (idx === b.poc) svg += `<rect x="${cx - half}" y="${y1}" width="${half * 2 - 1}" height="${h}" fill="none" stroke="#ffd54f" stroke-width="1.5"/>`;
      if (text && h >= 9) {
        const fs = Math.min(11, h * .85), ty = y1 + h / 2 + fs * .35;
        svg += `<text x="${cx - 3}" y="${ty}" text-anchor="end" fill="${impS ? "#ffd54f" : S.text}" font-size="${fs}" font-weight="${impS ? 700 : 400}">${q(sell)}</text>` +
               `<text x="${cx + 3}" y="${ty}" fill="${impB ? "#ffd54f" : S.text}" font-size="${fs}" font-weight="${impB ? 700 : 400}">${q(buy)}</text>`;
      }
    }
    if (text) {
      const col = b.delta >= 0 ? up : down, halo = `stroke="${S.bg}" stroke-width="3" paint-order="stroke"`;
      svg += `<text x="${cx}" y="${H - 20}" text-anchor="middle" fill="${S.text}" font-size="10" ${halo}>V ${q(b.vol)}</text>` +
             `<text x="${cx}" y="${H - 7}" text-anchor="middle" fill="${col}" font-size="10" font-weight="700" ${halo}>Δ ${b.delta >= 0 ? "+" : "−"}${q(Math.abs(b.delta))}</text>`;
    }
    svg += "</g>";
  }
  const label = `Footprint · cellule ${step} · ${F.from ? "exact depuis " + clock(F.from).slice(0, 8) : ""}${F.filling ? " · chargement de l'historique…" : ""}${partial ? " · bougies grisées = historique incomplet" : ""}${text ? "" : " · zoome pour lire les chiffres"}`;
  return svg + note(label);
}
setInterval(pollBook, 1500); setInterval(pollTape, 2000); setInterval(pollFp, 2000);

/* ---------- trading MetaTrader 5 ---------- */
const tradeSig = {v:""}, tradeForm = {vol:load("tradevol", 0.01), sl:"", tp:""};
const num = v => { const x = parseFloat(String(v).replace(/\s/g, "").replace(",", ".")); return x > 0 ? x : null; };
async function sendTrade(url, body) {
  const r = await fetch(url, {method:"POST", headers:{"Content-Type":"application/json"}, body:JSON.stringify(body)});
  const j = await r.json().catch(() => ({}));
  if (!r.ok) throw new Error(j.error || "Erreur");
  return j;
}
async function tradeAction(label, url, body, ask) {
  if (ask && !confirm(ask)) return;
  try { const j = await sendTrade(url, body); toast("✔ " + (j.message || label), 6000); }
  catch (e) { toast("✖ " + e.message, 9000); }
  accountsLast = ""; refreshAccounts();
}
function buildTrade() {
  const mt = mt5Info, box = $("tradeBody"), T = mt.trading || {enabled:false, allow_live:false}, nodes = [];
  nodes.push(el("div", mt.demo ? "Compte DÉMO " + mt.login : "⚠ Compte RÉEL " + mt.login, "block " + (mt.demo ? "up" : "down")));
  const toggle = (text, on, apply) => { const l = el("label"), c = el("input"); c.type = "checkbox"; c.checked = on; c.onchange = () => apply(c.checked); l.style.cssText = "display:flex;gap:8px;padding:4px 0"; l.append(c, el("span", text)); return l; };
  const send = (enabled, live) => tradeAction("Réglage enregistré", "/api/trade/enable", {enabled, allow_live:live});
  nodes.push(toggle("Activer le trading (les ordres partent vraiment chez ton broker)", T.enabled, v => send(v, T.allow_live)));
  if (!mt.demo) nodes.push(toggle("Autoriser aussi ce compte RÉEL", T.allow_live, v => send(T.enabled, v)));
  if (!T.enabled) { nodes.push(el("small", "Trading désactivé : aucun ordre ne peut partir. Il faut le mot de passe principal du compte (pas le mot de passe investisseur).")); box.replaceChildren(...nodes); return; }
  const name = state.symbol.startsWith("MT5:") ? state.symbol.slice(4) : "";
  nodes.push(el("h4", "Nouvel ordre au marché"));
  if (!name) nodes.push(el("small", "Ce graphique n'est pas un symbole MetaTrader 5. Tape le symbole dans la recherche (ex. XAUUSD) : le terminal prend celui de ton broker."));
  else {
    const input = (ph, key) => { const i = el("input"); i.placeholder = ph; i.value = tradeForm[key]; i.inputMode = "decimal"; i.oninput = () => { tradeForm[key] = i.value; if (key === "vol") save("tradevol", i.value); }; i.className = "wide"; return i; };
    const vol = input("Volume (lots)", "vol"), sl = input("Stop loss (prix, vide = aucun)", "sl"), tp = input("Take profit (prix, vide = aucun)", "tp");
    const go = side => {
      const v = num(vol.value); if (!v) return toast("Volume invalide");
      const stop = num(sl.value), take = num(tp.value);
      tradeAction(side, "/api/trade/order", {symbol:name, side, volume:v, sl:stop, tp:take},
        `${side === "buy" ? "ACHETER" : "VENDRE"} ${v} lot(s) ${name} au marché ?\nSL : ${stop || "aucun"} · TP : ${take || "aucun"}\nCompte ${mt.demo ? "DÉMO" : "RÉEL"} ${mt.login}`);
    };
    const buy = el("button", "ACHETER", "on"), sell = el("button", "VENDRE");
    sell.style.cssText = "background:#ef5350;border-color:#ef5350;color:#fff"; buy.onclick = () => go("buy"); sell.onclick = () => go("sell");
    const row = el("div", null, "field"); row.append(buy, sell);
    nodes.push(el("b", name), vol, sl, tp, row);
  }
  nodes.push(el("h4", "Positions ouvertes"));
  if (!mt.positions.length) nodes.push(el("small", "Aucune position."));
  for (const p of mt.positions) {
    const card = el("div", null, "block"), head = el("div", null, "kv");
    const pl = el("span", money(p.profit), p.profit >= 0 ? "up" : "down"); pl.id = "pl" + p.ticket;
    head.append(el("span", `${short(p.symbol)} · ${p.side.toUpperCase()} ${p.volume} @ ${p.open}`), pl);
    const sl = el("input"), tp = el("input"); sl.placeholder = "SL"; tp.placeholder = "TP"; sl.value = p.sl || ""; tp.value = p.tp || ""; sl.className = tp.className = "wide";
    const bar = el("div", null, "field"), save_ = el("button", "Modifier SL/TP"), be = el("button", "SL = ouverture"), close = el("button", "Fermer");
    save_.onclick = () => tradeAction("SL/TP modifiés", "/api/trade/modify", {ticket:p.ticket, sl:num(sl.value), tp:num(tp.value)}, `Modifier SL/TP de la position ${p.ticket} ?`);
    be.onclick = () => tradeAction("SL placé à l'ouverture", "/api/trade/modify", {ticket:p.ticket, sl:p.open, tp:p.tp || null}, `Placer le SL à ${p.open} (ouverture) ?`);
    close.onclick = () => tradeAction("Position fermée", "/api/trade/close", {ticket:p.ticket}, `FERMER la position ${p.ticket} (${short(p.symbol)} ${p.volume}) au marché ?`);
    bar.append(save_, be, close); card.append(head, sl, tp, bar); nodes.push(card);
  }
  box.replaceChildren(...nodes);
}
function renderTrade() {
  if (!$("trade").classList.contains("open")) return;
  const mt = mt5Info;
  if (!mt.connected) { $("tradeBody").replaceChildren(el("div", "Connecte d'abord MetaTrader 5 (bouton « Comptes »).", "block")); tradeSig.v = ""; return; }
  const sig = JSON.stringify([mt.trading, mt.demo, state.symbol, mt.positions.map(p => [p.ticket, p.volume, p.sl, p.tp])]);
  if (sig !== tradeSig.v) { tradeSig.v = sig; buildTrade(); }
  for (const p of mt.positions) { const s = $("pl" + p.ticket); if (s) { s.textContent = money(p.profit); s.className = p.profit >= 0 ? "up" : "down"; } }
}
$("tradeBtn").onclick = () => { openDrawer($("trade").classList.contains("open") ? "" : "trade"); tradeSig.v = ""; renderTrade(); };
$("tradeClose").onclick = () => openDrawer("");
$("gridMenu").replaceChildren(...[[1, "1 graphique"], [2, "2 graphiques"], [4, "4 graphiques"], [6, "6 graphiques"], [8, "8 graphiques"]].map(([n, t]) => {
  const row = el("div", t); row.onclick = () => { location.href = n === 1 ? "/" : "/grid?n=" + n; }; return row;
}));
$("gridBtn").onclick = () => $("gridMenu").classList.toggle("open");

/* ---------- barre du haut et recherche ---------- */
function renderTimeframes() {
  $("tfs").replaceChildren(...TFS.map(tf => {
    const b = el("button", tf, tf === state.tf ? "on" : "");
    b.onclick = () => { state.tf = tf; save("tf", tf); resetDrawing(); renderTimeframes(); reload(); };
    return b;
  }));
}
$("type").value = state.type;
$("type").onchange = e => { state.type = e.target.value; save("type", state.type); if (data) buildChart(true); };
$("logBtn").classList.toggle("on", state.log);
$("logBtn").onclick = () => { state.log = !state.log; save("log", state.log); $("logBtn").classList.toggle("on", state.log); if (data) buildChart(true); };
function renderIndicatorMenu() {
  $("indMenu").replaceChildren(...INDICATOR_GROUPS.flatMap(([title, keys]) => [el("div", title, "mh"), ...keys.map(key => {
    const l = el("label"), box = el("input"); box.type = "checkbox"; box.checked = !!state.on[key];
    box.onchange = () => { state.on[key] = box.checked; save("on", state.on); if (data) buildChart(true); pollBook(); pollTape(); pollFp(); };
    l.append(box, el("span", label(key))); return l;
  })]));
}
$("indBtn").onclick = () => $("indMenu").classList.toggle("open");
function searchBox(input, menu, onPick) {
  let timer;
  const done = (s, explicit) => { clearTimeout(timer); input.value = ""; menu.classList.remove("open"); onPick(s, explicit); };
  input.addEventListener("input", () => {
    clearTimeout(timer);
    timer = setTimeout(async () => {
      const q = input.value.trim();
      if (!q) return menu.classList.remove("open");
      try {
        const list = await fetchJson("/api/search?q=" + encodeURIComponent(q));
        if (q !== input.value.trim()) return;
        menu.replaceChildren(...list.map(r => { const d = el("div"); d.append(el("b", short(r.symbol)), el("small", r.name)); d.onclick = e => { e.stopPropagation(); done(r.symbol, true); }; return d; }));
        menu.classList.toggle("open", list.length > 0);
      } catch {}
    }, 300);
  });
  input.addEventListener("keydown", e => { if (e.key === "Enter" && input.value.trim()) done(input.value.trim(), false); });
}
searchBox($("search"), $("results"), async (s, explicit) => {
  $("search").blur();
  try { setSymbol(explicit ? s : await resolve(s)); } catch (e) { toast(e.message); }
});
searchBox($("addInput"), $("addResults"), addSymbol);
$("addBtn").onclick = () => { $("addBox").classList.toggle("open"); $("addInput").focus(); };
document.addEventListener("click", e => { if (!e.target.closest(".drop")) document.querySelectorAll(".menu").forEach(m => m.classList.remove("open")); });
setInterval(() => $("clock").textContent = new Date().toLocaleTimeString("fr-FR") + " (heure locale)", 1000);

if (!window.LightweightCharts) showMessage("Impossible de charger la librairie de graphiques : vérifie ta connexion internet puis recharge la page.");
else {
  applyTheme(); renderTimeframes(); renderIndicatorMenu(); renderSettings(); renderAlerts(); renderWatch(); renderAccounts();
  refreshAccounts().finally(() => {
    if (state.symbol.startsWith("MT5:") && !mt5Info.connected) state.symbol = FIRST[0];
    reload(); if (!CELL) refreshQuotes(); accountsLoop();
  });
  renderOverlay();
}
</script>
</body>
</html>
"""

if __name__ == "__main__":
    print(f"\n  Chakrounview : http://127.0.0.1:{PORT}   (Ctrl+C pour arrêter)\n")
    threading.Timer(1.0, lambda: webbrowser.open(f"http://127.0.0.1:{PORT}")).start()
    app.run(host="127.0.0.1", port=PORT, threaded=True)
