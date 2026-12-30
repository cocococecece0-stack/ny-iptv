#!/usr/bin/env python3
"""Build checked IPTV playlists from reviewed public manifest sources.

Validation never downloads media segments or decryption keys. An accepted result
has a public HLS manifest, a media playlist, and video-segment HEAD 200/206.
This verifies address availability from the runner, not playback or licensing.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass, field, replace
from datetime import datetime, timezone
from functools import lru_cache
import gzip
import http.client
import io
import ipaddress
import json
from pathlib import Path
import re
import socket
import ssl
import sys
import threading
import time
from tempfile import TemporaryDirectory
import unicodedata
from urllib.parse import parse_qsl, unquote, urljoin, urlsplit, urlunsplit
from urllib.request import getproxies
import xml.etree.ElementTree as ET

GROUPS = (
    "Новогоднее и главные", "Кино и сериалы", "Музыка", "Развлечения и юмор",
    "Новости и документальное", "Детские", "Остальное",
)
# IDs are iptv-org channel IDs, without per-stream @suffix. Match names only
# when exact after cleaning; avoid coalescing e.g. First channel and Channel 1+1.
MAJOR = (
    ("Первый канал", {"channelone.ru", "pervykanal.ru", "channeloneworldwide.ru"}, {"первый канал", "channel one", "pervy kanal", "1 канал"}),
    ("Россия 1", {"russia1.ru", "rossiya1.ru"}, {"россия 1", "россия-1", "russia 1", "rossiya 1"}),
    ("НТВ", {"ntv.ru"}, {"нтв", "ntv"}),
    ("ТНТ", {"tnt.ru"}, {"тнт", "tnt"}),
    ("СТС", {"sts.ru", "ctc.ru"}, {"стс", "sts", "ctc"}),
    ("Пятница", {"pyatnitsa.ru", "friday.ru"}, {"пятница", "пятница!", "friday", "pyatnitsa"}),
    ("РЕН ТВ", {"rentv.ru"}, {"рен тв", "рен тв!", "ren tv", "rentv"}),
    ("Пятый канал", {"5kanal.ru"}, {"пятый канал", "5 канал", "channel 5"}),
    ("ТВ-3", {"tv3.ru"}, {"тв-3", "тв 3", "tv-3", "tv 3"}),
    ("ТВЦ", {"tvcentr.ru", "tvc.ru"}, {"твц", "тв центр", "tvc", "tv centr"}),
    ("Звезда", {"zvezda.ru"}, {"звезда", "zvezda"}),
    ("Домашний", {"domashniy.ru"}, {"домашний", "domashniy"}),
    ("Культура", {"russiak.ru", "rossiyak.ru"}, {"культура", "россия-к", "россия к", "russia k", "rossiya k"}),
    ("Карусель", {"karusel.ru"}, {"карусель", "karusel"}),
    ("Мир", {"mir.ru", "mirtv.ru"}, {"мир", "mir", "мир тв"}),
    ("ТНТ4", {"tnt4.ru"}, {"тнт4", "тнт 4", "tnt4", "tnt 4"}),
    ("СТС Love", {"stslove.ru", "ctclove.ru"}, {"стс love", "sts love", "ctc love"}),
    ("Суббота", {"subbota.ru"}, {"суббота", "суббота!", "subbota"}),
    ("ОТР", {"otr.ru"}, {"отр", "otr"}),
    ("Солнце", {"solnce.ru", "solntse.ru"}, {"солнце", "solnce", "solntse"}),
    ("Смотрим: Праздник", {"smotrim100prazdnik.ru"}, {"смотрим 100% праздник", "smotrim 100% prazdnik"}),
)
MAJOR_PRIORITY = {row[0]: i for i, row in enumerate(MAJOR)}
DISPLAY_NAMES = {"smotrim 100% fakty":"Смотрим: 100% Факты","moskva. doveriye":"Москва. Доверие","rtr-planeta us":"РТР-Планета (США)","s1":"С1"}
ATTR = re.compile(r'([\w-]+)\s*=\s*"([^"]*)"')
BAD_TEXT = re.compile(r"[\x00-\x08\x0a-\x1f\x7f-\x9f\u202a-\u202e\u2066-\u2069\ufffd]")
SENSITIVE = re.compile(r"(?i)^(?:t|token|access[-_]?token|auth(?:key|token)?|key|apikey|api_key|license|sig|sign|signature|rlkey|access[-_]?key|secret|password|pass|username|user|session|sid|jwt|hdnts|hdnea|expires?|policy|cookie|hmac|ticket|code|x-amz-.+|x-goog-.+)$")
DENIED_NAME = re.compile(r"(?iu)\b(?:test|тест\w*|demo|демо|заглушка|adult|xxx|эротика|порно|radio|радио)\b")
UNSAFE_SOURCE_TAG = re.compile(r"(?iu)(?<!\w)(?:vpn|proxy|прокси|по\s+подписке|платн(?:ый|ая|ые))(?!\w)")
STRIP_NAME = re.compile(r"(?i)\s*(?:\((?:(?:\d{3,4}p)(?:\s+\d+fps)?|HD|SD|FHD|UHD)\)|\[(?:geo[- ]blocked|not 24/7|offline|4k|hd|sd)\]|\s+(?:FHD|UHD|HD|SD))\s*$")
GEO_HINT = re.compile(r"(?i)(?:geo[- ]?(?:block|restrict|deni)|not (?:available|allowed) (?:in|from) (?:your|this) (?:location|country|region)|blocked in your (?:region|country)|недоступн\w* в (?:ваш\w*|этом) (?:регион\w*|стран\w*))")
ALLOWED_M3U_TYPES = {
    "application/vnd.apple.mpegurl", "application/x-mpegurl", "application/mpegurl",
    "audio/mpegurl", "audio/x-mpegurl", "text/plain", "text/m3u",
}
TEXT_LIMIT = 4 * 1024 * 1024
MANIFEST_LIMIT = 512 * 1024
EPG_LIMIT = 12 * 1024 * 1024
EPG_XML_LIMIT = 64 * 1024 * 1024
TLS = ssl.create_default_context()


class Rejected(ValueError):
    """Known unusable or deliberately unverified URL."""


@dataclass(frozen=True)
class Candidate:
    url: str
    name: str
    tvg_id: str = ""
    logo: str = ""
    group: int = 6
    sources: tuple[str, ...] = ()
    major: str = ""
    height_hint: int = 0
    geo_hint: bool = False


@dataclass(frozen=True)
class Result:
    state: str
    stage: str
    code: int | None = None
    effective_host: str = ""
    height: int = 0


@dataclass
class Response:
    status: int
    url: str
    headers: dict
    body: bytes = b""


def normalized_name(name: str) -> str:
    return unicodedata.normalize("NFKC", name).casefold().replace("ё", "е")


def text_field(s: str) -> str:
    # Quotes inside IPTV attributes are not portable; keep values literal, LF-safe.
    return " ".join(s.replace('"', "’").strip().split())


def url_parts(url: str):
    if not isinstance(url, str) or len(url) > 4096 or re.search(r"[\x00-\x20\x7f\\]", url):
        raise Rejected("invalid URL")
    if any(ord(ch) > 127 for ch in url):
        raise Rejected("non-ASCII URL; expected source percent encoding")
    try:
        u = urlsplit(url)
        port = u.port
    except ValueError as exc:
        raise Rejected("invalid authority") from exc
    if u.scheme not in ("https", "http") or not u.hostname or u.username or u.password or u.fragment:
        raise Rejected("unsupported URL")
    if port not in (None, 443 if u.scheme == "https" else 80):
        raise Rejected("nonstandard port")
    if "." not in u.hostname or u.hostname.endswith(".") or not re.fullmatch(r"[a-z0-9.-]+", u.hostname):
        raise Rejected("untrusted host syntax")
    try:
        ipaddress.ip_address(u.hostname)
    except ValueError:
        pass
    else:
        raise Rejected("IP address is not a reviewed broadcaster hostname")
    return u


def url_key(url: str) -> str:
    u = url_parts(url)
    return urlunsplit((u.scheme, u.hostname, u.path or "/", u.query, ""))


def host_matches(host: str, patterns) -> bool:
    return any(host == p or (p.startswith("*.") and host.endswith(p[1:])) for p in patterns)


@lru_cache(maxsize=256)
def public_addr(host: str, port: int) -> str:
    try:
        answers = socket.getaddrinfo(host, port, type=socket.SOCK_STREAM)
    except OSError as exc:
        raise Rejected("DNS unavailable") from exc
    ips = {a[4][0] for a in answers}
    for addr in ips:
        ip = ipaddress.ip_address(addr)
        if not ip.is_global or ip.is_multicast or ip.is_reserved or getattr(ip, "is_site_local", False):
            raise Rejected("nonpublic DNS answer")
    if not ips:
        raise Rejected("DNS unavailable")
    # Most freestanding CI runners have more reliable IPv4 networking.
    return sorted(ips, key=lambda a: (":" in a, a))[0]


@dataclass
class HostLimit:
    gate: threading.BoundedSemaphore = field(default_factory=lambda: threading.BoundedSemaphore(2))
    clock: threading.Lock = field(default_factory=threading.Lock)
    next_start: float = 0


class Transport:
    def __init__(self, timeout: float, system_proxy=False):
        self.timeout = timeout
        self.proxies = getproxies() if system_proxy else {}
        self._hosts: dict[str, HostLimit] = {}
        self._lock = threading.Lock()

    def _host(self, host: str) -> HostLimit:
        with self._lock:
            return self._hosts.setdefault(host, HostLimit())

    def fetch(self, url, guard, *, method="GET", purpose="manifest", cap=MANIFEST_LIMIT, deadline=None) -> Response:
        deadline = deadline or time.monotonic() + self.timeout
        for hop in range(5):
            u = url_parts(url)
            if not guard(u):
                raise Rejected("destination not allowlisted")
            host = u.hostname
            port = u.port or (443 if u.scheme == "https" else 80)
            proxy = self.proxies.get(u.scheme)
            if proxy:
                relay = urlsplit(proxy)
                if relay.scheme != "http" or not relay.hostname or relay.username or relay.password:
                    raise Rejected("unsupported system proxy")
                addr = None
            else:
                addr = public_addr(host, port)
            limiter = self._host(host)
            left = deadline - time.monotonic()
            if left <= 0 or not limiter.gate.acquire(timeout=left):
                raise TimeoutError("network budget")
            conn = None
            try:
                with limiter.clock:
                    delay = max(limiter.next_start - time.monotonic(), 0)
                    if time.monotonic() + delay >= deadline:
                        raise TimeoutError("network budget")
                    limiter.next_start = max(limiter.next_start, time.monotonic()) + .15
                if delay:
                    time.sleep(delay)
                budget = min(self.timeout, deadline - time.monotonic())
                if budget <= 0:
                    raise TimeoutError("network budget")
                req_path = (u.path or "/") + ("?" + u.query if u.query else "")
                if proxy:
                    # Only the explicitly opt-in, already configured execution
                    # proxy may resolve allowlisted hosts; no proxy selection or
                    # access-control workaround is performed.
                    if u.scheme == "https":
                        conn = http.client.HTTPSConnection(relay.hostname, relay.port or 80, timeout=budget, context=TLS)
                        conn.set_tunnel(host, port)
                    else:
                        conn = http.client.HTTPConnection(relay.hostname, relay.port or 80, timeout=budget)
                        req_path = url
                else:
                    cls = http.client.HTTPSConnection if u.scheme == "https" else http.client.HTTPConnection
                    tls = {"context": TLS} if u.scheme == "https" else {}
                    conn = cls(host, port, timeout=budget, **tls)
                    # Pin the checked DNS answer while retaining SNI and Host.
                    conn._create_connection = lambda _addr, timeout, source_address: socket.create_connection(
                        (addr, port), timeout, source_address
                    )
                conn.request(method, req_path, headers={
                    "Host": host,
                    "User-Agent": "Mozilla/5.0 (compatible; ny-iptv/1.0; HLS catalog check)",
                    "Accept": "application/vnd.apple.mpegurl, application/x-mpegurl, text/plain, */*;q=0.5",
                    "Accept-Encoding": "identity", "Connection": "close",
                })
                with conn.getresponse() as raw:
                    headers = {k.lower(): v for k, v in raw.getheaders()}
                    status = raw.status
                    if status in (301, 302, 303, 307, 308):
                        location = headers.get("location")
                        if not location or hop == 4:
                            raise Rejected("bad redirect")
                        nxt = urljoin(url, location)
                        if u.scheme == "https" and url_parts(nxt).scheme != "https":
                            raise Rejected("HTTPS downgrade")
                        url = nxt
                        continue
                    data = bytearray()
                    mime = headers.get("content-type", "").split(";", 1)[0].strip().lower()
                    if method == "GET" and status == 200:
                        if purpose == "epg":
                            allowed = mime in ("application/xml", "text/xml", "application/gzip", "application/x-gzip", "application/octet-stream", "text/plain")
                        else:
                            allowed = mime in ALLOWED_M3U_TYPES
                            # Generic binary is accepted only for the explicitly
                            # reviewed static catalog hosts, never a stream probe.
                            if purpose == "source" and mime == "application/octet-stream":
                                allowed = True
                        if not allowed:
                            raise Rejected("not a manifest content type")
                    elif method == "GET" and status in (403, 451):
                        allowed = mime in ("text/html", "text/plain", "application/json", "application/problem+json")
                        cap = min(cap, 4096)
                    else:
                        allowed = False
                    if allowed:
                        if status == 200 and headers.get("content-length", "").isdigit() and int(headers["content-length"]) > cap:
                            raise Rejected("response too large")
                        while len(data) <= cap:
                            left = deadline - time.monotonic()
                            if left <= 0:
                                raise TimeoutError("network budget")
                            # HTTPConnection may already have detached the
                            # transport on Connection: close; the response owns it.
                            sock = conn.sock or getattr(getattr(raw.fp, "raw", None), "_sock", None)
                            if sock is not None:
                                sock.settimeout(min(left, self.timeout))
                            block = raw.read1(min(65536, cap + 1 - len(data)))
                            if not block:
                                break
                            data.extend(block)
                        if len(data) > cap:
                            if status == 200:
                                raise Rejected("response too large")
                            del data[cap:]
                    return Response(status, url, headers, bytes(data))
            finally:
                if conn:
                    conn.close()
                limiter.gate.release()
        raise Rejected("too many redirects")


def parse_m3u(body: bytes, source: str):
    text = body.decode("utf-8-sig", errors="replace")
    lines = text.splitlines()
    if not lines or not re.match(r"^#EXTM3U(?:\s|$)", lines[0]):
        raise Rejected("invalid catalog header")
    pending = None
    for raw in lines[1:]:
        line = raw.strip()
        if line.startswith("#EXTINF:"):
            # Split at comma outside quoted attributes; comma can be in logo.
            match = re.match(r'^#EXTINF:((?:[^",]|"[^"]*")*),(.*)$', line)
            pending = (dict(ATTR.findall(match[1])), match[2].strip()) if match else None
        elif line and not line.startswith("#"):
            if pending:
                attrs, name = pending
                height = re.search(r"(?i)\b(\d{3,4})p\b", name)
                raw_name = name
                while STRIP_NAME.search(name):
                    name = STRIP_NAME.sub("", name)
                title = text_field(name)
                tvg = attrs.get("tvg-id", "").strip()
                logo = attrs.get("tvg-logo", "").strip()
                if (title and not BAD_TEXT.search(raw_name + tvg + logo + line)
                        and not DENIED_NAME.search(title)
                        and not UNSAFE_SOURCE_TAG.search(raw_name + " " + attrs.get("group-title", ""))):
                    try:
                        url_parts(line)
                    except Rejected:
                        pass
                    else:
                        # No embedded referer/cookie directives are copied.
                        major = main_name(tvg, title)
                        yield Candidate(
                            line, major or DISPLAY_NAMES.get(normalized_name(title), title), tvg, logo,
                            category(attrs.get("group-title", ""), raw_name, major),
                            (source,), major, int(height[1]) if height else 0,
                            bool(GEO_HINT.search(raw_name)),
                        )
            pending = None


def main_name(tvg: str, name: str) -> str:
    key = normalized_name(name)
    base, _, suffix = tvg.lower().partition("@")
    if re.match(r"^[+−-]\d+", suffix) or re.search(r"\s[+−-]\d+(?:\s|$)", key):
        return ""
    for canonical, ids, names in MAJOR:
        if base in ids or key in names:
            return canonical
    if re.search(r"(?i)новогод|новый год|праздник|prazdnik", name):
        return name
    return ""


def category(group: str, name: str, major: str) -> int:
    if major:
        return 0
    tags = normalized_name(group + ";" + name)
    if re.search(r"cartoon|kids|children|детск|мульт|junior|kidzone", tags):
        return 5
    if re.search(r"\bmovies?\b|\bseries\b|films?|\bкино\w*|сериалы?|cinema|detective|detectiv", tags):
        return 1
    if re.search(r"\bmusic\b|музык|клип|шанс[оo]н|\bmuz\b|classic music|musicbox|songtv", tags):
        return 2
    if re.search(r"news|documentary|documental|culture|science|новост|документ|познав|истори|культура|наука|природ", tags):
        return 4
    if re.search(r"entertainment|comedy|lifestyle|развлеч|юмор|комед|реалити|телешоу", tags):
        return 3
    return 6


def channel_key(c: Candidate) -> str:
    if c.major:
        return "major:" + normalized_name(c.major)
    if "@" in c.tvg_id and re.search(r"@[+−-]\d+", c.tvg_id):
        return c.tvg_id.lower()
    return c.tvg_id.lower().split("@", 1)[0] or "name:" + normalized_name(c.name)


def collect(source: list[Candidate]) -> dict[str, Candidate]:
    by_url: dict[str, Candidate] = {}
    for c in source:
        key = url_key(c.url)
        old = by_url.get(key)
        if old is None:
            by_url[key] = c
            continue
        lead = c if (bool(c.major), bool(c.tvg_id), c.group != 6) > (bool(old.major), bool(old.tvg_id), old.group != 6) else old
        by_url[key] = replace(
            lead,
            sources=tuple(dict.fromkeys(old.sources + c.sources)),
            tvg_id=lead.tvg_id or old.tvg_id or c.tvg_id,
            logo=lead.logo or old.logo or c.logo,
            geo_hint=old.geo_hint or c.geo_hint,
            height_hint=lead.height_hint or old.height_hint or c.height_hint,
        )
    return by_url


def match_rule(c: Candidate, rules: list[dict]):
    u = url_parts(c.url)
    query = parse_qsl(u.query, keep_blank_values=True)
    if any(SENSITIVE.match(k) for k, _ in query):
        return None
    query_keys = {k.lower() for k, _ in query}
    if any(not re.fullmatch(r"[A-Za-z0-9._,:+-]{1,64}", value) for _, value in query):
        return None
    if re.search(r"(?i)(?:^|[/;])(?:token|secret|password|auth|sig|sign|signature|rlkey|key)=", unquote(u.path)):
        return None
    if not u.path.lower().endswith((".m3u8", ".m3u")):
        return None
    for rule in rules:
        if host_matches(u.hostname, rule["hosts"]) and not (u.scheme == "http" and not rule.get("allow_http", False)):
            if query_keys.difference(rule.get("public_query", [])):
                continue
            if rule.get("path", "/") and not u.path.startswith(rule.get("path", "/")):
                continue
            if rule.get("channel_ids") and c.tvg_id.lower().split("@", 1)[0] not in rule["channel_ids"]:
                continue
            return rule
    return None


def status_result(response: Response, stage: str, c: Candidate) -> Result:
    host = url_parts(response.url).hostname
    body = response.body.decode("utf-8", errors="replace")
    # HTTP 403 and 451 are not alone proof of a geo-block. Preserve in a
    # diagnostic report; only explicit geo evidence makes the regional file.
    if response.status in (403, 451):
        definite_geo = GEO_HINT.search(body)
        state = "regional" if definite_geo else ("reported_regional" if c.geo_hint else ("legal_restriction" if response.status == 451 else "access_denied"))
        return Result(state, stage, response.status, host)
    return Result("http_error", stage, response.status, host)


def manifest_lines(raw: bytes) -> list[str]:
    try:
        lines = [x.strip() for x in raw.decode("utf-8-sig", errors="strict").splitlines() if x.strip()]
    except UnicodeError as exc:
        raise Rejected("invalid HLS encoding") from exc
    if not lines or lines[0] != "#EXTM3U":
        raise Rejected("invalid HLS header")
    return lines


def variants(lines: list[str]) -> list[tuple[int, int, str]]:
    found = []
    for a, b in zip(lines, lines[1:]):
        if not a.startswith("#EXT-X-STREAM-INF:") or b.startswith("#"):
            continue
        h = re.search(r"\bRESOLUTION=\d+x(\d+)", a, flags=re.I)
        bw = re.search(r"(?:[:,])BANDWIDTH=(\d+)", a, flags=re.I)
        codecs = re.search(r'\bCODECS="([^"]+)"', a)
        if codecs and not h and not re.search(r"(?i)avc|h26|hev|hvc|vp0|av01|dvh|mp4v", codecs[1]):
            continue
        height = int(h[1]) if h else 0
        if height <= 1080:
            # Prefer common device-compatible AVC to uncommon codec variants
            # when known; then 720/1080p, less bandwidth at equal resolution.
            compatible = int(not codecs or "avc" in codecs[1].lower())
            found.append((height, int(bw[1]) if bw else 0, b, compatible))
    found.sort(key=lambda x: (x[3], int(x[0] >= 720), x[0], -x[1]), reverse=True)
    return [(height, bw, url) for height, bw, url, _ in found[:3]]


def segment_uris(lines: list[str]) -> list[str]:
    # Reject VOD and mock metadata. Do not request keys/init/parts via GET.
    if "#EXT-X-ENDLIST" in lines or "#EXT-X-PLAYLIST-TYPE:VOD" in lines or not any(s.startswith("#EXT-X-TARGETDURATION:") for s in lines):
        return []
    if any(s.startswith("#EXT-X-KEY:") and not re.search(r"\bMETHOD=NONE(?:,|$)", s) for s in lines):
        return []
    found = []
    pending = False
    for line in lines:
        if line.startswith("#EXTINF:"):
            pending = True
        elif not line.startswith("#") and pending:
            pending = False
            found.append(line)
    return found[-2:][::-1]


def probe(c: Candidate, rule: dict, transport: Transport) -> Result:
    host = url_parts(c.url).hostname
    hosts = list(rule["hosts"]) + rule.get("media_hosts", [])
    guard = lambda u: host_matches(u.hostname, hosts) and (u.scheme == "https" or rule.get("allow_http", False))
    manifest_guard = lambda u: guard(u) and u.path.lower().endswith((".m3u8", ".m3u"))
    cache: set[str] = set()
    deadline = time.monotonic() + 2.25 * transport.timeout

    def visit(url, height, depth):
        nonlocal host
        if depth > 2 or url in cache or len(cache) >= 5:
            return Result("invalid_hls", "manifest", effective_host=host)
        cache.add(url)
        response = transport.fetch(url, manifest_guard, deadline=deadline)
        host = url_parts(response.url).hostname
        if response.status != 200:
            return status_result(response, "manifest", c)
        lines = manifest_lines(response.body)
        children = variants(lines)
        if children:
            last = Result("invalid_hls", "child", 200, host)
            for child_height, _, uri in children:
                absolute = urljoin(response.url, uri)
                # Only fetch explicit HLS child URIs, never a media URI passed
                # in a malformed master playlist.
                try:
                    if not manifest_guard(url_parts(absolute)):
                        continue
                    outcome = visit(absolute, child_height or height, depth + 1)
                except (Rejected, OSError, http.client.HTTPException):
                    continue
                if outcome.state == "live":
                    return outcome
                if last.state == "invalid_hls" or outcome.state in ("regional", "reported_regional"):
                    last = outcome
            return last
        segments = segment_uris(lines)
        if not segments:
            return Result("invalid_hls", "media_playlist", 200, host)
        effective = Result("unverified_segment", "segment_head", effective_host=host)
        for uri in segments:
            absolute = urljoin(response.url, uri)
            try:
                path = url_parts(absolute).path.lower()
                if not path.endswith((".ts", ".m4s", ".mp4")):
                    continue
                seg = transport.fetch(absolute, guard, method="HEAD", deadline=deadline)
            except (Rejected, OSError, http.client.HTTPException):
                continue
            if seg.status not in (200, 206):
                effective = status_result(seg, "segment_head", c)
                continue
            mime = seg.headers.get("content-type", "").split(";", 1)[0].strip().lower()
            if mime.startswith("audio/") or "html" in mime or mime.startswith("text/"):
                continue
            if (mime.startswith("video/") or (path.endswith((".ts", ".m4s", ".mp4")) and mime in ("", "application/octet-stream", "application/mp4"))) and seg.headers.get("content-length") != "0":
                return Result("live", "segment_head", seg.status, host, height or c.height_hint)
        return effective

    try:
        return visit(c.url, c.height_hint, 0)
    except TimeoutError:
        return Result("timeout", "network", effective_host=host)
    except Rejected as e:
        return Result(str(e), "guard", effective_host=host)
    except (OSError, http.client.HTTPException, ValueError):
        return Result("network_error", "network", effective_host=host)


def root_domain(host: str) -> str:
    labels = host.split(".")
    suffix = ".".join(labels[-2:])
    if suffix in ("co.uk", "com.ua", "net.ua", "com.ru", "com.kz", "net.ru", "org.ru"):
        return ".".join(labels[-3:])
    return suffix


def safe_logo(url: str) -> str:
    if not url:
        return ""
    try:
        u = url_parts(url)
        if u.scheme != "https" or any(SENSITIVE.match(key) for key, _ in parse_qsl(u.query)):
            return ""
    except Rejected:
        return ""
    return url


def choose(results):
    by_channel = defaultdict(list)
    for c, r in results:
        if r.state == "live":
            by_channel[channel_key(c)].append((c, r))
    selected = []
    for matches in by_channel.values():
        matches.sort(key=lambda x: (
            not x[0].url.startswith("https:"), x[1].height > 1080,
            -int(720 <= x[1].height <= 1080), -min(x[1].height, 1080),
            x[0].geo_hint, x[0].url,
        ))
        domains = set()
        for c, r in matches:
            domain = root_domain(r.effective_host or url_parts(c.url).hostname)
            if domain in domains:
                continue
            domains.add(domain)
            suffix = "" if len(domains) == 1 else f" [Резерв {len(domains)}]"
            selected.append((c, c.name + suffix))
            if len(domains) >= (3 if c.major else 1):
                break
    return sorted(selected, key=lambda t: (t[0].group, MAJOR_PRIORITY.get(t[0].major, 999), normalized_name(t[0].name), t[1] != t[0].name, t[1]))


def guides(transport: Transport, conf: dict, entries):
    """Accept only reviewed XMLTV with a time-relevant programme and match."""
    cfg = conf.get("epg")
    if not cfg:
        return None, {}
    url = cfg["url"]
    remap = cfg.get("ids_by_channel", {})
    try:
        host = url_parts(url).hostname
        response = transport.fetch(url, lambda u: u.scheme == "https" and u.hostname == host, purpose="epg", cap=EPG_LIMIT)
        if response.status != 200:
            return None, {}
        raw = response.body
        if raw.startswith(b"\x1f\x8b"):
            with gzip.GzipFile(fileobj=io.BytesIO(raw)) as zipped:
                raw = zipped.read(EPG_XML_LIMIT + 1)
        if len(raw) > EPG_XML_LIMIT or re.search(br"<!\s*(?:DOCTYPE|ENTITY)", raw, flags=re.I):
            return None, {}
        keys = {remap.get(c.major, c.tvg_id) for c, _ in entries}
        if next(ET.iterparse(io.BytesIO(raw), events=("start",)))[1].tag != "tv":
            return None, {}
        channel_ids, scheduled = set(), set()
        today = datetime.now(timezone.utc).strftime("%Y%m%d")
        for _, e in ET.iterparse(io.BytesIO(raw), events=("end",)):
            if e.tag == "channel":
                channel_ids.add(e.get("id"))
                e.clear()
            if e.tag == "programme":
                if e.get("stop", "")[:8] >= today:
                    scheduled.add(e.get("channel"))
                e.clear()
        hit = keys & channel_ids & scheduled
        if hit:
            return url, {channel_key(c): remap.get(c.major, c.tvg_id) for c, _ in entries if remap.get(c.major, c.tvg_id) in hit}
    except (Rejected, ET.ParseError, OSError, EOFError, ValueError, http.client.HTTPException):
        pass
    return None, {}


def playlist(entries, epg=None, epg_map=None):
    rows = ["#EXTM3U" + (f' url-tvg="{text_field(epg)}"' if epg else "")]
    for c, title in entries:
        parts = ["#EXTINF:-1"]
        tvg = (epg_map or {}).get(channel_key(c), c.tvg_id)
        if tvg:
            parts.append(f'tvg-id="{text_field(tvg)}"')
        if c.tvg_id and c.tvg_id != tvg:
            parts.append(f'tvg-source-id="{text_field(c.tvg_id)}"')
        if logo := safe_logo(c.logo):
            parts.append(f'tvg-logo="{text_field(logo)}"')
        parts.append(f'group-title="{GROUPS[c.group]}"')
        rows.extend((" ".join(parts) + "," + text_field(title), c.url))
    return "\n".join(rows) + "\n"


def write(path: Path, text: str):
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(text, encoding="utf-8", newline="\n")
    tmp.replace(path)


def read_source(row, transport):
    name, url = row["name"], row["url"]
    expected = url_parts(url).hostname
    for attempt in range(2):
        try:
            rsp = transport.fetch(
                url, lambda u: u.scheme == "https" and u.hostname == expected,
                purpose="source", cap=TEXT_LIMIT,
            )
            if rsp.status != 200:
                raise Rejected(f"HTTP {rsp.status}")
            rows = list(parse_m3u(rsp.body, name))
            if not rows:
                raise Rejected("empty source")
            return {"source": name, "url": url, "entries": len(rows), "status": "ok"}, rows
        except (OSError, http.client.HTTPException) as exc:
            reason = type(exc).__name__
            if attempt == 0:
                continue
        except Rejected as exc:
            reason = str(exc)
        break
    return {"source": name, "url": url, "entries": 0, "status": reason}, []


def coverage_errors(previous, summary):
    if not previous.get("published"):
        return []
    errors = []
    last = int(previous.get("playlist_channels", 0))
    now = int(summary["playlist_channels"])
    if last >= 5 and now < .7 * last:
        errors.append(f"live channel coverage fell {last} → {now}; retained previous release")
    old_major = sum(bool(previous.get("main_channels", {}).get(k, {}).get("live_mirrors")) for k, *_ in MAJOR[:7])
    new_major = sum(bool(summary.get("main_channels", {}).get(k, {}).get("live_mirrors")) for k, *_ in MAJOR[:7])
    if old_major >= 2 and new_major < .5 * old_major:
        errors.append(f"priority channel coverage fell {old_major} → {new_major}; retained previous release")
    return errors


def blocking_source_failures(conf, source_rows):
    """The baseline catalogs are required; supplemental discovery inputs can fail."""
    optional = {row.get("name") for row in conf["sources"] if row.get("optional", False)}
    return [row["source"] for row in source_rows if row["status"] != "ok" and row["source"] not in optional]


def run(conf, out, timeout, workers, fresh_only=False, system_proxy=False):
    transport = Transport(timeout, system_proxy=system_proxy)
    combined = []
    source_rows = []
    with ThreadPoolExecutor(max_workers=min(6, workers)) as pool:
        for status, rows in pool.map(lambda row: read_source(row, transport), conf["sources"]):
            source_rows.append(status)
            combined.extend(rows)
    optional_names = {row.get("name") for row in conf["sources"] if row.get("optional", False)}
    for row in source_rows:
        row["optional"] = row["source"] in optional_names
    failed = blocking_source_failures(conf, source_rows)
    candidates = collect(combined)
    reviewed = [(c, r) for c in candidates.values() if (r := match_rule(c, conf["stream_rules"]))]
    results = []
    with ThreadPoolExecutor(max_workers=workers) as pool:
        tasks = {pool.submit(probe, c, rule, transport): c for c, rule in reviewed}
        for f in as_completed(tasks):
            results.append((tasks[f], f.result()))
    selected = choose(results)
    live_ids = {channel_key(c) for c, _ in selected}

    regionals = []
    restricted_keys = set()
    for c, r in sorted(results, key=lambda x: (x[0].group, MAJOR_PRIORITY.get(x[0].major, 999), normalized_name(x[0].name), x[0].url)):
        key = (channel_key(c), root_domain(r.effective_host))
        if r.state in ("regional", "reported_regional") and c.major and key not in restricted_keys:
            restricted_keys.add(key)
            label = "Регион ограничен" if r.state == "regional" else "Сообщается о геоблоке"
            regionals.append((c, f"{c.name} [{label}; HTTP {r.code}]"))
    # Keep order within groups, blocked variants adjacent to their channel.
    extended = sorted(selected + regionals, key=lambda t: (
        t[0].group, MAJOR_PRIORITY.get(t[0].major, 999), normalized_name(t[0].name),
        0 if t[1] == t[0].name else 1 if "Резерв" in t[1] else 2, t[1],
    ))
    epg, epg_map = guides(transport, conf, extended) if selected else (None, {})
    summary = {
        "checked_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "validation": "manifest GET with child validation and media segment HEAD only; no media or keys downloaded",
        "sources": source_rows,
        "candidate_entries": len(combined),
        "candidate_unique_urls": len(candidates),
        "candidate_unique_channels": len({channel_key(c) for c in candidates.values()}),
        "authorized_candidates_probed": len(reviewed),
        "live_urls_probed": sum(r.state == "live" for _, r in results),
        "skipped_unreviewed_urls": len(candidates) - len(reviewed),
        "playlist_channels": len(live_ids),
        "playlist_entries": len(selected),
        "regional_unverified_entries": len(regionals),
        "epg": epg,
        "epg_matched_channels": len(epg_map),
        "result_counts": dict(sorted(Counter(r.state for _, r in results).items())),
        "main_channels": {},
    }
    for key in MAJOR_PRIORITY:
        audit = sorted({
            (r.state, r.code, r.stage, r.effective_host)
            for c, r in results if c.major == key
        }, key=str)
        summary["main_channels"][key] = {
            "candidates": sum(c.major == key for c in candidates.values()),
            "live_mirrors": sum(c.major == key for c, _ in selected),
            "restriction_observations": [
                {"state": state, "http_code": code, "stage": stage, "host": host}
                for state, code, stage, host in audit if code in (403, 451)
            ],
        }
    out.mkdir(parents=True, exist_ok=True)
    previous = {}
    try:
        previous = json.loads((out / "report.json").read_text(encoding="utf-8"))
    except (FileNotFoundError, ValueError):
        pass
    failures = [f"source unavailable: {name}" for name in failed] + coverage_errors(previous, summary)
    if not selected:
        failures.append("no confirmed live channels")
    if failures:
        summary["published"] = False
        summary["last_successful_utc"] = previous.get("last_successful_utc", previous.get("checked_utc"))
        summary["errors"] = failures
        print(json.dumps(summary, ensure_ascii=False, indent=2))
        if fresh_only:
            write(out / "failed_report.json", json.dumps(summary, ensure_ascii=False, indent=2) + "\n")
        return 1
    summary["published"] = True
    summary["last_successful_utc"] = summary["checked_utc"]
    # Render and stage every output before touching any previous result; the
    # workflow then publishes the trio in one git commit.
    values = {
        "newyear_ru.m3u8": playlist(selected, epg, epg_map),
        "newyear_ru_vpn.m3u8": playlist(extended, epg, epg_map),
        "report.json": json.dumps(summary, ensure_ascii=False, indent=2) + "\n",
    }
    with TemporaryDirectory(prefix=".staged-", dir=out) as work:
        stage = Path(work)
        for file, value in values.items():
            write(stage / file, value)
        for file in values:
            (stage / file).replace(out / file)
    print(values["report.json"], end="")
    return 0


def main():
    root = Path(__file__).resolve().parent.parent
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--config", type=Path, default=root / "sources.json")
    p.add_argument("--output", type=Path, default=root)
    p.add_argument("--timeout", type=float, default=8.0)
    p.add_argument("--workers", type=int, default=12)
    p.add_argument("--diagnostic-on-failure", action="store_true")
    p.add_argument("--system-proxy", action="store_true", help="Use the existing managed HTTP(S) proxy, if present; optional for cloud workspaces")
    args = p.parse_args()
    if not 1 <= args.timeout <= 8 or not 1 <= args.workers <= 24:
        p.error("timeout must be 1–8 seconds and workers 1–24")
    conf = json.loads(args.config.read_text(encoding="utf-8"))
    return run(conf, args.output, args.timeout, args.workers, args.diagnostic_on_failure, args.system_proxy)


if __name__ == "__main__":
    sys.exit(main())
