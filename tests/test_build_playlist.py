import json
import unittest
from pathlib import Path
import tempfile
from unittest.mock import patch

from scripts import build_playlist as p


class FakeTransport:
    timeout = 8

    def __init__(self, routes):
        self.routes = routes
        self.requests = []

    def fetch(self, url, guard, *, method="GET", **kwargs):
        self.requests.append((method, url))
        if not guard(p.url_parts(url)):
            raise p.Rejected("destination not allowlisted")
        return self.routes[(method, url)]


def rsp(url, status=200, data=b"", **headers):
    return p.Response(status, url, {key.replace("_", "-"): val for key, val in headers.items()}, data)


class PlaylistTests(unittest.TestCase):
    def test_parse_merge_groups_and_utf8(self):
        lines = (
            '\ufeff#EXTM3U\r\n'
            '#EXTINF:-1 tvg-id="NTV.ru" tvg-logo="https://logos.example/a,b.png" group-title="Entertainment",NTV (1080p) [Geo-blocked]\r\n'
            'https://audio.example/ntv.m3u8\r\n'
            '#EXTINF:-1 group-title="Movies",Кино Мир\nhttps://live.example/kino.m3u8\n'
            '#EXTINF:-1,Тест 2\nhttps://live.example/test.m3u8\n'
            '#EXTINF:-1,Не рабочий \ufffd\nhttps://live.example/bad.m3u8\n'
            '#EXTINF:-1,Loopback\nhttp://127.0.0.1/a.m3u8\n'
        ).encode()
        a = list(p.parse_m3u(lines, "one"))
        b = list(p.parse_m3u(lines, "two"))
        self.assertEqual(len(a), 2)
        self.assertEqual(a[0].name, "НТВ")
        self.assertTrue(a[0].geo_hint)
        self.assertEqual(a[0].height_hint, 1080)
        self.assertEqual(a[1].group, 1)
        merged = p.collect(a + b)
        self.assertEqual(next(iter(merged.values())).sources, ("one", "two"))
        m3u = p.playlist([(a[0], a[0].name)])
        self.assertTrue(m3u.startswith("#EXTM3U\n"))
        self.assertNotIn("\r", m3u)
        self.assertIn('tvg-logo="https://logos.example/a,b.png"', m3u)

    def test_manifest_and_segment_HEAD_only(self):
        root = "https://live.example/main.m3u8"
        child = "https://live.example/r720.m3u8"
        seg = "https://live.example/chunk.ts"
        bad = "https://evil.example/r1080.m3u8"
        tr = FakeTransport({
            ("GET", root): rsp(root, data=(
                '#EXTM3U\n'
                '#EXT-X-STREAM-INF:BANDWIDTH=3000,RESOLUTION=3840x2160\n4k.m3u8\n'
                f'#EXT-X-STREAM-INF:BANDWIDTH=1000,RESOLUTION=1920x1080\n{bad}\n'
                '#EXT-X-STREAM-INF:BANDWIDTH=1000,RESOLUTION=1280x720\nr720.m3u8\n'
            ).encode()),
            ("GET", child): rsp(child, data=b"#EXTM3U\n#EXT-X-TARGETDURATION:9\n#EXTINF:8,\nchunk.ts\n"),
            ("HEAD", seg): rsp(seg, content_type="video/mp2t", content_length="393"),
        })
        outcome = p.probe(p.Candidate(root, "ТВ"), {"hosts": ["live.example"]}, tr)
        self.assertEqual((outcome.state, outcome.height), ("live", 720))
        self.assertEqual(tr.requests, [("GET", root), ("GET", child), ("HEAD", seg)])

    def test_vod_encryption_and_html_are_not_live(self):
        root = "https://live.example/main.m3u8"
        head = b"#EXTM3U\n#EXT-X-TARGETDURATION:9\n#EXTINF:8,\nseg.ts\n"
        for content in (head + b"#EXT-X-ENDLIST\n", head + b'#EXT-X-KEY:METHOD=AES-128,URI="key"\n', b"<html>test"):
            with self.subTest(content=content):
                tr = FakeTransport({("GET", root): rsp(root, data=content)})
                o = p.probe(p.Candidate(root, "ТВ"), {"hosts": ["live.example"]}, tr)
                self.assertNotEqual(o.state, "live")
                self.assertEqual(tr.requests, [("GET", root)])

    def test_restrictions_not_assumed_geo(self):
        url = "https://live.example/live.m3u8"
        c = p.Candidate(url, "НТВ", major="НТВ")
        self.assertEqual(p.status_result(rsp(url, 403), "manifest", c).state, "access_denied")
        self.assertEqual(p.status_result(rsp(url, 451), "manifest", c).state, "legal_restriction")
        self.assertEqual(p.status_result(rsp(url, 403, b"Not available in your region"), "manifest", c).state, "regional")

    def test_mirror_domains_and_shifted_feeds(self):
        self.assertEqual(p.main_name("NTV.ru@+2", "НТВ +2"), "")
        c = p.Candidate("https://video.example.com/ntv.m3u8", "НТВ", major="НТВ")
        dat = [(p.replace(c, url=f"https://{host}/ntv.m3u8"), p.Result("live", "head", 200, effective, height))
               for host, effective, height in (
                   ("a.example.com", "a.example.com", 1080), ("b.example.com", "b.example.com", 720),
                   ("redirect.example.net", "c.example.com", 720), ("cdn.example.org", "cdn.example.org", 720),
               )]
        self.assertEqual([t for _, t in p.choose(dat)], ["НТВ", "НТВ [Резерв 2]"])

    def test_reject_private_credentials_and_sensitive_query(self):
        for bad in ("http://127.0.0.1/main.m3u8", "file:///etc/passwd", "https://user:pass@live.example/a.m3u8",
                    "https://live.example:8080/main.m3u8", "https://live.example\\@evil.example/path"):
            self.assertRaises(p.Rejected, p.url_parts, bad)
        rules = [{"hosts": ["live.example"]}]
        self.assertIsNone(p.match_rule(p.Candidate("https://live.example/a.m3u8?authToken=abc", "ТВ"), rules))
        self.assertIsNone(p.match_rule(p.Candidate("https://evil.example/a.m3u8", "ТВ"), rules))

    def test_optional_discovery_does_not_block_baseline(self):
        conf = {"sources": [{"name": "stable"}, {"name": "extra", "optional": True}]}
        rows = [{"source": "stable", "status": "ok"}, {"source": "extra", "status": "timeout"}]
        self.assertEqual(p.blocking_source_failures(conf, rows), [])
        rows[0]["status"] = "timeout"
        self.assertEqual(p.blocking_source_failures(conf, rows), ["stable"])

    def test_reviewed_query_and_explicit_restriction_guards(self):
        base = "https://live.example/one.m3u8"
        rule = {"hosts": ["live.example"], "public_query": ["filter.tracks"]}
        for suffix in ("?sign=public-looking", "?rlkey=abc", "?access_key=abc", "?unknown=abc", "?filter.tracks=https%3A%2F%2Felsewhere.example"):
            self.assertIsNone(p.match_rule(p.Candidate(base + suffix, "ТВ"), [rule]), suffix)
        self.assertEqual(p.match_rule(p.Candidate(base + "?filter.tracks=v5a1", "ТВ"), [rule]), rule)
        payload = '#EXTM3U\n#EXTINF:-1 group-title="Раздел VPN",TV\nhttps://live.example/one.m3u8\n#EXTINF:-1 group-title="Новости",TV\nhttps://live.example/two.m3u8\n'
        rows = list(p.parse_m3u(payload.encode(), "fixture"))
        self.assertEqual([candidate.url for candidate in rows], ["https://live.example/two.m3u8"])

    def test_mapping_requires_current_programme(self):
        u = "https://epg.example/guide.xml.gz"
        c = p.Candidate("https://video.example/one.m3u8", "НТВ", "NTV.ru", major="НТВ")
        cfg = {"epg": {"url": u, "ids_by_channel": {"НТВ": "4"}}}
        payload = b'<tv><channel id="4"/><programme channel="4" stop="20991231235959 +0000"/></tv>'
        tr = FakeTransport({("GET", u): rsp(u, data=p.gzip.compress(payload))})
        epg, mapping = p.guides(tr, cfg, [(c, c.name)])
        self.assertEqual(epg, u)
        txt = p.playlist([(c, c.name)], epg, mapping)
        self.assertIn('url-tvg="https://epg.example/guide.xml.gz"', txt)
        self.assertIn('tvg-id="4" tvg-source-id="NTV.ru"', txt)
        tr.routes[("GET", u)] = rsp(u, data=payload.replace(b"2099", b"1999"))
        self.assertEqual(p.guides(tr, cfg, [(c, c.name)]), (None, {}))

    def test_atomic_release_keeps_old_files_on_failed_source(self):
        out = tempfile.TemporaryDirectory()
        self.addCleanup(out.cleanup)
        root = Path(out.name)
        files = {"newyear_ru.m3u8": "#EXTM3U\n# old\n", "newyear_ru_vpn.m3u8": "#EXTM3U\n# old\n", "report.json": json.dumps({"published": True})}
        for file, val in files.items():
            (root / file).write_text(val)
        fail = {"source": "not online", "status": "timeout", "entries": 0}
        with patch.object(p, "read_source", return_value=(fail, [])), patch("builtins.print"):
            self.assertEqual(p.run({"sources": [{}], "stream_rules": []}, root, 8, 1), 1)
        for file, val in files.items():
            self.assertEqual((root / file).read_text(), val)


if __name__ == "__main__":
    unittest.main()
