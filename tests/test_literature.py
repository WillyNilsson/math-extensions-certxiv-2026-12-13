from unittest import TestCase
from tools import literature as l

DATE = "2024-01-01"
TOPICS = [{"id":"test","query":"graph"}]
ATOM = b"""<feed xmlns="http://www.w3.org/2005/Atom" xmlns:ax="http://arxiv.org/schemas/atom">
 <entry><title>Test graph</title><published>2026-03-01T04:00Z</published>
 <id>http://arxiv.org/abs/2603.00123v2</id><ax:doi>10.1234/Abc</ax:doi></entry></feed>"""
OA = b'{"results":[{"title":"Test graph!","publication_date":"2026-03-02","id":"https://openalex.org/W42","doi":"https://doi.org/10.1234/abc"}]}'
CR = b'{"message":{"items":[{"title":["Graph (print)"],"published":{"date-parts":[[2026,3]]},"DOI":"10.1234/abc"}]}}'


class Search(TestCase):
    def test_merge_and_dates(self):
        doc = l.collect(TOPICS,DATE,lambda s,*_: dict(arxiv=ATOM,openalex=OA,crossref=CR)[s])
        self.assertFalse(doc["unavailable"])
        self.assertEqual(len(doc["candidates"]),1)
        result = doc["candidates"][0]
        self.assertEqual(result["dates"],["2026-03-01","2026-03-02"])
        self.assertEqual(result["providers"],["arxiv","crossref","openalex"])
        self.assertEqual(result["urls"],["https://arxiv.org/abs/2603.00123","https://doi.org/10.1234/abc"])
        self.assertEqual(list(l.entries("arxiv","anything","2027-01-01",ATOM)),[])
        freq = CR.replace(b"Graph (print)", b"Distillation for sub-6 GHz channels")
        self.assertEqual(list(l.entries("crossref", "GHZ distillation", DATE, freq)),[])
        self.assertIn("Test graph",l.markdown(doc))

    def test_no_blind_retries(self):
        calls = []
        def blocked(site,*_):
            calls.append(site)
            raise RuntimeError("HTTP 429")
        doc = l.collect(TOPICS*2, DATE, blocked)
        self.assertCountEqual(calls, l.SITES)
        self.assertEqual(doc["searches"][0]["arxiv"],"HTTP 429")
        self.assertEqual(doc["searches"][1]["arxiv"],"skipped")

    def test_boundaries(self):
        self.assertNotIn("<",l.escape("<img>|@people"))
        self.assertNotIn("@",l.escape("<img>|@people"))
        self.assertIn(r"\[",l.escape("[link](file:///a)"))
        self.assertEqual(l.normalize_doi("10.1234/a)](evil"),"")
        with self.assertRaises(ValueError):
            list(l.parse("arxiv",b"<!DOCTYPE x><foo/>"))
        with self.assertRaises(ValueError):
            l.request("untrusted", "query", DATE)
        hosts = {l.request(s,"graph",DATE)[0] for s in l.SITES}
        self.assertEqual(hosts, {"api.crossref.org","export.arxiv.org","api.openalex.org"})
        l.queries()
