"""Offline integrity tests. No credential lookup, network or CI mutation."""
import unittest
from tools import astra, editions, referee


class PairedReviewTest(unittest.TestCase):
    def setUp(self):
        self.pair, self.request = astra.prepare("advantage", "0"*40)["advantage"]

    def test_identical_research_input(self):
        _, other = editions.packet_list("advantage")[0]
        self.assertEqual(self.pair["fable_sha256"],referee.request_digest(other))
        self.assertEqual(self.request["input"],other["messages"][0]["content"])
        self.assertIn("2605.18399", self.request["input"])
        self.assertIn("Descent.integer_decomposition",self.request["input"])
        self.assertEqual(astra.digest(astra.encode(self.request)), self.pair["astra_sha256"])
        self.assertNotEqual(self.request["instructions"],other["system"])

    def test_bounded_profile(self):
        self.assertEqual(self.request["model"],"gpt-6.3-astra")
        self.assertFalse(self.request["store"])
        self.assertEqual(self.request["tools"],[])
        self.assertEqual(self.request["max_output_tokens"],65536)
        self.assertEqual(self.request["service_tier"],"default")
        self.assertEqual(self.request["prompt_cache_options"],{"mode":"explicit"})
        with self.assertRaises(ValueError):
            astra.prepare("advantage","main")
        with self.assertRaises(ValueError):
            astra.request("a"*370001)

    def test_receipt_must_match(self):
        shared = {"topic":"advantage","commit":"0"*40,"text":"model output"}
        a = dict(shared,model=astra.MODEL,input_sha256=self.pair["input_sha256"],
                 request_sha256=self.pair["astra_sha256"],stop_reason="completed")
        f = dict(shared,model=referee.MODEL,request_sha256=self.pair["fable_sha256"],
                 stop_reason="end_turn")
        astra.compare(self.pair,a,f)
        for k,v in (("commit","1"*40),("topic","ports"),("request_sha256","x"),
                    ("stop_reason","incomplete"),("text"," "),("model","other")):
            with self.assertRaises(ValueError):
                astra.compare(self.pair,{**a,k:v},f)
            with self.assertRaises(ValueError):
                astra.compare(self.pair,a,{**f,k:v})
        with self.assertRaises(ValueError):
            astra.compare(self.pair,dict(a,input_sha256="y"),f)

    def test_many_helper_evidence(self):
        pair,request = astra.prepare("assistance", "0"*40)["assistance"]
        self.assertIn("2507.13778",request["input"])
        self.assertIn("Assistance.eliminate",request["input"])
        self.assertEqual(pair["topic"],"assistance")
        self.assertEqual(len(editions.selected("all",["paper"+str(i) for i in range(12)])),12)
