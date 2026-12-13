import datetime as dt
import unittest
import json
import hashlib
from copy import deepcopy
from tools import editions as e
from tools import referee as r

NOW = r.EXPIRES - dt.timedelta(days=1)
ENV = dict(GITHUB_REPOSITORY=r.REPO, GITHUB_REF='refs/heads/main',
           GITHUB_EVENT_NAME='workflow_dispatch', GITHUB_RUN_ATTEMPT='1',
           GITHUB_ACTOR='WillyNilsson', GITHUB_TRIGGERING_ACTOR='WillyNilsson',
           GITHUB_SHA='a'*40, GITHUB_RUN_ID='115', MATH_KEY='sk-'+'ant-'+'0'*43)


class Editions(unittest.TestCase):
    def setUp(self):
        self.refs = {e.slot(i):name+"c"*32 for i,name in enumerate(e.ORIGINAL_COMMITS,1)}
        self.packets=e.packet_list("tree-and-entropy")
        self.sent=[]
    def read(self,env):
        return dict(self.refs)
    def write(self,env,tag):
        ref=e.PREFIX+tag
        self.assertNotIn(ref,self.refs)
        self.refs[ref]=env["GITHUB_SHA"]
    def open(self):
        return e.open_round(ENV,NOW,self.read,self.write)
    def close(self,receipt,amount):
        e.settle(dict(ENV,EDITION_RECEIPT=receipt,ACCOUNTED=str(amount)),NOW,self.read,self.write)
    def reply(self,host,path,headers,data):
        self.assertEqual((host,path),('api.anthropic.com','/v1/messages'))
        self.assertNotIn("Authorization",headers)
        self.assertNotIn(ENV["MATH_KEY"],str(data))
        self.assertNotIn("tools",data)
        self.sent.append(data["messages"])
        return dict(model=r.MODEL,content=[{"type":"text","text":"Untrusted"}],
                    usage={"input_tokens":10000,"output_tokens":5000},stop_reason="end_turn")
    def test_roundtrip(self):
        receipt=self.open()
        results=[]
        called=e.perform(dict(ENV,EDITION_RECEIPT=receipt),self.packets,results.append,lambda:NOW,self.reply)
        self.assertEqual(called,760000)
        self.assertEqual(results[1]['estimated_micro_usd'],280000)
        self.assertNotIn("Untrusted",str(self.sent[1]))
        self.close(receipt,called)
        self.assertEqual(e.previous(self.refs),(1,760000))
        self.assertTrue(self.open().startswith("2:760000:"))
        with self.assertRaises(ValueError):
            self.close(receipt,called)
    def test_fail_closed(self):
        with self.assertRaises(ValueError):
            e.perform(ENV,self.packets,self.fail,lambda:NOW,self.fail)
        receipt=self.open()
        with self.assertRaises(ValueError):
            self.open()
        for bad in (0,-1,e.POOL+1,"bad"):
            with self.assertRaises(ValueError):
                self.close(receipt,bad)
        with self.assertRaises(ValueError):
            e.perform(dict(ENV,EDITION_RECEIPT=receipt),self.packets,self.fail,lambda:r.EXPIRES,self.fail)
        with self.assertRaises(ValueError):
            e.perform(dict(ENV,EDITION_RECEIPT=receipt,GITHUB_RUN_ATTEMPT="2"),
                      self.packets,self.fail,lambda:NOW,self.fail)
        with self.assertRaises(ValueError):
            e.perform(dict(ENV,EDITION_RECEIPT=receipt,GITHUB_RUN_ID="900"),
                      self.packets,self.fail,lambda:NOW,self.fail)
        self.close(receipt,e.POOL)
        with self.assertRaises(ValueError):
            self.open()
    def test_only_one_call_fits(self):
        self.close(self.open(),e.POOL-e.MAX_HOLD)
        receipt=self.open()
        amount=e.perform(dict(ENV,EDITION_RECEIPT=receipt),self.packets,lambda _:None,lambda:NOW,self.reply)
        self.assertEqual(len(self.sent),1)
        self.close(receipt,amount)
        with self.assertRaises(ValueError):
            self.open()
    def test_bad_baseline_and_no_injection(self):
        self.assertEqual(e.HISTORIC+e.POOL,99_000_000)
        self.assertEqual(e.MAX_HOLD,11_120_000)
        self.assertGreaterEqual(e.HISTORIC,r.RESERVE+sum(v for _,v in e.PRIOR)+5*e.BUFFER)
        for spec in ("../.env","tree-and-tree","bogus","tree;ls","$var"):
            with self.assertRaises(ValueError):
                e.packet_list(spec)
        self.refs[e.slot(2)]='0'*40
        with self.assertRaises(ValueError):
            self.open()

    def test_receipt_requires_complete_stream(self):
        def event(typ,**data):
            return b"data: "+json.dumps(dict(type=typ,**data)).encode()+b"\n"
        transcript = [
            event("message_start",message=dict(model=r.MODEL,content=[],usage=dict(
                input_tokens=11000,output_tokens=1,cache_creation_input_tokens=0))),
            event("content_block_start",index=0,content_block=dict(type="thinking")),
            event("content_block_delta",index=0,delta=dict(type="thinking_delta",thinking="private")),
            event("content_block_stop",index=0),
            event("content_block_start",index=1,content_block=dict(type="text",text="A")),
            event("content_block_delta",index=1,delta=dict(type="text_delta",text="B")),
            event("content_block_stop",index=1),
            event("message_delta",delta={},usage=dict(output_tokens=44000)),
            event("message_delta",delta=dict(stop_reason="end_turn"),usage=dict(output_tokens=45000)),
            event("message_stop")]
        answer=e.read_message(transcript)
        self.assertEqual(answer["content"],[{"type":"text","text":"AB"}])
        self.assertNotIn("private",str(answer))
        self.assertEqual(answer["usage"]["input_tokens"],11000)
        self.assertEqual(answer["usage"]["output_tokens"],45000)
        for incomplete in (transcript[:-1],transcript[:7]+transcript[-1:],
                           transcript[:-1]+[event("error"),transcript[-1]]):
            with self.assertRaises(ValueError):
                e.read_message(incomplete)

    def test_high_effort_cap(self):
        self.assertEqual(e.REVIEW_OUTPUT,65536)
        self.assertEqual(e.MAX_COST,11_010_048)
        self.assertGreaterEqual(e.MAX_HOLD,e.MAX_COST+e.BUFFER)
        payload=self.packets[0][1]
        self.assertEqual(payload["output_config"],{"effort":"high"})
        self.assertTrue(payload["stream"])
        env=dict(ENV,EDITION_RECEIPT=self.open())
        for unsafe in (dict(payload,max_tokens=65537),dict(payload,stream=False),
                       dict(payload,tools=["any"]),dict(payload,output_config={"effort":"low"})):
            with self.assertRaises(ValueError):
                e.perform(env,[("tree",unsafe)],self.fail,lambda:NOW,self.fail)

    def test_scoped_premises(self):
        packets = dict(e.packet_list("all"))
        for key,req in packets.items():
            body = json.loads(req["messages"][0]["content"])
            self.assertIn("Do not reject",req["system"])
            self.assertIn("precise unsupported step",req["system"])
            self.assertNotIn("tools",req)
            self.assertIn("status",body["research_context"]["records"])
            self.assertIn("title = {",body["bibliography"])
            self.assertEqual("upstream_ledger" in body,key in {"arrays","entropy","laws","fields"})
            if key=="arrays":
                sources = body["upstream_ledger"]["application_sources"]
                self.assertIn("schoenfeldBoundStrict_iff_riemannHypothesis.mpr",
                              sources["bridges/primes/CertifiedAlphabet.lean"])
                self.assertIn("rho",body["research_context"]["records"])
            if key=="entropy":
                records = body["research_context"]["records"]
                self.assertIn("schanuel",records)
                self.assertIn("algebraicIndependent_logarithms",records["logarithms"]["statement"])
                self.assertIn("LogApplication.capacityVariance",body["upstream_ledger"]["checks"])
                self.assertIn("LogApplication.matrix",body["upstream_ledger"]["checks"])
            if key in {"laws","fields"}:
                self.assertTrue(any(x.endswith(".algebraicIndependent_logarithms")
                                    for x in body["upstream_ledger"]["checks"]))
            if key=="rectangles":
                self.assertIn("excludes",body["research_context"]["records"]["arithmetic"]["limits"])
            if key=="advantage":
                path = "Extensions/Duo.lean"
                source = (e.ROOT/path).read_text(encoding="utf-8")
                excerpt = body["portable_lean_sources"][path]
                scope = body["portable_lean_source_scopes"][path]
                self.assertEqual(scope["first_line"],1)
                self.assertEqual(scope["line_range"],"inclusive")
                self.assertEqual(excerpt,"".join(source.splitlines(keepends=True)[:scope["last_line"]]))
                self.assertEqual(scope["full_file_sha256"],hashlib.sha256(source.encode()).hexdigest())
                self.assertEqual(scope["excerpt_sha256"],hashlib.sha256(excerpt.encode()).hexdigest())
                self.assertIn("structure Stock",excerpt)
                self.assertIn("theorem tree_packing",excerpt)
                self.assertTrue(excerpt.rstrip().endswith("exact I.ordinary_of_pack ((I.prune m).mpr p)"))
                self.assertNotIn("def componentRow",excerpt)
                self.assertIn("not a standalone Lean module",scope["omitted_scope"])
                self.assertLessEqual(len(req["messages"][0]["content"].encode()),370_000)
            if key=="ports":
                for path,source in body["portable_lean_sources"].items():
                    self.assertEqual(source,(e.ROOT/path).read_text(encoding="utf-8"))
                self.assertNotIn("portable_lean_source_scopes",body)
                scope = body["claim_index_scope"]
                index = (e.ROOT/"docs/theorems.md").read_text(encoding="utf-8")
                book = json.loads((e.ROOT/"research/registry.json").read_text(encoding="utf-8"))
                self.assertEqual(scope["full_file_sha256"],hashlib.sha256(index.encode()).hexdigest())
                for omitted in scope["duplicate_type_views_omitted"]:
                    claim = omitted["claim"]
                    original = index.split('<a id="claim-'+claim+'"></a>',1)[1].split('<a id="claim-',1)[0].strip()
                    supplied = next(x for x in body["claims"] if x.startswith("## "+omitted["heading"]+"\n"))
                    self.assertEqual(omitted["section_sha256"],hashlib.sha256(original.encode()).hexdigest())
                    self.assertIn(book["claims"][claim]["scope"],supplied)
                    self.assertEqual(original.count("Axioms used"),supplied.count("Axioms used"))
                    for declaration in book["claims"][claim]["formal"]:
                        self.assertIn(declaration,supplied)
                    self.assertNotIn("```lean",supplied)
                for claim in ("duo","two-components","two-orientation","two-plan"):
                    title = book["claims"][claim]["title"]
                    supplied = next(x for x in body["claims"] if x.startswith("## "+title+"\n"))
                    self.assertIn("```lean",supplied)
                self.assertLessEqual(len(req["messages"][0]["content"].encode()),370_000)

    def test_unpinned_context_is_rejected(self):
        db = json.loads((e.ROOT/"research/review-context.json").read_text(encoding="utf-8"))
        for url in ["https://github.com/x/y/blob/main/unpinned", "https://arxiv.org/abs/test?key=1",
                    "file:///tmp/body","https://example.net/test"]:
            changed = deepcopy(db)
            changed["research"]["status"]["sources"][0]["url"] = url
            with self.assertRaises(ValueError):
                e.review_context(changed,"tree")
