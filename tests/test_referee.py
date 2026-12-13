import datetime as dt
import unittest
from unittest.mock import patch
from tools import referee as r

NOW = r.EXPIRES - dt.timedelta(days=1)
ENV = dict(GITHUB_REPOSITORY=r.REPO, GITHUB_REF='refs/heads/main',
           GITHUB_EVENT_NAME='workflow_dispatch', GITHUB_RUN_ATTEMPT='1',
           GITHUB_ACTOR='WillyNilsson', GITHUB_TRIGGERING_ACTOR='WillyNilsson',
           GITHUB_SHA='a'*40, SLOT_TOKEN='unit-test')

class Safety(unittest.TestCase):
    @patch("http.client.HTTPSConnection")
    def test_default_transport(self, connection):
        client = connection.return_value
        response = client.getresponse.return_value
        response.status = 201
        response.read.return_value = (b'{"ref":"refs/tags/review-budget/slot-01",'
                                      b'"object":{"sha":"' + b'a'*40 + b'"}}')
        self.assertEqual(r.reserve(ENV, NOW, 1), r.verify_context(ENV,NOW,1))
        connection.assert_called_once_with("api.github.com", timeout=540)
        client.request.assert_called_once()
        client.close.assert_called_once()
        response.status = 307
        with self.assertRaisesRegex(RuntimeError, 'HTTP 307'):
            r.reserve(ENV, NOW, 1)
        self.assertEqual(client.request.call_count, 2)

    def test_denials_precede_io(self):
        for k in ('GITHUB_REF', 'GITHUB_EVENT_NAME', 'GITHUB_RUN_ATTEMPT',
                  'GITHUB_ACTOR', 'GITHUB_TRIGGERING_ACTOR','GITHUB_REPOSITORY', 'GITHUB_SHA'):
            with self.subTest(k=k), self.assertRaises(ValueError):
                r.reserve({**ENV,k:'other'}, NOW, 1, self.fail)
        for t, slot in ((r.EXPIRES,1),(NOW,0),(NOW,12),(NOW,-1),(NOW,True)):
            with self.subTest(t=t,slot=slot), self.assertRaises(ValueError):
                r.reserve(ENV,t,slot,self.fail)
        with self.assertRaises(ValueError):
            r.review(ENV,NOW,1,{},self.fail)

    def test_path(self):
        for topic in ['../README', '/tmp', 'tree.tex', '.env', 'a;b', 'tree\n']:
            with self.assertRaises(ValueError):
                r.make_packet(topic)

    def test_long_review_needs_both_slots(self):
        for bad in ["0-1","1-1","2-1","8-11","11-12","1-2-3","01","-1","1\n"]:
            with self.assertRaises(ValueError):
                r.slot_numbers(bad)
        self.assertEqual(r.slot_numbers("10-11"), (10,11))
        posted=[]
        def reserve(host,path,headers,data):
            posted.append(data["ref"])
            return {"ref":data["ref"],"object":{"sha":data["sha"]}}
        with self.assertRaises(ValueError):
            r.reserve_for_call(ENV,NOW,11,r.LONG_OUTPUT,reserve)
        self.assertFalse(posted)
        receipt=r.reserve_for_call(ENV,NOW,10,r.LONG_OUTPUT,reserve)
        self.assertEqual(len(posted),2)
        self.assertEqual(receipt,",".join(posted))
        self.assertLessEqual(r.WINDOW*r.INPUT_PRICE+r.LONG_OUTPUT*r.OUTPUT_PRICE,2*r.RESERVE)
        req=r.make_packet("tree",extended=True)
        self.assertEqual(req["max_tokens"],32768)
        for wrong in [posted[0],posted[1],receipt[::-1]]:
            with self.assertRaises(ValueError):
                r.review({**ENV,"SLOT_RECEIPT":wrong},NOW,10,req,self.fail)
        with self.assertRaises(ValueError):
            r.review({**ENV,"SLOT_RECEIPT":receipt},NOW,10,{**req,"max_tokens":32769},self.fail)

    def test_budget_and_uniqueness(self):
        self.assertEqual((r.LIMIT,r.SLOTS,r.RESERVE),(99_000_000,11,9_000_000))
        self.assertLessEqual((r.WINDOW*8+r.MAX_OUTPUT*40)*r.SLOTS, r.LIMIT)
        tags=set()
        def fake(host,path,headers,data):
            self.assertEqual(host, 'api.github.com')
            self.assertNotIn('x-api-key',headers)
            if data['ref'] in tags: raise RuntimeError('existing')
            tags.add(data['ref'])
            return {'ref':data['ref'],'object':{'sha':data['sha']}}
        for i in range(1,12):
            r.reserve(ENV,NOW,i,fake)
            with self.assertRaises(RuntimeError):
                r.reserve(ENV,NOW,i,fake)
        self.assertEqual(len(tags),11)

    def test_no_retry_or_secret_in_feedback(self):
        calls=[]
        env={**ENV,'SLOT_RECEIPT':r.verify_context(ENV,NOW,1),
             'MATH_KEY':'sk-'+'ant-'+'0'*40}
        request=r.make_packet('tree')
        self.assertEqual(set(request),{'messages','model','system','service_tier','output_config','max_tokens'})
        self.assertEqual(request['model'],'claude-fable-5-2')
        self.assertEqual(request['service_tier'],'standard_only')
        def bad(*args):
            calls.append(1)
            raise TimeoutError()
        with self.assertRaises(TimeoutError):r.review(env,NOW,1,request,bad)
        self.assertEqual(len(calls),1)
        def ok(host,path,headers,data):
            self.assertEqual((host,path),('api.anthropic.com','/v1/messages'))
            self.assertNotIn('Authorization',headers)
            return {'content':[{'type':'thinking','thinking':'omit'},{'type':'text','text':'Review'}],
                    'model':r.MODEL,'usage':{'input_tokens':100,'output_tokens':200}}
        result=r.review(env,NOW,1,request,ok)
        self.assertEqual(result['estimated_micro_usd'],8800)
        self.assertNotIn(env['MATH_KEY'],str(result))
        self.assertNotIn('omit',str(result))
        with self.assertRaises(ValueError):r.review(env,NOW,2,request,ok)
        def partial(*args):
            return {'content':[{'type':'thinking','thinking':'omit'}],
                    'model':r.MODEL, 'stop_reason':'max_tokens',
                    'usage':{'input_tokens':100,'output_tokens':r.MAX_OUTPUT}}
        record = r.review(env,NOW,1,request,partial)
        self.assertEqual((record['status'],record['text']), ('usage only',''))
        self.assertNotIn('omit',str(record))
        self.assertEqual(record['estimated_micro_usd'], 600800)
