"""Adversarial tests for the three-terminal grid construction."""
from fractions import Fraction
import unittest
from diagnostics import advantage as a


class GridTests(unittest.TestCase):
    def test_six_site_and_new_gap(self):
        for m,size,rate,key in [(2,6,'15/4',4),(5,21,'93/10',10),(6,28,'13',14)]:
            row = a.triangular_protocol(m)
            self.assertEqual((row['sites'],row['private'],row['GHZ']),(size,rate,key))
            self.assertEqual(Fraction(row['ratio'])*Fraction(rate),key)

    def test_reject_broken_edge_or_pairing(self):
        graph = a.triangular_protocol(5,emit=True)
        pair = next(e for e,(x,_) in graph.items() if x==1)
        graph[pair] = (0,[])
        with self.assertRaises(AssertionError):
            a.simplex_witness(5,graph)
        with self.assertRaises(AssertionError):
            a.face_form(a.binary_flags(5),lambda x,y: 0,(2,2,2))

    def test_discrete_marginals(self):
        for m in range(2,81):
            u = (2*m+1)//3
            val = a.balanced_centers(m,u,3*u-m+1)
            self.assertLess(val,Fraction(12,11))
            self.assertGreaterEqual(val,Fraction(16,15))
            if m%3==0:
                self.assertEqual(val,Fraction(4*m+4,11*(m//3)+4))

    def test_internal_tradeoff(self):
        for b,w,k in [(6,12,23),(8,16,30),(8,18,31),(6,17,23),(6,18,24)]:
            actual,edges = a.crossed_protocol(b,w)
            self.assertEqual(actual,k)
            self.assertLessEqual(len(edges[3,4][1]),w)
        self.assertEqual(a.independent_coupling(),90)

    def test_saturated_crossing(self):
        from tools.test_crossed_ports import sweep
        k,n,patterns = sweep(6,12)
        self.assertEqual((k,n),(23,1))
        self.assertEqual(patterns,[(10,17,0,2,1,1,(12,)*6,(0,)*6)])
        self.assertEqual(sweep(5,8)[0],18)
        k,n,patterns = sweep(6,12,drop=1)
        self.assertEqual(k,22)
        self.assertGreater(n,1)
        self.assertGreater(len(patterns),1)
