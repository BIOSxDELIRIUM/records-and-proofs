"""Independent positive, negative, and exhaustively generated small-case tests."""
from itertools import combinations
import json, sys, random
from pathlib import Path
from collections import Counter
import unittest
sys.path.insert(0,str(Path(__file__).resolve().parent))
import moore
HERE=Path(__file__).resolve().parent
def from6(line,k):
    n=ord(line[0])-63
    b=''.join(f'{ord(x)-63:06b}' for x in line[1:].strip())
    assert n==k*k+1 and len(b)>=n*(n-1)//2
    E=[[i,j] for j in range(n) for i in range(j) if b[j*(j-1)//2+i]=='1']
    return dict(k=k,N=n,edges=E)

def petersen():
    pairs=list(combinations(range(5),2))
    return dict(k=3,N=10,edges=[[i,j] for i,j in combinations(range(10),2) if not set(pairs[i])&set(pairs[j])])
def hoffman():
    d=json.loads((HERE/'tests/hs-three.json').read_text())
    return dict(d,edges=sorted(d['edges']+[[0,1],[10,11],[20,24]]))
def independent(d,added):
    k=d['k']; n=d['N']
    A=[set()for _ in range(n)]
    for i,j in d['edges']+added:
        assert i!=j and j not in A[i]
        A[i].add(j);A[j].add(i)
    return all(len(v)==k for v in A) and all(len(A[i]&A[j])==int(j not in A[i]) for i,j in combinations(range(n),2))

class RepairTests(unittest.TestCase):
    def test_input(self):
        ref=petersen()
        for bad in [dict(ref,k=57),dict(ref,N=11),dict(ref,k=True),dict(ref,edges=[[2,2]]),
                    dict(ref,edges=[[1,2],[2,1]]),dict(ref,edges=[[0,1],[1,2],[2,0]]),
                    dict(ref,edges=[[1,2],[2,3],[3,4],[1,4]]),dict(ref,edges=[[10,1]]),
                    dict(ref,edges=[[0,i] for i in range(1,5)]),dict(ref,edges=[[False,3]])]:
            with self.assertRaises(moore.InvalidGraph):moore.solve(bad)
    def test_incomplete(self):
        for k in (3,7,57):
            r=moore.solve({'N':k*k+1,'k':k,'edges':[]})
            self.assertEqual(r['status'],'undecided')
            self.assertFalse(r['below_degree_sum_threshold'])
    def test_explicit(self):
        for b in [petersen(),hoffman()]:
            for i in range(len(b['edges'])):
                w=dict(b,edges=b['edges'][:i]+b['edges'][i+1:])
                r=moore.solve(w)
                self.assertEqual(r['status'],'verified_completion')
                self.assertEqual(r['added'],[b['edges'][i]])
                self.assertTrue(r['one_pass_guarantee'])
                self.assertTrue(independent(w,r['added']))
    def test_no_hidden_data(self):
        rng=random.Random(7257)
        base=hoffman()
        for t in range(1,8):
            for _ in range(36):
                perm=rng.sample(range(50),50)
                edges=[sorted([perm[i],perm[j]]) for i,j in base['edges']]
                rng.shuffle(edges)
                d=dict(base,edges=edges[t:])
                u=moore.solve(d)
                if t<=3:self.assertTrue(u['one_pass_guarantee'])
                if u['status']=='verified_completion':
                    self.assertTrue(independent(d,u['added']))
                    if t<=3:self.assertEqual(sorted(edges[:t]),u['added'])
                else:self.assertEqual(u['status'],'undecided')
    def test_saturated_negative(self):
        # The graph from geng on 17 vertices has no completion of degree 4 (Hoffman--Singleton).
        for line in (HERE/'tests/k4.g6').read_text().splitlines():
            g=from6(line,4); self.assertEqual(moore.solve(g)['status'],'undecided')
    def test_geng(self):
        counts={}
        for k in (3,4):
            c=Counter()
            for line in (HERE/f'tests/k{k}.g6').read_text().splitlines():
                d=from6(line,k);r=moore.solve(d)
                c[(len(d['edges']),r['status'])]+=1
                if r['below_degree_sum_threshold']:self.assertEqual(r['status'],'verified_completion')
                if r['status']=='verified_completion':self.assertTrue(independent(d,r['added']))
            counts[k]=dict(c)
        self.assertEqual([sum(g.values()) for g in counts.values()],[103,317])
        print(counts)
    def test_output_mutation(self):
        g=hoffman();_,a=moore.read(g)
        self.assertTrue(moore.verify(7,a))
        # Switching two edges preserves degrees and the edge count. The geometry must fail.
        for i,j in [(0,1),(10,11),(0,10),(1,11)]:
            a[i]^=1<<j;a[j]^=1<<i
        self.assertTrue(all(x.bit_count()==7 for x in a))
        with self.assertRaises(moore.InvalidGraph):moore.verify(7,a)

if __name__=='__main__':unittest.main(verbosity=2)
