"""Exact DP for chains / binary trees of copies of O glued at 2-point pairs (assumes no cross-copy APs; checked separately)."""
import sys; sys.path.insert(0,'.')
from itertools import permutations, product
from fractions import Fraction as Fr
from verify45 import is45_fast
O=[0,49,75,83,98,101,117,119,121,159,269]
ok,aps=is45_fast(O); E=[tuple(e) for e in aps]
n=11
confs=[X for X in range(1<<n) if all(not all(X>>v&1 for v in e) for e in E)]
pairs=[(i,j) for i,j in permutations(range(n),2) if {i,j}!={0,10}]
st=lambda X,p: (X>>p[0]&1, X>>p[1]&1)
def ratio(children, D=40):
    V={s:0 for s in product((0,1),repeat=2)}  # V_0: empty subtree below leaves' children
    copies=0; per=[]
    for d in range(D):
        W={}
        for s in V:
            best=-1
            for X in confs:
                if st(X,(0,10))!=s: continue
                val=bin(X&~((1<<0)|(1<<10))).count('1')+sum(V[st(X,p)] for p in children)
                best=max(best,val)
            W[s]=best
        V=W; copies=1+len(children)*copies
    tot=max(V[s]+s[0]+s[1] for s in V)
    return Fr(tot, 9*copies+2), copies
res=[]
for p in pairs:
    r,c=ratio([p],D=30); res.append((r,'chain',p))
print("chains: min ratio", min(res)[0], float(min(res)[0]), [x for x in res if x[0]==min(res)[0]][:3])
res2=[]
for p in pairs:
    for q in pairs:
        if p<q:
            r,c=ratio([p,q],D=9); res2.append((r,p,q))
res2.sort()
print("binary trees depth 9: min ratio", res2[0][0], float(res2[0][0]), res2[:3])
