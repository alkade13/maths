"""Test branching (tree) gluings of O: copies psi(O) glued at a 2-point pair (u,w) of the parent."""
import sys; sys.path.insert(0,'.')
from fractions import Fraction as F
from itertools import combinations, permutations
from verify45 import is45_fast
O=[0,49,75,83,98,101,117,119,121,159,269]
def amap(u,w):  # affine map sending 0->u, 269->w
    return lambda x: F(u)+F(w-u)*F(x)/269
good=[]
for u,w in permutations(O,2):
    psi=amap(u,w); P=[psi(x) for x in O]
    U=sorted(set(O)|set(P))
    if len(U)!=len(O)+len(P)-2: continue
    ok,aps=is45_fast(U)
    if ok:
        # cross edges?
        good.append((u,w,len(aps)))
print("single glue pairs giving (4,5) union:",len(good))
for g in good: print(g)
