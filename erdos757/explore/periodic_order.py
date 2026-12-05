"""Find a translation-periodic betweenness order x(j,u) = j*T + y_u for a periodic structure (exact LP via scipy, then verify exactly)."""
import sys, itertools; sys.path.insert(0,'.')
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as Fr
from periodic_tools import parse
def try_struct(s):
    p,E=parse(s)
    # variables y_0..y_{p-1}, T ; vertex (lvl,u) position = lvl*T + y_u with lvl in {0,-1}
    def row(l,u):
        r=np.zeros(p+1); r[u]+=1; r[p]+=l; return r
    edges=[(v,)+tuple(E[v]) for v in range(p)]   # (v, (l1,u1), (l2,u2)) ; l=1 means previous level (-1)
    for orient in itertools.product((0,1),repeat=p):
        A=[];b=[]
        for k,(v,(l1,u1),(l2,u2)) in enumerate(edges):
            a=row(-l1,u1); c=row(-l2,u2); m=row(0,v)
            if orient[k]: a,c=c,a
            A.append(a-m); b.append(-1)   # a + 1 <= m
            A.append(m-c); b.append(-1)   # m + 1 <= c
        # distinctness within a level and between consecutive levels is not needed for betweenness; require y distinct via objective-free
        r=linprog(np.zeros(p+1),A_ub=np.array(A),b_ub=np.array(b),bounds=[(None,None)]*p+[(1,None)],method='highs')
        if r.status==0:
            y=[Fr(round(t*64),64) for t in r.x]
            # exact verify on positions (perturb y to separate ties is unnecessary: strict inequalities with margin 1)
            okx=True
            for k,(v,(l1,u1),(l2,u2)) in enumerate(edges):
                pa=-l1*y[p]+y[u1]; pc=-l2*y[p]+y[u2]; pm=y[v]
                if not (min(pa,pc)<pm<max(pa,pc)): okx=False
            return orient, y, okx
    return None
for line in open('data/ag_free_6_11_structures.txt'):
    print(try_struct(line.strip()))
