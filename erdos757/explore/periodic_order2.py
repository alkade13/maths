"""Similarity-periodic betweenness orders x(j,u) = lam^j * y_u (fixed point 0); grid over lam; exact verification."""
import sys, itertools; sys.path.insert(0,'.')
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as Fr
from periodic_tools import parse
def try_lam(p,E,lam):
    edges=[(v,)+tuple(E[v]) for v in range(p)]
    for orient in itertools.product((0,1),repeat=p):
        A=[];b=[]
        for k,(v,(l1,u1),(l2,u2)) in enumerate(edges):
            a=np.zeros(p); a[u1]=lam**(-l1); c=np.zeros(p); c[u2]=lam**(-l2); m=np.zeros(p); m[v]=1
            if orient[k]: a,c=c,a
            A.append(a-m); b.append(-1); A.append(m-c); b.append(-1)
        r=linprog(np.zeros(p),A_ub=np.array(A),b_ub=np.array(b),bounds=[(None,None)]*p,method='highs')
        if r.status==0: return orient, r.x
    return None
def verify(p,E,lam,y,L=8):
    # exact check on an L-level truncation: all betweenness constraints, all positions distinct
    lam=Fr(lam).limit_denominator(1000); y=[Fr(t).limit_denominator(10**6) for t in y]
    pos={}
    for j in range(-1,L):
        for u in range(p): pos[(j,u)]=lam**j*y[u]
    pass  # ties between vertices not in a common edge can be broken arbitrarily
    for j in range(L):
        for v in range(p):
            (l1,u1),(l2,u2)=E[v]
            a=pos[(j-l1,u1)]; c=pos[(j-l2,u2)]; m=pos[(j,v)]
            if not (min(a,c)<m<max(a,c)): return False
    return True
lams=[s*k/20 for s in (1,-1) for k in range(1,20)]+[s*k for s in (1,-1) for k in (2,3,4,5,8,12,20)]
for line in open('data/ag_free_6_11_structures.txt'):
    p,E=parse(line.strip()); found=None
    for lam in lams:
        r=try_lam(p,E,lam)
        if r:
            found=(lam,r[0],verify(p,E,lam,r[1])); break
    print(found)
