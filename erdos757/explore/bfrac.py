"""B_frac: is there a distribution on independent sets with P(v in I) >= 2/3 - d(v)/27 for all v?  (LP over maximal independent sets)"""
import sys; sys.path.insert(0,'.')
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
from verify45 import is45_fast
def maximal_indeps(n,E):
    em=[(1<<a)|(1<<b)|(1<<c) for a,b,c in E]
    inc=[[m for m in em if m>>v&1] for v in range(n)]
    out=[]
    def ok(S,v):
        S2=S|(1<<v); return all((m&S2)!=m for m in inc[v])
    def rec(v,S):
        if v==n:
            if all(S>>u&1 or not ok(S,u) for u in range(n)): out.append(S)
            return
        if ok(S,v): rec(v+1,S|(1<<v))
        rec(v+1,S)
    rec(0,0); return out
def bfrac(n,E):
    d=[0]*n
    for e in E:
        for v in e: d[v]+=1
    req=np.array([2/3-dv/27 for dv in d])
    Is=maximal_indeps(n,E)
    A=np.array([[I>>v&1 for I in Is] for v in range(n)],dtype=float)
    # maximize t s.t. A lam >= t*req, sum lam = 1
    k=len(Is); c=np.zeros(k+1); c[-1]=-1
    Aub=np.hstack([-A, req.reshape(-1,1)]); bub=np.zeros(n)
    Aeq=np.zeros((1,k+1)); Aeq[0,:k]=1
    r=linprog(c,A_ub=Aub,b_ub=bub,A_eq=Aeq,b_eq=[1],bounds=[(0,None)]*(k+1),method='highs')
    return -r.fun, len(Is)
def run(name,X):
    ok,aps=is45_fast(X); E=[tuple(e) for e in aps]
    t,k=bfrac(len(X),E); print(f"{name}: n={len(X)} m={len(E)} #maxIS={k} best scale t={t:.4f} ({'B_frac holds' if t>=1-1e-9 else 'B_frac FAILS'})")
O=[0,49,75,83,98,101,117,119,121,159,269]
T=[0,105,158,210,262,316,498,524,527,838,1054,1414,1584,2330]
run("O",O); run("T",T)
phi=lambda x: 101+F(18,269)*x
S=set(O); cur=list(O)
for K in (2,3):
    cur=[phi(x) for x in cur]; S|=set(cur); run(f"S_{K}",sorted(S))
