"""Count order-infeasible pairs of ordered edges (2-edge ORDER cores) for small n, combinatorially via LP."""
import sys, itertools, numpy as np
from scipy.optimize import linprog
n=int(sys.argv[1])
T=[(a,b,c) for a in range(n) for b in range(a+1,n) for c in range(b+1,n)]
def feas(E):
    A=np.zeros((len(E),n-1))
    for k,(a,b,c) in enumerate(E): A[k,a:b]+=1; A[k,b:c]-=1
    r=linprog(np.zeros(n-1),A_eq=A,b_eq=np.zeros(len(E)),bounds=[(1,None)]*(n-1),method='highs')
    return r.status==0
bad=0; tot=0; ex=[]
for e,f in itertools.combinations(T,2):
    if len(set(e)&set(f))>1 or e[1]==f[1]: continue
    tot+=1
    if not feas([e,f]):
        bad+=1
        if len(ex)<8: ex.append((e,f))
print(n, "compatible-looking pairs", tot, "order-infeasible", bad); print(ex)
