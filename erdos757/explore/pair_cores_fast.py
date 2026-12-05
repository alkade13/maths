"""All order-infeasible pairs of ordered edges on n points, certified exactly (Gordan certificate), saved to file."""
import sys, itertools, pickle
from sat45 import order_feasible_float, order_infeasible_exact
n=int(sys.argv[1])
T=[(a,b,c) for a in range(n) for b in range(a+1,n) for c in range(b+1,n)]
bad=[]
for e,f in itertools.combinations(T,2):
    if len(set(e)&set(f))>1 or e[1]==f[1]: continue
    if not order_feasible_float(n,[e,f])[0]:
        assert order_infeasible_exact(n,[e,f]), (e,f)
        bad.append((e,f))
pickle.dump(bad,open(f'../runs/sat/paircores_{n}.pkl','wb'))
print(n,len(bad))
