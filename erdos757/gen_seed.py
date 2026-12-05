# Emit S_K (5/9 chain) as a pair-structure: index 0=min, 1=max, others sorted; plus d free extra vertices.
import sys
from fractions import Fraction as F
from verify45 import three_aps
K=int(sys.argv[1]); d=int(sys.argv[2])
O=[0,49,75,83,98,101,117,119,121,159,269]
phi=lambda x: F(101)+F(18)*F(x)/269
S=set(F(x) for x in O); cur=[F(x) for x in O]
for _ in range(K-1):
    cur=[phi(x) for x in cur]; S|=set(cur)
S=sorted(S); n=len(S)
order=[0,n-1]+list(range(1,n-1))
pos={v:i for i,v in enumerate(order)}
pa=[-1]*(n+d); pc=[-1]*(n+d)
for (a,b,c) in three_aps(S):
    pa[pos[b]]=pos[a]; pc[pos[b]]=pos[c]
print(n+d, " ".join(f"{pa[i]},{pc[i]}" for i in range(2,n+d)))
