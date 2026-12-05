import sys, pickle; sys.path.insert(0,'.'); sys.path.insert(0,'explore')
from bfrac import bfrac
from enum_configs import realizable
L=pickle.load(open('runs/levels_11.pkl','rb'))
for n in range(3,12):
    fails=[]; worst=(9,None)
    for E in L[n]:
        if not E: continue
        t,_=bfrac(n,[tuple(e) for e in E])
        if t<worst[0]: worst=(t,E)
        if t<1-1e-9: fails.append((t,E))
    real=[(t,E) for t,E in fails if realizable(n,E) is not None]
    print(f"n={n}: types={len(L[n])} B_frac abstract failures={len(fails)} realizable failures={len(real)} min t={worst[0]:.4f}", flush=True)
    for t,E in real[:3]: print("   REALIZABLE FAIL", t, E)
