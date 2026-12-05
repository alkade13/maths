"""Minimal non-realizable configurations on exactly 11 vertices (no isolated vertices), from saved enumeration."""
import pickle, sys
from enum_configs import realizable
levels = pickle.load(open("runs/levels_11.pkl", "rb"))
n = int(sys.argv[1]) if len(sys.argv) > 1 else 11
cnt = 0
for E in levels[n]:
    if not E: continue
    deg = [sum(v in e for e in E) for v in range(n)]
    if min(deg) == 0: continue
    if realizable(n, E) is not None: continue
    if all(realizable(n, [f for f in E if f != e]) is not None for e in E):
        cnt += 1
        print(f"MINIMAL n={n} m={len(E)} degs={sorted(deg, reverse=True)} edges={E}", flush=True)
print("total minimal (no isolated vertices):", cnt, flush=True)
