"""Subcase: maximal sets (every interior point is a midpoint, m = n-2).  Usage: python3 sat45_maximal.py n target"""
import sys, time
import sat45b
from sat45b import build
n, target = int(sys.argv[1]), int(sys.argv[2])
_build = sat45b.build
def build2(n, target, lex_len=200, seed=1):
    M, npc = _build(n, target, lex_len, seed)
    for b in range(1, n - 1):
        M.add([M.var[(a, b, c)] for a in range(b) for c in range(b + 1, n)])
    return M, npc
sat45b.build = build2
res, M, dt = sat45b.run(n, target)
print(f"RESULT maximal n={n} target<={target}: {res if isinstance(res,str) else res}  stats={M.stats} time={dt:.1f}s", flush=True)
