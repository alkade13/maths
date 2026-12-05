"""Case split of the n-point search by m (number of 3-APs = number of midpoints).
Usage: python3 sat45_mcases.py n target CASE [degmax]
  CASE = 'eq:M'  -> exactly M midpoints among 1..n-2
  CASE = 'le:M'  -> at most M midpoints
  degmax (optional) -> every vertex lies in at most degmax 3-APs.
     For n=16, target 9: Ma-Tang's 17*tau <= 5n+3m (applied to H and to H-v) gives m >= 13 and d(v) <= m-9.
     Runs with degmax are therefore CONDITIONAL on that theorem; runs without it are unconditional."""
import sys
import sat45b
from pysat.card import CardEnc, EncType

n, target, case = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
degmax = int(sys.argv[4]) if len(sys.argv) > 4 else None
kind, M0 = case.split(':'); M0 = int(M0)
_build = sat45b.build

def build2(n, target, lex_len=200, seed=1):
    M, npc = _build(n, target, lex_len, seed)
    z = []
    for b in range(1, n - 1):
        lits = [M.var[(a, b, c)] for a in range(b) for c in range(b + 1, n)]
        M.top += 1; zb = M.top; z.append(zb)
        M.add([-zb] + lits)
        for l in lits: M.add([-l, zb])
    if kind == 'eq':
        enc = CardEnc.equals(lits=z, bound=M0, top_id=M.top, encoding=EncType.totalizer)
    else:
        enc = CardEnc.atmost(lits=z, bound=M0, top_id=M.top, encoding=EncType.totalizer)
    M.top = max(M.top, enc.nv)
    for cl in enc.clauses: M.add(cl)
    if degmax is not None:
        for v in range(n):
            lits = [M.var[t] for t in M.trip[1:] if v in t]
            enc = CardEnc.atmost(lits=lits, bound=degmax, top_id=M.top, encoding=EncType.seqcounter)
            M.top = max(M.top, enc.nv)
            for cl in enc.clauses: M.add(cl)
    return M, npc

sat45b.build = build2
res, M, dt = sat45b.run(n, target)
tag = f"n={n} target<={target} case={case} degmax={degmax}"
print(f"RESULT {tag}: {res if isinstance(res,str) else res}  stats={M.stats} time={dt:.1f}s", flush=True)
