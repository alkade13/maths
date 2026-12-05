"""Cube-and-conquer driver for sat45b.  Cubes fix the edge (if any) whose midpoint is vertex 1, and the one whose
midpoint is vertex n-2.  Worker k of K handles cubes with index = k mod K.  All cuts are globally valid, so a cube is
UNSAT iff no solution has that edge pattern; all cubes UNSAT => UNSAT.
Usage: python3 sat45_cubes.py n target K k"""
import sys, time, itertools, random
from sat45b import build
from sat45 import check, max_indep, all_large_indep, witness

def cubes(M, n):
    v = M.var
    c1 = [[v[(0, 1, c)]] for c in range(2, n)] + [[-v[(0, 1, c)] for c in range(2, n)]]
    c2 = [[v[(a, n - 2, n - 1)]] for a in range(0, n - 2)] + [[-v[(a, n - 2, n - 1)] for a in range(0, n - 2)]]
    return [x + y for x in c1 for y in c2]

def solve_cube(M, n, target, assum, log):
    while True:
        M.stats['iters'] += 1
        if not M.s.solve(assumptions=assum):
            return 'UNSAT'
        mod = M.s.get_model()
        edges = [M.trip[u] for u in range(1, len(M.trip)) if mod[u - 1] > 0]
        cls = check(M, edges)
        if cls:
            for cl in cls: M.add(cl)
            continue
        a, I = max_indep(n, edges)
        if a <= target:
            return ('SAT', edges, a)
        M.stats['alpha'] += 1
        for J in [I] + all_large_indep(n, edges, target + 1, 20):
            M.add([M.var[t] for t in itertools.combinations(sorted(J), 3)])

if __name__ == '__main__':
    n, target, K, k = map(int, sys.argv[1:5])
    M, npc = build(n, target)
    C = cubes(M, n)
    mine = [i for i in range(len(C)) if i % K == k]
    t0 = time.time()
    print(f"worker {k}/{K}: {len(mine)} of {len(C)} cubes", flush=True)
    for i in mine:
        ts = time.time()
        r = solve_cube(M, n, target, C[i], sys.stdout)
        print(f"cube {i} {r if isinstance(r,str) else r[0]} {time.time()-ts:.1f}s stats={M.stats}", flush=True)
        if not isinstance(r, str):
            x = witness(n, r[1], random.Random(5)); print("edges", r[1], "alpha", r[2], "witness", x, flush=True)
            sys.exit(0)
    print(f"worker {k} ALL UNSAT time={time.time()-t0:.1f}s", flush=True)
