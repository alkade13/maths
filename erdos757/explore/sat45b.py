"""sat45 with (i) exactly certified 2-edge ORDER cores added up front, (ii) reflection symmetry breaking (lex-leader),
(iii) frequent logging.  Usage: python3 sat45b.py n target [lex_len]"""
import sys, time, pickle, itertools, random
import sat45
from sat45 import Model, check, max_indep, all_large_indep, witness

def build(n, target, lex_len=200, seed=1):
    M = Model(n, target, True, seed)
    pc = pickle.load(open(f'../runs/sat/paircores_{n}.pkl', 'rb'))
    for (e, f) in pc:
        M.add([-M.var[e], -M.var[f]])
    # reflection sigma(i) = n-1-i ; lex-leader e <=lex sigma(e) on the first lex_len variables
    sig = lambda t: tuple(sorted(n - 1 - v for v in t))
    order = list(range(1, len(M.trip)))
    prev = None
    for i, v in enumerate(order[:lex_len]):
        w = M.var[sig(M.trip[v])]
        x, y = v, w
        if prev is None:
            M.add([-x, y])
        else:
            M.add([-prev, -x, y])
        M.top += 1; a = M.top
        if prev is None:
            M.add([-x, -y, a]); M.add([x, y, a])
        else:
            M.add([-prev, -x, -y, a]); M.add([-prev, x, y, a])
        prev = a
    return M, len(pc)

def run(n, target, lex_len=200, seed=1, log=sys.stdout):
    M, npc = build(n, target, lex_len, seed)
    print(f"n={n} target={target} paircores={npc} alpha-clauses={M.nalpha}", file=log, flush=True)
    t0 = time.time()
    while True:
        M.stats['iters'] += 1
        ts = time.time()
        if not M.s.solve():
            return 'UNSAT', M, time.time() - t0
        tsolve = time.time() - ts
        mod = M.s.get_model()
        edges = [M.trip[v] for v in range(1, len(M.trip)) if mod[v - 1] > 0]
        cls = check(M, edges)
        if cls:
            for cl in cls: M.add(cl)
        else:
            a, I = max_indep(n, edges)
            if a <= target:
                return ('SAT', edges, a), M, time.time() - t0
            M.stats['alpha'] += 1
            for J in [I] + all_large_indep(n, edges, target + 1, 20):
                M.add([M.var[t] for t in itertools.combinations(sorted(J), 3)])
        print(f"  iter {M.stats['iters']} solve={tsolve:.1f}s m={len(edges)} {M.stats} t={time.time()-t0:.0f}s", file=log, flush=True)

if __name__ == '__main__':
    n, target = int(sys.argv[1]), int(sys.argv[2])
    lex = int(sys.argv[3]) if len(sys.argv) > 3 else 200
    res, M, dt = run(n, target, lex)
    print(f"RESULT n={n} target<={target}: {res if isinstance(res,str) else res[0]} stats={M.stats} time={dt:.1f}s", flush=True)
    if not isinstance(res, str):
        _, edges, a = res
        x = witness(n, edges, random.Random(5))
        print("edges", edges, "alpha", a); print("witness", x)
        sys.path.insert(0, '..')
        from verify45 import is45_fast
        ok, aps = is45_fast(x)
        print("exact check: (4,5) =", ok, " AP set == edges:", ok and sorted(map(tuple, aps)) == sorted(edges))
