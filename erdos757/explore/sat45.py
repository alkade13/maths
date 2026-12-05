"""Exhaustive search for (4,5)-sets with small Sidon number, via SAT + exact realizability cuts (CEGAR).

Points are labelled 0..n-1 in increasing real order, so a 3-AP is a triple a<b<c with midpoint b.
Variables e[a,b,c].  Hard SAT constraints (valid for every (4,5)-set):
  * each b is the midpoint of at most one triple   (distinct pair sums)
  * each pair lies in at most one triple            (linearity)
  (hereditary sparsity e(S) <= |S|-2 is then automatic: an edge inside S never has min S or max S as midpoint).
Lazy cuts, each certified with exact rational arithmetic:
  * ORDER:   the edge equations of a core of edges admit no strictly increasing solution        -> clause  not(core)
  * QUAD:    the core forces x_a + x_d = x_b + x_c for some a<b<c<d                             -> clause  not(core)
  * CLOSURE: the core forces 2x_b = x_a + x_c for a non-edge a<b<c (then it IS an AP of the set) -> clause  not(core) or e[a,b,c]
  * ALPHA:   an independent set I of size > target                                              -> clause  OR_{t subset I} e[t]
If the solver returns UNSAT, no (4,5)-set with n points has a Sidon subset of size <= target only.
"""
import sys, random, itertools, time
from fractions import Fraction as Fr
from math import lcm
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType

sys.setrecursionlimit(10000)

class Model:
    def __init__(self, n, target, alpha_upfront=True, seed=1):
        self.n, self.target = n, target
        self.var = {}
        self.trip = [None]
        for a in range(n):
            for b in range(a + 1, n):
                for c in range(b + 1, n):
                    self.var[(a, b, c)] = len(self.trip); self.trip.append((a, b, c))
        self.top = len(self.trip) - 1
        self.clauses = []
        self.s = Cadical195()
        # midpoint injectivity
        for b in range(1, n - 1):
            lits = [self.var[(a, b, c)] for a in range(b) for c in range(b + 1, n)]
            self._card(lits)
        # linearity
        for u in range(n):
            for v in range(u + 1, n):
                lits = [self.var[(u, v, c)] for c in range(v + 1, n)]
                lits += [self.var[(u, b, v)] for b in range(u + 1, v)]
                lits += [self.var[(a, u, v)] for a in range(u)]
                self._card(lits)
        self.nalpha = 0
        if alpha_upfront:
            for S in itertools.combinations(range(n), target + 1):
                self.add([self.var[t] for t in itertools.combinations(S, 3)])
                self.nalpha += 1
        self.stats = dict(order=0, quad=0, closure=0, alpha=0, iters=0)
        self.rng = random.Random(seed)

    def _card(self, lits):
        if len(lits) <= 1: return
        enc = CardEnc.atmost(lits=lits, bound=1, top_id=self.top, encoding=EncType.seqcounter)
        self.top = max(self.top, enc.nv)
        for cl in enc.clauses: self.s.add_clause(cl)

    def add(self, cl):
        self.s.add_clause(cl)

# ---------- exact linear algebra ----------
def rref_basis(n, edges):
    """Basis (list of n-vectors of Fractions) of {x : x_a - 2x_b + x_c = 0 for (a,b,c) in edges}."""
    rows = []
    for (a, b, c) in edges:
        r = [Fr(0)] * n; r[a] += 1; r[b] -= 2; r[c] += 1; rows.append(r)
    piv = []
    R = []
    for r in rows:
        r = r[:]
        for (pc, pr) in zip(piv, R):
            if r[pc] != 0:
                f = r[pc]
                r = [x - f * y for x, y in zip(r, pr)]
        nz = next((j for j in range(n) if r[j] != 0), None)
        if nz is None: continue
        f = r[nz]; r = [x / f for x in r]
        # eliminate from existing rows
        for i in range(len(R)):
            if R[i][nz] != 0:
                g = R[i][nz]; R[i] = [x - g * y for x, y in zip(R[i], r)]
        piv.append(nz); R.append(r)
    free = [j for j in range(n) if j not in piv]
    basis = []
    for fj in free:
        v = [Fr(0)] * n; v[fj] = Fr(1)
        for (pc, pr) in zip(piv, R):
            v[pc] = -pr[fj]
        basis.append(v)
    return basis

def in_rowspace(n, edges, f):
    """Is the linear form f (dict idx->coef) a combination of the edge equations?  Exact."""
    B = rref_basis(n, edges)
    return all(sum(Fr(c) * v[i] for i, c in f.items()) == 0 for v in B)

def order_feasible_float(n, edges):
    """LP: exists x with x_{i+1}-x_i >= 1 and edge equations?  (float, HiGHS)."""
    if not edges: return True, None
    # variables g_0..g_{n-2} >= 1 ; equations sum_{a..b-1} g - sum_{b..c-1} g = 0
    A = np.zeros((len(edges), n - 1))
    for k, (a, b, c) in enumerate(edges):
        A[k, a:b] += 1; A[k, b:c] -= 1
    res = linprog(np.zeros(n - 1), A_eq=A, b_eq=np.zeros(len(edges)), bounds=[(1, None)] * (n - 1), method='highs')
    return res.status == 0, (res.x if res.status == 0 else None)

def order_infeasible_exact(n, edges):
    """Certify exactly that {g > 0, A g = 0} is infeasible: find y with y^T A >= 0, != 0 (Gordan).  Returns bool."""
    m = len(edges)
    A = np.zeros((m, n - 1))
    for k, (a, b, c) in enumerate(edges):
        A[k, a:b] += 1; A[k, b:c] -= 1
    # maximize sum(y^T A) s.t. y^T A >= 0, -1 <= y <= 1
    res = linprog(-A.sum(axis=1), A_ub=-A.T, b_ub=np.zeros(n - 1), bounds=[(-1, 1)] * m, method='highs')
    if res.status != 0 or -res.fun < 1e-7: return False
    for den in (1, 2, 3, 4, 6, 8, 12, 16, 24, 48, 64, 120, 240, 720, 5040):
        y = [Fr(round(v * den), den) for v in res.x]
        z = [sum(y[k] * int(A[k, i]) for k in range(m)) for i in range(n - 1)]
        if all(t >= 0 for t in z) and any(t > 0 for t in z):
            return True
    y = [Fr(v).limit_denominator(10 ** 6) for v in res.x]
    z = [sum(y[k] * int(A[k, i]) for k in range(m)) for i in range(n - 1)]
    return all(t >= 0 for t in z) and any(t > 0 for t in z)

def minimize_core(edges, still_bad):
    core = list(edges)
    i = 0
    while i < len(core):
        trial = core[:i] + core[i + 1:]
        if still_bad(trial): core = trial
        else: i += 1
    return core

def integer_point(n, basis, rng):
    t = [rng.randint(-10 ** 9, 10 ** 9) for _ in basis]
    x = [sum(ti * v[i] for ti, v in zip(t, basis)) for i in range(n)]
    D = lcm(*[xi.denominator for xi in x])
    return [int(xi * D) for xi in x]

# ---------- independence ----------
def max_indep(n, edges):
    emask = [(1 << a) | (1 << b) | (1 << c) for (a, b, c) in edges]
    inc = [[] for _ in range(n)]
    for k, e in enumerate(edges):
        for v in e: inc[v].append(emask[k])
    order = sorted(range(n), key=lambda v: -len(inc[v]))
    best = [0, 0]
    def rec(pos, chosen, cnt):
        if cnt + (n - pos) <= best[0]: return
        if pos == n:
            best[0], best[1] = cnt, chosen; return
        v = order[pos]
        nc = chosen | (1 << v)
        if all((em & nc) != em for em in inc[v]):
            rec(pos + 1, nc, cnt + 1)
        rec(pos + 1, chosen, cnt)
    rec(0, 0, 0)
    return best[0], [v for v in range(n) if best[1] >> v & 1]

def all_large_indep(n, edges, size, limit=50):
    """Up to `limit` independent sets of exactly `size` vertices (for extra alpha cuts)."""
    emask = [(1 << a) | (1 << b) | (1 << c) for (a, b, c) in edges]
    inc = [[] for _ in range(n)]
    for k, e in enumerate(edges):
        for v in e: inc[v].append(emask[k])
    out = []
    def rec(v, chosen, cnt):
        if len(out) >= limit: return
        if cnt == size:
            out.append([u for u in range(n) if chosen >> u & 1]); return
        if v == n or cnt + (n - v) < size: return
        nc = chosen | (1 << v)
        if all((em & nc) != em for em in inc[v]):
            rec(v + 1, nc, cnt + 1)
        rec(v + 1, chosen, cnt)
    rec(0, 0, 0)
    return out

# ---------- the check ----------
def check(M, edges):
    """Return list of clauses to add (empty list => H is a genuine (4,5) AP-hypergraph)."""
    n = M.n
    ok, _ = order_feasible_float(n, edges)
    if not ok:
        core = minimize_core(edges, lambda E: not order_feasible_float(n, E)[0])
        assert order_infeasible_exact(n, core), ("order cert failed", core)
        M.stats['order'] += 1
        return [[-M.var[t] for t in core]]
    basis = rref_basis(n, edges)
    y = integer_point(n, basis, M.rng)
    out = []
    eset = set(edges)
    # coincidences cannot occur (order feasible => not forced); check quads and closure
    sums = {}
    for a in range(n):
        for d in range(a + 1, n):
            sums.setdefault(y[a] + y[d], []).append((a, d))
    cand_quads = []
    for s, prs in sums.items():
        if len(prs) > 1:
            for (p, q) in itertools.combinations(prs, 2):
                idx = sorted(set(p) | set(q))
                if len(idx) == 4:
                    a, b, c, d = idx
                    if {p, q} == {(a, d), (b, c)}:
                        cand_quads.append((a, b, c, d))
    pos = {v: i for i, v in enumerate(y)}
    cand_aps = []
    for a in range(n):
        for c in range(a + 2, n):
            if (y[a] + y[c]) % 2 == 0:
                b = pos.get((y[a] + y[c]) // 2)
                if b is not None and a < b < c and (a, b, c) not in eset:
                    cand_aps.append((a, b, c))
    for (a, b, c, d) in cand_quads[:3]:
        f = {a: 1, d: 1, b: -1, c: -1}
        if not in_rowspace(n, edges, f): continue
        core = minimize_core(edges, lambda E: in_rowspace(n, E, f))
        M.stats['quad'] += 1
        out.append([-M.var[t] for t in core])
    for (a, b, c) in cand_aps[:3]:
        f = {a: 1, c: 1, b: -2}
        if not in_rowspace(n, edges, f): continue
        core = minimize_core(edges, lambda E: in_rowspace(n, E, f))
        M.stats['closure'] += 1
        out.append([-M.var[t] for t in core] + [M.var[(a, b, c)]])
    return out

def witness(n, edges, rng):
    """Exact rational strictly increasing generic realization (list of ints) or None."""
    basis = rref_basis(n, edges)
    ok, g = order_feasible_float(n, edges)
    if not ok: return None
    for _ in range(50):
        x0 = [0.0]
        for gi in g: x0.append(x0[-1] + gi)
        # least squares coords t of x0 in basis, then perturb
        Bm = np.array([[float(v[i]) for v in basis] for i in range(n)])
        t, *_ = np.linalg.lstsq(Bm, np.array(x0), rcond=None)
        t = [Fr(float(ti)).limit_denominator(10 ** 6) + Fr(rng.randint(-1000, 1000), 10 ** 9) for ti in t]
        x = [sum(ti * v[i] for ti, v in zip(t, basis)) for i in range(n)]
        if all(x[i] < x[i + 1] for i in range(n - 1)):
            D = lcm(*[xi.denominator for xi in x])
            return [int(xi * D) for xi in x]
    return None

def run(n, target, alpha_upfront=True, seed=1, max_iters=10 ** 7, log_every=200, extra_alpha=20):
    M = Model(n, target, alpha_upfront, seed)
    t0 = time.time()
    while M.stats['iters'] < max_iters:
        M.stats['iters'] += 1
        if not M.s.solve():
            return 'UNSAT', M, time.time() - t0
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
            for J in [I] + all_large_indep(n, edges, target + 1, extra_alpha):
                M.add([M.var[t] for t in itertools.combinations(sorted(J), 3)])
        if M.stats['iters'] % log_every == 0:
            print(f"  iter {M.stats['iters']} {M.stats} t={time.time()-t0:.0f}s", flush=True)
    return 'LIMIT', M, time.time() - t0

if __name__ == '__main__':
    n, target = int(sys.argv[1]), int(sys.argv[2])
    up = (sys.argv[3] == '1') if len(sys.argv) > 3 else True
    res, M, dt = run(n, target, up)
    print(f"n={n} target<= {target}: {res if isinstance(res,str) else res[0]}  stats={M.stats} time={dt:.1f}s")
    if not isinstance(res, str):
        _, edges, a = res
        x = witness(n, edges, random.Random(5))
        print("edges", edges, "alpha", a)
        print("witness", x)
        sys.path.insert(0, '..')
        from verify45 import is45_fast, three_aps
        ok, aps = is45_fast(x)
        print("exact check: (4,5) =", ok, " AP set == edges:", ok and sorted(map(tuple, aps)) == sorted(edges))
