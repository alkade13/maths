"""s1_curves: the barrier curves of Fermat's spiral as graphs W(rho4), and the path problem in their complement (floating point).

Square z_k = m + i^k v, z_0 = exit vertex (z4 of the idea), z_1, z_2, z_3 on F_N; |z|^2 = rho, arg z = rho mod pi on F_N (c = 1).
Small squares |v| < |m|: z_k = m(1 + i^k q); centred squares: z_k = i^k v(1 + i^-k p).  With J = arg m (arg v) the conditions are
rho_k = J + e_k + arg(1 + ..), e_k in pi Z (k pi/2 + pi Z), e_1 fixed; one curve for each kind and each pair (e_2 - e_1, e_3 - e_1).
Curves are computed on a grid of J by iteration; samples without convergence are dropped (this can only ENLARGE the complement)."""
from s1_lib import *


def level_curves(T, dJ=.2, n3max=None, iters=80, chunk=400, rmin=0.):
    """list of runs (kind, n2, n3, rho0 increasing, W0, rho1, rho2, rho3); vertices in rmin <= rho <= T"""
    K = int(T / pi) + 2; r2 = np.arange(-K, K + 1); r3 = r2 if n3max is None else np.arange(-n3max, n3max + 1); Jg = np.arange(-2., T + 2, dJ); runs = []; ph = np.array([1j ** k for k in range(4)])
    for kind in (0, 1):
        n2, n3 = [a.ravel() for a in np.meshgrid(r2, r3, indexing="ij")]; h = pi / 2 * kind
        for b in range(0, len(n2), chunk):
            a2, a3 = n2[b:b + chunk], n3[b:b + chunk]; e = np.stack([h + 0 * a2, 2 * h + pi * a2, 3 * h + pi * a3])[:, :, None]; q = np.zeros((len(a2), len(Jg)), complex)
            f = ph if kind == 0 else ph.conj(); sg = -1 if kind == 0 else 1
            def step(q):
                r = [Jg + e[k - 1] + np.angle(1 + f[k] * q) for k in (1, 2, 3)]; r0 = r[0] + r[2] - r[1]; S = (r[0] + r[2]) / 2; w = (r0 - r[1]) + 1j * sg * (r[0] - r[2])
                M = (S + np.sqrt(np.maximum(S * S - abs(w) ** 2 / 4, 0))) / 2; return w / (4 * np.maximum(M, 1e-9)), r, r0
            for i in range(iters):
                qn = step(q)[0]; qn = np.where(abs(qn) > 1, qn / np.maximum(abs(qn), 1e-9), qn); q = q + (qn - q) * (.6 if i < iters // 2 else 1.)
            qn, r, r0 = step(q); W = Jg + np.angle(1 + q) - r0; W = W - pi * np.round(W / pi)
            ok = (abs(qn - q) < 1e-9) & (abs(q) > 1e-9) & (abs(q) < 1) & (r0 > 0)
            for x in r: ok &= (x >= rmin) & (x <= T)
            for c in np.nonzero(ok.sum(1) > 1)[0]:
                o = ok[c]; br = np.nonzero(~(o[1:] & o[:-1] & (np.diff(r0[c]) > 0) & (abs(np.diff(W[c])) < 1)))[0] + 1
                for seg in np.split(np.arange(len(Jg)), br):
                    if len(seg) > 1 and o[seg[0]]: runs.append((kind, int(a2[c]), int(a3[c]), r0[c][seg], W[c][seg], r[0][c][seg], r[1][c][seg], r[2][c][seg]))
    return runs


def columns(runs, cols):
    """for every column the sorted list (W, run)"""
    ci, w, rid = [], [], []
    for i, r in enumerate(runs):
        a, b = np.searchsorted(cols, r[3][0]), np.searchsorted(cols, r[3][-1], side="right")
        if b > a: k = np.arange(a, b); ci.append(k); w.append(np.interp(cols[a:b], r[3], r[4])); rid.append(np.full(b - a, i))
    if not ci: return [(np.zeros(0), np.zeros(0, int))] * len(cols)
    ci, w, rid = map(np.concatenate, (ci, w, rid)); o = np.lexsort((w, ci)); ci, w, rid = ci[o], w[o], rid[o]; s = np.searchsorted(ci, np.arange(len(cols) + 1))
    return [(w[s[i]:s[i + 1]], rid[s[i]:s[i + 1]]) for i in range(len(cols))]


class Strip:
    """complement of the barrier curves on given columns.  Two gaps in neighbouring columns are joined iff no curve that crosses the whole strip
    between them separates them (this over-approximates the reachable set).  For rho <= T the spiral itself, W = 0, is a barrier."""
    def __init__(self, runs, T, cols):
        M = len(runs); runs = runs + [(9, 0, 0, np.array([-1., T]), np.zeros(2))]; self.cols, self.C = cols, columns(runs, cols); C = self.C
        rnd = np.random.default_rng(3).integers(1, 2 ** 62, M + 1, dtype=np.uint64); n = np.array([len(c[0]) + 1 for c in C]); self.off = np.concatenate([[0], np.cumsum(n)]); A, B, K = [], [], []
        for i in range(len(cols) - 1):
            r, r1 = C[i][1], C[i + 1][1]
            h = [np.concatenate([[np.uint64(0)], np.cumsum(np.where(np.isin(a, b), rnd[a], np.uint64(0)), dtype=np.uint64)]) for a, b in ((r, r1), (r1, r))]
            # every node of one side is linked to one representative node of the other side; nodes of one side with equal hash are neighbours: chain them
            u, f = np.unique(h[1], return_index=True); p = np.minimum(np.searchsorted(u, h[0]), len(u) - 1); g = u[p] == h[0]
            a, b = [np.nonzero(g)[0]], [f[p[g]]]; u, f = np.unique(h[0], return_index=True); p = np.minimum(np.searchsorted(u, h[1]), len(u) - 1); g = u[p] == h[1]
            a.append(f[p[g]]); b.append(np.nonzero(g)[0]); a, b = np.concatenate(a), np.concatenate(b); A.append(a + self.off[i]); B.append(b + self.off[i + 1]); K.append(np.full(len(a), i))
        self.A, self.B, self.K = map(np.concatenate, (A, B, K))

    def reach(self, istart, lo, hi, w0=0.):
        """gaps reachable from W = w0 at column istart by paths that stay in the columns lo..hi; hull per column (min W, max W, number of gaps)"""
        from scipy.sparse import coo_matrix
        from scipy.sparse.csgraph import connected_components
        g = (self.K >= lo) & (self.K < hi); e = np.arange(lo, hi + 1); A = np.concatenate([self.A[g], self.off[e]]); B = np.concatenate([self.B[g], self.off[e + 1] - 1]); n = self.off[-1]
        lab = connected_components(coo_matrix((np.ones(len(A), np.int8), (A, B)), (n, n)), directed=False)[1]        # W = -pi/2 and pi/2 are the same line
        s = lab == lab[self.off[istart] + int(np.searchsorted(self.C[istart][0], w0))]; out = np.zeros((hi - lo + 1, 3))
        for i in range(lo, hi + 1):
            k = np.nonzero(s[self.off[i]:self.off[i + 1]])[0]
            if len(k): w = np.concatenate([[-pi / 2], self.C[i][0], [pi / 2]]); out[i - lo] = w[k[0]], w[k[-1] + 1], len(k)
        return out

    def barrier(self, istart, lo, hi, side=1):
        """bisection: the last column up to which (side = 1; from which on, side = -1) W = +-pi/2 is NOT reachable; and the hull there"""
        free = lambda h: bool((h[:, 1] > 1.5707).any()); f = (lambda c: self.reach(istart, lo, c)) if side == 1 else (lambda c: self.reach(istart, c, hi))
        far = hi if side == 1 else lo; h = f(far)
        if not free(h): return far, h
        good, bad = istart, far
        if free(f(good)): return None, None
        while abs(good - bad) > 1:
            c = (good + bad) // 2
            if free(f(c)): bad = c
            else: good = c
        return good, f(good)


def envelope(x, N):
    """closed form for N -> oo: the two sides of the free channel around W = 0 (absolute values, unordered) and their sum x/(4 N sqrt(1-x^2))"""
    s = np.sqrt(1 - x * x); q = x / (1 + s); be = 2 * np.arctan(q); f = x / (4 * pi * N * s); return f * be, f * (pi - be), f * pi
