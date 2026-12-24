"""Exp 3: rings over fourfold shapes with structure on K scales,
    r(x) = (1 + delta sum_{k=1}^K 2^{-k beta} cos 4^k x) (1 - p t),  x = 2 pi t, 0 <= t <= N,  lam = p N^2 = w N/R.
All squares that are reported are certified (Krawczyk, Arb).  "none" always means: none found (not certified).

closed   squares of the closed shape (p = 0) apart from the trivial centred family: single-turn squares for all small pitches
many     off-centre squares (0,-M,0,+M), M = 3, N = 8: smallest lam against the second-order prediction, K = 1..8
fixed    lam and N fixed, K grows: single-turn and (0,-M,0,+M) squares
small    small squares between two neighbouring turns, for K = 1..8 and every shape tested (also not fourfold)
Usage: python3 exp3_fractal.py closed|many|fixed|small"""
import sys
import numpy as np
from flint import arb, fmpq
from exp23_controls import Q, certify, controls, finish
from exp3_shape import Shape, inside, show, side, small_candidates, vector_candidates

RADS = (1e-7, 1e-9, 1e-11, 1e-13, 1e-15, 1e-17, 1e-20)


def shape(beta, delta, K):
    b = arb(Q(beta)) * arb(2).log(); s = Shape([(arb(Q(delta)) * (-(k * b)).exp(), 4 ** k) for k in range(1, K + 1)])
    assert sum(a for a, _ in s.fl) < 1; return s                # the factor stays positive


def starts(sh, p, e, N, X, rng, cnt, top, off=0., lo=None, hi=None):
    """random points t0, t2 = t0 + e2 - e0 + x, |x| <= X; v1, v3 complete the square; the starts where v1, v3 are nearest to turns e1, e3"""
    e = np.asarray(e, float); lo = max(0, -e.min()) if lo is None else lo; hi = N - e.max() if hi is None else hi
    t0 = e[0] + lo + (hi - lo) * rng.random(cnt); t2 = t0 + e[2] - e[0] + X * (2 * rng.random(cnt) - 1)
    z = lambda t: sh.g(2 * np.pi * t) * (1 - p * t) * np.exp(2j * np.pi * t)
    m, d = (z(t0) + z(t2)) / 2, (z(t0) - z(t2)) / 2; res = 0; T = [t0, None, t2, None]
    for k, s in ((1, 1j), (3, -1j)):
        v = m + s * d; th = np.angle(v) / (2 * np.pi); tt = t0 + e[k] - e[0]; T[k] = th + np.round(tt - th)
        res = np.maximum(res, abs(abs(v) / sh.g(2 * np.pi * T[k]) - (1 - p * T[k])))
    if off: res = np.where(abs(m) > off, res, 9.)
    i = np.argpartition(res, top)[:top]; return [[float(a[c]) for a in T] for c in i[np.argsort(res[i])]]


def centre(P, z):
    v = [P(t) for t in z[0]]; return float(np.hypot(sum(float(a[0]) for a in v), sum(float(a[1]) for a in v))) / 4


def mode_closed():
    rng = np.random.default_rng(1); ok = True; tab = []
    for beta in ("0.6", "0.8"):
        for delta in ("0.02", "0.05", "0.1", "0.2", "0.4"):
            row = []
            for K in range(1, 9):
                sh = shape(beta, delta, K); P = sh.piece(fmpq(0)); got = set(); ex = None; q = np.abs(sh.lq(sh.grid())[0]).max()
                for X in (.2, .06, .02, .006, .002, .0006, .0002):
                    for s in starts(sh, 0., [0, .25, .5, .75], 1, X, rng, 60000, 25, off=X / 2, lo=0, hi=.25):
                        z = certify([P] * 4, s, rads=RADS, cap=min(.02, .5 / 4 ** K))
                        if z and side(P, z) > .2 and centre(P, z) > X / 10: got.add(tuple(sorted(round(float(t) % .25, 5) for t in z[0]))); ex = show(z)
                row.append((K, round(float(q), 2), len(got))); tab.append((q, len(got)))
            print("beta %s delta %s: (K, max|(log g)'|, certified off-centre squares) %s  last: %s" % (beta, delta, row, ex), flush=True)
    a, b = max(q for q, n in tab if n == 0), min(q for q, n in tab if n > 0)
    print("largest slope without a square found %.2f, smallest slope with a square %.2f" % (a, b)); return any(n for _, n in tab)


def mode_many(M=3, N=8):
    """The prediction is asymptotic for w/R -> 0.  With the pitch p/(1 - pt) at depth t it can only be too large, by at most the
    factor 1 - w/R; so a first square below (1 - w/R) x prediction (one step of the scan less) would contradict it."""
    ok = True
    for beta in ("0.6", "0.8"):
        for delta in ("0.02", "0.1", "0.4"):
            row = []
            for K in range(1, 9):
                sh = shape(beta, delta, K); e = [M, .25, .5 + M, .75 + 2 * M]; Km = sh.K(sh.grid()); pr = 2 * N * N / max(((.5 + 1j * (2 * M + .5)) ** 2 * Km).real); hit = None
                for f in (.6, .7, .8, .9, 1, 1.1, 1.2, 1.35, 1.5, 1.75, 2, 2.5):
                    lam = "%.14f" % (pr * f)
                    if pr * f > .4 * N: break
                    p = Q(lam) / N ** 2; P = sh.piece(p)
                    for _, t in vector_candidates(sh, e, N, float(p), (24 if K < 8 else 12) * sh.m, per=12):
                        z = certify([P] * 4, t, rads=RADS, cap=min(.03, 1 / sh.m))
                        if inside(z, N) and side(P, z) > .4 and abs(float(z[0][3] - z[0][1]) - 2 * M - .5) < .3: hit = f; break
                    if hit: break
                row.append((K, float("%.3g" % pr), hit)); ok &= hit is not None and hit >= (1 - pr * hit / N) * .9
            print("beta %s delta %s: (K, predicted lam, factor of the first certified square) %s" % (beta, delta, row), flush=True)
    return ok


def one_small(sh, N, p, turns=(0,)):
    P = sh.piece(p)
    for n0 in turns:
        for b in (1, -1):
            for t in small_candidates(sh, N, float(p), 1, b, n0)[:8]:
                z = certify([P] * 4, t, rads=RADS + (1e-22,), cap=min(.02, .1 / sh.m))
                if inside(z, N) and 0 < side(P, z) < 5 * float(p): return z
    return None


def mode_fixed(N=8, M=3):
    rng = np.random.default_rng(2); ok = True; miss = []
    for beta in ("0.6", "0.8"):
        for delta, lam in (("0.02", "0.5"), ("0.1", "0.1"), ("0.1", "0.5"), ("0.4", "0.1"), ("0.4", "0.5")):
            p = Q(lam) / N ** 2; pf = float(p); row = []
            for K in range(1, 9):
                sh = shape(beta, delta, K); P = sh.piece(p); res = []
                for e, Xs, tag in (([0, .25, .5, .75], (.1, .03, .01), "S"), ([M, .25, .5 + M, .75 + 2 * M], (pf * N / 4, pf * N), "M")):
                    hit = False
                    for X in Xs:
                        for s in starts(sh, pf, e, N, X, rng, 100000, 30, off=.003 if tag == "S" else 0):
                            z = certify([P] * 4, s, rads=RADS, cap=min(.02, .5 / 4 ** K))
                            if inside(z, N) and side(P, z) > .3:
                                t = np.array([float(a) for a in z[0]])
                                if np.abs(t - t[0] - np.array(e) + e[0]).max() < .2: hit = True; break
                        if hit: break
                    res.append(tag if hit else "-")
                res.append("s" if one_small(sh, N, p) else "-"); row.append((K, "".join(res)))
                if res == ["-"] * 3: miss.append((beta, delta, lam, K))
            print("beta %s delta %s lam %s N %d: %s" % (beta, delta, lam, N, " ".join("%d:%s" % r for r in row)), flush=True)
    print("S = single turn, M = (0,-3,0,+3), s = small, - = none found; combinations without any certified square:", miss)
    return not miss


def mode_small():
    ok = True; L = [("beta %s delta %s K %d" % (b, d, K), shape(b, d, K)) for b in ("0.6", "0.8") for d in ("0.001", "0.1", "0.4") for K in range(1, 9)]
    L += [("1 + %s cos %d x" % (e, m), Shape([(e, m)])) for e, m in (("0.1", 1), ("0.1", 2), ("0.1", 3), ("0.02", 5))]
    row = []
    for name, sh in L:
        r = None
        for p in (fmpq(1, 100), fmpq(1, 1000), fmpq(1, 10 ** 5), fmpq(1, 10 ** 7), fmpq(1, 10 ** 9)):
            z = one_small(sh, 2, p)
            if z: r = float(p); break
        row.append((name, r)); ok &= r is not None
    print("ring with N = 2 turns, certified small square on two neighbouring turns: (shape, largest tested pitch with one)")
    for i in range(0, len(row), 4): print("   ", "; ".join("%s: %s" % x for x in row[i:i + 4]))
    P = Shape([("0", 4)]).piece(fmpq(1, 100)); st = small_candidates(Shape([("0.1", 4)]), 2, .01, 1, 1) + small_candidates(Shape([("0.1", 4)]), 2, .01, 1, -1)
    bad = [z for z in (certify([P] * 4, t, rads=RADS + (1e-22,), cap=.02) for t in st) if inside(z, 2) and 0 < side(P, z) < .05]
    print("control, round ring, %d starts taken from eps = 0.1: certified small squares %d" % (len(st), len(bad))); return ok and st and not bad


if __name__ == "__main__":
    m = sys.argv[1] if len(sys.argv) > 1 else "many"
    finish(controls() and dict(closed=mode_closed, many=mode_many, fixed=mode_fixed, small=mode_small)[m]())
