"""Exp 2 (iv): fourfold rings r = (1 + eps cos 4x)(1 - p t), x = 2 pi t, 0 <= t <= N; lam = p N^2 = w N/R.

small     certified small squares between two neighbouring turns, for every tested eps > 0 and lam (down to 1/100)
tiny      how round must the ring be?  N = 10, p = 1/1000: certified small squares for eps = 2.4e-12; none found for eps = 2.2e-12
centred   centred many-turn squares: first lam of a scan with a certified square, against the prediction 2/max M of exp3_shape.py
shape     isolated squares of the closed curve r = 1 + eps cos 4x (random starts; a negative result is not certified)"""
import sys
import numpy as np
from flint import ctx, fmpq
from exp23_controls import Q, certify, krawczyk, newton
from exp3_shape import Shape, centred_candidates, inside, pred_threshold, show, side, small_candidates


def mode_small():
    ok = True
    for eps in ("0.05", "0.2", "0.4"):
        sh = Shape([(eps, 4)])
        for N in (2, 8):
            row = []
            for lam in ("1/100", "1/20", "1/10", "1/4", "1/2", "1", "3/2", "2"):
                if N == 2 and float(Q(lam)) > .5: continue
                p = Q(lam) / N ** 2; P = sh.piece(p); hit = None
                for n0 in range(N - 1):
                    for b in (1, -1):
                        for t in small_candidates(sh, N, float(p), 1, b, n0):
                            z = certify([P] * 4, t, rads=(1e-7, 1e-9, 1e-11, 1e-13, 1e-16, 1e-20), cap=.02)
                            if inside(z, N) and 0 < side(P, z) < 5 * float(p): hit = z; break
                        if hit: break
                    if hit: break
                row.append((lam, hit is not None)); ok &= hit is not None
            print("eps = %s N = %d, certified small square for lam =" % (eps, N), [l for l, h in row if h], "failed:", [l for l, h in row if not h], "| last:", hit and (show(hit), "side/p %.3f" % (side(P, hit) / float(p))), flush=True)
    return ok


def mode_tiny():
    ctx.prec = 256; N, p = 10, fmpq(1, 1000); res = {}; c = float(p) / (2 * np.pi)
    crit = (4 * np.pi ** 4 / 3 - 4 * np.pi ** 2) * c ** 5 / (4 * float(p) ** 2)
    print("predicted critical amplitude (4pi^4/3 - 4pi^2) c^5/(4p^2) = %.4g" % crit)
    for eps in ("0", "0.0000000000022", "0.0000000000024", "0.00000000001", "0.000001"):
        P = Shape([(eps, 4)]).piece(p); got = []
        for tau in np.linspace(0, 1, 48, endpoint=False):
            u = float(p) / 2 * (1 - 1j); t = tau + np.array([4, 4, 5, 5]) + np.angle(1 + u * (1j) ** np.arange(4)) / (2 * np.pi)
            z = newton([P] * 4, list(t), cap=.02, tol=1e-60)
            if z and all(0 < float(x) < N for x in z) and side(P, (z, 0)) > 1e-5:
                if any(krawczyk([P] * 4, z, r) for r in (1e-14, 1e-18, 1e-22)): got.append([round(float(x), 5) for x in z])
        res[eps] = len(got); print("eps = %s: certified small squares from 48 starts: %d %s" % (eps, len(got), got[:1]), flush=True)
    ctx.prec = 128
    return res["0"] == 0 and res["0.0000000000022"] == 0 and res["0.0000000000024"] > 0 and res["0.000001"] > 0


def many_turn(sh, N, lam, tries=60):
    """certified centred square (|m| < |d|) that uses at least N/2 turns, or None; and the number of candidates"""
    p = Q(lam) / N ** 2; P = sh.piece(p); c = [t for t in centred_candidates(sh, N, float(p)) if np.ptp(t) > N / 2]
    for t in c[:tries]:
        z = certify([P] * 4, t, cap=.05)
        if inside(z, N) and side(P, z) > .7 and np.ptp([float(x) for x in z[0]]) > N / 2: return z, len(c)
    return None, len(c)


def mode_centred():
    ok = True
    for eps in ("0", "0.05", "0.2", "0.4"):
        sh = Shape([(eps, 4)]); pr = pred_threshold(sh)
        for N in (8, 16, 32) if eps != "0" else (16,):
            first = None; none = []
            for f in (.7, .8, .85, .9, .95, .975, 1, 1.025, 1.05, 1.1, 1.15, 1.2, 1.3, 1.4, 1.6):
                lam = "%.5f" % (pr * f)
                if float(lam) / N > .45: break
                z, n = many_turn(sh, N, lam)
                if z: first = (lam, f, show(z)); break
                none.append((f, n))
            print("eps = %s N = %d: predicted 2/max M = %.4f; first certified square at lam = %s; below: no square (factor, candidates) %s"
                  % (eps, N, pr, first, none[-3:]), flush=True)
            ok &= first is not None
    return ok


def mode_shape(tries=3000):
    rng = np.random.default_rng(0); cnt = {}
    for eps in ("0.05", "0.2", "0.4", "0.5"):
        P = Shape([(eps, 4)]).piece(fmpq(0)); got = {}
        for _ in range(tries if eps != "0.5" else 500):
            z = certify([P] * 4, list(rng.random(4)), cap=.03)
            if z: got.setdefault(round(side(P, z), 6), show(z))
        cnt[eps] = len(got); print("closed curve r = 1 + %s cos 4x: isolated certified squares up to symmetry %d %s" % (eps, len(got), list(got.items())[:2]), flush=True)
    return cnt["0.5"] > 0                                      # positive control: the search does find squares


if __name__ == "__main__":
    m = sys.argv[1] if len(sys.argv) > 1 else "small"
    r = dict(small=mode_small, tiny=mode_tiny, centred=mode_centred, shape=mode_shape)[m]()
    print("PASS" if r else "FAIL"); sys.exit(0 if r else 1)
