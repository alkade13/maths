"""Exp 3, the limit K = infinity: sharp peaks and valleys of the shape g = 1 + delta sum_{k>=1} b^{-k} cos(q^k x), b = 2^beta, q = 4.

Near x = 0 the function log g, scaled by q^n and b^n, tends to a multiple of
    h(s) = sum_{j in Z} b^{-j} (cos(q^j s) - 1),
which has a strict maximum at s = 0.  Theorem thm:peaks (Section 19) gives a square in every dense homothetic packet of the
shape g if some peak and some valley of h have the same height d and
    floor of the valley < base of the peak,    roof of the peak < top of the valley.
Here roof = 0 (strict maximum), so only the first inequality is needed.  CERTIFIED below: on a grid of cells h is bounded by its
value at the centre and |h(s) - h(s')| <= sum_j b^{-j} min(2, q^j |s - s'|); truncation is bounded by the tails of the series,
rounding by 1e-9 (the sums have at most 60 terms of size <= 200, in double precision).

usage: exp3_peaks.py            (about 10 s)"""
import sys
import numpy as np

ROUND = 1e-9


class Shape:
    def __init__(s, q, b, lo=-14, hi=40):
        s.q, s.b, s.lo, s.hi = q, b, lo, hi

    def centre(s, x):
        r = np.zeros_like(x)
        for j in range(s.lo, 16): r += s.b ** -j * (-2 * np.sin(float(s.q) ** j * x / 2) ** 2)
        return r

    def err(s, half, xmax):
        """bound for |h(s) - centre(s')|, |s - s'| <= half, |s| <= xmax"""
        e = sum(s.b ** -j * min(2., float(s.q) ** j * half) for j in range(s.lo, 16))
        e += 2 * s.b ** -16 / (1 - 1 / s.b)                                      # terms j >= 16
        r = s.b / s.q ** 2; e += .5 * xmax ** 2 * r ** (1 - s.lo) / (1 - r)       # terms j < lo: 1 - cos u <= u^2/2
        return e + ROUND

    def bounds(s, a, b, n):
        """certified lower and upper bounds of h on n cells of [a, b]"""
        w = (b - a) / n; c = a + w * (np.arange(n) + .5); v = s.centre(c); e = s.err(w / 2 * (1 + 1e-9), max(abs(a), abs(b))); return v - e, v + e


def criterion(S, p, half, d, A, f, w, n=2_000_000):
    """valley around p: h(p) <= A; h > A for f <= |s - p| <= the first cells with h > A + d; peak at 0: h > -d for |s| <= w/2.  True if f + f < w."""
    lo, up = S.bounds(p - half, p + half, n); cell = 2 * half / n; c = np.arange(n) * cell - half            # left ends relative to p
    mid = n // 2; bottom = S.bounds(p, p + 1e-9, 1)[1][0] <= A                                     # small cell at p itself
    ok = bottom
    for idx in (np.arange(mid, n), np.arange(mid - 1, -1, -1)):
        far = np.abs(c[idx] + cell / 2) - cell / 2 >= f; hit = np.nonzero(lo[idx] > A + d)[0]
        if not len(hit): return False
        ok &= bool(np.all(lo[idx][:hit[0]][far[:hit[0]]] > A))
    pl, _ = S.bounds(-w / 2, w / 2, n // 4); ok &= bool(np.all(pl > -d))
    return bool(ok and 2 * f < w)


if __name__ == "__main__":
    good = True

    def check(x, t):
        global good; good &= bool(x); print("PASS " if x else "FAIL ", t, flush=True)

    # controls: the two maxima of the exact symmetric case, and refusals
    S = Shape(4, 2 ** .6); x = np.array([.3, 1.1]); check(np.allclose(S.centre(4 * x), S.b * S.centre(x), atol=2 * S.err(0, 5)), "control: h(4s) = 2^beta h(s)")
    l, u = S.bounds(-1e-3, 1e-3, 1001); check(l[500] <= 0 <= u[500] and np.all(l <= 0), "control: the peak value h(0) = 0 is inside its bounds")
    check(not criterion(S, 2 * np.pi * .6, 1., 1.8, -5.9, .06, .02), "control: a floor wider than the base is refused")
    check(not criterion(S, 2 * np.pi, 1., 1.8, 0., .06, .2), "control: a maximum is refused as a valley")
    for beta, d, dA, f, w in ((.6, 1.8, .08, .022, .24), (.8, 1.5, .015, .0015, .3)):
        S = Shape(4, 2 ** beta); p = 2 * np.pi * .6; v = S.centre(np.array([p]))[0]
        check(criterion(S, p, .6, d, v + dA, f, w), "beta = %s: valley at 2 pi 3/5 with floor < %.4f, peak at 0 with base > %.4f, height %.2f" % (beta, 2 * f, w, d))
    print("PASS" if good else "FAIL"); sys.exit(0 if good else 1)
