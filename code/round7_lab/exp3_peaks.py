"""Exp 3, the limit K = infinity: sharp peaks and valleys of the shape g = 1 + delta sum_{k>=1} 2^{-k beta} cos(4^k x).

Near x = 0 the function log g, scaled by 4^n and 2^{n beta}, tends to a multiple of
    h(s) = sum_{j in Z} b^{-j} (cos(4^j s) - 1),        b = 2^beta,
which has a strict maximum h(0) = 0.  By Theorem 19.21 a square-free curve has no dense homothetic packet of the shape g if some
peak and some valley of h have the same height d, with
    floor of the valley < base of the peak,    roof of the peak < top of the valley.
Here roof = 0 (strict maximum), so only the first inequality is needed.  It follows from numbers p, A, d, f, w with 2f < w and
    (i)   h(p) < A;
    (ii)  on each side of p there is a point q with h(q) > A + d, and h > A between the distance f and q;
    (iii) h > -d for |s| <= w/2.
CERTIFIED (used in the proof of Corollary 19.22(2)): everything is evaluated in ball arithmetic (Arb, 160 bits) on closed cells with
rational ends, subdivided until the inequality is decided.  Terms -20 <= j < 40; the two tails are enclosed:
    j >= 40:   -2 <= cos - 1 <= 0;         j < -20:   -u^2/2 <= cos u - 1 <= 0.

usage: exp3_peaks.py            (about 1 s; needs python-flint)"""
import sys
from flint import arb, fmpq, ctx

ctx.prec = 160
LO, HI = -20, 40


def ball(a, b):
    """ball that contains [a, b], rational ends"""
    return arb((a + b) / 2) + arb(0, 1) * arb((b - a) / 2)


class Shape:
    def __init__(s, beta):
        s.b = arb(2) ** arb(beta); s.c = {j: s.b ** -j for j in range(LO, HI)}
        s.high = 2 * s.b ** -HI / (1 - 1 / s.b); r = s.b / 16; s.low = r ** (1 - LO) / (2 * (1 - r))      # times x^2

    def h(s, x):
        t = arb(0)
        for j in range(LO, HI):
            u = x * arb(4) ** j / 2
            t -= 2 * s.c[j] * (u.sin() ** 2 if u.rad() < 2 else ball(fmpq(0), fmpq(1)))
        minus = ball(fmpq(-1), fmpq(0))
        return t + minus * s.high + minus * s.low * x * x


def above(S, a, b, level):
    """True only if h > level on [a, b] is proved; False if some cell of length < 10^-7 stays undecided"""
    todo = [(a, b)]
    while todo:
        a, b = todo.pop()
        if S.h(ball(a, b)) > level: continue
        if b - a < fmpq(1, 10 ** 7): return False
        m = (a + b) / 2; todo += [(a, m), (m, b)]
    return True


def criterion(S, p, A, d, f, w, reach=fmpq(2)):
    if not (2 * f < w and S.h(arb(p)) < arb(A)): return False
    for sign in (1, -1):
        q = next((k for k in range(1, 4001) if S.h(arb(p + sign * (f + reach * k / 4000))) > arb(A + d)), None)
        if q is None: return False
        q = p + sign * (f + reach * q / 4000); a, b = sorted((p + sign * f, q), key=lambda z: float(z.p) / float(z.q))
        if not above(S, a, b, arb(A)): return False
    return above(S, -w / 2, w / 2, arb(-d))


if __name__ == "__main__":
    good = True

    def check(x, t):
        global good; good &= bool(x); print("PASS " if x else "FAIL ", t, flush=True)

    q = lambda n, m=1: fmpq(n, m)
    P = q(37699112, 10 ** 7)                                                                                 # near 6 pi/5
    for S, name in ((Shape(q(3, 5)), "0.6"), (Shape(q(4, 5)), "0.8")):
        v = S.h(arb(P)); print("      beta = %s: h(p) = %s" % (name, v.str(12)))
        if name == "0.6": S6, v6 = S, v
        else: S8, v8 = S, v
    up = lambda v, e: fmpq(int(float(v) * 10 ** 6), 10 ** 6) + e
    A6, A8 = up(v6, q(8, 100)), up(v8, q(15, 1000))
    # positive controls: known identities and values
    x = arb(q(3, 10)); e = S6.h(4 * x) - S6.b * S6.h(x)
    check(e.contains(0) and e.rad() < 4 * S6.high, "control: h(4s) = 2^beta h(s), up to the tail %s" % S6.high.str(2, radius=False))
    check(not (S6.h(4 * x) - (S6.b + arb(q(1, 10 ** 5))) * S6.h(x)).contains(0), "control: a slightly wrong factor is refuted")
    check(S6.h(arb(0)).contains(0) and not S6.h(arb(0)) < 0, "control: h(0) = 0 is not refuted")
    check(S6.h(arb(q(1, 1000))) < 0, "control: h < 0 next to 0")
    # negative controls: false statements must be refused
    check(not criterion(S6, P, A6, q(18, 10), q(3, 100), q(2, 100)), "control: a floor wider than the base is refused")
    check(not criterion(S6, P, A6, q(18, 10), q(5, 1000), q(24, 100)), "control: a floor that is too small is refused")
    check(not criterion(S6, P, A6, q(18, 10), q(22, 1000), q(28, 100)), "control: a base that is too large is refused")
    check(not criterion(S6, q(0), q(1, 100), q(18, 10), q(3, 100), q(24, 100)), "control: a maximum is refused as a valley")
    # the claims
    check(criterion(S6, P, A6, q(18, 10), q(22, 1000), q(24, 100)), "beta = 0.6: valley at 6 pi/5 with floor <= 0.044, peak at 0 with base > 0.24, height 1.8")
    check(criterion(S8, P, A8, q(15, 10), q(15, 10 ** 4), q(3, 10)), "beta = 0.8: valley at 6 pi/5 with floor <= 0.003, peak at 0 with base > 0.3, height 1.5")
    print("PASS" if good else "FAIL"); sys.exit(0 if good else 1)
