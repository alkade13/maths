"""Exp 2 (i): the ring r = 1 - c theta with N = 10 turns and width w = 1/100 has no inscribed square of any size.

Certified (Arb, 128 bits): all centred squares, all small squares with |a| != |b| or n1+n3 != n0+n2 (exp2_free.py), and the case
|a| = |b| through the explicit chord lemma of exp2_lemma.py, which is run here as well.  From the text only the elementary
identity |v0|^2+|v2|^2 = |v1|^2+|v3|^2 and the reduction to integer vectors are used; the lemma with O-terms is not used.
Second check (multiprecision numbers, NOT certified): the obstruction for |a| = |b| = k against (4pi^4k^4/3 - 4pi^2k^2)c^5/R^4.
Controls: a ring with wN/R = 5/2, where a square is certified, must be left unresolved at that square; negative controls."""
import sys
from mpmath import mp, mpf, atan2, sqrt, pi, findroot
from flint import arb, fmpq
import exp2_lemma
from exp23_controls import Q, certify, PI
from exp2_free import Arm, Free


def ring_piece(p):
    p = arb(p) if isinstance(p, fmpq) else p
    def f(t):
        s, c = (2 * PI() * t).sin_cos(); r = 1 - p * t
        return r * c, r * s, -p * c - 2 * PI() * r * s, -p * s + 2 * PI() * r * c
    return f


def obstruction(k, c):
    """v0, v1 on one turn, v3 k turns further in, centre at distance 1; returns the depth by which v2 misses the turn of v3"""
    def phi(x, y): return sqrt(x * x + y * y) + c * atan2(y, x)
    def eq(x, y):
        a, b, d = phi(1 + x, y), phi(1 - y, x), phi(1 + y, -x)
        return [(a - b) / c, (a - d) / c - 2 * pi * k]
    mu = 2 * pi * c * k; x, y = findroot(eq, (mu / 2, -mu / 2), tol=mpf(10) ** (-1.6 * mp.dps))
    return phi(1 - x, -y) - phi(1 + y, -x)


def main():
    ok = exp2_lemma.main() == 0
    p = fmpq(1, 1000)
    f = Free(Arm(p, [0], [2], 10), dmin=3)
    print("ring N = 10, w = 0.01, wN/R = 0.1:"); r = f.run(); ok &= r; print("  no square of any size:", r)
    mp.dps = 60; c = mpf("0.001") / (2 * pi)
    for k in (1, 2, 5, 9):
        q = obstruction(k, c) / ((4 * pi ** 4 * k ** 4 / 3 - 4 * pi ** 2 * k ** 2) * c ** 5)
        print("  k = %d: obstruction %s, ratio to the leading term %s" % (k, mp.nstr(obstruction(k, c), 6), mp.nstr(q, 8)))
        ok &= abs(abs(q) - 1) < 0.02 * k
    # controls: a ring with a square
    pp = fmpq(5, 2) / 64; g = Free(Arm(pp, [0], [2], 8)); g.centred()
    left = [x for x in g.left if x[0][0] == "centred"]; hit = False
    for tag, a, b in left:
        z = certify([ring_piece(pp)] * 4, g.guess((tag, a, b)), cap=.05)
        if z and all(q - arb(z[1]) > 0 and q + arb(z[1]) < 8 for q in z[0]): hit = True; print("control wN/R = 2.5: unresolved", tag, "= certified square, turns", [round(float(q), 4) for q in z[0]])
    ok &= hit
    print("PASS" if ok else "FAIL"); return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
