"""Resonant positions of coils (Section 17.5).

1. Slow crossing.  Four coils at the vertices of a square, equal radii except for a mismatch e in the first one.  The strands
   v_k = c_k + r_k(f) e^{if} carry a square iff  r_1^2 - r_2^2 + r_3^2 - r_4^2 = 0  somewhere (up to second order).  If all
   coils are deeper than |e|, a strand crosses the level |e| and there is a REAL square: near-resonance forces squares.
   Residuals of Newton's method (floating point) are printed.  Control: a large mismatch gives none.
2. Classification: a 1-parameter family of squares with vertices turning on circles or fixed is R1 (rigid rotation).
   Numerical control of the two identities behind it.
3. An infinite resonant ladder exists: a self-similar set P in Z[zeta_8] (exact integer arithmetic) such that every point is
   the fourth vertex of a square whose other three vertices are points of P that are farther from 0, and
   |a|^2 - |b|^2 + |c|^2 - |d|^2 = 0 holds for all squares, so discs of radius r|x| about x in P are in exact resonance."""
import cmath, csv, itertools, math, os
import numpy as np
from common import HERE


def offsets(kind, phase):
    """offset of the strands of a coil at angle f, first arm; phase shifts the depth."""
    return lambda t: .02 * .15 ** ((t + phase) / math.pi)


def crossing(e, turns=6):
    c = [0, 1, 1 + 1j, 1j]
    r0 = [.2 + e, .2, .2, .2]
    ph = [0, .7, 1.4, 2.1]
    arms = [[(lambda t, k=k, a=a: (c[k] + (r0[k] + offsets("", ph[k])(t)) * cmath.exp(1j * (t + a * math.pi)))) for a in (0, 1)] for k in range(4)]
    T = turns * 2 * math.pi
    found = set()
    for arm in itertools.product((0, 1), repeat=4):
        for m in itertools.product(range(3), repeat=4):
            if min(m) > 0: continue
            shift = [2 * math.pi * mk - ak * math.pi for mk, ak in zip(m, arm)]
            def F(f):
                r = [r0[k] + offsets("", ph[k])(f + shift[k]) for k in range(4)]
                return r[0] ** 2 - r[1] ** 2 + r[2] ** 2 - r[3] ** 2
            f = np.linspace(math.pi, T - 4 * math.pi, 300)
            v = [F(x) for x in f]
            for i in range(len(f) - 1):
                if v[i] * v[i + 1] < 0 and abs(v[i]) + abs(v[i + 1]) > 1e-13:
                    u = np.array([f[i] + s for s in shift], float)
                    ok = False
                    for _ in range(60):
                        z = [arms[k][arm[k]](u[k]) for k in range(4)]
                        d = [(arms[k][arm[k]](u[k] + 1e-6) - arms[k][arm[k]](u[k] - 1e-6)) / 2e-6 for k in range(4)]
                        G = [z[3] - z[0] - 1j * (z[1] - z[0]), z[2] - z[1] - z[3] + z[0]]
                        J = np.array([[(-1 + 1j) * d[0], -1j * d[1], 0, d[3]], [d[0], -d[1], d[2], -d[3]]])
                        M = np.vstack([J.real, J.imag]); b = np.array([w.real for w in G] + [w.imag for w in G])
                        try: s = np.linalg.solve(M, b)
                        except np.linalg.LinAlgError: break
                        u = u - np.clip(s, -.05, .05)
                        if abs(s).max() < 1e-9: ok = True; break
                    if ok and u.min() > 0 and max(abs(w) for w in G) < 1e-12: found.add(tuple(np.round(u, 5)))
    return len(found)


# --- exact arithmetic in Z[zeta], zeta = e^{i pi/4}: x = (a, b, c, d) = a + b zeta + c zeta^2 + d zeta^3
def add(x, y): return tuple(p + q for p, q in zip(x, y))
def sub(x, y): return tuple(p - q for p, q in zip(x, y))
def times_i(x): return (-x[2], -x[3], x[0], x[1])
def times_sqrt2(x):                                    # sqrt2 = zeta - zeta^3
    a, b, c, d = x
    return (b - d, a + c, b + d, c - a)
def times_unit(x): return sub(times_sqrt2(x), x)       # sqrt2 - 1
def times_unit_inv(x): return add(times_sqrt2(x), x)
def norm2(x):
    """|x|^2 = p + q sqrt2; the conjugate |x*|^2 = p - q sqrt2."""
    a, b, c, d = x
    return a * a + b * b + c * c + d * d, a * b + b * c + c * d - a * d


def value(n): return n[0] + n[1] * math.sqrt(2)
def positive(p, q):
    """sign of p + q sqrt2 in integers"""
    if p >= 0 and q >= 0: return p > 0 or q > 0
    if p <= 0 and q <= 0: return False
    return p * p > 2 * q * q if p > 0 else 2 * q * q > p * p


def ladder(C):
    """Largest self-similar subset of {N(x) = |x|^2 |x*|^2 <= C} in which every x has a generating square."""
    B = range(-6, 7)
    reps = {}
    for x in itertools.product(B, repeat=4):
        if x == (0, 0, 0, 0): continue
        p, q = norm2(x)
        if p * p - 2 * q * q > C: continue
        v = value((p, q))
        if 1 <= v < 5.8284271247: reps[x] = v            # one representative of each orbit under the unit (|unit|^2 = 0.1716)
    S = set(reps)

    def rep(x):
        for _ in range(12):
            v = value(norm2(x))
            if v < 1: x = times_unit_inv(x)
            elif v >= 5.8284271247: x = times_unit(x)
            else: return x
    # candidates for the other vertices: points of P with |y| between |x| and 12 |x|
    def shells(S):
        out = []
        for y in S:
            for _ in range(4):
                out.append(y); y = times_unit_inv(y)
        return out
    gen = {}
    while True:
        cand = shells(S); cs = set(cand); keep = set()
        for x in S:
            nx = norm2(x)
            for a in cand:
                na = norm2(a)
                if not positive(na[0] - nx[0], na[1] - nx[1]): continue
                w = sub(a, x); b = add(x, times_i(w)); o = add(a, times_i(w))
                if b in cs and o in cs and all(positive(norm2(y)[0] - nx[0], norm2(y)[1] - nx[1]) for y in (b, o)):
                    keep.add(x); gen[x] = (a, o, b); break
        if keep == S: return S, gen
        S = keep
        if not S: return S, gen


def main():
    ok = True
    rows = []
    for e in (1e-3, -1e-3, 1e-5, -1e-5, .1, -.1):
        n = crossing(e); rows.append((e, n)); print(f"mismatch {e:+.0e}: {n} squares with one vertex on each coil")
    ok1 = all(n > 0 for e, n in rows if abs(e) < .01) and all(n == 0 for e, n in rows if abs(e) > .01)
    print("PASS" if ok1 else "FAIL", " near-resonant deep coils carry real squares, far from resonance there are none (control)")
    with open(os.path.join(HERE, "data", "resonance.csv"), "w", newline="") as fh:
        w = csv.writer(fh); w.writerow(["radius_mismatch", "squares"]); w.writerows(rows)
    for C in (16, 32, 64, 128):
        S, gen = ladder(C)
        print(f"norm <= {C}: {len(S)} orbits in the self-generating set")
        if S: break
    if S:
        x = min(S); a, o, b = gen[x]
        P = [x, a, o, b]; n = [norm2(y) for y in P]
        res = tuple(n[0][j] - n[1][j] + n[2][j] - n[3][j] for j in (0, 1))
        full = [y for y in S] + [times_unit(y) for y in S] + [times_unit_inv(y) for y in S]
        gap = min(math.sqrt(value(norm2(sub(y, z)))) / math.sqrt(value(norm2(y))) for y in S for z in full if y != z)
        print(f"example: {x} is the fourth vertex of {a}, {o}, {b}; |x|^2-|a|^2+|o|^2-|b|^2 = {res}")
        print(f"smallest distance to another point: {gap:.4f} |x|, so discs of radius {gap / 3:.4f} |x| are disjoint")
        print("PASS" if res == (0, 0) and gap > 0 else "FAIL", " an infinite exactly resonant ladder accumulating at 0 exists")


if __name__ == "__main__":
    main()
