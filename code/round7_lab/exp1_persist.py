"""Exp 1 (iii): an attempt to refute Proposition persist (squares persist with their action).

Base: a quadrangle with exactly one square Q, transverse, one vertex inside each edge.  The approximating polygon follows it, except that in the
eps-disc of some vertices of Q the edge is replaced by a double coil (N turns in, N turns out, flattened by a factor h, displaced at random, random
sense).  Inside the coil the primitive f is shifted by up to S ~ N * (area of the coil), which grows without bound as N does.
The proposition says: some square near Q has an action within O(eps) of A(Q), whatever N is.  A refutation would be a curve for which the smallest
|A(Q') - A(Q)| grows with S.  All squares near Q are enumerated exactly (rational arithmetic); actions are exact rationals, printed as floats.

With several coils there are thousands of squares, and one of them may have the old action by chance.  The test with ONE coil (2N+1 or so squares)
has no such excuse.  Null control: the squares whose vertex is on the inner half of the coil must NOT have the old action."""
import cmath, math, random
from controls import *

U = 10 ** 8


def base(rng):
    """A random convex quadrangle with exactly one square, whose vertices are well inside four different edges."""
    while True:
        P = [(round(U * r * math.cos(a)), round(U * r * math.sin(a))) for a, r in ((k * math.pi / 2 + rng.uniform(-.5, .5), rng.uniform(.55, .95)) for k in range(4))]
        r = finder(P)
        if len(r["squares"]) != 1 or r["num_families"] or not r["simple"]: continue
        q = r["squares"][0]
        if sorted(q["edges"]) == [0, 1, 2, 3] and all(.25 < float(Fr(t)) < .75 for t in q["t"]) and q["robust_radius"] > .02 * U: return P, q


def coil(N, h, chi, m=20):
    """Points of the double coil in the unit ellipse, from -1 to 1; Fermat radii (every turn adds the same area to the gap)."""
    k = N * m
    rad = lambda i: math.sqrt(1 - .985 * i / k)
    A = [rad(i) * cmath.exp(1j * chi * 2 * math.pi * i / m) for i in range(k + 1)]
    z = [-a for a in A] + A[::-1]
    return [complex(w.real, h * w.imag) for w in z]


def modified(P, q, where, N, eps, h, rng):
    """Returns the polygon and, for each vertex index of it, the coil depth (0 outside, up to 1 in the centre)."""
    out, depth = [], []
    order = {e: k for k, e in enumerate(q["edges"])}
    for e in range(4):
        a, b = complex(*P[e]), complex(*P[(e + 1) % 4])
        out.append(a); depth.append(0.)
        k = order[e]
        if k not in where: continue
        v = a + float(Fr(q["t"][k])) * (b - a); u = (b - a) / abs(b - a)
        c = complex(rng.uniform(-.6, .6), h * rng.uniform(-.6, .6)); z = coil(N, h, rng.choice((-1, 1)))
        out += [v - 3 * eps * u] + [v + eps * u * (c + w) for w in z] + [v + 3 * eps * u]
        depth += [0.] + [1 - abs(1 - 2 * i / (len(z) - 1)) for i in range(len(z))] + [0.]
    return [(round(z.real), round(z.imag)) for z in out], depth


def experiment(P, q, where, N, eps, h, rng):
    A0, side = Poly(P).action(q), q["side"]
    M, depth = modified(P, q, where, N, eps * U, h, rng)
    if len(set(M)) != len(M): return None
    r = finder(M, min_side=round(side / 2))
    if not r["simple"]: return None
    pm, p0 = Poly(M), Poly(P); v0 = p0.vertices(q); res = []
    ar = pm.area2 / 2 / U ** 2
    for s in r["squares"]:
        v = pm.vertices(s)
        # match the cyclic numbering
        k = min(range(4), key=lambda k: sum(abs(float(v[(i + k) % 4][j] - v0[i][j])) for i in range(4) for j in (0, 1)))
        far = max(math.dist([float(x) for x in v[(i + k) % 4]], [float(x) for x in v0[i]]) for i in range(4))
        if far > 6 * eps * U: continue
        a = pm.action(s); a = -a if k % 2 else a
        d = a - A0; d = float(d - round(d)) * ar
        res.append((abs(d), max(depth[e] for e in s["edges"])))
    return len(M), res


if __name__ == "__main__":
    run_controls()
    rng = random.Random(5)
    print("area units: the quadrangle has diameter ~ 1.5; S = largest |A(Q')-A(Q)|, min = smallest one")
    bounded, null, odd, unbounded, bad = [], [], True, [], 0
    for where, Ns, reps, hs, es in (((0,), (2, 8, 32), 6, (1., .1), (.04, .01)), ((0,), (128,), 2, (1.,), (.04,)), ((0, 1), (2, 5, 12), 3, (1., .1), (.04, .01)),
                                   ((0, 2), (2, 5, 12), 3, (1., .1), (.04, .01)), ((0, 1, 2, 3), (1, 2, 3), 2, (1., .1), (.04, .01))):
        for h in hs:
            for eps in es:
                rows = {}
                for N in Ns:
                    for _ in range(reps):
                        P, q = base(rng); x = experiment(P, q, where, N, eps, h, rng)
                        if x is None or not x[1]: bad += 1; continue
                        n, res = x; odd &= len(res) % 2 == 1
                        mn, S = min(res)[0], max(res)[0]
                        rows.setdefault(N, []).append((mn, S, len(res)))
                        bounded.append(mn / (eps * eps * h)); unbounded.append((N, S / (eps * eps * h)))
                        if len(where) == 1: null += [d / (N * eps * eps * h) for d, dep in res if dep > .5]
                print("  coils at %-12s h=%-4s eps=%-5s" % (where, h, eps), "  ".join("N=%d: squares %s  min %.1e  S %.1e" % (N, "%d-%d" % (min(z[2] for z in y), max(z[2] for z in y)), max(z[0] for z in y), max(z[1] for z in y)) for N, y in rows.items()), flush=True)
    print("  curves skipped (not simple after rounding, or no square found): %d of %d" % (bad, bad + len(bounded)))
    check(odd, "the number of squares near Q is always odd (degree 1)")
    check(max(bounded) < 6, "NO refutation: smallest |A(Q')-A(Q)| <= %.2f eps^2 h on %d curves, whatever N" % (max(bounded), len(bounded)))
    top = max(N for N, _ in unbounded)
    check(max(s for N, s in unbounded if N == top) > 10 * max(bounded), "the coils do shift the action: largest shift %.1f eps^2 h at N = %d" % (max(s for N, s in unbounded if N == top), top))
    check(min(null) > .1, "null control: squares with the vertex in the inner half of a coil have |A(Q')-A(Q)| >= %.2f N eps^2 h" % min(null))
    finish()
