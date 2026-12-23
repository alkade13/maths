"""High-precision search for small squares on coils inserted into a straight line (sanity check of the theorem on
square-free coils in paper/manuscript.tex; the proof there does not depend on it).

Coil:  |z|^2 = 1 + d(t);  arm A at angle t (0 <= t <= T), arm B at angle t + pi (0 <= t <= T + pi).
  theorem : d(t) = 100^(-2^t),       T = 4      -> no square according to the theorem
  control : d(t) = exp(-3 t) / 100,  T = 9.5    -> four strands with small squares are expected (see the paper)

Method.  Fix strands n1, n2, n4 and v1 = the point of strand n1 at angle a.  Every root s of "v4 = v1 + i (v2 - v1) lies on
strand n4", with v2 on strand n2 at angle a + s, gives three vertices of a square.  Follow the root nearest to a in a
geometric grid of s-values and record whether v3 lies above or below each strand n3: a change of side between consecutive
a means a square.  Corners and tip are not searched.  Finding nothing proves nothing; the control shows that squares are
found when they are there.
"""
import itertools
from concurrent.futures import ProcessPoolExecutor
from mpmath import mp, mpf, exp, log, sqrt, cos, sin, atan2, nstr


def make(kind):
    if kind == "theorem":
        c = log(mpf(100))
        return mpf(4), lambda t: exp(-c * mpf(2) ** t), 330, 3
    return mpf("9.5"), lambda t: exp(-3 * t) / 100, 45, 4


def run(job):
    kind, par, n1, n2, n4 = job
    mp.dps = make(kind)[2]
    T, d, _, m = make(kind)
    P = +mp.pi
    end = lambda n: T if (n + par) % 2 == 0 else T + P
    pt = lambda n, a: (lambda r: (r * cos(a), r * sin(a)))(sqrt(1 + d(a + n * P)))
    hits, checked, last = [], 0, {}
    N = 48
    for i in range(1, N):
        a = P * i / N * mpf("0.97")
        if any(a + n * P > end(n) for n in (n1, n2, n4)):
            break
        v1, top = pt(n1, a), max(d(a + n * P) for n in (n1, n2, n4))

        def fourth(s):
            v2 = pt(n2, a + s)
            w = (v2[0] - v1[0], v2[1] - v1[1])
            v4 = (v1[0] - w[1], v1[1] + w[0])
            v3 = (v4[0] + w[0], v4[1] + w[1])
            return v4, v3, sqrt(w[0] ** 2 + w[1] ** 2)

        above = lambda v, n: v[0] ** 2 + v[1] ** 2 - 1 - d(atan2(v[1], v[0]) + n * P)
        h = lambda s: above(fourth(s)[0], n4)
        for sgn in (1, -1):
            g = [sgn * top * mpf(2) ** j for j in range(-12, 4)]
            f = [h(s) for s in g]
            for j in range(len(g) - 1):
                if f[j] * f[j + 1] >= 0:
                    continue
                x0, x1, f0, f1 = g[j], g[j + 1], f[j], f[j + 1]
                for _ in range(200):                          # Illinois method
                    x = x1 - f1 * (x1 - x0) / (f1 - f0)
                    fx = h(x)
                    if fx * f1 < 0:
                        x0, f0 = x1, f1
                    else:
                        f0 = f0 / 2
                    x1, f1 = x, fx
                    if fx == 0 or abs(x1 - x0) < top * mpf(10) ** (20 - mp.dps) or abs(fx) < mpf(10) ** (8 - mp.dps):
                        break
                _, v3, side = fourth(x1)
                for n3 in range(m):
                    if a + n3 * P > end(n3) or n1 == n2 == n3 == n4:
                        continue
                    checked += 1
                    up, key = above(v3, n3) > 0, (sgn, n3)
                    if key in last and last[key][0] == i - 1 and last[key][1] != up and max(side / last[key][2], last[key][2] / side) < 100:
                        hits.append(((n1, n2, n3, n4), nstr(a, 4), nstr(side, 4)))
                    last[key] = (i, up, side)
    return checked, hits


if __name__ == "__main__":
    for kind in ("control", "theorem"):
        m = make(kind)[3]
        with ProcessPoolExecutor(4) as ex:
            R = list(ex.map(run, [(kind, p, *c) for p in (0, 1) for c in itertools.product(range(m), repeat=3)]))
        H = [h for r in R for h in r[1]]
        print(f"{kind}: {sum(r[0] for r in R)} square corners tested, {len(H)} crossings (= squares)", flush=True)
        for c, a, s in H[:8]:
            print(f"   strands {c}, angle ~{a}, side ~{s}")
