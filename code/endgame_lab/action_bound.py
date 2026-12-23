"""Falsification test of the action bound (Theorem 17.1).

For an area-preserving map phi and C = phi(unit circle) the theorem gives an inscribed square whose action is at least
    eps(phi) = pi/2 * min { |phi(m+d) - phi(m-d)|^2/4 + 2|m|^2 : |m|^2 + |d|^2 = 1 }.
For random compositions of shears we list ALL squares of a fine polygon on C exactly (Rust finder), take the largest
action, and compare.  eps(phi) is a grid minimum followed by local descent, so it is computed from above; the test is
one-sided in the honest direction (a too large eps could only produce false alarms).

Controls: linear maps diag(a, 1/a), one square, known action; a deliberately wrong bound (factor 3) must be violated.
Second table: the natural guess  pi/8 w^2  with the sweep-out width w is NOT a lower bound."""
import math, random
import numpy as np
from common import *


def shear_map(rng, k, amp):
    """Composition of k shears (x,y) -> (x, y + f(x)) in random directions, f a short sine sum."""
    parts = [(rng.uniform(0, math.pi), [(rng.gauss(0, amp), rng.uniform(.6, 2.6), rng.uniform(0, 6.3)) for _ in range(2)]) for _ in range(k)]

    def phi(x, y):
        for al, f in parts:
            c, s = math.cos(al), math.sin(al)
            u, v = c * x + s * y, -s * x + c * y
            v = v + sum(a * np.sin(w * u + p) for a, w, p in f)
            x, y = c * u - s * v, s * u + c * v
        return x, y
    return phi


def eps(phi, n=72):
    """pi/2 min over the sphere, by grid and refinement."""
    def val(b, p, q):
        mx, my, dx, dy = np.sin(b) * np.cos(p), np.sin(b) * np.sin(p), np.cos(b) * np.cos(q), np.cos(b) * np.sin(q)
        x1, y1 = phi(mx + dx, my + dy); x2, y2 = phi(mx - dx, my - dy)
        return ((x1 - x2) ** 2 + (y1 - y2) ** 2) / 4 + 2 * np.sin(b) ** 2
    b = np.linspace(0, math.pi / 2, n // 2); p = np.linspace(0, 2 * math.pi, n, endpoint=False); q = np.linspace(0, math.pi, n // 2, endpoint=False)
    V = val(*np.meshgrid(b, p, q, indexing="ij"))
    best = V.min()
    for i in np.argsort(V, axis=None)[:5]:
        i = np.unravel_index(i, V.shape)
        c, r = np.array([b[i[0]], p[i[1]], q[i[2]]]), 2 * math.pi / n
        for _ in range(25):
            g = np.linspace(-r, r, 7)
            B, P, Q = np.meshgrid(c[0] + g, c[1] + g, c[2] + g, indexing="ij")
            W = val(B, P, Q); j = np.unravel_index(W.argmin(), W.shape)
            c = np.array([B[j], P[j], Q[j]]); r *= .6; best = min(best, W.min())
    return math.pi / 2 * float(best)


def curve(phi, n):
    t = (np.arange(n) + .137) * 2 * math.pi / n
    x, y = phi(np.cos(t), np.sin(t))
    return list(zip(x.tolist(), y.tolist()))


def main():
    rng = random.Random(7)
    maps = [(f"diag({a}, 1/{a})", (lambda a: lambda x, y: (a * x, y / a))(a)) for a in (1.02, 1.5, 2.5)]
    maps += [(f"shears {k}x{amp} #{j}", shear_map(rng, k, amp)) for k, amp in ((2, .3), (3, .4), (4, .4), (5, .5)) for j in range(14)]
    rows = []
    for name, phi in maps:
        p = curve(phi, 121)
        P, r = squares(p)
        if not r["simple"]:
            continue
        A = abs(area2(P)) / 2e12
        m = max((float(action(P, s)) for s in r["squares"]), default=0) * math.pi
        w = width(p, 2)
        rows.append((name, len(r["squares"]), A / math.pi, m, eps(phi), math.pi / 8 * w * w))
    with open(os.path.join(HERE, "data", "action_bound.csv"), "w") as f:
        f.write("map,squares,area_over_pi,max_action,eps_phi,pi_w2_over_8\n")
        for r in rows: f.write(",".join([r[0].replace(", ", " ")] + [f"{x:.6f}" if isinstance(x, float) else str(x) for x in r[1:]]) + "\n")
    for r in rows[:3]: print("control %-16s squares %d  max action %.4f  eps(phi) %.4f  pi w^2/8 %.4f" % (r[0], r[1], r[3], r[4], r[5]))
    q = sorted(r[3] / r[4] for r in rows)
    tol = .01  # polygon with 121 vertices instead of the curve
    a = q[0] >= 1 - tol
    b = q[0] < 3
    print(f"{len(rows)} curves: max action / eps(phi) ranges over [{q[0]:.3f}, {q[-1]:.1f}], median {q[len(q)//2]:.2f}")
    print("PASS" if a else "FAIL", " the action bound holds on every curve")
    print("PASS" if b else "FAIL", " control: three times the bound is violated")
    g = sorted((r[3] / r[5], r[0]) for r in rows)
    print(f"guess pi w^2/8: smallest ratio {g[0][0]:.3f} ({g[0][1]})", "-> not a lower bound" if g[0][0] < .97 else "")


if __name__ == "__main__":
    main()
