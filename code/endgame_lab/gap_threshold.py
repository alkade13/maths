"""Gap-Extremum Lemma: "curvature x gap small" is not enough, the extremum needs a margin (Theorem 17.11).

Inner strand y = k x^2/2 + q x^3/6 (curvature k + q x near 0), outer strand at distance G = 1 - m s^2 along the normals
(s = x-coordinate of the foot): the gap has a strict maximum at 0, and k * gap is small.
We compute the excess E(x) of the last vertex of the "square" that has two adjacent vertices on the inner strand (the
first one at x) and a third one on the outer strand; a square exists in the window iff E changes sign.
Output: the smallest m (bisection) for which there is a square with |x| <= 5.  It is proportional to k q, not 0.
50-digit floating point; the exact counterexample for the vertical gap is a Lean theorem (`margin_needed`).
Control: q = 0 (symmetric strands) and k = 0 with q = 0 have a square for every m > 0."""
import csv, os
from concurrent.futures import ProcessPoolExecutor
from mpmath import mp, mpf, sqrt
from common import HERE
mp.dps = 50


def excess(x, k, q, m):
    f = lambda t: k * t * t / 2 + q * t**3 / 6
    df = lambda t: k * t + q * t * t / 2

    def h(P, s):                                       # height over the inner strand minus G, s = start for the foot point
        for _ in range(200):
            d = df(s); st = ((P[0] - s) + (P[1] - f(s)) * d) / (1 + d * d)
            s += st
            if abs(st) < mpf(10) ** -45: break
        d = df(s); n = sqrt(1 + d * d)
        return (-(P[0] - s) * d + (P[1] - f(s))) / n - (1 - m * s * s)
    a, b = mpf('.5'), mpf('1.5')
    F = lambda w: h((x - (f(x + w) - f(x)), f(x) + w), x)
    fa, fb = F(a), F(b)
    for _ in range(60):                                # secant
        c = b - fb * (b - a) / (fb - fa)
        a, fa, b = b, fb, c
        fb = F(b)
        if abs(fb) < mpf(10) ** -42 or fb == fa: break
    return h((x + b - (f(x + b) - f(x)), f(x + b) + b), x + b)


def has_square(k, q, m, L=5):
    e = [excess(mpf(i) / 2, k, q, m) for i in range(-2 * L, 2 * L + 1)]
    return any(u * v < 0 for u, v in zip(e, e[1:]))


def job(kq):
    k, q = mpf(kq[0]), mpf(kq[1])
    if has_square(k, q, mpf(10) ** -14): return kq, 0.0
    lo, hi = mpf(10) ** -14, mpf(1) / 100
    if not has_square(k, q, hi): return kq, float("nan")
    for _ in range(16):
        mid = sqrt(lo * hi)
        lo, hi = (lo, mid) if has_square(k, q, mid) else (mid, hi)
    return kq, float(hi)


if __name__ == "__main__":
    J = [("0.01", "2e-4"), ("0.01", "1e-4"), ("0.005", "5e-5"), ("0.005", "2.5e-5"), ("0.002", "8e-6"), ("0.002", "4e-6"), ("0.05", "0"), ("0", "0")]
    with ProcessPoolExecutor(4) as ex: R = list(ex.map(job, J))
    with open(os.path.join(HERE, "data", "gap_threshold.csv"), "w", newline="") as fh:
        w = csv.writer(fh); w.writerow(["kappa_g", "kappa_prime_g2", "smallest_m_with_square", "ratio_to_kappa_kappa_prime"])
        for (k, q), m in R:
            r = m / (float(k) * float(q)) if float(k) * float(q) else 0
            w.writerow([k, q, f"{m:.3e}", f"{r:.5f}"]); print(f"kappa*g {k:5s} kappa'*g^2 {q:7s} smallest m {m:.3e}   m/(kappa kappa') = {r:.4f}")
    rs = [m / (float(k) * float(q)) for (k, q), m in R if float(k) * float(q)]
    print("PASS" if min(rs) > 0 and max(rs) < 2 * min(rs) else "FAIL", f" a margin is needed: m* / (kappa kappa') in [{min(rs):.4f}, {max(rs):.4f}]")
    print("PASS" if all(m == 0 for (k, q), m in R if q == "0") else "FAIL", " control: symmetric strands have a square for every m")
