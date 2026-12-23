"""Fermat-type coils cannot be linked by exact squares (Theorem 18.5 and Corollary 18.6).

In the discs about the vertices x_k of a square sit double coils of Fermat type: v = x_k (1 + r sqrt(R) e^{i phi}) with
R = 1 - beta (phi - alpha_k)/pi mod beta (two arms, normalised area beta pi per half turn), ended by a radial cap.
For random phases alpha_k and random depths h_k we look for a square with one vertex on the cap of the shallowest coil and the
others on arms of the three deeper coils, and certify it (Krawczyk).  The shapes are the square of the chain in chain.py and
squares of the 248 orbit arrangement of Round 5 (Proposition 17.14).
Control: if the three other coils end above the cap, or the larger disc next to it is 40 per cent too big (only strands within 12
gaps of the depth of the cap are tried), nothing is found."""
import math, os, random, sys
from concurrent.futures import ProcessPoolExecutor
from mpmath import mp, iv, mpf
from cert import certify
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "endgame_lab"))
mp.dps = 30; iv.dps = 30
r = 1 / 40


def arm(x, al, be, sign, rad):
    def f(c, t):
        X, Y = c.mpf(x[0]), c.mpf(x[1]); R = 1 - c.mpf(be) * (t - c.mpf(al)) / c.pi; s = c.sqrt(R); ds = -c.mpf(be) / c.pi / (2 * s)
        C, S = sign * c.cos(t), sign * c.sin(t); q = c.mpf(rad)
        e, d = (s * C, s * S), (ds * C - s * S, ds * S + s * C)
        return (X + q * (X * e[0] - Y * e[1]), Y + q * (X * e[1] + Y * e[0])), (q * (X * d[0] - Y * d[1]), q * (X * d[1] + Y * d[0]))
    return f


def cap(x, ph, rad):                                      # parameter R
    def f(c, R):
        X, Y = c.mpf(x[0]), c.mpf(x[1]); s = c.sqrt(R); q = c.mpf(rad); C, S = c.cos(c.mpf(ph)), c.sin(c.mpf(ph)); a, b = X * C - Y * S, X * S + Y * C
        return (X + q * s * a, Y + q * s * b), (q * a / (2 * s), q * b / (2 * s))
    return f


def find(x, al, turns, be, m, rad=(r,) * 4, tries=400):
    """x: vertices; coil k has angles alpha_k <= phi <= alpha_k + turns_k on arm +, and pi more on arm -.  m: coil with the cap."""
    W = [(a * a + b * b) * (q / r) ** 2 for (a, b), q in zip(x, rad)]
    ph = al[m] + turns[m]; hi = 1 - be * turns[m] / math.pi; lo = hi - be
    o, j, k = (m + 2) % 4, (m + 1) % 4, (m + 3) % 4

    def strands(i):                                       # points of coil i at the angle ph, near the depth of the cap
        out = []
        for s, a in ((1, ph), (-1, ph - math.pi)):
            n = math.floor((al[i] + turns[i] - a + (math.pi if s < 0 else 0)) / (2 * math.pi))
            for q in range(n, n - 60, -1):
                t = a + 2 * math.pi * q; R = 1 - be * (t - al[i]) / math.pi
                if t >= al[i] and abs(R - hi) < 12 * be: out.append((R, t, s))
        return out
    c = [(abs((W[j] * a[0] + W[k] * b[0] - W[o] * d[0]) / W[m] - (hi + lo) / 2), a, b, d) for a in strands(j) for b in strands(k) for d in strands(o)]
    c = sorted((q for q in c if q[0] < .62 * be), key=lambda q: q[0] + 1e-3 * (abs(q[1][0] - hi) + abs(q[2][0] - hi) + abs(q[3][0] - hi)))
    for _q, a, b, d in c[:tries]:
        u, pc = [0] * 4, [None] * 4
        for i, st in ((j, a), (k, b), (o, d)): u[i], pc[i] = st[1], arm(x[i], al[i], be, st[2], rad[i])
        u[m] = (W[j] * a[0] + W[k] * b[0] - W[o] * d[0]) / W[m]; pc[m] = cap(x[m], ph, rad[m])
        z = certify(pc, u, [1e-12] * 4, cap=.3)
        if z is None or not lo < z[m] < hi: continue
        if all(al[i] < z[i] < al[i] + turns[i] + (math.pi if st[2] < 0 else 0) for i, st in ((j, a), (k, b), (o, d))): return True
    return False


def job(a):
    x, seed, be, mode = a
    rng = random.Random(seed); al = [rng.uniform(0, 2 * math.pi) for _ in range(4)]
    m = rng.randrange(4); base = .4 / be * math.pi; turns = [base + 25 + rng.uniform(0, 40) for _ in range(4)]; turns[m] = base
    rad = [r] * 4
    if mode == "shallow": turns = [base - 40 - rng.uniform(0, 40) for _ in range(4)]; turns[m] = base
    if mode == "detuned": rad[max(((m + 1) % 4, (m + 3) % 4), key=lambda k: math.hypot(*x[k]))] *= 1.4
    return find(x, al, turns, be, m, rad), m


def shapes():
    out = [("chain", [(1, 0), (2 / 3, 1 / 3), (1 / 3, 0), (2 / 3, -1 / 3)])]
    from resonance import ladder, value
    S, gen = ladder(64); h = math.sqrt(.5)
    pos = lambda p: (p[0] + h * (p[1] - p[3]), p[2] + h * (p[1] + p[3]))
    for x in sorted(S)[::12]:
        a, o, b = gen[x]; sq = [pos(p) for p in (x, a, o, b)]; s = max(math.hypot(*p) for p in sq)
        out.append(("ladder", [(p[0] / s, p[1] / s) for p in sq]))
    return out


def main():
    ok = True; be = 1 / 400; sh = shapes(); n = 12
    with ProcessPoolExecutor(4) as ex:
        for name in ("chain", "ladder"):
            xs = [x for q, x in sh if q == name]
            for mode in ("deep", "shallow", "detuned"):
                jobs = [(x, 1000 * i + k, be, mode) for i, x in enumerate(xs) for k in range((120 if name == "chain" else n) if mode == "deep" else (40 if name == "chain" else 2))]
                res = list(ex.map(job, jobs, chunksize=4)); hit = sum(q[0] for q in res)
                good = hit == len(res) if mode == "deep" else hit == 0
                miss = {} if mode != "deep" else {m: sum(1 for q in res if q[1] == m and not q[0]) for m in range(4)}
                ok &= good
                print(("PASS  " if good else "FAIL  ") + f"{name}, {len(xs)} shapes, {mode}: certified square on the cap in {hit} of {len(res)} random cases", miss if not good and mode == "deep" else "", flush=True)
    print("PASS" if ok else "FAIL"); sys.exit(not ok)


if __name__ == "__main__": main()
