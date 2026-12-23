"""Coils and square sinks inserted into a polygon that pinches its squares (Round 1: largest square 0.184 * radius of an enclosed
disc = 0.0235 diam, 13 squares).  Every enumeration is exact (../square_finder).

Part A, r -> 0.  At points x0 of the polygon (v0..v3: on the edges that carry the largest square, near its vertices) the segment of length 2R about x0 is replaced by a germ resolved down to radius r = R q
and closed by a chord: "sink" (index W = 1), "sink-" (its mirror image, W = -1), "symmetric" (W = 0), "fermat" (N turns) and
"flat" (a polygonal coil that winds onto a circle, the
shape of the square-free coil of Theorem 9.2, whose double exponential distances cannot be resolved by integer polygons).  Recorded: s_max/diam and s_max/inradius, the numbers of squares
of type I inside and outside B(x0, sqrt(r R)), their parities, and how many of them have action >= 0.05 area (|a| in [0, 1/2]).
Part B.  Simulated annealing of s_max, with the unit disc about 0 enclosed, over the vertices of the polygon and position, size and direction of ONE macroscopic
germ (sink, its mirror image, symmetric germ, or none as a control), same time and same start for all.

    python3 pinch_sink.py [seconds]        -> data/pinch_sink.csv, data/pinch_anneal.json
"""
import cmath, csv, json, math, os, random, subprocess, sys, time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from local_index import BIN, WORK, HERE, TYPE
sys.path.insert(0, os.path.join(HERE, "..", "non_liouville_lab"))
from run import action, cr

SRC, UNIT = os.path.join(HERE, "..", "curve_lab", "data", "pinch", "best_11.txt"), 2.2e6
MU, OM = (15 + 5j) / 17, (-4 + 3j) / 5


def base(): return [complex(*map(float, l.split()[:2])) / 1e6 for l in open(SRC) if l.strip() and l[0] != "#"]


def germ(kind, K):
    """Chain from near -1 to near 1 (unit radius, line = real axis) and the inner radius."""
    if kind in ("sink", "sink-", "symmetric"):
        om = -1 if kind == "symmetric" else OM
        c = [-MU ** k for k in range(K)] + [-om * MU ** k for k in range(K - 1, -1, -1)]
        return ([z.conjugate() for z in c] if kind == "sink-" else c), abs(MU) ** (K - 1)
    per = 24
    if kind == "fermat": m, m2, rad = K * per, K * per, lambda t: math.sqrt(1 - .97 * t / (2 * math.pi * K))
    else: m, m2, rad = K * per, K * per + per // 2, lambda t: math.sqrt(1 + .01 ** (2 ** min(t, 9.)) + 2e-2 * (1 - t / (2 * math.pi * K + 4)))
    A = [rad(2 * math.pi * k / per) * cmath.exp(1j * (math.pi + 2 * math.pi * k / per)) for k in range(m + 1)]
    B = [rad(2 * math.pi * k / per) * cmath.exp(2j * math.pi * k / per) for k in range(m2 + 1)]
    return A + B[::-1], min(abs(A[-1]), abs(B[-1]))


def seg_dist(p, a, b):
    t = max(0, min(1, ((p - a) * (b - a).conjugate()).real / abs(b - a) ** 2)); return abs(p - a - t * (b - a))


def encloses(z):
    n = len(z); w = sum(cmath.phase(z[(i + 1) % n] / z[i]) for i in range(n))
    return min(seg_dist(0, z[i], z[(i + 1) % n]) for i in range(n)) if abs(w) > 1 else 0.0


def run(P, tag):
    path = os.path.join(WORK, tag + ".txt"); open(path, "w").writelines("%d %d\n" % p for p in P)
    p = subprocess.run([BIN, path, "--json", "--top", "1000000", "--threads", "1"], capture_output=True, text=True)
    return json.loads(p.stdout) if p.returncode == 0 and p.stdout else None


def to_int(z): return [(round(w.real * UNIT), round(w.imag * UNIT)) for w in z]


def site_R(z, e, c):
    n = len(z); return .45 * min([abs(c - z[e]), abs(c - z[(e + 1) % n])] + [seg_dist(c, z[i], z[(i + 1) % n]) for i in range(n) if i != e])


def job(a):
    site, e, t, kind, K = a
    z = base(); n = len(z); c = z[e] + t * (z[(e + 1) % n] - z[e]); R = site_R(z, e, c); u = (z[(e + 1) % n] - z[e]); u /= abs(u)
    ch, q = germ(kind, K) if kind != "none" else ([], 1)
    s = R * u / (1 if kind in ("sink", "sink-", "symmetric") else 1.01)
    z = z[:e + 1] + [c + s * w for w in ch] + z[e + 1:]
    P = to_int(z); A2 = sum(cr(p, w) for p, w in zip(P, P[1:] + P[:1]))
    if A2 < 0: P, A2 = P[::-1], -A2
    r = run(P, "pinch_%s_%s_%d" % (site, kind, K)); assert r and r["simple"] and r["num_families"] == 0 and len(set(P)) == len(P), a
    pre = [0]
    for p, w in zip(P, P[1:] + P[:1]): pre.append(pre[-1] + cr(p, w))
    cut, row = R * math.sqrt(q), dict(inI=0, inI_a=0, in_all=0, outI=0, outI_a=0, out_all=0)
    for sq in r["squares"]:
        act, V = action(P, pre, A2, sq)
        far = max(abs(complex(float(v[0]), float(v[1])) / UNIT - c) for v in V)
        k = "in" if far < cut else "out"; I = sq["cyclic"] > 0
        row[k + "_all"] += 1; row[k + "I"] += I; row[k + "I_a"] += I and act >= F(1, 20)
    s = float(F(r["s_max2"])) ** .5
    return dict(site=site, germ=kind, K=K, R="%.4f" % R, r="%.1e" % (R * q), vertices=len(P), s_max_over_diam="%.6f" % (s / r["diam"]),
                s_max_over_inradius="%.5f" % (s / UNIT / encloses(z)), **row)


# ---------------------------------------------------------------- Part B
START = [(26, .8), (11, .2)]      # next to two vertices of the largest square; the germ starts small and may grow


def anneal(a):
    kind, seed, secs = a
    rnd = random.Random(seed); z = base(); ch, _ = germ(kind, 14) if kind != "none" else ([], 1)
    e, t = START[seed % 2]; u = z[e + 1] - z[e]; c = z[e] + t * u; s = .9 * site_R(z, e, c) * u / abs(u)

    def score(z, c, s):
        w = z[:e + 1] + [c + s * x for x in ch] + z[e + 1:]
        if encloses(w) < 1 or max(max(abs(x.real), abs(x.imag)) for x in w) * UNIT > 1.9e7: return None
        r = run(to_int(w), "anneal_%s_%d" % (kind, seed))
        if not r or not r["simple"] or r["num_families"]: return None
        return float(F(r["s_max2"])) ** .5 / UNIT
    z = [x * 1.00001 for x in z]
    cur = best = score(z, c, s); assert cur, kind
    state, t0, n, start = (z, c, s), time.time(), 0, cur
    while time.time() - t0 < secs:
        x = (time.time() - t0) / secs; T = .002 * (1 - x) + 1e-5; sig = 10 ** rnd.uniform(-4, -1.3)
        z2, c2, s2 = list(z), c, s
        g = lambda: complex(rnd.gauss(0, sig), rnd.gauss(0, sig))
        if ch and rnd.random() < .3: c2 += g(); s2 *= cmath.exp(g() * 10)
        else:
            for _ in range(rnd.choice((1, 1, 2, 4))): z2[rnd.randrange(len(z))] += g()
        v = score(z2, c2, s2); n += 1
        if v is not None and (v < cur or rnd.random() < math.exp((cur - v) / T)):
            z, c, s, cur = z2, c2, s2, v
            if v < best: best, state = v, (z, c, s)
    z, c, s = state; w = z[:e + 1] + [c + s * x for x in ch] + z[e + 1:]
    return dict(germ=kind, seed=seed, start=round(start, 5), best=round(best, 5), best_over_inradius=round(best / encloses(w), 5), steps=n, germ_radius=round(abs(s), 4) if ch else None,
                polygon=[list(p) for p in to_int(w)], unit=UNIT)


if __name__ == "__main__":
    secs = float(sys.argv[1]) if len(sys.argv) > 1 else 40
    os.makedirs(WORK, exist_ok=True); z = base()
    top = max(run(to_int(z), "pinch_base")["squares"], key=lambda q: q["side"])
    sites = [("v%d" % i, e, min(.8, max(.2, float(F(t))))) for i, (e, t) in enumerate(zip(top["edges"], top["t"]))] + [("e%d" % e, e, .5) for e in (25, 7, 10)]
    J = [("base", 25, .5, "none", 0)] + [s + (k, K) for s in sites for k, Ks in
         (("sink", (12, 24, 48)), ("sink-", (12, 48)), ("symmetric", (12, 48)), ("fermat", (1, 3)), ("flat", (1, 2))) for K in Ks]
    if secs > 0:
        with ProcessPoolExecutor(4) as ex: rows = list(ex.map(job, J, chunksize=1))
        with open(os.path.join(HERE, "data", "pinch_sink.csv"), "w", newline="") as fh:
            w = csv.DictWriter(fh, rows[0]); w.writeheader(); w.writerows(rows)
        for r in rows: print(*r.values())
        with ProcessPoolExecutor(4) as ex: B = list(ex.map(anneal, [(k, sd, secs) for sd in (1, 2, 3) for k in ("none", "sink", "sink-", "symmetric")], chunksize=1))
        for b in B: print({k: v for k, v in b.items() if k != "polygon"})
        json.dump(B, open(os.path.join(HERE, "data", "pinch_anneal.json"), "w"))
