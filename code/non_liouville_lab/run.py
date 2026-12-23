"""Enumerate all inscribed squares of every stage exactly; compute side, Liouville action and distance to Sigma.

    python3 run.py [FAMILY ...]        (default: all; needs ../square_finder built in release mode)

Action of a square with counter-clockwise vertices v1..v4 and centre c, for a curve of enclosed area A:
    a = area(arc v1->v2, closed by v2->c->v1) + area(arc v3->v4, closed by v4->c->v3)   mod A.
Relabelling v1->v2->v3->v4->v1 changes a to -a mod A, so the invariant is |a| := dist(a, A Z)/A in [0, 1/2].
All areas are exact rationals.  Only the final ratios are converted to floats.
"""
import csv, json, math, os, subprocess, sys, time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
import numpy as np
import families as fam

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, "..", "square_finder", "target", "release", "square_finder")
DATA, WORK = os.path.join(HERE, "data"), os.path.join(HERE, "data", "work")
SMALL = 0.02                 # "small" square: side < SMALL * diam


def cr(a, b):
    return a[0] * b[1] - a[1] * b[0]


def action(P, pre, A2, sq):
    """(|a| in [0,1/2], vertices) for one square; pre = prefix sums of 2*area, A2 = 2*enclosed area > 0."""
    n = len(P)
    V, C = [], []
    for e, t in zip(sq["edges"], sq["t"]):
        t = F(t)
        a, b = P[e], P[(e + 1) % n]
        V.append((a[0] + t * (b[0] - a[0]), a[1] + t * (b[1] - a[1])))
        C.append(pre[e] + t * cr(a, b))
    c = ((V[0][0] + V[2][0]) / 2, (V[0][1] + V[2][1]) / 2)
    tot = F(0)
    for i, j in ((0, 1), (2, 3)):
        tot += C[j] - C[i] + cr(V[j], c) + cr(c, V[i])
    tot %= A2
    return min(tot, A2 - tot) / A2, V


def job(a):
    name, k = a
    t0 = time.time()
    f, tier, reg, _, _ = fam.FAMILIES[name]
    z, sigma = f(k)
    P, sc = fam.curves.to_int(z)
    A2 = sum(cr(p, q) for p, q in zip(P, P[1:] + P[:1]))
    if A2 < 0:
        P, A2 = P[::-1], -A2
    path = os.path.join(WORK, f"{name}_k{k}.txt")
    with open(path, "w") as fh:
        fh.writelines(f"{x} {y}\n" for x, y in P)
    ms = fam.MIN_SIDE.get(a, 0)
    lo = math.floor(ms * sc)                             # every family has 1 <= diam, so this is <= ms * diam
    r = json.loads(subprocess.run([BIN, path, "--json", "--top", "100000000", "--threads", "1", "--min-side", str(lo)],
                                  capture_output=True, text=True, check=True).stdout)
    assert len(r["squares"]) == r["num_squares"]
    pre = [0]
    for p, q in zip(P, P[1:]):
        pre.append(pre[-1] + cr(p, q))
    sig = [(s.real * sc, s.imag * sc) for s in map(complex, sigma)]
    D, Q = r["diam"], r["squares"]
    # Floating point only selects which squares to list; every listed value is recomputed exactly.
    E = np.array([s["edges"] for s in Q]).reshape(-1, 4)
    T = np.array([[int(u) / int(v) for u, v in ((x.split("/") + ["1"])[:2] for x in s["t"])] for s in Q]).reshape(-1, 4)
    fp, fpre = np.array([complex(*p) for p in P]), np.array([float(x) for x in pre])
    nx = np.roll(fp, -1)
    X = lambda u, v: (u.conj() * v).imag
    v = fp[E] + T * (nx[E] - fp[E])
    c = (v[:, 0] + v[:, 2]) / 2
    cum = fpre[E] + T * X(fp[E], nx[E])
    tot = sum(cum[:, j] - cum[:, i] + X(v[:, j], c) + X(c, v[:, i]) for i, j in ((0, 1), (2, 3))) % float(A2)
    act = np.minimum(tot, A2 - tot) / float(A2)
    side = np.array([s["side"] for s in Q]) / D

    def exact(i):
        a_, V = action(P, pre, A2, Q[i])
        assert abs(float(a_) - act[i]) < 1e-6
        fv = [(float(x), float(y)) for x, y in V]
        ds = [min(math.dist(p, q) for q in sig) / D for p in fv] if sig else [float("nan")] * 4
        return (Q[i]["side"] / D, float(a_), min(ds), max(ds), Q[i]["cyclic"])

    order = np.argsort(-side)
    small = np.nonzero(side < SMALL)[0]
    top = exact(order[0])
    acts = exact(small[np.argmax(act[small])]) if len(small) else None
    keep = set(order[:200].tolist()) | set(np.random.default_rng(1).permutation(len(Q))[:1500].tolist())
    keep |= set(small[np.argsort(-act[small])][:100].tolist())
    with open(os.path.join(DATA, f"scatter_{name}_k{k}.csv"), "w", newline="") as fh:
        w = csv.writer(fh)
        w.writerow("side_over_diam abs_action_over_area min_dist_sigma max_dist_sigma cyclic".split())
        w.writerows([[f"{x:.6g}" for x in row] for row in sorted(map(exact, keep), reverse=True)])
    return dict(family=name, tier=tier, limit_liouville_regular={True: "yes", False: "no", None: "not claimed"}[reg], k=k,
                min_side_over_diam=f"{lo / D:.4f}", n=len(P), simple=r["simple"], squares=r["num_squares"], type_I=r["num_cyclic_ccw"], degenerate_families=r["num_families"],
                s_max_over_diam=f"{r['s_max_over_diam']:.9f}", s_max2=r["s_max2"], action_of_largest=f"{top[1]:.6f}",
                largest_min_dist_sigma=f"{top[2]:.4f}", largest_max_dist_sigma=f"{top[3]:.4f}", small_squares=len(small),
                small_max_action=f"{acts[1]:.6f}" if acts else "", small_max_action_side=f"{acts[0]:.6f}" if acts else "",
                small_max_action_dist_sigma=f"{acts[3]:.4f}" if acts else "", area_over_diam2=f"{A2 / 2 / D ** 2:.6f}", seconds=f"{time.time() - t0:.1f}")


if __name__ == "__main__":
    os.makedirs(WORK, exist_ok=True)
    names = sys.argv[1:] or list(fam.FAMILIES)
    jobs = [(n, k) for n in names for k in range(fam.FAMILIES[n][3] + 1)]
    jobs.sort(key=lambda j: -j[1])                       # slow stages first
    with ProcessPoolExecutor(4) as ex:
        out = sorted(ex.map(job, jobs), key=lambda d: (names.index(d["family"]), d["k"]))
    dest = os.path.join(DATA, "stages.csv" if not sys.argv[1:] else "work/partial.csv")
    with open(dest, "w", newline="") as fh:
        w = csv.DictWriter(fh, out[0].keys())
        w.writeheader()
        w.writerows(out)
    for d in out:
        print(*[d[x] for x in "family k n simple squares degenerate_families s_max_over_diam action_of_largest largest_min_dist_sigma small_squares small_max_action small_max_action_side small_max_action_dist_sigma seconds".split()])
