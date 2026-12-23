"""Adversarial test: start from the best pinching polygon (largest square 0.0235 diam) and repeatedly put S-spirals
(limit: not Liouville regular) on the four vertices of the currently largest square.  Exact enumeration at every step."""
import csv, json, os, subprocess, sys
from fractions import Fraction as F
import families as fam
from run import BIN, DATA, WORK

SRC = os.path.join(DATA, "..", "..", "curve_lab", "data", "pinch", "best_11.txt")
ROUNDS, TURNS = 3, 3


def seg_dist(p, a, b):
    t = max(0, min(1, ((p - a) * (b - a).conjugate()).real / abs(b - a) ** 2))
    return abs(p - a - t * (b - a))


def solve(z, tag):
    P, sc = fam.curves.to_int(z, half=1.02 * max(max(abs(w.real), abs(w.imag)) for w in z))
    path = os.path.join(WORK, f"{tag}.txt")
    open(path, "w").writelines(f"{x} {y}\n" for x, y in P)
    r = json.loads(subprocess.run([BIN, path, "--json", "--top", "1"], capture_output=True, text=True, check=True).stdout)
    assert r["simple"] and len(P) == len(z)
    return r


def insert(z, e, t, scale):
    n = len(z)
    a, b = z[e], z[(e + 1) % n]
    c = a + t * (b - a)
    R = scale * min([abs(c - a), abs(c - b)] + [seg_dist(c, z[i], z[(i + 1) % n]) for i in range(n) if i != e])
    return z[:e + 1] + fam.s_spiral(c, (b - a) / abs(b - a), R, TURNS) + z[e + 1:]


if __name__ == "__main__":
    os.makedirs(WORK, exist_ok=True)
    z = [complex(*map(float, l.split()[:2])) for l in open(SRC) if l.strip() and l[0] != "#"]
    rows = []
    for k in range(ROUNDS + 1):
        r = solve(z, f"pinch_spiral_{k}")
        rows.append((k, len(z), r["num_squares"], f"{r['s_max_over_diam']:.6f}"))
        print(*rows[-1], flush=True)
        if k == ROUNDS:
            break
        s = r["squares"][0]
        # insert on the largest edge index first, so that smaller indices stay valid
        for e, t in sorted(zip(s["edges"], (float(F(x)) for x in s["t"])), reverse=True):
            z = insert(z, e, t, 0.45)
    with open(os.path.join(DATA, "pinch_spirals.csv"), "w", newline="") as fh:
        w = csv.writer(fh)
        w.writerow("round vertices squares s_max_over_diam".split())
        w.writerows(rows)
