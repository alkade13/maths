"""Classical test cases with known answers; writes data/validation.csv and fails loudly on a mismatch.
Side lengths are compared with closed formulas; integer rounding of the vertices is the only error."""
import csv, math, os
from run_lab import finder, DATA

R = 2 ** 25
rnd = lambda P: [(round(x * R), round(y * R)) for x, y in P]
ngon = lambda n, a=1.0, b=1.0, ph=0.0: rnd([(a * math.cos(2 * math.pi * (k + ph) / n), b * math.sin(2 * math.pi * (k + ph) / n)) for k in range(n)])
tri = lambda base, h, apex: rnd([(0, 0), (base, 0), (apex * base, h)])
on_side = lambda a, h: a * h / (a + h)              # square with one side on a triangle edge a, height h


def tri_sides(base, h, apex):
    P = [(0, 0), (base, 0), (apex * base, h)]
    d = [math.dist(P[i], P[(i + 1) % 3]) for i in range(3)]
    return [on_side(x, base * h / x) for x in d]


# exactly symmetric integer octagon: every boundary point starts a square, so families must be reported
octagon = [(3, 1), (1, 3), (-1, 3), (-3, 1), (-3, -1), (-1, -3), (1, -3), (3, -1)]
octagon = [(x * 10 ** 6, y * 10 ** 6) for x, y in octagon]
CASES = [
    # name, polygon, expected largest side, relative tolerance, expected (isolated squares, any family)
    ("unit circle, 401-gon", ngon(401), math.sqrt(2) * R, 1e-4, (None, False)),
    ("octagon with exact 4-fold symmetry", octagon, math.sqrt(20) * 1e6, 1e-12, (None, True)),
    ("ellipse 1 : 0.6, 400-gon", ngon(400, 1, .6, .3), 2 * .6 / math.hypot(1, .6) * R, 1e-4, (1, False)),
    ("ellipse 1 : 0.02, 400-gon", ngon(400, 1, .02, .3), 2 * .02 / math.hypot(1, .02) * R, 1e-3, (1, False)),
    ("acute triangle", tri(1, .9, .4), max(tri_sides(1, .9, .4)) * R, 1e-7, (3, False)),
    ("obtuse triangle", tri(1, .3, .3), on_side(1, .3) * R, 1e-7, (1, False)),
    ("near-degenerate triangle, height 1e-3", tri(1, 1e-3, .37), on_side(1, 1e-3) * R, 1e-4, (1, False)),
    ("near-degenerate quadrilateral, height 1e-4", rnd([(0, 0), (1, 0), (.7, 1e-4), (.2, 1e-4)]), 1e-4 * R, 1e-2, (None, True)),
]

if __name__ == "__main__":
    bad = 0
    with open(os.path.join(DATA, "validation.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow("case n isolated_squares degenerate_families s_max expected rel_error ok".split())
        for name, P, want, tol, (cnt, fam) in CASES:
            r = finder(P, "validate", "--top", 3)
            got = r["s_max_over_diam"] * r["diam"]
            err = abs(got / want - 1)
            ok = r["simple"] and err <= tol and (cnt is None or r["num_squares"] == cnt) and (r["num_families"] > 0) == fam
            bad += not ok
            row = [name, len(P), r["num_squares"], r["num_families"], f"{got:.3f}", f"{want:.3f}", f"{err:.1e}", ok]
            w.writerow(row)
            print(*row, sep=" | ")
    raise SystemExit(bad)
