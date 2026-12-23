"""Which limit shapes and packings force squares?  (Theorems 17.9 and 17.11, Corollary 17.10, Remark 17.12)

A coil: two arms wind onto a limit curve G (polar radius rho(a)), radial offset of arm A at angle a is n(a), of arm B at
angle a + pi also n(a), n decreasing; they are joined at the tip.  The turns fill a thin strip around G.
For each shape we list all squares of a fine polygon exactly, move them to the smooth coil by Newton's method, and
count the distinct ones (vertices on both arms and the tip; the closing path is ignored).
 round           rho = 1
 fourfold        rho = 1 + e cos 4a                      every point of G is a vertex of an inscribed square
 ellipse, egg    no fourfold symmetry                    only isolated points of G are vertices
 oscillating     round, but the gap is not monotone
Expected: many large squares on the last three (vertex sweep, gap extremum).  For the first two these theorems say nothing;
the experiment finds no large squares there.  The arms shrink exponentially here, so tiny squares between three strands can occur; the doubly exponential
arms of Theorem 9.2 have none.
The table also gives the signed area that the coil sweeps out: it grows linearly in the number of turns, so the
supremum A_sf(r) of the area of square-free arcs in a disc is infinite.
"None" means: none found (exact for the polygon, floating point for the passage to the smooth coil)."""
import cmath, csv, math, os
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from common import *

SHAPES = {
    "round": lambda a: 1.0,
    "fourfold": lambda a: 1 + .03 * math.cos(4 * a),
    "ellipse": lambda a: 1 / math.sqrt(math.cos(a) ** 2 + (math.sin(a) / .8) ** 2),
    "egg": lambda a: 1 + .04 * math.cos(3 * a) + .05 * math.cos(2 * a + 1),
    "oscillating": lambda a: 1.0,
}


def make(shape, T, q):
    """radius functions of the arms; q = factor by which the offset shrinks per half turn."""
    rho = SHAPES[shape]
    n = lambda a: .03 * q ** (a / math.pi)
    if shape == "oscillating":
        n = lambda a: .03 * q ** (a / math.pi) * (1 + .25 * math.sin(.45 * a))
    # offsets proportional to 1/|velocity| along the square family: here |G'| is nearly constant
    A = lambda a: (rho(a) + n(a)) * cmath.exp(1j * a)
    B = lambda a: (rho(a + math.pi) + n(a)) * cmath.exp(1j * (a + math.pi))
    return A, B


def job(x):
    shape, turns, q, per = x
    T = 2 * math.pi * turns
    A, B = make(shape, T, q)
    m = int(turns * per)
    za = [A(T * k / m) for k in range(m + 1)]
    m2 = m + per // 2
    T2 = T + math.pi
    zb = [B(T2 * k / m2) for k in range(m2, -1, -1)]
    R = 1.6
    th0 = cmath.phase(zb[-1]) % (2 * math.pi)
    out = [1.2 * cmath.exp(1j * math.pi)] + [R * cmath.exp(1j * (math.pi + math.pi * k / 24)) for k in range(25)] + [1.2 * cmath.exp(0j)]
    pts = za + zb + out
    P, r = squares([(z.real, z.imag) for z in pts], scale=10 ** 6)
    if not r["simple"]: return None
    N = len(za) + len(zb)
    dA = lambda f, u, h=1e-6: (f(u + h) - f(u - h)) / (2 * h)
    found, poly, tip = {}, 0, set()
    for s in r["squares"]:
        if max(s["edges"]) >= N - 1: continue
        poly += 1
        fs, u = [], []
        for e, t in zip(s["edges"], s["t"]):
            p = e + float(F(t))
            if p <= m: fs.append(A); u.append(T * p / m)
            elif p < m + 1: break                         # tip segment
            else: fs.append(B); u.append(T2 * (1 - (p - m - 1) / m2))
        if len(u) < 4:
            tip.add(tuple(s["edges"])); continue
        u = np.array(u); good = False
        for _ in range(40):
            v = [f(x) for f, x in zip(fs, u)]; d = [dA(f, x) for f, x in zip(fs, u)]
            G = [v[3] - v[0] - 1j * (v[1] - v[0]), v[2] - v[1] - v[3] + v[0]]
            J = np.array([[(-1 + 1j) * d[0], -1j * d[1], 0, d[3]], [d[0], -d[1], d[2], -d[3]]])
            M, b = np.vstack([J.real, J.imag]), np.array([z.real for z in G] + [z.imag for z in G])
            try: st = np.linalg.solve(M, b)
            except np.linalg.LinAlgError: break
            u = u - np.clip(st, -.1, .1)
            if abs(st).max() < 1e-11: good = True; break
        lim = [T if f is A else T2 for f in fs]
        if good and all(-1e-9 <= x <= l + 1e-9 for x, l in zip(u, lim)) and abs(v[1] - v[0]) > 1e-4:
            found[tuple(sorted((round(w.real, 6), round(w.imag, 6)) for w in v))] = abs(v[1] - v[0])
    area = sum(cross(P[k], P[k + 1]) for k in range(m)) / 2e12
    return shape, turns, q, poly, len(found), len(tip), area, max(found.values(), default=0), sum(v > .1 for v in found.values())


if __name__ == "__main__":
    J = [(s, t, q, 96) for s, q in (("round", .08), ("fourfold", .08), ("ellipse", .08), ("egg", .08), ("oscillating", .75)) for t in (1, 1.5, 2)]
    with ProcessPoolExecutor(4) as ex: R = list(ex.map(job, J))
    R = [r for r in R if r]
    with open(os.path.join(HERE, "data", "coils.csv"), "w", newline="") as fh:
        w = csv.writer(fh); w.writerow(["shape", "turns", "shrink", "polygon_squares", "smooth_squares_on_arms", "squares_with_tip", "swept_area", "largest_side", "side_over_0.1"])
        w.writerows([*r[:6], f"{r[6]:.4f}", f"{r[7]:.4f}", r[8]] for r in R)
    for r in R: print(f"{r[0]:12s} turns {r[1]:<4} shrink {r[2]:<5} polygon squares {r[3]:5}  smooth squares on the arms {r[4]:4}  with the tip {r[5]:2}  swept area {r[6]:.2f}  largest side {r[7]:.3f}  side > 0.1: {r[8]}")
    c = {(r[0], r[1]): r[8] for r in R}
    print("PASS" if all(c[s, t] == 0 for s in ("round", "fourfold") for t in (1, 1.5, 2)) else "FAIL", " round and fourfold limit shapes: no square of side > 0.1 on the arms")
    print("PASS" if all(c[s, t] >= 1 for s in ("ellipse", "egg", "oscillating") for t in (1, 1.5, 2) if (s, t) in c) else "FAIL", " control: the other shapes and an oscillating gap give squares of side > 0.1")
    a = [r[6] for r in R if r[0] == "round"]
    print(f"swept area of the round coil / pi: {', '.join(f'{x / math.pi:.3f}' for x in a)} (turns 1, 1.5, 2)")
