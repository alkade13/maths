"""Regenerate every figure in ../../visuals from the data files (matplotlib)."""
import csv, glob, json, math, os
from fractions import Fraction as F
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import curves
from run_lab import finder, DATA, HERE

OUT = os.path.join(HERE, "..", "..", "visuals")
INK, SUB, GRID_C, FILL = "#191919", "#666666", "#e6e6e6", "#f3f5f8"
C = ["#257de0", "#f47230", "#00b894"]
plt.rcParams.update({"font.size": 10, "text.color": INK, "axes.edgecolor": "#bbbbbb", "axes.labelcolor": SUB,
                     "xtick.color": SUB, "ytick.color": SUB, "axes.spines.top": False, "axes.spines.right": False,
                     "svg.hashsalt": "square", "savefig.bbox": "tight", "savefig.dpi": 200})


def save(fig, name):
    fig.savefig(os.path.join(OUT, name + ".svg"), metadata={"Date": None})
    fig.savefig(os.path.join(OUT, name + ".png"))
    plt.close(fig)


def corners(P, sq):
    n, v = len(P), []
    for e, t in zip(sq["edges"], sq["t"]):
        t = float(F(t))
        a, b = P[e], P[(e + 1) % n]
        v.append((a[0] + t * (b[0] - a[0]), a[1] + t * (b[1] - a[1])))
    return v


def closed(ax, P, **k):
    ax.plot(*zip(*(list(P) + [P[0]])), solid_joinstyle="round", **k)


def bare(ax):
    ax.set_aspect("equal")
    ax.axis("off")


def fig_trapezoid():
    fig, ax = plt.subplots(1, 3, figsize=(10.5, 3.6))
    for a, k in zip(ax, (1.0, 0.7, 0.35)):
        w = math.sqrt(1 - ((1 - k) / 2) ** 2)
        A, B, Cc, D = (-k / 2, 0), (-.5, w), (.5, w), (k / 2, 0)
        a.plot(*zip(D, A), color=C[1], lw=2)
        a.plot(*zip(A, Cc), color=SUB, lw=1, ls=(0, (4, 3)))
        a.plot(*zip(A, B, Cc, D), color=C[0], lw=2, marker="o", ms=8, mec="white", mew=1.5)
        for q, n, d in ((A, "A = γ(t)", (-34, -16)), (B, "B", (-14, 6)), (Cc, "C", (6, 6)), (D, "D = γ(t+ε)", (-4, -16))):
            a.annotate(n, q, textcoords="offset points", xytext=d)
        a.set_title(f"|AC| / |AD| = {math.sqrt(1 + k) / k:.3f}" + ("  = √2, a square" if k == 1 else "  > √2"), fontsize=10)
        a.set_xlim(-.85, .85)
        a.set_ylim(-.25, 1.2)
        bare(a)
    fig.suptitle("Special trapezoids |AB| = |BC| = |CD| > |AD|: the diagonal always exceeds √2 · chord", y=1.02, fontsize=11)
    save(fig, "trapezoid_criterion")


def fig_koch():
    c = json.load(open(os.path.join(DATA, "certs", "turning_koch.json")))
    P = [tuple(p) for p in c["polygon"]]
    r = finder(P, "fig_koch", "--top", 1000)
    fig, ax = plt.subplots(figsize=(6.5, 6))
    ax.fill(*zip(*P), color=FILL)
    closed(ax, P, color=INK, lw=.8)
    for i, s in enumerate(r["squares"][:3]):
        closed(ax, corners(P, s), color=C[i], lw=2, marker="o", ms=5, label=f"side {s['side'] / r['diam']:.3f} · diam")
    ax.legend(frameon=False, loc="upper center", bbox_to_anchor=(.5, .02), ncol=3, title="three largest inscribed squares of the 768-gon")
    ax.set_title("Asymmetric Koch snowflake: certified side ≥ 0.407 · diam for the limit\nand for every Jordan curve within 0.0048 · diam", fontsize=11)
    bare(ax)
    save(fig, "koch_certified")


def fig_spiral():
    fig, ax = plt.subplots(1, 2, figsize=(11, 5.6))
    for a, al in zip(ax, (0.5, 0.25)):
        c = json.load(open(os.path.join(DATA, "certs", f"spiral_alpha_{al}.json")))
        P = [(w.real, w.imag) for w in curves.spiral_pair(al, turns=12, per_turn=180)]
        a.fill(*zip(*P), color=FILL)
        closed(a, P, color=INK, lw=.8)
        th, v = float(F(c["theta"])), []
        for s in c["arcs"]:
            u = (float(F(s["u0"])) + float(F(s["u1"]))) / 2
            w = u ** -al * np.exp(1j * (u + s["sign"] * th / 2))
            v.append((w.real, w.imag))
        closed(a, v, color=C[1], lw=2, marker="o", ms=6)
        a.set_title(f"α = {'1/2' if al == .5 else '1/4'}: certified square, side ≥ {float(F(c['side_lower'])):.3f}", fontsize=11)
        bare(a)
    fig.suptitle("Double spirals r = u$^{-α}$ (12 turns drawn): not Liouville regular, square certified exactly", fontsize=11)
    save(fig, "spiral_certificates")


def read_poly(f):
    return [tuple(map(int, l.split())) for l in open(f) if l[0] != "#"]


def fig_pinch():
    best = min(glob.glob(os.path.join(DATA, "pinch", "best_*.txt")), key=lambda f: float(open(f).readline().split()[-1]))
    P0 = read_poly(best)
    r = finder(P0, "fig_pinch", "--top", 1000)
    U = 1e6
    fig, ax = plt.subplots(figsize=(7, 6))
    ax.fill(*zip(*P0), color=FILL)
    closed(ax, P0, color=INK, lw=1.2)
    ax.add_patch(plt.Circle((0, 0), U, fill=False, ls=(0, (3, 3)), color=SUB))
    ax.text(0, 0, "enclosed disc\nradius 1", ha="center", va="center", color=SUB)
    for i, s in enumerate(r["squares"]):
        closed(ax, corners(P0, s), color=C[1] if i == 0 else C[0], lw=2 if i == 0 else 1.2,
               label=f"largest square, side {s['side'] / U:.3f}" if i == 0 else ("all other inscribed squares" if i == 1 else None))
    ax.legend(frameon=False, loc="upper center", bbox_to_anchor=(.5, .02), ncol=2)
    ax.set_title(f"Tightest square-pinching polygon found ({len(P0)} vertices, {r['num_squares']} squares in total)", fontsize=11)
    bare(ax)
    save(fig, "pinch_best")


def fig_pinch_progress():
    rows = list(csv.DictReader(open(os.path.join(DATA, "pinch.csv"))))
    fig, ax = plt.subplots(figsize=(7.2, 4.2))
    for sec, col, lab in (("free", C[0], "free search"), ("locked", C[1], "locked in the even central sector")):
        R = [(int(r["n"]), float(r["ratio"])) for r in rows if r["mode"] == sec]
        ax.scatter(*zip(*R), s=40, color=col, edgecolor="white", linewidth=1, label=lab, zorder=3)
    ax.axhline(math.sqrt(2), color=SUB, lw=1, ls=(0, (4, 3)))
    ax.text(ax.get_xlim()[1], math.sqrt(2) + .02, "√2: floor for curves with a central square", color=SUB, ha="right")
    ax.set_ylim(0, 1.65)
    ax.set_xlabel("polygon vertices")
    ax.set_ylabel("largest square side / enclosed disc radius")
    ax.grid(axis="y", color=GRID_C, lw=.8)
    ax.set_axisbelow(True)
    ax.legend(frameon=False, loc="lower left")
    ax.set_title("Pinching search: running best after each annealing round", fontsize=11, loc="left")
    save(fig, "pinch_progress")


def fig_depth():
    rows = list(csv.DictReader(open(os.path.join(DATA, "lab.csv"))))
    fams = [("snowflake_h.289", "Koch snowflake"), ("quasicircle_.25", "random quasicircle"), ("spiral_a.5", "double spiral α=1/2"),
            ("lipschitz_L1", "random Lipschitz graphs, L=1"), ("lipschitz_L2.4", "random Lipschitz graphs, L=2.4"), ("lipschitz_L5", "random Lipschitz graphs, L=5")]
    fig, ax = plt.subplots(2, 3, figsize=(10, 5.2), sharex=True, sharey=True)
    for a, (k, n) in zip(ax.flat, fams):
        R = [(int(r["depth"]), float(r["s_max_over_diam"]), r["squares"]) for r in rows if r["family"] == k and r["simple"] == "True"]
        a.plot([x[0] for x in R], [x[1] for x in R], color=C[0], lw=2, marker="o", ms=8, mec="white")
        a.annotate(f"{R[-1][1]:.3f}\n({R[-1][2]} squares)", (R[-1][0], R[-1][1]), textcoords="offset points", xytext=(0, -32), ha="center", color=SUB, fontsize=9)
        a.set_title(n, fontsize=10, loc="left")
        a.set_ylim(0, .8)
        a.set_xticks(range(5))
        a.set_xlim(-.3, 4.6)
        a.grid(axis="y", color=GRID_C, lw=.8)
        a.set_axisbelow(True)
    for a in ax[1]:
        a.set_xlabel("refinement depth")
    for a in ax[:, 0]:
        a.set_ylabel("$s_{max}$ / diam")
    fig.suptitle("The largest square stays macroscopic as polygons gain detail (exact values)\nTop row: refinements of one curve.  Bottom row: a new random curve at each depth", fontsize=11)
    fig.tight_layout()
    save(fig, "smax_vs_depth")


def fig_surface():
    z = np.array(curves.quasicircle(3, .25))
    w = np.append(z, z[0])
    s = np.insert(np.cumsum(np.abs(np.diff(w))), 0, 0)
    u = np.linspace(0, s[-1], 241)
    g = np.interp(u, s, w.real) + 1j * np.interp(u, s, w.imag)
    M, H = (g[:, None] + g[None, :]) / 2, np.abs(g[:, None] - g[None, :])
    fig = plt.figure(figsize=(7, 5.6))
    ax = fig.add_subplot(projection="3d")
    ax.plot_surface(M.real, M.imag, H, color=C[0], alpha=.5, linewidth=0, rcount=120, ccount=120, rasterized=True)
    ax.plot(w.real, w.imag, 0 * w.real, color=INK, lw=1.5)
    ax.set_xlabel("midpoint x")
    ax.set_ylabel("midpoint y")
    ax.set_zlabel("chord length")
    ax.view_init(24, -58)
    ax.set_title("Vaughan's surface {p,q} ↦ (midpoint, |p−q|), bounded by the curve;\nself-intersections are inscribed rectangles", fontsize=11)
    save(fig, "chord_midpoint_surface")


if __name__ == "__main__":
    os.makedirs(OUT, exist_ok=True)
    for f in (fig_trapezoid, fig_koch, fig_spiral, fig_pinch, fig_pinch_progress, fig_depth, fig_surface):
        f()
        print(f.__name__)
