"""Figures from data/ (run the other scripts first).  Writes ../../visuals/sink_*.{png,svg}."""
import json, math, os, sys
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import BoundaryNorm, ListedColormap
from local_index import HERE, MU, OM, spiral_germ, squares, WORK
from fermat_rectangles import V, newton

OUT = os.path.join(HERE, "..", "..", "visuals")
INK, SUB, GRID, BLUE, ORANGE, AQUA = "#191919", "#666666", "#e6e6e6", "#257de0", "#f47230", "#00b894"
plt.rcParams.update({"font.size": 10, "text.color": INK, "axes.edgecolor": "#bbbbbb", "axes.labelcolor": SUB, "xtick.color": SUB,
                     "ytick.color": SUB, "axes.spines.top": False, "axes.spines.right": False, "svg.hashsalt": "sink",
                     "savefig.bbox": "tight", "savefig.dpi": 200})


def save(fig, name):
    fig.savefig(os.path.join(OUT, name + ".svg"), metadata={"Date": None}); fig.savefig(os.path.join(OUT, name + ".png")); plt.close(fig)


def fig_phase():
    d = np.load(os.path.join(HERE, "data", "phase_diagram.npz")); W = np.ma.masked_equal(d["W"], 99)
    cm = ListedColormap(["#0e4a94", "#257de0", "#9cc4f1", "#efefef", "#f5a9a9", "#ec4647", "#9b1f20"]); cm.set_bad("white")
    fig, ax = plt.subplots(1, 3, figsize=(13, 4.1), gridspec_kw=dict(width_ratios=(1.5, 1, 1), wspace=.08))
    h = ax[0].pcolormesh(np.degrees(d["psi"]), d["a"], W, cmap=cm, norm=BoundaryNorm(np.arange(-3.5, 4), 7), rasterized=True)
    ax[0].set(yscale="log", xlabel="angle ψ between the two arms (degrees)", ylabel="pitch a   (radius ~ exp(−a · angle))", xticks=range(0, 361, 60))
    ax[0].set_yticks([.12, .2, .3, .4, .6], ["0.12", "0.2", "0.3", "0.4", "0.6"]); ax[0].minorticks_off()
    m, o = complex(*map(float, MU)), complex(*map(float, OM)); a = -math.log(abs(m)) / np.angle(m); psi = math.degrees(np.angle(o) % (2 * math.pi))
    ax[0].plot(psi, a, "o", ms=8, color=INK, mec="white", mew=2); ax[0].annotate("the germ shown right", (psi, a), (psi + 22, a * 1.32), color=INK, arrowprops=dict(arrowstyle="-", color=SUB, lw=.8))
    cb = fig.colorbar(h, ax=ax[0], ticks=range(-3, 4), pad=.02); cb.outline.set_visible(False); cb.set_label("index W (white: not resolved)")
    ax[0].set_title("Index of two-armed logarithmic spirals", loc="left", fontsize=11)
    K = 30; P = spiral_germ(m, o, K, [], False); r = abs(m) ** (K - 1); os.makedirs(WORK, exist_ok=True); sq, _ = squares(P, "figure")
    near = [q for q in sq if max(map(abs, q[2])) < 3 * r]; assert len(near) == 3
    Z = np.array(P[:2 * K])
    for A, c, lim, t in ((ax[1], 1, 1.03, "A square sink (W = 1), cut off"), (ax[2], r, 1.95, "Its centre, magnified %d times" % round(1 / r))):
        A.plot(Z.real / c, Z.imag / c, color=BLUE, lw=1.6); A.set(xlim=(-lim, lim), ylim=(-lim, lim)); A.set_aspect("equal"); A.axis("off")
        A.set_title(t, loc="left", fontsize=11)
    for q, c in zip(near, (ORANGE, AQUA, INK)):
        v = np.array(q[2] + q[2][:1]) / r; ax[2].plot(v.real, v.imag, "-o", color=c, lw=1.6, ms=5)
    ax[2].text(0, -.04, "the only 3 squares near the centre", transform=ax[2].transAxes, color=SUB, fontsize=9.5)
    save(fig, "sink_phase")


def fig_angles():
    D = json.load(open(os.path.join(HERE, "data", "fermat_rectangles.json"))); sg = D["sign"]
    x = np.array(D["centres"][0]); L, th, R = np.r_[np.linspace(.002, .98, 1500), np.linspace(.98, .9988, 1200)], [], []
    for l in L:
        x = newton(x, l, sg); p = [x[0], x[0] + l * x[2], x[1], x[1] + l * x[3]]
        th.append(2 * math.degrees(math.atan(l))); R.append(abs(V(p[1]) - V(p[2])) / 2)
    fig, ax = plt.subplots(figsize=(7.6, 4.2))
    lo, hi = 2 * math.degrees(math.atan(.6)), 2 * math.degrees(math.atan(5 / 3))
    ax.axvspan(lo, hi, color="#fde3d5", lw=0); ax.axvline(90, ymin=.24, color=SUB, lw=1)
    ax.plot(th, R, color=BLUE, lw=2); ax.plot([180 - t for t in th], R, color=BLUE, lw=2)
    ax.set(xlim=(0, 180), ylim=(0, 3), xticks=range(0, 181, 30), xlabel="angle θ between the diagonals (degrees); 90° = square", ylabel="half diagonal of the rectangle")
    ax.grid(axis="y", color=GRID, lw=.8); ax.set_axisbelow(True)
    ax.text(4, 1.08, "Fermat spiral: one family,\nescapes to infinity at 90°", color=INK, va="bottom")
    ax.text(lo + 1.5, .1, "coil of Theorem 9.2:\nno rectangle in [%.1f°, %.1f°]" % (lo, hi), color=INK, va="bottom", fontsize=9.5)
    save(fig, "sink_rectangle_angles")


if __name__ == "__main__":
    fig_phase(); fig_angles()
