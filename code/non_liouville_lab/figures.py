"""Figures for the non-Liouville-regular experiments, from data/ (run run.py first).  Writes ../../visuals/nonlr_*."""
import csv, json, os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from fractions import Fraction as F
import families as fam
from run import DATA, WORK

OUT = os.path.join(DATA, "..", "..", "..", "visuals")
INK, SUB, GRID = "#191919", "#666666", "#e6e6e6"
C = ["#257de0", "#f47230", "#00b894"]
SEQ = ["#a9cbf4", "#6aa6ea", "#257de0", "#1a5aa3", "#0e3463"]          # light -> dark with depth
plt.rcParams.update({"font.size": 10, "text.color": INK, "axes.edgecolor": "#bbbbbb", "axes.labelcolor": SUB, "xtick.color": SUB,
                     "ytick.color": SUB, "axes.spines.top": False, "axes.spines.right": False, "svg.hashsalt": "nonlr",
                     "savefig.bbox": "tight", "savefig.dpi": 200})
NAME = {"t1_spiral": "one spiral", "t1_coils": "coils at one point", "t1_adversarial": "ellipse, 4 spirals", "t2_cantor": "coils on a Cantor set",
        "t3_osgood_spiral": "Osgood arc + spiral", "t3_osgood": "Osgood arc", "control_dim1.79": "control (regular), dim 1.79"}


def save(fig, name):
    fig.savefig(os.path.join(OUT, name + ".svg"), metadata={"Date": None})
    fig.savefig(os.path.join(OUT, name + ".png"))
    plt.close(fig)


def stages():
    d = {}
    for r in csv.DictReader(open(os.path.join(DATA, "stages.csv"))):
        d.setdefault(r["family"], []).append(r)
    return d


def fig_stages():
    d = stages()
    groups = [("Tier 1: one or a few bad points", ["t1_spiral", "t1_coils", "t1_adversarial"]),
              ("Tier 2: measure zero", ["t2_cantor", "control_dim1.79"]), ("Tier 3: positive area", ["t3_osgood_spiral", "t3_osgood"])]
    fig, ax = plt.subplots(2, 3, figsize=(11, 6.2), sharex=True, sharey="row")
    for j, (title, fs) in enumerate(groups):
        for i, (key, _) in enumerate((("s_max_over_diam", 0), ("small_max_action", 1))):
            a = ax[i][j]
            for f, c in zip(fs, C):
                a.plot([int(r["k"]) for r in d[f]], [float(r[key] or 0) for r in d[f]], color=c, lw=2, marker="o", ms=6, mec="white", mew=1, label=NAME[f])
            a.grid(axis="y", color=GRID, lw=.8)
            a.set_axisbelow(True)
            a.set_xticks(range(5))
        ax[0][j].set_title(title, fontsize=10.5, loc="left")
        ax[0][j].legend(frameon=False, fontsize=9, loc="lower left")
        ax[0][j].set_ylim(0, .68)
        ax[1][j].set_xlabel("stage k")
    ax[0][0].set_ylabel("largest square: side / diameter")
    ax[1][0].set_ylabel("largest |action| / area among\nsquares with side < 0.02 diameter")
    fig.tight_layout()
    save(fig, "nonlr_stages")


def fig_scatter():
    fs = ["t1_spiral", "t1_coils", "t1_adversarial", "t2_cantor", "t3_osgood_spiral", "control_dim1.79"]
    fig, ax = plt.subplots(2, 3, figsize=(11, 6.6), sharex=True, sharey=True)
    for a, f in zip(ax.flat, fs):
        K = fam.FAMILIES[f][3]
        for k in range(1, K + 1):
            r = np.array([[float(x) for x in l[:2]] for l in list(csv.reader(open(os.path.join(DATA, f"scatter_{f}_k{k}.csv"))))[1:]])
            a.scatter(r[:, 0], r[:, 1], s=5, color=SEQ[k + 4 - K], lw=0, label=f"k = {k}", rasterized=True)
        a.axvline(.02, color="#999999", lw=1, ls=(0, (4, 3)))
        a.set_xscale("log")
        a.set_title(NAME[f], fontsize=10.5, loc="left")
        a.legend(frameon=False, fontsize=8, markerscale=3, loc="upper left", handletextpad=.1)
        a.grid(color=GRID, lw=.6)
        a.set_axisbelow(True)
    for a in ax[1]:
        a.set_xlabel("side / diameter (log scale)")
    for a in ax[:, 0]:
        a.set_ylabel("|action| / enclosed area")
    fig.tight_layout()
    save(fig, "nonlr_side_action")


def fig_curves():
    fs = ["t1_spiral", "t1_coils", "t1_adversarial", "t2_cantor", "t3_osgood_spiral"]
    fig, ax = plt.subplots(1, 5, figsize=(15, 3.5))
    for a, f in zip(ax, fs):
        c = json.load(open(os.path.join(DATA, "certs", f + ".json")))
        from certify import STAGE
        P = [tuple(map(int, l.split())) for l in open(os.path.join(WORK, f"cert_{f}.txt"))]
        a.fill(*zip(*P), color="#f3f5f8", lw=0)
        a.plot(*zip(*(P + P[:1])), color=INK, lw=.7)
        s = [[complex(x0, y0), complex(x1, y1)] for x0, y0, x1, y1 in c["segments"]]
        M = np.zeros((4, 4)); b = np.zeros(4)
        for j, (c1, c2) in enumerate(((1, 1), (-1, 1j), (1, -1), (-1, -1j))):
            dd = s[j][1] - s[j][0]
            M[:, j] = [(c1 * dd).real, (c1 * dd).imag, (c2 * dd).real, (c2 * dd).imag]
            b -= [complex(c1 * s[j][0]).real, complex(c1 * s[j][0]).imag, complex(c2 * s[j][0]).real, complex(c2 * s[j][0]).imag]
        t = np.linalg.solve(M, b)
        q = [s[j][0] + t[j] * (s[j][1] - s[j][0]) for j in range(4)]
        a.plot([z.real for z in q + q[:1]], [z.imag for z in q + q[:1]], color=C[1], lw=1.8, marker="o", ms=5, mec="white", mew=.8)
        a.set_aspect("equal")
        a.axis("off")
        a.set_title(f"{NAME[f]}, stage {STAGE[f]}", fontsize=10)
    fig.tight_layout()
    save(fig, "nonlr_curves")


def fig_coils():
    import coil_scan as cs
    fig, ax = plt.subplots(1, 3, figsize=(11, 3.9))
    t = np.linspace(0, 1, 4000)

    def coil(a, N, psi):
        for shift, c in ((0, C[0]), (psi, C[2])):
            z = np.sqrt(1 - t) * np.exp(1j * (2 * np.pi * N * t + shift))
            a.plot(z.real, z.imag, color=c, lw=1.4)

    coil(ax[0], 4, np.pi)
    ax[0].set_title("Fermat spiral, arms opposite:\nno square, for any number of turns", fontsize=10)
    N, psi = 2, 2
    coil(ax[1], N, psi)
    z, m = cs.polygon(N, psi, 128)
    P, _ = fam.curves.to_int(z)
    path = os.path.join(WORK, "fig_coil.txt")
    with open(path, "w") as fh:
        fh.writelines(f"{a} {b}\n" for a, b in P)
    import subprocess
    d = json.loads(subprocess.run([cs.BIN, path, "--json", "--top", "100000000"], capture_output=True, text=True, check=True).stdout)
    best = (0, None)
    for s in d["squares"]:
        if max(s["edges"]) < 2 * m:
            p = [e + float(F(str(x))) for e, x in zip(s["edges"], s["t"])]
            arm = np.array([int(q > m) for q in p])
            r = cs.newton(N, psi, arm, [(q if q <= m else 2 * m - q) * 2 * np.pi * N / m for q in p])
            if r and r[1] > best[0] and cs.krawczyk(N, psi, arm, r[0], r[2]):
                best = (r[1], np.sqrt(1 - r[0] / (2 * np.pi * N)) * np.exp(1j * (r[0] + psi * arm)))
    q = list(best[1]) + [best[1][0]]
    ax[1].plot([w.real for w in q], [w.imag for w in q], color=C[1], lw=1.8, marker="o", ms=6, mec="white", mew=1)
    ax[1].set_title(f"Same arms at angle 2 rad:\ncertified square of side {best[0]:.3f}", fontsize=10)
    # schematic: coil on a line, spacing exaggerated
    T, f = 5 * np.pi - 1.2, lambda u: .62 + .38 * np.exp(-.11 * u)
    u = np.linspace(0, T, 3000)
    ax[2].plot([2, 1], [0, 0], color=C[0], lw=1.4)
    ax[2].plot(f(u) * np.cos(u), f(u) * np.sin(u), color=C[0], lw=1.4)
    u = np.linspace(0, T + np.pi, 3000)
    ax[2].plot([-2, -1], [0, 0], color=C[2], lw=1.4)
    ax[2].plot(-f(u) * np.cos(u), -f(u) * np.sin(u), color=C[2], lw=1.4)
    e = np.exp(1j * T) * np.array([f(T), f(T + np.pi)])
    ax[2].plot(e.real, e.imag, color=INK, lw=2)
    ax[2].set_title("Coil in a straight line (spacing exaggerated):\nno square if the arms approach the circle fast enough", fontsize=10)
    for a in ax:
        a.set_aspect("equal")
        a.axis("off")
    fig.tight_layout()
    save(fig, "nonlr_coils")


if __name__ == "__main__":
    fig_coils()
    fig_stages()
    fig_scatter()
    fig_curves()
