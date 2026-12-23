"""Figures ../../visuals/sink_theta_index.{png,svg} (index W_r of the square sink as a function of the diagonal angle) and
sink_coils.{png,svg} (the sink with coils on one arm).  Needs data/theta_index.json and data/spectrum.json."""
import json, os
from concurrent.futures import ProcessPoolExecutor
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from fastgerm import Germ, SINK, rectangles

HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "..", "..", "visuals")
BLUE, ORANGE, INK, SUB, GRID, FAINT = "#257de0", "#f47230", "#191919", "#666666", "#e6e6e6", "#b9b9b9"
plt.rcParams.update({"font.size": 9, "font.family": "DejaVu Sans", "text.color": INK, "axes.labelcolor": SUB, "xtick.color": SUB, "ytick.color": SUB, "axes.edgecolor": GRID, "svg.hashsalt": "theta"})


def count(r): return r, len(rectangles(Germ(*SINK), r))


def save(f, name):
    f.savefig(os.path.join(OUT, name + ".svg"), metadata={"Date": None}, bbox_inches="tight"); f.savefig(os.path.join(OUT, name + ".png"), dpi=200, bbox_inches="tight"); plt.close(f)


def coils(R=.02, turns=7):
    from coil_sink import MU, P0, Q0
    def coil(u, v, R):                                     # +- rho e^{i phi}, rho^2 linear in the angle
        c, d = (u + v) / 2, (v - u) / abs(v - u); t = np.linspace(0, 1, 160 * turns); w = np.sqrt(1 - t * .999) * np.exp(2j * np.pi * turns * t)
        return np.concatenate([[u], c - R * d * w, (c + R * d * w)[::-1], [v]])
    m = [P0[0] * MU ** k for k in range(41)]; z = np.concatenate([coil(u, v, R * abs(MU) ** k) for k, (u, v) in enumerate(zip(m, m[1:]))]); q = np.array([Q0[0] * MU ** k for k in range(41)])
    f, ax = plt.subplots(1, 3, figsize=(10.5, 3.7), gridspec_kw=dict(wspace=.05))
    c = [(u + v) / 2 for u, v in zip(m, m[1:])]
    for A, o, l, t in ((ax[0], 0, 1.05, "Sink with coils on one arm"), (ax[1], c[1], .33, "Discs of 10 times the radius overlap"), (ax[2], c[0], .026, "One coil")):
        A.plot(z.real, z.imag, color=BLUE, lw=1.1 if l > .1 else .9); A.plot(q.real, q.imag, color=ORANGE, lw=1.4)
        A.set(xlim=(o.real - l, o.real + l), ylim=(o.imag - l, o.imag + l)); A.set_aspect("equal"); A.axis("off"); A.set_title(t, loc="left", fontsize=9.5, color=INK)
    p = np.exp(2j * np.pi * np.linspace(0, 1, 200))
    for k in range(4): w = c[k] + 10 * R * abs(MU) ** k * p; ax[1].plot(w.real, w.imag, color=FAINT, lw=.9)
    ax[0].annotate("incoming arm", (1, 0), (.62, -.42), color=INK, fontsize=8.5, arrowprops=dict(arrowstyle="-", color=SUB, lw=.8)); ax[0].annotate("outgoing arm", Q0[0].real and (Q0[0].real, Q0[0].imag), (-.98, .88), color=INK, fontsize=8.5, arrowprops=dict(arrowstyle="-", color=SUB, lw=.8))
    save(f, "sink_coils")


if __name__ == "__main__":
    D = json.load(open(os.path.join(HERE, "data", "theta_index.json"))); S = json.load(open(os.path.join(HERE, "data", "spectrum.json")))
    ang = lambda r: 2 * np.degrees(np.arctan(r))
    comp = S["components"]; win = [(ang(a[1]), ang(b[0])) for a, b in zip(comp, comp[1:])]; val = [1, 1, -2]
    with ProcessPoolExecutor(4) as ex: N = list(ex.map(count, [float(np.tan(np.radians(t / 2))) for t in np.arange(10, 171, 1.0)], chunksize=5))
    f, (a, b) = plt.subplots(2, 1, figsize=(7.2, 4.6), sharex=True, gridspec_kw=dict(height_ratios=[1.7, 1], hspace=.16))
    for x in (a, b):
        for u, v in win: x.axvspan(u, v, color=BLUE, alpha=.09, lw=0)
        for s in ("top", "right"): x.spines[s].set_visible(False)
        x.grid(axis="y", color=GRID, lw=.7); x.set_axisbelow(True); x.tick_params(length=0)
    first = True
    for d in D["scan"]:
        if any(u < d["angle"] < v for u, v in win): continue
        w = [k for k in d["W"] if k is not None and abs(k) <= 2]
        a.plot([d["angle"]] * len(w), w, "o", ms=3, mfc="none", mec=FAINT, mew=.8, label="value along one path (four paths per angle)" if first else None); first = False
    for i, ((u, v), w) in enumerate(zip(win, val)):
        a.plot([u, v], [w, w], color=BLUE, lw=3, solid_capstyle="butt", label="common value, no small rectangles" if i == 0 else None)
        a.annotate(f"$W_r={w}$".replace("-", "−"), ((u + v) / 2, w), xytext=(0, 7), textcoords="offset points", ha="center", color=INK, fontsize=9)
    a.plot([10, 170], [0, 0], color=ORANGE, lw=2, zorder=5, label="Fermat coil and Theorem 9.2 coil in a line: 0")
    a.set_ylim(-2.7, 4.4); a.set_yticks(range(-2, 3)); a.set_ylabel("index $W_r$")
    a.legend(loc="upper center", ncol=2, frameon=False, fontsize=8, handlelength=1.6, columnspacing=1.6)
    b.step([ang(r) for r, _ in N], [n for _, n in N], where="mid", color=BLUE, lw=1.6)
    b.set_ylim(0, 13); b.set_yticks([0, 4, 8, 12]); b.set_ylabel("rectangles\nper period"); b.set_xlabel("angle θ between the diagonals (degrees)")
    b.set_xlim(10, 170); b.set_xticks([20, 40, 60, 90, 120, 140, 160])
    a.set_title("Square sink: the rectangle index is defined only in three windows of angles", loc="left", fontsize=10, color=INK)
    save(f, "sink_theta_index"); coils()
