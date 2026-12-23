"""Figure ../../visuals/endgame.{png,svg}: (a) the tiny square that follows a shortcut in Fermat's coil; (b) a coil onto an
ellipse has a large square; (c) the resonant ladder in Z[zeta_8]."""
import cmath, math, os
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import coils, resonance, shortcut
from common import *

OUT = os.path.join(HERE, "..", "..", "visuals")
BLUE, ORANGE, AQUA, INK, SUB, FAINT = "#257de0", "#f47230", "#00b894", "#191919", "#666666", "#c9c9c9"
plt.rcParams.update({"font.size": 9, "font.family": "DejaVu Sans", "text.color": INK, "svg.hashsalt": "endgame"})


def line(ax, z, **k): z = np.asarray(z); ax.plot(z.real, z.imag, **k)


def square(ax, v, **k):
    v = list(v); ax.fill([z.real for z in v], [z.imag for z in v], facecolor=ORANGE, alpha=.22, lw=0, zorder=3)
    line(ax, v + v[:1], color=ORANGE, lw=1.3, zorder=4, **k); ax.plot([z.real for z in v], [z.imag for z in v], "o", color=ORANGE, ms=3.6, mec="white", mew=.7, zorder=5)


def main():
    f, ax = plt.subplots(1, 3, figsize=(10.8, 3.9), gridspec_kw=dict(wspace=.06))
    # (a)
    A, B = shortcut.Arm(1, "fermat"), shortcut.Arm(-1, "fermat")
    t = 4 * math.pi + .3; g = abs(A.z(t) - B.z(t + math.pi)); d = .4 * g / A.r(t)
    l, pcs, sq = shortcut.tip_squares("fermat", t, d)
    u = np.linspace(0, 1, 1500)
    for X, t0 in ((A, t), (B, t + math.pi + d)):
        line(ax[0], [X.z(max(x, 1e-9)) for x in t0 * u], color=FAINT, lw=1); line(ax[0], [X.z(x) for x in t0 + 13 * u], color=BLUE, lw=1.4)
    line(ax[0], [A.z(t), B.z(t + math.pi + d)], color=INK, lw=1.4); square(ax[0], sq[0][2])
    c = A.z(t); L = 2.3; ax[0].set(xlim=(c.real - 1.35 * L, c.real + .65 * L), ylim=(c.imag - L, c.imag + L))
    ax[0].set_title("a  Tiny square behind a shortcut", loc="left", fontsize=9.5)
    # (b)
    T = 3 * math.pi; a, b = coils.make("ellipse", T, .35)
    za, zb = [a(x) for x in np.linspace(0, T, 1500)], [b(x) for x in np.linspace(0, T + math.pi, 1800)]
    line(ax[1], za + zb[::-1], color=BLUE, lw=1.2)
    P, r = squares([(z.real, z.imag) for z in [a(x) for x in np.linspace(0, T, 145)] + [b(x) for x in np.linspace(T + math.pi, 0, 193)] + [1.2 * cmath.exp(1j * math.pi)] + [1.6 * cmath.exp(1j * (math.pi + math.pi * k / 24)) for k in range(25)] + [1.2]])
    best = max((s for s in r["squares"] if max(s["edges"]) < 337), key=lambda s: s["side2"] if "side2" in s else 0)
    pt = lambda e, t: complex(*[P[e][i] + float(F(t)) * (P[(e + 1) % len(P)][i] - P[e][i]) for i in (0, 1)]) / 1e6
    square(ax[1], [pt(e, x) for e, x in zip(best["edges"], best["t"])])
    ax[1].set(xlim=(-1.25, 1.25), ylim=(-1.25, 1.25)); ax[1].set_title("b  An elliptical coil has large squares", loc="left", fontsize=9.5)
    # (c)
    S, gen = resonance.ladder(64)
    z8 = cmath.exp(1j * math.pi / 4); val = lambda x: sum(k * z8 ** i for i, k in enumerate(x))
    pts = []
    for x in S:
        for k in range(-3, 3):
            y = x
            for _ in range(abs(k)): y = resonance.times_unit(y) if k < 0 else resonance.times_unit_inv(y)
            pts.append(val(y))
    L = 3.2; p = np.exp(2j * np.pi * np.linspace(0, 1, 40))
    for z in pts:
        if abs(z.real) < L and abs(z.imag) < L: w = z + abs(z) / 40 * p; ax[2].fill(w.real, w.imag, color=BLUE, lw=0)
    cand = [[val(y) for y in (x, *gen[x])] for x in sorted(S)]
    cand = [q for q in cand if max(max(abs(w.real), abs(w.imag)) for w in q) < 3]
    q = max(cand, key=lambda q: abs(q[1] - q[0]))        # the largest generating square in the window, at three scales
    for k in range(3): square(ax[2], [w * (1 - math.sqrt(2)) ** k for w in q])
    ax[2].plot(0, 0, "+", color=INK, ms=7, mew=1.1); ax[2].set(xlim=(-L, L), ylim=(-L, L)); ax[2].set_title("c  Discs linked at all scales", loc="left", fontsize=9.5)
    for x in ax: x.set_aspect("equal"); x.axis("off")
    f.savefig(os.path.join(OUT, "endgame.svg"), metadata={"Date": None}, bbox_inches="tight"); f.savefig(os.path.join(OUT, "endgame.png"), dpi=200, bbox_inches="tight")


if __name__ == "__main__":
    main()
