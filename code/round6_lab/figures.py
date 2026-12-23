"""Figure ../../visuals/round6.{png,svg}: (a) the chain of squares Q_n with coils; (b) a certified square on a coil with
fourfold symmetric turns; (c) one on a coil whose turns alternate between three shapes."""
import cmath, math, os
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from mpmath import mp, mpf
import dense_strands as ds
from cert import certify

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "visuals")
BLUE, ORANGE, INK, SUB, FAINT = "#257de0", "#f47230", "#191919", "#666666", "#c9c9c9"
plt.rcParams.update({"font.size": 9, "font.family": "DejaVu Sans", "text.color": INK, "svg.hashsalt": "round6"})


def line(ax, z, **k): z = np.asarray(z); ax.plot(z.real, z.imag, **k)


def square(ax, v, fill=.2, lw=1.3):
    v = list(v); ax.fill([z.real for z in v], [z.imag for z in v], facecolor=ORANGE, alpha=fill, lw=0, zorder=3)
    line(ax, v + v[:1], color=ORANGE, lw=lw, zorder=4)
    ax.plot([z.real for z in v], [z.imag for z in v], "o", color=ORANGE, ms=3.6, mec="white", mew=.7, zorder=5)


def coil(ax, c, r, al, T):                               # schematic: gaps shrink more slowly than in Theorem 9.2
    d = lambda t: 1.1 * np.exp(-.42 * t)
    a, b = np.linspace(0, T, 500), np.linspace(T + math.pi, 0, 500)
    z = np.concatenate([np.sqrt(1 + d(a)) * np.exp(1j * a), -np.sqrt(1 + d(b)) * np.exp(1j * b)])
    line(ax, c + r * cmath.exp(1j * al) * z, color=BLUE, lw=.55, zorder=2)


def main():
    f, ax = plt.subplots(1, 3, figsize=(10.8, 3.7), gridspec_kw=dict(wspace=.06, width_ratios=[1.25, 1, 1]))
    de = math.atan2(3, 4)
    for n in range(4):
        s = 3. ** -n; z, a, z1, b = s, s * (2 + 1j) / 3, s / 3, s * (2 - 1j) / 3
        square(ax[0], [z, a, z1, b], fill=.13, lw=.9)
        for x, al, T in ((z, math.pi / 2, 12.), (a, de / 2, 7.), (b, math.pi - de / 2, 7.)): coil(ax[0], x, .055 * abs(x), al + cmath.phase(x), T)
        if n < 2:
            q = 13 if n == 0 else 0
            for x, t, o in ((z, f"$z_{n}$", (0, 10 + q)), (a, f"$a_{n}$", (0, 9 + q)), (b, f"$b_{n}$", (0, -16 - q))):
                ax[0].annotate(t, (x.real, x.imag if isinstance(x, complex) else 0), textcoords="offset points", xytext=o, ha="center", color=SUB, fontsize=8.5)
    ax[0].plot([0], [0], "o", color=INK, ms=2.5); ax[0].annotate("0", (0, 0), textcoords="offset points", xytext=(0, -11), ha="center", color=SUB, fontsize=8.5)
    ax[0].set_xlim(-.05, 1.12); ax[0].set_ylim(-.47, .47)
    for k, kind, seed in ((1, "fourfold", 5), (2, "alternating", 3)):
        T = 24; g = ds.arm(kind, T, "even"); rng = __import__("random").Random(seed); best = None
        th = np.linspace(0, 2 * math.pi * T, 6000); line(ax[k], [complex(*map(float, g(mp, mpf(t))[0])) for t in th], color=BLUE, lw=.5)
        while best is None:
            u = [rng.uniform(0, 2 * math.pi) for _ in range(1)]; m = cmath.rect(rng.uniform(0, .3), rng.uniform(0, 6)); d = cmath.rect(rng.uniform(.4, .75), u[0]); us = []
            for j in range(4):
                v = m + 1j ** j * d; t = cmath.phase(v) % (2 * math.pi)
                i = min(range(T - 1), key=lambda i: abs(math.hypot(*map(float, g(mp, mpf(t + 2 * math.pi * i))[0])) - abs(v))); us.append(t + 2 * math.pi * i)
            q = certify([g] * 4, us, 1e-12, cap=.5)
            if q is not None and all(0 < x < 2 * math.pi * T for x in q):
                p = [complex(*map(float, g(mp, x)[0])) for x in q]
                if abs(p[0] - p[1]) > .4: best = p
        square(ax[k], best, fill=.12)
    for a, t in zip(ax, ("(a) the chain of squares, coils schematic", "(b) fourfold symmetric turns", "(c) turns that alternate between three shapes")):
        a.set_aspect("equal"); a.axis("off"); p = a.get_position(); f.text((p.x0 + p.x1) / 2, .95, t, ha="center", fontsize=9.5, color=INK)
    for e in ("svg", "png"): f.savefig(os.path.join(OUT, "round6." + e), dpi=200, bbox_inches="tight", **({"metadata": {"Date": None}} if e == "svg" else {}))
    print("PASS")


if __name__ == "__main__": main()
