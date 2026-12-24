"""s1_paths: which exits avoid the barrier locus of F_N?  Path problem in the strip (rho, W), W = arg z - rho mod pi, c = 1, T = R_0^2 = 2 pi N,
x = rho/T - 1.  The end of the arm is (T, 0), Fermat's continuation is W = 0.  FLOATING POINT.
Two over-approximations of the free set are used, so "closed" is safe up to rounding: curves may only be missing or too short, and two gaps
in neighbouring columns count as joined unless a curve crossing the whole strip between the columns separates them.
python3 s1_paths.py strip N     x* = the largest x such that a path that stays in 0 <= x <= x* cannot reach W = +-pi/2; hull of W along it; the same
                                for paths that go back into the corridors between the arms        N = 5, 10, 20: < 1 min, 50: ~2 min
python3 s1_paths.py stats N     the barrier curves outside the disc: number, winding, where they end, gaps on circles      N <= 20: ~1 min, 50: |n_3-n_1| <= 12
python3 s1_paths.py compare     the list of curves against the complete search (hits) on circles rho = (1+x) T, N = 2, 5, 10     ~1 min
python3 s1_paths.py explicit [N]   paths and closed completions that avoid the locus (loopholes), checked by the complete search    ~1 min
python3 s1_paths.py figure      png files"""
from s1_curves import *
PAR = {1: (.01, None, 2500), 2: (.01, None, 2500), 5: (.03, 6, 2500), 10: (.05, 4, 2500), 20: (.1, 3, 2500), 50: (.25, 2, 3000)}


def strip(N):
    dJ, n3, nc = PAR[N]; T = 2 * pi * N; R = level_curves(T, dJ, n3); inn = np.concatenate([np.linspace(.05, 3, 150), np.linspace(3.01, T - 1e-9, nc // 2)]); cols = np.concatenate([inn, T + 1e-9 + np.linspace(0, T, nc)])
    x = cols / T - 1; S = Strip(R, T, cols); i0 = len(inn); g, H = S.barrier(i0, i0, len(cols) - 1); xs = x[i0:g + 1]; dev = np.maximum(-H[:, 0], H[:, 1])
    print("N = %d: %d curves (|n_3-n_1| <= %s).  W = +-pi/2 not reachable inside 0 <= x <= x* = %.4f; (1-x*) N = %.3f" % (N, len(R), n3, x[g], (1 - x[g]) * N))
    print("   hull of W of all avoiding paths that stay in x <= x*:  max |W| = %.4f = %.4f pi, N max|W| = %.3f" % (dev.max(), dev.max() / pi, N * dev.max()))
    rows = []
    for a in (.02, .1, .2, .3, .4, .5, .6, .7, .8, .9, .95):
        i = np.searchsorted(xs, a)
        if i >= len(xs): break
        # direct width of the gap at W = 0 in this column, and its limit law
        w = S.C[i0 + i][0]; lo, hi = w[w < 0].max(initial=-9), w[w > 0].min(initial=9); e = envelope(a, N)
        rows.append((a, float(H[i, 0]), float(H[i, 1]), float(lo), float(hi))); print("     x = %.2f: hull [%+.5f, %+.5f];  gap around W = 0 on this circle: [%+.5f, %+.5f], limit law [-%.5f, %.5f]" % (rows[-1] + (e[1], e[0])))
    gi, HI = S.barrier(i0, 0, i0, -1); print("   back into the corridors (paths in x <= 0): W = +-pi/2 not reachable with rho >= %.3f" % cols[gi]); inrows = []
    for a in (1., 3., 10., 30., 100., 300.):
        i = np.searchsorted(cols, a) - gi
        if 0 <= i < len(HI): inrows.append((a, float(HI[i, 0]), float(HI[i, 1]))); print("     rho = %5.0f: hull [%+.6f, %+.6f] (the arm is at 0, the next arms at +-pi)" % inrows[-1])
    # paths that use both sides: exterior up to x* and the interior
    b, HB = S.barrier(i0, 0, len(cols) - 1); print("   both sides allowed: closed up to x = %.4f" % (x[b] if b else float("nan")))
    save("strip_%d" % N, dict(N=N, xstar=float(x[g]), maxdev=float(dev.max()), rows=rows, rho_in=float(cols[gi]), inner=inrows, xboth=float(x[b]) if b else None)); return True


def stats(N):
    dJ, n3 = {5: (.03, None), 10: (.06, None), 20: (.25, None), 50: (.6, 12)}.get(N, (.02, None)); T = 2 * pi * N; R = [r for r in level_curves(T, dJ, n3) if r[3][-1] > T]; tol = 2.5 * dJ
    w = np.array([(r[3][-1] - max(r[3][0], T)) / 2 / pi for r in R]); k = np.array([1 if r[5][-1] > T - tol else 3 if r[7][-1] > T - tol else 0 for r in R]); s = np.array([r[3][0] < T for r in R]); z = np.array([r[6][0] < tol for r in R])
    print("N = %d: %d curves meet the outside of the disc (|n_3-n_1| <= %s); they wind outwards together with Fermat's continuation, by %.2f turns (median), %.2f (largest)" % (N, len(R), n3, np.median(w), w.max()))
    print("   outer end: z1 at the outer end of an arm %d, z3 %d, |q| -> 1 or not resolved %d;  inner end inside the disc %d, outside with z2 at the core %d" % ((k == 1).sum(), (k == 3).sum(), (k == 0).sum(), s.sum(), (~s & z).sum()))
    print("   largest W along a curve minus smallest: median %.4f; largest rho/T reached %.4f" % (np.median([np.ptp(r[4][r[3] > T]) for r in R if (r[3] > T).any()]), max(r[3][-1] for r in R) / T)); X = np.array([.01, .1, .3, .5, .7, .9, .95])
    for x, (W, _) in zip(X, columns(R, T * (1 + X))):
        if len(W) < 2: continue
        g = np.diff(np.append(W, W[0] + pi)); print("   circle x = %.2f: %4d curves, gaps in W: median %.4f, next to W = 0 %.5f, largest %.3f (at |W| = %.2f)" % (x, len(W), np.median(g), W[W > 0].min(initial=9) - W[W < 0].max(initial=-9), g.max(), abs(W[g.argmax()])))
    return True


def compare():
    ok = True
    for N, dJ in ((2, .01), (5, .02), (10, .05)):
        pk = Fermat(N); T = pk.rho1; R = level_curves(T, dJ)
        for x in (.02, .3, .7, .9):
            r = math.sqrt(1 + x); H = hits(pk, Piece("circle", lambda u: r * np.exp(1j * pi * u), None), h=.6); a = np.array(sorted(((pi * q["u"] - T * (1 + x) + T + pi / 2) % pi) - pi / 2 for q in H)); c = columns(R, np.array([T * (1 + x)]))[0][0]
            miss = [w for w in a if not len(c) or abs(c - w).min() > 1e-3]; extra = [w for w in c if not len(a) or abs(a - w).min() > 1e-3]; near = [w for w in miss if abs(w) < .55]; ok &= not extra and not near
            print("N = %d, x = %.2f: complete search %d barrier points on the circle, curves %d; wrong %d, missing %d (all with |W| >= %.2f)" % (N, x, len(a), len(c), len(extra), len(miss), min(map(abs, miss), default=9)), flush=True)
    return ok


def w_path(pk, rho, W, name):
    """float exit through given (rho_i, W_i) (piecewise linear in between), starting at the outer end"""
    c = np.concatenate([[0], np.cumsum(np.abs(np.diff(rho)) + np.abs(np.diff(W)))]); c /= c[-1]; T = pk.rho1
    def g(u): r, w = np.interp(u, c, rho), np.interp(u, c, W); return np.sqrt(r / T) * np.exp(1j * (r + w - T))
    return Piece(name, g, None)


def explicit():
    ok = True
    for N in ([int(sys.argv[2])] if len(sys.argv) > 2 else [1, 2, 5]):
        pk = Fermat(N); T = pk.rho1; h = .6 if N < 10 else .8; e = math.sqrt(2)
        parts = [("Fermat to rho = 2T", w_path(pk, [T, 2 * T], [0, 0], "")), ("then radial to 2.2 R0", Piece("", lambda u: (e + .8 * u) * np.exp(1j * T), None)),
                 ("circle rho = 2T, all angles", Piece("", lambda u: e * np.exp(1j * (T + 2 * pi * u)), None))]
        n = [len(hits(pk, p, h=h)) for _, p in parts]; ok &= sum(n) == 0
        print("N = %d: squares with 3 vertices on F_N and one on:" % N, "; ".join("%s: %d" % (a, b) for (a, _), b in zip(parts, n)), "-> closed completion over rho = 2T has none", flush=True)
        # back along the arm at the phase W = delta(rho) through the core to the other end
        for d in (1e-2, 1e-3, 1e-4, 1e-5, 1e-6, 1e-7) if N < 10 else (1e-6, 1e-7):
            S = pk.t1; dl = lambda s: d * (1 - (s / S) ** 2)
            def E(u, dl=dl): s = S * (1 - 2 * u); r = np.sqrt(s * s + 0j).real; v = 1j * np.exp(1j * s * s) * (1 + 2j * s * s) / np.sqrt(1 + 4 * s ** 4); return (s * np.exp(1j * s * s) + dl(s) * v) / pk.end()
            p = Piece("", E, None); m = len(hits(pk, p, h=h, sidetol=1e-2 * d)); print("     back beside the arm, distance %.0e (1-(s/S)^2), through the core to the other end: %d squares" % (d, m), flush=True)
            if m == 0: break
        ok &= m == 0
        bad = len(hits(pk, w_path(pk, [T, 1.5 * T], [0, 1.0], ""), h=h)); print("     control, W moves from 0 to 1 while rho goes to 1.5 T: %d squares" % bad); ok &= bad > 0
    return ok


def figure():
    import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
    N = 5; T = 2 * pi * N; R = level_curves(T, .03); f, ax = plt.subplots(1, 3, figsize=(20, 7)); col = ("#2a6fbb", "#c8553d")
    for r in R:
        k = r[3] > T
        if k.sum() < 2: continue
        x = r[3][k] / T - 1; ax[0].plot(x, r[4][k], color=col[r[0]], lw=.5); ax[1].plot(x, r[4][k] * N, color=col[r[0]], lw=.8)
        for s in (0, pi): z = np.sqrt(r[3][k]) * np.exp(1j * (r[3][k] + r[4][k] + s)); ax[2].plot(z.real, z.imag, color=col[r[0]], lw=.3)
    X = np.linspace(0, .97, 300); e = envelope(X, N); ax[1].plot(X, N * e[0], "k--", lw=1.5, label="limit law of the gap"); ax[1].plot(X, -N * e[1], "k--", lw=1.5); ax[1].set_ylim(-1.5, 1.5); ax[1].legend()
    s = np.linspace(-math.sqrt(T), math.sqrt(T), 8000); z = s * np.exp(1j * s * s); ax[2].plot(z.real, z.imag, "k", lw=.9); ax[2].set_aspect("equal")
    for a in ax[:2]: a.axhline(0, color="k", lw=1); a.set_xlabel("x = rho/T - 1"); a.set_xlim(0, 1)
    ax[0].set_ylabel("W"); ax[1].set_ylabel("N W"); ax[0].set_title("barrier curves outside F_5 (blue: |v|<|m|, red: |v|>|m|)"); ax[1].set_title("near Fermat's continuation W = 0"); ax[2].set_title("plane"); f.tight_layout(); f.savefig(os.path.join(OUT, "s1_locus_N5.png"), dpi=110); return True


if __name__ == "__main__":
    m = sys.argv[1]; ok = controls() if m != "figure" else True; finish(dict(stats=lambda: stats(int(sys.argv[2])), strip=lambda: strip(int(sys.argv[2])), compare=compare, explicit=explicit, figure=figure)[m]() and ok)
