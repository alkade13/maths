"""s1_exits: explicit exits from the end of an arm of F_N, and closed completions; on each one a certified square with three vertices on F_N
and exactly one on the exit.
python3 s1_exits.py certify N       N = 5, 10, 20, 50: 160-bit Krawczyk certificates for the first squares on each of the 27 exits     < 1 min each
python3 s1_exits.py count N         N = 5, 10 (20 with fewer exits): number of all such squares (complete search, floating point)       ~1 min
python3 s1_exits.py small           floating point: smallest N (step 0.05) for which each exit meets the locus                          ~1 min
python3 s1_exits.py pitch [N ..]    floating point: how close to Fermat's pitch must a spiral be?                                         ~1 min
CONTROLS: circle, ellipse, 42-gon; boxes moved by 1e-3 are refused; on Fermat's continuation the search finds nothing and the certificate
refuses every start taken from the neighbouring spirals."""
from s1_lib import *


def exits(pk):
    L = [line(Fr(a, 180)) for a in (0, 30, 60, 85, -30, -60, -85)] + [circle_arc(1, 1), circle_arc(1, -1)] + [ellipse_arc(Fr(b), s) for b in ("1.05", "1.2", "1.4", "2") for s in (1, -1)]
    L += [slow_spiral(pk, Fr(k)) for k in ("0.5", "0.8", "0.95", "0.99", "1.01", "1.05", "1.25", "2", "-1", "-0.5")]; return L


def grafts():
    """completions to closed curves: list of (name, pieces)"""
    out = []
    for r in ("1.2", "1.6"):
        R = Fr(r)
        for s in (1, -1): out.append(("radial, half circle r = %s R0 (side %+d), radial" % (r, s), [line(0, R - 1), circle_arc(R, s), line(0, R - 1, start=-R)]))
    return out


def certify_mode(N):
    pk = Fermat(N); ok = shifted = True; rows = []; t = 0
    for pc in exits(pk):
        H = hits(pk, pc, h=.6, first=6 if N < 50 else 2)[:8]; c = [certify_hit(pk, pc, q) for q in H]; g = [x for x in c if x]; ok &= bool(g); shifted &= refuse_control(pk, pc, H[0]); t += len(g)
        if g: b = max(g, key=lambda x: x["side_low"]); print("  N = %d  %-46s certified %d of %d; first at x = %.2e; largest certified side >= %.4f R0 (radius %.0e)" % (N, pc.name, len(g), len(H), g[0]["rho4"] / pk.rho1 - 1, b["side_low"] / pk.t1, b["rad"]), flush=True)
        else: print("  N = %d  %-46s NOTHING CERTIFIED (%d candidates)" % (N, pc.name, len(H)), flush=True)
        rows.append(dict(exit=pc.name, squares=g)); save("exits_%d" % N, rows)
    for name, P in grafts():
        n = []
        for pc in P: H = hits(pk, pc, h=.6, first=2)[:4] if N < 20 or pc is P[0] else []; g = [x for x in (certify_hit(pk, pc, q) for q in H) if x]; n.append(len(g))
        ok &= n[0] > 0; print("  N = %d  closed: %-46s certified squares on the first pieces of the search, per piece: %s" % (N, name, n if N < 20 else n[:1]), flush=True)
    f = slow_spiral(pk, 1); um = {5: 1, 10: .3, 20: .03, 50: .002}.get(N, 1); m = len(hits(pk, f, h=.6, umax=um)); near = hits(pk, slow_spiral(pk, Fr(101, 100)), h=.6, first=6 if N < 50 else 2)[:8]
    r = [certify_hit(pk, f, q) for q in near]; print("  control: Fermat's continuation up to x = %.3f: %d squares found; %d starts from the spiral of pitch 1.01: certified %d" % (.9 * um, m, len(near), sum(x is not None for x in r)))
    print("  control: shifted boxes refused on every exit:", shifted); print("  N = %d: %d certified squares, one or more on every exit: %s" % (N, t, ok)); return ok and shifted and m == 0 and not any(r)


def count(N):
    pk = Fermat(N); L = exits(pk) if N < 10 else [line(0), line(Fr(1, 3)), circle_arc(1, 1), ellipse_arc(Fr(6, 5), 1), ellipse_arc(2, 1), slow_spiral(pk, 2), slow_spiral(pk, -1)] if N < 20 else [line(0), line(Fr(1, 3))]
    for pc in L: H = hits(pk, pc, h=.6); print("  N = %d  %-46s all squares 3+1: %5d   (/N^2 = %.2f), largest side %.3f R0" % (N, pc.name, len(H), len(H) / N ** 2, max([q["side"] for q in H], default=0) / pk.t1), flush=True)
    return True


def small():
    probes = [line(0), line(Fr(1, 3)), line(Fr(-1, 3)), line(Fr(85, 180)), line(Fr(-85, 180)), circle_arc(1, 1), circle_arc(1, -1), ellipse_arc(Fr(6, 5), 1), ellipse_arc(Fr(6, 5), -1), ellipse_arc(2, 1), ellipse_arc(2, -1), ("s", 2), ("s", Fr(5, 4)), ("s", -1)]
    for a in probes:
        r = []
        for k in range(4, 61):
            N = Fr(k, 20); pk = Fermat(N); pc = slow_spiral(pk, a[1]) if isinstance(a, tuple) else a; r.append((float(N), len(hits(pk, pc, h=.5))))
        free = [n for n, c in r if c == 0]; blocked = [n for n, c in r if c]
        print("  %-46s free for N in %s; smallest N with a square %s; from N = %s on always" % (pc.name, "[%.2f .. %.2f]" % (free[0], free[-1]) if free else "-", blocked[0] if blocked else None, min(n for n in [x[0] for x in r] + [9.] if n > max(free, default=0))), flush=True)
    return True


def pitch():
    ok = True; a = sys.argv[1:]
    for N in map(int, a[1:] or (2, 5)):
        pk = Fermat(N)
        for s in (1, -1):
            r = []
            for d in ("0.2", "0.1", "0.05", "0.02", "0.01", "0.005", "0.002", "0.001", "0.0005", "0.0002", "0.0001"):
                k = 1 / (1 + s * Fr(d)); r.append((d, len(hits(pk, slow_spiral(pk, k), h=.6, first=1)) if N < 10 or float(d) < .003 else -1))
            z = [float(d) for d, c in r if c == 0]; print("  N = %d: d(arg)/d(rho) = 1 %+.0f*d: squares found on the exit up to x = 0.9:" % (N, s), " ".join("%s:%s" % (d, "yes" if c else "no") for d, c in r if c >= 0), "; largest free d ~ %s;  1/(8 pi N^2) = %.5f" % (max(z) if z else "< 1e-4", 1 / (8 * pi * N * N)), flush=True)
    return ok


if __name__ == "__main__":
    a = sys.argv[1:]; ok = controls(); finish({"certify": lambda: certify_mode(int(a[1])), "count": lambda: count(int(a[1])), "small": small, "pitch": pitch}[a[0]]() and ok)
