"""Exp 4: an ultra-thin spiral ring of constant speed inside the 0.1547 pinching polygon.

The polygon gets a thin finger: a corridor from an edge towards the point 0, then N turns r = R0 - p t (outer wall) and r = R0 - p(t + sigma) (inner wall),
w = pN << R0, wN << R0, closed at the end by a segment.  The curve stays a simple closed polygon.  ALL squares are enumerated exactly (Rust finder).
Compared:
  truncation   the finger cut after N' <= N turns (polygon with m corners per turn);
  tight        the shortest essential curve in a tube of radius eps around the N-turn curve.  For eps < half the finger width sigma p/2 it is computed by
               pulling the string tight (each corner on its ray, |r - r0| <= eps; convex problem, iterated to 1e-9).  For sigma p/2 < eps < (1-sigma)p/2
               the finger, but not the channel between its turns, is inside the tube, the outer boundary of the annulus can run past the mouth, and the
               shortest curve is the polygon without the finger.
usage: exp4_ring.py [ring | tight | mouth | all]
Everything about polygons is exact except the printed decimals.  Squares of the smooth ring are certified (Krawczyk); that a sample gives none is no proof."""
import cmath, math, random, sys, time
import numpy as np
from controls import *

SC = 12                                            # refines the integer grid
BASE = [(SC * x, SC * y) for x, y in pinching()]
R_IN = math.sqrt(dist2_to(BASE, (0, 0)))
TOP = max(finder(BASE)["squares"], key=lambda q: q["side"])
SMAX, DIAM = TOP["side"], finder(BASE)["diam"]
AREA = Poly(BASE).area2 / 2


def nearest(c=0):
    best = None
    for i in range(len(BASE)):
        a, b = complex(*BASE[i]) - c, complex(*BASE[(i + 1) % len(BASE)]) - c
        t = min(1, max(0, (-a * (b - a).conjugate()).real / abs(b - a) ** 2)); z = a + t * (b - a)
        if best is None or abs(z) < abs(best[1]): best = (i, z)
    return best[0], best[1] + c


class Ring:
    """Finger with centre c, outer radius f * dist(c, polygon), width wf * R0, N turns, offset sigma of the two walls, m corners per turn,
    turn = +-1, mouth at the point `foot` of edge `edge` (default: the point nearest to c); cut after `cut` turns."""
    def __init__(s, f, wf, N, sigma, m, turn=1, cut=None, c=0, edge=None, foot=None):
        s.e, z = (edge, foot) if edge is not None else nearest(c)
        s.R0 = f * abs(nearest(c)[1] - c); s.p = p = wf * s.R0 / N; s.sg = Fr(sigma); sigma = s.sigma = float(s.sg); s.m, s.turn, s.c = m, turn, c
        a, b = complex(*BASE[s.e]), complex(*BASE[(s.e + 1) % len(BASE)]); u = (b - a) / abs(b - a)
        s.ph = cmath.phase(z - c); dl = sigma * p / s.R0; k = (cut or N) * m; s.T = cut or N; R0 = s.R0
        inner, outer = (lambda t: R0 - p * t - sigma * p), (lambda t: R0 - p * t)
        s.width = sigma * p
        if turn > 0:                                   # first wall inner, starts a little earlier; counterclockwise
            s.W1 = [(s.ph - dl, inner(-dl / 2 / math.pi))] + [(s.ph + 2 * math.pi * i / m, inner(i / m)) for i in range(k + 1)]
            s.W2 = [(s.ph + 2 * math.pi * i / m, outer(i / m)) for i in range(k, -1, -1)]
            s.feet = (z - u * s.width, z); s.kind = [("i", None)] + [("i", i) for i in range(k)] + [("T", None)] + [("o", i) for i in range(k, 0, -1)]
        else:
            s.W1 = [(s.ph - 2 * math.pi * i / m, outer(i / m)) for i in range(k + 1)]
            s.W2 = [(s.ph - 2 * math.pi * i / m, inner(i / m)) for i in range(k, -1, -1)] + [(s.ph + dl, inner(-dl / 2 / math.pi))]
            s.feet = (z, z + u * s.width); s.kind = [("o", i) for i in range(k)] + [("T", None)] + [("i", i) for i in range(k, 0, -1)] + [("i", None)]
        s.rays = s.W1 + s.W2

    def polygon(s, rays=None):
        z = [complex(*q) for q in BASE]
        pts = z[:s.e + 1] + [s.feet[0]] + [s.c + r * cmath.exp(1j * a) for a, r in rays or s.rays] + [s.feet[1]] + z[s.e + 1:]
        P = [(round(q.real), round(q.imag)) for q in pts]
        assert all(P[i] != P[i - 1] for i in range(len(P)))
        return P

    def cls(s, x):
        """P polygon, M mouth, T tip, S strand."""
        i = x - s.e - 1
        if i < 0 or i > len(s.rays): return "P"
        if i == 0 or i == len(s.rays): return "M"
        k = s.kind[i - 1]
        return "T" if k[0] == "T" else "S" if k[1] is not None else "M"

    def smooth(s, q):
        """wall and parameter on the smooth ring of a point of a strand edge."""
        out = []
        for x, t in zip(q["edges"], q["t"]):
            w, i = s.kind[x - s.e - 2]; t = float(Fr(t))
            out.append((s.sigma if w == "i" else 0., (i + (t if (w == "i") == (s.turn > 0) else -t)) / s.m))
        return out


def tighten(ring, eps):
    """Shortest string through the rays with |r - r0| <= eps, fixed feet.  Length is convex in the radii: Gauss-Seidel."""
    feet = [z - ring.c for z in ring.feet]
    A = np.array([a for a, _ in ring.rays]); r0 = np.array([r for _, r in ring.rays]); d = np.exp(1j * A)
    r = r0 - eps
    for it in range(20000):
        mx = 0
        for par in (0, 1):
            z = np.concatenate([[feet[0]], r * d, [feet[1]]]); P, Q = z[:-2][par::2], z[2:][par::2]; D = d[par::2]
            den = ((Q - P).conj() * D).imag; num = ((Q - P).conj() * P).imag
            with np.errstate(divide="ignore", invalid="ignore"): x = np.where(abs(den) > 1e-9 * abs(Q - P), num / den, r[par::2])
            # crossing outside the segment PQ (corner at the end of the finger): nearest admissible point on the ray to both ends
            x = np.clip(np.where(np.isfinite(x), x, r[par::2]), r0[par::2] - eps, r0[par::2] + eps)
            mx = max(mx, abs(x - r[par::2]).max()); r[par::2] = x
        if mx < 1e-9: break
    return list(zip(A.tolist(), r.tolist())), it


def tight_polygon(P, eps):
    """Shortest essential curve in the mitred eps-tube of a polygon (eps small): every corner moves by the mitre to the inner side of its turn."""
    out = []; n = len(P); z = [complex(*p) for p in P]
    for i in range(n):
        u, w = z[i] - z[i - 1], z[(i + 1) % n] - z[i]; u /= abs(u); w /= abs(w)
        q = z[i] + eps * (w - u) / abs((u.conjugate() * w).imag); out.append((round(q.real), round(q.imag)))
    return out


def length(P): return sum(math.dist(P[i], P[i - 1]) for i in range(len(P)))


def strand(h, delta, turn):
    """r = 1 - h (t + delta), angle turn * 2 pi t."""
    def box(c, t):
        q = c.mpf(h) if c is mp else iv.mpf(h); D = c.mpf(delta.numerator) / delta.denominator
        r = 1 - q * (t + D); w = 2 * c.pi * t; co, si = c.cos(w), turn * c.sin(w); x, y = r * co, r * si
        return (x, y), (-q * co - 2 * c.pi * turn * y, -q * si + 2 * c.pi * turn * x)
    return box


def on_smooth_ring(ring, S, sample=40):
    """Newton (240 bits) from a random sample of squares of the polygon with all vertices on strands, then Krawczyk's test on the smooth
    ring r = R0 - p(t + delta), delta in {0, sigma}.  A double precision Newton method is useless here: by the lemma on opposite sides the
    defect of a small square on the ring is ~ s (p/R0) s^2 ~ 1e-14, so it accepts thousands of squares that do not exist."""
    rng = random.Random(3); T = rng.sample(S, min(sample, len(S))); h = mpf(ring.p / ring.R0); found = {}; tiny = 0
    for q in T:
        w = ring.smooth(q); pc = [strand(h, Fr(0) if d == 0 else ring.sg, ring.turn) for d, _ in w]
        r = cert.newton(pc, [mpf(t) for _, t in w], steps=60, cap=mpf(1) / 20)
        if r is None or not all(0 <= t <= ring.T for t in r[0]) or not cert.krawczyk(pc, r[0], r[1], mpf(10) ** -30): continue
        c = certified_square(pc, r[0], mpf(10) ** -30); found[tuple(sorted((round(float(t), 9), float(d)) for t, (d, _) in zip(r[0], w)))] = float(mid(c["side"]))
    return len(T), found


def report(tag, ring, P, threads=2, smooth=False):
    t0 = time.time(); r = finder(P, threads=threads); pol = Poly(P)
    if not r["simple"]: print("  %-34s NOT SIMPLE" % tag); return None
    sm = r["s_max_over_diam"]; k = lambda q: "".join(sorted(ring.cls(x) for x in q["edges"])) if ring else "PPPP"
    act = lambda q: (lambda a: min(a, 1 - a))(float(pol.action(q)))
    C = {}
    for q in r["squares"]: C.setdefault(k(q), []).append(q)
    tiny = [act(q) for c, L in C.items() if c != "PPPP" for q in L if q["side"] <= .5 * SMAX]
    print("  %-34s n=%5d  squares %6d, families %d | on P only %d, P and ring %d, mouth/tip %d, strands only %d | s_max/diam %.5f, s_max/dist(0,P) %.4f | side <= s_max(P)/2: %d, of these |action| > .02 area: %d (max %.3f) | %.1f s"
          % (tag, len(P), len(r["squares"]), r["num_families"], len(C.get("PPPP", [])), sum(len(L) for c, L in C.items() if "P" in c and "S" in c and not set(c) & set("MT")),
             sum(len(L) for c, L in C.items() if set(c) & set("MT")), len(C.get("SSSS", [])), sm, sm * r["diam"] / R_IN, len(tiny), sum(a > .02 for a in tiny), max(tiny, default=0), time.time() - t0), flush=True)
    out = dict(rep=r, C=C, smax=sm, tiny=tiny, loud=sum(a > .02 for a in tiny))
    if smooth:
        big = [q for q in C.get("SSSS", []) if q["side"] > .1 * ring.R0]; small = [q for q in C.get("SSSS", []) if q["side"] <= .1 * ring.R0]
        for name, L in (("small", small), ("side > R0/10", big)):
            k, f = on_smooth_ring(ring, L); out[name] = len(L), k, len(f)
            if L: print("       strands only, %s: %d on the polygon; of a sample of %d, %d lead to a certified square of the smooth ring%s" % (name, len(L), k, len(f), "" if not f else ", side/R0 %.4f to %.4f" % (min(f.values()), max(f.values()))))
    return out


def inradius():
    print("\nThe polygon itself")
    P = pinching(); c = (-131342, 61684); d2 = dist2_to(P, c); s2 = max(Fr(q["side2"]) for q in finder(P)["squares"])
    ok = abs(winding(P, c)) == 1 and s2 / d2 < Fr(15038, 100000) ** 2
    check(ok, "exact: the disc of radius %.0f about (%d, %d) is inside, so s_max/inradius <= %.5f < 0.15038 (0.1547 used the disc about 0)" % (math.sqrt(d2), *c, math.sqrt(s2 / d2)))


def ring_part():
    print("\nRing about 0; R0 = 0.9 dist(0,P), w = 0.01 R0")
    base = report("no ring", None, BASE)
    keep, rise, art, sm = True, [], {}, []
    for sigma in (Fr(1, 3), Fr(1, 2)):
        for turn in (1, -1):
            for cut in (1, 2, 4):
                R = Ring(.9, .01, 4, sigma, 96, turn, cut)
                o = report("sigma=%s turn=%+d cut at %d/4" % (sigma, turn, cut), R, R.polygon(), smooth=turn == 1)
                keep &= len(o["C"].get("PPPP", [])) == 9; rise.append(o["smax"])
                if turn == 1: sm.append((sigma, o["small"], o["side > R0/10"]))
    for f in (.6, .3, .1):
        R = Ring(f, .01, 4, Fr(1, 3), 96); o = report("R0=%.1f dist(0,P), sigma=1/3" % f, R, R.polygon()); keep &= len(o["C"].get("PPPP", [])) == 9; rise.append(o["smax"])
    for m in (48, 192):
        R = Ring(.9, .01, 4, Fr(1, 3), m); o = report("sigma=1/3, %d corners per turn" % m, R, R.polygon(), smooth=True); art[m] = o["small"]
    check(keep and base["smax"] == max(q["side"] for q in base["rep"]["squares"]) / base["rep"]["diam"], "all 9 squares of the polygon survive every insertion (their edges are not touched)")
    check(min(rise) >= base["smax"], "s_max/diam never drops below %.5f; with a ring it is between %.3f and %.3f" % (base["smax"], min(rise), max(rise)))
    check(all(a[2] == 0 for _, a, _ in sm) and art[192][0] > 3 * art[48][0] and all(a[2] == 0 for a in art.values()),
          "small squares with all vertices on strands are artefacts: %d with 48 corners per turn, %d with 192, and none in the samples comes from the smooth ring" % (art[48][0], art[192][0]))
    check(all(b[2] == 0 for _, _, b in sm), "large squares on the strands (sigma = 1/2: %d) are artefacts too: y0+y2 = y1+y3 forces y0^2+y2^2 != y1^2+y3^2 for the depths" % max(b[0] for _, _, b in sm))
    # positive control: beyond the threshold w N = 2 R0 of Theorem phase(1) the same procedure must find the square
    R = Ring(.9, .45, 8, Fr(1, 3), 24); h = .45 / 8; r = finder(R.polygon()); j = 1 / h - (2 * 3 * 2 + 5 / 2 + 3 / 8); th = [j - 2.75, j - .5, j, j + 2.75]
    S = [q for q in r["squares"] if all(R.cls(x) == "S" for x in q["edges"]) and all(d == 0 for d, _ in R.smooth(q))]
    k, f = on_smooth_ring(R, [q for q in S if max(abs(a - b) for a, b in zip(sorted(t for _, t in R.smooth(q)), th)) < .6])
    check(len(f) == 1 and all(abs(t - x) < .05 for t, x in zip((t for t, _ in list(f)[0]), th)),
          "control w N/R0 = 3.6 > 2: a certified square at turns %s, predicted %s" % (" ".join("%.3f" % t for f_ in f for t, _ in f_), " ".join("%.3f" % x for x in th)))
    return base


def mouth_part():
    print("\nMouth of the finger at a vertex of the largest square Q (this is the only way to destroy it)")
    v = [complex(*map(float, w)) for w in Poly(BASE).vertices(TOP)]; ok, sizes = True, []
    for k in range(4):
        e = TOP["edges"][k]; a, b = complex(*BASE[e]), complex(*BASE[(e + 1) % 42]); n = 1j * (b - a) / abs(b - a)
        # centre on the inner normal, as far as the disc about it stays inside the polygon
        L = max((x for x in np.linspace(.02, 1, 50) * R_IN if abs(nearest(v[k] + x * n)[1] - v[k] - x * n) > .999 * x), default=None)
        for f, wf in ((.8, .01), (.8, .001)):
            if L is None: print("  vertex", k, "no room"); continue
            R = Ring(f, wf, 3, Fr(1, 3), 48, 1, c=v[k] + L * n, edge=e, foot=v[k] + R_off(f, wf, L) * (b - a) / abs(b - a))
            P = R.polygon(); r = finder(P); pol = Poly(P)
            if not r["simple"]: print("  vertex %d: not simple" % k); ok = False; continue
            w = [[complex(float(x), float(y)) for x, y in pol.vertices(q)] for q in r["squares"]]
            near = [q["side"] / SMAX for q, z in zip(r["squares"], w) if min(max(abs(z[(i + j) % 4] - v[i]) for i in range(4)) for j in range(4)) < 60 * R.width]
            sizes.append(r["s_max_over_diam"]); ok &= len(near) % 2 == 1
            print("  vertex %d, ring radius %.3f R_in, finger width %.1e R_in: squares %5d, s_max/diam %.5f; within 60 finger widths of Q: %d, side/s_max(P) %s"
                  % (k, R.R0 / R_IN, R.width / R_IN, len(r["squares"]), r["s_max_over_diam"], len(near), " ".join("%.5f" % x for x in near)), flush=True)
    check(ok, "when the mouth removes the vertex, an odd number of squares near Q appears: a thin finger cannot remove the largest square")
    check(min(sizes) > .999 * SMAX / DIAM, "s_max/diam with the mouth at a vertex: at least %.5f (polygon alone %.5f)" % (min(sizes), SMAX / DIAM))


def R_off(f, wf, L): return .5 * f * L * wf / 3 / 3      # the vertex is in the middle of the mouth


def tight_part():
    print("\nTight against truncated, sigma = 1/3, R0 = 0.9 dist(0,P), w = 0.01 R0, N = 4")
    ok = True; R = Ring(.9, .01, 4, Fr(1, 3), 96); P = R.polygon(); a = report("the curve (4 turns)", R, P)
    for q in (.1, .25, .45):
        rays, it = tighten(R, q * R.width); T = R.polygon(rays); print("     tightened in %d sweeps, length %.6f of the original; the string touches the inner side of the tube at %d of %d corners" % (it, length(T) / length(P), sum(abs(x[1] - y[1] + q * R.width) < 1 for x, y in zip(rays, R.rays)), len(rays)))
        b = report("tight, eps = %.2f finger widths" % q, R, T); ok &= b is not None and length(T) < length(P)
    for cut in (1, 2, 3):
        R2 = Ring(.9, .01, 4, Fr(1, 3), 96, 1, cut); report("truncated after %d turns" % cut, R2, R2.polygon())
    T = tight_polygon(BASE, .75 * R.width); o = report("tight, eps = 0.75 finger widths", None, T); inside = max(math.dist(p, q) for p, q in zip(T, BASE)) / R.width
    print("     (the outer boundary of the tube runs past the mouth, so the shortest essential curve does not enter the finger; corners move by up to %.1f widths, length %.6f of the polygon)" % (inside, length(T) / length(BASE)))
    check(ok, "below half the finger width the tight curve keeps all turns")
    check(len(o["rep"]["squares"]) == 9 and abs(o["smax"] - SMAX / DIAM) < 1e-3, "between 1/2 and (1-sigma)/(2 sigma) = 1 finger widths the tight curve has no ring: 9 squares, s_max/diam %.5f" % o["smax"] + "")


if __name__ == "__main__":
    part = sys.argv[1] if len(sys.argv) > 1 else "all"
    run_controls()
    if part in ("ring", "all"): inradius(); ring_part()
    if part in ("mouth", "all"): mouth_part()
    if part in ("tight", "all"): tight_part()
    finish()
