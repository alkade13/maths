"""s1_laws: exits from round packets that are not Fermat's.  Arms sqrt(P(theta)) e^{i(theta + offset)}, 0 <= theta <= 2 pi N, P from 1/4 to 1 (radii 1/2 .. 1);
the inner end is not joined.  p = P' is the pitch in rho = |z|^2 per radian.
  fermat p = const;  log p = beta rho;  affine p = alpha + beta rho with beta < 0 (limit circle rho = 3/2);  steep p = alpha + beta rho, alpha < 0;
  speed: constant pitch in |z|, p ~ sqrt(rho);  quartic: P^2 linear, p ~ 1/rho.
python3 s1_laws.py exits N law .. [off=pi] two opposite arms, offset pi/2, 2 pi/3, one arm: numbers of squares with 3 vertices on the packet on 8 exits
                                      (complete search, floating point); the first ones certified (160-bit Krawczyk)            N = 3: ~1 min per law; N = 6, one offset: ~2 min per law
python3 s1_laws.py channel N law off  path problem: barrier points on circles rho = (1+x), gaps joined if they overlap; which phases are
                                      reachable from the end of the arm, and the forced winding                                 ~1 min
python3 s1_laws.py pitch N [law ..]   two opposite arms: exits of constant pitch p in rho: which p has fewest squares? compared with p1 + p3 - p2     N = 3: ~1 min per law"""
from s1_lib import *


def make(law, N, off):
    N = Fr(N); th1 = 2 * PI() * fq(N); t1 = float(th1); q = Fr(1, 4); L = Fr(3, 2)
    if law == "fermat": b = 3 / (4 * th1); P = lambda t: (fq(q) + b * t, b)
    elif law == "log": b = arb(4).log() / th1; P = lambda t: ((b * t).exp() / 4, b * (b * t).exp() / 4)
    elif law == "affine": b = (fq((L - q) / (L - 1))).log() / th1; P = lambda t: (fq(L) - fq(L - q) * (-b * t).exp(), b * fq(L - q) * (-b * t).exp())
    elif law == "steep": b = arb(7).log() / th1; P = lambda t: (fq(Fr(1, 8)) + (b * t).exp() / 8, b * (b * t).exp() / 8)
    elif law == "speed": b = 1 / (2 * th1); P = lambda t: ((fq(Fr(1, 2)) + b * t) ** 2, 2 * b * (fq(Fr(1, 2)) + b * t))
    elif law == "quartic": b = 15 / (16 * th1); P = lambda t: ((fq(Fr(1, 16)) + b * t).sqrt(), b / (2 * (fq(Fr(1, 16)) + b * t).sqrt()))
    b = float(b); nz = lambda f: (lambda r: np.nan_to_num(np.asarray(f(np.maximum(r, 1e-12))), nan=1e6, posinf=1e6))
    with np.errstate(all="ignore"):
        F = {"fermat": (lambda r: (r - .25) / b, lambda r: 1 / b + 0 * r, lambda t: .25 + b * t, lambda t: b + 0 * t),
             "log": (nz(lambda r: np.log(4 * r) / b), lambda r: 1 / (b * r), lambda t: np.exp(b * t) / 4, lambda t: b * np.exp(b * t) / 4),
             "affine": (nz(lambda r: np.log(1.25 / np.maximum(1.5 - r, 1e-9)) / b), lambda r: 1 / (b * (1.5 - r)), lambda t: 1.5 - 1.25 * np.exp(-b * t), lambda t: 1.25 * b * np.exp(-b * t)),
             "steep": (nz(lambda r: np.log(8 * np.maximum(r - .125, 1e-3)) / b), lambda r: 1 / (b * (r - .125)), lambda t: .125 + np.exp(b * t) / 8, lambda t: b * np.exp(b * t) / 8),
             "speed": (lambda r: (np.sqrt(r) - .5) / b, lambda r: .5 / (b * np.sqrt(r)), lambda t: (.5 + b * t) ** 2, lambda t: 2 * b * (.5 + b * t)),
             "quartic": (lambda r: (r * r - 1 / 16) / b, lambda r: 2 * r / b, lambda t: np.sqrt(1 / 16 + b * t), lambda t: b / 2 / np.sqrt(1 / 16 + b * t))}[law]
    k = Packet("%s N=%s off=%s" % (law, N, off), dict(zip(("Phi", "dPhi", "P", "dP"), F)), arb(0), th1, [arb(0)] + [PI() * fq(Fr(o)) for o in off], 2 * pi); k.Pa = k.law["Parb"] = P
    if off == ["1"] or off == [1]: k.off, k.mod = [arb(0), PI()], 2 * pi
    return k


def own(pk, x):
    """continuation of the arm by its own law up to rho = 1 + x"""
    ph = Fr(float(pk.law["Phi"](np.array(1 + x))) - pk.t1).limit_denominator(10 ** 6); f = float(ph); th1 = pk.th1
    def ga(u):
        p, dp = pk.Pa(th1 + fq(ph) * u); r = p.sqrt(); dr = dp * fq(ph) / (2 * r); s, c = (fq(ph) * u).sin_cos(); w = fq(ph); return r * c, r * s, dr * c - r * w * s, dr * s + r * w * c
    return Piece("own law to rho = %.2f" % (1 + x), lambda u: np.sqrt(pk.law["P"](pk.t1 + f * u)) * np.exp(1j * f * u), ga)


def const_pitch(pk, p, x):
    """rho = 1 + x u, d arg/d rho = 1/p"""
    w, X_ = Fr(x / p).limit_denominator(10 ** 6), Fr(x).limit_denominator(10 ** 6)
    def ga(u): r = (1 + fq(X_) * u).sqrt(); dr = fq(X_) / (2 * r); W = fq(w); s, c = (W * u).sin_cos(); return r * c, r * s, dr * c - r * W * s, dr * s + r * W * c
    return Piece("constant pitch", lambda u: np.sqrt(1 + float(X_) * u) * np.exp(1j * float(w) * u), ga)


OFFS = {"pi": ["1"], "2pi/3": ["2/3"], "pi/2": ["1/2"], "one arm": []}


def exits_mode(N, laws):
    ok = True; only = [a[4:] for a in laws if a.startswith("off=")]; laws = [a for a in laws if not a.startswith("off=")]
    for law in laws:
        for nm, off in OFFS.items():
            if only and nm not in only: continue
            pk = make(law, N, [Fr(o) for o in off]); p1 = float(pk.law["dP"](pk.t1)); xm = .45 if law == "affine" else .7
            E = [own(pk, xm), const_pitch(pk, p1, .7), line(0, ".5"), line(Fr(1, 3), 1), line(Fr(-1, 3), 1), circle_arc(1, 1), ellipse_arc(Fr(6, 5), -1), const_pitch(pk, -p1, .7)]; row = []; cc = 0; nh = 0
            for pc in E: H = hits(pk, pc, h=.6); c = sum(certify_hit(pk, pc, q) is not None for q in H[:3]); nh += min(3, len(H)); cc += c; row.append(len(H))
            print("  N = %s %-8s offset %-7s own law %4d | pitch frozen %4d | radial %4d | +60 %4d | -60 %4d | circle r=1 %4d | ellipse 1.2 %4d | reversed %4d ;  certified %d of %d tried" % ((N, law, nm) + tuple(row) + (cc, nh)), flush=True)
            ok &= all(row[2:]) if N >= 3 else True
    print("  every exit other than the first two is met by a square in all cases:", ok); return True


def channel(N, law, nm, cols=100, xmax=None):
    """gaps of the barrier points in the phase relative to the arm's own law"""
    pk = make(law, N, [Fr(o) for o in OFFS[nm]]); xmax = xmax or (.47 if law == "affine" else .74); xs = np.linspace(xmax / cols, xmax, cols); per = pi if nm == "pi" else 2 * pi; reach = [(-1e-9, 1e-9)]; rows = []
    for x in xs:
        r = math.sqrt(1 + x); own_ = float(pk.law["Phi"](np.array(1 + x))) - pk.t1
        H = hits(pk, Piece("c", lambda u: r * np.exp(1j * per * u), None), h=.6); d = np.sort(np.mod([per * q["u"] - own_ for q in H], per)); full = not len(d)
        if full: print("   x = %.3f: no barrier point on this circle: free from here" % x); break
        g = list(zip(d, np.append(d[1:], d[0] + per))); g = [(a + k * per, b + k * per) for a, b in g for k in (-2, -1, 0, 1)]
        new = sorted({(a, b) for a, b in g for c, e in reach if a < e and c < b}); 
        if not new: print("   x = %.3f: NO phase reachable: the channel ends here, every continuation meets a square" % x); break
        lo, hi = new[0][0], new[-1][1]; reach = new; rows.append((x, lo, hi, len(new), len(d), max(b - a for a, b in g)))
        if hi - lo >= per: print("   x = %.3f: all phases reachable" % x); break
    for r in rows[::max(1, len(rows) // 9)] + rows[-1:]: print("   x = %.3f: reachable phases (relative to the own law) [%+.4f, %+.4f] of %.2f, %d gaps; %d barrier points, largest gap %.3f" % (r[0], r[1], r[2], per, r[3], r[4], r[5]))
    return True


def pitch(N, laws=()):
    for law in laws or ("fermat", "log", "affine", "steep", "speed", "quartic"):
        pk = make(law, N, [Fr(1)]); f = lambda r: float(pk.law["dP"](np.array(float(pk.law["Phi"](np.array(r)))))); res = []; p1 = f(1.)
        # near the outer end: rho1, rho3 ~ 1, rho2 = 1 - x: the forced pitch 2 p(1) - p(1 - x)
        for k in np.linspace(.4, 1.8, 57): res.append((len(hits(pk, const_pitch(pk, k * p1, .2), h=.7)), k))
        m = min(res)[0]; print("  N = %s %-8s exits rho = 1 .. 1.2 of constant pitch k p(1): fewest squares %d at k in %s; (2p(1)-p(0.9))/p(1) = %.3f, own law p(1.1)/p(1) = %.3f; k = 0.7: %d, k = 1.4: %d"
              % (N, law, m, [round(float(k), 3) for n, k in res if n == m], (2 * p1 - f(.9)) / p1, f(1.1) / p1, min(res, key=lambda q: abs(q[1] - .7))[0], min(res, key=lambda q: abs(q[1] - 1.4))[0]), flush=True)
    return True


if __name__ == "__main__":
    a = sys.argv[1:]; ok = controls(); pk = make("fermat", 3, [Fr(1)]); n = len(hits(pk, own(pk, .7), h=.6)); print("control: Fermat annulus, own continuation: %d squares" % n); ok &= n == 0
    finish({"exits": lambda: exits_mode(Fr(a[1]), a[2:] or ["fermat", "log", "affine", "steep", "speed", "quartic"]), "channel": lambda: channel(Fr(a[1]), a[2], a[3]), "pitch": lambda: pitch(Fr(a[1]), a[2:])}[a[0]]() and ok)
