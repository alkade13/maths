"""A pure logarithmic spiral that is a relation avoiding origin path in Hugelmeyer's sense and has sigma = -1.

Hugelmeyer (arXiv:2301.01340): an origin path p(t) = (e1(t), e2(t)) in C^2 avoids the square relation if the closed-up curve
formed by e1 and e2 never contains the four vertices of a square e1, e2, S2 = e2 + i(e2 - e1), S1 = e1 + i(e2 - e1).
Here p(t) = (z1, z2) e^{-(a - i) t}, t real.  In the coordinates h(v) = arg v + ln|v|/a (constant on the spirals r = e^{-a theta}),
the traces of e1 and e2 are the full spirals h = h1 and h = h2 modulo 2 pi.  So everything is decided by the four numbers
h(e1), h(e2), h(S1), h(S2) modulo 2 pi, which this script encloses in interval arithmetic (mpmath.iv):

 (1) h1 != h2: e1, e2 are embedded, disjoint and together with 0 form an embedded curve K through 0;
 (2) h(S1), h(S2) are not h1, h2: the path p avoids the square relation (S1, S2 are never on K at the same time - here never at all);
 (3) the winding numbers of the loop  e1(t) (t from 0 to oo), 0, e2(t) (t from oo to 0), segment e2(0) -> e1(0)
     about S1(0) and S2(0) are computed by counting certified crossings with rays; sigma = (-1)^n1 = (-1)^n2 = -1.
"""
import json, os, sys
from mpmath import iv, mpf

iv.dps = 30
HERE = os.path.dirname(os.path.abspath(__file__))
TP = 2 * iv.pi


def cis(x): return iv.cos(x), iv.sin(x)


def arg(x, y):
    """Enclosure of the argument of a small box that avoids 0, by an arctangent after rotating by a multiple of pi/2."""
    mx, my = x.mid, y.mid
    if abs(mx) >= abs(my): b = iv.atan(y / x) if hasattr(iv, "atan") else None; off = iv.mpf(0) if mx > 0 else iv.pi
    else: b = -iv.atan(x / y) if hasattr(iv, "atan") else None; off = iv.pi / 2 if my > 0 else -iv.pi / 2
    return b + off


def atan(t):
    """Enclosure of arctan on a narrow interval |t| <= 1.01 by the mean value theorem (derivative in [0,1])."""
    from mpmath import mp, atan as at
    mp.dps = 40
    m = mpf(t.mid); r = (mpf(t.b) - mpf(t.a)) + mpf(10) ** -28
    c = at(m); return iv.mpf([c - r, c + r])


if not hasattr(iv, "atan"): iv.atan = atan


def example(a, psi, u):
    a, psi, u = iv.mpf(a), iv.mpf(psi), iv.mpf(u)
    pt = lambda p, w: tuple(iv.exp(w) * c for c in cis(p - w / a))
    e1, e2 = pt(iv.mpf(0), -u), pt(psi, iv.mpf(0))
    d = e2[0] - e1[0], e2[1] - e1[1]
    S1, S2 = (e1[0] - d[1], e1[1] + d[0]), (e2[0] - d[1], e2[1] + d[0])
    h = lambda v: arg(*v) + iv.log(v[0] ** 2 + v[1] ** 2) / (2 * a)

    def mod(x):
        k = int(mpf((x / TP).mid) // 1); return x - k * TP
    H = [mod(h(v)) for v in (e1, e2, S1, S2)]
    H[0] = iv.mpf(0) if abs(mpf(H[0].mid)) < 1e-9 or abs(mpf(H[0].mid) - 2 * mpf(iv.pi.mid)) < 1e-9 else H[0]
    inside = all(mpf(x.b) < mpf(psi.a) and mpf(x.a) > 0 for x in H[2:])          # both strictly between the arms
    outside = all(mpf(x.a) > mpf(psi.b) and mpf(x.b) < mpf(TP.a) for x in H[2:])

    def winding(p):
        """Winding number of the loop about p, by signed crossings with the ray from p away from 0."""
        P = arg(*p); r = iv.sqrt(p[0] ** 2 + p[1] ** 2); lp = iv.log(r); n = 0
        for ph, w0, sgn in ((iv.mpf(0), -u, 1), (psi, iv.mpf(0), -1)):
            # points of the arm at argument P + 2 pi k: ln radius w = a (ph - P - 2 pi k); on the arm iff w <= w0; crossing iff w > ln|p|
            for k in range(-40, 41):
                w = a * (ph - P - k * TP)
                if mpf(w.a) > mpf(lp.b) and mpf(w.b) < mpf(w0.a): n += sgn        # inwards the argument increases
                elif mpf(w.b) < mpf(lp.a) or mpf(w.a) > mpf(w0.b): pass
                else: raise ArithmeticError("undecided crossing")
        # segment e2 -> e1 against the ray {p s : s >= 1}
        cr = lambda z, w: z[0] * w[1] - z[1] * w[0]
        c2, c1 = cr(p, e2), cr(p, e1)
        if mpf((c1 * c2).a) > 0: return n
        assert mpf((c1 * c2).b) < 0
        t = c2 / (c2 - c1); z = e2[0] - t * d[0], e2[1] - t * d[1]
        s = (z[0] * p[0] + z[1] * p[1]) / r ** 2
        if mpf(s.b) < 1: return n
        assert mpf(s.a) > 1
        return n + (1 if mpf(c1.a) > 0 else -1)
    return dict(a=str(mpf(a.mid))[:8], psi=str(mpf(psi.mid))[:8], u=str(mpf(u.mid))[:8], h=[[float(mpf(x.a)), float(mpf(x.b))] for x in H],
                between_the_arms=inside, in_the_other_sector=outside, avoids_square_relation=inside or outside,
                winding=[winding(S1), winding(S2)])


if __name__ == "__main__":
    R = [example("0.2", "2.37", "0.2972"), example("0.25", "2.37", "0.4256"), example("0.2", "2.89", "0.4556"),
         example("0.5", "2.37", "0.3")]
    for r in R: print(r)
    ok = all(r["avoids_square_relation"] and all(w % 2 for w in r["winding"]) for r in R[:3])
    json.dump(R, open(os.path.join(HERE, "data", "hugelmeyer_path.json"), "w"), indent=1)
    print("PASS" if ok else "FAIL"); sys.exit(not ok)
