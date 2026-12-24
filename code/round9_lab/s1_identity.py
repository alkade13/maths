"""s1_identity: the relation (B) for squares with three vertices on Fermat's spiral, symbolically and in ball arithmetic.

Square z_k = m + i^k v, rho_k = |z_k|^2, w = (v/m)^2, W(z) = arg z - |z|^2 (c = 1), z_1, z_2, z_3 on F.  Then
 (1) rho_1 + rho_3 = rho_2 + rho_4,  z_1 z_3 = m^2 + v^2,  z_2 z_4 = m^2 - v^2;
 (B) W(z_4) = arg((1-w)/(1+w)) mod pi;
 (T) tan W(z_4) = -2 Im w/(1-|w|^2) = e (rho_4-rho_2)(rho_3-rho_1) / ((rho_1+rho_3) sqrt(4 rho_1 rho_3 - (rho_4-rho_2)^2)),
     z_4 = m + v, z_1 = m + iv, z_3 = m - iv;  e = -1 if |v| < |m|, e = +1 if |v| > |m|.
 For rho_1, rho_3 -> T and rho_4 = (1+x)T this is |tan W| ~ x |rho_3-rho_1|/(4 pi N sqrt(1-x^2)), T = 2 pi N.
python3 s1_identity.py    controls, computer algebra, 160-bit balls on certified squares for N = 1, 2, 5, 10.   ~20 s"""
from s1_lib import *
import sympy as sp


def symbolic():
    a, b, c, d = sp.symbols("a b c d", real=True); m, v = a + sp.I * b, c + sp.I * d; z = [m + v, m + sp.I * v, m - v, m - sp.I * v]          # z[0] = z_4
    ab2 = lambda u: sp.expand(u * sp.conjugate(u)); r = [ab2(u) for u in z]; ok = sp.expand(r[1] + r[3] - r[0] - r[2]) == 0
    ok &= sp.expand(z[1] * z[3] - m ** 2 - v ** 2) == 0 and sp.expand(z[2] * z[0] - m ** 2 + v ** 2) == 0
    # tan of arg((1-w)/(1+w)): (m^2-v^2) conj(m^2+v^2)
    p = sp.expand((m ** 2 - v ** 2) * sp.conjugate(sp.expand(m ** 2 + v ** 2))); re, im = p.as_real_imag(); M, V = a * a + b * b, c * c + d * d
    ok &= sp.expand(re - (M ** 2 - V ** 2)) == 0
    ok &= sp.expand(im - sp.expand((r[0] - r[2]) * (r[3] - r[1])) * sp.Rational(-1, 4)) == 0
    ok &= sp.expand((r[1] + r[3]) / 2 - (M + V)) == 0 and sp.expand((4 * r[1] * r[3] - (r[0] - r[2]) ** 2) / 16 - (M - V) ** 2 / 4) == 0
    print("symbolic: (1), Re = |m|^4-|v|^4, Im = -(rho4-rho2)(rho3-rho1)/4, 4 rho1 rho3-(rho4-rho2)^2 = 4(|m|^2-|v|^2)^2:", ok); return bool(ok)


def balls():
    ok = True; n = 0; worst = 0.; neg = 0
    for N in (1, 2, 5, 10):
        pk = Fermat(N)
        for pc in (line(0), line(Fr(1, 4)), ellipse_arc(Fr(11, 10), -1)):
            for q in hits(pk, pc, h=.6, first=12)[:12]:
                r = certify_hit(pk, pc, q)
                if not r: continue
                e = arb(0, r["rad"]); z4 = pc.arb(pk)(arb(r["u"]) + arb(0, 1e-12)); f = pk.arb_arm(0); P = [z4[:2]] + [f(arb(s) + arb(0, 1e-12))[:2] for s in r["par"]]
                rho = [x * x + y * y for x, y in P]; m = [sum(p[k] for p in P) / 4 for k in (0, 1)]; v = [P[0][k] - m[k] for k in (0, 1)]
                W = lambda p, rh: arb.atan2(p[1], p[0]) - rh
                mm = (m[0] ** 2 - m[1] ** 2, 2 * m[0] * m[1]); vv = (v[0] ** 2 - v[1] ** 2, 2 * v[0] * v[1])
                A, B = (mm[0] - vv[0], mm[1] - vv[1]), (mm[0] + vv[0], mm[1] + vv[1]); rhs = arb.atan2(A[1] * B[0] - A[0] * B[1], A[0] * B[0] + A[1] * B[1])
                t = (W(P[0], rho[0]) - rhs) / PI(); k = round(float(t)); good = (t - k).contains(0) and float((t - k).rad()) < 1e-6
                small = float(m[0] ** 2 + m[1] ** 2) > float(v[0] ** 2 + v[1] ** 2); d = rho[0] - rho[2]
                T = (-1 if small else 1) * d * (rho[3] - rho[1]) / ((rho[1] + rho[3]) * (4 * rho[1] * rho[3] - d * d).sqrt()); L = W(P[0], rho[0]).tan()
                good2 = L.overlaps(T) and float(T.rad()) < 1e-4 * (1 + abs(float(T))); worst = max(worst, float(abs(L - T).upper()) / (1 + abs(float(T)))); neg += not L.overlaps(T + 1e-2 * (1 + abs(float(T))))
                ok &= good and good2; n += 1
    print("balls: %d certified squares, (B) and (T) hold on all: %s (largest relative difference bound %.1e); control, right side shifted by 1%%: refused %d of %d" % (n, ok, worst, neg, n)); return ok and neg == n and n > 60


if __name__ == "__main__":
    ok = controls(); ok &= symbolic(); ok &= balls(); finish(ok)
