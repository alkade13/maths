"""Explicit, certified form of the lemma on opposite sides of a small square (Lemma lem:chords).

Outer side: midpoint at distance 1 from the centre 0, length s, angle zeta to the circle.  sigma0, sigma2 = slopes -dr/dtheta of
the chords formed by the outer and the inner side.  CLAIM: 0 < zeta <= s/4 and 0 < s <= 7/20 imply sigma0 > sigma2.
Proof: h(s,z) = (sigma0 - sigma2)/(s sin zeta), zeta = z s, 0 <= z <= 1/4, is analytic in the disc |s| <= r = 1/2 (checked by a
cover with balls); its Taylor coefficients up to order NT are exact polynomials in z over Q; the tail is bounded by Cauchy's
estimate with sup |h| on |s| = r; then h/s^2 > 0 by branch and bound.  No float enters.
Controls: the claim with zeta = 0.35 s (above 1/sqrt 12) must fail, and the leading term must be s^2 (1/12 - z^2)."""
import sys
from flint import acb, arb, arb_poly, fmpq, fmpq_poly, ctx
from exp23_controls import box, controls, finish, PI

ctx.prec = 160
NT = 22
R0 = arb(1) / 2


# ---------- power series in s with coefficients in Q[z]
def ps(*c): return list(map(fmpq_poly, c)) + [fmpq_poly(0)] * (NT + 2 - len(c))
def add(a, b, t=1): return [x + y * t for x, y in zip(a, b)]
def scal(a, t): return [x * t for x in a]
def mul(a, b):
    n = len(a); c = [fmpq_poly(0)] * n
    for i, x in enumerate(a):
        if x != 0:
            for j in range(n - i): c[i + j] += x * b[j]
    return c
def inv(a):
    c0 = a[0]; assert c0.degree() == 0
    q = 1 / c0[0]; b = [fmpq_poly([q])]
    for n in range(1, len(a)): b.append(-sum((a[i] * b[n - i] for i in range(1, n + 1)), fmpq_poly(0)) * q)
    return b
def sqrt1(a):
    assert a[0] == 1
    b = [fmpq_poly(1)]
    for n in range(1, len(a)): b.append((a[n] - sum((b[i] * b[n - i] for i in range(1, n)), fmpq_poly(0))) * fmpq(1, 2))
    return b
def atq(x):
    """atan(x)/x for a series x without constant term"""
    assert x[0] == 0
    x2 = mul(x, x); r = ps(0); pw = ps(1); k = 0
    while 2 * k <= NT + 2:
        r = add(r, pw, fmpq((-1) ** k, 2 * k + 1)); pw = mul(pw, x2); k += 1
    return r


def taylor():
    S = ps(0, 1); one = ps(1); half = scal(S, fmpq(1, 2)); h2 = mul(half, half)
    Z = fmpq_poly([0, 1]); fac = fmpq(1); c = ps(0); d = ps(0)
    for n in range(NT + 2):
        if n: fac /= n
        (c if n % 2 == 0 else d)[n] = Z ** n * fac * (-1) ** (n // 2)
    hd = mul(half, d)
    def lam(D2, cn, w):                                       # w = D * sin of the angle, cn = D * cos of the angle
        ra, rb = sqrt1(add(add(D2, mul(half, w), 2), h2)), sqrt1(add(add(D2, mul(half, w), -2), h2))
        ia, ib = inv(add(D2, mul(half, w), -1)), inv(add(D2, mul(half, w)))
        xa, xb = mul(mul(half, cn), ia), mul(mul(half, cn), ib)
        ang = add(mul(mul(cn, ia), atq(xa)), mul(mul(cn, ib), atq(xb)))
        return scal(inv(mul(add(ra, rb), ang)), 4)
    L0 = lam(one, c, d)
    D2 = add(add(one, mul(S, c), -2), mul(S, S))
    L2 = lam(D2, add(c, S, -1), d)
    g = add(L0, L2, -1)
    assert g[0] == 0
    return g[1:NT + 2]                                       # h = (L0 - L2)/s, orders 0..NT


# ---------- the same function on complex balls
def right(x):
    """x avoids (-oo, 0]"""
    return bool(x.real > 0) or bool(x.imag > 0) or bool(x.imag < 0)
def at_ball(x):
    m = abs(x).upper()
    if bool(m < arb("0.5")):                                  # 1 - x^2/3 + ... with the tail of the series
        y, r = x * x, acb(0)
        for k in range(9, -1, -1): r = r * (-y) + arb(1) / (2 * k + 1)
        e = arb(0, (m ** 20 / 21 / (1 - m * m)).upper()); return r + acb(e, e)
    assert right(1 + x * x) and not x.contains(0); return x.atan() / x
def lam_ball(s, c, d, D2, cn):
    h = s / 2; ra, rb = D2 + 2 * h * d + h * h, D2 - 2 * h * d + h * h
    assert right(ra) and right(rb)
    a, b = D2 - h * d, D2 + h * d
    assert not a.contains(0) and not b.contains(0)
    den = (ra.sqrt() + rb.sqrt()) * (cn / a * at_ball(h * cn / a) + cn / b * at_ball(h * cn / b))
    assert not den.contains(0)
    return 4 / den
def g_ball(s, z):
    zt = s * z; c, d = zt.cos(), zt.sin()
    return lam_ball(s, c, d, acb(1), c) - lam_ball(s, c, d, 1 - 2 * s * c + s * s, c - s)


def analytic(nz=5):
    """cover of the disc |s| <= R0 by balls; adaptive"""
    cnt = 0
    for i in range(nz):
        z = box(arb(i) / nz / 4, arb(i + 1) / nz / 4); st = [(-R0, R0, -R0, R0, 0)]
        while st:
            a, b, c, d, dep = st.pop(); s = acb(box(a, b), box(c, d)); cnt += 1
            if bool(abs(s) > R0): continue
            try: g_ball(s, z); continue
            except AssertionError:
                if dep > 24: return None
            m, n = ((a + b) / 2).mid(), ((c + d) / 2).mid()
            if dep % 2: st += [(a, m, c, d, dep + 1), (m, b, c, d, dep + 1)]
            else: st += [(a, b, c, n, dep + 1), (a, b, n, d, dep + 1)]
    return cnt


def sup_circle(target=arb(1)):
    """rigorous upper bound <= target/R0 for |h| on |s| = R0; half circle by symmetry; adaptive"""
    m = arb(0); n = 0
    st = [(arb(0), arb(1) / 4, arb(k) / 64, arb(k + 1) / 64, 0) for k in range(32)]
    while st:
        a, b, c, d, dep = st.pop(); z, t = box(a, b), box(c, d); n += 1
        s = acb(R0 * (2 * PI() * t).cos(), R0 * (2 * PI() * t).sin())
        try: v = abs(g_ball(s, z)).upper()
        except AssertionError: v = target * 2
        if bool(v <= target): m = m.max(v); continue
        assert dep < 30
        e, f = ((a + b) / 2).mid(), ((c + d) / 2).mid()
        st += [(a, b, c, f, dep + 1), (a, b, f, d, dep + 1)] if dep % 3 else [(a, e, c, d, dep + 1), (e, b, c, d, dep + 1)]
    return (m / R0).upper(), n


def positive(co, B, zlo, zhi, smax=arb(7) / 20):
    """h/s^2 > 0 on 0 <= s <= smax, zlo <= z <= zhi"""
    st = [(arb(0), smax, zlo, zhi, 0)]; n = 0
    while st:
        a, b, c, d, dep = st.pop(); s, z = box(a, b), box(c, d); n += 1
        v = arb(0)
        for k in range(NT, 1, -1): v = v * s + co[k](z)
        q = (b / R0).upper(); tail = B * q ** (NT + 1) / (1 - q) / b ** 2          # sum_{n>NT} B (s/R0)^n / s^2, increasing in s
        if bool(v - tail > 0): continue
        if dep > 30 or bool(v.upper() < 0): return False, n
        m, l = ((a + b) / 2).mid(), ((c + d) / 2).mid()
        st += [(a, m, c, d, dep + 1), (m, b, c, d, dep + 1)] if dep % 2 else [(a, b, c, l, dep + 1), (a, b, l, d, dep + 1)]
    return True, n


def main():
    co = taylor(); ca = [arb_poly(c) for c in co]
    lead = co[0] == 0 and co[1] == 0 and co[2] == fmpq_poly([fmpq(1, 12), 0, -1])
    print("orders 0, 1 vanish and order 2 = s^2 (1/12 - z^2):", lead)
    cnt = analytic(); print("analytic in the disc |s| <= 0.5, balls:", cnt)
    B, n = sup_circle(); print("sup |h| on the circle <=", B.str(6), "balls", n)
    ok, n = positive(ca, B, arb(0), arb(1) / 4); print("h > 0 for 0 < s <= 0.35, 0 <= zeta <= s/4:", ok, "boxes", n)
    bad, _ = positive(ca, B, arb("0.34"), arb("0.35")); print("control, zeta ~ 0.35 s must fail:", not bad)
    # control: direct evaluation at one point agrees with the Taylor polynomial
    s, z = arb("0.2"), arb("0.2"); v = arb(0)
    for k in range(NT, -1, -1): v = v * s + ca[k](z)
    w = (g_ball(acb(s), z) / s).real; c2 = bool(abs(v - w) < B * (s / R0) ** (NT + 1) * 2); print("control, direct value:", w.str(12), v.str(12), c2)
    r = lead and cnt is not None and ok and not bad and c2
    print("explicit chord lemma:", "certified" if r else "FAILED"); return r


if __name__ == "__main__":
    finish(controls() and main())
