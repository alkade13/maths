"""Squares on SMOOTH two-armed Fermat coils: arms r^2 = 1 - u/(2 pi N), arguments u and u + psi (0 <= u <= 2 pi N), joined at 0.

Polygon counts are not reliable here (a coarse polygon has many small squares that the smooth coil does not have), so
 1. the exact finder proposes squares on a polygon,
 2. Newton's method moves them to the smooth coil (floating point; the number of distinct limits is only a diagnostic),
 3. the largest limit is CERTIFIED with the Krawczyk test in interval arithmetic: the coil really has a square there.
A row with certified_side = 0 means "none found", not "none exists".

    python3 coil_scan.py            -> data/coil_scan.csv
"""
import cmath, csv, json, math, os, subprocess
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from mpmath import iv, mpf
import families as fam
from run import BIN, DATA, WORK

iv.dps = 30


def polygon(N, psi, per):
    m, U = int(N * per), 2 * math.pi * N
    r = lambda k: math.sqrt(1 - k / m)
    a = [r(k) * cmath.exp(1j * U * k / m) for k in range(m + 1)]
    b = [r(k) * cmath.exp(1j * (U * k / m + psi)) for k in range(m - 1, -1, -1)]
    q = 24                                               # closing path outside the unit disc; its squares are ignored
    c = [(1 + .3 * math.sin(math.pi * j / q)) * cmath.exp(1j * (psi + (2 * math.pi - psi) * j / q)) for j in range(1, q)]
    return a + b + c, m


def newton(N, psi, arm, u):
    """Square v4 - v1 = i (v2 - v1), v3 = v2 + v4 - v1 with v_j on arm arm[j]."""
    U, u = 2 * math.pi * N, np.array(u, float)
    for _ in range(40):
        if u.min() <= 0 or u.max() >= U * (1 - 1e-9):
            return None
        r = np.sqrt(1 - u / U)
        v = r * np.exp(1j * (u + psi * arm))
        d = v * (1j - 1 / (2 * U * r * r))
        F = [v[3] - v[0] - 1j * (v[1] - v[0]), v[2] - v[1] - v[3] + v[0]]
        J = np.array([[(-1 + 1j) * d[0], -1j * d[1], 0, d[3]], [d[0], -d[1], d[2], -d[3]]])
        A, b = np.vstack([J.real, J.imag]), np.array([z.real for z in F] + [z.imag for z in F])
        try:
            s = np.linalg.solve(A, b)
        except np.linalg.LinAlgError:
            return None
        u = u - np.clip(s, -.05, .05)
        if abs(s).max() < 1e-14:
            break
    return (u, abs(v[1] - v[0]), np.linalg.inv(A)) if abs(s).max() < 1e-10 else None


def krawczyk(N, psi, arm, u, Y, rad=1e-9):
    """Interval proof that the box u +- rad contains parameters of a non-degenerate square of the coil."""
    U = 2 * iv.pi * iv.mpf(str(N))
    psi = iv.mpf(str(psi))

    def FJ(x):
        v, d = [], []
        for j in range(4):
            r2 = 1 - x[j] / U
            assert r2.a > 0 and x[j].a > 0
            r, a = iv.sqrt(r2), x[j] + psi * int(arm[j])
            c, s = r * iv.cos(a), r * iv.sin(a)
            k = 1 / (2 * U * r2)
            v.append((c, s))
            d.append((-s - k * c, c - k * s))
        z = iv.mpf(0)
        # real parts of the two equations, then the imaginary parts;  i(x + iy) = -y + ix
        F = [v[3][0] - v[0][0] + v[1][1] - v[0][1], v[2][0] - v[1][0] - v[3][0] + v[0][0],
             v[3][1] - v[0][1] - v[1][0] + v[0][0], v[2][1] - v[1][1] - v[3][1] + v[0][1]]
        J = [[-d[0][0] - d[0][1], d[1][1], z, d[3][0]], [d[0][0], -d[1][0], d[2][0], -d[3][0]],
             [-d[0][1] + d[0][0], -d[1][0], z, d[3][1]], [d[0][1], -d[1][1], d[2][1], -d[3][1]]]
        return F, J, v

    m = [iv.mpf(mpf(float(t))) for t in u]
    X = [iv.mpf([mpf(float(t)) - mpf(rad), mpf(float(t)) + mpf(rad)]) for t in u]
    try:
        F, (_, J, v) = FJ(m)[0], FJ(X)
    except AssertionError:
        return None
    Y = [[iv.mpf(mpf(float(y))) for y in row] for row in Y]
    for i in range(4):
        k = m[i] - sum(Y[i][j] * F[j] for j in range(4))
        for l in range(4):
            e = (1 if i == l else 0) - sum(Y[i][j] * J[j][l] for j in range(4))
            k += e * (X[l] - m[l])
        if not (k.a > X[i].a and k.b < X[i].b):
            return None
    s2 = (v[1][0] - v[0][0]) ** 2 + (v[1][1] - v[0][1]) ** 2
    return float(iv.sqrt(s2).a) if s2.a > 0 else None


def job(x):
    N, psi, per = x
    z, m = polygon(N, psi, per)
    P, _ = fam.curves.to_int(z)
    path = os.path.join(WORK, f"coil_{N}_{psi}_{per}.txt")
    with open(path, "w") as fh:
        fh.writelines(f"{a} {b}\n" for a, b in P)
    d = json.loads(subprocess.run([BIN, path, "--json", "--threads", "1", "--top", "100000000"], capture_output=True, text=True, check=True).stdout)
    assert d["simple"] and len(P) == len(z)
    on = [s for s in d["squares"] if max(s["edges"]) < 2 * m]
    U, found = 2 * math.pi * N, {}
    for s in on:
        arm, u = [], []
        for e, t in zip(s["edges"], s["t"]):
            a, b = map(int, str(t).split("/")) if "/" in str(t) else (float(t), 1)
            p = e + a / b
            arm.append(int(p > m))
            u.append((p if p <= m else 2 * m - p) * U / m)
        r = newton(N, psi, np.array(arm), u)
        if r and r[1] > 1e-6:
            found[(tuple(arm), tuple(np.round(r[0], 6)))] = r
    side = 0
    for (arm, _), (u, s, Y) in sorted(found.items(), key=lambda f: -f[1][1]):
        side = krawczyk(N, psi, arm, u, Y) or 0
        if side:
            break
    return dict(turns=N, psi=psi, per_turn=per, squares_of_polygon=len(on), newton_limits=len(found), certified_side=f"{side:.6f}")


if __name__ == "__main__":
    os.makedirs(WORK, exist_ok=True)
    J = [(N, psi, per) for N, per in ((.5, 256), (.75, 256), (1, 192), (1.25, 192), (1.5, 128), (2, 128), (3, 96), (4, 64))
         for psi in (.1, .3, .6, 1, 1.5, 2, 2.5, 3, math.pi)]
    with ProcessPoolExecutor(4) as ex:
        R = list(ex.map(job, sorted(J, key=lambda j: -j[0])))
    R.sort(key=lambda r: (r["turns"], r["psi"]))
    with open(os.path.join(DATA, "coil_scan.csv"), "w", newline="") as fh:
        w = csv.DictWriter(fh, R[0].keys())
        w.writeheader()
        w.writerows(R)
    for r in R:
        print(*r.values())
    print("certified:", sum(float(r["certified_side"]) > 0 for r in R), "of", len(R))
