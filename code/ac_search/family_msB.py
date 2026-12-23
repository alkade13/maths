#!/usr/bin/env python3
"""Parametric certificate generator for

   Theorem.  For every n >= 3,  MS(n, y x y x^-1 y^-2)
             = <x,y | x^-1 y^n x y^-(n+1), x^-1 y x y x^-1 y^-2>
   is AC-equivalent to AK(n) = <x,y | xyxy^-1x^-1y^-1, x^n y^-(n+1)>.

The canonical path was found by the sublevel engine for n = 3..6 (3n+3 rotation-product
steps, bottleneck total length 4n+5), generalised by hand, and expanded to elementary
moves by emit_cert.bridge; the elementary sequence below is the resulting uniform
template.  It has 12n + 28 elementary moves (AC1/AC2/AC3 only).

  family_msB.py N [OUT.json]     -- emit the certificate for n = N
"""
import json
import sys


def P(c, k):
    return c * k


def moves_for(n):
    assert n >= 3
    m = []
    # Phase A: r1 -> x y X y^(n-1) X Y^(n-1) (up to conjugacy), r0 -> x y^n X Y x Y^(n-1)
    m += [["AC1", 0], ["AC2", 1, 0, "R"], ["AC1", 0], ["AC3", 1, "Yx"], ["AC3", 1, "X"],
          ["AC2", 0, 1, "R"], ["AC3", 0, P("Y", n - 1) + "x"], ["AC3", 0, P("y", n - 1) + "XY"],
          ["AC3", 1, "Y"]]
    # Phase B: r0 runs through x^k Y^(n-1) x y^(n+1-k) X Y, k = 2..n
    for k in range(1, n):
        m += [["AC2", 0, 1, "R"], ["AC3", 0, P("Y", n - 1) + "xy"],
              ["AC3", 0, P("y", n - 1 - k) + "XY" + P("x", k)]]
    # Phase C: r1 -> x^(n+1) Y^n, then r1 -> braid relator
    m += [["AC2", 1, 0, "R"], ["AC3", 1, "x"], ["AC3", 0, "xy"], ["AC1", 0], ["AC2", 1, 0, "R"],
          ["AC1", 0], ["AC3", 1, P("x", n) + P("Y", n - 1)], ["AC3", 1, "x"]]
    # Phase D: n-1 braid steps on r0
    for _ in range(n - 1):
        m += [["AC1", 1], ["AC2", 0, 1, "R"], ["AC1", 1], ["AC3", 0, "Y"]]
    m += [["AC3", 0, P("x", n - 1)], ["AC3", 1, "yxYXY"]]
    # Phase E: n further braid steps
    for k in range(n):
        g = P("x", n - 1 - k) + "y" + P("X", n - 1) + P("y", k) if k < n - 1 else P("X", n - 1) + P("y", n - 1)
        m += [["AC1", 1], ["AC2", 0, 1, "R"], ["AC1", 1], ["AC3", 0, "XYx"], ["AC3", 0, g]]
    # Phase F: finish at AK(n)
    m += [["AC3", 1, "xYXYx"], ["AC1", 1], ["AC2", 0, 1, "R"], ["AC1", 1], ["AC3", 0, "XYxy"],
          ["AC2", 0, 1, "R"], ["AC1", 1], ["AC2", 1, 0, "R"], ["AC3", 1, "YXyxyX"], ["AC1", 1],
          ["AC2", 0, 1, "R"], ["AC3", 0, "y" + P("X", n) + P("y", n)], ["AC1", 1], ["AC1", 0],
          ["AC3", 0, "xy"], ["AC3", 1, P("x", n) + "Y"]]
    assert len(m) == 12 * n + 28
    return m


def cert(n):
    initial = ["X" + P("y", n) + "x" + P("Y", n + 1), "XyxyXYY"]
    target = ["xyxYXY", P("x", n) + P("Y", n + 1)]
    return {"kind": "moves", "name": "MS(%d, y x y x^-1 y^-2) ~AC AK(%d)" % (n, n),
            "generators": "xy", "initial": initial, "target": target,
            "target_match": "exact", "claimed_class": "AC", "moves": moves_for(n)}


if __name__ == "__main__":
    n = int(sys.argv[1])
    c = cert(n)
    out = open(sys.argv[2], "w") if len(sys.argv) > 2 else sys.stdout
    json.dump(c, out)
