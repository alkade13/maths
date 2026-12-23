#!/usr/bin/env python3
"""Parametric certificate generator for

   Theorem.  For every n >= 2,  MS(n, y^-1 x^2 y^-1) = <x,y | x^-1 y^n x y^-(n+1), x^-1 y^-1 x^2 y^-1>
   is AC-equivalent to AK(n) = <x,y | xyxy^-1x^-1y^-1, x^n y^-(n+1)>.

The move template was extracted from engine-found paths for n = 2..6 and is uniform in n.
It uses 4n + 14 elementary moves (AC1/AC2/AC3 only).  The same sequence, read as
identities in an arbitrary group, is formalised in formal/AndrewsCurtis.lean
(theorem `ms_equiv_ak`).

  family_ms_ak.py N [OUT.json]     -- emit the certificate for n = N
"""
import json
import sys


def P(c, k):
    return c * k


def moves_for(n):
    assert n >= 2
    y, Y, x, X = "y", "Y", "x", "X"
    m = []
    # M1:  r1 <- (yx) . r1 . (X Y^n x) r0 (x^-1 y^n x) ... realised as below
    m += [["AC3", 0, X + P(Y, n) + x], ["AC2", 1, 0, "R"], ["AC3", 1, y + x]]
    # M2
    m += [["AC3", 1, X], ["AC3", 0, P(Y, n) + x + P(y, n + 1)], ["AC1", 0], ["AC2", 1, 0, "R"],
          ["AC1", 0], ["AC3", 1, P(y, n + 1) + X]]
    # M3  (r0 becomes the braid relator  YXyxyX)
    m += [["AC3", 1, P(Y, n - 1) + x + y], ["AC1", 1], ["AC2", 0, 1, "R"], ["AC1", 1],
          ["AC3", 0, P(y, n) + X]]
    # M4  (r1 becomes  y^(n-2) x Y^n x^2 Y X)
    m += [["AC3", 1, X + P(y, n) + X], ["AC1", 0], ["AC2", 1, 0, "R"], ["AC1", 0], ["AC3", 1, Y + x + y]]
    # rotate r0 to  yxyXYX
    m += [["AC3", 0, x + y]]
    # walk: n-2 times   r1 <- Y (r1 r0^-1) y   :  y^m x Y^n x^k Y X -> y^(m-1) x Y^n x^(k+1) Y X
    for _ in range(n - 2):
        m += [["AC1", 0], ["AC2", 1, 0, "R"], ["AC1", 0], ["AC3", 1, Y]]
    # now r1 = x Y^n x^n Y X ; finish: conjugate to x^n Y^(n+1), invert r0 to xyxYXY
    m += [["AC3", 1, P(y, n) + X], ["AC1", 0]]
    return m


def cert(n):
    initial = ["X" + "y" * n + "x" + "Y" * (n + 1), "XYxxY"]
    target = ["xyxYXY", "x" * n + "Y" * (n + 1)]
    return {"kind": "moves", "name": "MS(%d, y^-1 x^2 y^-1) ~AC AK(%d)" % (n, n),
            "generators": "xy", "initial": initial, "target": target,
            "target_match": "exact", "claimed_class": "AC", "moves": moves_for(n)}


if __name__ == "__main__":
    n = int(sys.argv[1])
    c = cert(n)
    out = open(sys.argv[2], "w") if len(sys.argv) > 2 else sys.stdout
    json.dump(c, out)
