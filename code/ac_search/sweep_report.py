#!/usr/bin/env python3
"""Summarise the MS(n, w) sweep (runs/sweep/ms_n*.jsonl) and mark the entries already
covered by Shehper et al., arXiv:2408.15332, Theorem B / Theorem 7:
  MS(1, w) for all w;  MS(n, w*) with w* = y^-1 x y x^-1;
  MS(n, w_k) ~AC AK(n) for all n, k, with w_k = y^-k x^-1 y x y  (so AC-trivial for n <= 2).
and by Carreras, arXiv:2607.23611, Theorem 3: MS(3, y x^2 y) ~AC AK(3).
Coverage is tested up to cyclic permutation and inversion of the relator x^-1 w
(both realised by AC moves).

  sweep_report.py [--markdown]
"""
import glob
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pysearch import canon_cyc, cyc_reduce, reduce  # noqa: E402


def cls(r):
    return canon_cyc(cyc_reduce(reduce(r))[1])


W_STAR = cls("X" + "YxyX")
W_K = {cls("X" + ("Y" * k if k >= 0 else "y" * -k) + "Xyxy"): k for k in range(-12, 13)}


def known(n, w):
    c = cls("X" + w)
    if n == 1:
        return "B(i): n=1"
    if c == W_STAR:
        return "B(ii): w*"
    if c in W_K:
        return "Thm7: w_%d" % W_K[c]
    if n == 3 and c == cls("Xyxxy"):
        return "Carreras Thm3"
    return ""


def main():
    md = "--markdown" in sys.argv
    here = os.path.dirname(os.path.abspath(__file__))
    rows = []
    for f in sorted(glob.glob(os.path.join(here, "runs", "sweep", "ms_n*.jsonl"))):
        rows += [json.loads(l) for l in open(f)]
    tot = {}
    for r in rows:
        t = tot.setdefault(r["n"], {"done": 0, "T": 0, "AK": 0, "?": 0, "?known": 0})
        t["done"] += 1
        t[r["status"]] += 1
        if r["status"] == "?" and known(r["n"], r["w"]):
            t["?known"] += 1
    print("| n | done | AC-trivialised (T) | ~AC AK(n) | unresolved | unresolved but covered by [SFLL] |")
    print("|---|---|---|---|---|---|")
    for n in sorted(tot):
        t = tot[n]
        print("| %d | %d | %d | %d | %d | %d |" % (n, t["done"], t["T"], t["AK"], t["?"], t["?known"]))
    if not md:
        print("\nAK-equivalences found (n, w, coverage):")
        for r in rows:
            if r["status"] == "AK":
                print("  ", r["n"], r["w"], known(r["n"], r["w"]) or "NOT covered by [SFLL] Thm B/6/7 or [Car26] Thm 3")


if __name__ == "__main__":
    main()
