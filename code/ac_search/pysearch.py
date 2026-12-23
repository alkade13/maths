#!/usr/bin/env python3
"""Reference (slow, simple) greedy AC search in pure Python.

Independent from the Rust engine: used to produce the AK(2) regression certificate and
to cross-check the Rust engine on small instances.  Emits elementary AC1/AC2/AC3 moves
in the format consumed by code/verifier.py.

State = tuple of cyclically reduced relators (concrete words).  One "macro move" is
  r_i <- cyclic_reduction( rot(r_i, a) * rot(r_j, b)^e ),
realised as: AC3 (rotate r_i), AC3 (rotate r_j), [AC1 j], AC2, [AC1 j], AC3 (cyclic reduce).
"""
import heapq
import json
import sys


def inv(w):
    return w[::-1].swapcase()


def reduce(w):
    out = []
    for c in w:
        if out and out[-1] == c.swapcase():
            out.pop()
        else:
            out.append(c)
    return "".join(out)


def cyc_reduce(w):
    """Return (u, v) with w = u v u^-1 and v cyclically reduced (w freely reduced)."""
    k = 0
    while 2 * k + 1 < len(w) and w[k] == w[len(w) - 1 - k].swapcase():
        k += 1
    return w[:k], w[k:len(w) - k]


def canon_cyc(w):
    rots = [w[a:] + w[:a] for a in range(len(w))] or [""]
    wi = inv(w)
    rots += [wi[a:] + wi[:a] for a in range(len(wi))]
    return min(rots)


def key(rels):
    return tuple(canon_cyc(r) for r in rels)


def neighbours(rels):
    n = len(rels)
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            ri, rj = rels[i], rels[j]
            for e in (1, -1):
                for a in range(len(ri)):
                    for b in range(len(rj)):
                        moves = []
                        new = list(rels)
                        if a:
                            moves.append(["AC3", i, inv(ri[:a])])
                            new[i] = ri[a:] + ri[:a]
                        if b:
                            moves.append(["AC3", j, inv(rj[:b])])
                            new[j] = rj[b:] + rj[:b]
                        if e == -1:
                            moves.append(["AC1", j])
                            new[j] = inv(new[j])
                        moves.append(["AC2", i, j, "R"])
                        prod = reduce(new[i] + new[j])
                        if e == -1:
                            moves.append(["AC1", j])
                            new[j] = inv(new[j])
                        u, v = cyc_reduce(prod)
                        if u:
                            moves.append(["AC3", i, inv(u)])
                        new[i] = v
                        if v:
                            yield tuple(new), moves
    for i in range(n):  # inversion keeps the state space symmetric (cheap)
        new = list(rels)
        new[i] = inv(rels[i])
        yield tuple(new), [["AC1", i]]


def finish(rels, gens):
    """Moves taking a state whose relators are conjugates of single letters (a
    permutation/sign pattern of gens) exactly to gens."""
    rels, moves = list(rels), []
    for i, r in enumerate(rels):  # conjugate each relator to its cyclic reduction
        u, v = cyc_reduce(r)
        if u:
            moves.append(["AC3", i, inv(u)])
            rels[i] = v
    for i, r in enumerate(rels):
        if r.isupper():
            moves.append(["AC1", i])
            rels[i] = r.lower()
    # bubble-sort with the 8-move swap  (a,b) -> (b,a)
    order = list(rels)
    for _ in range(len(order)):
        for i in range(len(order) - 1):
            if order[i] > order[i + 1] and gens.index(order[i]) > gens.index(order[i + 1]):
                order[i], order[i + 1] = order[i + 1], order[i]
                j = i + 1
                b = rels[j]
                moves += [["AC2", i, j, "R"], ["AC1", j], ["AC2", j, i, "R"], ["AC3", j, b],
                          ["AC1", j], ["AC2", i, j, "R"], ["AC3", i, inv(rels[i])], ["AC1", j]]
                rels[i], rels[j] = rels[j], rels[i]
    return moves


def greedy(start, gens, cap=30, budget=2_000_000):
    start = tuple(start)
    seen = {key(start): (None, None, start)}
    heap = [(sum(map(len, start)), 0, start)]
    cnt = 0
    while heap and cnt < budget:
        _, _, s = heapq.heappop(heap)
        cnt += 1
        if all(len(r) == 1 for r in s):
            path, k = [], key(s)
            while seen[k][0] is not None:
                parent, mv, _ = seen[k]
                path = mv + path
                k = parent
            return path + finish(s, gens), cnt
        for t, mv in neighbours(s):
            L = sum(map(len, t))
            if L > cap:
                continue
            kt = key(t)
            if kt not in seen:
                seen[kt] = (key(s), mv, t)
                heapq.heappush(heap, (L, len(seen), t))
    return None, cnt


if __name__ == "__main__":
    gens, r1, r2 = sys.argv[1], sys.argv[2], sys.argv[3]
    cap = int(sys.argv[4]) if len(sys.argv) > 4 else 30
    moves, cnt = greedy([r1, r2], gens, cap)
    print("expanded", cnt, "found", moves is not None, file=sys.stderr)
    if moves is not None:
        json.dump({"kind": "moves", "generators": gens, "initial": [r1, r2], "target": list(gens),
                   "target_match": "exact", "claimed_class": "AC", "moves": moves}, sys.stdout)
