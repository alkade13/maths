#!/usr/bin/env python3
"""Small finite groups as multiplication tables (stdlib only), and the Andrews-Curtis
orbit partition of G x G.

Each group is built by closing a set of generators (permutations or matrices mod p).
Elements are indexed 0..|G|-1 with identity 0; `mul[a][b]`, `inv[a]`.
"""
from itertools import product


def close(gens, compose, identity):
    elems = [identity]
    index = {identity: 0}
    frontier = [identity]
    while frontier:
        nxt = []
        for a in frontier:
            for g in gens:
                c = compose(a, g)
                if c not in index:
                    index[c] = len(elems)
                    elems.append(c)
                    nxt.append(c)
        frontier = nxt
    return elems, index


class Group:
    def __init__(self, name, gens, compose, identity):
        self.name = name
        elems, index = close(gens, compose, identity)
        self.n = len(elems)
        self.mul = [[index[compose(a, b)] for b in elems] for a in elems]
        self.inv = [row.index(0) for row in self.mul]
        self.gens = [index[g] for g in gens]

    def word(self, w, x, y):
        """Evaluate a word over x,y,X,Y at x -> element x, y -> element y."""
        img = {"x": x, "X": self.inv[x], "y": y, "Y": self.inv[y]}
        acc = 0
        m = self.mul
        for c in w:
            acc = m[acc][img[c]]
        return acc


def perm_group(name, gens):
    k = len(gens[0])
    return Group(name, [tuple(g) for g in gens], lambda a, b: tuple(b[a[i]] for i in range(k)),
                 tuple(range(k)))


def sl2(p):
    def comp(a, b):
        return ((a[0] * b[0] + a[1] * b[2]) % p, (a[0] * b[1] + a[1] * b[3]) % p,
                (a[2] * b[0] + a[3] * b[2]) % p, (a[2] * b[1] + a[3] * b[3]) % p)
    return Group("SL(2,%d)" % p, [(1, 1, 0, 1), (0, p - 1, 1, 0)], comp, (1, 0, 0, 1))


def psl2(p):
    """PSL(2,p) acting on the projective line {0..p-1, inf=p}."""
    inf = p

    def mob(a, b, c, d):
        out = []
        for z in range(p + 1):
            if z == inf:
                num, den = a, c
            else:
                num, den = (a * z + b) % p, (c * z + d) % p
            out.append(inf if den == 0 else num * pow(den, p - 2, p) % p)
        return tuple(out)
    return perm_group("PSL(2,%d)" % p, [mob(1, 1, 0, 1), mob(0, p - 1, 1, 0)])


def standard_groups():
    return [
        perm_group("S3", [(1, 0, 2), (1, 2, 0)]),
        perm_group("A4", [(1, 2, 0, 3), (1, 0, 3, 2)]),
        perm_group("S4", [(1, 0, 2, 3), (1, 2, 3, 0)]),
        sl2(3),
        perm_group("A5", [(1, 2, 0, 3, 4), (0, 1, 3, 4, 2), (1, 2, 3, 4, 0)]),
        perm_group("S5", [(1, 0, 2, 3, 4), (1, 2, 3, 4, 0)]),
        sl2(5),
        psl2(7),
        psl2(11),
    ]


class UF:
    def __init__(self, n):
        self.p = list(range(n))

    def find(self, a):
        p = self.p
        while p[a] != a:
            p[a] = p[p[a]]
            a = p[a]
        return a

    def union(self, a, b):
        a, b = self.find(a), self.find(b)
        if a != b:
            self.p[max(a, b)] = min(a, b)


def ac_orbits(G):
    """Partition of G x G into orbits of the AC moves (AC1, AC2 both sides, AC3 by group
    generators -- which generate conjugation by all of G).  Returns label array indexed by
    a*|G|+b."""
    n, m, inv = G.n, G.mul, G.inv
    uf = UF(n * n)
    for a in range(n):
        for b in range(n):
            s = a * n + b
            uf.union(s, inv[a] * n + b)
            uf.union(s, a * n + inv[b])
            uf.union(s, m[a][b] * n + b)
            uf.union(s, m[b][a] * n + b)
            uf.union(s, a * n + m[b][a])
            uf.union(s, a * n + m[a][b])
            for g in G.gens:
                gi = inv[g]
                uf.union(s, m[m[g][a]][gi] * n + b)
                uf.union(s, a * n + m[m[g][b]][gi])
    return [uf.find(s) for s in range(n * n)]


def normal_closure_is_G(G, elems):
    """Is the normal closure of `elems` the whole group?"""
    n, m, inv = G.n, G.mul, G.inv
    sub = {0}
    todo = list(elems)
    while todo:
        e = todo.pop()
        if e in sub:
            continue
        # add e and all conjugates; close under multiplication
        new = {e}
        for g in range(n):
            new.add(m[m[g][e]][inv[g]])
        stack = list(new - sub)
        sub |= new
        while stack:
            a = stack.pop()
            for b in list(sub):
                for c in (m[a][b], m[b][a]):
                    if c not in sub:
                        sub.add(c)
                        stack.append(c)
    return len(sub) == n


if __name__ == "__main__":
    for G in standard_groups():
        lab = ac_orbits(G)
        print(G.name, G.n, "AC-orbits on G^2:", len(set(lab)))
