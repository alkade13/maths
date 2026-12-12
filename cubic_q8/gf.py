# Arithmetic in GF(2^k) via log tables; elements are ints (bit polynomials).
PRIM = {1:0b11, 2:0b111, 3:0b1011, 4:0b10011, 5:0b100101, 6:0b1000011}  # primitive polys
class GF:
    def __init__(self, k):
        self.k = k; self.q = 1 << k; p = PRIM[k]
        self.exp = [0]*(2*self.q); self.log = [None]*self.q
        x = 1
        for i in range(self.q-1):
            self.exp[i] = x; self.log[x] = i
            x <<= 1
            if x & self.q: x ^= p
        for i in range(self.q-1, 2*self.q): self.exp[i] = self.exp[i-(self.q-1)]
    def mul(self, a, b):
        if a == 0 or b == 0: return 0
        return self.exp[self.log[a]+self.log[b]]
    def inv(self, a): return self.exp[(self.q-1-self.log[a]) % (self.q-1)]
    def pw(self, a, n):
        if n == 0: return 1
        if a == 0: return 0
        return self.exp[(self.log[a]*n) % (self.q-1)]
    def els(self): return range(self.q)
