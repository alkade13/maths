from gf import GF
F = GF(6)
cubes = lambda F, v: v != 0 and F.log[v] % 3 == 0
def count(F, f, infbranch=True):
    return (1 if infbranch else 0) + sum(1 if f(x) == 0 else (3 if cubes(F, f(x)) else 0) for x in F.els())
print('y^3 = x^8 + x over F_64:', count(F, lambda x: F.pw(x,8) ^ x), '(genus 7 maximal = 64+1+2*7*8 =', 65+112, ')')
# q = 32 : F_1024 via x^10 + x^3 + 1
class GF10(GF):
    def __init__(self):
        self.k=10; self.q=1024; p=0x409; self.exp=[0]*2048; self.log=[None]*1024; x=1
        for i in range(1023):
            self.exp[i]=x; self.log[x]=i; x<<=1
            if x & 1024: x ^= p
        for i in range(1023,2048): self.exp[i]=self.exp[i-1023]
G = GF10()
target = 1024 + 1 + 2*15*32
for name, f in [('x^16+x', lambda x: G.pw(x,16) ^ x),
                ('x^16+x^8+x^4+x^2+x (trace)', lambda x: G.pw(x,16)^G.pw(x,8)^G.pw(x,4)^G.pw(x,2)^x)]:
    best = [ (1 + sum(1 if f(x)==0 else (3 if (f(x) and (G.log[f(x)]+t) % 3 == 0) else 0) for x in G.els())) for t in range(3)]
    print(f'q=32, y^3 = c({name}) over F_1024, the three twists c: #points =', best, ' maximal needs', target)
