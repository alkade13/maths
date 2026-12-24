"""The determinant in Theorem 18.10(1): exact formula and Taylor expansion, by computer algebra (a check; the proof is by hand).

usage: rigid_det.py            (about 5 s)"""
import sys
import sympy as sp
p=sp.symbols('p0:4',real=True); a,b,c,e=sp.symbols('a b c e',real=True)
rows=[]
for k in range(4):
    vec=sp.expand((a+sp.I*b)+sp.I**k*(c+sp.I*e)); x,y=sp.re(vec),sp.im(vec)
    f=-sp.sin(p[k])*x+sp.cos(p[k])*y
    rows.append([sp.expand(f).coeff(t) for t in (a,b,c,e)])
D=sp.Matrix(rows).det()
F=2*(sp.sin(p[0]+p[2]-p[1]-p[3])+sp.sin(p[0]-p[2])*sp.sin(p[1]-p[3]))
def z(e): return sp.simplify(sp.expand(sp.expand((e).rewrite(sp.exp))))
good = True


def check(x, t):
    global good; good &= bool(x); print('PASS ' if x else 'FAIL ', t, flush=True)


check(z(D-F) == 0, 'determinant = 2[sin(p0+p2-p1-p3) + sin(p0-p2) sin(p1-p3)]')
check(z(D+F) != 0, 'control: the opposite sign is refuted')
# Taylor for psi in C^2
r,t=sp.symbols('r t',real=True); px,py,pxx,pxy,pyy=sp.symbols('px py pxx pxy pyy',real=True)
def psi(x,y): return px*x+py*y+(pxx*x*x+2*pxy*x*y+pyy*y*y)/2
v=[(r*sp.cos(t),r*sp.sin(t)),(-r*sp.sin(t),r*sp.cos(t)),(-r*sp.cos(t),-r*sp.sin(t)),(r*sp.sin(t),-r*sp.cos(t))]
q=[psi(*w) for w in v]
S=(q[0]+q[2]-q[1]-q[3])+(q[0]-q[2])*(q[1]-q[3])
pz=(px-sp.I*py)/2; pzz=(pxx-pyy-2*sp.I*pxy)/4; d2=r**2*(sp.cos(2*t)+sp.I*sp.sin(2*t))
T=4*sp.re(sp.expand((pzz+2*sp.I*pz**2)*d2))
check(sp.simplify(sp.expand_trig(sp.expand(S-T))) == 0, 'second order terms: 4 Re((psi_zz + 2i psi_z^2) d^2)')
check(sp.simplify(sp.expand_trig(sp.expand(S-4*sp.re(sp.expand((pzz-2*sp.I*pz**2)*d2))))) != 0, 'control: psi_zz - 2i psi_z^2 is refuted')
print('PASS' if good else 'FAIL'); sys.exit(0 if good else 1)
