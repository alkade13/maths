"""Is a hypergraph with designated midpoints 'betweenness-orderable' (a linear order with every midpoint between its two ends)?"""
import sys; sys.path.insert(0,'.')
from pysat.solvers import Cadical195
from periodic_tools import parse, truncation
def orderable(V, edges):
    idx={v:i for i,v in enumerate(V)}; N=len(V)
    var={}; top=[0]
    def o(i,j):  # i before j
        if i<j:
            if (i,j) not in var: top[0]+=1; var[(i,j)]=top[0]
            return var[(i,j)]
        return -o(j,i)
    for i in range(N):
        for j in range(i+1,N): o(i,j)
    s=Cadical195()
    for i in range(N):
        for j in range(N):
            if i==j: continue
            for k in range(N):
                if k in (i,j): continue
                s.add_clause([-o(i,j),-o(j,k),o(i,k)])
    for e in edges:
        m,u,w=[idx[x] for x in e]
        top[0]+=1; z=top[0]   # z: u<m<w ; not z: w<m<u
        s.add_clause([-z,o(u,m)]); s.add_clause([-z,o(m,w)])
        s.add_clause([z,o(w,m)]); s.add_clause([z,o(m,u)])
    return s.solve()
for line in open('data/ag_free_6_11_structures.txt'):
    p,E=parse(line.strip())
    for L in (2,3,4,6):
        V,edges,R=truncation(p,E,L)
        print(f"p={p} L={L} |V|={len(V)} orderable={orderable(V,edges)}")
