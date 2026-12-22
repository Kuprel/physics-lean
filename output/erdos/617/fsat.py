# Is there an r-colouring of K_N with alpha(G_c) <= a_c for every colour c?
# usage: fsat.py N a1 a2 ... ar   (prints SAT/UNSAT and time)
import sys, time, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc
N=int(sys.argv[1]); a=[int(x) for x in sys.argv[2:]]; r=len(a)
edges=list(itertools.combinations(range(N),2)); eid={e:i for i,e in enumerate(edges)}
def var(e,c): return 1+eid[e]*r+c
cl=[]
for e in edges:
    cl.append([var(e,c) for c in range(r)])
    for c1 in range(r):
        for c2 in range(c1+1,r): cl.append([-var(e,c1),-var(e,c2)])
for c in range(r):
    if a[c]+1<=N:
        for S in itertools.combinations(range(N),a[c]+1):
            cl.append([var(e,c) for e in itertools.combinations(S,2)])
# break colour symmetry among colours with equal a: colour of edge (0,1) is the first colour of its group... (weak, safe)
# safe symmetry break: edge (0,1) gets a colour that is the smallest index within its equal-a group
groups={}
for c in range(r): groups.setdefault(a[c],[]).append(c)
for g in groups.values():
    for c in g[1:]: cl.append([-var((0,1),c)])
t=time.time()
with Cadical153(bootstrap_with=cl) as s:
    res=s.solve()
    dt=time.time()-t
    print(f"N={N} a={a}: {'SAT' if res else 'UNSAT'}  ({dt:.1f}s, {len(cl)} clauses)")
    if res and '--show' in sys.argv:
        m=set(x for x in s.get_model() if x>0)
        for c in range(r): print(c,[e for e in edges if var(e,c) in m])
