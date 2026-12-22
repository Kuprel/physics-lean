# fsat with vertex symmetry breaking: star of vertex 0 sorted by colour; inside each block, sorted by colour to vertex 1.
import sys, time, itertools
from pysat.solvers import Cadical153
N=int(sys.argv[1]); a=[int(x) for x in sys.argv[2:] if not x.startswith('--')]; r=len(a)
edges=list(itertools.combinations(range(N),2)); eid={e:i for i,e in enumerate(edges)}
def var(i,j,c):
    if i>j: i,j=j,i
    return 1+eid[(i,j)]*r+c
cl=[]
for (i,j) in edges:
    cl.append([var(i,j,c) for c in range(r)])
    for c1 in range(r):
        for c2 in range(c1+1,r): cl.append([-var(i,j,c1),-var(i,j,c2)])
for c in range(r):
    if a[c]+1<=N:
        for S in itertools.combinations(range(N),a[c]+1):
            cl.append([var(i,j,c) for (i,j) in itertools.combinations(S,2)])
for j in range(1,N-1):
    for c1 in range(r):
        for c2 in range(c1):
            cl.append([-var(0,j,c1),-var(0,j+1,c2)])
for j in range(2,N-1):
    for c in range(r):
        for c1 in range(r):
            for c2 in range(c1):
                cl.append([-var(0,j,c),-var(0,j+1,c),-var(1,j,c1),-var(1,j+1,c2)])
t=time.time()
with Cadical153(bootstrap_with=cl) as s:
    res=s.solve(); dt=time.time()-t
    print(f"N={N} a={a}: {'SAT' if res else 'UNSAT'}  ({dt:.1f}s)", flush=True)
    if res and '--show' in sys.argv:
        m=set(x for x in s.get_model() if x>0)
        for c in range(r): print(c,[e for e in edges if var(*e,c) in m])
