# For composite n in [lo, hi]: track the n maximizing f(n)*log(n)^A/n for A = 1, 1.5, 2.
import sys, math
from f700 import factor, gcds
lo,hi=int(sys.argv[1]),int(sys.argv[2])
best={1:(0,0),1.5:(0,0),2:(0,0)}
rows=[]
for n in range(max(4,lo),hi+1):
    fac=factor(n)
    if len(fac)==1 and list(fac.values())[0]==1: continue
    ks,logg=gcds(n); fv=math.exp(logg.min())
    for A in best:
        v=fv*math.log(n)**A/n
        if v>best[A][0]: best[A]=(v,n)
    rows.append((fv*math.log(n)**2/n,n,round(fv),fac))
for A,(v,n) in best.items(): print(f"A={A}: max f(n) log(n)^A / n = {v:.3f} at n={n} {factor(n)}")
rows.sort(reverse=True)
print("top f*log^2/n:", [(round(r[0],2),r[1],r[2]) for r in rows[:12]])
