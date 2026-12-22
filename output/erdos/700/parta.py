# Composite n <= N with f(n) = n/P(n), P = largest prime factor.  Classify by factorization shape.
import sys, math
from f700 import factor, gcds
import numpy as np
N=int(sys.argv[1])
hits=[]
for n in range(4,N+1):
    fac=factor(n)
    if len(fac)==1 and list(fac.values())[0]==1: continue   # prime
    P=max(fac)
    ks,logg=gcds(n)
    fv=round(math.exp(logg.min()))
    if fv==n//P: hits.append((n,fac))
shapes={}
for n,fac in hits:
    key=tuple(sorted(fac.values(),reverse=True))
    shapes.setdefault(key,[]).append(n)
for key,v in sorted(shapes.items()):
    print(key, len(v), v[:40])
