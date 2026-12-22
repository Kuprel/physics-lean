# Single-colour obstruction check for Erdos #617.
# G = (r-2) disjoint K_r  +  B, where B = complement of a C5 blow-up H on 2r+1 vertices.
# Conditions a colour class must satisfy: alpha(G) <= r, every (r+1)-set spans <= C(r+1,2)-(r-1) edges of G.
from math import comb
from itertools import product
def min_edges_subset(a, k):
    # min over choices k_i<=a_i, sum k_i = k of sum_i k_i*k_{i+1} (C5 blow-up edges inside the chosen set)
    best=None
    def rec(i, rem, ks):
        nonlocal best
        if i==4:
            if rem<=a[4]:
                ks2=ks+[rem]; e=sum(ks2[j]*ks2[(j+1)%5] for j in range(5))
                if best is None or e<best: best=e
            return
        for x in range(0, min(a[i],rem)+1): rec(i+1, rem-x, ks+[x])
    rec(0,k,[])
    return best
def parts_options(n):
    # all 5-part compositions close to balanced
    base=n//5
    for ks in product(range(max(1,base-2), base+3), repeat=5):
        if sum(ks)==n: yield ks
for r in range(3,26):
    n=2*r+1; target=r*(r*r+1)/2
    best=None
    for a in parts_options(n):
        if max(a[i]+a[(i+2)%5] for i in range(5))>r: continue   # alpha(H)<=r needed (indep (r+1)-set has 0 edges)
        m=min_edges_subset(list(a), r+1)
        if m < r-1: continue
        eH=sum(a[i]*a[(i+1)%5] for i in range(5))
        eG=(r-2)*comb(r,2)+comb(n,2)-eH
        if best is None or eG<best[0]: best=(eG,a,m)
    if best: print(f"r={r}: best e(G)={best[0]} parts={best[1]} min H-edges in (r+1)-set={best[2]} vs target {target}: {'BEATS target (single-colour counting fails)' if best[0]<=target else 'above target'}")
    else: print(f"r={r}: no valid C5 blow-up")
