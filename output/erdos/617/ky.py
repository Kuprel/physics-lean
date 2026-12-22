from math import comb, ceil
def turan_min(m,a):
    # min edges in a graph on m vertices with independence number <= a (disjoint cliques, balanced)
    if a<=0: return None if m>0 else 0
    q,rem=divmod(m,a)
    return rem*comb(q+1,2)+(a-rem)*comb(q,2)
def KY(n,k):
    return ceil(((k+1)*(k-2)*n - k*(k-3))/(2*(k-1)))
for r in range(3,16):
    N=r*r+1; target=r*(r*r+1)/2
    worst=None
    for n1 in range(r+3,N+1):
        s=N-n1
        a=KY(n1,r+1)
        b1=turan_min(s,r-1) if s>0 else 0
        b2=turan_min(s,r)+ (n1 if s>=r else 0)
        tot=a+min(b1,b2)
        if worst is None or tot<worst[0]: worst=(tot,n1)
    print(f"r={r}: target>{target}, min bound {worst[0]} at n'={worst[1]}  {'OK' if worst[0]>target else 'FAIL'}")
