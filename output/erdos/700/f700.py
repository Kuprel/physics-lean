# f(n) = min_{1<k<=n/2} gcd(n, C(n,k)), computed with Kummer: v_p(C(n,k)) = (s_p(k)+s_p(n-k)-s_p(n))/(p-1).
import numpy as np, math, sys
def factor(n):
    f={}; d=2
    while d*d<=n:
        while n%d==0: f[d]=f.get(d,0)+1; n//=d
        d+=1
    if n>1: f[n]=f.get(n,0)+1
    return f
def sdig(n,p):
    t=0
    while n: t+=n%p; n//=p
    return t
def digsum(arr,p):
    s=np.zeros_like(arr); a=arr.copy()
    while a.any(): s+=a%p; a//=p
    return s
def gcds(n):
    """array g[k] = gcd(n, C(n,k)) for k = 2..n//2 (as floats of log) and exact via exponents"""
    ks=np.arange(2,n//2+1,dtype=np.int64)
    logg=np.zeros(len(ks)); 
    for p,a in factor(n).items():
        v=(digsum(ks,p)+digsum(n-ks,p)-sdig(n,p))//(p-1)
        logg+=np.minimum(v,a)*math.log(p)
    return ks,logg
def f(n):
    if n<4: return None
    ks,logg=gcds(n); i=int(np.argmin(logg)); return round(math.exp(logg[i])), int(ks[i])
if __name__=="__main__":
    for n in map(int,sys.argv[1:]):
        v,k=f(n); fac=factor(n); P=max(fac); Q=max(p**a for p,a in fac.items())
        print(f"n={n} {fac}: f={v} at k={k};  n/P={n//P} n/Q={n//Q};  f*log(n)/n={v*math.log(n)/n:.3f}  f*log(n)^2/n={v*math.log(n)**2/n:.3f}")
