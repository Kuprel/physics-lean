# Check: Erdos 389 at n=m+1 with k  <=>  C(2T, m) | C(2T, T) where T = k + m.
# Finds the least T > m for m = 0..10 using Kummer/Legendre valuations and compares with Ulas's table.
import math
LIM=200000
spf=list(range(LIM+1))
for i in range(2,int(LIM**0.5)+1):
    if spf[i]==i:
        for j in range(i*i,LIM+1,i):
            if spf[j]==j: spf[j]=i
def fac(x):
    f={}
    while x>1:
        p=spf[x]; f[p]=f.get(p,0)+1; x//=p
    return f
def vfact(N,p):
    s=0
    while N: N//=p; s+=N
    return s
def vbinom(N,K,p): return vfact(N,p)-vfact(K,p)-vfact(N-K,p)
def ok(T,m):
    primes=set()
    for l in range(m): primes|=set(fac(2*T-l))
    for p in primes:
        if vbinom(2*T,m,p)>vbinom(2*T,T,p): return False
    return True
def ok_direct(n,k):  # original statement, exact integers
    a=math.prod(range(n,n+k)); b=math.prod(range(n+k,n+2*k)); return b%a==0
ulas={1:5,2:4,3:207,4:206,5:2475,6:984,7:8171,8:8170,9:45144,10:45143}
for m in range(0,11):
    T=m+1
    while not ok(T,m): T+=1
    k=T-m
    print(f"n={m+1}: least k={k} (T={T})  Ulas={ulas.get(m,'-')}  direct check: {ok_direct(m+1,k) if k<3000 else 'skipped'}")
