# Check the reduction: if T = m (mod R), R = prod_{p<=m} p^(floor(log_p m)+1), then
#   C(2T,m) | C(2T,T)  <=>  for every i < ceil(m/2), every prime q > m with q^e || T-i has v_q(C(2T,T)) >= e.
exec(open('binom_form.py').read().split("ulas={")[0])
import math
def R_of(m):
    R=1
    for p in range(2,m+1):
        if all(p%d for d in range(2,int(p**0.5)+1)):
            e=1
            while p**e<=m: e+=1
            R*=p**e
    return R
def rough_ok(T,m):
    h=(m+1)//2
    for i in range(h):
        for q,e in fac(T-i).items():
            if q>m and vbinom(2*T,T,q)<e: return False
    return True
for m in range(1,9):
    R=R_of(m); agree=dis=0; good=0
    T=m+R
    while 2*T<=LIM and T<=LIM//2:
        a=ok(T,m); b=rough_ok(T,m)
        agree+= (a==b); dis+=(a!=b); good+=a
        T+=R
    print(f"m={m} R={R}: tested {agree+dis}, agree {agree}, disagree {dis}, solutions {good}")
