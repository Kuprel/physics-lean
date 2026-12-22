# Large integral points of y^3 - y = 2(x^3 - x) satisfy |y/x - 2^(1/3)| ~ 0.155/x^2 < 1/(2x^2), so y/x is a convergent (Legendre).
# Check the first NT convergents of 2^(1/3).
from decimal import Decimal, getcontext
import sys
NT=int(sys.argv[1]); getcontext().prec=int(NT*1.2)+50
two=Decimal(2); t=Decimal(1.26)
for _ in range(400): t=t-(t**3-two)/(3*t*t)
p0,q0,p1,q1=1,0,int(t),1; x=t-int(t); hits=[]; maxq=1
for i in range(NT):
    if x==0: break
    x=1/x; a=int(x); x-=a
    p0,q0,p1,q1=p1,q1,a*p1+p0,a*q1+q0
    for (yy,xx) in ((p1,q1),):
        if yy**3-yy==2*(xx**3-xx): hits.append((xx,yy))
    maxq=q1
print("convergents checked:",NT,"largest denominator has",len(str(maxq)),"digits; solutions among them:",hits)
