# Does every T that works for odd m = 2s-1 also work for m+1 = 2s?  (Ulas Conj. 2.11 asks this for the least T.)
exec(open('binom_form.py').read().split("ulas={")[0])
import sys
B=int(sys.argv[1])
for m in (1,3,5,7):
    sols=[T for T in range(m+1,B) if ok(T,m)]
    bad=[T for T in sols if not ok(T,m+1)]
    rev=[T for T in range(m+2,B) if ok(T,m+1) and not ok(T,m)]
    print(f"m={m}: {len(sols)} T<{B} work; fail at m+1: {bad[:8]} ; work at m+1 but not m: {len(rev)} e.g. {rev[:5]}")
