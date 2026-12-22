"""Validate the event logs and count certified representations by endpoint type."""
from pathlib import Path
from collections import Counter

def require(test):
    if not test:
        raise ValueError("return log mismatch")

def lines(name):
    return Path(__file__).with_name(name).read_text().splitlines()

def events(rows):
    return [tuple(map(int, row.split())) for row in rows]

folded = lines("returns.log")
require(folded == lines("mirror.log"))
require(folded[0]=="time value")
require(folded[-1]=="cutoff 250000000000 final 240349432258 zeros 17 ones 28")
first = events(folded[1:-1])
require(Counter(u for k,u in first) == {0:17,1:28})
require(first[0]==(0,0) and first[-1][0]<=250000000000)
extended = lines("extend.log")
signed = lines("beyond.log")
require(extended[-1].split()[:3]==["cutoff","1500000000000","final"])
require(signed[-1].split()[:3]==extended[-1].split()[:3])
require(int(extended[-1].split()[3])==abs(int(signed[-1].split()[3])))
second = events(extended[:-1])
require(second==[(k,abs(s)) for k,s in events(signed[:-1])])
require(all(250000000000<k<=1500000000000 for k,u in second))
records = first + second
require(all(k%2==u for k,u in records))
require(all(a[0]<b[0] for a,b in zip(records,records[1:])))
require(lines("fold.log")[-1]=="COALESCED N=1000000000 by 3056135784 value 1432377578")
other = lines("checkfold.log")
require(other[1]=="at 3056135784 states 1 r 811879104 folded 1432377578")
require(3056135784+2-2*811879104==1432377578)
require(other[-1]=="CENTER 5145362666 ALL INTERIOR STARTS AT 1000000000")
require((5145362666,0) in first)

def count(start):
    live, finite = 1, 0
    for k,u in records:
        if k < start:
            continue
        if u == 0:
            live *= 2
        else:
            require(live%2==0)
            finite += live//2
    return live, finite

print("zeros including time zero",sum(u==0 for k,u in records))
print("ones",sum(u==1 for k,u in records))
live, finite = count(0)
print("x=1 interior prefixes",live,"finite exits",finite,"cofinite exits",finite)
print("x=1 lower bound on infinite representations",live+finite)
later, exits = count(5145362666)
print("From common center, interior prefixes",later,"finite exits",exits,"cofinite exits",exits)
print("From common center, lower bound on infinite representations",later+exits)
print("For w(n) in the verified range, including earlier greedy solution, finite decompositions >=",exits+1)
