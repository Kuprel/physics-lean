"""Exact checks for the seven-element field. Requires Python 3.9+."""
import itertools as it
import math
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import json
import os
import subprocess
import tempfile

# The inequalities below have the form c + ax + by + dz >= 0.
def primitive(v):
    g = math.gcd(*v)
    return tuple(i // g for i in v) if g else v

def regions(lo, hi, cuts):
    # Internal linear forms have coordinates (constant, p, b-p, c-p, d-p).
    class Row(tuple):
        def __mul__(self, f):
            return Row(x * f for x in self)
        __rmul__ = __mul__
        def __add__(self, v):
            return Row(i+j for i,j in zip(self,v))
        def __sub__(self, v):
            return self + v*(-1)

    one,p,u,v,w = [Row(int(i == j) for i in range(5)) for j in range(5)]
    a,b,c,d = p-2*(u+v+w), p+u, p+v, p+w
    def project(forms):
        out = set()
        for e,s,x,y,z in forms:
            q = (e+s*(hi if s > 0 else lo), x, y, z)
            m = math.lcm(*(t.denominator for t in q))
            out.add(primitive(tuple(int(t*m) for t in q)))
        return sorted(out)

    cyc = [(b,c,d), (c,d,b), (d,b,c)]
    base = [a,b,c,d,F(2,7)*one-a]
    for x,y,z in cyc:
        base.append(13*a + 4*x + 20*y + 12*z - F(196,25)*one)
    cap = F(3,7)
    high = base + [cap*one-x for x in (b,c,d)]
    if cuts:
        for t,h in [(F(0),F(1,7)),(F(1,7),F(2,7))]:
            H = high + [a-t*one,h*one-a]
            for x,y,z in cyc:
                q = 14*a + 4*x + 20*y + 12*z - F(196,25)*one
                H.extend([q-4*t*(2*a-t*one+x),
                          q-4*(2*h*a-h*h*one+h*x+cap*(a-h*one)),
                          q-8*t*z, q-8*(h*z+cap*(a-h*one))])
            yield project(H)
    else:
        yield project(high)
    yield project(base+[a*(-1)]+[F(1,2)*one-x for x in (b,c,d)])
    yield project(base+[a*(-1),d*(-1),one-b-c,F(1,2)*one-b])

def det(a,b,c,d,e,f,g,h,i):
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

def triangles(B):
    # A vertex is stored as (denominator, x numerator, y numerator, z numerator).
    V = set()
    for (p,a,b,c),(q,d,e,f),(r,g,h,i) in it.combinations(B,3):
        w = det(a,b,c,d,e,f,g,h,i)
        if w == 0:
            continue
        x = -det(p,b,c,q,e,f,r,h,i)
        y = -det(a,p,c,d,q,f,g,r,i)
        z = -det(a,b,p,d,e,q,g,h,r)
        if w < 0:
            w,x,y,z = -w,-x,-y,-z
        if all(u*w + A*x + D*y + E*z >= 0 for u,A,D,E in B):
            V.add(primitive((w,x,y,z)))
    faces = [set(v for v in V if sum(a*b for a,b in zip(L,v)) == 0) for L in B]
    for j,face in enumerate(faces):
        if B[j][0] <= 0 or not face:
            continue
        F0 = sorted(face)
        if len(F0) <= 3:
            yield tuple((F0*3)[:3])
            continue
        # Fan from one vertex to each nonincident boundary edge.
        for other in faces:
            edge = face & other
            if len(edge) == 2 and F0[0] not in edge:
                yield (F0[0], *sorted(edge))

# We use six cyclic moments of orders 2 and 3, then five of order 4.
WORDS = [(1,1),(1,2),(1,1,1),(1,1,2),(1,1,4),(1,2,4),
         (1,1,1,1),(1,1,1,2),(1,1,2,2),(1,1,1,4),(1,1,2,4)]

@lru_cache(None)
def polynomial(word):
    # Coefficients in b-p,c-p,d-p of 6*7^3 times the orbit average.
    d = len(word)
    P = {}
    for indices in it.product((1,2,3),repeat=d):
        value = 0
        for steps in it.product((-1,0,1),repeat=d):
            if sum(a*b*c for a,b,c in zip(word,indices,steps)) % 7 == 0:
                value += (-2)**steps.count(0)
        key = (0,)*(4-d) + tuple(sorted(indices))
        P[key] = P.get(key,0) + value*7**(4-d)
    return P

def combine(y):
    R = {}
    for j,word in enumerate(WORDS):
        for key,v in polynomial(word).items():
            R[key] = R.get(key,0) + v*y[j+3]*(1 if j < 3 else -1)
    return R

def quadratic(u,v,w):
    # Nonnegativity of u + v t + w t^2 on the unit interval.
    return u >= 0 and u+v+w >= 0 and (v >= 0 or v+2*w <= 0 or v*v <= 4*u*w)

# A homogeneous polynomial in r,s,t of degree k, ordered by the exponents
# of s and t. The power of r is implicit.
EXP = [[(i,j) for i in range(k+1) for j in range(k+1-i)] for k in range(5)]
MUL = [[(EXP[k+1].index((i,j)),EXP[k+1].index((i+1,j)),EXP[k+1].index((i,j+1)))
        for i,j in EXP[k]] for k in range(4)]
def coefficients(P,tri):
    columns = list(zip(*tri))
    forms = {():[1]}
    Z = [[0]*15 for _ in range(3)]
    for term,c in P.items():
        if not c:
            continue
        for k in range(4):
            key = term[:k+1]
            if key in forms:
                continue
            r,s,t = columns[term[k]]
            u = [0]*len(EXP[k+1])
            for v,(i,j,l) in zip(forms[term[:k]],MUL[k]):
                u[i] += v*r
                u[j] += v*s
                u[l] += v*t
            forms[key] = u
        U = Z[2-term.count(0)]
        for i,v in enumerate(forms[term]):
            U[i] += c*v
    return list(zip(*Z))

def check_triangle(P,tri,depth=0):
    co = coefficients(P,tri)
    if all(quadratic(*v) for v in co):
        return 1
    if depth >= 38 or any(not quadratic(*co[i]) for i in (0,4,14)):
        raise ValueError(('spectral',depth,tri))
    # Split the longest edge using rational midpoints.
    def length(i):
        w,*v = tri[i-1]
        s,*u = tri[i-2]
        return F(sum((x*s-y*w)**2 for x,y in zip(v,u)),(w*s)**2)
    i = max(range(3),key=length)
    a,b,c = tri[i],tri[i-1],tri[i-2]
    mid = primitive(tuple(x*c[0]+y*b[0] for x,y in zip(b,c)))
    return check_triangle(P,(a,b,mid),depth+1)+check_triangle(P,(a,mid,c),depth+1)

def spectral(lo,hi,cuts,y):
    P = combine(y)
    cells = 0
    for B in regions(lo,hi,cuts):
        for tri in triangles(B):
            cells += check_triangle(P,tri)
    return cells


# Plane checks. Encode (i,j) as i + 7*j.
def add(a,b):
    return (a%7 + b%7)%7 + 7*((a//7+b//7)%7)

def mul(k,a):
    return (k*a)%7 + 7*((k*(a//7))%7)

def free(a,b):
    return ((a%7)*(b//7) - (b%7)*(a//7)) % 7 != 0

def rep(a):
    return min(a,mul(-1,a))

REPS = [j for j in range(1,49) if rep(j)==j]
BASES = [(i,j) for i in range(1,49) for j in range(1,49) if free(i,j)]
PRODUCTS = [(1,1),(2,1),(2,2),(4,1),(4,2)]

def elements(mask):
    return [i for i in range(49) if (mask>>i)&1]

def valid(T):
    return 0 not in T and set(T)=={mul(-1,i) for i in T} and not any(
        add(i,j) in T for i in T for j in T)

def planes_check(planes):
    # Each of eight directions carries at most one of its three opposite pairs.
    orbit = set()
    for mask in planes:
        S = elements(mask)
        if not valid(S) or len(S)>14 or mask in orbit or mask != sum(1<<i for i in S):
            raise ValueError('invalid plane representative')
        for a,b in BASES:
            orbit.add(sum(1<<add(mul(i%7,a),mul(i//7,b)) for i in S))
    choices = [[0]+[(1<<mul(k,j))+(1<<mul(-k,j)) for k in range(1,4)]
               for j in [1]+list(range(7,14))]
    for digits in it.product(*choices):
        mask = sum(digits)
        if mask not in orbit and valid(elements(mask)):
            raise ValueError('missing plane representative')
    return len(orbit)

@lru_cache(None)
def plane_data(mask):
    S = elements(mask)
    B = [(a,b) for a in S for b in S if free(a,b)]
    counts = [sum(add(mul(i,a),mul(j,b)) in S for a,b in B)
              for i,j in [(3,3),(2,2),(2,4)]]
    W = []
    for i,j in PRODUCTS + [(4,4)]:
        row = dict.fromkeys(REPS,0)
        for a,b in B:
            row[rep(add(mul(i,a),mul(j,b)))] += 1
        W.append([row[g] for g in REPS])
    return S, counts, W

def plane_score(y,h,mask):
    S,(u,v,w),W = plane_data(mask)
    n = len(S)
    beta = y[19+h]
    # All coefficients are multiplied by 49 * 48 * 42.
    fixed = 49*(42*n*y[1] + n*(n-2)*y[2] +
                u*(y[6]-y[18]) + v*(y[7]-y[17]) + w*y[8])
    lin = 2016*beta
    edge = []
    for j,g in enumerate(REPS):
        b = y[14] + sum(y[i] for i,k in [(16,1),(17,2),(18,4)] if mul(k,g) in S)
        edge.append(84*b + sum(y[9+i]*W[i][j] for i in range(5)) +
                    y[15]*(W[2][j]-W[5][j]))
    powers = [fixed] + [49*2016*x for x in (
        -y[1]-y[3]-beta, -y[2]+y[3]+y[4]-y[14],
        y[5]-sum(y[6:9]), -sum(y[9:14]))]
    return lin,edge,powers

def small_plane(mask,c,W):
    if mask==0:
        if len(set(W))!=1:
            raise ValueError('unexpected weights on the empty plane')
        return min(n*c+math.comb(n,2)*W[0] for n in range(50))
    # A single pair +/- (1,0) gives seven disjoint seven-cycles.
    if mask != 66 or len(set(W[3:]))!=1:
        raise ValueError('unexpected two-element plane')
    types = set()
    for a in range(128):
        X = [i for i in range(7) if (a>>i)&1]
        gaps = [rep(j-i)-1 for i,j in it.combinations(X,2)]
        if 0 not in gaps:
            types.add((len(X),sum(W[v]-W[3] for v in gaps)))
    return min(sum(b for a,b in t) + c*sum(a for a,b in t)
               + W[3]*math.comb(sum(a for a,b in t),2)
               for t in it.combinations_with_replacement(types,7))

def check_bounds(planes,certs,binary):
    rows = []
    data = []
    result = []
    for i,mask in enumerate(planes):
        cases = []
        for l,h,cuts,y in certs:
            lin,W,powers = plane_score(y,i,mask)
            # With at most 49 points, each displacement occurs at most 49 times.
            if 49*(abs(lin)+sum(map(abs,W))) >= 2**62:
                raise OverflowError('coefficient too large')
            if len(elements(mask))<=2:
                best = small_plane(mask,lin,W)
            else:
                best = None
                cases.append(' '.join(map(str,[lin,*W])))
            result.append(best)
            data.append((l,h,powers))
        if cases:
            rows.append(' '.join(map(str,[mask,len(cases)])))
            rows.extend(cases)
    out = subprocess.check_output([str(binary)],input='\n'.join(rows)+'\n',text=True)
    values = iter(map(int,out.split()))
    low = None
    for best,(l,h,A) in zip(result,data):
        if best is None:
            best = next(values)
        # Five Bernstein coefficients of best + A(p) over [l,h].
        for k in range(5):
            value = best + sum(a*sum(h**j*l**(r-j)*math.comb(k,j)*math.comb(4-k,r-j)
                        for j in range(r+1))/math.comb(4,r) for r,a in enumerate(A))
            if value <= 0:
                raise ValueError(('plane inequality',l,h,k,value))
            low = value if low is None else min(value,low)
    if next(values,None) is not None:
        raise ValueError('unexpected output')
    return low

def read(path):
    with open(path, encoding='utf-8') as f:
        data = json.load(f)
    planes = data['planes']
    certs = []
    end = 16000
    for row in data['certificates']:
        l,h,k,*weights = row
        if (l!=end or h<=l or k not in (0,2) or len(weights)!=18+len(planes)
            or any(type(w) is not int for w in row)):
            raise ValueError('invalid certificate or gap')
        certs.append((F(l,100000),F(h,100000),k,[0]+weights))
        end = h
    if F(end,100000)<F(2,7):
        raise ValueError('incomplete coverage')
    return planes,certs

def main():
    root = Path(__file__).resolve().parent
    planes,certs = read(root/'weights7.json')
    print(planes_check(planes),'admissible plane sets in',len(planes),'orbits',flush=True)
    print(len(certs),'density intervals and',sum(spectral(*c) for c in certs),
          'triangular sectors checked',flush=True)
    with tempfile.TemporaryDirectory() as temp:
        binary = Path(temp)/'independent-check'
        subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',
                        str(root/'planecheck.cpp'),'-o',str(binary)],check=True)
        print('Smallest scaled lower bound',check_bounds(planes,certs,binary))
    print('Verified all intervals and all plane inequalities.')

if __name__=='__main__':
    main()
