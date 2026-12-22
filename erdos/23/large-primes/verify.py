"""Check the spectral and neighborhood growth certificate for regular graphs.

Python 3.9+ standard library only. No solver, graph library or floating point.
All coefficients printed by this program have been multiplied by n!.
"""
from collections import defaultdict
from functools import cache
from itertools import permutations, combinations
from math import factorial, comb
from fractions import Fraction
from pathlib import Path
import gzip
import json
import sys


def require(test, message="invalid certificate"):
    if not test:
        raise ValueError(message)


popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def vertices(g):
    return range(len(g))


def mask(bits, order):
    return sum(((bits >> v) & 1) << i for i, v in enumerate(order))


def label(g, order):
    """Lower triangle read row by row. Bit 0 is edge (1, 0)."""
    return sum(mask(g[u], order[:i]) << (i*(i-1)//2) for i, u in enumerate(order))


def decode(k, number):
    require(0 <= number < (1 << (k*(k-1)//2)))
    g = [0]*k
    for i in range(k):
        for j in range(i):
            if number >> (i*(i-1)//2+j) & 1:
                g[i] |= 1 << j
                g[j] |= 1 << i
    return tuple(g)


def induced(g, order):
    return tuple(mask(g[u], order) for u in order)


@cache
def canonical(g, vertex=None):
    """Refine an ordered partition, trying all tied choices up to twins."""
    def refine(cells):
        while True:
            classes = [sum(1 << i for i in c) for c in cells]
            new = []
            for cell in cells:
                split = defaultdict(list)
                for u in cell:
                    split[tuple(popcount(s & g[u]) for s in classes)].append(u)
                new.extend(split[k] for k in sorted(split))
            if len(new) == len(cells):
                break
            cells = new
        for j, cell in enumerate(cells):
            if len({g[u] for u in cell}) > 1:
                choices = {g[u]: u for u in cell}
                return min(refine(cells[:j] + [[u], [v for v in cell if v != u]]
                                  + cells[j+1:]) for u in choices.values())
        return induced(g, [u for c in cells for u in c])
    if vertex is not None:
        return refine([[vertex], [v for v in vertices(g) if v != vertex]])
    return refine([list(vertices(g))]) if g else ()


def extensions(previous):
    out = set()
    for g in previous:
        for s in range(1 << len(g)):
            if all(not (g[u] & s) for u in vertices(g) if s >> u & 1):
                h = tuple(g[u] | (((s >> u) & 1) << len(g)) for u in vertices(g))
                out.add(canonical(h + (s,)))
    return out


@cache
def relabel(p):
    """p sends positions in the sampled root set to certificate positions."""
    return tuple(sum(1 << i for j, i in enumerate(p) if s >> j & 1)
                 for s in range(1 << len(p)))


@cache
def halves(t, edges):
    g = decode(t, edges)
    return [(a, label(g, a)) for a in combinations(range(t), t//2)]





def semipositive(poly, left, right, level=0):
    """Prove nonnegativity on an interval by the Bernstein coefficients."""
    a, b, c, d = left.numerator, left.denominator, right.numerator, right.denominator
    n = len(poly)-1
    start = a*d
    delta = c*b-start
    den = b*d
    power = [delta**i * sum(comb(j,i)*poly[j]*start**(j-i)*den**(n-j)
                            for j in range(i, n+1)) for i in range(n+1)]
    fac = factorial(n)
    vals = [sum(power[i]*comb(k,i)*(fac//comb(n,i)) for i in range(k+1))
            for k in range(n+1)]
    if min(vals) >= 0:
        return
    require(vals[0] >= 0 and vals[-1] >= 0 and level < 14, "growth polynomial")
    mid = (left+right)/2
    semipositive(poly, left, mid, level+1)
    semipositive(poly, mid, right, level+1)


class Growth:
    def __init__(self, row, n, threshold):
        a = self.a = row["a"]
        require(1 <= a <= n-2)
        self.rhs = row["rhs"]
        poly = row["poly"]
        require(len(poly) == a+1 and self.rhs >= 0)
        mass = 0
        changes = defaultdict(int)
        for m, i, j, w in row["moves"]:
            require(0 < i <= j and i+j < m and w >= 0)
            mass += w
            changes[Fraction(i,m)] -= w
            changes[Fraction(j,m)] -= w
            changes[Fraction(i+j,m)] += w
        require(mass <= self.rhs * threshold)
        height = mass
        start = Fraction(0)
        changes[Fraction(1)] += 0
        for end in sorted(changes):
            semipositive([height-poly[0]] + [-v for v in poly[1:]], 1-end, 1-start)
            start = end
            height += changes[end]
        require(height == 0)
        require(all(c % comb(a, i) == 0 for i, c in enumerate(poly)))
        self.weight = [sum(c//comb(a,i)*comb(k,i) for i,c in enumerate(poly))
                       for k in range(a+1)]
        self.factor = factorial(n-2-a)*factorial(a)

    def value(self, g):
        n = len(g)
        a = self.a
        total = 0
        for i, x in enumerate(g):
            d = popcount(x)
            if d < a:
                continue
            total += self.rhs*comb(d,a)*(n-1-a)
            for j, y in enumerate(g):
                if i == j or x >> j & 1:
                    continue
                u = popcount(x & y)
                total -= sum(w*comb(u,k)*comb(d-u,a-k) for k, w in enumerate(self.weight))
        return total*self.factor


class PointWeights:
    def __init__(self, data):
        n = data["n"]
        self.q = {}
        lo, hi = data["lo"], data["hi"]
        for graph, i, a, b, c in data["points"]:
            require(0 <= i < n-1 and a >= 0 and b >= 0)
            key = canonical(decode(n-1,graph),i)
            require(key not in self.q)
            self.q[key] = (a*lo[1]-b*hi[1]+c*(n-1), b*hi[0]-a*lo[0], -c)

    def value(self, g):
        n = len(g)
        v = 0
        for j, y in enumerate(g):
            t = tuple(i for i in vertices(g) if i != j)
            q = induced(g,t)
            for k,i in enumerate(t):
                u,w,z = self.q.get(canonical(q,k),(0,0,0))
                v += u*((y >> i) & 1) + w + z*popcount(y)
        return v*factorial(n-2)


@cache
def anchor_plans(t):
    ell = t//2-1
    sides = list(combinations(range(t),ell))
    look = []
    ix = {}
    for i in range(t):
        for a in sides:
            if i not in a:
                ix[i,a] = len(look)
                look.append((i,)+a)
    groups = []
    for i in range(t):
        for j in range(i):
            rest = [k for k in range(t) if i != k != j]
            parts = []
            for a in combinations(rest,ell):
                b = tuple(x for x in rest if x not in a)
                parts.append((ix[i,a],ix[j,b],ix[i,b],ix[j,a]))
            groups.append((i*(i-1)//2+j,parts))
    return look,groups


@cache
def anchor_keys(t, edges):
    g = decode(t, edges)
    return [label(g, p) for p in anchor_plans(t)[0]]


class Term:
    def __init__(self, d, n, cost, alpha, beta):
        self.r = r = d["r"]
        require(0 <= r <= n-2)
        self.ell = ell = (n-r)//2
        self.g = decode(r, d["graph"])
        self.cuts = d["cuts"]
        self.cost = cost
        self.alpha = alpha
        self.beta = beta
        for a, q, v in self.cuts:
            require(a >= 0 and q > 0 and len(v) == 1 << r)
            require(all(abs(x) <= q for x in v))
        self.index, self.plain = self.build(d["flags"], d["vectors"], n, 0)
        self.lookup, self.spectral = self.build(d["anchors"], d["spectral"], n, 1)

    def build(self, flags, vectors, n, fixed):
        r, ell = self.r, self.ell
        require(not (flags or vectors) or 2*ell == n-r)
        index = {}
        for i, code in enumerate(flags):
            h = decode(r+ell, code)
            require(induced(h, range(r)) == self.g)
            for free in permutations(range(r+fixed,r+ell)):
                order = ((r,) if fixed else ()) + free
                prof = tuple(h[v] % (1 << r) for v in order)
                key = prof + (label(h, order),)
                require(index.setdefault(key, i) == i)
        require(all(len(row)==len(flags) for row in vectors))
        if not vectors:
            return {}, []
        unique = {}
        for col in zip(*vectors):
            unique.setdefault(col,len(unique))
        ids = [unique[col] for col in zip(*vectors)]
        return ({k:ids[i] for k,i in index.items()},
                [[sum(u*v for u,v in zip(x,y)) for y in unique] for x in unique])

    @cache
    def cut(self, i, j, edge):
        a, b = self.cost
        return sum(c*(b*edge*(q*q+v[i]*v[j])-2*a*q*q) for c, q, v in self.cuts)

    def value(self, profiles, edges):
        """Sum over all orders of the remaining positions."""
        t = len(profiles)
        total = 0
        if self.cuts:
            total += 2*factorial(t-2)*sum(
                self.cut(profiles[i], profiles[j], (edges >> (i*(i-1)//2+j)) & 1)
                for i in range(t) for j in range(i))
        if self.plain:
            ids = [self.index[tuple(profiles[i] for i in a)+(code,)]
                   for a, code in halves(t, edges)]
            total += factorial(self.ell)**2 * sum(self.plain[i][j] for i,j in zip(ids,reversed(ids)))
        if self.spectral:
            lookup, pairs = anchor_plans(t)
            ids = [self.lookup[tuple(profiles[i] for i in a)+(code,)]
                   for a,code in zip(lookup,anchor_keys(t,edges))]
            q = self.spectral
            s = 0
            for bit, parts in pairs:
                edge = edges >> bit & 1
                if edge:
                    s += 2000*sum(q[ids[i]][ids[j]] for i,j,_,_ in parts)
                s += (self.alpha*edge-self.beta)*sum(
                    q[ids[i]][ids[k]]+q[ids[j]][ids[l]] for i,j,k,l in parts)
            total += factorial(self.ell-1)**2*s
        return total


def matches(terms):
    result = defaultdict(lambda: defaultdict(list))
    for term in terms:
        for p in permutations(range(term.r)):
            result[term.r][label(term.g, p)].append((term, relabel(p)))
    return result


def evaluate(g, terms):
    n = len(g)
    total = 0
    for r, group in terms.items():
        for roots in combinations(range(n), r):
            key = label(g, roots)
            if key not in group:
                continue
            other = tuple(i for i in range(n) if i not in roots)
            prof = tuple(mask(g[i], roots) for i in other)
            edges = label(g, other)
            for term, convert in group[key]:
                total += term.value(tuple(convert[x] for x in prof), edges)
    return total




def cosine_weights(d):
    coeff = [Fraction((-1)**j * comb(2*d+1,d-j), 2*j+1) for j in range(d+1)]
    scale = 2*sum(coeff)**2
    return coeff[0]**2 / scale, sum(x*x for x in coeff[1:])/scale


@cache
def bernstein_change(n):
    """Map values at i/n to degree n Bernstein coefficients."""
    a = []
    for i in range(n+1):
        t = Fraction(i,n)
        a.append([comb(n,j)*t**j*(1-t)**(n-j) for j in range(n+1)] +
                 [Fraction(int(j==i)) for j in range(n+1)])
    for j in range(n+1):
        p = a[j][j]
        a[j] = [z/p for z in a[j]]
        for i in range(n+1):
            if i != j:
                a[i] = [u-a[i][j]*v for u,v in zip(a[i],a[j])]
    return [row[n+1:] for row in a]


def controls(row):
    return [sum(a*b for a,b in zip(row,c)) for c in bernstein_change(len(row)-1)]


def bisect(row):
    left, right = [], []
    while row:
        left.append(row[0])
        right.append(row[-1])
        row = [(u+v)/2 for u,v in zip(row,row[1:])]
    return left, right[::-1]


def positive_box(grid,level=0):
    if all(min(row)>=0 for row in grid):
        return
    require(level<28 and min(grid[i][j] for i in (0,-1) for j in (0,-1))>=0,
            "invalid eigenvalue polynomial")
    halves = [bisect(row) for row in zip(*grid)]
    positive_box([x[0] for x in halves],level+1)
    positive_box([x[1] for x in halves],level+1)


def polynomial_check(mass, coeff, a, b, v, low, high):
    # The integrand is x² Q(p,x). A strip with a sloping side is
    # parametrized by a bilinear interpolation of its corner points.
    powers = [(i,j) for i in range(7) for j in range(7-i)]
    for strip in range(3):
        grid = []
        for i in range(9):
            p = low+(high-low)*i/8
            points = [Fraction(167,1000)-Fraction(117,100)*p,
                      (Fraction(4,25)-p-b*v)/a, v, Fraction(3,20)]
            lo,hi = points[strip:strip+2]
            row = []
            for j in range(9):
                x = lo+(hi-lo)*j/8
                q = sum(c*p**r*x**s for (r,s),c in zip(powers,coeff) if c)
                if strip == 0:
                    row.append(mass*(Fraction(4,25)-p-a*x-b*v)-x*x*q)
                if strip == 1:
                    row.append(-q)
                if strip == 2:
                    row.append(mass*b*(v-x)-x*x*q)
            grid.append(controls(row))
        positive_box([controls(row) for row in zip(*grid)])


@cache
def cycle_count(g):
    """Number of orders with a cyclic edge at every step."""
    n = len(g)
    ways = {(1,0):1}
    for _ in range(1,n):
        extend = defaultdict(int)
        for (used,u),w in ways.items():
            nxt = g[u] & ~used
            while nxt:
                b = nxt & -nxt
                extend[used+b,b.bit_length()-1] += w
                nxt -= b
        ways = extend
    return n*sum(v for (_,u),v in ways.items() if g[u]&1)


@cache
def smaller(g):
    return [(canonical(induced(g, [u for u in vertices(g) if u!=v])),popcount(g[v]))
            for v in vertices(g)]


@cache
def trace_power(g,i,j):
    """8! times the sum over orders for p^i times the trace of A^j."""
    n = len(g)
    scale = factorial(8)
    if i:
        t = sum(d*trace_power(h,i-1,j) for h,d in smaller(g))
        require(t%(n-1)==0)
        return t//(n-1)
    if not j:
        return scale*factorial(n)
    if n==j:
        return scale*cycle_count(g)
    return sum(trace_power(h,0,j) for h,_ in smaller(g))


class Hinge:
    def __init__(self,data):
        self.active = bool(data.get("hinge"))
        if not self.active:
            return
        low,high = Fraction(*data["lo"]),Fraction(*data["hi"])
        require(Fraction(4,25)<=low and high<=Fraction(1,3))
        combined = [0]*28
        for d,milli,mass,coeff in data["hinge"]:
            require(1<=d and 2*d+1<data["big"] and 0<milli<150 and mass>0)
            require(len(coeff)==28 and all(c%factorial(8)==0 for c in coeff))
            a,b = cosine_weights(d)
            polynomial_check(mass, coeff, a, b, Fraction(milli,1000), low, high)
            combined = [u+w//factorial(8) for u,w in zip(combined,coeff)]
        self.coef = [(i,j,c) for (i,j),c in zip([(i,j) for i in range(7)
                     for j in range(2,9-i)],combined) if c]

    def value(self,g):
        if not self.active:
            return 0
        total = sum(c*(trace_power(g,i+j,0)-trace_power(g,i,j)) for i,j,c in self.coef)
        return total



def verify(data):
    n = data["n"]
    lo, hi, cost = data["lo"], data["hi"], data["cost"]
    big, alpha, beta = data["big"], data["alpha"], data["beta"]
    require(n == 9 and big >= 100 and cost == [2,25])
    require(alpha == 1170 and beta == 167)
    require(0 <= Fraction(*lo) < Fraction(*hi) <= Fraction(1,3))
    rows = [Growth(k, n, big) for k in data["growth"]]
    pts = PointWeights(data)
    hinge = Hinge(data)
    terms = matches([Term(d,n,cost,alpha,beta) for d in data["terms"]])
    graphs = {()}
    for k in range(1,n+1):
        canonical.cache_clear()
        graphs = extensions(graphs)
        print("Order", k, "types", len(graphs), flush=True)
    canonical.cache_clear()
    values = {}
    for i,g in enumerate(sorted(graphs)):
        values[g] = hinge.value(g) + pts.value(g) + sum(r.value(g) for r in rows) + evaluate(g,terms)
        if (i+1)%200 == 0:
            print("Checked", i+1, "maximum", max(values.values()), flush=True)
    trace_power.cache_clear()
    smaller.cache_clear()
    cycle_count.cache_clear()
    print("Largest coefficient", max(values.values()))
    require(max(values.values()) < 0, "coefficient test failed")
    print("PASS  Degree range", Fraction(*lo), "through", Fraction(*hi), "threshold", big)
    return values


def integer_only(s):
    raise ValueError("expected integers")


if __name__ == "__main__":
    for filename in sys.argv[1:] or ["middle.json.gz", "lower.json.gz"]:
        with gzip.open(Path(__file__).with_name(filename), "rt") as stream:
            verify(json.load(stream, parse_float=integer_only, parse_constant=integer_only))

