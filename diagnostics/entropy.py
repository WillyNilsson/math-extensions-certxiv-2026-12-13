"""Exact coefficient checks and a separate high-precision channel sanity test."""
from decimal import Decimal as D, localcontext
from math import gcd
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache


@lru_cache(maxsize=None)
def factors(n):
    if n < 1:
        raise ValueError("use a positive integer")
    p, out = 2, []
    while p*p <= n:
        times = 0
        while n % p == 0:
            n //= p
            times += 1
        if times:
            out.append((p,times))
        p += 1
    if n > 1:
        out.append((n,1))
    return dict(out)


def power_of_two(n):
    return n > 0 and n & (n-1) == 0


def coordinates(a,b):
    """Integer-scaled entropy row and the log-odds row on odd primes."""
    n = a+b
    x,y,z = factors(a),factors(b),factors(n)
    cols = sorted((set(x)|set(y)|set(z))-{2})
    return [(n*z.get(p,0)-a*x.get(p,0)-b*y.get(p,0),
             y.get(p,0)-x.get(p,0)) for p in cols]


def rank(matrix):
    if not matrix:
        return 0
    u,v = matrix[0]
    if not u and not v:
        return rank(matrix[1:])
    return 2 if any(u*y != v*x for x,y in matrix) else 1


def bernoulli(nmax):
    number = Counter()
    for n in range(2,nmax+1):
        for a in range(1,n//2+1):
            b = n-a
            if gcd(a,b)!=1:
                continue
            matrix = coordinates(a,b)
            r = rank(matrix)
            if a == b:
                name,expected = "fair",0
            elif a==1 and power_of_two(b):
                name,expected = "constant_variance",1
                if any(c for _,c in matrix):
                    raise AssertionError((a,b,"variance row"))
            elif a==1 and power_of_two(n):
                name,expected = "quadratic_relation",1
                if any(h != -b*t for h,t in matrix):
                    raise AssertionError((a,b,"quadratic identity"))
            else:
                name,expected = "rank_two",2
            if r != expected:
                raise AssertionError((a,b,r,expected))
            number[name] += 1
    return {"denominator_at_most":nmax, "cases":sum(number.values()),"classes":dict(number)}


def rational_z(nmax):
    number = Counter()
    for v in range(2,nmax+1):
        for u in range(1,v):
            if gcd(u,v)!=1:
                continue
            b = v-u
            # t=(b/v)^(b/u) is rational iff every prime valuation is integral.
            powers = list(factors(b).values()) + list(factors(v).values())
            integral = all((b*x)%u == 0 for x in powers)
            if integral != (u==1):
                raise AssertionError((v,u,"rational exponent"))
            if integral:
                num = v**v + b**b
                if num % 2 == 0 or gcd(num,v*b) != 1 or num <= 1:
                    raise AssertionError((v,b,"new prime obstruction"))
            number["rational_t" if integral else "irrational_t"] += 1
            if b==1 and power_of_two(v):
                number["algebraic_variance"] += 1
    return {"denominator_at_most":nmax,"cases":number["rational_t"]+number["irrational_t"],
            "counts":dict(number)}


def z_numerics():
    # Compute output probabilities, information density and conditional divergences
    # directly and compare them with the proposed closed forms.
    with localcontext() as ctx:
        ctx.prec = 78
        one = D(1)
        logtwo = D(2).ln()
        values = [D(u)/D(v) for v in range(2,20) for u in range(1,v) if gcd(u,v)==1]
        values += [one-one/D(p).sqrt() for p in [2,3,5,7,11,13,17,19,23,29]]
        worst = D(0)
        for a in values:
            b = one-a
            t = ((b/a)*b.ln()).exp()
            z = one+a*t
            x = t/z
            output = (one-x*a,x*a)
            capacity = z.ln()/logtwo
            var = x*b/a*(b.ln()/logtwo)**2
            if not (0 < x < 1 and 0 < capacity < 1 and var > 0):
                raise AssertionError("range")
            moment = D(0)
            for weight,row in ((one-x,(one,D(0))),(x,(b,a))):
                divergence = D(0)
                for prob,q in zip(row,output):
                    if prob:
                        info = (prob/q).ln()/logtwo
                        divergence += prob*info
                        moment += weight*prob*(info-capacity)**2
                worst = max(worst,abs(divergence-capacity))
            worst = max(worst,abs(moment-var))
        if worst >= D("1e-65"):
            raise AssertionError("information density mismatch")
        return {"cases":len(values),"decimal_precision":78,"absolute_tolerance":"1e-65"}


def joint():
    # Stack the exponents of the two ratios, reducing rows over Q.
    def degree(laws,channels=()):
        basis = {}
        pairs = [((u+v,u),(v,u)) for u,v in laws]
        for k in channels:
            n = k+1
            pairs.append(((n**n+k**k,n**n),(k,n)))
        for pair in pairs:
            for a,b in pair:
                row = Counter(factors(a))
                row.subtract(factors(b))
                active = {p:F(x) for p,x in row.items() if p!=2 and x}
                while active:
                    pivot = min(active)
                    scale = active[pivot]
                    if pivot not in basis:
                        basis[pivot] = {p:x/scale for p,x in active.items()}
                        break
                    for p,x in basis[pivot].items():
                        active[p] = active.get(p,F(0))-x*scale
                    active = {p:x for p,x in active.items() if x}
        return len(basis)
    cases = [[(1,5)],[(1,9)],[(1,5),(1,9)],[(1,5),(1,13)],[(1,5),(1,13),(1,29)],
             [(1,5),(1,13),(1,37)]]
    ranks = [degree(ls) for ls in cases]
    if ranks != [2,2,2,4,5,6]:
        raise AssertionError(("joint rank",ranks))
    # Separate rank-two pairs sharing a prime can have joint rank three.
    mixed = [degree([(1,30)]),degree([], [2]),degree([(1,30)],[2])]
    if mixed != [2,2,3]:
        raise AssertionError("mixed rank")
    for x,y,z in [(F(0),F(1),F(4)),(F(3,5),F(8,3),F(-2,3)),(F(2),F(4),F(-1))]:
        # x,y,z stand for the three formal base-2 logarithms of 3, 5 and 31.
        L = 1+x+y
        H,V = z-F(30,31)*L,F(30,31**2)*L**2
        C,D = z-3*x,F(24,31)*(1-x)**2
        a,b = 30*V,F(93,8)*D
        if ((C-H+3)**2-a-b)**2!=4*a*b:
            raise AssertionError("mixed relation")
    # Coefficients of log 3, log 5 in 2*(H_2-1)+(18/5)*(H_1-1).
    if 2*F(-9,5)+F(18,5) != 0 or 2+F(18,5)*F(-5,6) != -1:
        raise AssertionError("elimination")
    for k in range(2,257):
        a,b = k,k+1
        z = b**b + a**a
        if z%2!=1 or gcd(z,a*b)!=1:
            raise AssertionError("shared prime")
        # Rational samples of formal logs X=log(k), Y=log(k+1).
        W = F(b*a**a,z)
        for X,Y in [(F(0),F(1)),(F(7,11),F(5,2)),(F(-1,4),F(-2,3))]:
            H = Y-F(a,b)*X
            V = F(a,b*b)*X**2
            Vz = W*a*(X-Y)**2
            if (Vz/(W*a)-H**2-V/a)**2 != 4*H**2*V/a:
                raise AssertionError("common-parameter identity")
    return {"ranks":ranks,"channel_identity_samples":3*255,"mixed_ranks":mixed}


def run():
    # Two distinct exceptional curves H, V and one fully independent pair.
    if [rank(coordinates(1,d-1)) for d in (2,3,4,5,6)] != [0,1,1,1,2]:
        raise AssertionError("small cases")
    first = [(u,n) for n in range(2,7) for u in range(1,n//2+1)
             if gcd(u,n)==1 and rank(coordinates(u,n-u))==2]
    if first != [(2,5),(1,6)]:
        raise AssertionError("smallest rank-two cases by denominator")
    if F(5,6)*(1-F(5,6)) != F(5,36):
        raise AssertionError("variance coefficient")
    return {"joint":joint(),"bernoulli":bernoulli(512),"first_rank_two":[list(e) for e in first],
            "rational_z":rational_z(256),
            "z_information_density":z_numerics()}


if __name__ == "__main__":
    print(run())
