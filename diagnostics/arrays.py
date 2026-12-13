"""Prime-power overhead and exact two-coordinate array tests, using integers only."""
from bisect import bisect_left
from fractions import Fraction
from itertools import combinations
from math import isqrt


def alphabet_window(limit):
    bound = 2*limit
    prime = [True]*(bound+1)
    prime[0] = prime[1] = False
    for p in range(2, isqrt(bound)+1):
        if prime[p]:
            for i in range(p*p,bound+1,p):
                prime[i] = False
    powers = set()
    for p in range(2,bound+1):
        if prime[p]:
            q = p
            while q <= bound:
                powers.add(q)
                q *= p
    values = sorted(powers)
    exceptions = []
    best = Fraction(0)
    where = []
    second, at = Fraction(0), []
    for x in range(2,limit+1):
        q = values[bisect_left(values,x)]
        if q < x or 6*q > 7*x:
            raise AssertionError((x,q))
        if 10*q>=11*x:
            exceptions.append([x,q])
        ratio = Fraction(q,x)
        if x != 6:
            if ratio > second:
                second, at = ratio, [[x,q]]
            elif ratio == second:
                at.append([x,q])
        if ratio > best:
            best,where = ratio,[(x,q)]
        elif ratio == best:
            where.append((x,q))
    if limit >= 20 and (second != Fraction(23,20) or at != [[20,23]]):
        raise AssertionError("unexpected second extremum")
    return {"at_least_11_over_10":exceptions,"through":limit,"largest_factor":str(best),"where":[list(z) for z in where],
            "excluding_six":str(second),"excluding_six_where":at}


def cover_certificate():
    """Short independent cover up to the start of Dusart's estimate."""
    cover = [
        2, 3, 4, 5, 8, 9, 11, 13, 16, 19, 23,
        27, 32, 37, 43, 49, 53, 61, 71, 81, 89, 103,
        113, 131, 151, 173, 199, 229, 263, 293, 337, 383, 439,
        503, 577, 661, 761, 863, 991, 1129, 1297, 1489, 1709, 1951,
        2243, 2579, 2963, 3407, 3919, 4507, 5179, 5953, 6841, 7867, 9043,
        10399, 11959, 13751, 15809, 18181, 20903, 24029, 27631, 31771, 36529, 41999,
        48299, 55541, 63863, 73441, 84457, 97117, 111667, 128413, 147673, 169823, 195281,
        224569, 258253, 296987, 341521, 392741, 451637]
    left = 2
    for q in cover:
        if left in (6,20):
            left += 1
        p = next((p for p in range(2,isqrt(q)+1) if q % p == 0),q)
        rem = q
        while rem % p == 0:
            rem //= p
        if rem != 1:
            raise AssertionError(("not a prime power",q))
        if not (left <= q and 20*q < 23*left):
            raise AssertionError(("range gap",left,q))
        left = q + 1
    if left <= 396738:
        raise AssertionError("certificate ends too soon")
    return {"cover_excluding_6_and_20":cover,"through":left-1,
            "order_examples":[7**(6*j+1) for j in range(4)]}


def field(p, coeff):
    """Polynomial remainder arithmetic, with low-order digits first."""
    r = len(coeff)
    q = p**r
    digits = [[(i//(p**j))%p for j in range(r)] for i in range(q)]
    def code(v):
        return sum((v[i]%p) * p**i for i in range(r))
    def mul(a,b):
        terms = [0]*(2*r-1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                terms[i+j] += x*y
        for k in range(2*r-2,r-1,-1):
            for i,t in enumerate(coeff):
                terms[k-r+i] -= terms[k]*t
        return code(terms)
    plus = [[code([x+y for x,y in zip(a,b)]) for a in digits] for b in digits]
    times = [[mul(a,b) for a in digits] for b in digits]
    if any(set(row)!=set(range(q)) for row in times[1:]):
        raise AssertionError(("non-field",p,coeff))
    return q,plus,times


def completion_checks(cols,q):
    """Hide one or two columns of the field construction. Compute the
    graph of noncoincidence using only the visible columns, then compare
    recovered cliques with the hidden fibers as sets of sets."""
    ix = range(q*q)
    def complement(removed):
        visible = [col for i,col in enumerate(cols) if i not in removed]
        return [{y for y in ix if y!=x and all(c[x]!=c[y] for c in visible)} for x in ix]
    def true_lines(removed):
        return {frozenset(x for x in ix if cols[i][x]==a) for i in removed for a in range(q)}
    counts = [0,0]
    for i in range(q+1):
        nb = complement([i])
        lines = {frozenset(nb[x]|{x}) for x in ix}
        if lines!=true_lines([i]):
            raise AssertionError(("one missing column",q,i))
        counts[0] += 1
    if q>=5:
        for i,j in combinations(range(q+1),2):
            nb = complement([i,j])
            if any(len(nb[x])!=2*(q-1) or
                   any(len(nb[x]&nb[y])!=(q-2 if y in nb[x] else 2) for y in ix if y!=x)
                   for x in ix):
                raise AssertionError("intersection counts")
            cliques = {frozenset({x,y}|(nb[x]&nb[y])) for x in ix for y in nb[x]}
            if cliques!=true_lines([i,j]):
                raise AssertionError(("two missing columns",q,i,j))
            counts[1] += 1
    return counts


def array(p,coeff):
    q,plus,times = field(p,coeff)
    cols = [[plus[x][times[t][y]] for x in range(q) for y in range(q)] for t in range(q)]
    cols.append([y for _ in range(q) for y in range(q)])
    count = 0
    for i,j in combinations(range(q+1),2):
        pairs = {a*q+b for a,b in zip(cols[i],cols[j])}
        if len(pairs) != q*q:
            raise AssertionError((q,i,j))
        count += 1
    return {"q":q, "rows":q*q, "columns":q+1, "pairs":count,
            "hidden_columns":completion_checks(cols,q) if q<=9 else [0,0]}


def nearfield():
    """Order nine with a Frobenius twist. Include an incidence certificate
    that the projective completion is not Desarguesian."""
    q,add,mul = field(3,[1,0])
    squares = {mul[i][i] for i in range(1,q)}
    def act(a,y):
        return mul[a][y if a in squares else mul[mul[y][y]][y]]
    table = [[add[x][act(a,y)] for x in range(q) for y in range(q)] for a in range(q)]
    table.append([y for x in range(q) for y in range(q)])
    for c,d in combinations(table,2):
        if len(set(zip(c,d)))!=q*q:
            raise AssertionError("twisted columns")
    def line(x,y):
        result = [(j,c[x]) for j,c in enumerate(table) if c[x]==c[y]]
        if len(result)!=1:
            raise ValueError("two different points required")
        return result[0]
    def meet(l,r):
        i,a = l
        j,b = r
        return next(x for x in range(q*q) if table[i][x]==a and table[j][x]==b)
    first,second = [74,5,55],[37,6,12]
    through = [line(a,b) for a,b in zip(first,second)]
    cross = [meet(line(first[i],first[j]),line(second[i],second[j]))
             for i,j in combinations(range(3),2)]
    if not (len(set(through))==3 and all(table[i][0]==v for i,v in through)
            and all(line(t[0],t[1])!=line(t[1],t[2]) for t in (first,second,cross))
            and len(set([0]+first+second+cross))==10):
        raise AssertionError("Desargues witness")
    return {"hidden":completion_checks(table,q),"triangles":[first,second],
            "crossings":cross,"through_origin":through}


def order_four():
    """The two-omitted-column conclusion fails at q=4 for the cyclic law."""
    rows = list(range(16))
    def graph(add):
        triples = [(i//4,i%4,add(i//4,i%4)) for i in rows]
        if any(len({(v[i],v[j]) for v in triples})!=16 for i,j in combinations(range(3),2)):
            raise AssertionError("not a tight array")
        nb = [{j for j in rows if all(a!=b for a,b in zip(triples[i],triples[j]))} for i in rows]
        if any(len(B)!=6 for B in nb) or any(len(nb[i]&nb[j])!=2 for i,j in combinations(rows,2)):
            raise AssertionError("intersection counts")
        lines = [frozenset(c) for c in combinations(rows,4) if all(j in nb[i] for i,j in combinations(c,2))]
        classes = [L for L in combinations(lines,4) if len(set().union(*L))==16]
        return [len(lines),len(classes)]
    result = {"cyclic":graph(lambda x,y:(x+y)%4), "field":graph(lambda x,y:x^y)}
    if result!={"cyclic":[0,0],"field":[8,2]}:
        raise AssertionError("order four exception")
    return result


def periodic():
    """Reconstruct the certificate and the complete schedule independently."""
    f = Fraction
    kernel = {1:2,2:-2,3:-2,5:-2,6:1,7:-2,10:1,14:1,21:1,42:-1,70:-1,210:1}
    lower = {6:1,11:-1,13:-1,14:1,19:-1}
    upper = {6:1,10:1,11:-1,13:-1,15:2,17:-1,23:-1,28:1,36:1}
    if sum(f(a,d) for d,a in kernel.items())!=0 or any(210%d for d in kernel):
        raise AssertionError("period")
    K = [sum(a*(t//d) for d,a in kernel.items()) for t in range(421)]
    for t in range(1,421):
        L = K[t]+sum(a for d,a in lower.items() if t>=d)
        U = K[t]+sum(a for d,a in upper.items() if t>=d)
        if not (0<=K[t]<=3 and L<=2<=U and (t<210 or K[t]==K[t-210])):
            raise AssertionError(("certificate",t))
    if [sum(-210*a//d for d,a in kernel.items() if d%p==0) for p in (2,3,5,7)] != [146,99,65,42]:
        raise AssertionError("log coefficients")
    a,b = 2**146*3**99*5**65*7**42, 2**572
    if not (1000*a<839*b and 1000*b<1194*a):
        raise AssertionError("log comparison")
    l,u,e = f(0),f(54,10),0
    bounds = []
    for _ in range(6):
        def step(c,terms,positive,negative):
            return (c+sum(f(a,d)*(positive if a>0 else negative) for d,a in terms.items()))/2
        l,u,e = (f(int(10000*step(f(1887,1000),lower,l,u)),10000),
                 f(1+int(10000*step(f(18873,10000),upper,u,l)),10000),5*e+14)
        bounds.append([str(l),str(u),e])
    if not (l>=f(9361,10000) and u<=f(10666,10000) and e==54684):
        raise AssertionError("rounds")
    x, steps = 1024, 0
    powers = set()
    for p in range(2,20000):
        if any(p%d==0 for d in range(2,isqrt(p)+1)):
            continue
        q = p
        while q<331_000_000:
            powers.add(q)
            q *= p
    while x < 2**28:
        x = max(q for q in powers if x<=q and 20*q<23*x)+1
        steps += 1
    return {"period":210,"rounds":bounds,"tiles":steps,"through":x-1}


def run():
    # The monic leading coefficient is implicit. For degree one use x.
    examples = [(2,[0]),(3,[0]),(2,[1,1]),(5,[0]),(7,[0]),(2,[1,1,0]),
                (3,[1,0]),(2,[1,1,0,0]),(5,[2,0]),(3,[1,2,0]),
                (2,[1,0,1,0,0]),(7,[1,0])]
    data = [array(p,c) for p,c in examples]
    if pow(23,330,4*9*121)!=1 or pow(7,6,36)!=1:
        raise AssertionError("prime-power progression")
    return {"twisted_order_nine":nearfield(),"periodic":periodic(),"order_four":order_four(),"window":alphabet_window(400_000),
            "completion_tests":[sum(x["hidden_columns"][j] for x in data) for j in (0,1)], "certificate":cover_certificate(), "arrays":data,
            "coordinate_pairs":sum(z["pairs"] for z in data)}


if __name__ == "__main__":
    print(run())
