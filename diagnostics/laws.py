"""Exact rational-channel constructions. Rational arithmetic throughout.
Log moments are polynomials in the natural logs of the primes. Equality
of their coefficients is sufficient for every check below.
"""
from collections import Counter
from fractions import Fraction as Q
from math import gcd, lcm
from random import Random


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def vector(x):
    """An integer exponent vector for a positive rational."""
    require(isinstance(x,Q) and x>0,"positive rational ratio")
    out = Counter()
    for n,sign in ((x.numerator,1),(x.denominator,-1)):
        p = 2
        while p*p<=n:
            while n%p==0:
                n //= p
                out[p] += sign
            p += 1
        if n>1:
            out[n] += sign
    return out


def moments(atoms):
    # The law is on the centered multiplicative ratios u=R/B.
    mean, gram = Counter(), Counter()
    for weight, ratio in atoms:
        v = vector(ratio)
        for i,a in v.items():
            mean[i] += weight*a
            for j,b in v.items():
                gram[i,j] += weight*a*b
    return mean,gram


def inverse(atoms):
    return sum(p/r for p,r in atoms)


def prescribe(B,terms,positive=False):
    """Construct a finite law for sum c*log(r)^2 at capacity log(B).
    To force strictly positive channel entries, mix with the reflection.
    """
    require(B>1 and all(c>=0 and r>=1 for c,r in terms),"inputs")
    _,target = moments(terms)
    if positive and not any(target.values()):
        raise ValueError("positive rows cannot have zero optimal variance here")
    m = 1
    while True:
        if sum(c for c,r in terms)<=m and sum(c*(r-1) for c,r in terms)<=(m+1)*(B-1):
            law = [(1-sum((c for c,r in terms),Q(0))/m, Q(1))]
            for c,r in terms:
                law += [(c/(m*(m+1)),r**m),(c/(m+1),1/r)]
            lo = inverse(law)
            require(lo<=B,"sufficient inverse-moment bound")
            if not positive or lo==B:
                break
            flip = [(p,1/r) for p,r in law]
            hi = inverse(flip)
            if hi>=B:
                t = (B-lo)/(hi-lo)
                law = [(p*(1-t),r) for p,r in law]+[(p*t,r) for p,r in flip]
                require(inverse(law)==B,"strict positivity")
                break
        m *= 2
    mean,actual = moments(law)
    require(not any(mean.values()) and actual==target,"symbolic first two moments")
    return [(p,r) for p,r in law if p]


def histogram(B,laws,positive):
    """No expanded row allocation for large common denominators."""
    N = lcm(*[(p/(B*u)).denominator for law in laws for p,u in law])
    for law in laws:
        counts = [(N*p/(B*u),B*u/N) for p,u in law]
        filled = sum(k for k,w in counts)
        require(filled<=N and (not positive or filled==N),"row occupancy")
        require(all(k>0 and k.denominator==1 and w>0 for k,w in counts),"frequencies")
        require(sum(k*w for k,w in counts)==1,"stochastic row")
        recovered = [(k*w,N*w/B) for k,w in counts]
        require(recovered==law,"row law")
    return N


def shifts(row):
    return [row[t:]+row[:t] for t in range(len(row))]


def vertices(W):
    width = len(W)
    m = len(W[0])
    J = lcm(m,*(w.denominator for row in W for w in row))
    # Integer rays in the homogeneous problem. Cut the orthant
    # successively with the first m-1 column constraints.
    rays = [(1<<i,tuple(int(i==j) for j in range(width))) for i in range(width)]
    for col in range(m-1):
        a = [int(row[col]*J)-J//m for row in W]
        positive,negative,on = [],[],[]
        have = [0]*width
        for i,(mask,r) in enumerate(rays):
            value = sum(v*t for v,t in zip(a,r))
            if not value:
                on.append((mask,r))
            else:
                (positive if value>0 else negative).append((value,mask,r))
            for j,t in enumerate(r):
                if t:
                    have[j] |= 1<<i
        # A pair is adjacent precisely when only those two rays have
        # support in the union. An edge has at most col+2 coordinates.
        for vp,mp,rp in positive:
            for vn,mn,rn in negative:
                face = mp|mn
                if face.bit_count()>col+2:
                    continue
                forbid = (1<<width)-1-face
                others = 0
                while forbid:
                    bit = forbid & -forbid
                    others |= have[bit.bit_length()-1]
                    forbid -= bit
                if len(rays)-others.bit_count()!=2:
                    continue
                point = [vp*y-vn*x for x,y in zip(rp,rn)]
                g = gcd(*point)
                on.append((face,tuple(t//g for t in point)))
        rays = on
    return rays


def independent(W,B,variances):
    """Primal and entropy upper bounds, including one strictly slack row."""
    m = len(W[0])
    q = [Q(1,m)]*m
    def entropy_factor(row):
        # 2^(D H) for common denominator D. No logarithm evaluations.
        D = lcm(*(w.denominator for w in row))
        v = Q(1)
        for w in row:
            if w:
                v /= w**int(w*D)
        return D,v
    for row in W:
        D,v = entropy_factor(row)
        require(v==(m/B)**D,"exact active entropy")
    D,v = entropy_factor(q)
    require(v==m**D and v>(m/B)**D,"extra row strictly worse")
    require([sum(c)/len(W) for c in zip(*W)]==q,"uniform input hits upper bound")
    rays = vertices(W)
    require(len({mask for mask,r in rays})==len(rays),"distinct supports")
    J = lcm(m,*(v.denominator for row in W for v in row))
    columns = [[int(v*J) for v in col] for col in zip(*W)]
    values = set()
    for mask,r in rays:
        s = sum(r)
        require(min(r)>=0 and s>0 and mask==sum(1<<j for j,t in enumerate(r) if t),"support")
        require(all(sum(t*w for t,w in zip(r,c))==s*(J//m) for c in columns),"vertex output")
        values.add((sum(r[:m])*variances[0]+sum(r[m:])*variances[1])/s)
    require(min(values)==min(variances) and max(values)==max(variances),"vertex extremes")
    return {"vertices":len(rays),"distinct_vertex_variances":len(values),
            "min_support":min(mask.bit_count() for mask,r in rays),
            "max_support":max(mask.bit_count() for mask,r in rays)}


def bracket():
    count = 0
    exact = 0
    for B in map(Q,("5/4","3/2","2","3")):
        for r in map(Q,("8/7","3/2","5/4","2","9/5")):
            for n in range(1,9):
                if r**n<=B:
                    continue
                def law(m):
                    return [(Q(m,n+m),r**(-n)),(Q(n,n+m),r**m)]
                m = 1
                while inverse(law(m))<B:
                    m += 1
                    require(m<4000,"diagnostic range")
                low,high = law(m-1),law(m)
                x,y = inverse(low),inverse(high)
                require(x<B<=y,"bracket")
                t = (B-x)/(y-x)
                mixture = [(w*p,u) for w,a in ((1-t,low),(t,high)) for p,u in a if w*p]
                require(inverse(mixture)==B and min(u for p,u in mixture)==r**(-n),"support bound")
                mean,gram = moments(mixture)
                require(not any(mean.values()) and
                        gram==moments([(n*(m-1+t),r)])[1],"variance grid")
                histogram(B,[mixture],True)
                count += 1
                exact += int(t==1)
    return {"brackets":count,"two_point_equalities":exact}


def example(B,rows):
    N = len(rows[0])
    q = [Q(1,N)]*N
    variances = []
    for row in rows:
        require(len(row)==N and sum(row)==1 and min(row)>=0,"probability vector")
        law = [(w,N*w/B) for w in row if w]
        mean,gram = moments(law)
        require(not any(mean.values()),"mean")
        require(all(k==(2,2) or not v for k,v in gram.items()),"dyadic centered log")
        variances.append(gram[2,2])
        group = shifts(row)
        require([sum(c)/N for c in zip(*group)]==q,"uniform output")
        require(inverse(law)==B*sum(w>0 for w in row)/N,"reciprocal identity")
    # Check all shifted rows against the actual output of each mixed prior.
    W = [v for row in rows for v in shifts(row)]
    seen = 0
    for j in range(13):
        t = Q(j,12)
        p = [(1-t)/N]*N+[t/N]*N
        out = [sum(a*b for a,b in zip(p,c)) for c in zip(*W)]
        require(out==q,"mixed output")
        law = [(w*a,w/out[y]/B) for a,row in zip(p,W) for y,w in enumerate(row) if w]
        mean,gram = moments(law)
        require(not any(mean.values()) and
                gram[2,2]==(1-t)*variances[0]+t*variances[1],"mixed moments")
        seen += 1
    return {"mixtures":seen,"fiber":independent(W,B,variances),
            "B":str(B),"outputs":N,"inputs":len(W),"positive":min(map(min,W))>0,
            "minimum":str(min(variances)),"maximum":str(max(variances))}


def bins(b,m):
    """Two optimal priors, at exactly m times the squared capacity apart."""
    D = b**(m+1)
    rate = Q(1,m+1)
    output = [rate/D]*D+[(1-rate)/b]*b
    require(sum(output)==1,"reference law")
    rows = []
    for x in range(D):
        weights = [Q(0)]*D
        weights[x] = rate
        rows.append(weights+output[D:])
    rows += [[b*t if j%b==x else Q(0) for j,t in enumerate(output)] for x in range(b)]
    for group,mult in ((rows[:D],m),(rows[D:],0)):
        require([sum(c)/len(group) for c in zip(*group)]==output,"averaged output")
        for row in group:
            law = [(w,w/(q*b)) for w,q in zip(row,output) if w]
            mean,gram = moments(law)
            require(sum(row)==1 and not any(mean.values()) and gram==moments([(Q(mult),Q(b))])[1],
                    "dimension bound construction")
    return len(rows)


def run():
    # 5 outputs, 10 inputs, one zero-variance endpoint.
    small = example(Q(5,4),[[Q(1,4)]*4+[Q(0)],[Q(1,2)]+[Q(1,8)]*4])
    # Positive rows, 12 outputs, exactly one bit of capacity.
    def row(pattern):
        return [Q(2)**(1+i)/12 for i,count in pattern for _ in range(count)]
    full = example(Q(2),[row([(-4,4),(-2,5),(-1,1),(1,2)]),row([(-3,8),(-1,2),(1,2)])])
    require((small["minimum"],small["maximum"])==("0","1"),"small interval")
    require((full["minimum"],full["maximum"])==("9/4","7/3"),"positive interval")
    rng = Random(8141)
    count,largest = 0,0
    for positive in (False,True):
        for B in map(Q,("5/4","3/2","2","5/2")):
            for case in range(20):
                def term():
                    c = Q(rng.randrange(1,7),rng.randrange(2,7))
                    r = Q(rng.choice(("3/2","7/5","2","3","5/3")))
                    return c,r
                goals = [[term() for _ in range(1+case%3)] for i in range(3)]
                if not positive:
                    goals[0] = []
                laws = [prescribe(B,terms,positive) for terms in goals]
                N = histogram(B,laws,positive)
                largest = max(largest,N.bit_length())
                count += 1
    try:
        prescribe(Q(2),[(Q(1),Q(1))],True)
    except ValueError:
        pass
    else:
        raise AssertionError("impossible positive endpoint accepted")
    counts = [bins(b,m) for b in (2,3,4) for m in (1,2,3)]
    return {"bin_tests":len(counts),"bin_rows":sum(counts),"examples":[small,full],"mixture_checks":small["mixtures"]+full["mixtures"],
            "lower_envelope":bracket(),"histograms":count,
            "row_laws":3*count,"largest_output_count_bits":largest}


if __name__=="__main__":
    print(run())
