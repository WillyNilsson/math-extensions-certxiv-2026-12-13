"""Reproduce the two channels and solve the Laurent systems over Q.

No numerical root finder or external packages. Field elements are power
basis tuples modulo a monic polynomial. Only integer and fraction tests
determine the reported results.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, lcm


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def golden():
    # A pair represents a + b sqrt(5).
    def add(*terms):
        return tuple(sum(c) for c in zip(*terms))

    def scale(a, v):
        return tuple(a*x for x in v)

    def mul(v, w):
        a,b = v
        c,d = w
        return (a*c+5*b*d, a*d+b*c)

    def positive(v):
        a,b = v
        if b == 0:
            return a>0
        if b>0:
            return a>=0 or 5*b*b>a*a
        return a>0 and a*a>5*b*b

    def power(n):
        base = Q(1 if n>=0 else -1,2),Q(1,2)
        out = (Q(1),Q(0))
        for _ in range(abs(n)):
            out = mul(out,base)
        return out

    def mass(v, d=1):
        return scale(Q(1,d),v)

    exp = [2,-2,-3]
    q = [mass((3,1),60),mass((3,-1),12),mass((-4,2),15)]
    target = [scale(n,v) for n,v in zip([6,6,3],q)]
    require(all(map(positive,q)) and add(*target)==(1,0),"output")
    require(add(*(scale(n,v) for n,v in zip(exp,target)))==(0,0),"mean exponent")
    require(add(*(scale(n*n,v) for n,v in zip(exp,target)))==(0,2),"second moment")
    p = [mass((3,-1),6)]*6+[mass((-2,1),3)]*3
    require(all(map(positive,p)) and add(*p)==(1,0),"input")
    rows = []
    for x in range(9):
        row = [Q(int(x!=j),10) for j in range(6)]
        row += [Q(int(x==j),2) for j in range(6)]
        row += [Q(2*int(x==j+6),5) for j in range(3)]
        require(sum(row)==1 and min(row)>=0,"row")
        require(sum(w*exp[y//6] for y,w in enumerate(row))==0,"row mean")
        for y,w in enumerate(row):
            if w:
                require(mul((w,0),power(exp[y//6]))==scale(3,q[y//6]),"ratio")
        rows.append(row)
    for y,col in enumerate(zip(*rows)):
        require(add(*(scale(w,v) for w,v in zip(col,p)))==q[y//6],"pW")
        if y>=6:
            require([i for i,w in enumerate(col) if w]==[y-6],"recover p")
    # Positive channel. Each shift within a type has the same counts.
    sizes = [198,990,396]
    kinds = [[35,13,0],[36,8,4]]
    total = sum(sizes)
    low,high = Q(1,4608),Q(1,72)
    shifts = lcm(*sizes)
    require(high/low==2**6 and 990*low*2**4==Q(55,16),"capacity")
    for n,v,t in zip(sizes,exp,target):
        require(scale(Q(n,990),power(v))==t,"second output")
    ends = []
    for kind in kinds:
        group = [k*high+(n-k)*low for n,k in zip(sizes,kind)]
        require(sum(group)==1 and sum(kind)*high==Q(2,3),"high mass")
        require(sum(t*v for t,v in zip(group,exp))==0,"positive mean")
        for n,k,t in zip(sizes,kind,group):
            require(0<=k<=n and shifts%n==0,"shift sizes")
            # Sum a whole period at one column, the others are translates.
            col = sum(high if i%n<k else low for i in range(shifts))
            require(col*n==t*shifts,"cyclic average")
        ends.append(group[2])
    require(positive(add(target[2],(-ends[0],0))) and
            positive(add((ends[1],0),scale(-1,target[2]))),"mixture exists")
    return {"small":[len(rows),len(rows[0])],"positive":[shifts*len(kinds),total],
            "third_masses":list(map(str,ends)),"exponentiated":["3","55/16"]}


def solve(cols, rhs):
    a = [list(r)+[v] for r,v in zip(zip(*cols),rhs)]
    n = len(cols)
    require(len(a)==n,"square system")
    for i in range(n):
        pivot = next((j for j in range(i,n) if a[j][i]),None)
        if pivot is None:
            return None
        a[i],a[pivot] = a[pivot],a[i]
        a[i] = [v/a[i][i] for v in a[i]]
        for j in range(n):
            if j!=i and a[j][i]:
                a[j] = [u-a[j][i]*v for u,v in zip(a[j],a[i])]
    return [r[-1] for r in a]


def interpolation(d):
    # p(T)=(T-2)(T+1)^(d-1)-1/H. The reciprocal scaled polynomial
    # is Eisenstein at 2. Other roots have modulus less than 3/2.
    H = 2**(d+3)+2
    require(H%4==2 and H>2**(d+1),"Eisenstein and separation")
    poly = [Q((comb(d-1,j-1) if j else 0)-2*comb(d-1,j)) for j in range(d)]
    poly[0] -= Q(1,H)
    one = (Q(1),)+(Q(0),)*(d-1)

    def scale(a,v):
        return tuple(a*x for x in v)

    def add(*vs):
        return tuple(sum(c) for c in zip(*vs))

    def mul_u(v):
        return add((Q(0),)+v[:-1],scale(-v[-1],poly))

    def div_u(v):
        last = -v[0]/poly[0]
        return tuple(v[i]+last*poly[i] for i in range(1,d))+(last,)

    u = mul_u(one)
    powers = {0:one}
    def power(n):
        if n>0 and n not in powers:
            powers[n] = mul_u(power(n-1))
        if n<0 and n not in powers:
            powers[n] = div_u(power(n+1))
        return powers[n]

    zero = scale(0,one)
    targets = [(one,zero),(u,one),(one,scale(-1,u)),(scale(Q(1,8),u),zero)]
    # Mark u/8, take m=h=2, B^D=u for D=2. The remaining targets
    # are precisely the three auxiliary blocks in the construction.
    marked = scale(Q(1,8),u)
    residual = add(scale(Q(3,4),one),scale(Q(-3,2),marked))
    targets += [(scale(Q(1,1024),power(3)),zero),
                (scale(Q(1,4),power(2)),zero),(residual,zero)]
    for N in range(d,160):
        ns = [i-N for i in range(2*d-1)]+[N]
        mat = [power(n)+scale(n,power(n)) for n in ns]
        solutions = []
        for a,b in targets:
            c = solve(mat,a+b)
            if c is None or min(c)<=0:
                break
            terms = [scale(k,power(n)) for n,k in zip(ns,c)]
            require(add(*terms)==a and
                    add(*(scale(n,t) for n,t in zip(ns,terms)))==b,"Laurent equations")
            solutions.append(c)
        if len(solutions)==len(targets):
            break
    else:
        raise AssertionError("no interpolation in test range")

    # Construct the exact output in the power basis and all exponent
    # constraints. M=u and the marked number also involves u. Retain
    # the three formal exponent coordinates separately.
    entries = [(marked,(0,0,1))]
    for j,c in enumerate(solutions[-3:]):
        for n,k in zip(ns,c):
            if j==0:
                entries.append((scale(64*k,power(n-2)),(n,0,-2)))
            elif j==1:
                entries.append((scale(k,power(n-2)),(n,-2,0)))
            else:
                entries.append((scale(k,power(n)),(n,0,0)))
    require(add(*(v for v,e in entries))==one,"output normalization")
    goals = (0,Q(-1,2),0)
    for j,t in enumerate(goals):
        require(add(*(scale(e[j],v) for v,e in entries))==scale(t,one),"marked moment")

    # Bracket u, hence all its positive powers. Choose the corners
    # of a rational box around the evaluation functional on K.
    # A componentwise bound w_j < 5 v_j/4 ensures D(w||v)<log B.
    lo,hi = Q(2),Q(3)
    for depth in range(1,401):
        mid = (lo+hi)/2
        if H*(mid-2)*(mid+1)**(d-1)<1:
            lo = mid
        else:
            hi = mid
        intervals = [(lo**i,hi**i) for i in range(d)]
        def enclosure(v):
            return tuple(sum(c*t[int((c>0)==side)] for c,t in zip(v,intervals))
                         for side in (False,True))
        box = [enclosure(v) for v,e in entries]
        if all(0<a and 4*b<5*a for a,b in box):
            break
    else:
        raise AssertionError("insufficient interval precision")
    corners = 0
    for z in product(*intervals[1:]):
        evaluation = (Q(1),)+z
        w = [sum(x*t for x,t in zip(v,evaluation)) for v,e in entries]
        require(sum(w)==1 and min(w)>0,"positive rational row")
        require(all(a<=x<=b for x,(a,b) in zip(w,box)),"enclosure")
        for j,t in enumerate(goals):
            require(sum(x*e[j] for x,(_,e) in zip(w,entries))==t,"affine constraint")
        corners += 1
    return {"degree":d,"common_N":N,"systems":len(solutions),"monomials":len(ns),
            "columns_before_split":len(entries),"corners":corners,"bisections":depth}


def fill(R,L):
    s = 2*R
    t = (R-1)/((s+1/s)/2-1)
    atoms = [(R*s,t/(2*L)),(R/s,t/(2*L)),(R,(1-t)/L),(Q(1),1-Q(1,L))]
    require(0<t<1 and sum(p for r,p in atoms)==1,"mass")
    J = lcm(*[(p/r).denominator for r,p in atoms])
    counts = [J*p/r for r,p in atoms]
    require(sum(counts)==J and all(k>=0 and k.denominator==1 for k in counts),"counts")
    require(sum(k*r/J for k,(r,p) in zip(counts,atoms))==1,"positive row")
    # Verify the log product with integer exponents.
    D = lcm(L,*[p.denominator for r,p in atoms])
    v = Q(1)
    for r,p in atoms:
        v *= r**int(D*p)
    require(v==R**(D//L),"divergence")
    return J


def run():
    extents = [fill(R,L) for R in map(Q,("5/4","3/2","2","3","7/3","9/5"))
               for L in range(1,10)]
    return {"examples":golden(),"systems":[interpolation(d) for d in range(1,7)],
            "fill_tests":len(extents),"largest_fill":max(extents)}


if __name__=="__main__":
    print(run())
