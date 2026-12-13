"""Small independent checks on rectangle rigidity and dyadic rank-one escapes."""
from fractions import Fraction as F
from itertools import permutations, product, combinations
from math import log, gcd, isqrt


def mod_rank(rows, p):
    # Gaussian elimination over a prime field. Used only at p = 2 or p = 3.
    a = [list(row) for row in rows]
    r = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(r,len(a)) if a[i][j] % p),None)
        if pivot is None:
            continue
        a[r],a[pivot] = a[pivot],a[r]
        inv = pow(a[r][j], -1, p)
        for i in range(r+1,len(a)):
            t = a[i][j] * inv % p
            a[i] = [(x - t*y) % p for x,y in zip(a[i],a[r])]
        r += 1
        if r == len(a):
            break
    return r


def compressed(n, p, shapes):
    """All n-by-n residue matrices, with generally unequal rectangle shapes.

    Constant blocks suffice for this Hamming test. Replacing rows in each
    target row class by its least erroneous row cannot increase rank or
    loss. Do the same for columns after replacing rows.
    """
    best = [[None]*(n+1) for _ in shapes]
    for v in product(range(p),repeat=n*n):
        r = mod_rank([v[j:j+n] for j in range(0,n*n,n)], p)
        errors = [(i,j) for i in range(n) for j in range(n) if v[i*n+j] != int(i==j)]
        for idx,(h,w) in enumerate(shapes):
            loss = sum(h[i]*w[j] for i,j in errors)
            if best[idx][r] is None or loss < best[idx][r]:
                best[idx][r] = loss
    for (h,w), actual in zip(shapes,best):
        areas = sorted((a*b for a,b in zip(h,w)), reverse=True)
        if actual != [sum(areas[r:]) for r in range(n+1)]:
            raise AssertionError((p,h,w,actual))
    return {"field_size":p,"order":n,"matrices":p**(n*n),"shapes":len(shapes),
            "minimum_hamming_losses_by_exact_rank":best}


def dyadic_chain(m, q):
    """Construct a rank-one lift with denominator 2**(q*(m-1))."""
    M = 1 << q
    a = M**(m-1)
    z = [[F(M)**(j-i) for j in range(m)] for i in range(m)]
    error = F(0)
    for i, j in product(range(m), repeat=2):
        if z[i][j] != z[i][0]*z[0][j] or (a*z[i][j]).denominator != 1:
            raise AssertionError("rank-one or denominator failure")
        g = -z[i][j] if i < j else F(0)
        if (g/M).denominator != 1:
            raise AssertionError("garbage modulus")
        error += (int(i==j)-z[i][j]-g)**2
    exact = sum((m-d)*F(1,M**(2*d)) for d in range(1,m))
    if error != exact or error >= m-1:
        raise AssertionError("chain loss")
    factor = log(M*a)/contact(M)
    if m-error > factor:
        raise AssertionError("capacity bound")
    return {"order":m,"q":q,"b":q*(m-1),"squared_error":str(error),
            "integer_optimum_at_rank_one":m-1, "relative_error":round(float(error/m)**0.5,9)}


def twice_denominator():
    """Exact Smith minima for I2 at M=2a. A loss below a^2 bounds all
    four scaled errors by a. Index off-diagonal pairs by product mod N."""
    result = []
    for a in range(2,41):
        N = 2*a*a
        pairs = {}
        for u,v in product(range(1-a,a),repeat=2):
            c = u*u+v*v
            if c<a*a:
                pairs.setdefault((u*v)%N,[]).append((c,u,v))
        best,witness = a*a,[a,0,0,0]
        for x,y in product(range(1,2*a),repeat=2):
            cost = (a-x)**2+(a-y)**2
            if cost>=best:
                continue
            for extra,u,v in pairs.get(x*y%N,()):
                if cost+extra>=best:
                    continue
                # Largest Smith entry equals |det|/gcd(all entries)
                # with zero used in the singular case.
                if (x*y-u*v)%(N*gcd(x,y,u,v))==0:
                    best,witness = cost+extra,[x,u,v,y]
        # Ceil((6-4 sqrt(2))a^2) = 6a^2 - floor(sqrt(32 a^4)).
        lower = 6*a*a-isqrt(32*a**4)
        if best<lower:
            raise AssertionError("determinant envelope")
        t = 1+isqrt(N-1)
        j = isqrt(t*t-N)
        v = t*t-j*j-N
        lift = 2*(t-a)**2+2*j*j+1+v*v
        if not (best<=lift<lower+50*a and 0<=v<=2*j and (t-j)*(t+j)-v==N):
            raise AssertionError("order-two interpolation")
        result.append(dict(a=a,numerator=best,floor=lower,witness=witness,explicit=lift))
    return result


def two_by_two():
    """All residue patterns for the proposed half-integral 2-by-2 test.

    Rank <= 1 over the reals implies zero determinant modulo 32 after
    multiplying Z by 2. This necessary condition suffices for a lower
    bound. The upper witness diag(1,0) is an actual integer matrix.
    """
    best = None
    feasible = 0
    square = [min(i,32-i)**2 for i in range(32)]
    for a,b,c,d in product(range(32),repeat=4):
        if (a*d-b*c) % 32:
            continue
        feasible += 1
        total = square[(a-2)%32]+square[b]+square[c]+square[(d-2)%32]
        best = min(best,total) if best is not None else total
    if best != 4:
        raise AssertionError("half-integral test")
    return {"patterns":32**4, "zero_determinant_mod_32":feasible,
            "minimum_squared_loss":str(F(best,4))}


def rank_one_grid():
    """Compare the determinant obstruction with actual rank-one lifts.
    An integral matrix of rank one factors as two integral vectors by
    choosing a primitive generator of its column line."""
    data = []
    for a in (2,3):
        for modulus in range(2,10):
            n = a*modulus
            square = [min(i,n-i)**2 for i in range(n)]
            best = a*a
            relaxed = a*a
            witness = [a,0,1,0]
            products = {(x*z%n,x*w%n,y*z%n,y*w%n) for x,y,z,w in product(range(n),repeat=4)}
            for x,y,z,w in product(range(n),repeat=4):
                first = gcd(x,y,z,w)
                second = abs(x*w-y*z)//first if first else 0
                if (second%n == 0) != ((x,y,z,w) in products):
                    raise AssertionError("Smith rank and direct products disagree")
                if (x*w-y*z)%n == 0:
                    relaxed = min(relaxed,square[(x-a)%n]+square[y]+square[z]+square[(w-a)%n])
                value = square[(x*z-a)%n]+square[(x*w)%n]+square[(y*z)%n]+square[(y*w-a)%n]
                if value < best:
                    best,witness = value,[x,y,z,w]
            if relaxed > best or (modulus >= 3*a and best != a*a):
                raise AssertionError("rank-one comparison")
            data.append({"a":a,"M":modulus,"liftable_classes":len(products),
                         "minimum_squared_loss":str(F(best,a*a)),
                         "determinant_relaxation":str(F(relaxed,a*a)), "vectors":witness})
    return data


def determinantal_divisor(B, t):
    """GCD of all minors of order t. Consecutive quotients give the Smith entries."""
    if t == 0:
        return 1
    parts = list(combinations(range(len(B)),t))
    perms = []
    for perm in permutations(range(t)):
        inversions = sum(perm[i]>perm[j] for i,j in combinations(range(t),2))
        perms.append(((-1)**inversions,perm))
    d = 0
    for rows,cols in product(parts,repeat=2):
        det = 0
        for sign,perm in perms:
            term = sign
            for i,j in enumerate(perm):
                term *= B[rows[i]][cols[j]]
            det += term
        d = gcd(d,det)
        if d == 1:
            break
    return d


def first_loss():
    tested, patterns, equalities = 0,0,0
    for m in range(2,5):
        for k in range(1,m+1):
            R = m-k
            for a in range(2,7):
                possible = set()
                for rows in combinations(range(m),k):
                    for cols in permutations(range(m),k):
                        for signs in product((-1,1),repeat=k):
                            B = [[a*(i==j) for j in range(m)] for i in range(m)]
                            for i,j,s in zip(rows,cols,signs):
                                B[i][j] -= s
                            low = determinantal_divisor(B,R)
                            high = determinantal_divisor(B,R+1)
                            if low == 0 or high%low:
                                raise AssertionError("invalid Smith entry")
                            possible.add(high//low)
                            patterns += 1
                for M in range(2,11):
                    found = any(x%(a*M)==0 for x in possible)
                    predicted = k<=R and any((a+j)%M==0 for j in (-1,0,1))
                    if found != predicted:
                        raise AssertionError((m,k,a,M,found))
                    tested += 1
                    equalities += found
    return {"cases":tested,"signed_patterns":patterns,"attaining":equalities}


def cyclic_witnesses():
    records = []
    for m in range(2,8):
        for q in (31,101):
            den = q**(m-1)
            b = den + isqrt(den*den//m) - 1
            if b%q == 0:
                b -= 1
            s = q*b
            a,mod = q**m,b**m
            if gcd(a,mod)!=1:
                raise AssertionError("noncoprime example")
            mat = [[s*(i==j)+(j==i+1) for j in range(m)] for i in range(m)]
            mat[-1][0] = (-1)**m*s**m
            # Verify singularity by an explicit nonzero vector. The
            # leading triangular (m-1)-minor has determinant s^(m-1).
            kernel = [(-s)**j for j in range(m)]
            if any(sum(x*y for x,y in zip(row,kernel)) for row in mat):
                raise AssertionError("cyclic kernel")
            if mat[-1][0]%(a*mod):
                raise AssertionError("corner")
            mat[-1][0] = 0
            loss = F(sum((mat[i][j]-a*(i==j))**2 for i,j in product(range(m),repeat=2)), a*a)
            if loss >= 1 or loss != m*(1-F(b,den))**2 + F(m-1,a*a):
                raise AssertionError("threshold")
            records.append([m,q,b,str(loss)])
    return records


def smith_three():
    """Exact optima at size three. The diagonal candidate costs at
    most eight in scaled units, so a branch at eight needs no descendants."""
    results = []
    for M in (2,3,4):
        n = 2*M
        losses = [8,4]
        reached = 0
        values = sorted(range(-n//2,n//2),key=abs)
        def search(f,loss):
            nonlocal reached
            if len(f)<9:
                for v in values:
                    if loss+v*v >= 8:
                        break
                    search(f+[v],loss+v*v)
                return
            reached += 1
            g = [2*(i%4==0)-v for i,v in enumerate(f)]
            a,b,c,d,e,l,x,y,z = g
            g1 = gcd(*g)
            g2 = gcd(a*e-b*d,a*l-c*d,b*l-c*e,a*y-b*x,a*z-c*x,b*z-c*y,
                     d*y-e*x,d*z-l*x,e*z-l*y)
            det = a*(e*z-l*y)-b*(d*z-l*x)+c*(d*y-e*x)
            if not g1 or g2%g1 or (g2 and det%g2):
                raise AssertionError("determinantal divisors")
            if g2%(n*g1)==0:
                losses[0] = min(loss,losses[0])
            if not g2 or det%(n*g2)==0:
                losses[1] = min(loss,losses[1])
        search([],0)
        if losses[0]<=2 or (losses[1]==1) != (M<=3):
            raise AssertionError((M,losses))
        results.append({"M":M,"visited":reached,"loss_at_ranks_1_2":[str(F(x,4)) for x in losses]})
    return results


def sparse_losses():
    """Disjoint chains. Verify the small exact gap and the divisibility
    of the largest k Smith entries using all minors on matrices up to 6."""
    def entries(B):
        prev, smith = 1, []
        for t in range(1,len(B)+1):
            value = determinantal_divisor(B,t)
            if value and (not prev or value%prev):
                raise AssertionError("gcd of minors")
            smith.append(value//prev if value else 0)
            prev = value
        return smith
    a, M = 4,8
    hist = [0]*3
    admitted = [0]*3
    for loss in range(3):
        for support in combinations(range(9),loss):
            for signs in product([-1,1],repeat=loss):
                B = [[a*int(i==j) for j in range(3)] for i in range(3)]
                for z,sign in zip(support,signs):
                    B[z//3][z%3] -= sign
                hist[loss] += 1
                admitted[loss] += entries(B)[-1]%(a*M)==0
    if admitted[:2] != [0,0] or not admitted[2]:
        raise AssertionError("finite gap")
    chain_tests,exact,singular = 0,0,0
    for m in range(2,7):
        for R in range(1,m):
            k=m-R
            for j in range(1,R+1):
                h=min(k,R//j)
                s=R+h
                a=8
                M=a**j
                B=[[a*int(i==l and i<s) for l in range(m)] for i in range(m)]
                for block in range(h):
                    for z in range(j):
                        i=block*(j+1)+z
                        B[i][i+1] = -1
                smith = entries(B)
                if (sum(d%(a*M)!=0 for d in smith)!=R or
                        sum((a*(i==l)-B[i][l])**2 for i in range(m) for l in range(m))
                        !=(m-s)*a*a+h*j):
                    raise AssertionError(("sparse chains",m,R,j))
                chain_tests += 1
                if h==k and k*j<=a*a and M**k>(a+1)**(k*j-1):
                    exact += 1
                singular += h<k
    return {"I3_a4_M8_rank2":{"tested_by_loss":hist,"admitted":admitted,"optimum":"1/8"},
            "chain_tests":chain_tests,"exact_by_finite_test":exact,"singular":singular}


def band_products():
    """Form both integer matrices and check their product and unit minor.
    No floating point eigenvalues or modular inversions are used."""
    checked, shears = 0,0
    witnesses = []
    for m in range(2,15):
        for R in range(1,m):
            k = m-R
            ix = range(m)
            steps = [i for j in range(k) for i in reversed(range(j,j+R))]
            def upper(actions,sgn,power,t):
                mat = [[int(i==j) for j in ix] for i in ix]
                for col in actions:
                    for row in mat:
                        row[col+1] += sgn*row[col]
                for i,j in product(ix,repeat=2):
                    if mat[i][j]:
                        if not 0<=j-i<=power:
                            raise AssertionError("band")
                        mat[i][j] *= t**(power+i-j)
                return mat
            for t in (2,3,11,101):
                A = upper(steps,1,k,t)
                B = upper(reversed(steps),-1,R,t)
                if any(sum(A[i][l]*B[l][j] for l in ix)!=t**m*int(i==j)
                       for i,j in product(ix,repeat=2)):
                    raise AssertionError("matrix product")
                if any(A[i][j+k] != int(i==j) for i in range(R) for j in range(i,R)):
                    raise AssertionError("unit minor")
                checked += 1
            if m<=5:
                for d in (2,3,6,35):
                    t = d*d
                    A = upper(steps,1,k,t)
                    B = upper(reversed(steps),-1,R,t)
                    if any(x%d for x in A[-1]) or any(row[0]%d for row in B):
                        raise AssertionError("nonintegral shear")
                    A[0] = [x+y//d for x,y in zip(A[0],A[-1])]
                    for row in B:
                        row[-1] -= row[0]//d
                    if any(sum(A[i][l]*B[l][j] for l in ix)!=t**m*int(i==j)
                           for i,j in product(ix,repeat=2)):
                        raise AssertionError("shear inverses")
                    for size in range(1,m+1):
                        if determinantal_divisor(A,size)!=(t**m)**max(0,size-R):
                            raise AssertionError(("shear Smith factors",m,R,d,size))
                    shears += 1
            if (m,R)==(5,3):
                # Coprime samples just below the first unit of loss.
                # Choose v/u^(R/k) so rho=v^k/u^R approaches 5/4.
                for u in (11,101,1009):
                    v = isqrt(5*u**R//4)
                    while gcd(u,v)!=1:
                        v += 1
                    t = u*v
                    A = upper(steps,1,k,t)
                    a = u**m
                    rho = F(t**k,a)
                    loss = F(sum((A[i][j]-a*int(i==j))**2 for i,j in product(ix,repeat=2)), a*a)
                    diagonal = m*(rho-1)**2
                    if rho < 1 or not diagonal<loss<1:
                        raise AssertionError(("profile",u,v,rho,loss))
                    witnesses.append([u,v,str(rho),str(loss),str(loss-diagonal)])
    return {"products":checked,"shears":shears,"m5_rank3":witnesses}


def contact(M):
    lo,hi = 1.,2.
    for _ in range(65):
        t = (lo+hi)/2
        if 2*(t-1)*log(M/t)+t-2<0:
            lo=t
        else:
            hi=t
    t = (lo+hi)/2
    coeff = 1/(2*t*(t-1))
    if coeff+1e-10<log(M/2)+.25 or coeff>log(M)+1e-10:
        raise AssertionError("contact comparison")
    for x in (.02,.5,1.,t,1.8,2.,3.,5.,M+2.):
        if log(M/x) < coeff*(2*x-x*x+(x-t)**2)-1e-10:
            raise AssertionError("tangent")
    return coeff


def run():
    rows = [compressed(3,3,[([1,1,1],[1,1,1]),([1,3,7],[9,2,1])]),
            compressed(4,2,[([1,1,1,1],[1,1,1,1]),([1,2,3,8],[20,5,4,1]),
                            ([1,5,25,125],[125,25,5,1])])]
    return {"sparse":sparse_losses(),"band":band_products(),"smith_three":smith_three(),
            "compressed":rows,"weighted_cases":sum(x["matrices"]*x["shapes"] for x in rows),
            "rank_one_examples":[dyadic_chain(m,q) for m in (2,4,8) for q in (1,3,10)],
            "noncoprime":twice_denominator(),"half_integral_2_by_2":two_by_two(),
            "rank_one_grid":rank_one_grid(), "cyclic":cyclic_witnesses(), "first_loss":first_loss()}


if __name__ == "__main__":
    print(run())
