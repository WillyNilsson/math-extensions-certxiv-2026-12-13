"""Exact integer fidelity thresholds for correlated and independent leaf labels."""
from bisect import bisect_left
from fractions import Fraction as F
from math import log2, sqrt
from statistics import NormalDist


def masses(n):
    """Unnormalized masses of the 2**b most likely strings, b=0,...,n.

    A particular weight-j string has probability 3**(n-j)/4**n. Move through
    Hamming layers once, including partial layers at ties.
    """
    mass = []
    position = 0
    accumulated = 0
    j, count, weight = 0, 1, 3**n
    for b in range(n + 1):
        wanted = 1 << b
        while position + count < wanted:
            accumulated += count * weight
            position += count
            j += 1
            count = count * (n - j + 1) // j
            weight //= 3
        mass.append(accumulated + (wanted - position) * weight)
    if mass[-1] != 4**n or any(a >= b for a, b in zip(mass, mass[1:])):
        raise AssertionError("incorrect binomial layer enumeration")
    return mass


def price(n, num=9, den=10, weights=(1,1)):
    left, right = weights
    if min(weights) <= 0:
        raise ValueError('positive lengths required')
    if not (n > 0 and 0 < num < den):
        raise ValueError("use positive n and a fidelity strictly between zero and one")
    m = masses(n)
    bound = (num * m[-1] + den - 1) // den
    j = bisect_left(m, bound)
    correlated = j * (left+right)
    joint = (num * m[-1]**2 + den - 1) // den
    # Search all possibly optimal splits. No finite-n concavity assumption.
    best = ((left+right) * n, n, n)
    b = n
    for a in range(j, n + 1):
        if left*a + right*j > best[0]:
            break
        while b > j and m[a] * m[b - 1] >= joint:
            b -= 1
        if m[a] * m[b] < joint:
            raise AssertionError("invalid lower frontier")
        best = min(best, (left*a + right*b, a, b))
    return {"n": n, "equal": correlated, "independent": best[0], "split": list(best[1:])}


def nested_cuts():
    """Exact 4 by 4 rational operators on a two-qubit subtree.
    rho can be purified at the root. The first state is diagonal. The
    second has a coherent Schmidt label. Only it fails commutation.
    """
    ix = range(4)
    def mul(A,B):
        return [[sum(A[i][k]*B[k][j] for k in ix) for j in ix] for i in ix]
    def trace(A):
        return sum(A[i][i] for i in ix)
    def transpose(A):
        return [list(z) for z in zip(*A)]
    out = []
    for vec in [[1,0,0,0],[F(3,5),0,0,F(4,5)]]:
        P = [[x*y for y in vec] for x in vec]
        rho = [[F(2,3)*P[i][j] + F(i==j==1,3) for j in ix] for i in ix]
        R = [[int(i==j and i<2) for j in ix] for i in ix]
        if mul(P,P)!=P or mul(R,R)!=R or trace(rho)!=1:
            raise AssertionError("invalid projectors")
        if rho[0][0]+rho[1][1] <= F(1,2):
            raise AssertionError("wrong leaf projector")
        Q = mul(R,P)
        V = mul(P,R)
        comm = sum((Q[i][j]-V[i][j])**2 for i in ix for j in ix)
        a = trace(mul(rho,Q))
        s = trace(mul(rho,mul(transpose(Q),Q)))
        rev = trace(mul(rho,mul(transpose(V),V)))
        if a!=s or (comm==0)!=(rev==s) or s!=F(2,3)*vec[0]**2:
            raise AssertionError("ordered windows")
        out.append({"commutator_squared":str(comm),"amplitude":str(a),
                    "ordered_squared_norm":str(s),"reverse_squared_norm":str(rev)})
    return out


def flat_mixed(limit=65536):
    """Exact 90 percent target for a biased leaf and an independent fair leaf.
    Increment the binomial quantile by zero or one at each new copy.
    No list of strings or rank-size multiplication is needed.
    """
    eta = NormalDist().inv_cdf(.9)
    entropy = 2-.75*log2(3)
    sigma = sqrt(3)*log2(3)/4
    # F = binomial cumulative numerator through j, G = numerator
    # at j, A = number strictly below j times one layer-j weight.
    j,F,G,A,weight,den = 0,1,1,0,1,1
    lower,upper = 1e9,-1e9
    rows = []
    for n in range(1,limit+1):
        den *= 4
        F = 4*F-G
        if 10*F<9*den:
            j += 1
            A = 2*A+G
            G = G*n//j
            F += G
        else:
            prev = G
            G = G*(3*n)//(n-j)
            A = 6*A+3*prev-G
            weight *= 3
        if not 10*(F-G)<9*den<=10*F:
            raise AssertionError("binomial quantile")
        target = 10*(A+G-F)+9*den
        unit = 10*weight
        b = max(0,target.bit_length()-unit.bit_length())
        if (unit<<b)<target:
            b += 1
        if n<=50 and 2*b!=price(n)["equal"]:
            raise AssertionError("quantile vs sorted layers")
        if n>=256:
            value = b-n*entropy-eta*sigma*sqrt(n)+.5*log2(n)
            lower,upper = min(lower,value),max(upper,value)
            if n in (256,1024,4096,16384,65536):
                rows.append([n,b+n,format(value,'.5f')])
    return {"from":256,"through":limit,"extrema":[format(x,'.5f') for x in (lower,upper)],
            "selected":rows}



def anti(n):
    """p00=1/2, p01=p10=1/4. Exact lower and upper prices at score 1/2.
    Hamming balls give an upper price. A union bound outside the chosen
    layers gives a converse for arbitrary rectangles, including partial ties.
    """
    from math import comb
    den = 4**n
    size, mass, counts, num, cost = 0, 0, [], [], []
    for j in range(n+1):
        size += comb(n,j)
        mass += comb(n,j)*3**(n-j)
        counts.append(size)
        num.append(mass)
        cost.append((size-1).bit_length())
        if 4*mass >= 3*den:
            break
    lo = bisect_left(num,den//2)
    b0 = bisect_left(masses(n),den//2)
    cap = 2*cost[-1]
    while len(counts)<=n and cost[-1]<=cap-b0:
        j = len(counts)
        size += comb(n,j)
        counts.append(size)
        cost.append((size-1).bit_length())
    start = max(0,lo-20)
    stop = min(n,len(counts)+2)
    while len(counts)<=stop:
        size += comb(n,len(counts))
        counts.append(size)
    # A row sum through j in the trinomial distribution, in units of 4^-n.
    # R(m,j) = sum_{i<=j} (m choose i) 2^(m-i).
    # Propagate R(m,j) up in m by R(m+1,j)=3R(m,j)-(m choose j)2^(m-j).
    def cumulative(j):
        if j<0:
            return [0]*(n+1)
        vals = [3**i for i in range(j+1)]
        last = 1
        for m in range(j,n):
            vals.append(3*vals[-1]-last)
            last = 2*last*(m+1)//(m+1-j)
        return vals
    R = cumulative(start-1)
    C = [comb(n,j) for j in range(stop+1)]
    corner = sum(C[j]*R[n-j] for j in range(start))
    H = {}
    for i in range(start,stop+1):
        base = C[i]*R[n-i]
        # Include the horizontal strip and the vertical strip with j<start.
        running = base
        z = C[i]*comb(n-i,start) << max(0,n-i-start)
        for j in range(start,stop+1):
            running += z
            if n>i+j:
                z = z*(n-i-j)//(2*(j+1))
            else:
                z = 0
            prev = H[i-1,j] if i>start else corner+sum(C[t]*R[n-t] for t in range(start,j+1))
            H[i,j] = prev+running
    if n<=8:
        for (i,j),amt in H.items():
            direct = sum(1<<(n-x.bit_count()-y.bit_count()) for x in range(1<<n)
                         for y in range(1<<n) if not x&y and x.bit_count()<=i and y.bit_count()<=j)
            if direct!=amt:
                raise AssertionError("trinomial recurrence")
    best,x,y = min((cost[i]+cost[j],i,j) for (i,j),v in H.items()
                   if i<=j<len(cost) and i>=lo and 2*v>=den)
    if not best<=cap:
        raise AssertionError("union upper bound")
    options = {}
    for a in range(b0,best-b0+1):
        # For a fixed number of bits, try several admissible converse thresholds.
        cutoff = bisect_left(cost,a+1)-1
        options[a] = [(i,(1<<a)*3**(n-i-1) if i<n else 0)
                      for i in range(max(start,cutoff),min(stop,cutoff+3)+1)]
    lower = best
    for a in range(b0,best//2+1):
        for b in range(a,best-a+1):
            if all(2*(H[i,j]+aerr+berr)>=den
                   for i,aerr in options[a] for j,berr in options[b]):
                lower = min(lower,a+b)
                break
    # Complete layers plus a uniformly picked subset at each boundary.
    # Independence of the two random subsets makes the expected mass
    # bilinear in the two partial-layer fractions. One such pair achieves it.
    def mix(a):
        j = bisect_left(counts,1<<a)
        if counts[j] == (1<<a):
            return [(j,1)]
        if not start<=j-1 or j>stop:
            raise AssertionError("partial layer range")
        q = F((1<<a)-counts[j-1],counts[j]-counts[j-1])
        return [(j-1,1-q),(j,q)]
    mixbest = best
    split = [cost[x],cost[y]]
    for a in range(b0,best//2+1):
        for b in range(max(a,lower-a),mixbest-a):
            if 2*sum(u*v*H[i,j] for i,u in mix(a) for j,v in mix(b))>=den:
                mixbest = min(mixbest,a+b)
                split = [a,b]
                break
    # Symmetric Lagrangian upper bound. The union of maximizing rectangles
    # (coordinatewise) is still maximizing and is invariant under every
    # simultaneous coordinate permutation. Its two sides are Hamming balls.
    def excludes(a,b):
        A,B = 1<<a,1<<b
        i,j = bisect_left(counts,A),bisect_left(counts,B)
        if i<=start or j<=start:
            return False
        for offset in (0,1):
            alpha = (H[i,j-offset]-H[i-1,j-offset])//C[i]
            beta = (H[i-1+offset,j]-H[i-1+offset,j-1])//C[j]
            if min(alpha,beta)<=0:
                continue
            rhs = den//2-alpha*A-beta*B
            # Empty sets and every smaller ball are covered by a
            # single marginal. Beyond stop, even the *whole* extra row
            # has weight <= its cost and may be deleted.
            if rhs <= (num[start-1] if start else 0):
                continue
            if stop<n and min(alpha,beta)<3**(n-stop-1):
                continue
            row = [alpha*counts[t] for t in range(start,stop+1)]
            col = [beta*counts[t] for t in range(start,stop+1)]
            if all(H[x,y]<rhs+row[x-start]+col[y-start] for x,y in H):
                return True
        return False

    original = lower
    while lower<mixbest and all(excludes(a,lower-a) for a in range(b0,lower//2+1)):
        lower += 1
    def structural(a,b):
        i,j = bisect_left(counts,1<<a),bisect_left(counts,1<<b)
        if i<=start or j<=start or i+j>n:
            return False
        for v,w in ((i,j),(j,i)):
            inside = (H[v,w-1]-H[v-1,w-1])//C[v]
            full = (H[v,w]-H[v-1,w])//C[v]
            before = (H[v-1,w-1]-H[v-2,w-1])//C[v-1] if v>=start+2 else cumulative(w-1)[n-v+1]
            if 2*full>before or inside<3**(n-v-1):
                return False
        # The exchange lemma reduces the optimization to two partial
        # layers. Use a purely rational comparison with the squared
        # correlation bound for the uniform disjointness graph.
        f = F((1<<a)-counts[i-1],C[i])
        g = F((1<<b)-counts[j-1],C[j])
        cell = H[i,j]-H[i-1,j]-H[i,j-1]+H[i-1,j-1]
        expect = H[i-1,j-1]+f*(H[i,j-1]-H[i-1,j-1])+g*(H[i-1,j]-H[i-1,j-1])+f*g*cell
        delta = den//2-expect
        return delta>0 and delta**2*(n-i)*(n-j)>cell**2*i*j*f*g*(1-f)*(1-g)
    dual = lower
    if mixbest>0:
        splits = list(range(b0,(mixbest-1)//2+1))
        certificates = sum(structural(a,mixbest-1-a) for a in splits)
        if certificates == len(splits):
            lower = mixbest
    else:
        certificates = 0
    if not lower<=mixbest<=best:
        raise AssertionError("misordered bounds")
    return {"n":n,"split":split,"plain_lower":original,"dual":dual,"structural":certificates,"splits":len(splits) if mixbest else 0,"lower":lower,"partial_upper":mixbest,
            "hamming_upper":best,"thresholds":[x,y],
            "independent_exact":price(n,1,2)["independent"]}


def run():
    for i in range(1,9):
        anti(i)
    ns = [1, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096]
    rows = [price(n) for n in ns]
    # Brute-force label enumeration for all powers of two up to 12 bits.
    checks = 0
    for n in range(1, 13):
        v = sorted([3**(n - v.bit_count()) for v in range(1 << n)], reverse=True)
        a = [sum(v[:1 << b]) for b in range(n + 1)]
        if a != masses(n):
            raise AssertionError("independent sort disagrees with Hamming layers")
        for numerator in range(1, 10):
            for left,right in ((1,1),(1,2),(3,1)):
                result = price(n, numerator, 10,(left,right))
                direct = [(left*i+right*j,i,j) for i in range(n + 1) for j in range(n + 1)]
                true = min((z,i,j) for z,i,j in direct if 10*a[i]*a[j]>=numerator*16**n)
                equal = min(z for z,i,j in direct if 10*a[min(i,j)]>=numerator*4**n)
                if (result["independent"], *result["split"]) != true or result["equal"]!=equal:
                    raise AssertionError("two direct searches")
                checks += 1
    sigma = sqrt(3) * log2(3) / 4
    entropy = 2 - 0.75*log2(3)
    residuals = []
    for numerator in (1,5,9):
        eta = numerator / 10
        offsets = [2*sigma*NormalDist().inv_cdf(p) for p in (eta,sqrt(eta))]
        for n in (256,1024,4096):
            row = price(n,numerator)
            rem = [round(row[key] - 2*entropy*n - z*sqrt(n) + log2(n),5)
                   for key,z in zip(("equal","independent"),offsets)]
            residuals.append([numerator,n,row["equal"],row["independent"],*rem])
    return {"anticorrelated":[anti(n) for n in (256,1024,4096)],"flat_mixed":flat_mixed(),"target": "9/10", "rows": rows, "brute_force_comparisons": checks,
            "gaussian_offsets_rounded": [round(2 * sigma * NormalDist().inv_cdf(p), 6)
                                          for p in (0.9, sqrt(0.9))],
            "log_corrected":[list(q) for q in residuals], "nested_cuts":nested_cuts(),
            "unequal": [price(4096,j,10,(1,2)) for j in (1,5,9)]}


if __name__ == "__main__":
    print(run())
