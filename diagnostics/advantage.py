"""Exact finite-denominator and six-laboratory calculations, using only the Python standard library.

The final coordinate of a ray is the number of requested bits. The
first fifteen are edge inventories in lexicographic order. All incidence
tests, gcd reductions, support comparisons and evaluations use integers.
No floating point geometry, LP tolerances or solver certificates.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, gcd


T = range(3)
H = range(3,6)
EDGES = tuple(combinations(range(6),2))
DIM = len(EDGES)+1


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def dot(a,b):
    require(len(a)==len(b),"dimension")
    return sum(c*x for c,x in zip(a,b))


def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b


def axes():
    return [tuple(int(i==j) for j in range(DIM)) for i in range(DIM)]


def ordinary():
    rows = []
    # The three two-block terminal splits and the one three-block split.
    for t in ((0,0,1),(0,1,0),(0,1,1),(0,1,2)):
        d = max(t)
        for h in product(range(1+d),repeat=3):
            part = t+h
            rows.append(tuple(int(part[i]!=part[j]) for i,j in EDGES)+(-d,))
    return sorted(rows,key=lambda x:(x[-1],sum(x)))


def cover_and_gadget():
    """Each point is in two cover sets, and a matched edge is in none."""
    for match in permutations(H):
        sets = [{i} for i in T]+[{i}|(set(H)-{match[i]}) for i in T]
        require(all(sum(i in a for a in sets)==2 for i in range(6)),"double cover")
        f = tuple(2-sum(set(e)<=a for a in sets) for e in EDGES)
        g = tuple(1 if i in H else 2 if j in H and match[i]!=j else 0 for i,j in EDGES)
        require(f==tuple(1+int(j in T or i in T and match[i]==j) for i,j in EDGES),
                "matching surcharge")
        yield f+(-4,),g+(4,)


def trees():
    """All inclusion-minimal trees spanning T, helpers may be omitted."""
    result = set()
    for size in range(2,6):
        for chosen in combinations(range(len(EDGES)),size):
            graph = [set() for _ in range(6)]
            for j in chosen:
                x,y = EDGES[j]
                graph[x].add(y)
                graph[y].add(x)
            used = {i for i in range(6) if graph[i]}
            if not set(T)<=used or any(len(graph[i])==1 for i in H) or len(used)!=size+1:
                continue
            seen = {0}
            for _ in range(size):
                seen |= set().union(*(graph[i] for i in seen))
            if used==seen:
                result.add(tuple(int(i in chosen) for i in range(len(EDGES)))+(1,))
    return result


def extreme_rays(rows):
    """Homogenized double description starting with the nonnegative orthant.

    Each entry stores a primitive ray and a bit set of its tight rows.
    The face of two rays is defined by the common tight rows. It is
    two-dimensional iff no third ray satisfies all those equalities.
    """
    active = [(ray,(1<<DIM)-1-(1<<i)) for i,ray in enumerate(axes())]
    counts = []
    for step,row in enumerate(rows):
        index = DIM+step
        ties = [0]*index
        positive,negative,on = [],[],[]
        for i,(r,m) in enumerate(active):
            value = dot(row,r)
            if value:
                (positive if value>0 else negative).append((value,r,m))
            else:
                on.append((r,m|(1<<index)))
            for j in bits(m):
                ties[j] |= 1<<i
        new = on+[(r,m) for _,r,m in positive]
        for v,r,m in positive:
            for d,s,u in negative:
                common = m&u
                # Fewer than DIM-2 tight rows cannot define a two-face.
                if common.bit_count()<DIM-2:
                    continue
                sup = (1<<len(active))-1
                for j in bits(common):
                    sup &= ties[j]
                    if sup.bit_count()==2:
                        break
                if sup.bit_count()!=2:
                    continue
                z = [v*y-d*x for x,y in zip(r,s)]
                factor = gcd(*z)
                require(factor>0,"new ray")
                new.append((tuple(x//factor for x in z),common|(1<<index)))
        active = new
        counts.append(len(active))
        require(len(set(r for r,m in active))==len(active),"duplicate ray")
    all_rows = axes()+rows
    for r,m in active:
        evaluations = [dot(row,r) for row in all_rows]
        require(min(evaluations)>=0 and gcd(*r)==1,"primitive feasible ray")
        require(m==sum(1<<j for j,t in enumerate(evaluations) if t==0),"tight row index")
    return [r for r,m in active],counts


def descent(generators,rows):
    """Certify a finite descent on faces; no sampling of inventories.

    For a selected pivot, every positive row contains, in its positive
    support on this face, the positive support of a child row of height
    one at the pivot. This forces the maximal step to be integral.
    """
    heights = [[dot(row,r) for r in generators] for row in rows]
    require(all(min(a)>=0 for a in heights),"negative height")
    support = [sum(1<<i for i,x in enumerate(a) if x) for a in heights]
    tall = [sum(1<<i for i,x in enumerate(a) if x>1) for a in heights]
    slack = sum(1<<i for i,r in enumerate(generators) if not r[-1])
    checked = set()
    decisions = Counter()

    def verify(face,depth):
        if face in checked:
            return
        if not face & ~slack:
            # Only coordinate axes. Every integral point is their integer sum.
            checked.add(face)
            return
        # Find inclusion-minimal nonempty positive supports for faster pivot
        # selection. Correctness is checked below for every defining row.
        uniq = {}
        for j,h in enumerate(support):
            if h&face:
                uniq.setdefault(h&face,j)
        small = {}
        for s in sorted(uniq,key=int.bit_count):
            if not any(t&s==t for t in small):
                small[s] = uniq[s]
        candidates = face
        for j in small.values():
            candidates &= ~tall[j]
        require(candidates!=0,"no possible unit pivot")
        i = min(bits(candidates),key=lambda j:(sum((s>>j)&1 for s in small),j))
        children = [(s,j) for s,j in small.items() if s>>i&1]
        require(children and all(heights[j][i]==1 and s==face&support[j]
                                 for s,j in children),"pivot height")
        for h in support:
            if h>>i&1:
                require(any(s&h==s for s,j in children),"unprotected tight row")
        for s,j in children:
            child = face & ~s
            require(child!=face,"nondecreasing face")
            verify(child,depth+1)
        decisions[depth] += 1
        checked.add(face)

    verify((1<<len(generators))-1,0)
    return dict(verified_faces=len(checked),decisions=sum(decisions.values()),
                max_decision_depth=max(decisions))


def polyhedral():
    basic = ordinary()
    covers,exceptions = map(list,zip(*cover_and_gadget()))
    require(len(set(basic))==51 and len(set(covers))==6,"constraint counts")
    slack = set(axes()[:-1])
    tree = trees()
    require(len(tree)==204,"tree enumeration")
    rational,steps = extreme_rays(basic)
    require(set(rational)==slack|tree|set(exceptions),"ordinary classification")
    classical = basic+covers
    r,counts = extreme_rays(classical)
    require(set(r)==slack|tree,"classical classification")
    all_rows = axes()+classical
    # Eliminate a violated row with the corresponding four-bit gadget.
    tests = 0
    for f,g in zip(covers,exceptions):
        require(dot(f,g)==-1,"unit deficit")
        for x in rational:
            residual = tuple(v+dot(f,x)*z for v,z in zip(x,g))
            for h in all_rows:
                require(dot(h,residual)>=0,"gadget subtraction")
                tests += 1
    # Keep a canonical order. Slack axes first, then the active positive-rate rays.
    proof = descent(axes()[:-1]+[x for x in r if x[-1]],all_rows)
    return {"rays":[len(slack),len(tree),len(exceptions)],
            "peak_ordinary":max(steps),"peak_refined":max(counts),
            "inequalities":[len(basic),len(classical)],
            "residual_tests":tests,"descent":proof}

def circuit():
    # The numerator of a label amplitude is an integer over 8.
    amplitudes = Counter()
    for x in product(range(2),repeat=3):
        for a in product(range(2),repeat=3):
            z = tuple(2*a[j]+(x[j-1]^x[j]) for j in T)
            amplitudes[z] += (-1)**sum(a[j]*x[j-1] for j in T)
    require(len(amplitudes)==32 and sum(v*v for v in amplitudes.values())==64,"unit norm")
    decoded = Counter()
    labels = []
    for z in product(range(4),repeat=3):
        a,b = [x>>1 for x in z],[x&1 for x in z]
        sgn = (-1)**(a[1]*b[0]+a[2]*(b[0]+b[1]))
        expect = 0 if z[0]^z[1]^z[2] else 2*sgn
        require(amplitudes[z]==expect,"Bell-basis interference")
        if expect:
            keys = []
            for j in T:
                local = {i:z[i] for i in T if i!=j}
                local[j] = local[(j+1)%3]^local[(j+2)%3]
                keys.append(4*local[0]+local[1])
            decoded[tuple(keys)] += sgn*amplitudes[z]
            labels.append(z)
    require(decoded==Counter({(j,j,j):2 for j in range(16)}),"phase correction")
    # Exhaust every pad string for every occurring triple. Bit-packing
    # a ciphertext as a base-4 word makes a compact uniformity test.
    channels = [(i,j) for i in T for j in T if i!=j]
    checked = 0
    for z in labels:
        observed = set()
        for pads in range(1<<12):
            encrypted = 0
            views = [dict() for _ in T]
            for k,(i,j) in enumerate(channels):
                pad = (pads>>(2*k))&3
                c = pad^z[i]
                encrypted += c<<(2*k)
                views[j][i] = c^pad
            observed.add(encrypted)
            for j,v in enumerate(views):
                v[j] = v[(j+1)%3]^v[(j+2)%3]
                require(tuple(v[k] for k in T)==z,"receiver map")
            checked += 1
        require(len(observed)==4096,"perfect transcript independence")
    return {"nonzero":len(labels),"positive":sum(x>0 for x in amplitudes.values()),
            "negative":sum(x<0 for x in amplitudes.values()),
            "basis_triples":64,"joint_cases":checked}


def gate_cost(n,t,b):
    # n incidence units on each outward link, t on each helper
    # triangle link. b gives the three inter-port ebit counts.
    B = tuple(min(x,n+t) for x in b)
    return min(4*n,3*n+2*t,2*n+t+min(B),sum(B),2*(sum(B)-max(B)))//2


def route(n,t,b,k):
    """Emit the number of coherent four-bit units, then route each
    remaining tree on explicit port subgraphs. Verify every edge."""
    B = [min(x,n+t) for x in b]
    a = max(0,4*k-6*n-3*t)
    c,h,r = n-2*a,t-a,k-4*a
    spare = [x-3*a for x in B]
    require(min(c,h,r,*spare)>=0,"coherent allocation")
    low = max(0,2*r-2*c-h)
    x = [low]*3
    for i in T:
        x[i] += min(2*r-sum(x),min(r,spare[i])-x[i])
    require(sum(x)==2*r and min(x)>=low,"side assignment")
    # Inter-port edge i joins the two clusters other than i.
    # A tree skips exactly one such edge.
    paths = [tuple(j for j in T if j!=i) for i in T for _ in range(r-x[i])]
    require(len(paths)==r,"routing deficit")
    trees = [set() for _ in paths]
    def port(j,i):
        return 3+2*j+int(i==(j+2)%3)
    allowed = Counter()
    for i in T:
        u,v = (i+1)%3,(i+2)%3
        pair = tuple(sorted((port(u,i),port(v,i))))
        allowed[pair] = spare[i]
        for j,path in enumerate(paths):
            if i in path:
                trees[j].add(pair)
    for j in T:
        v,w = (j+1)%3,(j+2)%3
        a1,a2 = port(j,v),port(j,w)
        allowed[j,a1] = allowed[j,a2] = c
        allowed[a1,a2] = h
        hub = [p for p,used in enumerate(paths) if j not in used]
        extra = {v:max(0,x[v]-c),w:max(0,x[w]-c)}
        picks = {i:set() for i in (v,w)}
        for i in (v,w):
            leaves = [p for p,used in enumerate(paths) if i in used and j in used]
            ids = (hub+leaves)[:extra[i]]
            picks[i].update(ids)
            hub = [p for p in hub if p not in picks[i]]
            require(len(ids)==extra[i],"rerouting deficit")
        for idx,path in enumerate(paths):
            for i,opposite in ((v,w),(w,v)):
                if i not in path:
                    continue
                if idx in picks[i]:
                    trees[idx].add((a1,a2))
                    trees[idx].add((j,port(j,opposite)))
                else:
                    trees[idx].add((j,port(j,i)))
    load = Counter()
    for tree in trees:
        vertices = {v for e in tree for v in e}
        seen = {0}
        for _ in tree:
            for e in tree:
                if set(e)&seen:
                    seen.update(e)
        require(len(vertices)==len(tree)+1 and set(T)<=seen==vertices,"constructed tree")
        load.update(tree)
    require(all(v<=allowed[e] for e,v in load.items()),"excess inventory")
    return a


def split_tests():
    from itertools import combinations_with_replacement
    # Edge classes for an independent calculation over all partitions.
    units = [(i,3+2*i+j,0) for i in T for j in (0,1)]
    units += [(3+2*i,4+2*i,1) for i in T]
    units += [(3+2*((i+1)%3)+1,3+2*((i+2)%3),2+i) for i in T]
    forms = set()
    for base in ((0,0,1),(0,1,0),(0,1,1),(0,1,2)):
        d = max(base)
        for word in product(range(1+d),repeat=6):
            labels = base+word
            capacity = [0]*5
            for i,j,c in units:
                capacity[c] += (labels[i]!=labels[j])
            forms.add((tuple(capacity),d))
    tested = mixed = constructions = 0
    for n in range(1,6):
        for t in range(6):
            for b in combinations_with_replacement(range(n+t+1),3):
                value = gate_cost(n,t,b)
                bound = min(dot(v,(n,t,*b))//d for v,d in forms)
                require(value==bound,"split cut bound")
                extra = route(n,t,b,value)
                constructions += value-4*extra
                mixed += int(extra>0)
                tested += 1
    # Unequal budgets outside the grid. The first budget alone is reduced.
    # This suggested adversarial case tests both truncation and the transition.
    sensitive = []
    for amount in (9,8):
        b = (amount,10,40)
        actual = gate_cost(7,3,b)
        require(actual==min(dot(v,(7,3,*b))//d for v,d in forms),"asymmetric cut")
        units_used = route(7,3,b,actual)
        key = min(14,(6*7+3*3+min(b))//4,(3*7+2*3)//2)
        sensitive.append([actual,key,units_used])
    require(sensitive==[[13,13,1],[12,13,0]],"asymmetric thresholds")
    # Exact per-copy values at n=8 full copies, including the two transitions.
    grid = []
    for amount in (0,4,8,12,16,18,20,22,24):
        c = min(32,(15*8+amount)//4)
        g = gate_cost(16,8,[amount]*3)
        route(16,8,[amount]*3,g)
        grid.append([str(Fraction(v,8)) for v in (amount,c,g)])
    return {"inventories":tested,"using_coherent_units":mixed,"trees":constructions,
            "asymmetric":sensitive,"partition_forms":len(forms),"grid":grid}


# Symmetric zero-diagonal matrices denote alternating forms over F_2.
# Rows, vectors and linear forms are represented by bit sets.
def parity(x):
    return x.bit_count() & 1


def bxor(seq):
    val = 0
    for v in seq:
        val ^= v
    return val


def plus_form(v,w):
    return tuple(a^b for a,b in zip(v,w))


def matrix_rank(rows):
    basis = {}
    for value in rows:
        while value:
            pivot = value.bit_length()-1
            if pivot not in basis:
                basis[pivot] = value
                break
            value ^= basis[pivot]
    return len(basis)


def simple_form(u,v,dim):
    rows = [0]*dim
    for i in bits(u):
        rows[i] ^= v
    for i in bits(v):
        rows[i] ^= u
    return tuple(rows)


def wedges(form):
    """Split an alternating matrix into individual Bell-pair labels."""
    rest = form
    labels = []
    for i in range(len(form)):
        if rest[i]:
            j = next(bits(rest[i]))
            u,v = rest[i],rest[j]
            require(not (u>>i&1 or v>>j&1) and v>>i&1, "not alternating")
            labels.append((u,v))
            rest = plus_form(rest,simple_form(u,v,len(form)))
    require(not any(rest) and 2*len(labels)==matrix_rank(form),"rank factorization")
    return labels


def triples(total):
    for i in range(total+1):
        for j in range(total+1-i):
            yield i,j,total-i-j


def vertex_add(a,i):
    return tuple(x+int(i==j) for j,x in enumerate(a))


def binary_flags(n):
    return [[1<<j for j in range(n)], [1<<(n-1-j) for j in range(n)],
            [sum((comb(i,j)%2)<<i for i in range(j,n)) for j in range(n)]]


def flag_lifts(flags,counts):
    """Project the first counts[i] flag vectors. Return a right inverse and
    a kernel basis in coordinates given by the three ordered flag bases."""
    n = len(flags[0])
    pivots = {}
    kernel = []
    def reduce(x,w):
        while x:
            t = x.bit_length()-1
            if t not in pivots:
                break
            a,b = pivots[t]
            x ^= a
            w ^= b
        return x,w
    for i,c in enumerate(counts):
        for j in range(c):
            x,w = reduce(flags[i][j],1<<(i*n+j))
            if x:
                pivots[x.bit_length()-1] = (x,w)
            else:
                kernel.append(w)
    require(len(pivots)==n and len(kernel)==sum(counts)-n,"three-flag direct sum")
    return [reduce(1<<j,0)[1] for j in range(n)], kernel


def cross_pair(flags):
    # b[i] is the i-th row of the triangularly determined bilinear pairing.
    n = len(flags[0])
    b = [0]*n
    mask = (1<<n)-1
    def val(x,y):
        return parity(bxor(b[i] for i in bits(x&mask)) & (y>>n))
    for total in range(2,n+1):
        for p in range(1,total):
            q = total-p
            _,(v,) = flag_lifts(flags,(p,q,n+1-total))
            require(v>>(p-1)&1 and v>>(n+q-1)&1,"last two coefficients")
            if not val(v,v):
                b[p-1] |= 1<<(q-1)
            require(val(v,v)==1,"triangular construction")
    return val


def face_form(flags,pair,counts):
    """Bilinear lifts on the two lanes. The last two blocks of
    V = X + X* + X* are ordered by flag 0 and flag 1 respectively."""
    n = len(flags[0])
    k = 2*n
    right,kernel = flag_lifts(flags,counts)
    require(len(kernel) in (0,1),"invalid face type")
    # Row i of to_x is the projection of the i-th flag coordinate,
    # for the first two color terms of the alternating form.
    to_x = flags[0]+flags[1]
    mask = (1<<n)-1
    def xy(w,y):
        uv = bxor(to_x[j] for j in bits(w&mask))
        wv = bxor(to_x[n+j] for j in bits((w>>n)&mask))
        return parity(uv&y) ^ parity(wv&(y>>k))
    # A vector before projection is (w_first,w_second,y), the middle
    # entries of y belong to the second lane of the first dual block.
    def omega(u,v):
        x,z,y = u
        a,b,c = v
        return (pair(x,b)^pair(a,z)^xy(x,c)^xy(z,c>>n)^xy(a,y)^xy(b,y>>n))
    lift = [(w,0,0) for w in right]+[(0,w,0) for w in right]+[(0,0,1<<i) for i in range(2*k)]
    if kernel:
        v = kernel[0]
        d,e = (v,0,0),(0,v,0)
        require(omega(d,e)==1,"singular relation plane")
        lift = [(x^(v if omega((x,z,y),e) else 0), z^(v if omega((x,z,y),d) else 0), y)
                for x,z,y in lift]
        require(all(not omega(t,d) and not omega(t,e) for t in lift),"orthogonality")
    form = [0]*len(lift)
    for i,u in enumerate(lift):
        for j in range(i):
            if omega(u,lift[j]):
                form[i] |= 1<<j
                form[j] |= 1<<i
    return tuple(form)


def triangular_protocol(m,emit=False):
    """Compile the binary grid code. With emit=True return one record
    per edge with budget and X,Z labels in binary check coordinates.
    The j-th bit of each label specifies that check on one qubit."""
    require(isinstance(m,int) and m>=2,"grid size")
    u = (2*m+1)//3
    n = 3*u-m+1
    k = 2*n
    flags = binary_flags(n)
    pair = cross_pair(flags)
    zero = (0,)*(3*k)
    def surface(t):
        return face_form(flags,pair,tuple(t))
    outside = [surface([n*int(i==j) for j in range(3)]) for i in range(3)]
    def corner_path(i):
        j,l = [h for h in range(3) if h!=i]
        chain = [outside[l]]
        for x in range(1,n+1):
            t = [0]*3
            t[j],t[l] = x,n-x
            nxt = surface(t)
            diff = wedges(plus_form(chain[-1],nxt))
            require(len(diff)==2,"corner geodesic")
            chain.extend([plus_form(chain[-1],simple_form(*diff[0],3*k)),nxt])
        require(chain[-1]==outside[j],"endpoint")
        return j,l,chain
    sides = [corner_path(i) for i in range(3)]
    def face(c):
        if max(c)<u:
            return surface([u-x for x in c])
        i = c.index(max(c))
        j,l,path = sides[i]
        h = n+c[l]-c[j]
        require(0<=h<=2*n,"side index")
        val = path[h]
        if c[i]==u and sum(c)==m-1:
            require(val==surface([u-x for x in c]),"seam")
        return val
    up = {a:face(a) for a in triples(m-1)}
    records = {}
    def connect(a,i,other,budget):
        v,w = sorted(vertex_add(a,j) for j in range(3) if j!=i)
        require((v,w) not in records,"repeated edge")
        labels = wedges(plus_form(up[a],other))
        require(len(labels)<=budget,"edge over budget")
        records[v,w] = (budget,labels)
    for b in triples(m-2):
        center = face(b)
        for i in range(3):
            connect(vertex_add(b,i),i,center,int(b[i]<u))
    for a in up:
        for i in range(3):
            if a[i]==0:
                budget = 2*(n-u)+sum(max(0,x-u) for j,x in enumerate(a) if j!=i)
                connect(a,i,outside[i],budget)
    sites = list(triples(m))
    require(len(records)==3*m*(m+1)//2,"triangular edge count")
    load = sum(row[0] for row in records.values())
    require(2*load==2*n*(3*m+u)+u*(2*m+1-3*u),"embedding cost")
    # Recover the physical local checks from just the explicit edge labels.
    # Append checks on the measured ancilla halves, leaving output qubits alone.
    local = {v:[] for v in sites}
    terminal = []
    for (v,w),(cap,labels) in records.items():
        local[v].extend(labels)
        local[w].extend(labels)
        require(sum(abs(a-b) for a,b in zip(v,w))==2,"metric step")
    for v in sites:
        if max(v)==m:
            i = v.index(m)
            anc = [(1<<j,bxor(1<<(k+h*k+j) for h in (0,1) if h!=i))
                   for j in range(k)]
            require(len(local[v])==k,"terminal degree saturation")
            local[v].extend(anc)
            terminal.extend(anc)
        sym = zero
        for a,b in local[v]:
            sym = plus_form(sym,simple_form(a,b,3*k))
        require(sym==zero,"noncommuting local Pauli measurements")
    require(matrix_rank([x for row in terminal for x in row])==3*k,"incomplete GHZ signs")
    simplex = simplex_witness(m,records)
    ratio = balanced_centers(m,u,n)
    require(simplex*ratio==2*k,"sharp comparison")
    if emit:
        return records
    return dict(m=m,sites=len(sites),budget=load,used=sum(len(x) for _,x in records.values()),
                rank=3*k,GHZ=k,private=str(simplex/2),ratio=str(ratio))



def symmetric_coupling(level,m):
    """Find a nonnegative rational witness by phase I simplex. The
    proof of existence is separate and does not depend on these examples."""
    active = [i for i in level if level[i]]
    cols = [(a,b,m-a-b) for a in active for b in active
            if a<=b<=m-a-b and m-a-b in active]
    d,n = len(active),len(cols)
    # Symmetrizing a triple gives incidence count / 3 at each level.
    tab = [[Fraction(col.count(h)) for col in cols] +
           [Fraction(j==i) for j in range(d)]+[3*level[h]]
           for i,h in enumerate(active)]
    basis = [n+i for i in range(d)]
    for _ in range(5000):
        artificial = [t for i,t in enumerate(tab) if basis[i]>=n]
        if not any(t[-1] for t in artificial):
            break
        enter = next((j for j in range(n+d)
                      if sum(t[j] for t in artificial)>int(j>=n)),None)
        require(enter is not None,"infeasible marginal system")
        i = min((k for k,t in enumerate(tab) if t[enter]>0),
                key=lambda k:(tab[k][-1]/tab[k][enter],basis[k]))
        basis[i] = enter
        pivot = tab[i][enter]
        tab[i] = [x/pivot for x in tab[i]]
        for k,t in enumerate(tab):
            if k!=i and t[enter]:
                tab[k] = [a-t[enter]*b for a,b in zip(t,tab[i])]
    mass = Counter()
    for col,t in zip(basis,tab):
        require(t[-1]>=0 and (not t[-1] or col<n),"missing nonnegative coupling")
        if t[-1]:
            for v in permutations(cols[col]):
                mass[v] += t[-1]/6
    for i in range(3):
        got = Counter()
        for v,val in mass.items():
            require(min(v)>0 and sum(v)==m,"interior triple")
            got[v[i]] += val
        require(got==Counter(level),"marginal")
    return mass


def balanced_centers(m,u,n):
    """Check all choices of the discrete ball and the per-step intensities."""
    a = Fraction(u*(2*m+1-3*u),2*n)
    D = 3*m+u+a
    prob = 4*(u+a)/D
    centers = Counter()
    s = (m-1)//3
    for x in range(2*s+1):
        y = (x+s)%(2*s+1)
        v = (x,y,3*s-x-y)
        inc = m-1-3*s
        # The remainder 2 is realized instead by decrement from s+1.
        if inc==2:
            continue
        if inc==0:
            centers[v] += Fraction(1,2*s+1)
        else:
            for i,h in enumerate(v):
                centers[vertex_add(v,i)] += Fraction(h+1,(2*s+1)*(3*s+3))
    if m%3==0:
        s = m//3
        for x in range(2*s+1):
            y = (x+s)%(2*s+1)
            v = (x,y,3*s-x-y)
            for i,h in enumerate(v):
                if h:
                    w = tuple(t-int(i==j) for j,t in enumerate(v))
                    centers[w] += Fraction(h,(2*s+1)*3*s)
    require(sum(centers.values())==1 and all(min(v)>=0 and max(v)<=u and sum(v)==m-1
                                              for v in centers),"centers")
    for i in range(3):
        for j in range(m):
            marginal = sum(p for v,p in centers.items() if v[i]==j)
            corner = (1-a if j==u else int(j>u))/(m-u-a)
            require(prob*marginal/2+(1-prob)*Fraction(2,3)*corner==2/D,"step intensity")
    return 4*m/D


def simplex_witness(m, graph):
    """Tight rational lower bound on the three-label simplex objective.
    Every flow is checked against the actual edge inventory."""
    u = (2*m+1)//3
    n,h = 3*u-m+1,m-u
    r = Fraction((h-1)*(n-1),m*(2*u-m+1))
    require(0<=r<1,"middle level")
    level = {j:2*Fraction(1 if j<h else r if j<=u else 0) for j in range(1,m)}
    mass = symmetric_coupling(level,m)
    def common(j):
        return int(j<=u)-level[j]/2
    start = -u-(2*u-m+1)*(1-r)/2
    # Supply the free component on each coordinate line.
    constant = {}
    for i in range(3):
        j,l = (i+1)%3,(i+2)%3
        for h in range(m):
            flow = start if h==0 else -level[h]/2
            last = None
            for b in range(m-h+1):
                c = m-h-b
                a = [0]*3
                a[i],a[j],a[l] = h,b,c
                v = tuple(a)
                if last is not None:
                    edge = tuple(sorted((last,v)))
                    require(edge not in constant,"duplicate constant")
                    constant[edge] = (i,flow if edge[0]==last else -flow)
                if b and c:
                    flow += mass[v] if h else common(b)+int(b<=u)+int(c<=u)
                last = v
    require(set(constant)==set(graph),"line coverage")
    div = Counter()
    for (v,w),(cap,_) in graph.items():
        lab,value = constant[v,w]
        for j in range(3):
            delta = v[j]-w[j]
            require((delta==0)==(lab==j),"wrong coordinate")
            f = value if not delta else cap*delta
            require(abs(f)<=cap and f*delta==cap*abs(delta),"capacity or alignment")
            div[v,j] += f
            div[w,j] -= f
    score = 0
    for v in triples(m):
        active = [div[v,i] for i in range(3) if v[i]]
        if max(v)!=m:
            require(max(active)==min(div[v,i] for i in range(3)),"optimality witness")
        score += active[0]
    require(score*m==2*sum(w for w,_ in graph.values()),"simplex optimum")
    return score/2


def grid_cuts(m):
    """Independent enumeration at m=3,4 from coordinate adjacency.
    Record the union of minimum cuts. This suffices to check all
    single-pair deletions, since an integral cut loses at most one."""
    require(m in (3,4),"exhaustive range")
    vertices = [(i,j,m-i-j) for i in range(m+1) for j in range(m+1-i)]
    sites = sorted(vertices,key=lambda v:max(v)!=m)
    edges = []
    for i,j in combinations(range(len(sites)),2):
        a,b = sites[i],sites[j]
        if sum(abs(c-d) for c,d in zip(a,b))!=2:
            continue
        fixed = next(c for c,d in zip(a,b) if c==d)
        if fixed==0:
            capacity = 4 if m==3 else 6
        else:
            capacity = int(fixed<(3 if m==3 else 4))
        if capacity:
            edges.append((i,j,capacity))
    expected = triangular_protocol(m,emit=True)
    require(sum(cap for _,_,cap in edges)==sum(x for x,_ in expected.values()),"definition")
    for i,j,cap in edges:
        require(expected[tuple(sorted((sites[i],sites[j])))][0]==cap,"edge inventory")
    triple = 10**8
    covered = 0
    count = 0
    for word in product(range(3),repeat=len(sites)-3):
        choice = (0,1,2)+word
        val = sum(cap for i,j,cap in edges if choice[i]!=choice[j])
        if val<triple:
            triple,count,covered = val,0,0
        if val==triple:
            count += 1
            covered |= sum(1<<e for e,(i,j,_) in enumerate(edges) if choice[i]!=choice[j])
    binary = 10**8
    for start in ((0,0,1),(0,1,0),(1,0,0)):
        for word in product(range(2),repeat=len(sites)-3):
            choice = start+word
            binary = min(binary,sum(cap for i,j,cap in edges if choice[i]!=choice[j]))
    require((triple,binary)==((16,8) if m==3 else (24,12)),"independent cuts")
    require(covered==(1<<len(edges))-1,"deletion not witnessed")
    return dict(m=m,two=binary,three=triple,minimum_cuts=count,all_edges=len(edges),
                checked_three=3**(len(sites)-3),checked_two=3*2**(len(sites)-3))


def independent_coupling():
    """A second m=14 mass certificate, supplied by GPT-6.3 Astra."""
    z = {(2,3,9):26,(1,5,8):21,(2,4,8):4,(3,3,8):1,
         (1,6,7):14,(2,5,7):5,(3,4,7):7,(4,4,6):12}
    counts = Counter()
    for v,count in z.items():
        require(sum(v)==14,"sum")
        for a in v:
            counts[a] += count
    require(all(counts[j]==(35 if j<5 else 26) for j in range(1,10)),"marginal")
    return sum(z.values())


def crossed_blocks():
    """Seven sites with three crossed helper cuts. Helpers have
    labels 3=p, 4=q, 5=r, 6=s. The split helper is the old H0."""
    inventory = {(0,5):2,(0,6):2,(1,6):2,(1,4):2,(2,3):2,(2,5):2,
                 (3,4):2,(3,6):1,(4,5):1,(5,6):1}
    def cut(labels):
        return sum(c for (i,j),c in inventory.items() if labels[i]!=labels[j])
    pairs = [cut(base+w) for base in ((0,0,1),(0,1,0),(1,0,0))
             for w in product(range(2),repeat=4)]
    triples0 = [cut((0,1,2)+w) for w in product(range(3),repeat=4)]
    require(min(pairs)==4 and min(triples0)==8,"crossed partition values")
    # Collapsing p and q to the same simplex midpoint gives cost 7.5.
    simplex = [(2,0,0),(0,2,0),(0,0,2),(0,1,1),(0,1,1),(1,0,1),(1,1,0)]
    require(sum(c*sum(abs(a-b) for a,b in zip(simplex[i],simplex[j]))
                for (i,j),c in inventory.items())==30,"midpoints")
    def endpoint(i,v):
        if i!=0:
            return 5 if i==1 else 6
        return 3 if v in (2,6) else 4
    blocks = []
    for n in range(1,5):
        used = Counter()
        requests = [int(i<n-1) for i in T]
        packed = []
        for i in T:
            j,l = [u for u in T if u!=i]
            count = n-1-requests[l]
            choices = [j]*count+[l]*(n-count)
            for arm in [None]*requests[i]+choices:
                raw = [(j,endpoint(l,j)),(l,endpoint(j,l))]
                if arm is None:
                    raw += [(i,endpoint(j,i)),(i,endpoint(l,i))]
                else:
                    raw.append((i,endpoint(arm,i)))
                    raw.append((endpoint(j,endpoint(l,0)),endpoint(l,endpoint(j,0))))
                nodes = {a for e in raw for a in e}
                if {3,4}<=nodes:
                    raw.append((3,4))
                seen = {0}
                for _ in raw:
                    for e in raw:
                        if seen&set(e):
                            seen.update(e)
                require(len(nodes)==len(raw)+1 and nodes==seen and set(T)<=nodes,"tree")
                used.update(tuple(sorted(e)) for e in raw)
                packed.append([tuple(sorted(e)) for e in raw])
        require(all(count<=n*inventory[e] for e,count in used.items()),"tree budget")
        require(len(packed)==4*n-1 and used[3,4]==2*(n-1),"tree count")
        blocks.append(packed)
    return inventory,blocks


def crossed_counts(b,w):
    require(type(b) is int and type(w) is int and b>=1 and w>=0,"crossed budgets")
    k = min(4*b,(6*b+w)//2,(21*b+w)//6)
    if 4*k>=15*b:
        d = 4*b-k
        return k, b-4*d, [4]*d
    total = 4*b-k
    left = b-total
    return k,0,[1+min(3,max(0,left-3*i)) for i in range(total)]


def crossed_protocol(b,w):
    """Produce actual binary edge labels in the same format as the grid."""
    inventory,blocks = crossed_blocks()
    k,full,trees = crossed_counts(b,w)
    data = {edge:(c*b if edge!=(3,4) else w,[]) for edge,c in inventory.items()}
    at = 0
    # Embed each small check register into the common 3*k label space.
    def lift(x,width):
        return sum(((x>>(j*width))&((1<<width)-1))<<(k*j+at) for j in T)
    def unit(v):
        return v.index(2) if 2 in v else (3,5,6)[v.index(0)]
    original = triangular_protocol(2,emit=True)
    for _ in range(full):
        for (u,v),(_,labels) in original.items():
            i,j = sorted([unit(u),unit(v)])
            # Split the old H0 into p (C,s) and q (B,r).
            bridge = (i,j) in ((2,3),(3,6))
            if i==3 and j==5:
                i = 4
            if (i,j)==(1,3):
                j = 4
            for x,z in labels:
                row = lift(x,4),lift(z,4)
                data[i,j][1].append(row)
                if bridge:
                    data[3,4][1].append(row)
        at += 4
    for size in trees:
        for tree in blocks[size-1]:
            for edge in tree:
                side = {edge[0]}
                for _ in tree:
                    for e in tree:
                        if e!=edge and side&set(e):
                            side.update(e)
                z = bxor((4,2,6)[i] for i in T if i in side)
                require(z!=0,"redundant tree link")
                data[edge][1].append((lift(1,1),lift(z,1)))
            at += 1
    require(at==k and all(len(rows)<=cap for cap,rows in data.values()),"allocation")
    for v in range(7):
        total = (0,)*(3*k)
        for edge,(_,rows) in data.items():
            if v in edge:
                for x,z in rows:
                    total = plus_form(total,simple_form(x,z,3*k))
        if v<3:
            for i in range(k):
                total = plus_form(total,simple_form(1<<i,bxor(1<<(k+h*k+i)
                                  for h in (0,1) if h!=v),3*k))
        require(not any(total),"incorrect local form")
    return k,data


def crossed_network():
    inventory,blocks = crossed_blocks()
    checked = 0
    tests = []
    cuts = [(max(t),t+w) for t in ((0,0,1),(0,1,0),(1,0,0),(0,1,2))
            for w in product(range(max(t)+1),repeat=4)]
    for b in range(1,21):
        for w in range(3*b+2):
            k,full,plans = crossed_counts(b,w)
            require(full>=0 and all(1<=n<=4 for n in plans) and
                    full+sum(plans)==b and 3*full+sum(2*(n-1) for n in plans)<=w
                    and k==4*full+sum(len(blocks[n-1]) for n in plans),"resource identity")
            value = min(2*sum(w if (i,j)==(3,4) else count*b
                              for (i,j),count in inventory.items() if p[i]!=p[j])//d
                        for d,p in cuts)
            require(value==min(8*b,6*b+w),"ordinary bound")
            if w==3*b-1:
                require(k==4*b-1,"last missing pair")
            checked += 1
    for b,w in ((1,0),(2,2),(4,6),(6,12),(8,16),(8,18),(9,26),(10,30)):
        k,network = crossed_protocol(b,w)
        tests.append([b,w,k,len(network[3,4][1])])
    return {"cuts":len(cuts),"checked":checked,"circuits":tests}


def run():
    return {"algebra":polyhedral(),"protocol":circuit(),"split":split_tests(),
            "triangles":[triangular_protocol(m) for m in range(2,15)],
            "independent_coupling":independent_coupling(),
            "independent_cuts":[grid_cuts(m) for m in (3,4)],
            "crossed":crossed_network()}


if __name__=="__main__":
    print(run())
