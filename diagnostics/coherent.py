"""Exact path-window tests, binary rank-one optima and nonabelian examples."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import factorial, prod


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def blocks(words, e):
    """Occupied row neighbourhoods, checking disjointness and area."""
    fibres = {}
    for w in words:
        fibres.setdefault(w[:e],set()).add(w[e:])
    labels = sorted({frozenset(c) for c in fibres.values()},key=lambda p: sorted(p))
    require(all(not a&b for a,b in combinations(labels,2)),"rectangle support")
    out = {w:labels.index(frozenset(fibres[w[:e]])) for w in words}
    require(all(len(cols)*sum(v==cols for v in fibres.values())==
                sum(value==i for value in out.values()) for i,cols in enumerate(labels)),
            "block areas")
    return out


def assignment_mask(points):
    """Bit vectors for individual entries in the full Cartesian space."""
    axes = [sorted(set(a)) for a in zip(*points)]
    base = {w:1<<i for i,w in enumerate(product(*axes))}
    masks = []
    for j,axis in enumerate(axes):
        # Subsets on one axis, grown by one coordinate value at a time.
        choices = [0]
        for a in axis:
            bitset = sum(v for w,v in base.items() if w[j]==a)
            choices += [v|bitset for v in choices]
        masks.append(choices[1:])
    return base,masks


def path_test(name,points):
    require(len(points)==len(set(points)),"duplicate entry")
    groups = [blocks(points,i) for i in range(1,len(points[0]))]
    counts = [sorted(Counter(g.values()).values(),reverse=True) for g in groups]
    choices = [range(1<<len(c)) for c in counts]
    mask_tests = best_kept = 0
    for masks in product(*choices):
        subset = [w for w in points if all((t>>g[w])&1 for g,t in zip(groups,masks))]
        for i,t in enumerate(masks):
            require(len(set(blocks(subset,i+1).values()))<=t.bit_count(),"window rank")
        if all(t.bit_count()<=1 for t in masks):
            best_kept = max(best_kept,len(subset))
        mask_tests += 1
    base,axes = assignment_mask(points)
    target = sum(base[w] for w in points)
    loss = len(points)
    products = minima = 0
    # Rank one over F_2 is just a Cartesian product of nonempty subsets.
    axes.sort(key=len)
    for partial in product(*axes[:-1]):
        p = (1<<len(base))-1
        for bitset in partial:
            p &= bitset
        for b in axes[-1]:
            e = ((p&b)^target).bit_count()
            if e<loss:
                loss,minima = e,0
            minima += int(e==loss)
            products += 1
    require(products==prod(map(len,axes)),"enumeration")
    require(best_kept<=len(points)-loss<=min(c[0] for c in counts),"score bracket")
    return {"case":name,"entries":len(points),"areas":counts,"masks":mask_tests,
            "kept":best_kept,"rank_one":products,"best_gain":len(points)-loss,
            "products_at_best":minima}


def four_site():
    sizes = ((3,1),(1,1))
    words = [(x,(x,h,i),(h,y,j),y) for x,h,y in product(range(2),repeat=3)
             for i in range(sizes[x][h]) for j in range(sizes[y][h])]
    # Matrix entry of the commutator on a pair with different endpoint labels.
    for direction,ix in ((words,1),([w[::-1] for w in words],0)):
        first = next(w for w in direction if w[0]==0 and w[1][ix]==0)
        second = next(w for w in direction if w[0]==1 and w[1][ix]==0)
        def right(w):
            return {u[2:] for u in direction if u[:2]==w[:2]}
        overlap = Q(len(right(first)&right(second)),len(words))
        diag = Counter(w[0] for w in direction)
        require(overlap*Q(diag[0]-diag[1],len(words))==Q(2,25),"noncommuting")
    require(sum(w[0]==0 and w[3]==0 for w in words)==10,"end dependence")
    return words


def subgroup_check():
    """Graph of the sign homomorphism S3 -> C2, with a second branch.

    C = {(s,t,parity(s)+parity(t))}. Nonabelian under coordinate products.
    Test C and a translated coset on all three bipartitions.
    """
    syms = list(permutations(range(3)))
    parity = lambda s: sum(s[i] > s[j] for i,j in combinations(range(3),2)) % 2
    records = []
    for flip in range(2):
        points = [(s,t,(parity(s)+parity(t)+flip)%2) for s,t in product(syms,repeat=2)]
        if len(set(points)) != factorial(3)**2:
            raise AssertionError("size")
        for i in range(3):
            pairs = {(v[i], tuple(a for j,a in enumerate(v) if j!=i)) for v in points}
            u, w = sorted({a for a,_ in pairs}), sorted({b for _,b in pairs})
            matrix = [[int((a,b) in pairs) for b in w] for a in u]
            rows = {tuple(row) for row in matrix}
            if any(not sum(row) for row in rows) or any(sum(x*y for x,y in zip(a,b))
                    for a,b in combinations(rows,2)):
                raise AssertionError("not a disjoint rectangle union")
            r = len(rows)
            if len(u)*len(w) != r*len(points) or not all(any(row) for row in rows):
                raise AssertionError("group flattening")
            records.append([flip,i,len(u),len(w),r])
    return records


def coherent_arrays():
    tests = 0
    for q in (3,5,7):
        words = [(x,y,(x+y)%q,(x+2*y)%q) for x,y in product(range(q),repeat=2)]
        for perm in permutations(range(4)):
            data = [tuple(w[i] for i in perm) for w in words]
            for i in range(1,4):
                sizes = Counter(blocks(data,i).values())
                rank = q**min(i,4-i)
                require(len(sizes)==rank and all(v*rank==q*q for v in sizes.values()),"flat array")
                tests += 1
    return tests


def run():
    equal = [(int(i==0),(i,j),int(i==0)) for i,j in product(range(4),repeat=2)]
    independent = [(int(i==0),(i,j),int(j==0)) for i,j in product(range(4),repeat=2)]
    negative = [(int(i==0),i,int(i==1)) for i in range(4)]
    cases = [path_test(name,data) for name,data in
             (("Equal",equal),("Independent",independent),("Exclusive",negative),("Four sites",four_site()))]
    require(cases[0]["areas"]==cases[1]["areas"]==[[12,4],[12,4]],"same spectra")
    require(cases[-1]["areas"]==[[14,6],[16,4],[14,6]],"path marginals")
    return {"paths":cases,"rank_one_products":sum(c["rank_one"] for c in cases),
            "mask_tests":sum(c["masks"] for c in cases),
            "cosets":subgroup_check(),"array_tests":coherent_arrays()}


if __name__=="__main__":
    print(run())
