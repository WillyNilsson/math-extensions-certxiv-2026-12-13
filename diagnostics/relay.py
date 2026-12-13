"""Exhaustive exact checks for the one-helper packing law.

Two independent routines. One counts all packings by removing a feasible
labelled tree. The other only uses partitions and edge counts. Each result
is a bit set encoding ALL (number of trees, number containing the helper).
The helper may be a leaf, as in the two graphic matroids of the paper.
"""
from itertools import combinations, product
from math import comb
from collections import Counter


def partitions(n):
    """Restricted growth words for all set partitions of {0,...,n-1}."""
    if n == 1:
        yield (0,)
        return
    for p in partitions(n - 1):
        for j in range(max(p) + 2):
            yield p + (j,)


def trees(n):
    """Enumerate via Prüfer words, independent of the partition test."""
    for word in product(range(n), repeat=n - 2):
        degree = [1] * n
        for vertex in word:
            degree[vertex] += 1
        pairs = []
        for vertex in word:
            leaf = degree.index(1)
            pairs.append(tuple(sorted((leaf, vertex))))
            degree[leaf] = 0
            degree[vertex] -= 1
        pairs.append(tuple(i for i, d in enumerate(degree) if d))
        yield pairs


def cuts(n, edges):
    result = []
    for p in partitions(n):
        crossing = [a for a, (i, j) in enumerate(edges) if j < n and p[i] != p[j]]
        spokes = [[] for _ in range(1 + max(p))]
        for a, (i, j) in enumerate(edges):
            if j == n:
                spokes[p[i]].append(a)
        result.append((crossing, spokes))
    return result


def margins(profile, total, k):
    """Integer interval for the number of spanning trees containing h."""
    missing = max(k * r - x for r, x, _ in profile)
    upper = min(k, total - missing)
    lower = 0
    for r, x, sorted_weights in profile:
        out = total - sorted_weights[0]
        if k * r > x + out:
            return 1, 0
        for i in range(1, r + 1):
            out -= sorted_weights[i]
            lower = max(lower, (k * r - x - out + i - 1) // i)
    return lower, upper


def predicted(capacity, info, stride, forbid_leaf=False):
    profile = []
    for crossing, groups in info:
        x = sum(capacity[a] for a in crossing)
        y = sorted((sum(capacity[a] for a in g) for g in groups), reverse=True)
        profile.append((len(y) - 1, x, y))
    total = sum(profile[0][2])
    largest = max(max(profile,key=lambda row:len(row[2]))[2])
    kmax = min((x + total - y[0]) // r for r, x, y in profile if r)
    answer = 0
    for k in range(kmax + 1):
        low, high = margins(profile, total, k)
        if not (0 <= low <= high <= k):
            raise AssertionError(("empty helper interval", k, capacity, low, high))
        if forbid_leaf:
            high = min(high,total//2,total-largest)
            if high<low:
                raise AssertionError("pruning altered maximum demand")
        answer |= ((1 << (high - low + 1)) - 1) << (stride * k + low)
    return answer


def exhaustive(n, base, *, forbid_leaf=False):
    edges = list(combinations(range(n + 1), 2))
    info = cuts(n, edges)
    stride = 1 + (base - 1) * len(edges) // (n - 1)
    moves = []
    for size in (n, n + 1):
        for tree in trees(size):
            if forbid_leaf and size > n and sum(n in e for e in tree) == 1:
                continue
            positions = [edges.index(e) for e in tree]
            moves.append((sum(1 << i for i in positions), sum(base**i for i in positions),
                          stride + (size - n)))
    if not forbid_leaf and len(set(moves)) != n**(n - 2) + (n + 1)**(n - 1):
        raise AssertionError("Prüfer enumeration")
    reachable = []
    histogram = Counter()
    witnesses = 0
    for state, digits in enumerate(product(range(base), repeat=len(edges))):
        capacity = digits[::-1]
        support = sum(1 << j for j, c in enumerate(capacity) if c)
        answers = 1
        for mask, decrement, increment in moves:
            if support & mask == mask:
                answers |= reachable[state - decrement] << increment
        reachable.append(answers)
        prediction = predicted(capacity,info,stride,forbid_leaf)
        if forbid_leaf and n==2:
            x, u, v = capacity
            direct = sum(1 << (stride * (i + j) + j)
                             for i in range(x + 1) for j in range(min(u, v) + 1))
            if prediction!=direct:
                raise AssertionError("two-terminal product test")
        if answers != prediction:
            raise AssertionError((n, base, edges, capacity, bin(answers), bin(prediction)))
        histogram[(answers.bit_length() - 1) // stride] += 1
        witnesses += answers.bit_count() - 1
    if sum(histogram.values()) != base**comb(n + 1, 2):
        raise AssertionError("missing graphs")
    return {"terminals": n, "max_multiplicity": base - 1, "graphs": len(reachable),
            "positive_graph_k_p_triples": witnesses,
            "histogram_by_max_tree_count": {str(k): histogram[k] for k in sorted(histogram)}}


def partial_markings():
    """A proper subfamily of marked blocks is essential. Also test
    a larger family where using every block understates the endpoint."""
    data = []
    for k in (2,4,8,16,32):
        edges = list(combinations(range(4),2))
        capacities = [0,k//2,k,k//2,k,0]   # ab, ac, ah, bc, bh, ch
        profile = [(len(blocks)-1, sum(capacities[i] for i in outside),
                    sorted((sum(capacities[i] for i in group) for group in blocks),reverse=True))
                   for outside,blocks in cuts(3,edges)]
        interval = margins(profile,2*k,k)
        full = max((k*r-x+r-1)//r for r,x,_ in profile if r)
        if interval!=(k,k) or full*2!=k:
            raise AssertionError(("markings",k,interval,full))
        data.append([k,*interval,full])
    return data


def exponent_diagnostics():
    """Two independent links in series, with three terminals.
    Compute the exact type expression using integers. Compare the
    limiting exponents by a primal optimizer and a different dual one.
    """
    from math import log2
    def entropy(t):
        return -t*log2(t)-(1-t)*log2(1-t)
    def kl(t,p):
        return t*log2(t/p)+(1-t)*log2((1-t)/(1-p))
    def maxima(f):
        lo,hi = 0.,1.
        for _ in range(90):
            a,b = (lo+lo+hi)/3,(lo+hi+hi)/3
            if f(a)>f(b):
                hi = b
            else:
                lo = a
        return max(f(lo),f(hi),f(0.),f(1.))
    def pure(s):
        return (1+s)*log2(.25**(1/(1+s))+.75**(1/(1+s)))
    def flags(s):
        return log2((1+2**s)/2)
    lo,hi = .25,.5
    for _ in range(80):
        q = (lo+hi)/2
        if entropy(q) < .9:
            lo=q
        else:
            hi=q
    # In the path, the cost is the smaller link entropy.
    # Symmetry permits equal tilts on both edges.
    u = maxima(lambda t:.9*t-2*pure(t/2))
    one = maxima(lambda t:.9*t-pure(t))
    v = maxima(lambda t:.57*t-2*flags(t/2))
    w = kl(.4,.5)
    if abs(u-2*kl(q,.25))>1e-12 or abs(v-2*kl(.57,.5))>1e-12 or not 0<one<u:
        raise AssertionError("tilt")
    # Curvature check at capacity. Compare equal tilts to a single-cut tilt.
    from math import log
    limit = 1/(log(2)*(3/16)*log2(3)**2)
    curvatures = []
    for j in (6,9,12,15):
        dx = 2**(-j)
        rate = entropy(.25)+dx
        both = maxima(lambda t:rate*t-2*pure(t/2))/(dx*dx)
        single = maxima(lambda t:rate*t-pure(t))/(dx*dx)
        if abs(both-2*single) > 1e-5:
            raise AssertionError("balanced and marginal dual")
        curvatures.append([j,format(both,'.5f'),format(single,'.5f')])
    if abs(both-limit)>.003:
        raise AssertionError("curvature at capacity")
    def score(pairs,den,bits,loss=False):
        # If both links have the same discrete distribution of yields,
        # their minimum has survival function equal to its square.
        if sum(count for _,count in pairs)!=den:
            raise AssertionError("probabilities")
        tail,numerator = den,0
        for support,count in sorted(pairs):
            numerator += min(1<<bits,support)*count*(2*tail-count)
            tail -= count
        if loss:
            numerator = ((den*den)<<bits)-numerator
        return -(log2(numerator)-2*log2(den)-bits)
    samples = []
    for n in (32,128,512,2048):
        power = 3**n
        choose = 1
        pure_pairs,erased = [],[]
        for i in range(n+1):
            pure_pairs.append((choose,choose*power))
            erased.append((1<<i,choose))
            power //= 3
            choose = choose*(n-i)//(i+1)
        p = score(pure_pairs,4**n,(9*n)//10)/n
        f = score(erased,2**n,(57*n)//100)/n
        tail = sum(x for _,x in erased[2*n//5:])
        loss_num = (4**n-tail**2)
        err = -(log2(loss_num)-2*n)/n
        infidelity = score(erased,2**n,(2*n)//5,True)/n
        if not err <= infidelity+1e-14 <= err+1/n+1e-13:
            raise AssertionError("infidelity and shortfall")
        samples.append([n,format(p,'.6f'),format(f,'.6f'),format(err,'.6f'),format(infidelity,'.6f')])
    if max(abs(float(got)-expected) for got,expected in zip(samples[-1][1:],(u,v,w,w)))>.009:
        raise AssertionError("exponent sample")
    return {"limit":[format(x,'.8f') for x in (u,v,w,w)],"one_cut":format(one,'.8f'),
            "type_scores":samples,"near_capacity":curvatures,"curvature_limit":format(limit,'.6f')}


def augmenting(n,links,k,p):
    """Unweighted graphic matroid union by shortest augmenting paths.
    Each physical edge has a unique index, including parallel copies."""
    goal = k*(n-1)+p
    if len(links)<goal:
        return False
    owner = [-1]*len(links)
    for done in range(goal+1):
        adj = [[[] for _ in range(n+1)] for _ in range(k)]
        for idx,c in enumerate(owner):
            if c>=0:
                x,y = links[idx]
                if c>=p and n in (x,y):
                    raise AssertionError("misplaced spoke")
                adj[c][x].append((y,idx))
                adj[c][y].append((x,idx))
        paths = []
        for c in range(k):
            by_pair = {}
            for x in range(n+1):
                todo = [(x,-1,())]
                found = {x}
                while todo:
                    v,parent,path = todo.pop()
                    by_pair[x,v] = path
                    for y,j in adj[c][v]:
                        if parent==j:
                            continue
                        if y in found:
                            raise AssertionError("exchange cycle")
                        todo.append((y,j,path+(j,)))
                        found.add(y)
            paths.append(by_pair)
        if done==goal:
            return True
        queue = [i for i,f in enumerate(owner) if f<0]
        prev = {i:None for i in queue}
        last = None
        for i in queue:
            edge = links[i]
            for c in range(k):
                if owner[i]==c or (c>=p and n in edge):
                    continue
                path = paths[c].get(edge)
                if path is None:
                    last = i,c
                    break
                for evict in path:
                    if evict not in prev:
                        prev[evict] = i,c
                        queue.append(evict)
            if last:
                break
        if not last:
            return False
        while last:
            i,c = last
            owner[i] = c
            last = prev[i]
    raise AssertionError("missed termination")


def diverse_checks():
    from random import Random
    rng = Random(54012)
    cases = passed = strict = 0
    for n in (4,5):
        edge_types = list(combinations(range(n+1),2))
        info = cuts(n,edge_types)
        for t in range(60):
            capacity = [rng.randrange(0,9 if (j==n and i<3) else 4) if j<n or i<3 else 0
                        for i,j in edge_types]
            if t%2:
                capacity = [a if i==n or j==n or rng.random()>.3 else 0
                            for a,(i,j) in zip(capacity,edge_types)]
            links = [pair for pair,a in zip(edge_types,capacity) for _ in range(a)]
            rng.shuffle(links)
            profile = [(len(blocks)-1,sum(capacity[i] for i in outside),
                        sorted((sum(capacity[i] for i in block) for block in blocks),reverse=True))
                       for outside,blocks in info]
            y = sum(profile[0][2])
            kmax = min((outside+y-w[0])//r for r,outside,w in profile if r)
            for k in sorted({kmax,kmax+1,max(1,kmax-1)}):
                low,high = margins(profile,y,k)
                for p in range(k+1):
                    direct = augmenting(n,links,k,p)
                    if direct!=(low<=p<=high):
                        raise AssertionError(("graphic augmentation",n,capacity,k,p,low,high))
                    cases += 1
                    passed += direct
                    strict += direct and low==high and p<k
    return {"inventories":120,"checked_counts":cases,"attainable":passed,"forced_below_k":strict}


def run():
    rows = [exhaustive(n, b) for n, b in ((2, 6), (3, 5), (4, 3), (5, 2))]
    all_alt = [exhaustive(n,b,forbid_leaf=True) for n,b in ((2,6),(3,5),(4,3),(5,2))]
    alt = all_alt[0]
    if any(x["histogram_by_max_tree_count"]!=y["histogram_by_max_tree_count"] for x,y in zip(rows,all_alt)):
        raise AssertionError("leaf-free demand")
    if (alt["positive_graph_k_p_triples"] != 1695 or
            alt["histogram_by_max_tree_count"] != rows[0]["histogram_by_max_tree_count"]):
        raise AssertionError("helper leaf sensitivity")
    return {"augmentations":diverse_checks(),"proper_marks":partial_markings(),"rates":exponent_diagnostics(),
            "cases": rows, "no_leaf":all_alt,"leaf_free_triples":sum(r["positive_graph_k_p_triples"] for r in all_alt), "graphs": sum(r["graphs"] for r in rows),
            "positive_graph_k_p_triples": sum(r["positive_graph_k_p_triples"] for r in rows)}


if __name__ == "__main__":
    print(run())
