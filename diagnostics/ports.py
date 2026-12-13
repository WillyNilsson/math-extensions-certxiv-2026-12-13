"""Exact selectable-pair tests. One use chooses a single pair from its port set."""
from itertools import combinations
from diagnostics.relay import margins, partitions, trees


def profiles(n, ports):
    for p in partitions(n):
        crossing = groups = 0
        internal = [0] * (1 + max(p))
        for i, support in enumerate(ports):
            labels = {p[j] for j in support if j < n}
            if n in support:
                groups |= 1 << i
                if len(labels) == 1:
                    internal[labels.pop()] |= 1 << i
            elif len(labels) > 1:
                crossing |= 1 << i
        yield crossing, groups, internal


def event_masks(n, ports, forbid_leaf=False):
    # For each labelled tree assign distinct physical resources to its
    # edges via exhaustive backtracking over possible representatives.
    choices = {pair: [1 << i for i, s in enumerate(ports) if set(pair) <= s]
               for pair in combinations(range(n + 1), 2)}
    result = set()
    for size in (n, n + 1):
        for tree in trees(size):
            if forbid_leaf and size>n and sum(n in e for e in tree)==1:
                continue
            ways = {0}
            for pair in tree:
                ways = {a | b for a in ways for b in choices[pair] if not a & b}
            result.update((used, size - n) for used in ways)
    return sorted(result)


def check(n, sizes):
    ports = [set(t) for d in sizes for t in combinations(range(n + 1), d)]
    profiles_all = list(profiles(n, ports))
    moves = event_masks(n, ports)
    leaf_free = set(event_masks(n,ports,True))
    stride = 1 + len(ports) // (n - 1)
    dp,free = [],[]
    feasible,nonempty,proper = 0,0,0
    for state in range(1 << len(ports)):
        outcomes,interior = 1,1
        for need, use in moves:
            if state & need == need:
                outcomes |= dp[state ^ need] << (stride + use)
                if (need,use) in leaf_free:
                    interior |= free[state ^ need] << (stride+use)
        dp.append(outcomes)
        free.append(interior)
        data = [(len(blocks) - 1, (cross & state).bit_count(),
                 sorted([(b & state).bit_count() for b in blocks],reverse=True))
                for cross, _, blocks in profiles_all]
        y = (profiles_all[0][1] & state).bit_count()
        kmax = min((x + y - weights[0]) // r for r, x, weights in data if r)
        singleton = max(max(data,key=lambda d:len(d[2]))[2])
        cap = min(y//2,y-singleton)
        predicted,leaf_prediction = 0,0
        for k in range(kmax + 1):
            lo, hi = margins(data,y,k)
            if hi < lo:
                raise AssertionError(("empty interval", state, n, k))
            if lo>cap:
                raise AssertionError("free minimum")
            leaf_prediction |= sum(1 << (stride*k+p) for p in range(lo,min(cap,hi)+1))
            predicted |= sum(1 << (stride * k + p) for p in range(lo, hi + 1))
        if interior!=leaf_prediction:
            raise AssertionError('leaf-free interval')
        proper += interior.bit_count()-1
        if outcomes != predicted:
            raise AssertionError((state, sizes, n, bin(outcomes), bin(predicted)))
        feasible += outcomes.bit_count() - 1
        nonempty += outcomes > 1
    return {"terminals": n, "port_set_sizes": list(sizes), "instances": len(dp),
            "connected": nonempty, "positive_instance_k_p_triples": feasible,"leaf_free_triples":proper}


def repeated():
    """Independent check with zero, one or two copies per pair and triple.
    Use bit masks for port sets, mixed radix for inventories and a
    separate connectivity search for the realizable single-tree moves.
    """
    from itertools import combinations_with_replacement, product
    labels = [u for u in range(1,16) if u.bit_count() in (2,3)]
    def is_move(indices, vertices,need=0):
        available = [[pair for pair in labels if pair.bit_count()==2 and
                      pair & vertices == pair and pair & labels[i] == pair] for i in indices]
        for edges in product(*available):
            reached = 1
            for _ in edges:
                for edge in edges:
                    if reached & edge:
                        reached |= edge
            if reached == vertices and sum((e>>3)&1 for e in edges)>=need:
                return True
        return False

    stride = 11
    moves = []
    for helper in (0,1):
        for ix in combinations_with_replacement(range(len(labels)),2+helper):
            if ix.count(ix[0]) > 2 or not is_move(ix,15 if helper else 7):
                continue
            mask = sum((1 << (2*i+ix.count(i)-1)) for i in set(ix))
            moves.append((mask,sum(3**i for i in ix),stride+helper,is_move(ix,15 if helper else 7,helper*2)))

    # Blocks in each partition are nonempty disjoint bit sets.
    partitions3 = ((7,), (1,6), (2,5), (3,4), (1,2,4))
    constraints = []
    for Q in partitions3:
        for mark in range(1 << len(Q)):
            outside = []
            for i,t in enumerate(labels):
                blocks = [B for j,B in enumerate(Q) if t & 8 == 0 or (mark >> j)&1]
                if not any((t&7) & B == (t&7) for B in blocks):
                    outside.append(i)
            r,s = len(Q),mark.bit_count()
            allowed = [sum(1 << (k*stride+p) for k in range(11) for p in range(k+1)
                           if (k-p)*(r-1)+p*(r-s) <= total) for total in range(21)]
            constraints.append((Q,mark,outside,allowed))
    all_demands = sum(1 << (k*stride+p) for k in range(11) for p in range(k+1))
    dp = []
    fp = []
    proper = 0
    hits,attached,active,ties,tied_sizes,total_opts=0,0,0,0,0,0
    for state,values in enumerate(product(range(3),repeat=len(labels))):
        c = values[::-1]
        on = sum(((1 << a)-1) << (2*i) for i,a in enumerate(c))
        ans,leaf = 1,1
        for need,step,shift,legal in moves:
            if on & need == need:
                ans |= dp[state-step] << shift
                if legal:
                    leaf |= fp[state-step] << shift
        dp.append(ans)
        fp.append(leaf)
        y=sum(t for t,v in zip(c,labels) if v&8)
        cap=min(y//2,y-max(t for t,v in zip(c,labels) if v in (9,10,12)))
        if ans&sum((2**(min(k,cap)+1)-1)<<(k*stride) for k in range(11))!=leaf:
            raise AssertionError("repeated leaf-free")
        proper += leaf.bit_count()-1
        possible = all_demands
        single = {}
        zero = {}
        for Q,mark,outside,allowed in constraints:
            total = sum(c[i] for i in outside)
            possible &= allowed[total]
            if mark == 0:
                zero[Q] = total
            if mark.bit_count()==1:
                single[Q,Q[mark.bit_length()-1]]=total
        if possible != ans:
            raise AssertionError(("multiset",c,ans,possible))
        hits += ans.bit_count()-1
        attached += ans>1
        # The zero-marking capacity is x(P)+Y. Maximizing d(P)
        # is equivalent to minimizing its residual at demand k.
        for k in range(1,1+sum(c)//2):
            R = min(partitions3,key=lambda Q:zero[Q]-k*(len(Q)-1))
            slack = zero[R]-k*(len(R)-1)
            expect = bool(ans & (((1<<(k+1))-1) << (stride*k)))
            opts = [Q for Q in partitions3 if zero[Q]-k*(len(Q)-1)==slack]
            total_opts += len(opts)
            tied_sizes += len({len(Q) for Q in opts})>1
            worst = max(k*(len(Q)-1)-value for (Q,_),value in single.items())
            for R in opts:
                excesses = []
                for h in range(1,len(R)+1):
                    for H in combinations(R,h):
                        B = sum(H)
                        merged = tuple(sorted([B]+[x for x in R if x not in H]))
                        excesses.append(k*(len(merged)-1)-single[merged,B])
                passed = max(excesses)<=0
                if expect != passed or max(excesses)!=worst:
                    raise AssertionError(("subsets",c,k,slack,R))
            active += passed and k<slack
            ties += passed and k==slack
    return {"terminals":3,"instances":len(dp),"moves":len(moves),"connected":attached,"leaf_free_triples":proper,
            "positive_instance_k_p_triples":hits,"strict_cap_cases":active,"ties":ties,
            "tied_sizes":tied_sizes,"total_optimizers":total_opts}


def projected_bounds(k,p,rows):
    """Eliminate second-only mass v from inequalities a*v+b*q<=c.
    Return real q endpoints as integer pairs. A negative flag is None."""
    low = [(1,-p,1),(0,0,1)]  # v >= (a*q+b)/d
    high = [(0,k-p,1),(1,0,1)]
    direct = []
    for (d0,d1,d2,d12),cost in rows.items():
        a,b = d2-d0,d12-d1
        if not (a<=1 and b<=1 and b>=a-1 and (b!=1 or a==1)):
            raise AssertionError("invalid two-helper increments")
        rhs = cost-(k-p)*d0-p*d1
        if a<b:
            low.append((b,-rhs,b-a))
        elif a>b:
            high.append((-b,rhs,a-b))
        else:
            direct.append((b,rhs))
    for f,g,h in low:
        for i,j,z in high:
            direct.append((f*z-i*h,j*h-g*z))
    L,D,H,E = 0,1,k,1
    for a,c in direct:
        if a>0 and c*E<a*H:
            H,E = c,a
        if a<0 and -c*D>-a*L:
            L,D = -c,-a
        if a==0 and c<0:
            return None
    if L*E>H*D:
        return None
    return L,D,H,E


def two_helpers():
    """Two terminals, two optional vertices and eleven resource labels.
    All subsets of the labels. Compare complete four-count profiles with
    a separate component test over every subinventory."""
    from itertools import product
    labels = [x for x in range(1,16) if x.bit_count()>=2]
    vertex_sets = [3,7,11,15]
    weights = [1,2,2,3]
    radix = 12
    dim = len(labels)
    steps = []
    orientations = 0
    # A marked slot of type i spends one additional unit of that count.
    for i,W in enumerate(vertex_sets):
        choices = [[edge for edge in labels if edge.bit_count()==2 and
                    (edge & W) == edge and edge & x == edge] for x in labels]
        for ix in combinations(range(dim),weights[i]):
            for edges in product(*(choices[j] for j in ix)):
                for root in (1,2,4,8):
                    if not root & W:
                        continue
                    reached,children = root,[]
                    for _ in edges:
                        for edge in edges:
                            if (reached & edge).bit_count()==1:
                                children.append(edge ^ (reached & edge))
                                reached |= edge
                    if reached!=W:
                        break
                    if len(children)!=weights[i] or sum(children)!=W-root:
                        raise AssertionError("root orientation")
                else:
                    orientations += W.bit_count()
                    steps.append((sum(1<<j for j in ix),radix**i))
                    break

    profiles = []
    for z in product(*(range(dim//w+1) for w in weights)):
        if sum(a*b for a,b in zip(z,weights))<=dim:
            profiles.append((z,sum(a*radix**j for j,a in enumerate(z))))
    def deficiency(W,F):
        blocks = [p for p in (1,2,4,8) if p & W]
        for j,L in enumerate(labels):
            if F>>j & 1:
                touched = [B for B in blocks if B&L]
                if touched:
                    blocks = [B for B in blocks if not B&L] + [sum(touched)]
        return len(blocks)-1
    test_index = {}
    coefficients = []
    constraints = []
    for F0 in range(1<<dim):
        need = tuple(deficiency(W,F0) for W in vertex_sets)
        coefficients.append(need)
        if need not in test_index:
            cuts = [0]*(dim+1)
            for z,index in profiles:
                required = sum(a*b for a,b in zip(z,need))
                cuts[required] |= 1<<index
            for j in range(1,dim+1):
                cuts[j] |= cuts[j-1]
            test_index[need]=cuts
        constraints.append(test_index[need])
    dp = []
    checks = count = intervals = 0
    projections = active = fractional = 0
    holes = []
    for state in range(1<<dim):
        ans = 1
        for tree,shift in steps:
            if tree & state == tree:
                ans |= dp[state^tree]<<shift
        dp.append(ans)
        count += ans.bit_count()-1
        F0 = state
        ok = constraints[0][state.bit_count()]
        tests = {}
        while True:
            ok &= constraints[F0][(state^F0).bit_count()]
            row = coefficients[F0]
            tests[row] = min(tests.get(row,dim),(state^F0).bit_count())
            checks += 1
            if not F0:
                break
            F0 = (F0-1)&state
        if ok!=ans:
            raise AssertionError(("two-helper rank test",state))
        by_count,xy = {},{}
        for profile,index in profiles:
            if ans>>index & 1:
                p,q = profile[1]+profile[3],profile[2]+profile[3]
                by_count.setdefault(sum(profile),set()).add(p)
                xy.setdefault((sum(profile),p),set()).add(q)
        for k in range(state.bit_count()+1):
            for p in range(k+1):
                bounds = projected_bounds(k,p,tests)
                actual = xy.get((k,p),set())
                projections += 1
                if bounds is None:
                    if actual:
                        raise AssertionError("lost projected point")
                    continue
                L,D,H,E = bounds
                active += 1
                fractional += int(L%D!=0 or H%E!=0)
                if H%E or actual!=set(range(-(-L//D),H//E+1)):
                    raise AssertionError(("two-helper rounding",state,k,p,bounds,actual))
        for k,uses in by_count.items():
            if k:
                intervals += 1
                if len(uses)!=max(uses)-min(uses)+1:
                    holes.append([state,k,sorted(uses)])
    if holes:
        raise AssertionError("missing first-helper count")
    return {"inventories":len(dp),"rank_tests":checks,"projected_tests":projections,
            "nonempty":active,"fractional_endpoints":fractional,"positive_profiles":count,
            "root_orientations":orientations,"projected_intervals_checked":intervals,
            "projection_gaps":len(holes), "first_gap":holes[:1]}



def closure(cost, offers, forced=None):
    """Select prerequisite nodes at given costs and take all enabled rewards.
    Edmonds-Karp. A structural arc costs more than any finite decision.
    """
    from collections import deque
    n = len(cost)
    start, end = n+len(offers), n+len(offers)+1
    cap = [dict() for _ in range(end+1)]
    inf = sum(cost) + sum(value for value, _ in offers) + 1

    def arc(u, v, amount):
        cap[u][v] = amount
        cap[v][u] = 0

    for i, amount in enumerate(cost):
        arc(i, end, amount)
    if forced is not None:
        arc(start, forced, inf)
    for i, (value, need) in enumerate(offers, n):
        arc(start, i, value)
        for j in need:
            arc(i, j, inf)
    while True:
        parent = {start: None}
        queue = deque([start])
        while queue and end not in parent:
            u = queue.popleft()
            for v, c in cap[u].items():
                if c and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if end not in parent:
            return {i for i in range(n) if i in parent}
        v, aug = end, inf
        while v != start:
            u = parent[v]
            aug = min(aug, cap[u][v])
            v = u
        v = end
        while v != start:
            u = parent[v]
            cap[u][v] -= aug
            cap[v][u] += aug
            v = u


class PortCuts:
    """Terminals 0..n-1 as bits. A resource is (support mask, helper bit, copies).
    Operations use the multiplicities directly, including large integers.
    """
    def __init__(self, n, edges):
        if type(n) is not int or n < 2:
            raise ValueError("use at least two terminals")
        self.n, self.edges, self.cuts = n, tuple(edges), 0
        for support, helper, copies in self.edges:
            if not (type(support) is int and 0 < support < (1 << n)
                    and helper in (0, 1) and type(copies) is int and copies >= 0):
                raise ValueError("invalid resource")
        self.total = sum(c for a, h, c in self.edges)
        self.Y = sum(c for a, h, c in self.edges if h)

    def gain(self, block, helper):
        return sum(c for a, h, c in self.edges if h == helper and a & block == a)

    def optimize(self, k, p=None):
        """Maximize sum g(B) for g=k+ordinary+(helper-p)_+.
        Omit the clipped term when p is None.
        """
        def score(block):
            bonus = 0 if p is None else max(0, self.gain(block, 1)-p)
            return k + self.gain(block, 0) + bonus
        blocks = [1]
        for j in range(1, self.n):
            costs = list(map(score, blocks))
            if p is not None:
                costs.append(p)
            rewards = []
            for support, helper, c in self.edges:
                if not c or support >> (j+1) or (helper and p is None):
                    continue
                need = [i for i, b in enumerate(blocks) if support & b]
                if helper:
                    need.append(len(blocks))
                rewards.append((c, need))
            group = closure(costs, rewards)
            self.cuts += 1
            new = (1 << j) + sum(b for i, b in enumerate(blocks) if i in group)
            blocks = [b for i, b in enumerate(blocks) if i not in group]+[new]
        return tuple(blocks), sum(map(score, blocks))

    def merged(self, blocks, k):
        """Return the largest ordinary violation and its slope in k."""
        d = k*(len(blocks)-1) + self.Y-self.total + sum(self.gain(b, 0) for b in blocks)
        offers = []
        for support, helper, c in self.edges:
            need = [i for i, block in enumerate(blocks) if support & block]
            if c and (helper or len(need)>1):
                offers.append((c, need))
        result = []
        for i in range(len(blocks)):
            A = closure([k]*len(blocks), offers, i)
            self.cuts += 1
            reward = sum(c for c, need in offers if A.issuperset(need))
            result.append((d+reward-self.Y-k*(len(A)-1),len(blocks)-len(A)))
        return max(result)

    def maximum(self):
        k, previous = self.total//(self.n-1), self.n
        while True:
            blocks, _ = self.optimize(k)
            gap, slope = self.merged(blocks,k)
            if gap <= 0:
                return k
            if not 0 < slope < previous:
                raise AssertionError("ordinary slope failed to drop")
            previous = slope
            k -= (gap+slope-1)//slope

    def violation(self, k, p):
        blocks, score = self.optimize(k,p)
        s = sum(self.gain(b, 1)>p for b in blocks)
        return score+p-(k+self.total), s-1

    def interval(self, k):
        self.jumps = []
        if type(k) is not int or k < 0:
            raise ValueError("invalid demand")
        _, base = self.optimize(k)
        top = min(k, k+self.total-base)
        if top < 0 or self.violation(k,top)[0] > 0:
            return None
        p, previous = 0, self.n
        while p < top:
            gap, penalty = self.violation(k,p)
            if gap <= 0:
                return (p,top)
            if not 0 < penalty < previous:
                raise AssertionError("marked slope failed to drop")
            self.jumps.append((p,penalty))
            previous = penalty
            p += (gap+penalty-1)//penalty
        if p != top:
            raise AssertionError("endpoint overrun")
        return (p,top)


def flow_checks():
    """Compare min cuts with all partitions, including every tied optimizer."""
    from random import Random
    rng = Random(1977)
    inventories = demands = marks = tied = mixed = cuts = largest = 0
    max_jumps = failures = 0
    for n in range(2, 8):
        terms = [tuple(sum(1 << i for i in range(n) if part[i]==j)
                       for j in range(max(part)+1)) for part in partitions(n)]
        all_edges = [(t,h) for t in range(1,1<<n) for h in (0,1)
                     if h or t.bit_count() >= 2]
        for case in range(52):
            scale = (1<<128)+7 if case%10==0 else 1
            es = rng.sample(all_edges, rng.randrange(1,min(26,len(all_edges))+1))
            obj = PortCuts(n,[(a,h,scale*rng.randint(1,5)) for a,h in es])
            data = [(R,len(R)-1,
                     obj.total-sum(obj.gain(b,0) for b in R),
                     sorted((obj.gain(b,1) for b in R), reverse=True)) for R in terms]
            limit = min((z-y[0])//a for R,a,z,y in data if a)
            inventories += 1
            if obj.maximum()!=limit or obj.cuts > n*(2*n-1):
                raise AssertionError("maximum or cut bound")
            for k in sorted({0,1,limit//2,limit,limit+1}):
                demands += 1
                before = obj.cuts
                interval = obj.interval(k)
                J = len(obj.jumps)
                max_jumps = max(max_jumps,J)
                failures += J
                if J and ((J+2)**2//4>obj.Y or J>n-1):
                    raise AssertionError("magnitude bound")
                if any((gap+1)*(pen+1)>obj.Y for gap,pen in obj.jumps):
                    raise AssertionError("marked blocks consume excessive inventory")
                if obj.cuts-before > (n+2)*(n-1):
                    raise AssertionError("interval cut bound")
                ordinary = max(k*a+y[0]-z for R,a,z,y in data)
                top0 = min(z-k*a for R,a,z,y in data)
                top = min(k,top0)
                low = 0
                for R,a,z,y in data:
                    extra = k*a-z+y[0]
                    for j,weight in enumerate(y[1:], 1):
                        extra += weight
                        low = max(low,(extra+j-1)//j)
                if interval != ((low,top) if k <= limit else None):
                    raise AssertionError(("interval endpoints",obj.edges,k,interval,low,top))
                optimizers = [R for R,a,z,y in data if z-k*a==top0]
                mixed += len(set(map(len,optimizers)))>1
                tied += len(optimizers)>1
                for R in optimizers:
                    if obj.merged(R,k)[0]!=ordinary:
                        raise AssertionError("tied optimizer")
                for p in sorted({0,k,k//2,k//3,max(0,top),min(k,low)}):
                    marks += 1
                    checked = max(k*a-z+p+sum(max(0,t-p) for t in y) for R,a,z,y in data)
                    if checked != obj.violation(k,p)[0]:
                        raise AssertionError("clipped objective")
            cuts += obj.cuts
            largest = max(largest,obj.total.bit_length())
    return {"inventories":inventories,"demands":demands,"prescribed":marks,
            "failed_steps":failures,"max_jumps":max_jumps,"ties":tied,"different_sizes":mixed,"cuts":cuts,"max_total_bits":largest}


def two_scores(n, labels):
    """Terms of the two-helper ordinary tests, compiled as resource masks.
    Port sets and terminal blocks are bit vectors on n+2 vertices."""
    T = (1<<n)-1
    rows = []
    for part in partitions(n):
        blocks = [sum(1<<j for j in range(n) if part[j]==i) for i in range(1+max(part))]
        def mask(test):
            return sum(1<<i for i,t in enumerate(labels) if test(t))
        def internal(B):
            return mask(lambda t:t&B==t)
        unmarked = sum(map(internal,blocks))
        first = [internal(B|(1<<n)) ^ internal(B) for B in blocks]
        second = [internal(B|(2<<n)) ^ internal(B) for B in blocks]
        # Independently distribute the optional vertices among the blocks.
        tests=[]
        for i in range(len(blocks)):
            for j in range(len(blocks)):
                inside = sum(internal(B | ((v==i)<<n) | ((v==j)<<(n+1)))
                             for v,B in enumerate(blocks))
                tests.append(((1<<len(labels))-1)^inside)
        rows.append((len(blocks)-1,unmarked,first,second,tests))
    return rows


def two_witness(n,labels,rows,weights,evals):
    c = sum(w for w,x in zip(weights,labels) if x==3<<n)
    data = [(r,evals[x],max(evals[u] for u in a),max(evals[u] for u in b),
             min(evals[u] for u in checks)) for r,x,a,b,checks in rows]
    top = min(cost//r for r,x,a,b,cost in data if r)
    for k in range(top+1):
        m = max(x+k*r for r,x,a,b,cost in data)
        D = sum(weights)-c-m
        A = max(x+k*r+a for r,x,a,b,cost in data)-m
        B = max(x+k*r+b for r,x,a,b,cost in data)-m
        if not (0<=A<=D and 0<=B<=D and A+B<=D+c):
            raise AssertionError("incompatible merger optima")
        w = min(k,D)
        q = min(k,B)
        p = max(min(k,A),w-q)
        result = (k-w,w-q,w-p,p+q-w)
        if min(result)<0 or sum(result)!=k:
            raise AssertionError("counts")
        yield k,result


def two_direct(n,labels):
    """Assign actual resources to Prüfer trees independently of the formula."""
    from itertools import product
    rows = two_scores(n,labels)
    slots = len(labels)//(n-1)+1
    moves = set()
    for type_id in range(4):
        vertices = [1<<i for i in range(n)] + [(1<<(n+j)) for j in range(2) if type_id>>j&1]
        for tree in trees(len(vertices)):
            used = {0}
            for i,j in tree:
                need = vertices[i]|vertices[j]
                choices = [1<<k for k,L in enumerate(labels) if L&need==need]
                used = {a|b for a in used for b in choices if a&b==0}
                if not used:
                    break
            moves.update((s,slots**type_id) for s in used)
    by_size = {}
    for typ in product(range(slots),repeat=4):
        if sum(typ)<=slots-1:
            value = sum(t*slots**i for i,t in enumerate(typ))
            by_size.setdefault(sum(typ),0)
            by_size[sum(typ)] |= 1<<value
    cases = positive = 0
    dp = []
    for state in range(1<<len(labels)):
        att = 1
        for need,shift in moves:
            if state&need==need:
                att |= dp[state^need]<<shift
        dp.append(att)
        weights = [state>>j&1 for j in range(len(labels))]
        class Bits:
            def __getitem__(self,key):
                return (state&key).bit_count()
        for k,m in two_witness(n,labels,rows,weights,Bits()):
            if not (att>>sum(v*slots**i for i,v in enumerate(m)))&1:
                raise AssertionError(("unattainable witness",n,state,k,m))
            cases += int(k>0)
        if any(att&by_size[j] for j in range(k+1,slots)):
            raise AssertionError("missed tree packing")
        positive += k>0
    return dict(terminals=n,labels=labels,trees=len(moves),inventories=len(dp),
                connected=positive,positive_demands=cases)


def two_multiple():
    """Compare the predicted integer witness with every component
    inequality on randomized inventories, including large multiplicities."""
    from random import Random
    rng = Random(2471)
    count = tests = large = 0
    for n in range(2,7):
        options = [v for v in range(1,1<<(n+2)) if v.bit_count()>=2 and v!=3<<n]
        for j in range(10):
            labels = rng.sample(options,min(10,len(options)))+[3<<n]
            rows = two_scores(n,labels)
            weights = [rng.randrange(1,6) for x in labels]
            weights[-1] = j%5
            values = [0]
            for t in weights:
                values += [v+t for v in values]
            def deficit(mask,typ):
                parts = [1<<i for i in range(n+2) if i<n or (typ<<n)>>i&1]
                for i,edge in enumerate(labels):
                    if mask>>i&1:
                        meet = [b for b in parts if b&edge]
                        if meet:
                            parts = [b for b in parts if not b&edge]+[sum(meet)]
                return len(parts)-1
            equations = [([deficit(mask,t) for t in range(4)],sum(weights)-values[mask])
                         for mask in range(1<<len(labels))]
            for k,profile in two_witness(n,labels,rows,weights,values):
                count += 1
                for coeff,cost in equations:
                    tests += 1
                    if sum(a*b for a,b in zip(coeff,profile))>cost:
                        raise AssertionError("violated component row")
            scale = (1<<127)+1
            if k>0:
                big = [w*scale for w in weights]
                for d in (k*scale-1,k*scale):
                    p = [(r,values[x]*scale,max(values[u] for u in a)*scale,
                          max(values[u] for u in b)*scale) for r,x,a,b,_ in rows]
                    m = max(x+d*r for r,x,a,b in p)
                    D = sum(big)-big[-1]-m
                    A = max(x+d*r+a for r,x,a,b in p)-m
                    B = max(x+d*r+b for r,x,a,b in p)-m
                    w = min(d,D)
                    q = min(d,B)
                    f = max(min(d,A),w-q)
                    counts = (d-w,w-q,w-f,f+q-w)
                    if min(counts)<0 or sum(counts)!=d or any(
                            sum(a*b for a,b in zip(coeff,counts))>cost*scale
                            for coeff,cost in equations):
                        raise AssertionError("large multiplicity")
                    large += 1
    return {"inventories":50,"profiles":count,"constraint_tests":tests,"large":large}


def two_all():
    simple = [x for x in range(1,64) if x.bit_count()==2]
    all_four = [x for x in range(1,16) if x.bit_count()>=2]
    # All triple resources and all five four-vertex resources, plus
    # the pure two-helper pair.
    mixed = [x for x in range(1,32) if x.bit_count() in (3,4) or x==24]
    return {"direct":[two_direct(2,all_four),two_direct(3,mixed),two_direct(4,simple)],
            "multiple":two_multiple()}


def run():
    return {"exhaustive":[check(3,(2,3,4)),check(4,(3,5))],"repeated":repeated(),
            "two_helpers":two_helpers(),"two_full":two_all(),"mincuts":flow_checks()}


if __name__ == "__main__":
    print(run())
