"""Audit physical port spaces in the crossed stabilizer argument over GF(2).

Run python -m tools.test_crossed_ports. This builds the port spaces from
the actual constructed Pauli arrays, rather than assuming cut equalities.
Checks specific instances, not all Lagrangians or the upper bound in general.
"""
from itertools import product
from random import Random
from diagnostics.advantage import (bits, bxor, crossed_protocol, plus_form,
                                  require, simple_form, wedges)

PORTS = ((0,5),(0,6),(1,6),(1,4),(2,3),(2,5))
W, L = (3,4), (0,5,3)


def linear(rows, x):
    return bxor(rows[i] for i in bits(x))


def reduce_rows(seq):
    """Independent generators and a basis for relations among input rows."""
    pivots = {}
    kernel = []
    for i,x in enumerate(seq):
        code = 1<<i
        while x:
            t = x.bit_length()
            if t not in pivots:
                pivots[t] = x,code
                break
            v,c = pivots[t]
            x ^= v
            code ^= c
        if not x:
            kernel.append(code)
    return [v for v,c in pivots.values()],kernel


def span(seq):
    return reduce_rows(seq)[0]


def rank(seq):
    return len(span(seq))


def ker(rows):
    return reduce_rows(rows)[1]


def canonical(rows):
    r = sorted(span(rows),reverse=True)
    for i in reversed(range(len(r))):
        for j in range(i):
            if (r[j]>>(r[i].bit_length()-1))&1:
                r[j] ^= r[i]
    return tuple(r)


def intersect(a,b):
    return span(linear(a,i&((1<<len(a))-1)) for i in ker(a+b))


def swap(v):
    mask = ((1<<(2*((v.bit_length()+1)//2)))-1)//3
    return ((v&mask)<<1) | ((v>>1)&mask)


def perp(rows,domain):
    # Right orthogonal in a sum of complete two-coordinate ports.
    units = [1<<i for i in bits(domain)]
    return [linear(units,c) for c in ker([sum(((swap(u)&v).bit_count()%2)<<j
                       for j,v in enumerate(rows)) for u in units])]


def gram(rows,mask):
    return [sum(((swap(v & mask)&t).bit_count()%2)<<j
                for j,t in enumerate(rows)) for v in rows]


def physical(b,w,drop=0):
    original,network = crossed_protocol(b,w)
    k = original-drop
    # Shorten a protocol after a simultaneous change of logical basis.
    # This leaves room for nonunique Lagrangian completions.
    rng = Random(839917)
    changes = [rng.sample(range(original),2) for _ in range(6*original if drop else 0)]
    def restrict(x):
        for i,j in changes:
            x ^= ((x>>i)&1)<<j
            for r in (original,2*original):
                x ^= ((x>>(r+j))&1)<<(r+i)
        return sum(((x>>(t*original)) & ((1<<k)-1))<<(t*k) for t in (0,1,2))
    basis = (1<<k)-1
    terminal = [[0]*(3*k) for _ in range(3)]
    labels = []
    masks = []
    forms = []
    # Take a fresh minimal factorization of each outer commutator.
    for edge in PORTS:
        M = (0,)*(3*k)
        for x,z in network[edge][1]:
            M = plus_form(M,simple_form(restrict(x),restrict(z),3*k))
        forms.append(M)
        terminal[edge[0]] = plus_form(terminal[edge[0]],M)
        pairs = wedges(M)
        masks.append(((1<<(2*len(pairs)))-1)<<len(labels))
        for x,z in pairs:
            labels.extend((x,z))
    for t,M in enumerate(terminal):
        wanted = (0,)*(3*k)
        for i in bits(basis):
            wanted = plus_form(wanted,simple_form(1<<i,bxor(1<<(k+h*k+i) for h in (0,1) if h!=t),3*k))
        require(tuple(M)==wanted,'logical form')
    K = [sum(((v>>i)&1)<<j for j,v in enumerate(labels)) for i in range(3*k)]
    require(rank(K)==3*k,"injective logical assignment")
    for mask,form in zip(masks,forms):
        require(tuple(gram(K,mask))==form,"physical commutator")
        require(rank(v&mask for v in K)==mask.bit_count(),"surjection")
    return k,masks,K


def lagrangians(K,mask,k,rng,samples):
    U = span(r&mask for r in K)
    perpU = perp(U,mask)
    rad = intersect(U,perpU)
    d = mask.bit_count()//2-k
    require(len(rad)+len(perpU)==2*d,"terminal slack")
    if len(perpU)<=2:
        # In a two-dimensional symplectic quotient over GF(2) there are
        # three lines. At dimension zero there is no choice.
        if len(rad)==d:
            return [rad]
        return [list(z) for z in [(perpU[0],),(perpU[1],),(perpU[0]^perpU[1],)]]
    results = {}
    for trial in range(samples):
        N = list(rad)
        while len(N)<d:
            choices = intersect(perpU,perp(N,mask))
            while True:
                v = linear(choices,rng.randrange(1<<len(choices)))
                if rank(N+[v])>len(N):
                    N.append(v)
                    break
        results[canonical(N)] = N
    return list(results.values())


def inspect(b,w,k,masks,K,ns):
    def mask(I):
        return sum(masks[i] for i in I)
    allmask = sum(masks)
    N = sum(ns,[])
    H = K+N
    d = len(N)
    require(rank(H)==len(H) and len(H)*2==allmask.bit_count(),"full dimension")
    require(not any(gram(H,allmask)),"isotropic")
    # H-coordinate functions use K first, followed by N_A,N_B,N_C.
    def supported(M):
        return ker([x&~M for x in H])
    hw,hl,hr = supported(mask(W)),supported(mask(L)),supported(allmask^mask(L))
    hW,hL = len(hw),len(hl)
    e = rank(u>>(len(K)+len(ns[0])) for u in hw)
    j = rank(u>>len(K) for u in hl+hr)
    p = [m.bit_count()//2 for m in masks]
    for I,cap in ((W,2*b),(L,b+w)):
        m = mask(I)
        rad = ker(gram(H,m))
        inside,outside = supported(m),supported(allmask^m)
        require(canonical(rad)==canonical(inside+outside),"partial radical")
        r = rank(gram(H,m))
        r0 = rank(gram(K,m))
        require(r==m.bit_count()-2*len(inside),"partial rank")
        require(r0<=2*cap and r-r0<=2*(d-rank(u>>len(K) for u in rad)),"rank loss")
    V = []
    for t,(first,second) in enumerate(((0,1),(2,3),(4,5))):
        Z = 2*k if t==0 else k
        M = masks[first]|masks[second]
        F = [row&M for row in K[Z:Z+k]]+ns[t]
        require(not any(gram(F,M)) and rank(F)*2==M.bit_count(),"Lagrangian F")
        for i in (first,second):
            checks = ker([g&~masks[i] for g in F])
            logical = [u&((1<<k)-1) for u in checks]
            require(rank(logical)==len(checks),"unique lift")
            V.append(logical)
    a = [len(v) for v in V]
    for i in (0,2,4):
        require(a[i]-p[i]==a[i+1]-p[i+1],"opposite-port balance")
    common = intersect(V[3],V[4])
    require(len(common)==hW,"two-port kernel")
    cB,cC = [len(intersect(common,V[i])) for i in (2,5)]
    dl,dr = (rank(g for i in I for g in V[i]) for I in (L,(1,2,4)))
    q = [2*b-pi for pi in p]
    delta = 4*b-k
    checks = [
        q[2],e,hW-(2*b-2*delta+q[2]+e),hL-(5*b-w-3*delta+j),
        e+j-cB-cC,dl-(a[5]+hW-cC),dr-(a[2]+hW-cB),
        k-dr+a[0]+a[5]+a[3]-dl-hL,q[2]-a[3]+a[2],2*b-a[0]]
    require(min(checks)>=0 and 6*k<=21*b+w,"Crossing.obstruction")
    if 6*k==21*b+w:
        require(not any(checks) and q[5]==0,"saturation")
    return (hW,hL,e,j,cB,cC,tuple(a),tuple(q))


def sweep(b,w,drop=0,samples=6):
    k,masks,K = physical(b,w,drop)
    rng = Random(749321)
    families = [lagrangians(K,masks[i]|masks[i+1],k,rng,samples) for i in (0,2,4)]
    triples = list(product(*families))
    if len(triples)>27:
        triples = rng.sample(triples,min(len(triples),samples*2))
    results = {inspect(b,w,k,masks,K,ns) for ns in triples}
    return k,len(triples),sorted(results)


if __name__=="__main__":
    for b,w in ((1,3),(5,8),(6,12),(8,16),(8,18),(9,15),(10,18),(10,24)):
        k,n,results = sweep(b,w)
        print((b,w,k),"extensions",n,"patterns",len(results),results[:1])
    for jump in (1,2,3):
        k,n,results = sweep(6,12,jump)
        print((6,12,k),"shortened, extensions",n,"patterns",len(results))
