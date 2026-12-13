"""Independent finite tests for the two-recipient reliability theorem.

The integer tables are probabilities for classical fluctuation events.
They are not finite-block LOCC optima. No external dependencies.
"""
from fractions import Fraction
from itertools import product
from math import comb


def check(ok, claim):
    if not ok:
        raise AssertionError(claim)


def minima(n):
    """Integer masses of min(N_A,N_B) in n uniform three-letter draws."""
    bins = []
    tail, choose, diag = 1<<n, 1, 1
    for r in range(n//2+1):
        # choose=C(n,r); diag=C(n-r,r); tail=sum_{t>=r} C(n-r,t)
        count = choose*(2*tail-diag)
        check(count>0,"support")
        bins.append(count)
        if r==n//2:
            break
        a, rem = divmod((2*n-3*r)*diag,n-r)
        check(not rem and (tail-a)%2==0,"Pascal tail")
        tail = (tail-a)//2
        choose, rem = divmod(choose*(n-r),r+1)
        check(not rem,"choose")
        diag, rem = divmod(diag*(n-2*r)*(n-2*r-1),(n-r)*(r+1))
        check(not rem,"diagonal")
    check(sum(bins)==3**n,"normalization")
    return bins


def compare_small():
    for n in range(10):
        counted = [0]*(1+n//2)
        for word in product(range(3),repeat=n):
            counted[min(word.count(0),word.count(1))]+=1
        check(minima(n)==counted,"brute words")
    for n in range(1,43):
        for r,v in enumerate(minima(n)):
            closed = comb(n,r)*(2*sum(comb(n-r,j) for j in range(r,n-r+1))-comb(n-r,r))
            check(v==closed,"direct trinomial count")


def thresholds(n):
    p = minima(n)
    total = sum(p)
    right = [0]*(len(p)+1)
    for i in reversed(range(len(p))):
        right[i] = right[i+1]+p[i]
    one = right[(n+2)//3]
    crossing = (2*n+2)//3
    two = sum(c*right[min(len(p),max(0,crossing-i))] for i,c in enumerate(p))
    return Fraction(one,total),Fraction(two,total*total)


def decimal(x,digits=9):
    scale=10**digits
    return "0."+str(round(scale*x)).zfill(digits)


def sign_moment():
    """Exhaust all +/-1 coefficients on the ten pairs of five signs."""
    from itertools import combinations
    d = 5
    edges = list(combinations(range(d),2))
    patterns = [[z[i]*z[j] for i,j in edges] for z in product((-1,1),repeat=d)]
    n = len(patterns)
    least = n
    largest = Fraction()
    count = 0
    for rest in product((-1,1),repeat=len(edges)-1):
        a = (1,)+rest
        y = [sum(x*v for x,v in zip(row,a)) for row in patterns]
        v = sum(t*t for t in y)
        k = sum(t**4 for t in y)
        check(sum(y)==0 and v==n*len(edges),"quadratic signs")
        check(k*n<=15*v*v,"fourth moment")
        largest = max(largest,Fraction(k*n,v*v))
        for sign in (-1,1):
            good = sum(sign*x>0 for x in y)
            check(good*60>=n,"one-sided depth")
            least=min(least,good)
            count+=1
    return dict(forms=count,minimum_positive=str(Fraction(least,n)),maximum_ratio=str(largest))


def run():
    compare_small()
    rows=[]
    for n in (3,30,300,3000,24000):
        x,y=thresholds(n)
        rows.append([n,decimal(x),decimal(y)])
    return {"fluctuations":rows,"signs":sign_moment()}


if __name__=="__main__":
    print(run())
