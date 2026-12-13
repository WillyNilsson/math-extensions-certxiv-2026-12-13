"""Independent numerical checks of the four fixed-information constructions.

Units are nats. The dimension is represented by its logarithm for the
asymptotic table. An orthogonal projector check reconstructs the quantum
operators separately in small dimensions. Neither replaces a proof.
"""
from cmath import exp as phase
from decimal import Decimal as D, localcontext
from math import exp, fsum, log, pi, sqrt
from random import Random


def require(condition):
    if not condition:
        raise AssertionError("dispersion cross-check")


def root():
    lo, hi = D(3)/4, D(4)/5
    for _ in range(185):
        r = (lo+hi)/2
        if 2*r+(1-r).ln() > 0:
            lo = r
        else:
            hi = r
    return (lo+hi)/2


def stats(pairs):
    require(all(p>0 and t>0 for p,t in pairs))
    require(abs(sum(p for p,_ in pairs)-1) < D('1e-49'))
    z = [(p,t.ln()) for p,t in pairs]
    return sum(p*v for p,v in z),sum(p*v*v for p,v in z)


def design(model, n, alpha, p):
    """Return masses and likelihood ratios. The total dimension is n+1."""
    if model == 'joint':
        r = p/alpha
        return [(p,n*alpha*alpha/p),
                (2*(r-p),(1-alpha)/(1-r)),(1-2*r+p,(1-2*r+p)/(1-r)**2)]
    if model == 'pure':
        return [(p,n/p),(1-p,1/(1-p))]
    if model != 'mixed':
        raise ValueError(model)
    s = p/alpha
    u = (s-p)/n
    w = 1-(s-p)
    delta = p/(w-u)
    return [(delta*w,w*n/s),((1-delta)*w,w/(1-s)),
            ((n-delta)*u,1-alpha),(delta*u,u/(1-s))]


def fixed(model, m, c, r):
    d = D(2)**m
    n = d-1
    if model == 'classical':
        info,second = stats([(r,n*r),(1-r,n*(1-r)/(n-1))])
        require(info>=c)
        return c*second/info, c/info
    lo, hi = D(0),min(D('0.5'),2*c/d.ln())
    require(stats(design(model,n,r,hi))[0] >= c)
    for _ in range(182):
        p = (lo+hi)/2
        i,j = stats(design(model,n,r,p))
        if i < c:
            lo = p
        else:
            hi = p
    require(abs(i-c) < D('1e-47'))
    return j,p


def asymptotic_table():
    with localcontext() as ctx:
        ctx.prec = 63
        c = D(1)
        alpha = root()
        kappa = alpha.ln() + 2*(1-alpha)
        models = {'classical': kappa, 'pure': -c, 'mixed': kappa-1, 'joint': 2*kappa-1}
        rows = []
        for m in (8,16,32,64,256,1024,4096,16384):
            row = {'m':m}
            ld = D(m)*D(2).ln()
            for model, target in models.items():
                second, p = fixed(model,m,c,alpha)
                require(second>c*c and 0<p<1)
                shift = ld if model == 'classical' else ld + ld.ln() - c.ln()
                residual = second/c - shift
                row[model] = format(residual,'.6f')
                if m >= 4096:
                    require(abs(residual-target) < D('0.005'))
            rows.append(row)
        return {'critical':format(alpha,'.15f'),'kappa':format(kappa,'.15f'),
                'capacity_nats':1,'centered_second_moments':rows,
                'predictions':{k:format(v,'.6f') for k,v in models.items()}}

def projected_operators():
    # A Fourier simplex realizes the prescribed average. Direct matrix
    # products verify the first two quantum moments without using the
    # four-atom classical representation in the moment calculation.
    cases = 0
    for d in (4,7,13,22):
        n = d-1
        for frac in (0.25,0.65,0.9):
            for mass in (0.01,0.08):
                s = mass/frac
                u = (s-mass)/n
                w = 1-s+mass
                delta = mass/(w-u)
                q = [1-s]+[s/n]*n
                avg = [[0j]*d for _ in range(d)]
                checks = []
                for x in range(d):
                    psi = [sqrt(1-delta)] + [sqrt(delta/n)*phase(2j*pi*x*i/d) for i in range(1,d)]
                    proj = [[v*z.conjugate() for z in psi] for v in psi]
                    rho = [[(i==j)*u + (w-u)*proj[i][j] for j in range(d)] for i in range(d)]
                    diff = [[(log(u)-log(q[i]))*(i==j)+log(w/u)*proj[i][j]
                             for j in range(d)] for i in range(d)]
                    for i in range(d):
                        for j in range(d):
                            avg[i][j] += rho[i][j]/d
                    first = sum(rho[i][j]*diff[j][i] for i in range(d) for j in range(d))
                    second = sum(rho[i][j]*diff[j][k]*diff[k][i]
                                 for i in range(d) for j in range(d) for k in range(d))
                    checks.append((first,second))
                require(max(abs(avg[i][j]-(i==j)*q[i]) for i in range(d) for j in range(d)) < 1e-12)
                with localcontext() as ctx:
                    ctx.prec = 63
                    i0,j0 = stats(design('mixed',D(n),D(str(frac)),D(str(mass))))
                for first,second in checks:
                    require(abs(first-float(i0))<1e-11 and abs(second-float(j0))<1e-11)
                    cases += 1
    return cases


def tests_of_bounds():
    rng = Random(6072026)
    count = 0
    tilted = 0
    a = 0.796812130020020
    correction = log(a) + 2*(1-a)
    for d in (3,7,19,53,211,509,2003,8191,16001):
        L = log(d)
        # Uniform input, with each row a cyclic shift. Only one row
        # needs to be evaluated. Include highly nonuniform rows.
        for j in range(25):
            shape = [0 if rng.random()<0.12 else exp(-rng.random()*(j+1)) for _ in range(d)]
            shape[0] += 0.2
            total = fsum(shape)
            law = [v/total for v in shape]
            c = fsum(x*log(d*x) for x in law if x)
            second = fsum(x*log(d*x)**2 for x in law if x)
            require(second <= (2+log(1+d))*c + 1e-10)
            masses = [((x*log(d*x) if x else 0)-x+1/d) for x in law]
            require(abs(fsum(masses)-c)<1e-11)
            require(fsum(k*d*x for k,x in zip(masses,law)) <= d*c+1e-10)
            tilted += 1
            if L+correction-1 >= 6:
                k = L+correction-3
                slack = 4/k+log(k/(k-1))
                require(second <= c*(L+correction+exp(slack)-1)+1e-10)
                count += 1
    return {"tilted_moment":tilted,"finite_high_information_bound":count}


def spread():
    # Realize the two optimal input distributions by explicit stochastic
    # matrices on the same pair of alphabets.
    c = log(2)
    a = 0.796812130020020
    cases = 0
    for n in (6,8,16,30,64):
        divergence = a*log(n*a)+(1-a)*log(n*(1-a)/(n-1))
        s = c/divergence
        require(0<s<1)
        q = [s/n]*n+[(1-s)/2]*2
        high = [[s*(a if x==y else (1-a)/(n-1)) for y in range(n)] + [(1-s)/2]*2
                for x in range(n)]
        low = [[2*v if y%2==x else 0 for y,v in enumerate(q)] for x in range(2)]
        values = []
        for matrix in (high,low):
            require(all(abs(fsum(column)/len(matrix)-q[j])<1e-12
                        for j,column in enumerate(zip(*matrix))))
            for row in matrix:
                require(abs(fsum(row)-1)<1e-12)
                require(abs(fsum(t*log(t/y) for t,y in zip(row,q) if t)-c)<1e-11)
            values.append(fsum(t*(log(t/y)-c)**2 for t,y in zip(matrix[0],q) if t))
        require(values[0]>0 and values[1]<1e-20)
        cases += 1
    return cases


def stress():
    """Analytic compression by symmetry permits tests at very large d.
    All numbers in this check are diagnostics, including the grid search."""
    r = 0.796812130020020
    corr = log(r)+2*(1-r)
    checked = 0
    close = []
    for m in (11,14,20,40,100,500):
        d = 2**m
        for n in (d-1,d):  # d outputs or d inputs
            for offset in (-.06,-.01,0,.01,.06):
                a = r+offset
                L = log(d)
                D0 = a*log(n*a)+(1-a)*log((1-a)*n/(n-1))
                J0 = a*log(n*a)**2+(1-a)*log((1-a)*n/(n-1))**2
                k = L+corr-3
                limit = L+corr-1+k/(k-1)*exp(4/k)
                for c in (1e-6,.1,1.,.5*L,r*L):
                    # Adjust the signal if the chosen capacity exceeds its mean.
                    alpha = max(a,c/log(n)+log(2)/log(n)) if c>D0 else a
                    if alpha>=1:
                        continue
                    D = alpha*log(n*alpha)+(1-alpha)*log((1-alpha)*n/(n-1))
                    J = alpha*log(n*alpha)**2+(1-alpha)*log((1-alpha)*n/(n-1))**2
                    s = c/D
                    require(0<s<=1+1e-13 and abs(s*D-c)<1e-10)
                    require(s*J<=limit*c+1e-10)
                    checked += 1
                if n==d-1 and offset==0:
                    close.append(format(L*(J0/D0-L-corr),'.7f'))
    require(abs(float(close[-1])-4*(1-r))<.003)
    return {"high_signal_cases":checked,"scaled_correction":close,
            "limit":format(4*(1-r),'.7f')}


def asymmetric():
    """Test the net-moment identity and both entropy charges. Append a
    two-row asymmetric channel, splitting labels into two likelihood classes
    (right signal and wrong signal) to avoid materializing large matrices."""
    r = .796812130020020
    corr = log(r)+2*(1-r)
    count = 0
    def phi(t):
        return t*log(t)-t+1 if t else 1.
    for m in (28,50,100):
        n = 2**m
        L = log(2*n)
        lam = L+corr-1
        k = lam-6
        for alpha in (.3,r,.95):
            for signal in (.22,.8,1.):
                for a in (.05,.3,.85):
                    t = (1-a)**((1-a)/a)
                    w = t/(1+a*t)
                    P = [1-w,w]
                    Q = [1-w*a,w*a]
                    W = [[1.,0.],[1-a,a]]
                    C = log(1+a*t)+signal*(alpha*log(n*alpha)+(1-alpha)*log(n*(1-alpha)/(n-1)))
                    require(lam >= 18)
                    row_moments, retained, losses = [0.,0.],[0.,0.],[0.,0.]
                    net = charged = J = 0.
                    for y in range(2):
                        for flag in (0,1):
                            q = Q[y]*(signal if flag else 1-signal)
                            if q==0:
                                continue
                            options = ([(1/n,n*alpha),(1-1/n,(1-alpha)*n/(n-1))]
                                       if flag else [(1.,1.)])
                            cells = [(x,mass,t0*W[x][y]/Q[y]) for x in range(2)
                                     for mass,t0 in options]
                            z = fsum(P[x]*mass*t1 for x,mass,t1 in cells if t1<exp(k))
                            z = min(z,1.)
                            b = 1-z
                            h = -z*log(z)/b if 0<z<1 else (1. if z==1 else 0.)
                            A = z*log(z)**2/b**2 if 0<z<1 else (1. if z==1 else 0.)
                            for x,mass,value in cells:
                                prob = q*mass*value
                                ell = log(value) if value else 0.
                                row_moments[x] += prob*ell
                                J += P[x]*prob*ell**2
                                high = ell>=k
                                low = 0. if high else value
                                if z:
                                    tangent = z*log(z)*(log(z)-lam)+(low-z)*(
                                        log(z)**2+(2-lam)*log(z)-lam)
                                    atom = low*ell*(ell-lam)
                                    losses[x] += q*mass*(tangent-atom)
                                if high:
                                    require(b>0)
                                    mu = prob*(ell-h)
                                    retained[x] += mu
                                    net += P[x]*(mu*(ell-lam+h)+prob*A)
                                    charged += P[x]*mu*(ell-L-log(b))
                    loss = fsum(px*d for px,d in zip(P,losses))
                    charge = fsum(px*C*phi(rx/C) for px,rx in zip(P,retained))
                    require(abs(J-lam*C-net+loss)<1e-8)
                    require(charged<=charge+1e-8)
                    for x in range(2):
                        require(abs(row_moments[x]-C)<1e-9)
                        require(C*phi(retained[x]/C)<=losses[x]/2+9*C/(k-1)**2+1e-8)
                    count += 1
    return count


def moving_capacity():
    """Refined row charge under dilution and both branches of the transition."""
    rows = []
    with localcontext() as ctx:
        ctx.prec = 63
        r = root()
        one = D(1)
        for m in (64,256,1024,4096):
            n = D(2)**m
            L = n.ln()
            for theta in (D('0.2'),r,D('0.82'),D('0.93')):
                a = max(r,theta)
                h = -(one-a)*(one-a).ln()/a
                f = a.ln()+h
                slope = (2*a+(one-a).ln())/a**2
                H = -a*a.ln()-(one-a)*(one-a).ln()
                target = (one-a)*(one-a).ln()**2/a**2 + H*slope
                if theta<=r:
                    signal = r+1/L
                    size = n-1
                else:
                    lo,hi = theta,one
                    for _ in range(144):
                        z = (lo+hi)/2
                        mean,_ = stats([(z,n*z),(one-z,n*(one-z)/(n-1))])
                        if mean<theta*L:
                            lo=z
                        else:
                            hi=z
                    signal = hi
                    size = n
                mean,second = stats([(signal,size*signal),(one-signal,size*(one-signal)/(size-1))])
                require(mean>=theta*L)
                scaled = L*(second/mean-L-f)
                rows.append([m,format(theta,'.6f'),format(scaled,'.6f'),format(target,'.6f')])
                if m==4096:
                    require(abs(scaled-target)<D('0.008'))
        for small in (D('1e-22'),D('1e-9'),D('0.05')):
            lam = L+r.ln()+2*(1-r)-1
            k = lam-6
            N=n-1
            mean,second = stats([(r,N*r),(1-r,N*(1-r)/(N-1))])
            scale = small/mean
            z = N*(1-r)/(N-1)
            base = 1-r
            F = lambda t:t*t.ln()*(t.ln()-lam)
            tangent = lambda t:F(base)+(t-base)*(base.ln()**2+(2-lam)*base.ln()-lam)
            loss = scale*(tangent(0)/N+(1-1/N)*(tangent(z)-F(z)))
            net = scale*r*((N*r).ln()-2*(1-r))
            charge = net*(net/small).ln()-net+small
            require(charge<=loss/2+9*small/(k-1)**2)
    return {"scaled_coefficients":rows,"diluted_charges":3}


def split_signal():
    """Two orbits of wrong symbols in a cyclic channel. Count whole
    orbits, with no exponentiation of large log-likelihood ratios."""
    r = .796812130020020
    corr = log(r)+2*(1-r)
    count = 0
    rows = []
    for m in (64,128,256,512,1024,2048,4096):
        d = 2**m
        n = d-1
        L = log(d)
        K = L+corr-8
        upper = L+corr+min(1/K+9/(K*K),4*(1-r)/K+10/(K*K))
        best, symmetric = -1.e9,-1.e9
        for delta in (-.08,-.02,-.002,0,.002,.02,.08):
            a = r+delta
            for near in (1,2**(m//2),n//100,n//2,n-2):
                far = n-1-near
                for frac in [None,0.,2**-40,.001,.02,.1,.25,.5,.75,.9,.98,.999,1.]:
                    if frac is None:
                        groups = [(a,1),(1-a,n-1)]
                    else:
                        groups = [(a,1),((1-a)*frac,near),((1-a)*(1-frac),far)]
                    terms = [(w,log(w)+(log(n)-log(q))) for w,q in groups if w]
                    D0 = fsum(w*x for w,x in terms)
                    J0 = fsum(w*x*x for w,x in terms)
                    # Add a common erasure to set the capacity to 1 nat.
                    require(D0>=1 and abs(fsum(w for w,x in terms)-1)<1e-14)
                    require(J0 <= D0*upper + 1e-8)
                    score = L*(J0/D0-L-corr)
                    if frac is None:
                        symmetric = max(symmetric,score)
                    else:
                        best = max(best,score)
                    count += 1
        rows.append([m,format(symmetric,'.7f'),format(best,'.7f'),format(L*(upper-L-corr),'.7f')])
    return {"cases":count,"signal_split_and_bound":rows}


def run():
    return {"split_signal":split_signal(),"transition":moving_capacity(),"stress":stress(), "asymmetric_products":asymmetric(),
            "asymptotics":asymptotic_table(),"matrix_trace_pairs":projected_operators(),
            "balanced_channels":tests_of_bounds(), "two_optimal_input_laws":spread()}


if __name__=="__main__":
    print(run())
