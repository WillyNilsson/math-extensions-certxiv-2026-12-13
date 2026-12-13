"""Independent stress tests for the two-cut estimate in Section 7.

Requires NumPy. Uses densely reshaped complex tensors, without the
stabilizer calculus or discrete grid code. This is diagnostic only.
"""
import numpy as np


def norm(a):
    return float(np.linalg.norm(a,ord=2))


def unitary(rng,n):
    x = rng.standard_normal((n,n))+1j*rng.standard_normal((n,n))
    q,_ = np.linalg.qr(x)
    return q


def family(rng,d,k,mode):
    m = d*d
    if mode==0:
        u = unitary(rng,m)
    elif mode==1:
        u = np.eye(m)[:,rng.permutation(m)]
    elif mode==2:
        u = np.kron(unitary(rng,d),unitary(rng,d))
    else:
        u = np.eye(m)
    return u.T[:k].reshape((k,d,d))


def check(ok):
    if not ok:
        raise ValueError("two-cut estimate failed")


def test(rng,d,k,mode):
    a,b,c = (family(rng,d,k,mode) for _ in range(3))
    # Order pairs by terminals, then regroup to W and to L.
    gamma = np.einsum("iab,icd,ief->abcdef",a,b,c,optimize=True)/np.sqrt(k)
    W = gamma.transpose(2,5,0,1,3,4).reshape(d*d,-1)
    T = k/d*(W @ W.conj().T)
    P = b@b.conj().transpose(0,2,1)
    Q = c.conj().transpose(0,2,1)@c
    test_T = np.einsum("iac,idb->abcd",P,Q).reshape((d*d,d*d))/d
    check(norm(T-test_T)<1e-10)
    z = np.linalg.eigvalsh(T)
    check(z.min()>=-1e-10 and z.max()<=1+1e-10)
    def flat(p):
        return p.reshape((d,)*6).transpose(2,0,5,3,4,1).reshape(d**3,d**3)
    orig = flat(W)
    prev = norm(orig)
    first = None
    eps = 2.e-10
    for _ in range(3):
        W = T@W
        v = norm(flat(W))
        if first is None:
            first = v*np.sqrt(k)
            check(v<=1/np.sqrt(k)+eps)
            if mode==3 and k==d*d:
                check(abs(first-1)<eps)
            # Directly apply the left/right Kraus action to double-check
            # which side of the flattened tensor gets the transpose.
            small = sum(np.kron(np.kron(np.eye(d),p),np.eye(d))@orig@
                        np.kron(np.eye(d*d),q) for p,q in zip(P,Q))/d
            check(norm(small-flat(W))<eps)
        check(v<=prev+eps)
        prev = v
    return first


def transpose_test():
    """A complex saturated example. Dropping the transpose kills the vector."""
    d = 4
    u = np.kron(np.eye(2),np.array([[1,1],[1j,-1j]])/np.sqrt(2))
    gamma = np.zeros((d,)*6,dtype=complex)
    for r in range(d):
        for s in range(d):
            z = (r+s)%d
            gamma[r,s,z,s,r,:] = u[:,z]/d
    W = gamma.transpose(2,5,0,1,3,4).reshape(d*d,-1)
    T = d*W@W.conj().T
    # Compare with an independent sum of four rank-one projectors.
    basis = np.stack([np.kron(np.eye(d)[z],u[:,z]) for z in range(d)],axis=1)
    check(norm(T-basis@basis.conj().T)<1e-12)
    check(norm(T@W-W)<1e-12 and norm(T.conj()@W)<1e-12)
    Y = (T@W).reshape((d,)*6).transpose(2,0,5,3,4,1).reshape(d**3,d**3)
    singular = np.linalg.svd(Y,compute_uv=False)
    check(np.max(abs(singular[:16]-.25))<1e-12 and singular[16]<1e-12)
    print("Saturated complex frame, correct and deliberately transposed tests passed.")


def helper_checks(rng):
    # Tetrahedral frame. Compare the direct Cauchy test with the
    # analytic bound for product, entangled and adapted helper vectors.
    chi = np.array([[1,0]]+[[1/np.sqrt(3),np.sqrt(2/3)*np.exp(2j*np.pi*x/3)]
                              for x in range(3)])
    c = 2/np.sqrt(3)
    sharp = (2+np.sqrt(3))/4
    check(norm(chi.conj().T@chi-2*np.eye(2))<1e-12)
    total = 0
    table = []
    for n in range(1,5):
        frame = np.ones((1,1))
        for _ in range(n):
            frame = np.kron(frame,chi)
        candidates = [*frame[:4],*unitary(rng,2**n)]
        if n==2:
            candidates += [np.eye(2).reshape(-1)/np.sqrt(2)]
        values = []
        for v in candidates:
            r = (2**n)*np.abs(frame@v.conj())**2
            check(abs(r.mean()-1)<1e-12)
            score = np.mean((1+c)*r/(c+r))
            check(np.sqrt(r).mean()**2<=score+1e-12 and score<=sharp+1e-12)
            values.append(score)
            total += 1
        table.append(max(values))
    check(abs(table[0]-sharp)<1e-12)
    return total,table


def phase_check(rng):
    """Exhaust an overcomplete product POVM with correlated labels."""
    from itertools import product
    rows = np.array(list(product([1,-1,1j,-1j],repeat=2)))
    for h in range(1,4):
        k = 13
        x = rng.standard_normal((2**h,k))+1j*rng.standard_normal((2**h,k))
        x /= np.linalg.norm(x,axis=0)
        x[:,2] = x[:,0]
        weights = np.ones((1,1))
        for _ in range(h):
            weights = np.kron(weights,rows)
        a = np.abs(weights@x)
        check(np.max(abs(np.mean(a**2,axis=0)-1))<1e-11)
        check(np.max(np.mean(a**4,axis=0))<=2**h+1e-11)
        check(np.mean(np.mean(a,axis=1)**2)>=2**(-h)-1e-11)
        mass = a*a/k
        for R in range(1,k+1):
            t = min(1,np.sqrt((2**h)*R/k))
            cut = np.minimum(mass,t/R)
            totals = cut.sum(axis=1)
            ok = totals>=t
            check(np.all(cut[ok]*R<=totals[ok,None]+1e-11))
            check(np.mean(totals*ok)>=1-2*t-1e-11)
    print("All phase choices at 1, 2 and 3 qubit helpers passed.")


def main():
    rng = np.random.default_rng(128157)
    seen = []
    for d in (2,3,4):
        for k in sorted({1,d,d*d//2,d*d-1,d*d}):
            for mode in range(4):
                seen.append(test(rng,d,k,mode))
    print("Complex tensor checks",len(seen),"largest scaled first-step norm",max(seen))
    print("Helper tests",helper_checks(rng))
    phase_check(rng)
    transpose_test()


if __name__=="__main__":
    main()
