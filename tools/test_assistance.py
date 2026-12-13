"""Optional NumPy checks of the local signs, cut comparisons and W example.

Run with python tools/test_assistance.py. Each auxiliary projection is
computed from the original marginal for that cut. Only the helper basis
is used to obtain the output states. For tractable dimensions we use
all signs and the exact largest norm ratio over all signs. This probes
the contraction step with a smaller bound than the general moment proof.
"""
from itertools import product
from math import prod
import numpy as np


def check(ok, claim):
    if not ok:
        raise AssertionError(claim)


def mat(v,X):
    X = list(X)
    Y = [i for i in range(v.ndim) if i not in X]
    return v.transpose(X+Y).reshape(prod(v.shape[i] for i in X),-1)


def cuts(n):
    for bits in product((False,True),repeat=n-2):
        yield (0,)+tuple(i+1 for i,b in enumerate(bits) if b)


def signs(v):
    # The next helper is at position 1. Its slice vectors are orthogonal
    # after changing to its conditional eigenbasis.
    H = mat(v,[1])
    d = H.shape[0]
    _,unitary = np.linalg.eigh(H@H.conj().T)
    slices = (unitary.conj().T@H).reshape((d,v.shape[0])+v.shape[2:])
    S = np.array(list(product((-1,1),repeat=d)))
    check(np.all(S.T@S==len(S)*np.eye(d)),"tight frame")
    states = np.tensordot(S,slices,axes=(1,0))
    check(max(abs(np.linalg.norm(x)-1) for x in states)<1e-10,"normalized branches")
    return S,slices,states


def projection(rho,t):
    e,z = np.linalg.eigh(rho)
    small = z[:,e<=t]
    return small@small.conj().T,e[e>t].sum()


def compare(v,t,counts):
    S,slices,states = signs(v)
    for X in cuts(v.ndim-1):
        Ms = np.stack([mat(x,X) for x in slices])
        left = sum(m@m.conj().T for m in Ms)
        right = sum(m.conj().T@m for m in Ms)
        P,a = projection(left,t)
        Q,b = projection(right,t)
        N = P@Ms@Q
        R = Ms-N
        residual = np.linalg.norm(R)**2
        check(residual<=a+b+1e-9,"two predecessors")
        check(np.linalg.eigvalsh(sum(x@x.conj().T for x in N)).max()<=t+1e-9,"row")
        check(np.linalg.eigvalsh(sum(x.conj().T@x for x in N)).max()<=t+1e-9,"column")
        good = np.tensordot(S,N,axes=(1,0))
        op = np.linalg.svd(good,compute_uv=False)[:,0]**2
        for m in range(1,6):
            check(np.mean(op**m)<=2*(np.pi*m)**m*t**(m-1)+1e-9,"moment")
        tau = 4*max(t,op.max())
        witnessed = []
        costs = []
        for new,x in zip(states,good):
            M = mat(new,X)
            e = np.linalg.svd(M,compute_uv=False)**2
            y = e[e>tau].sum()
            cost = np.linalg.norm(M-x)**2
            check(y<=4*cost+1e-8,"heavy space")
            witnessed.append(y)
            costs.append(cost)
        check(abs(np.mean(costs)-residual)<1e-9,"same physical signs")
        check(np.mean(witnessed)<=4*(a+b)+1e-8,"averaged bound")
        counts[0]+=1
        counts[1]+=int(1e-6<np.mean(witnessed)<1-1e-6)
        counts[2]+=int(residual<1e-10)
    if v.ndim>3:
        for new in states:
            compare(new,t,counts)


def w_example():
    W = np.zeros((2,2,2))
    W[0,0,1] = W[0,1,0] = W[1,0,0] = 1/np.sqrt(3)
    w = np.tensordot(W,W,axes=0).transpose(0,3,2,5,1,4).reshape(4,2,2,4)
    check(abs(np.linalg.norm(w)-1)<1e-12,"two W states")
    # Build full log-marginal operators by permuting their input indices.
    operators = []
    means = []
    for X in cuts(4):
        M = mat(w,X)
        e,u = np.linalg.eigh(M@M.T)
        keep = e>1e-9
        H = (u[:,keep]*(-np.log2(e[keep])))@u[:,keep].T
        order = mat(np.arange(w.size).reshape(w.shape),X).ravel()
        op = np.kron(H,np.eye(M.shape[1]))
        inv = np.argsort(order)
        L = op[np.ix_(inv,inv)]
        mu = w.ravel()@L@w.ravel()
        means.append(mu)
        operators.append(L-mu*np.eye(w.size))
    check(np.max(abs(np.array(means)-2*(np.log2(3)-2/3)))<1e-11,"four equal means")
    fluctuations = np.stack([x@w.ravel() for x in operators])
    cov = fluctuations@fluctuations.T
    expected = np.array([[4-3*(i^j).bit_count() for i in range(4)] for j in range(4)])/9
    check(np.max(abs(cov-expected))<1e-11,"joint covariance")
    comm = [x@y-y@x for x in operators for y in operators]
    check(max(np.linalg.norm(a) for a in comm)>0.1,"noncommutation")
    check(max(abs(w.ravel()@a@w.ravel()) for a in comm)<1e-12,"weak commutation")
    print("Two W states, covariance multiplied by nine")
    print(np.rint(9*cov).astype(int))
    return w


def derivative_check():
    """Away from a tie, the crossed commutator need not have zero mean."""
    rng = np.random.default_rng(128493)
    v = rng.normal(size=(2,2,2,2))+1j*rng.normal(size=(2,2,2,2))
    v /= np.linalg.norm(v)
    def energy(x,I):
        M = mat(x,I)
        e,u = np.linalg.eigh(M@M.conj().T)
        check(e.min()>1e-8,"full support for derivative test")
        return (u*(-np.log2(e)))@u.conj().T
    def act(x,I,H):
        perm = list(I)+[j for j in range(4) if j not in I]
        return (H@mat(x,I)).reshape(v.shape).transpose(np.argsort(perm))
    X,Y=(0,1),(0,2)
    L,J = energy(v,X),energy(v,Y)
    measured = 2*np.vdot(1j*act(v,X,L),act(v,Y,J)).real
    check(abs(measured)>1e-5,"negative control")
    e,u = np.linalg.eigh(L)
    def shifted(t):
        rotation = (u*np.exp(1j*t*e))@u.conj().T
        a = mat(act(v,X,rotation),Y)
        p = np.linalg.svd(a,compute_uv=False)**2
        return -p@np.log2(p)
    derivative = (shifted(1e-6)-shifted(-1e-6))/(2e-6)
    check(abs(measured-derivative)<1e-7,"entropy derivative")
    print("Crossed commutator test away from a minimum",measured,derivative)


def main():
    rng = np.random.default_rng(479171)
    counts = [0,0,0]
    w = w_example()
    derivative_check()
    for t in (0.031,0.12,0.51):
        compare(w,t,counts)
    for shape in ((3,2,2,3),(4,3,2,3),(6,2,2,2,5),(16,2,16)):
        for t in (.018,.043,.155,.61,1.001):
            v = rng.normal(size=shape)+1j*rng.normal(size=shape)
            compare(v/np.linalg.norm(v),t,counts)
    for d in (24,32,48):
        h = rng.normal(size=(d,2))+1j*rng.normal(size=(d,2))
        h /= np.linalg.norm(h,axis=1)[:,None]
        v = np.zeros((d,2,d),dtype=complex)
        for i in range(d):
            v[i,:,i] = h[i]*np.sqrt(.6 if i==0 else .4/(d-1))
        compare(v,.45/(d-1),counts)
    check(counts[1]>0 and counts[2]>0,"nonvacuous and residual-free checks")
    print("Total cut comparisons, interior average masses, zero residual cases",counts)


if __name__=="__main__":
    main()
