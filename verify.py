"""Reproducible diagnostics. No finite test is used in the analytic proof."""
from fractions import Fraction
from math import pi, gamma, sin

import mpmath as mp
import numpy as np
from scipy.linalg import eigh


def interval_check(n):
    """Reconstruct T exactly on a strictly convex rational test sequence."""
    r = [Fraction(1, k+1) for k in range(n+2)]
    T = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for a in range(n):
        for b in range(a, n):
            d = b-a
            w = r[d] - ((a > 0)+(b+1 < n))*r[d+1] + (a > 0 and b+1 < n)*r[d+2]
            assert w >= 0
            if a == b == 0:
                assert w >= r[0]-r[1]
            for i in range(a,b+1):
                for j in range(a,b+1):
                    T[i][j] += w
    assert all(T[i][j] == r[abs(i-j)] for i in range(n) for j in range(n))


def matrices(n,g):
    k = np.arange(1,n+1,dtype=float)
    f = k**g
    R = (f[:,None]+f[None,:]-np.abs(k[:,None]-k[None,:])**g)/2
    b = 2.0**(g-1)
    c = 2-b
    assert np.allclose(R,R.T,atol=0,rtol=0)
    # Two independent constructions of the covariance.
    v = np.arange(n+2,dtype=float)**g
    r = np.r_[1.0,np.diff(v,2)/2]
    assert np.min(r) > 0 and np.max(np.diff(r)) < 0
    assert np.min(np.diff(r,2),initial=1.0) > -1e-9
    T = r[np.abs(np.subtract.outer(np.arange(n),np.arange(n)))]
    residual = np.max(np.abs(np.cumsum(np.cumsum(T,axis=0),axis=1)-R))
    assert residual < 2e-9
    if n == 1:
        assert R[0,0] == 1
        return 1.0
    assert np.min(eigh(R-c, eigvals_only=True, subset_by_index=[0,0])) > -1e-8
    trial = np.array([-2*b,1.0])
    q = trial @ (R[:2,:2]**2) @ trial / (trial @ R[:2,:2] @ trial)
    assert abs(q-2*b*c) < 1e-12
    lam = eigh(R**2,R,eigvals_only=True,subset_by_index=[0,0],driver='gvx')[0]
    assert c-2e-6 <= lam <= min(1.0,q)+2e-6, (g,n,c,lam,q)
    return lam


def signed_test(g):
    # In one dimension A = pi / (Gamma(1+g) sin(pi*g/2)).
    c = gamma(1+g)*sin(pi*g/2)/pi**(1+g)
    n = np.r_[-13.0,-8.0,-3.0,-1.0,1.0,2.0,11.0]
    f = abs(n)**g
    R = (f[:,None]+f[None,:]-np.abs(np.subtract.outer(n,n))**g)/2
    margin = np.linalg.eigvalsh(R-c*(np.eye(len(n))+1.0))[0]
    assert margin > 0
    assert eigh(R**2,R,eigvals_only=True)[0] >= c
    return margin


def endpoints():
    mp.mp.dps = 90
    for g in (1+mp.mpf('1e-25'),mp.mpf('1.5'),2-mp.mpf('1e-25')):
        c = 2-mp.power(2,g-1)
        n = 8
        R = mp.matrix(n,n)
        for i in range(n):
            for j in range(n):
                R[i,j] = (mp.power(i+1,g)+mp.power(j+1,g)-mp.power(abs(i-j),g))/2
        H = R.apply(lambda x: x*x)
        W = mp.cholesky(R)**-1
        lo = mp.eigsy(W*H*W.T,eigvals_only=True)[0]
        assert c <= lo <= min(mp.mpf(1),2**g*c)
        assert mp.eigsy(R-c*mp.ones(n),eigvals_only=True)[0] > 0
        print("90 digits",mp.nstr(g,29),"N=8",mp.nstr(lo,30))


def main():
    assert __debug__
    for n in range(1,20):
        interval_check(n)
    sizes = (1,2,3,8,32,100,300)
    print("gamma    lower       N=300       upper")
    orders = (1.001,1.01,1.1,1.25,1.5,1.75,1.8,1.9,1.95,1.99,1.999)
    for g in orders:
        vals = [matrices(n,g) for n in sizes]
        assert np.max(np.diff(vals)) <= 3e-6
        c = 2-2**(g-1)
        print(f"{g:5.3f}  {c:.9f}  {vals[-1]:.9f}  {min(1,2**g*c):.9f}")
    grid = (0.001,0.1,0.5,0.9,1.0)+orders
    print("Minimum signed margin",min(map(signed_test,grid)))
    endpoints()
    print("PASS: 19 exact interval tests, 77 positive spectra, 16 signed tests, 3 high-precision tests")


if __name__ == '__main__':
    main()
