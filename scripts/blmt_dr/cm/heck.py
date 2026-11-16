import sys
sys.path.insert(0,'..')
from probe import *
from dlr import series_basis, pgf
from sympy import isprime
def hseries(r, ell, M, which=0, vec=None):
    S, R = analyze(r, ell)
    B = [(c,b) for c,b in series_basis(S['k'], ell, M) if c>=1]
    v = R['nilspan'][which] if vec is None else vec
    f = nmod_poly([0],ell)
    for a,(c,b) in zip(v,B):
        if a: f = f + b*nmod_poly([a],ell)
    g = trunc(f*pow_trunc(pgf(M,ell), r*ell, M), M)
    return S, R, {24*m - r*ell: coeff(g,m) for m in range(M) if coeff(g,m)}, 24*M - r*ell
if __name__=='__main__':
    r, ell, M = map(int, sys.argv[1:4])
    S,R,h,top = hseries(r,ell,M)
    w = S['k'] - r*ell//2 if r%2==0 else None
    n0=min(h)
    for p in [q for q in range(5,200) if isprime(q) and q!=ell]:
        if n0*p >= top: break
        lam = h.get(n0*p,0)*pow(h[n0],-1,ell)%ell
        res=[]
        for chi in (1,-1):
            bad=0
            for n in range(1, top//p):
                lhs = (h.get(p*n,0) + (chi*pow(p,w-1,ell)*h.get(n//p,0) if n%p==0 else 0))%ell
                if lhs != lam*h.get(n,0)%ell: bad+=1
            res.append(bad)
        print(f"p={p} (p mod 24={p%24}) lam={lam} mismatches chi=+1:{res[0]} chi=-1:{res[1]}  (n range {top//p})")
