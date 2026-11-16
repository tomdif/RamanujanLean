import sys
sys.path.insert(0,'..')
from probe import setup, nullsp
from flint import nmod_mat, nmod_poly
from dlr import coeff, series_basis, trunc, pow_trunc, pgf
from sympy import factorint, primerange
def is_norm(n, K):
    for p,e in factorint(n).items():
        if p in (2,3): continue
        if K=='i' and p%4==3 and e%2: return False
        if K=='3' and p%3==2 and e%2: return False
    return True
rs=[int(x) for x in sys.argv[1].split(',')]; l0=int(sys.argv[2]); l1=int(sys.argv[3]); M=int(sys.argv[4])
for r in rs:
  for ell in primerange(max(l0,r+5), l1+1):
    S=setup(r,ell); n=S['n']; Dv=S['Dv']; m=len(Dv)
    Dm = nmod_mat(n, m, [Dv[j][i] for i in range(n) for j in range(m)], ell)
    Bl = series_basis(ell-1, ell, M)
    for v in nullsp(Dm):
        f=nmod_poly([0],ell)
        for a,(c,b) in zip(v,Bl):
            if a: f = f + b*nmod_poly([a],ell)
        g = trunc(f*pow_trunc(pgf(M,ell), r, M), M)   # f/(q;q)^r ; exponent 24m - r
        h = {24*i - r: coeff(g,i) for i in range(M) if coeff(g,i)}
        nz=[x for x in h if x>0]
        print(f"r={r} ell={ell} ({ell%24} mod 24): f/eta^r: #nz={len(nz)}/{M}, ell|n nonzero: {sum(1 for x in nz if x%ell==0)}, nonQi={sum(not is_norm(x,'i') for x in nz)}, nonQ3={sum(not is_norm(x,'3') for x in nz)}, first={sorted(h.items())[:6]}")
