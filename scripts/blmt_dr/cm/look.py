import sys
sys.path.insert(0,'..')
from probe import *
from dlr import series_basis, pgf
from sympy import factorint
r, ell, M = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
S, R = analyze(r, ell)
k=S['k']
B = [(c,b) for c,b in series_basis(k, ell, M) if c>=1]
for v in R['nilspan']:
    f = nmod_poly([0],ell)
    for a,(c,b) in zip(v,B):
        if a: f = f + b*nmod_poly([a],ell)
    g = trunc(f*pow_trunc(pgf(M,ell), r*ell, M), M)
    h = {24*m - r*ell: coeff(g,m) for m in range(M) if coeff(g,m)}
    # also normalise sign mod ell to symmetric
    items = sorted(h.items())
    print("h support (n: c) first 40:", [(n, c if c<=ell//2 else c-ell) for n,c in items[:40]])
    # check whether coefficients vanish at multiples of ell
    print(" any nonzero at ell | n:", [n for n in h if n%ell==0][:10])
    # Primes p in support (n prime)
    print(" factored support:", [(n, dict(factorint(n))) for n,_ in items[:25]])
