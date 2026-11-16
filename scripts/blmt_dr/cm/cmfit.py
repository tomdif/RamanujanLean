"""Fit h's coefficients at primes to a Groessencharacter alpha^e (+conj) mod ell, K=Q(i) or Q(sqrt-3).
h support: n (24-normalised). We use m = n/g where g = gcd of support, then primes p | m with p split."""
import sys
sys.path.insert(0,'..')
from probe import *
from dlr import series_basis, pgf
from sympy import isprime, factorint
from math import gcd
from functools import reduce
r, ell, M, K = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
S, R = analyze(r, ell)
B = [(c,b) for c,b in series_basis(S['k'], ell, M) if c>=1]
v = R['nilspan'][0]
f = nmod_poly([0],ell)
for a,(c,b) in zip(v,B):
    if a: f = f + b*nmod_poly([a],ell)
g = trunc(f*pow_trunc(pgf(M,ell), r*ell, M), M)
h = {24*m - r*ell: coeff(g,m) for m in range(M) if coeff(g,m)}
G = reduce(gcd, h.keys())
H = {n//G: c for n,c in h.items()}
n0 = min(H); c0 = H[n0]
print("gcd of support", G, " H leading", n0, " classes mod 24:", sorted({n%24 for n in H}), " mod 12:", sorted({n%12 for n in H}))
# F_{ell^2} arithmetic: represent a+b*w with w^2 = -1 (K=i) or w^2+w+1=0 (K=-3)
def mul(x,y):
    a,b=x; c,d=y
    if K=='i': return ((a*c-b*d)%ell, (a*d+b*c)%ell)
    # w^2 = -1 - w
    return ((a*c - b*d)%ell, (a*d+b*c - b*d)%ell)
def pw(x,e):
    res=(1,0)
    while e:
        if e&1: res=mul(res,x)
        x=mul(x,x); e>>=1
    return res
# for primes p = N(alpha) in support-ratio positions: H(n0*p)/H(n0) for p split, p coprime to n0
cands=[]
for p in range(5, 3000):
    if not isprime(p) or n0 % p == 0 or (n0*p) not in H and True: pass
    if not isprime(p) or n0%p==0: continue
    split = (p%4==1) if K=='i' else (p%3==1)
    if not split: continue
    # find alpha
    al=None
    for a in range(-60,61):
        for b in range(-60,61):
            if (K=='i' and a*a+b*b==p) or (K!='i' and a*a-a*b+b*b==p):
                al=(a,b); break
        if al: break
    if al is None: continue
    cands.append((p, al, H.get(n0*p, 0)*pow(c0,-1,ell)%ell))
print("ratios H(n0 p)/H(n0) for split p:", [(p,c) for p,_,c in cands[:15]])
# all associates/conjugates: for each e, test whether ratio == +-(alpha^e + conj^e) up to unit choice
units = [(1,0),(0,1),(ell-1,0),(0,ell-1)] if K=='i' else [(1,0),(0,1),(ell-1,ell-1),(ell-1,0),(0,ell-1),(1,1)]
def conj(al):
    a,b=al
    return (a,-b) if K=='i' else (a-b,-b)
best=[]
for e in range(ell*ell-1):
    ok=0
    for p,al,c in cands:
        found=False
        for u in units:
            x=mul((al[0]%ell,al[1]%ell),u); y=conj(x); y=(y[0]%ell,y[1]%ell)
            s=pw(x,e); t=pw(y,e)
            tr=((s[0]+t[0])%ell,(s[1]+t[1])%ell)
            for sg in (1,ell-1):
                if tr==(c*sg%ell,0) : found=True
        ok+=found
    if ok==len(cands): best.append(e)
print("exponents e (mod ell^2-1) with ratio = +-(alpha^e+conj^e) for some unit:", best, "of", len(cands), "primes")
