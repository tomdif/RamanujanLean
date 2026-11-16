"""Fit h (nil obstruction / eta^{r ell}, 24-normalised) as F_ell-linear combination of theta^j eta(24z)^s,
s in given list, j in 0..ell-2, on coefficients n with ell∤n. Reports minimal support solution if exists."""
import sys
sys.path.insert(0,'..')
from heck import hseries
from dlr import euler, pow_trunc, coeff
from flint import nmod_mat
r, ell, M = map(int, sys.argv[1:4])
slist = [int(x) for x in sys.argv[4].split(',')]
which = int(sys.argv[5]) if len(sys.argv)>5 else 0
S,R,h,top = hseries(r,ell,M,which)
cls = (-r*ell) % 24
ns = [n for n in range(1, top) if n % 24 == cls and n % ell]
cols=[]; labels=[]
for s in slist:
    if s % 24 != cls: continue
    E = pow_trunc(euler(top//24+5, ell), s, top//24+5)
    a = {24*m + s: coeff(E,m) for m in range(top//24+5)}
    for j in range(ell-1):
        cols.append([a.get(n,0)*pow(n,j,ell)%ell for n in ns]); labels.append((s,j))
if not cols: print(f"r={r} ell={ell}: class {cls}: no candidate s"); sys.exit()
nr=len(ns); nc=len(cols)
A = nmod_mat(nr, nc, [cols[c][i] for i in range(nr) for c in range(nc)], ell)
b = [h.get(n,0) for n in ns]
Ab = nmod_mat(nr, nc+1, [ (cols[c][i] if c<nc else b[i]) for i in range(nr) for c in range(nc+1)], ell)
print(f"r={r} ell={ell} class={cls} #coeffs={nr} rank A={A.rank()} rank [A|h]={Ab.rank()} -> h in span: {A.rank()==Ab.rank()}")
if A.rank()==Ab.rank():
    R_, rk = Ab.rref()
    # read off a solution: pivots
    sol={}
    for i in range(rk):
        row=[int(R_[i,j]) for j in range(nc+1)]
        piv=next(j for j in range(nc+1) if row[j])
        if piv<nc and row[nc]: sol[labels[piv]]=row[nc]
    print("  solution (s,j):c =", sol)
