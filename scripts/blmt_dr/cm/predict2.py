"""Refined criterion: d_ell(r)=1 <=> some nonzero T in T_r(ell)=S_{r/2+4}(nu_eta^{-r ell}) has U_ell T == 0 mod ell
(kernel of U_ell, not U_{ell^2}; they differ when U_ell moves T into the class -r space T'_r)."""
import sys
sys.path.insert(0,'..')
from predict import target_basis
from dlr import coeff
from flint import nmod_mat
from sympy import primerange
def sing(r, ell, extra=12):
    a, B0 = target_basis(r, ell, 10)
    n = len(B0)
    if n == 0: return False, 0
    P = max(c for c,_ in B0) + extra + (r//2+4)//12 + 2
    prec = (ell*(a+24*P))//24 + 2
    a, B = target_basis(r, ell, prec)
    rows=[]
    for c,b in B:
        v=[]
        for m in range(prec):
            N = a+24*m
            if N % ell == 0: v.append(coeff(b,m))
        rows.append(v)
    L=min(len(v) for v in rows); rows=[v[:L] for v in rows]
    M=nmod_mat(n, L, [x for v in rows for x in v], ell)
    return M.rank() < n, n
rs=[int(x) for x in sys.argv[1].split(',')]; l0,l1=int(sys.argv[2]),int(sys.argv[3])
for r in rs:
    hits=[ell for ell in primerange(max(l0,r+5),l1+1) if sing(r,ell)[0]]
    print(f"r={r}: U_ell-kernel prediction d>=1 at ell in [{max(l0,r+5)},{l1}]: {hits}", flush=True)
