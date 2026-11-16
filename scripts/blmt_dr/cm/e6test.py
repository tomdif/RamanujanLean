"""Test whether U_ell(E6 * eta^{2 ell - 2}) == 0 mod ell (Sturm-complete: U-image is eta^t * (level-1 form of weight <= ell+5)).
r=2 criterion: if this is NONZERO then d_ell(2) >= 1 (see NOTES)."""
import sys
sys.path.insert(0,'..')
from flint import nmod_poly
from dlr import euler, pow_trunc, trunc, coeff
from sympy import primerange, divisor_sigma
l0,l1=int(sys.argv[1]),int(sys.argv[2])
res=[]
for ell in primerange(l0,l1+1):
    a = 2*ell-2                    # eta^a, exponent (a + 24 m)/24
    nmax = (ell+5)//12 + 3          # Sturm-type count of U-image coefficients (in steps of 24) + margin
    # U-image exponents N = (a+24m)/ell must be integers; collect first nmax nonzero-class ones
    M = (ell*(24*nmax + 24) )//24 + 5
    E6 = nmod_poly([1]+[(-504*int(divisor_sigma(n,5)))%ell for n in range(1,M)], ell)
    G = trunc(pow_trunc(euler(M,ell), a, M)*E6, M)
    vals=[]
    for m in range(M):
        if (a+24*m) % ell == 0:
            vals.append(coeff(G,m))
            if len(vals) >= nmax: break
    zero = all(v==0 for v in vals)
    res.append((ell, ell%4, zero))
    print(f"ell={ell} ell%4={ell%4} U(E6 eta^(2l-2))==0 mod ell: {zero}  first coeffs {vals[:5]}", flush=True)
bad=[(l,m,z) for l,m,z in res if (z != (m==1))]
print("exceptions to [zero <=> ell=1 mod 4]:", bad)
