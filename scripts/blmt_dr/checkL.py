# Validate D/U implementation: L(r,1) = D(1) and L(r,3) = X(L(r,1)) must equal eta^r(ell z) * P(r,b) built from p_r directly.
from dlr import *
from flint import nmod_poly
def pr_list(r, N, ell):
    return [int(c) for c in pow_trunc(pgf(N, ell), r, N).coeffs()] + [0]*N
def direct_L_odd(r, b, ell, P):
    # L(r,b) = eta(ell z)^r * sum_n p_r((ell^b n + r)/24) q^{n/24}; total exponent integer.
    # eta(ell z)^r = q^{r ell/24} prod(1-q^{ell n})^r. Combined exponent: (n + r ell)/24 must be integer m.
    N = (ell**b * (24*P) + r)//24 + 5
    p = pr_list(r, N, ell)
    E = euler(P+1, ell); Er = pow_trunc(E, r, P+1)
    ErL = [0]*(P+1)
    for i in range(P+1):
        if i*ell <= P: ErL[i*ell] = int(Er[i]) if i <= Er.degree() else 0
    # series S(q) = sum_m p_r((ell^b n + r)/24) q^m with n = 24m - r*ell
    S = []
    for m in range(P+1):
        n = 24*m - r*ell
        if n < 0: S.append(0); continue
        num = ell**b * n + r
        S.append(p[num//24] % ell if num % 24 == 0 else 0)
    return trunc(nmod_poly(S, ell) * nmod_poly(ErL, ell), P)
for r, ell in ((2,19),(2,13),(3,17),(5,43)):
    P = 12
    Ph = phi_r(ell, r, ell*ell*P+20)
    one = nmod_poly([1], ell)
    L1 = U(trunc(one*Ph, ell*ell*P+20), ell, ell*P+10)        # D(1) to precision ell*P
    L2 = U(L1, ell, P+5)
    L3 = U(trunc(L2*phi_r(ell,r,P+5), P+5), ell, 1)  # not used
    d1 = direct_L_odd(r, 1, ell, P)
    print(r, ell, "L(1) operator == direct:", [int(L1[i]) if i<=L1.degree() else 0 for i in range(P)] == [int(d1[i]) if i<=d1.degree() else 0 for i in range(P)])
