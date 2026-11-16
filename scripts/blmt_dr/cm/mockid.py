"""Check the exact integer identity (r=2, ell = 3 mod 4):
  c_F(ell n) = chi * (n/2)^4 * c_h(n)   for all n (24ths) with ell ∤ n,
where F = E6/eta^2 (exponents n/24, n = -2 mod 24) and h_ell = eta^{-2 ell} P_ell, P_ell in M_{ell-3}(SL2Z)
the unique form with P = 1 + O(q^{ceil(ell/12)}) (no further principal part).  Pure integer arithmetic."""
import sys
from sympy import divisor_sigma, Matrix, Rational
ell = int(sys.argv[1]); NN = int(sys.argv[2])     # NN = number of h-coefficients to test (in steps of 24)
def eta_pow(a, M):   # (q;q)^a, a may be negative, to M terms
    eu=[0]*M; eu[0]=1; k=1
    while k*(3*k-1)//2 < M:
        sg=-1 if k%2 else 1
        for g in (k*(3*k-1)//2, k*(3*k+1)//2):
            if g<M: eu[g]+=sg
        k+=1
    if a<0:
        inv=[0]*M; inv[0]=1
        for n in range(1,M): inv[n]=-sum(eu[j]*inv[n-j] for j in range(1,n+1))
        base=inv; a=-a
    else: base=eu
    res=[1]+[0]*(M-1)
    for _ in range(a):
        res=[sum(res[i]*base[n-i] for i in range(n+1)) for n in range(M)]
    return res
def mul(A,B,M): return [sum(A[i]*B[n-i] for i in range(n+1)) for n in range(M)]
M = (ell*(24*NN))//24 + 30
E4=[1]+[240*int(divisor_sigma(n,3)) for n in range(1,M)]
E6=[1]+[-504*int(divisor_sigma(n,5)) for n in range(1,M)]
F = mul(E6, eta_pow(-2, M), M)        # coefficient m  <-> exponent n = 24m - 2
# basis of M_{ell-3}: E4^a E6^b Delta^c echelon
w = ell-3
Dl = [0]+eta_pow(24, M)[:M-1]
basis=[]
c=0
while 12*c <= w:
    ww=w-12*c; ab=None
    for b in range(ww//6+1):
        if (ww-6*b)%4==0: ab=((ww-6*b)//4,b); break
    if ab:
        f=[1]+[0]*(M-1)
        for _ in range(ab[0]): f=mul(f,E4,M)
        for _ in range(ab[1]): f=mul(f,E6,M)
        for _ in range(c): f=mul(f,Dl,M)
        basis.append(f)
    c+=1
# P = sum x_c basis_c such that h = eta^{-2 ell} P = q^{-2ell/24}(1 + 0*q + ...) has no further principal part:
# h[0]=1 and h[m]=0 for 1 <= m with 24m < 2 ell.
ei = eta_pow(-2*ell, M)
hb = [mul(b, ei, M) for b in basis]
mz = [m for m in range(1, M) if 24*m < 2*ell]
rows = [[b[0] for b in hb]] + [[b[m] for b in hb] for m in mz]
rhs = [1] + [0]*len(mz)
A = Matrix(rows); x = A.solve(Matrix(rhs))
P = [sum(x[i]*basis[i][m] for i in range(len(basis))) for m in range(M)]
h = mul(P, eta_pow(-2*ell, M), M)     # coefficient m <-> exponent n = 24m - 2 ell
chis=set(); bad=0; cnt=0
for m in range(M):
    n = 24*m - 2*ell
    if n <= 0 or n % ell == 0: continue
    N = ell*n                      # need F coefficient at exponent N = 24m' - 2
    if (N+2) % 24: continue
    mp = (N+2)//24
    if mp >= M: break
    lhs = F[mp]; rhs_ = Rational(n,2)**4 * h[m]
    if rhs_ == 0:
        if lhs != 0: bad+=1
        continue
    chis.add(Rational(lhs)/rhs_); cnt+=1
print(f"ell={ell}: P integral? {all(Rational(v).q==1 for v in P[:20])}; tested {cnt} n; ratio set {chis}; zero-mismatch {bad}")
