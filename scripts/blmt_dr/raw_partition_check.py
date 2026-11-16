"""Elementary, modular-forms-free check of the BLMT counterexamples.

Belmont-Lee-Musat-Trebat-Leder (arXiv 1510.01202) conjecture d_ell(r) = 0 for ell >= r+5.
Their Theorem 5.1(2) gives b_ell(r,1) <= 2 d_ell(r) + 1, so d_ell(r) = 0 would force
Lambda^odd(r,1,1) = Lambda^odd(r,3,1).  Lambda^odd is spanned by the sequences
    A_b = ( p_r((ell^b n + r)/24) mod ell )_n ,  b odd >= 1
(the eta(ell z)^r factor in (1.4) is an invertible series and does not change linear relations).

This script computes p_r(n) mod ell by power-series inversion of (q;q)^r and prints the ranks of
{A_1, A_3, A_5} on the first M (and 200) terms.  rank{A1,A3} = 2 shows A_1 is not a multiple of
A_3; together with A_5 = c A_3 this is numerical evidence that Lambda^odd(r,1) != Lambda^odd(r,3).
The full statement (for the whole infinite span) is proved in Lean: RamanujanTau/BLMT/Main.lean.

Usage:  python3 raw_partition_check.py r ell M      (needs python-flint)
  2 19 6   -> rank{A1,A3} = 2   (counterexample, A5 = 14 A3)
  4 17 8   -> rank{A1,A3} = 2   (counterexample, A5 = 13 A3)
  2 13 20, 1 17 8  -> rank 1    (controls)
Memory grows like ell^5 M (about 7.5 GB at ell = 23, M = 4).
"""
# Fresh, elementary check: no modular forms. p_r(n) mod ell from (q;q)^{-r}, then
# A_b(m) = p_r((ell^b n + r)/24) over the integral n, i.e. p_r(N) for N ≡ r/24 mod ell^b, N>=0.
import sys
from flint import nmod_poly, nmod_mat
r, ell, M = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
bmax = 5
L5 = ell**bmax
N = L5 * M + 10
eu = [0]*N; eu[0]=1; k=1
while k*(3*k-1)//2 < N:
    s = -1 if k%2 else 1
    for g in (k*(3*k-1)//2, k*(3*k+1)//2):
        if g < N: eu[g] = (eu[g]+s) % ell
    k += 1
E = nmod_poly(eu, ell)
Er = E**r if r>1 else E
Er = nmod_poly(Er.coeffs()[:N], ell)
def tr(f,n):
    c=f.coeffs()[:n]; return nmod_poly(c if c else [0], ell)
def inv(f,n):
    g=nmod_poly([pow(int(f[0]),-1,ell)],ell); k=1
    while k<n:
        k=min(2*k,n); fk=tr(f,k)
        g=tr(g*(nmod_poly([2],ell)-tr(fk*g,k)),k)
    return g
P = inv(Er,N)
pc = P.coeffs()
def pr(n): return int(pc[n]) if 0 <= n < len(pc) else 0
def seq(b, cnt):
    mod = ell**b
    a = (r * pow(24, -1, mod)) % mod   # N ≡ r/24 mod ell^b
    return [pr(a + mod*j) for j in range(cnt)]
cnt = M  # number of usable terms at b=5
S = {b: seq(b, cnt) for b in (1,3,5)}
for b in (1,3,5): print("b=%d"%b, S[b])
def rk(rows):
    return nmod_mat(len(rows), len(rows[0]), [x for row in rows for x in row], ell).rank()
print("rank{A3}", rk([S[3]]), "rank{A3,A5}", rk([S[3],S[5]]), "rank{A1,A3}", rk([S[1],S[3]]), "rank{A1,A3,A5}", rk([S[1],S[3],S[5]]))
# longer test of A1 vs A3 only
c2 = 200
s1, s3 = seq(1,c2), seq(3,c2)
print("long rank{A1,A3} over", c2, "terms:", rk([s1,s3]))
