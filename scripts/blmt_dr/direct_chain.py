# Using ONLY colored-partition numbers p_r(n) mod ell (p from independent C code, p_r = p^{*r}):
# build L(r,b) for b=1,3,5,7 (odd) and test whether L(1) lies in span{L(3),L(5),L(7)} mod ell.
import sys, array, subprocess
from flint import nmod_poly, nmod_mat
r, ell, bmax, P = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
N = (ell**bmax * 24 * P + r)//24 + 10
subprocess.run(['./pmod', str(N), str(ell), f'pp{ell}.bin'], check=True)
p = array.array('I'); p.frombytes(open(f'pp{ell}.bin','rb').read())
pp = nmod_poly(list(p), ell)
pr = pp
for _ in range(r-1):
    pr = pr * pp
    pr = nmod_poly(pr.coeffs()[:N+1], ell)
def c(f,i): return int(f[i]) if i <= f.degree() else 0
# (q;q)^r for eta(ell z)^r factor
eu=[0]*(P+1); eu[0]=1; k=1
while k*(3*k-1)//2 <= P:
    s=-1 if k%2 else 1
    for g in (k*(3*k-1)//2, k*(3*k+1)//2):
        if g<=P: eu[g]=(eu[g]+s)%ell
    k+=1
Er = nmod_poly([1],ell)
for _ in range(r): Er = nmod_poly((Er*nmod_poly(eu,ell)).coeffs()[:P+1], ell)
ErL=[0]*(P+1)
for i in range(P+1):
    if i*ell<=P: ErL[i*ell]=c(Er,i)
def L(b):
    S=[]
    for m in range(P+1):
        n=24*m-r*ell
        num=ell**b*n+r
        S.append(c(pr,num//24) if n>=0 and num%24==0 else 0)
    f=nmod_poly(S,ell)*nmod_poly(ErL,ell)
    return [c(f,i) for i in range(P)]
Ls={b:L(b) for b in range(1,bmax+1,2)}
def rank(rows):
    rows=[x for x in rows]
    return nmod_mat(len(rows),P,[v for row in rows for v in row],ell).rank()
later=[Ls[b] for b in range(3,bmax+1,2)]
print(f"r={r} ell={ell} P={P} N={N}")
for b in sorted(Ls): print(" L(%d)="%b, Ls[b][:14])
print(" rank span{L(3..)} =",rank(later)," rank with L(1) =",rank(later+[Ls[1]]),
      "=> L(1) in span of later terms:", rank(later)==rank(later+[Ls[1]]))
