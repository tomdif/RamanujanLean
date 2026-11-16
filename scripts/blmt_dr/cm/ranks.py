"""d>=1 iff rank(D on M_{ell-1}) > dim S_odd (since D: S_even -> S_odd iso and S_odd = D(S_even)).
Tabulate dim M_{ell-1}, rank D, dim ker D, dim S_odd, BLMT bound R_ell(r), and d."""
import sys
sys.path.insert(0,'..')
from probe import setup, colspace, nullsp
from flint import nmod_mat
from sympy import primerange
def Rbound(r, ell):
    k = ((r+1)//2)*(ell-1) if r%2 else ((r+2)//2)*(ell-1)
    t = (r*(ell*ell-1))//(24*ell)
    dimS = k//12 - (1 if k%12==2 else 0)   # dim S_k, k>=4 even
    return max(0, dimS - t)   # dim of {g in S_k : ord g > r(l^2-1)/(24 l)}  (= Q)
rs=[int(x) for x in sys.argv[1].split(',')]; l0=int(sys.argv[2]); l1=int(sys.argv[3])
for r in rs:
  for ell in primerange(max(l0,r+5), l1+1):
    S = setup(r, ell); A=S['A']; n=S['n']
    AN = A**n; im = colspace(AN); rS=len(im)
    Dv = S['Dv']; m=len(Dv)
    Dm = nmod_mat(n, m, [Dv[j][i] for i in range(n) for j in range(m)], ell)
    rD = Dm.rank()
    # d
    vecs=[list(v) for v in Dv]; d=0
    while True:
        M_ = nmod_mat(n, rS+m, [ (im[j][i] if j<rS else vecs[j-rS][i]) for i in range(n) for j in range(rS+m)], ell)
        if M_.rank()==rS: break
        vecs=[[int(x) for x in (A*nmod_mat(n,1,v,ell)).entries()] for v in vecs]; d+=1
    R=Rbound(r,ell)
    print(f"r={r} ell={ell} mod24={ell%24} dimM={m} R={R} dimM-R={m-R} rankD={rD} kerD={m-rD} dimSodd={rS} nilQ={R-rS} d={d}", flush=True)
