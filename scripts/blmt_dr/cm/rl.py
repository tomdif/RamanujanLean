"""BLMT r_ell(r) = rank of stabilised Omega^odd(r,1) = dim span{X^j D(1) : j >= n} (mod ell), plus d.
Used to test BLMT's remark (ell <= 29, r_ell(r)=1 => d=0)."""
import sys
sys.path.insert(0,'..')
from probe import setup, colspace
from flint import nmod_mat
from dlr import d_ell
pairs=[tuple(map(int,p.split(':'))) for p in sys.argv[1:]]
for r,ell in pairs:
    S=setup(r,ell); A=S['A']; n=S['n']
    # D(1): E_{ell-1} is the c=0 basis element of M_{ell-1} (constant term 1, == 1 mod ell)
    from dlr import phi_r, U, trunc, express, series_basis
    P=S['P']; Ph=phi_r(ell,r,ell*P+10)
    D1=U(trunc(Ph, ell*P+10), ell, P)
    Bk=[(c,trunc(b,P)) for c,b in series_basis(S['k'],ell,P)]
    co,ok=express(D1,Bk,ell,P); assert ok and co[0]==0
    v = nmod_mat(n,1,co[1:],ell)
    w = (A**n)*v
    vecs=[]
    for j in range(n+1):
        vecs.append([int(x) for x in w.entries()]); w=A*w
    rl = nmod_mat(len(vecs), n, [x for row in vecs for x in row], ell).rank()
    d,ok,_ = d_ell(ell,r)
    print(f"r={r} ell={ell}: r_ell(r)={rl} dimS_odd={len(colspace(A**n))} d={d}", flush=True)
