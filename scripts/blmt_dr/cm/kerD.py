import sys
sys.path.insert(0,'..')
from probe import setup, nullsp
from flint import nmod_mat
from dlr import coeff
from sympy import primerange
rs=[int(x) for x in sys.argv[1].split(',')]; l0=int(sys.argv[2]); l1=int(sys.argv[3])
for r in rs:
  for ell in primerange(max(l0,r+5), l1+1):
    S=setup(r,ell); n=S['n']; Dv=S['Dv']; m=len(Dv)
    Dm = nmod_mat(n, m, [Dv[j][i] for i in range(n) for j in range(m)], ell)
    ks = nullsp(Dm)
    for v in ks:
        # f = sum v_c * basis_c of M_{ell-1} (echelon, leading q^c)
        f=None
        for a,(c,b) in zip(v,S['Bl']):
            if a: f = b*a if f is None else f + b*a
        print(f"r={r} ell={ell}: ker D vector coords(E-basis lead q^c)={v}  f q-exp={[coeff(f,i) for i in range(8)]}")
