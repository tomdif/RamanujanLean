"""Check nil obstruction h = nu/eta^{r ell} equals c * theta^{ell-3-r/2} T for T = eta^a E4^i E6^j (24z-normalised)."""
import sys
sys.path.insert(0,'..')
from heck import hseries
from cmcheck import series
r,ell,a,i,j = map(int, sys.argv[1:6])
S,R,h,top = hseries(r,ell,600)
T = series(a,i,j, top)
e = ell-3-r//2
C=None; ok=True; cnt=0
for n in range(1, top):
    x = h.get(n,0); y = (T.get(n,0)*pow(n,e,ell))%ell
    if C is None and y: C = x*pow(y,-1,ell)%ell
    if C is not None and x != C*y%ell: ok=False; break
    cnt += (y!=0)
print(f"r={r} ell={ell}: h == {C} * theta^{e} (eta^{a} E4^{i} E6^{j}) on {cnt} nonzero coeffs: {ok}")
