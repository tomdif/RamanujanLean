"""For each (r, ell): d (via Fitting), dim S, dim S_odd, dim nil-span of D(M_{ell-1}), and CM test on
each nil vector h = nu/eta^{r ell}: fraction of nonzero coeffs at n not a norm from Q(i) / Q(sqrt-3)."""
import sys, time
sys.path.insert(0,'..')
from probe import analyze
from heck import hseries
from sympy import factorint, primerange
def is_norm(n, K):
    for p,e in factorint(n).items():
        if p in (2,3): continue
        if K=='i' and p%4==3 and e%2: return False
        if K=='3' and p%3==2 and e%2: return False
    return True
def dval(S,R):
    from flint import nmod_mat
    return None
rs=[int(x) for x in sys.argv[1].split(',')]; lmin=int(sys.argv[2]); lmax=int(sys.argv[3]); M=int(sys.argv[4]) if len(sys.argv)>4 else 400
for r in rs:
    for ell in primerange(max(lmin, r+5), lmax+1):
        t=time.time()
        S,R = analyze(r,ell)
        out=f"r={r} ell={ell} ({ell%12} mod 12) dimS={S['n']} dimSodd={R['dim_im']} genker={R['dim_genker']} kerX={R['dim_kerX']} kerU={R['dim_kerU']} nil={len(R['nilspan'])}"
        for w in range(len(R['nilspan'])):
            _,_,h,top = hseries(r,ell,M,w)
            nz=[n for n in h]
            fi=sum(not is_norm(n,'i') for n in nz); f3=sum(not is_norm(n,'3') for n in nz)
            out+=f" | h{w}: class {min(nz)%24} lead {min(nz)} nonQi={fi}/{len(nz)} nonQ3={f3}/{len(nz)}"
        print(out+f" [{time.time()-t:.1f}s]", flush=True)
