"""Compare components of h (nil obstruction / eta^{r ell}) with theta^j of eta(24z)^s (and twists), via T_p class moves.
For each prime p<=50 (p != ell), build g_p(n) = h(p n) for n not divisible by p (the 'class c/p' part of T_p h),
and test g_p(n) == C * n^j * a_s(n) for eta(24z)^s, s in candidate list, j in 0..ell-2."""
import sys
sys.path.insert(0,'..')
from heck import hseries
from dlr import euler, pow_trunc, coeff
from sympy import isprime
r, ell, M = map(int, sys.argv[1:4])
slist = [int(x) for x in sys.argv[4].split(',')]
S,R,h,top = hseries(r,ell,M)
for s in slist:
    E = pow_trunc(euler(top//24+5, ell), s, top//24+5)
    a = {24*m + s: coeff(E,m) for m in range(top//24+5) if coeff(E,m)}   # eta(24z)^s
    for p in [1]:
        g = {n: h[p*n] for n in range(1, top//p) if (p*n) in h and (p==1 or n%p)}
        if not g: continue
        # need supports to be in a's class
        if not set(g) <= set(a) and len(set(g)-set(a))>0:
            continue
        for j in range(ell-1):
            C=None; ok=True; cnt=0
            for n in range(1, top//p):
                if (p>1 and n%p==0) or n%ell==0: continue
                x = g.get(n,0); y = a.get(n,0)*pow(n,j,ell)%ell
                if C is None and y: C = x*pow(y,-1,ell)%ell
                if C is None:
                    if x: ok=False;break
                    continue
                if x != C*y%ell: ok=False;break
                cnt+= (y!=0)
            if ok and C: print(f"r={r} ell={ell}: h(p n) [p={p}] == {C} * n^{j} * eta(24z)^{s} coeff  (checked {cnt} nonzero terms up to n<{top//p})")
