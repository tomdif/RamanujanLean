import sys
sys.path.insert(0,'..')
from heck import hseries
from sympy import isprime
r, ell, M, K = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
mod = int(sys.argv[5]) if len(sys.argv)>5 else 12
S,R,h,top = hseries(r,ell,M)
n0=min(h)
def mul(x,y):
    a,b=x; c,d=y
    if K=='i': return ((a*c-b*d)%ell, (a*d+b*c)%ell)
    return ((a*c - b*d)%ell, (a*d+b*c - b*d)%ell)
def pw(x,e):
    res=(1,0)
    while e:
        if e&1: res=mul(res,x)
        x=mul(x,x); e>>=1
    return res
def tr(z):  # z + z^ell
    t=pw(z,ell); return ((z[0]+t[0])%ell,(z[1]+t[1])%ell)
# 24th roots of unity in F_{ell^2}
allel=[(a,b) for a in range(ell) for b in range(ell) if (a,b)!=(0,0)]
mu=[z for z in allel if pw(z,24)==(1,0)]
data=[]
for p in range(5, top//n0):
    if not isprime(p) or p%mod!=1 or p==ell: continue
    lam = h.get(n0*p,0)*pow(h[n0],-1,ell)%ell
    al=None
    for a in range(0,80):
        for b in range(-80,81):
            if (K=='i' and a*a+b*b==p) or (K!='i' and a*a-a*b+b*b==p): al=(a%ell,b%ell);break
        if al: break
    data.append((p,al,lam))
sols=[]
for e in range(ell*ell-1):
    ok=True
    for p,al,lam in data:
        ae=pw(al,e)
        if not any(tr(mul(z,ae))==(lam,0) for z in mu): ok=False;break
    if ok: sols.append(e)
print(f"r={r} ell={ell} K={K}: #primes={len(data)}; e with lam_p=Tr(zeta*alpha^e), zeta in mu24:", sols, " (ell+1=%d, ell-1=%d)"%(ell+1,ell-1))
