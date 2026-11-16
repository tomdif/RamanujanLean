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
def conj(al):
    a,b=al
    return ((a)%ell,(-b)%ell) if K=='i' else ((a-b)%ell,(-b)%ell)
data=[]
for p in range(5, top//n0):
    if not isprime(p) or p%mod!=1 or p==ell: continue
    lam = h.get(n0*p,0)*pow(h[n0],-1,ell)%ell
    al=None
    for a in range(0,80):
        for b in range(-80,81):
            if (K=='i' and a*a+b*b==p) or (K!='i' and a*a-a*b+b*b==p): al=(a,b);break
        if al: break
    data.append((p,al,lam))
print("lambda_p, p = 1 mod",mod,":",[(p,l) for p,_,l in data[:12]])
units = [(1,0),(0,1),(ell-1,0),(0,ell-1)] if K=='i' else [(1,0),(0,1),(ell-1,ell-1),(ell-1,0),(0,ell-1),(1,1)]
sols=[]
for e in range(ell*ell-1):
    ok=True
    for p,al,lam in data:
        f=False
        for u in units:
            x=mul((al[0]%ell,al[1]%ell),u); y=conj(x)
            s=pw(x,e); t=pw(y,e)
            if ((s[0]+t[0])%ell,(s[1]+t[1])%ell)==(lam,0): f=True;break
        if not f: ok=False;break
    if ok: sols.append(e)
print("e solutions (any unit per prime):", sols, " ell^2-1 =", ell*ell-1, " ell+1 =", ell+1)
