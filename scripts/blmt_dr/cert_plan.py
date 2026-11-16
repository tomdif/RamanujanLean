# Compute the BLMT r-colored chain mod ell via Frobenius reduction, in E4/Delta monomial bases.
import sys
r, ell = int(sys.argv[1]), int(sys.argv[2])
delta = (ell*ell-1)//24; R = r*delta; s, t = divmod(R, ell)
k = ((r+1)//2)*(ell-1) if r % 2 else ((r+2)//2)*(ell-1)
kh = k - 12*s
d = ell*((12*t+k)//12)
print(f"r={r} ell={ell} delta={delta} rdelta={R} s={s} t={t} k={k} kh={kh} d={d}")
p = ell
def mul(a,b):
    out=[0]*(d+1)
    for i,x in enumerate(a):
        if x==0: continue
        for j in range(0, d+1-i):
            out[i+j]=(out[i+j]+x*b[j])%p
    return out
def pw(a,n):
    o=[1]+[0]*d
    for _ in range(n): o=mul(o,a)
    return o
def sig3(n): return sum(x**3 for x in range(1,n+1) if n%x==0)
E4=[1]+[240*sig3(n)%p for n in range(1,d+1)]
eu=[0]*(d+1); eu[0]=1; m=1
while m*(3*m-1)//2<=d:
    sg=-1 if m%2 else 1
    for g in (m*(3*m-1)//2, m*(3*m+1)//2):
        if g<=d: eu[g]=(eu[g]+sg)%p
    m+=1
D=[0]+pw(eu,24)[:d]
def mono(j,w):  # Delta^j E4^((w-12j)/4)
    a=(w-12*j)//4; assert 4*a+12*j==w
    return mul(pw(D,j),pw(E4,a))
def basis(w, cusp):
    js=[j for j in range(1 if cusp else 0, w//12+1) if (w-12*j)%4==0]
    return js,[mono(j,w) for j in js]
def U(a,prec): return [a[ell*n] for n in range(prec+1)]
def solve(target, B, js):
    # B[i] has leading term q^js[i] (echelon); solve target = sum y_i B[i] using coeffs 0..max
    y=[0]*len(B); tg=target[:]
    for i in sorted(range(len(B)), key=lambda i: js[i]):
        c=tg[js[i]]*pow(B[i][js[i]],-1,p)%p
        y[i]=c
        tg=[(x-c*b)%p for x,b in zip(tg,B[i][:len(tg)])]
    assert all(x==0 for x in tg), "not in span"
    return y
def comb(y,B): 
    o=[0]*(d+1)
    for c,b in zip(y,B): o=[(x+c*z)%p for x,z in zip(o,b)]
    return o
jh,Bh=basis(kh,False); jk,Bk=basis(k,True)
Dt=pw(D,t); Ds=pw(D,s)
nh=d//ell
# L1 = Ds * U(Dt)
h1=solve(U(Dt,nh)[:nh+1], [b[:nh+1] for b in Bh], jh); print("h1",h1)
g1=mul(Ds,comb(h1,Bh))
g2=solve(U(g1,nh), [b[:nh+1] for b in Bk], jk); print("g2",g2)
G2=comb(g2,Bk)
h3=solve(U(mul(Dt,G2),nh), [b[:nh+1] for b in Bh], jh); print("h3",h3)
g3=mul(Ds,comb(h3,Bh))
g4=solve(U(g3,nh), [b[:nh+1] for b in Bk], jk); print("g4",g4)
G4=comb(g4,Bk)
h5=solve(U(mul(Dt,G4),nh), [b[:nh+1] for b in Bh], jh); print("h5",h5)
# c with h5 = c h3
c=None
for a,b in zip(h5,h3):
    if b: c=a*pow(b,-1,p)%p; break
print("c",c, "h5==c*h3", [c*x%p for x in h3]==h5)
print("g1 coeffs",g1[:12]); print("g3 coeffs",g3[:12])
for n1 in range(1,12):
    for n2 in range(n1+1,12):
        if (g1[n1]*g3[n2]-g1[n2]*g3[n1])%p: print("minor",n1,n2); break
    else: continue
    break
