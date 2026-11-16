# Direct L(1),L(3),L(5) from p_r (independent C partition code), then
# (a) check operator X maps direct L(3) to direct L(5);  (b) generate L(7..) with X and test L(1) in span{L(3),L(5),...}.
import sys, array, subprocess
from flint import nmod_poly, nmod_mat
from dlr import phi_r, U, trunc
r, ell, P = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
Q = ell*ell*P + 20          # precision needed to apply X and get P coefficients
N = (ell**5 * 24 * Q // (ell*ell) + r)//24 + 10   # direct L(b) to precision Q/ell^2*... see below
# direct L(b) precision: we need L(3) to precision Q (to apply X), and L(5) to P.
def need(b, prec): return (ell**b * 24 * prec + r)//24 + 10
N = max(need(3, Q), need(5, P), need(1, P))
print("N =", N, flush=True)
subprocess.run(['./pmod', str(N), str(ell), f'pq{ell}.bin'], check=True)
p = array.array('I'); p.frombytes(open(f'pq{ell}.bin','rb').read())
pp = nmod_poly(list(p), ell); pr = pp
for _ in range(r-1): pr = nmod_poly((pr*pp).coeffs()[:N+1], ell)
def c(f,i): return int(f[i]) if i <= f.degree() else 0
def etaLr(prec):
    eu=[0]*(prec+1); eu[0]=1; k=1
    while k*(3*k-1)//2 <= prec:
        s=-1 if k%2 else 1
        for g in (k*(3*k-1)//2, k*(3*k+1)//2):
            if g<=prec: eu[g]=(eu[g]+s)%ell
        k+=1
    E = nmod_poly(eu, ell); Er = nmod_poly([1], ell)
    for _ in range(r): Er = trunc(Er*E, prec+1)
    out=[0]*(prec+1)
    for i in range(prec+1):
        if i*ell<=prec: out[i*ell]=c(Er,i)
    return nmod_poly(out, ell)
def L(b, prec):
    S=[]
    for m in range(prec+1):
        n=24*m-r*ell; num=ell**b*n+r
        S.append(c(pr,num//24) if n>=0 and num%24==0 else 0)
    return trunc(nmod_poly(S,ell)*etaLr(prec), prec)
L1, L3Q, L5 = L(1,P), L(3,Q), L(5,P)
Ph = phi_r(ell, r, ell*P+20)
def X(g):  # g to precision >= ell^2 P
    u = U(g, ell, ell*P+20)
    return U(trunc(u*Ph, ell*P+20), ell, P)
XL3 = X(L3Q)
vec = lambda f: [c(f,i) for i in range(P)]
print("operator X(L3) == direct L5 :", vec(XL3) == vec(L5), flush=True)
# generate later terms with the operator, working in coefficient space of precision Q for iteration:
later = [vec(L(3,P)), vec(L5)]
# further terms: need L5 to precision Q to keep iterating; instead iterate X on the M_k basis via dlr
from dlr import series_basis, express
k = ((r+1)//2)*(ell-1) if r%2 else ((r+2)//2)*(ell-1)
B = series_basis(k, ell, ell*ell*P+20)
Blow = [(cc, trunc(b, P)) for cc, b in B]
co5, ok = express(L5, Blow, ell, P)
print("L5 in M_k mod ell:", ok, flush=True)
# X matrix on M_k basis
cols = []
for cc, b in B:
    co, ok2 = express(X(b), Blow, ell, P); cols.append(co)
n = len(B)
A = nmod_mat(n, n, [cols[j][i] for i in range(n) for j in range(n)], ell)
v = nmod_mat(n, 1, co5, ell)
coordsLater = [co5]
co3, _ = express(L(3,P), Blow, ell, P); coordsLater.insert(0, co3)
for _ in range(2*n):
    v = A*v; coordsLater.append([int(v[i,0]) for i in range(n)])
co1, ok1 = express(L1, Blow, ell, P)
rk = lambda rows: nmod_mat(len(rows), n, [x for row in rows for x in row], ell).rank()
print("L1 in M_k:", ok1, " rank later =", rk(coordsLater), " rank with L1 =", rk(coordsLater+[co1]),
      " => L(1) in Lambda(3):", rk(coordsLater)==rk(coordsLater+[co1]))
