"""Integer q-expansions of eta^a * E4^i E6^j (24z-normalised) and CM test: fraction of nonzero coeffs
at n whose (2,3)-free part is not a norm from Q(i) / Q(sqrt-3)."""
import sys
from sympy import factorint, divisor_sigma
def series(a, i, j, N):
    M = N//24 + 2
    eu=[0]*M; eu[0]=1; k=1
    while k*(3*k-1)//2 < M:
        sg=-1 if k%2 else 1
        for g in (k*(3*k-1)//2, k*(3*k+1)//2):
            if g<M: eu[g]+=sg
        k+=1
    def mul(A,B):
        C=[0]*M
        for x,u in enumerate(A):
            if u:
                for y in range(M-x):
                    if B[y]: C[x+y]+=u*B[y]
        return C
    P=[1]+[0]*(M-1)
    for _ in range(a): P=mul(P,eu)
    E4=[1]+[240*int(divisor_sigma(n,3)) for n in range(1,M)]
    E6=[1]+[-504*int(divisor_sigma(n,5)) for n in range(1,M)]
    for _ in range(i): P=mul(P,E4)
    for _ in range(j): P=mul(P,E6)
    return {a+24*m: P[m] for m in range(M) if P[m]}
def norm_ok(n,K):
    for p,e in factorint(n).items():
        if p in (2,3): continue
        if K=='i' and p%4==3 and e%2: return False
        if K=='3' and p%3==2 and e%2: return False
    return True
if __name__ == "__main__":
  for spec in sys.argv[1:]:
    a,i,j = map(int, spec.split(','))
    S = series(a,i,j,6000)
    nz=list(S)
    print(f"eta^{a} E4^{i} E6^{j}: weight {a//2+4*i+6*j}, #nz={len(nz)}, nonQi={sum(not norm_ok(n,'i') for n in nz)}, nonQ3={sum(not norm_ok(n,'3') for n in nz)}")
