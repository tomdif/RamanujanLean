import sys
from sympy import Rational, divisor_sigma
sys.argv=[None]+sys.argv[1:]
exec(open('mockid.py').read().split("# basis of M_{ell-3}")[0].replace("ell = int(sys.argv[1]); NN = int(sys.argv[2])","ell=int(sys.argv[1]); NN=int(sys.argv[2])"))
def aplus(n):   # n = exponent numerator (24ths), class -2
    if (n+2)%24: return 0
    m=(n+2)//24
    if m<0 or m>=M: return None
    return Rational(F[m]) / Rational(n,24)**4 if n!=0 else None
for chi in (1,-1):
    Hc=[]
    for m in range(0, 12):
        n=-2*ell+24*m
        v=aplus(ell*n) if n>0 else 0
        if v is None: break
        if n % ell == 0 and n!=0: v += chi*Rational(1,ell**4)*aplus(n//ell)
        if n == -2*ell: v = chi*Rational(1,ell**4)*aplus(-2)
        Hc.append(v)
    # multiply by eta^{2 ell}: should give a holomorphic weight ell-3 level-1 form: check vs basis via first coefficients
    E=eta_pow(2*ell, len(Hc))
    G=[sum(Hc[i]*E[j-i] for i in range(j+1)) for j in range(len(Hc))]
    G=[x/G[0] for x in G]
    print("chi",chi," H*eta^{2l} normalised:", [float(x) for x in G[:8]])
