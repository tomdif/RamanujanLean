import sys, array
from math import gcd
N=4000000
res={13:6,17:6,19:10,23:5}
for l in (13,17,19,23):
    p=array.array('I'); p.frombytes(open(f'{sys.argv[1]}/p{l}.bin','rb').read())
    M4=l**4
    for m in (1,2,3):
        pairs=[]
        for n in range(1,10**7):
            if (l**m*n+1)%24: continue
            big=(l**(m+2)*n+1)//24
            if big>N: break
            pairs.append((p[big],p[(l**m*n+1)//24]))
        mod=l**m
        # find kappa mod l^m from a pair with unit small value
        kap=None
        for A,B in pairs:
            if B%l: kap=A*pow(B,-1,mod)%mod; break
        ok = kap is not None and all((A-kap*B)%mod==0 for A,B in pairs)
        # minimality: is there c mod l^(m+1) with A≡cB for all pairs?  (only testable if m+1<=4)
        mod1=l**(m+1); fail=None
        if m+1<=4:
            c1=None
            for A,B in pairs:
                if B%l: c1=A*pow(B,-1,mod1)%mod1; break
            fail = c1 is None or not all((A-c1*B)%mod1==0 for A,B in pairs)
        print(f"l={l} m={m} #n={len(pairs)} kappa mod l^m={kap} (mod l: {None if kap is None else kap%l}, claimed {res[l]}) holds mod l^m: {ok}  fails mod l^(m+1): {fail}")
