import sys
from sympy import primerange
from halfU import run
for r in map(int, sys.argv[1].split(',')):
    sing = []
    for ell in primerange(r + 6, int(sys.argv[2]) + 1):
        s, kp, d, ru, rl, rb = run(r, ell)
        assert rl == d and rb == rl
        if ru < d: sing.append((ell, d - ru))
    print(f"r={r}: primes {r+6}..{sys.argv[2]} with U_ell^2 singular on S_r: {sing}", flush=True)
