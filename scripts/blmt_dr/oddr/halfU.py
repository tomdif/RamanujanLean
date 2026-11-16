"""Rank of U_{ell^2} mod ell on S_r := S_{(ell-r-1)/2}(SL2Z, nu_eta^{-r ell}) = eta^{-s} S_{k'}, s = r*ell mod 24,
k' = (ell - r - 1 + s)/2.  (Odd-r analogue of Theorem A; X-bar restricted to V_r = Delta^{(r ell - s)/24} S_{k'} is U_{ell^2}.)
Basis H_i = Delta^i E4^a E6^b * P^s (P = 1/(q;q)), coefficient of q^m <-> a(24m - s).
U_{ell^2}: b(24m-s) = a(ell^2 (24m-s)) = coeff of q^{(ell^2(24m-s)+s)/24}."""
import sys
from flint import nmod_poly, nmod_mat
sys.path.insert(0, '..')
from dlr import euler, pgf, pow_trunc, trunc, coeff

def sig(n, e):
    s = 0; d = 1
    while d * d <= n:
        if n % d == 0:
            s += d ** e
            if d * d != n: s += (n // d) ** e
        d += 1
    return s

def run(r, ell):
    s = (r * ell) % 24
    kp = (ell - r - 1 + s) // 2
    assert kp % 2 == 0
    cs = [c for c in range(1, kp // 12 + 1) if any((kp - 12 * c - 6 * b) % 4 == 0 for b in range((kp - 12 * c) // 6 + 1))]
    d = len(cs)
    extra = 4
    M = (ell * ell * (24 * (d + extra) - s) + s) // 24 + 2
    # sieve sigma
    s3 = [0] * M; s5 = [0] * M
    for dd in range(1, M):
        a3 = pow(dd, 3, ell); a5 = pow(dd, 5, ell)
        for m in range(dd, M, dd):
            s3[m] += a3; s5[m] += a5
    E4 = nmod_poly([1] + [240 * s3[n] % ell for n in range(1, M)], ell)
    E6 = nmod_poly([1] + [(-504 * s5[n]) % ell for n in range(1, M)], ell)
    D = trunc(nmod_poly([0, 1], ell) * pow_trunc(euler(M, ell), 24, M), M)
    Ps = pow_trunc(pgf(M, ell), s, M)
    idx = [(ell * ell * (24 * m - s) + s) // 24 for m in range(1, d + extra + 1)]
    rows = []
    low = []
    for c in cs:
        w = kp - 12 * c
        b = next(b for b in range(w // 6 + 1) if (w - 6 * b) % 4 == 0); a = (w - 6 * b) // 4
        H = trunc(trunc(trunc(pow_trunc(D, c, M) * pow_trunc(E4, a, M), M) * pow_trunc(E6, b, M), M) * Ps, M)
        rows.append([coeff(H, i) for i in idx])
        low.append([coeff(H, m) for m in range(1, d + extra + 1)])
    # U-image coefficient vectors (length d+extra) must lie in span(low); rank of U = rank of rows
    Mu = nmod_mat(rows, ell)
    Ml = nmod_mat(low, ell)
    both = nmod_mat(rows + low, ell)
    return s, kp, d, Mu.rank(), Ml.rank(), both.rank()

if __name__ == "__main__":
    for tok in sys.argv[1:]:
        r, ell = map(int, tok.split(':'))
        s, kp, d, ru, rl, rb = run(r, ell)
        print(f"r={r} ell={ell} s={s} k'={kp} dim={d} rank U_ell^2={ru} (basis rank {rl}, stable={rb==rl}) -> {'SINGULAR' if ru < d else 'invertible'}", flush=True)
