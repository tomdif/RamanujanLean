"""Prediction for even r: target space T_r(ell) = S_{r/2+4}(SL2Z, v_eta^{-s}), s = r*ell mod 24,
realised as eta^a * M_{w-a/2}(SL2Z), a = (24 - s) % 24 (a=0: cusp forms S_w).
Predict d_ell(r) >= 1  <=>  U_{ell^2} (== T_{ell^2} mod ell, weight >= 2) is singular mod ell on T_r(ell).
Prints dim T, rank of U_{ell^2} mod ell, and the prediction."""
import sys
sys.path.insert(0, '..')
from flint import nmod_poly, nmod_mat
from dlr import series_basis, euler, pow_trunc, trunc, coeff
from sympy import primerange

def target_basis(r, ell, prec):
    w = r // 2 + 4
    s = (r * ell) % 24
    a = (24 - s) % 24
    wg = w - a // 2
    if wg < 0 or wg == 2 or (wg % 2): return a, []
    B = series_basis(wg, ell, prec) if wg > 0 else [(0, nmod_poly([1], ell))]
    if a == 0:
        B = [(c, b) for c, b in B if c >= 1]
        return a, B
    E = pow_trunc(euler(prec, ell), a, prec)
    return a, [(c, trunc(b * E, prec)) for c, b in B]   # leading m = c (exponent a + 24c)

def analyse(r, ell, extra=6):
    w = r // 2 + 4
    s = (r * ell) % 24
    a = (24 - s) % 24
    n = None
    a_, B0 = target_basis(r, ell, 10)
    n = len(B0)
    if n == 0: return dict(s=s, a=a, dim=0, rank=0, sing=False)
    P = max(c for c, _ in B0) + extra
    prec = (ell * ell * (a + 24 * P) - a) // 24 + 2
    a_, B = target_basis(r, ell, prec)
    cols = []
    for c, b in B:
        u = [coeff(b, (ell * ell * (a + 24 * m) - a) // 24) for m in range(P)]
        # express u in echelon basis (leading index c)
        g = list(u); co = []
        for c2, b2 in B:
            x = g[c2]; co.append(x)
            if x:
                for i in range(P): g[i] = (g[i] - x * coeff(b2, i)) % ell
        assert all(v == 0 for v in g), "U_{l^2} image not in space?"
        cols.append(co)
    M = nmod_mat(n, n, [cols[j][i] for i in range(n) for j in range(n)], ell)
    rk = M.rank()
    return dict(s=s, a=a, dim=n, rank=rk, sing=rk < n)

if __name__ == '__main__':
    rs = [int(x) for x in sys.argv[1].split(',')]; l0, l1 = int(sys.argv[2]), int(sys.argv[3])
    for r in rs:
        hits = []
        for ell in primerange(max(l0, r + 5), l1 + 1):
            R = analyse(r, ell)
            if R['sing']: hits.append(ell)
            if len(sys.argv) > 4: print(r, ell, R, flush=True)
        print(f"r={r}: predicted d>=1 at ell in [{max(l0,r+5)},{l1}]: {hits}", flush=True)
