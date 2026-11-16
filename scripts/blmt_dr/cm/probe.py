"""Probe the obstruction to d_ell(r)=0.
For (r, ell): X = D o U on S_k (k = k_odd), Fitting S_k = im X^n (+) ker X^n.
Report: dims of ker U, ker X, gen.ker X; nilpotent components nu of D(M_{ell-1});
and h = nu / eta^{r ell} written in the 24z-normalisation (q-exponents 24m - r ell).
"""
import sys
sys.path.insert(0, '..')
from flint import nmod_poly, nmod_mat
from dlr import series_basis, trunc, pow_trunc, coeff, U, phi_r, express, euler

def setup(r, ell, extra=12):
    k = ((r + 1) // 2) * (ell - 1) if r % 2 else ((r + 2) // 2) * (ell - 1)
    nb_k = len([1 for c in range(k // 12 + 1) if any((k - 12 * c - 6 * b) % 4 == 0 for b in range((k - 12 * c) // 6 + 1))])
    P = nb_k + extra
    Bk = series_basis(k, ell, ell * ell * P + 10)
    Bl = series_basis(ell - 1, ell, ell * P + 10)
    Ph = phi_r(ell, r, ell * P + 10)
    Bk_low = [(c, trunc(b, P)) for c, b in Bk]
    D = lambda f: U(trunc(f * Ph, ell * P + 10), ell, P)
    X = lambda g: D(U(g, ell, ell * P + 10))
    cusp = [(c, b) for c, b in Bk if c >= 1]
    n = len(cusp)
    def coords(f):
        co, ok = express(f, Bk_low, ell, P)
        assert ok and co[0] == 0
        return co[1:]
    Acols = [coords(X(b)) for c, b in cusp]
    Ucols = []  # U on S_k as map S_k -> M_{ell-1}?? we only need kernel: U g as series to precision P
    for c, b in cusp:
        u = U(b, ell, P * ell)
        Ucols.append([coeff(u, i) for i in range(P * ell)])
    Dv = [coords(D(b)) for c, b in Bl]
    A = nmod_mat(n, n, [Acols[j][i] for i in range(n) for j in range(n)], ell)
    return dict(k=k, P=P, n=n, A=A, cusp=cusp, Dv=Dv, Ucols=Ucols, Bl=Bl, ell=ell, r=r)

def colspace(M):
    """basis (list of vectors) of column space"""
    R, rk = M.transpose().rref()
    return [[int(R[i, j]) for j in range(M.nrows())] for i in range(rk)]

def nullsp(M):
    N, d = M.nullspace()
    return [[int(N[i, j]) for i in range(M.ncols())] for j in range(d)]

def analyze(r, ell, verbose=True):
    S = setup(r, ell)
    A, n = S['A'], S['n']
    AN = A ** n
    im = colspace(AN)
    gk = nullsp(AN)
    kX = nullsp(A)
    Um = nmod_mat(len(S['Ucols'][0]), n, [S['Ucols'][j][i] for i in range(len(S['Ucols'][0])) for j in range(n)], ell)
    kU = nullsp(Um)
    # decompose D vectors
    basis = im + gk
    Bm = nmod_mat(n, n, [basis[j][i] for i in range(n) for j in range(n)], ell)
    Binv = Bm.inv()
    nil = []
    for v in S['Dv']:
        c = Binv * nmod_mat(n, 1, v, ell)
        cn = [int(c[i, 0]) for i in range(len(im), n)]
        w = [0] * n
        for a, g in zip(cn, gk):
            for i in range(n):
                w[i] = (w[i] + a * g[i]) % ell
        nil.append(w)
    nilspan = colspace(nmod_mat(n, len(nil), [nil[j][i] for i in range(n) for j in range(len(nil))], ell)) if nil else []
    return S, dict(dim_im=len(im), dim_genker=len(gk), dim_kerX=len(kX), dim_kerU=len(kU),
                   kerX=kX, kerU=kU, genker=gk, nilspan=nilspan)

def to_series(vec, S, prec):
    ell = S['ell']
    f = nmod_poly([0], ell)
    for a, (c, b) in zip(vec, S['cusp']):
        if a:
            f = f + trunc(b, prec) * nmod_poly([a], ell)
    return trunc(f, prec)

def h24(vec, S, prec):
    """nu / eta^{r ell}: returns dict exponent(24-normalised) -> coeff, exponents 24m - r*ell."""
    ell, r = S['ell'], S['r']
    f = to_series(vec, S, prec)
    inv = pow_trunc(euler(prec, ell), r * ell, prec)
    # divide: f / (q;q)^{r ell}
    from dlr import pgf
    invp = pow_trunc(pgf(prec, ell), r * ell, prec)
    g = trunc(f * invp, prec)
    return {24 * m - r * ell: coeff(g, m) for m in range(prec) if coeff(g, m)}

if __name__ == '__main__':
    r, ell = int(sys.argv[1]), int(sys.argv[2])
    S, R = analyze(r, ell)
    print(f"r={r} ell={ell} k={S['k']} dimS={S['n']} im={R['dim_im']} genker={R['dim_genker']} kerX={R['dim_kerX']} kerU={R['dim_kerU']} nil(D M)={len(R['nilspan'])}")
    for v in R['nilspan']:
        print(" nil vec coords:", v)
        print(" nu q-exp:", [coeff(to_series(v, S, S['P']), i) for i in range(S['P'])])
