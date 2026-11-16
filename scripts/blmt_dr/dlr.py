"""Independent computation of BLMT's d_ell(r) (Belmont-Lee-Musat-Trebat-Leder (5.2)),
with the X/Y convention fixed so that r=1 reproduces Boylan-Webb's d_ell.

Everything mod ell. D f = U(Phi^r f), Phi = eta(ell^2 z)/eta(z) (exact q-series, then reduced),
X g = D(U g)  (apply U first, then D).
Odd space: weight k = ((r+1)/2)(ell-1) (r odd) or ((r+2)/2)(ell-1) (r even).
S_odd = largest subspace of the cusp space S_k on which X is bijective = im X^N (Fitting), provided X(S_k) <= S_k.
d = min t : X^t D(M_{ell-1}) <= S_odd.
Modular forms mod ell are represented by an echelon basis E4^a E6^b Delta^c (leading q^c).
"""
import sys
from flint import nmod_poly, nmod_mat, nmod

def euler(prec, ell):
    """(q;q)_inf mod ell to precision prec (pentagonal number theorem)."""
    eu = [0] * prec
    eu[0] = 1
    k = 1
    while k * (3 * k - 1) // 2 < prec:
        sg = -1 if k % 2 else 1
        for g in (k * (3 * k - 1) // 2, k * (3 * k + 1) // 2):
            if g < prec:
                eu[g] = (eu[g] + sg) % ell
        k += 1
    return nmod_poly(eu, ell)

def pgf(prec, ell):
    """1/(q;q)_inf = sum p(n) q^n mod ell."""
    p = [0] * prec
    p[0] = 1
    pent = []
    k = 1
    while k * (3 * k - 1) // 2 < prec:
        sg = 1 if k % 2 else -1
        pent.append((k * (3 * k - 1) // 2, sg))
        pent.append((k * (3 * k + 1) // 2, sg))
        k += 1
    for n in range(1, prec):
        s_ = 0
        for g, sg in pent:
            if g > n:
                break
            s_ += sg * p[n - g]
        p[n] = s_ % ell
    return nmod_poly(p, ell)

def series_basis(k, ell, prec):
    """Echelon basis of M_k mod ell to precision prec: list of nmod_poly, element c has leading q^c."""
    # E4, E6, Delta as integer q-series mod ell
    def sigma(n, e):
        s = 0
        d = 1
        while d * d <= n:
            if n % d == 0:
                s += d ** e
                if d * d != n:
                    s += (n // d) ** e
            d += 1
        return s
    E4 = nmod_poly([1] + [240 * sigma(n, 3) % ell for n in range(1, prec)], ell)
    E6 = nmod_poly([1] + [(-504 * sigma(n, 5)) % ell for n in range(1, prec)], ell)
    E = euler(prec, ell)
    D = nmod_poly([0, 1], ell) * pow_trunc(E, 24, prec)
    D = trunc(D, prec)
    basis = []
    c = 0
    while 12 * c <= k:
        w = k - 12 * c
        ab = None
        for b in range(0, w // 6 + 1):
            if (w - 6 * b) % 4 == 0:
                ab = ((w - 6 * b) // 4, b)
                break
        if ab is None:
            c += 1
            continue
        a, b = ab
        f = pow_trunc(E4, a, prec)
        f = trunc(f * pow_trunc(E6, b, prec), prec)
        f = trunc(f * pow_trunc(D, c, prec), prec)
        basis.append((c, f))
        c += 1
    return basis

def trunc(f, n):
    cs = f.coeffs()[:n]
    return nmod_poly(cs if cs else [0], f.modulus())

def pow_trunc(f, e, n):
    r = nmod_poly([1], f.modulus())
    b = trunc(f, n)
    while e:
        if e & 1:
            r = trunc(r * b, n)
        e >>= 1
        if e:
            b = trunc(b * b, n)
    return r

def coeff(f, i):
    return int(f[i]) if i <= f.degree() else 0

def U(f, ell, outprec):
    return nmod_poly([coeff(f, ell * i) for i in range(outprec)], f.modulus())

def phi_r(ell, r, prec):
    """Phi^r = q^{r delta} prod(1-q^{ell^2 n})^r / prod(1-q^n)^r, mod ell, to precision prec."""
    delta = (ell * ell - 1) // 24
    E = euler(prec, ell)
    eu = [int(E[i]) if i <= E.degree() else 0 for i in range(prec)]
    Einv_r = pow_trunc(pgf(prec, ell), r, prec)
    big = [0] * prec
    for i, c in enumerate(eu):
        if i * ell * ell < prec:
            big[i * ell * ell] = c
    B = pow_trunc(nmod_poly(big, ell), r, prec)
    core = trunc(B * Einv_r, prec)
    sh = r * delta
    cs = [0] * sh + core.coeffs()
    return nmod_poly(cs[:prec] if len(cs) > 0 else [0], ell)

def express(f, basis, ell, check):
    """Coordinates of f in echelon basis (leading q^c). Returns (coords, residual_ok)."""
    g = f
    coords = []
    for c, b in basis:
        a = coeff(g, c)
        coords.append(a)
        if a:
            g = g - b * nmod_poly([a], ell)
            g = trunc(g, check)
    ok = all(coeff(g, i) == 0 for i in range(check))
    return coords, ok

def rank(rows, ell):
    if not rows:
        return 0
    M = nmod_mat(len(rows), len(rows[0]), [x for r_ in rows for x in r_], ell)
    return M.rank()

def d_ell(ell, r, verbose=False):
    k = ((r + 1) // 2) * (ell - 1) if r % 2 else ((r + 2) // 2) * (ell - 1)
    # dims
    nb_k = len([1 for c in range(k // 12 + 1) if any((k - 12 * c - 6 * b) % 4 == 0 for b in range((k - 12 * c) // 6 + 1))])
    P = nb_k + 12                     # output precision (with check margin)
    gprec = ell * ell * P + 10
    Bk = series_basis(k, ell, gprec)
    Bl = series_basis(ell - 1, ell, ell * P + 10)
    Ph_small = phi_r(ell, r, ell * P + 10)
    Bk_low = [(c, trunc(b, P)) for c, b in Bk]

    def D(f):
        return U(trunc(f * Ph_small, ell * P + 10), ell, P)

    def X(g):  # g given to precision >= ell^2 P
        return D(U(g, ell, ell * P + 10))

    cusp = [(c, b) for c, b in Bk if c >= 1]
    # matrix of X on cusp basis, in coordinates of full M_k basis
    Xcols = []
    allok = True
    for c, b in cusp:
        co, ok = express(X(b), Bk_low, ell, P)
        allok &= ok
        if co[0] != 0:
            allok = False  # image not cuspidal
        Xcols.append(co[1:])
    n = len(cusp)
    # D on M_{ell-1}
    Dvecs = []
    for c, b in Bl:
        co, ok = express(D(b), Bk_low, ell, P)
        allok &= ok
        if co[0] != 0:
            allok = False
        Dvecs.append(co[1:])
    if n == 0:
        return 0, allok, n
    A = nmod_mat(n, n, [Xcols[j][i] for i in range(n) for j in range(n)], ell)  # column j = X(b_j)
    AN = A ** n
    # S_odd = column space of A^n
    base = [[int(AN[i, j]) for i in range(n)] for j in range(n)]  # columns as rows
    rS = rank(base, ell)
    t = 0
    vecs = [list(v) for v in Dvecs]
    while t <= n + 1:
        if rank(base + vecs, ell) == rS:
            return t, allok, n
        # apply X
        newv = []
        for v in vecs:
            col = A * nmod_mat(n, 1, v, ell)
            newv.append([int(col[i, 0]) for i in range(n)])
        vecs = newv
        t += 1
    return None, allok, n

if __name__ == "__main__":
    rs = [int(x) for x in sys.argv[1].split(',')]
    lmax = int(sys.argv[2])
    from sympy import primerange
    for r in rs:
        out = []
        for ell in primerange(max(5, r + 5), lmax + 1):
            d, ok, n = d_ell(ell, r)
            out.append(f"{ell}:{d}{'' if ok else '!'}")
            print(f"r={r} ell={ell} dimS={n} d={d} consistent={ok}", flush=True)
