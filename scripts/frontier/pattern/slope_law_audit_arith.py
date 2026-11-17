# Audit of BL_SHARPNESS_PROOF 4.10: exact-arithmetic checks of Step 3, Step 7 (D1-D4), the k'=2
# endpoint count and the Wilson product.  Pure integer/rational arithmetic, no modular forms.
import sys
from fractions import Fraction as F
from math import ceil
from sympy import primerange

def cdiv(a, b):  # ceil(a/b), b>0
    return -((-a) // b)

# ---------------- Step 3 ----------------
def vbound(l, a, t, r):
    """Lemma H + integrality: integer lower bound for v(M_tr)."""
    m = min(t * l, l * (t - 1) + a - 1 - r)
    return max(0, cdiv(m, l + 1))

def step3(l, k, j, cp, extra=40):
    """Check every claim of Step 3 for lattice (k,j) with slope c' = cp. Returns list of failures."""
    a = k + 2 * j; J = k + j - 2
    lam = lambda r: cp * max(r - J, 0)
    fails = []
    T = J + extra
    for t in range(T + 1):
        for r in range(T + 1):
            sc = vbound(l, a, t, r) + lam(r) - lam(t)
            tail_r = r > J; tail_t = t > J
            if t < j:
                if not tail_r and sc < t: fails.append(('low', t, r, sc))
                if tail_r and not sc > t: fails.append(('lowtail', t, r, sc))
            else:
                if sc < j: fails.append(('high', t, r, sc))
                if (t > j or tail_t) and not sc > j: fails.append(('row>j', t, r, sc))
                if t == j and tail_r and not sc > j: fails.append(('rowj-tail', t, r, sc))
            if len(fails) > 3: return fails
    return fails

def step6_maps(l, k, j, cp, extra=40):
    """dK raises index by <=1; R has v(rho_t) >= l(t-1)/(l+1). Check lam_w(r+u) <= lam_K(r) + v-bound of
    the coefficient for every r and u in 0..1 (dK) and u>=0 (R)."""
    J = k + j - 2; JK = J - 1
    lw = lambda r: cp * max(r - J, 0); lK = lambda r: cp * max(r - JK, 0)
    bad = []
    for r in range(J + extra):
        for u in range(0, 2):          # dK: target index r+u, u<=1, coefficient integral
            for tgt in range(r + u + 1):
                if lw(tgt) > lK(r): bad.append(('dK', r, tgt))
        for u in range(0, extra):      # R: coefficient rho_u, target index <= r+u
            vr = F(l * max(u - 1, 0), l + 1)
            if lw(r + u) > lK(r) + vr: bad.append(('R', r, u))
    return bad[:3]

def min_cprime(l, k, j):
    """Smallest c' on a grid (step 1/(64(l+1))) in (1/(l+1), l/(l+1)) for which Step 3 holds."""
    lo = None
    for i in range(64 + 1, 64 * l):
        cp = F(i, 64 * (l + 1))
        if not step3(l, k, j, cp, extra=25):
            return cp
    return lo

# ---------------- dimensions ----------------
def dM(k):
    if k < 0 or k % 2: return 0
    return k // 12 + (0 if k % 12 == 2 else 1)
def dS(k):
    if k < 4: return 0
    return dM(k) - 1
def dimS0(k, l):  # dim S_k(Gamma0(l)), k>=2 even, l>=5 prime
    e2 = 1 + (-1 if l % 4 == 3 else 1); e3 = 1 + (-1 if l % 3 == 2 else 1)
    g = 1 + F(l + 1, 12) - F(e2, 4) - F(e3, 3) - 1
    if k == 2: return g
    return (k - 1) * (g - 1) + (F(k, 2) - 1) * 2 + e2 * (k // 4) + e3 * (k // 3)
def new(k, l): return dimS0(k, l) - 2 * dS(k)
def gr(a, t, l): return dM(a) if t == 0 else dM(a + t * (l - 1)) - dM(a + (t - 1) * (l - 1))

def dims_check(l):
    out = dict(D1=0, D2=0, D3=0, D4=0, bad=[])
    n = l - 1
    for k in range(4, l, 2):
        kp = l + 1 - k
        # D4 on the whole chain: dim gr^j(k+2j) = dS(k)+dM(kp), 0<=j... (j>=1)
        for j in range(1, kp):
            a = k + 2 * j
            out['D4'] += 1
            if gr(a, j, l) != dS(k) + dM(kp): out['bad'].append(('D4', l, k, j))
            if j >= 2:
                out['D1'] += 1
                if gr(a - 2, j - 1, l) != gr(a, j, l): out['bad'].append(('D1', l, k, j))
        out['D2'] += 1
        a = k + 2 * (kp - 1)
        if gr(a, kp - 1, l) != dS(k) + dM(kp): out['bad'].append(('D2', l, k))
        # D3: for w>2 vertex at index j: count and height of the slope list below j
        for j in range(1, kp):
            a = k + 2 * j; w = a - n
            if w <= 2: continue
            out['D3'] += 1
            d = sum(gr(a, t, l) for t in range(j)); H = sum(t * gr(a, t, l) for t in range(j))
            jj = j - w + 1; a2 = l + 1 - w
            assert a2 == k + 2 * jj
            N = new(w, l)
            c = dM(w) + N; h = F(w - 2, 2) * N
            if jj >= 1:
                c += dS(w); h += (w - 1) * dS(w)
                for t in range(jj):
                    g = gr(a2, t, l); c += g; h += (t + w - 1) * g
            if c != d or h != H: out['bad'].append(('D3', l, k, j, c, d, h, H))
    return out

def endpoint2(l):
    """k'=2: slope-0 count at weight 2 is dim S2(G0(l))+1 (E2*), must equal dim M_{l+1} = dim Fil^0."""
    return dimS0(2, l) + 1 == dM(l + 1)

def wilson(l):
    """u at j=k'-1 equals 1 mod l, for every even k>=4 (bol_product)."""
    bad = []
    for k in range(4, l, 2):
        kp = l + 1 - k
        num = den = 1
        for m in range(kp - 1):
            num = num * (-1 - m) % l; den = den * (k + m) % l
        if num * pow(den, -1, l) % l != 1: bad.append(k)
    return bad

if __name__ == '__main__':
    which = sys.argv[1]
    if which == 'step3':
        L = int(sys.argv[2]); cases = f3 = f6 = 0; worst = {}
        for l in primerange(5, L):
            # c' choices: just above (l-1)/(l+1), mid-window, just below l/(l+1), and 1/2+eps
            cps = [F(l - 1, l + 1) + F(1, 4 * (l + 1)), F(2 * l - 1, 2 * (l + 1)), F(l, l + 1) - F(1, 4 * (l + 1))]
            for k in range(4, l, 2):
                kp = l + 1 - k
                for j in range(0, kp):
                    for cp in cps:
                        cases += 1
                        f = step3(l, k, j, cp)
                        if f: f3 += 1; print('STEP3 FAIL', l, k, j, cp, f[:2])
                        g = step6_maps(l, k, j, cp) if j >= 1 else []
                        if g: f6 += 1; print('STEP6 MAP FAIL', l, k, j, cp, g[:2])
        print('step3 cases', cases, 'step3 fails', f3, 'step6-map fails', f6)
    elif which == 'mincp':
        for l in map(int, sys.argv[2].split(',')):
            worst = F(0)
            for k in range(4, l, 2):
                for j in range(0, l + 1 - k):
                    m = min_cprime(l, k, j); worst = max(worst, m)
            print('l', l, 'smallest grid c\' that works for all (k,j):', worst, float(worst), ' (l-1)/(l+1)=', float(F(l - 1, l + 1)))
    elif which == 'dims':
        lo, hi = int(sys.argv[2]), int(sys.argv[3]); tot = {}; bad = []
        for l in primerange(lo, hi):
            o = dims_check(l)
            for x in ('D1', 'D2', 'D3', 'D4'): tot[x] = tot.get(x, 0) + o[x]
            bad += o['bad']
        print('dims', lo, hi, tot, 'fails', len(bad), bad[:5])
    elif which == 'misc':
        hi = int(sys.argv[2])
        e2 = [l for l in primerange(5, hi) if not endpoint2(l)]
        wb = [l for l in primerange(5, min(hi, 3000)) if wilson(l)]
        print('k\'=2 count dimS2(G0(l))+1==dimM(l+1) fails for', e2[:10], 'of', len(list(primerange(5, hi))))
        print('Wilson u=1 fails for', wb[:10])

def cp_interval(l, k, j, extra=40):
    """Exact set of c' for which every Step-3 inequality holds: intersection of half-lines
    vb + c'*D (>= or >) thr, D = max(r-J,0)-max(t-J,0)."""
    a = k + 2 * j; J = k + j - 2
    lo, lo_strict, hi, hi_strict = F(-10**9), False, F(10**9), False
    for t in range(J + extra + 1):
        for r in range(J + extra + 1):
            vb = vbound(l, a, t, r); D = max(r - J, 0) - max(t - J, 0)
            conds = []
            if t < j:
                conds.append((t, r > J))           # (threshold, strict)
            else:
                conds.append((j, (t > j) or (t > J) or (t == j and r > J)))
            for thr, strict in conds:
                if D == 0:
                    if vb < thr or (strict and vb == thr): return None
                    continue
                b = F(thr - vb, D)
                if D > 0:   # c' >= b (strict: >)
                    if b > lo or (b == lo and strict): lo, lo_strict = b, strict
                else:       # c' <= b
                    if b < hi or (b == hi and strict): hi, hi_strict = b, strict
    return lo, lo_strict, hi, hi_strict
if __name__ == '__main__' and sys.argv[1] == 'interval':
    lo_, hi_ = int(sys.argv[2]), int(sys.argv[3])
    for l in primerange(lo_, hi_):
        LO = F(-10**9); HI = F(10**9); n = 0; empty = []
        for k in range(4, l, 2):
            for j in range(0, l + 1 - k):
                iv = cp_interval(l, k, j); n += 1
                if iv is None: empty.append((k, j)); continue
                LO = max(LO, iv[0]); HI = min(HI, iv[2])
        print('l', l, 'cases', n, 'Step-3 window for c\': lower', LO, '=', float(LO), ' upper', HI, '=', float(HI),
              ' doc window', float(F(l-1, l+1)), float(F(l, l+1)), 'empty-for', empty[:3], flush=True)
