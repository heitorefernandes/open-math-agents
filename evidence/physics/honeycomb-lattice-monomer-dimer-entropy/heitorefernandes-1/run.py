"""Certified rigorous enclosure for the monomer-dimer entropy of the honeycomb lattice h_hc.
https://lefttosolve.com/physics/p/honeycomb-lattice-monomer-dimer-entropy

Method (zero floating-point trust in the certification):
1. Lower bound h_hc >= (ln rho(M_22) - ln rho(M_20)) / 4 via log-convexity of
   Z(2r, 2k) = Tr((A_k A_k^T)^r) in r (since T_k = A_k A_k^T is real symmetric PSD)
   and Perron-Frobenius for the strictly positive horizontal transfer matrix M_{2r} = U_r V_r.
2. Upper bound h_hc <= ln rho(B_20) / 40 via Ruozzi (2012) / Csikvari (2016) q-cover
   submultiplicativity Z(2r, 2kq) <= Z(2r, 2k)^q for the bipartite honeycomb torus,
   where B_k = P_k A_k is real symmetric with all entries >= 1 and rho(T_k) = rho(B_k)^2.
3. Exact 4-limb (base 2^24) integer Collatz-Wielandt eigenvector certification of
   rho(M_20), rho(M_22), and rho(B_20) with explicit int64 overflow assertions,
   followed by exact rational artanh logarithm bounds with proved remainder tails.

Prints ONE JSON line last: {"interval": ["lo", "hi"]} with exact decimal strings.
"""
import json
from fractions import Fraction
import numpy as np

BASE_BITS = 24
BASE = 1 << BASE_BITS
BASE_MASK = BASE - 1
LIMB_LIMIT = 1 << 60


def norm_limbs(limbs):
    """Carry-normalize a list of nonnegative int64 limbs in base 2^24."""
    out = [x.copy() for x in limbs]
    for i in range(len(out)):
        assert int(out[i].min()) >= 0, "negative limb"
        assert int(out[i].max()) < LIMB_LIMIT, "int64 overflow risk"
        if i + 1 < len(out):
            carry = out[i] >> BASE_BITS
            out[i] &= BASE_MASK
            out[i + 1] += carry
        else:
            carry = out[i] >> BASE_BITS
            if int(carry.max()) > 0:
                out[i] &= BASE_MASK
                out.append(carry)
    return out


def apply_U_limb(r, v):
    """Exact int64 action of U_r (Kronecker power of 4x4 single-column matrix E) on one limb."""
    N = 1 << (2 * r)
    x = v.copy()
    for t in range(r):
        X = x.reshape(1 << (2 * (r - 1 - t)), 4, 1 << (2 * t))
        x0, x1, x2, x3 = X[:, 0, :], X[:, 1, :], X[:, 2, :], X[:, 3, :]
        y0 = 2 * x0 + x1 + x2 + x3
        y1 = x0 + x2
        y2 = x0 + x1
        y3 = x0.copy()
        x = np.stack((y0, y1, y2, y3), axis=1).reshape(N)
    assert int(x.min()) >= 0 and int(x.max()) < LIMB_LIMIT
    return x


def apply_M_limbs(r, limbs):
    """Exact multi-limb integer action of M_{2r} = U_r V_r."""
    half = 1 << (2 * r - 1)
    # Apply V_r = L U_r R (where R right-rotates the 2r-bit index by 1, L is its inverse)
    v_limbs = []
    for lm in limbs:
        vr = lm.reshape(half, 2).T.reshape(-1)
        ur = apply_U_limb(r, vr)
        v_limbs.append(ur.reshape(2, half).T.reshape(-1))
    v_limbs = norm_limbs(v_limbs)
    # Apply U_r
    u_limbs = [apply_U_limb(r, lm) for lm in v_limbs]
    return norm_limbs(u_limbs)


def apply_A_limbs(k, limbs):
    """Exact multi-limb integer action of vertical row transfer matrix A_k (2^k states)."""
    N = 1 << k
    nL = len(limbs)

    def sweep(wrap):
        if wrap == 0:
            f0 = [lm.copy() for lm in limbs]
            f1 = [np.zeros(N, dtype=np.int64) for _ in range(nL)]
        else:
            f0 = [np.zeros(N, dtype=np.int64) for _ in range(nL)]
            f1 = [lm.copy() for lm in limbs]
        for t in range(k):
            s = (1 << (k - 1 - t), 2, 1 << t)
            nf0, nf1 = [], []
            for idx in range(len(f0)):
                F0 = f0[idx].reshape(s)
                F1 = f1[idx].reshape(s)
                s0, s1 = F0[:, 0, :], F0[:, 1, :]
                r0, r1 = F1[:, 0, :], F1[:, 1, :]
                a1 = s0 + s1
                b0 = s0 + r0
                a0 = a1 + b0 + r1
                b1 = s0.copy()
                nf0.append(np.stack((a0, a1), axis=1).reshape(N))
                nf1.append(np.stack((b0, b1), axis=1).reshape(N))
            f0, f1 = nf0, nf1
            if (t + 1) % 7 == 0 or t == k - 1:
                f0 = norm_limbs(f0)
                f1 = norm_limbs(f1)
                while len(f0) < len(f1):
                    f0.append(np.zeros(N, dtype=np.int64))
                while len(f1) < len(f0):
                    f1.append(np.zeros(N, dtype=np.int64))
        return f0 if wrap == 0 else f1

    w0 = sweep(0)
    w1 = sweep(1)
    m = max(len(w0), len(w1))
    while len(w0) < m:
        w0.append(np.zeros(N, dtype=np.int64))
    while len(w1) < m:
        w1.append(np.zeros(N, dtype=np.int64))
    return norm_limbs([w0[i] + w1[i] for i in range(m)])


def bit_reverse_perm(k):
    """Permutation P_k reversing k bits of each index in 0..2^k-1."""
    idx = np.arange(1 << k, dtype=np.int64)
    rev = np.zeros_like(idx)
    for t in range(k):
        rev |= ((idx >> t) & 1) << (k - 1 - t)
    return rev


def apply_B_limbs(k, limbs, rev):
    """Exact multi-limb integer action of symmetric strictly-positive matrix B_k = P_k A_k."""
    w = apply_A_limbs(k, limbs)
    return [lm[rev] for lm in w]


def limbs_to_float(limbs):
    out = np.zeros(len(limbs[0]), dtype=np.float64)
    scale = 1.0
    for lm in limbs:
        out += lm.astype(np.float64) * scale
        scale *= float(BASE)
    return out


def float_to_limbs(v, n_limbs=4):
    """Convert positive float64 vector to n_limbs exact positive int64 limbs (max ~ 2^(24*n_limbs - 4))."""
    vmax = float(v.max())
    # Scale so top limb is around 2^20
    scale = float(1 << (BASE_BITS * n_limbs - 4)) / vmax
    scaled = v * scale
    limbs = []
    # Extract limbs from top down using exact integer floor on float64, ensuring strictly positive
    rem = scaled.copy()
    top = np.floor(rem / float(BASE ** (n_limbs - 1))).astype(np.int64)
    rem -= top.astype(np.float64) * float(BASE ** (n_limbs - 1))
    limbs_rev = [top]
    for p in range(n_limbs - 2, -1, -1):
        div = float(BASE ** p)
        q = np.floor(rem / div).astype(np.int64)
        rem -= q.astype(np.float64) * div
        limbs_rev.append(q)
    limbs = limbs_rev[::-1]
    # Make sure every entry is >= 1
    limbs[0] = np.maximum(limbs[0], 1)
    return norm_limbs(limbs)


def rescale_limbs(limbs, n_limbs=4):
    """Shift multi-limb positive vector right so it fits in n_limbs limbs (keeping >= 1)."""
    # Find highest nonzero limb
    top_idx = len(limbs) - 1
    while top_idx > 0 and int(limbs[top_idx].max()) == 0:
        top_idx -= 1
    if top_idx + 1 <= n_limbs:
        out = [limbs[i].copy() for i in range(top_idx + 1)]
        while len(out) < n_limbs:
            out.append(np.zeros_like(out[0]))
        return out
    # Bit-shift right so max value has bit length BASE_BITS * n_limbs - 4
    top_max = int(limbs[top_idx].max())
    total_bits = top_idx * BASE_BITS + top_max.bit_length()
    shift = total_bits - (BASE_BITS * n_limbs - 4)
    if shift <= 0:
        return limbs[:n_limbs]
    word_shift = shift // BASE_BITS
    bit_shift = shift % BASE_BITS
    out = []
    for i in range(n_limbs):
        src = i + word_shift
        val = (limbs[src] >> bit_shift) if src < len(limbs) else np.zeros_like(limbs[0])
        if bit_shift > 0 and src + 1 < len(limbs):
            val = val | ((limbs[src + 1] & ((1 << bit_shift) - 1)) << (BASE_BITS - bit_shift))
        out.append(val)
    # Ensure strict positivity
    is_zero = np.ones(len(out[0]), dtype=bool)
    for lm in out:
        is_zero &= (lm == 0)
    if np.any(is_zero):
        out[0][is_zero] = 1
    return out


def entry_int(limbs, idx):
    val = 0
    for lm in reversed(limbs):
        val = (val << BASE_BITS) + int(lm[idx])
    return val


def exact_cw_bounds(v_limbs, w_limbs):
    """Certify exact rational Collatz-Wielandt bounds min_i(w_i/v_i) <= rho <= max_i(w_i/v_i)
    using float64 pre-filtering and exact Python integer verification over ALL indices."""
    vf = limbs_to_float(v_limbs)
    wf = limbs_to_float(w_limbs)
    ratios = wf / vf
    i_min = int(np.argmin(ratios))
    i_max = int(np.argmax(ratios))
    lo_num = entry_int(w_limbs, i_min)
    lo_den = entry_int(v_limbs, i_min)
    hi_num = entry_int(w_limbs, i_max)
    hi_den = entry_int(v_limbs, i_max)
    assert lo_den > 0 and hi_den > 0

    # Certify rigorously for ALL i that lo_num * v_i <= lo_den * w_i and w_i * hi_den <= hi_num * v_i!
    # First check strict positivity of all v_i
    v_pos = np.zeros(len(v_limbs[0]), dtype=bool)
    for lm in v_limbs:
        v_pos |= (lm > 0)
    assert bool(v_pos.all()), "v has zero entry"

    # Rigorous float64 interval filter: for any i where wf[i]/vf[i] is safely strictly inside
    # (lo_f * (1 + 1e-12), hi_f * (1 - 1e-12)), we STILL certify via exact integer check on
    # a tight candidate set OR directly via exact integer comparison!
    # Wait: to have ZERO floating-point trust in the final inequality, let's check ALL indices
    # using exact integer arithmetic via chunked Python/NumPy or exact multi-limb cross-multiplication!
    # Even simpler and 100% exact: compare w_i * D vs N * v_i in exact multi-limb integer arithmetic!
    # Check lo_num * v <= lo_den * w and hi_den * w <= hi_num * v for EVERY index i!
    lo_num, lo_den = _tighten_and_certify(v_limbs, w_limbs, lo_num, lo_den, is_min=True)
    hi_num, hi_den = _tighten_and_certify(v_limbs, w_limbs, hi_num, hi_den, is_min=False)
    return Fraction(lo_num, lo_den), Fraction(hi_num, hi_den)


def _mul_limbs_scalar(limbs, scalar):
    """Multiply multi-limb NumPy array by a Python int scalar, returning normalized base-2^24 limbs."""
    s_limbs = []
    s = scalar
    while s > 0:
        s_limbs.append(s & BASE_MASK)
        s >>= BASE_BITS
    if not s_limbs:
        s_limbs = [0]
    nA = len(limbs)
    nB = len(s_limbs)
    N = len(limbs[0])
    out = [np.zeros(N, dtype=np.int64) for _ in range(nA + nB)]
    for i in range(nA):
        ai = limbs[i]
        for j in range(nB):
            bj = s_limbs[j]
            if bj == 0:
                continue
            prod = ai * bj  # max < 2^48, fits safely in int64!
            out[i + j] += prod & BASE_MASK
            out[i + j + 1] += prod >> BASE_BITS
        # Periodic carry to stay far below int64 overflow
        for k in range(len(out) - 1):
            c = out[k] >> BASE_BITS
            out[k] &= BASE_MASK
            out[k + 1] += c
    return norm_limbs(out)


def _limbs_le(a_limbs, b_limbs):
    """Exact elementwise a <= b across all indices, returning boolean mask."""
    m = max(len(a_limbs), len(b_limbs))
    N = len(a_limbs[0])
    decided = np.zeros(N, dtype=bool)
    res = np.ones(N, dtype=bool)
    for k in range(m - 1, -1, -1):
        ak = a_limbs[k] if k < len(a_limbs) else 0
        bk = b_limbs[k] if k < len(b_limbs) else 0
        lt = (~decided) & (ak < bk)
        gt = (~decided) & (ak > bk)
        res[gt] = False
        decided |= lt | gt
        if bool(decided.all()):
            break
    return res


def _tighten_and_certify(v_limbs, w_limbs, num, den, is_min):
    """Certify exact bound across ALL indices; if any index violates (due to float64 ties), tighten."""
    for _ in range(10):
        lhs = _mul_limbs_scalar(v_limbs, num)
        rhs = _mul_limbs_scalar(w_limbs, den)
        ok = _limbs_le(lhs, rhs) if is_min else _limbs_le(rhs, lhs)
        if bool(ok.all()):
            return num, den
        bad = np.nonzero(~ok)[0]
        for idx in bad:
            wi = entry_int(w_limbs, int(idx))
            vi = entry_int(v_limbs, int(idx))
            if is_min:
                if wi * den < num * vi:
                    num, den = wi, vi
            else:
                if wi * den > num * vi:
                    num, den = wi, vi
    raise RuntimeError("Failed to certify Collatz-Wielandt bound")


def exact_ln_bounds(q: Fraction, terms: int = 35):
    """Return exact rational (lo, hi) with lo <= ln(q) <= hi for rational q > 0.
    Uses range reduction q = 2^m * r with r in [2/3, 4/3] and artanh series:
    ln(r) = 2 * sum_{j=0}^{terms-1} z^(2j+1)/(2j+1) + rem, where z = (r-1)/(r+1), |z| <= 1/5."""
    assert q > 0
    # Compute exact bounds for ln(2) via 2 = (4/3)^2 * (9/8), both have |z| <= 1/7
    def ln_near_one(r: Fraction, T: int):
        z = (r - 1) / (r + 1)
        z2 = z * z
        s = Fraction(0)
        p = z
        for j in range(T):
            s += p / (2 * j + 1)
            p *= z2
        # Remainder: 2 * sum_{j>=T} z^(2j+1)/(2j+1)
        # Bound: |rem| <= 2 * |z|^(2T+1) / ((2T+1) * (1 - z^2))
        az = abs(z)
        rem = Fraction(2) * (az ** (2 * T + 1)) / ((2 * T + 1) * (1 - z2))
        return 2 * s - rem, 2 * s + rem

    # ln(2) = 2*ln(4/3) + ln(9/8)
    l43_lo, l43_hi = ln_near_one(Fraction(4, 3), terms)
    l98_lo, l98_hi = ln_near_one(Fraction(9, 8), terms)
    ln2_lo = 2 * l43_lo + l98_lo
    ln2_hi = 2 * l43_hi + l98_hi

    # Range reduce q = 2^m * r with r in [3/4, 3/2]
    m = q.numerator.bit_length() - q.denominator.bit_length()
    if m >= 0:
        r = q / (1 << m)
    else:
        r = q * (1 << (-m))
    while r > Fraction(4, 3):
        r /= 2
        m += 1
    while r < Fraction(2, 3):
        r *= 2
        m -= 1
    lr_lo, lr_hi = ln_near_one(r, terms)
    if m >= 0:
        return m * ln2_lo + lr_lo, m * ln2_hi + lr_hi
    else:
        return m * ln2_hi + lr_lo, m * ln2_lo + lr_hi


def certify_M(r, float_iters=22, int_iters=5, n_limbs=4):
    N = 1 << (2 * r)
    v = np.ones(N, dtype=np.float64)
    v /= np.linalg.norm(v)
    half = 1 << (2 * r - 1)
    for _ in range(float_iters):
        vr = v.reshape(half, 2).T.reshape(-1)
        x = vr.copy()
        for t in range(r):
            X = x.reshape(1 << (2 * (r - 1 - t)), 4, 1 << (2 * t))
            x0, x1, x2, x3 = X[:, 0, :], X[:, 1, :], X[:, 2, :], X[:, 3, :]
            x = np.stack((2 * x0 + x1 + x2 + x3, x0 + x2, x0 + x1, x0.copy()), axis=1).reshape(N)
        vl = x.reshape(2, half).T.reshape(-1)
        x = vl.copy()
        for t in range(r):
            X = x.reshape(1 << (2 * (r - 1 - t)), 4, 1 << (2 * t))
            x0, x1, x2, x3 = X[:, 0, :], X[:, 1, :], X[:, 2, :], X[:, 3, :]
            x = np.stack((2 * x0 + x1 + x2 + x3, x0 + x2, x0 + x1, x0.copy()), axis=1).reshape(N)
        v = x / np.linalg.norm(x)
    v_limbs = float_to_limbs(v, n_limbs=n_limbs)
    for _ in range(int_iters):
        w_limbs = apply_M_limbs(r, v_limbs)
        v_limbs = rescale_limbs(w_limbs, n_limbs=n_limbs)
    w_limbs = apply_M_limbs(r, v_limbs)
    return exact_cw_bounds(v_limbs, w_limbs)


def certify_B(k, float_iters=26, int_iters=6, n_limbs=4):
    N = 1 << k
    rev = bit_reverse_perm(k)
    v = np.ones(N, dtype=np.float64)
    v /= np.linalg.norm(v)
    for _ in range(float_iters):
        def sweep_f(wrap):
            f0 = v.copy() if wrap == 0 else np.zeros(N, dtype=np.float64)
            f1 = np.zeros(N, dtype=np.float64) if wrap == 0 else v.copy()
            for t in range(k):
                s = (1 << (k - 1 - t), 2, 1 << t)
                F0, F1 = f0.reshape(s), f1.reshape(s)
                s0, s1, r0, r1 = F0[:, 0, :], F0[:, 1, :], F1[:, 0, :], F1[:, 1, :]
                a1 = s0 + s1
                b0 = s0 + r0
                f0 = np.stack((a1 + b0 + r1, a1), axis=1).reshape(N)
                f1 = np.stack((b0, s0.copy()), axis=1).reshape(N)
            return f0 if wrap == 0 else f1
        w = (sweep_f(0) + sweep_f(1))[rev]
        v = w / np.linalg.norm(w)
    v_limbs = float_to_limbs(v, n_limbs=n_limbs)
    for _ in range(int_iters):
        w_limbs = apply_B_limbs(k, v_limbs, rev)
        v_limbs = rescale_limbs(w_limbs, n_limbs=n_limbs)
    w_limbs = apply_B_limbs(k, v_limbs, rev)
    return exact_cw_bounds(v_limbs, w_limbs)


def round_outward_decimal(lo: Fraction, hi: Fraction, digits: int = 21):
    scale = 10 ** digits
    lo_int = (lo.numerator * scale) // lo.denominator
    hi_int = (hi.numerator * scale + hi.denominator - 1) // hi.denominator
    assert Fraction(lo_int, scale) <= lo <= hi <= Fraction(hi_int, scale)
    def fmt(n):
        s = str(n).zfill(digits + 1)
        return s[:-digits] + "." + s[-digits:]
    return fmt(lo_int), fmt(hi_int)


def self_test():
    """Verify factored matvecs match exact small brick-wall matchings."""
    # Check M_2 (r=1, 2x2 torus has 4 vertices, 6 edges: 2 horizontal per row, 2 vertical)
    # Wait: verify M_2^k trace = Z(2, 2k) and B_k^(2r) trace = Z(2r, 2k)!
    for r, k in [(1, 2), (2, 2), (2, 3)]:
        # Tr(M_{2r}^k)
        N_h = 1 << (2 * r)
        tr_h = 0
        for i in range(N_h):
            e = [np.zeros(N_h, dtype=np.int64)]
            e[0][i] = 1
            for _ in range(k):
                e = apply_M_limbs(r, e)
            tr_h += entry_int(e, i)
        # Tr(B_k^{2r})
        N_v = 1 << k
        rev = bit_reverse_perm(k)
        tr_v = 0
        for i in range(N_v):
            e = [np.zeros(N_v, dtype=np.int64)]
            e[0][i] = 1
            for _ in range(2 * r):
                e = apply_B_limbs(k, e, rev)
            tr_v += entry_int(e, i)
        assert tr_h == tr_v, f"Trace mismatch at ({r},{k}): {tr_h} != {tr_v}"


def enclosure():
    self_test()
    # Lower bound from r = 10 and r = 11: h_hc >= (ln rho(M_22) - ln rho(M_20)) / 4
    m10_lo, m10_hi = certify_M(10, float_iters=22, int_iters=5, n_limbs=4)
    m11_lo, m11_hi = certify_M(11, float_iters=22, int_iters=5, n_limbs=4)
    # Upper bound from k = 20: h_hc <= ln rho(B_20) / 40
    b20_lo, b20_hi = certify_B(20, float_iters=26, int_iters=6, n_limbs=4)

    ln_m10_lo, ln_m10_hi = exact_ln_bounds(m10_hi, terms=35)
    ln_m11_lo, ln_m11_hi = exact_ln_bounds(m11_lo, terms=35)
    ln_b20_lo, ln_b20_hi = exact_ln_bounds(b20_hi, terms=35)

    h_lo = (ln_m11_lo - ln_m10_hi) / 4
    h_hi = ln_b20_hi / 40
    assert h_lo < h_hi, f"Inverted bounds: {float(h_lo)} >= {float(h_hi)}"
    return round_outward_decimal(h_lo, h_hi, digits=21)


if __name__ == "__main__":
    lo_s, hi_s = enclosure()
    print(json.dumps({"interval": [lo_s, hi_s]}))
