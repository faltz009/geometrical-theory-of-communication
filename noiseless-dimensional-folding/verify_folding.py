#!/usr/bin/env python3
"""
Standalone verification for The Noise Theorem & Hyperdimensional Folding:
  1. S^3 Noise Theorem (1,000,000-step unit-quaternion sequence on the 24 Hurwitz units):
     - Exact propagation ||L g R - L g' R|| = ||g - g'|| across 1,000,000 steps.
     - O(log n) binary search on stored prefixes (20 comparisons).
     - Exact trace separation between swap (Re = 0) and insertion/deletion (||g - 1||^2 = 2(1 - Re g)).
  2. Hyperdimensional Noise Propagation & Any-Block Octonionic Fold-Back across 16D, 32D, and 64D:
     - Uses TOP-DIMENSIONAL maximally blind zero divisors (Biss-Dugger-Isaksen Thm 8.2):
         16D (CD_4): ker =  4/16 (25.00% blind)  ->  2 Hadamard views recover 100%
         32D (CD_5): ker = 16/32 (50.00% blind)  ->  4 Hadamard views recover 100%
         64D (CD_6): ker = 44/64 (68.75% blind)  ->  8 Hadamard views recover 100%
     - Verifies exact noise propagation (1/(2^k ||A||^2)) sum_s ||A_s Delta||^2 = ||Delta||^2
       even for perturbations Delta lying INSIDE ker(L_A) (100% invisible to A alone!).
     - Verifies the Any-Block Octonionic Fold-Back Decoder across EVERY 8D block j = 0..2^k-1.
  3. 32D mod-5 Epistemological Separation:
     - Global conjugate-back decoder collapses to 40*Z == 0 (mod 5).
     - All 4 Any-Block octonionic decoders recover Z (mod 5) identically (100% exact).
  4. Universal Codimension-4 / beta_c = 2 Horizon Check across 16D, 32D, and 64D:
     - Verifies L_w L_l + L_l L_w = 0, L_A^T L_A = (r^2 + s^2)I - L_w^2,
       exact 16D complex partner Pfaffian Q_4(w) = <w, w'> + i<w, L_l w'>,
       and rank = 2 transverse perturbation at generic 4D-kernel zero divisors in 16D, 32D, 64D.
"""

from itertools import product
from random import Random
import numpy as np


# ============================================================================
# Cayley-Dickson core
# ============================================================================
def cd_conj(x):
    n = len(x)
    if n == 1:
        return x.copy()
    return np.concatenate([cd_conj(x[:n // 2]), -x[n // 2:]])


def cd_mul(x, y):
    n = len(x)
    if n == 1:
        return x * y
    a, b = x[:n // 2], x[n // 2:]
    c, d = y[:n // 2], y[n // 2:]
    return np.concatenate([
        cd_mul(a, c) - cd_mul(cd_conj(d), b),
        cd_mul(d, a) + cd_mul(b, cd_conj(c)),
    ])


def build_L_mats(dim):
    mats = np.zeros((dim, dim, dim))
    for k in range(dim):
        ek = np.zeros(dim)
        ek[k] = 1.0
        for j in range(dim):
            ej = np.zeros(dim)
            ej[j] = 1.0
            mats[k, :, j] = cd_mul(ek, ej)
    return mats


def all_obs_signs(k):
    if k == 0:
        return [()]
    sub = all_obs_signs(k - 1)
    return [(False,) + s for s in sub] + [(True,) + s for s in sub]


def mk_observer(sign, A):
    if len(sign) == 0:
        return A.copy()
    half = len(A) // 2
    a = mk_observer(sign[1:], A[:half])
    b = mk_observer(sign[1:], A[half:])
    return np.concatenate([a, -b if sign[0] else b])


def hadamard_weight(s, j):
    w = 1.0
    for sb, jb in zip(s, j):
        if sb and jb:
            w = -w
    return w


def get_block(j, A):
    cur = A
    for jb in j:
        half = len(cur) // 2
        cur = cur[half:] if jb else cur[:half]
    return cur


def embed_block(j, a8):
    cur = a8.copy()
    for jb in reversed(j):
        z = np.zeros_like(cur)
        cur = np.concatenate([z, cur]) if jb else np.concatenate([cur, z])
    return cur


def top_dim_zero_divisor(n):
    """Construct a unit top-dimensional zero divisor in CD_n (dim = 2^n, n >= 4)
    with maximal kernel dimension 2^n - 4n + 4 (Biss-Dugger-Isaksen Thm 8.2)."""
    assert n >= 4
    # Base 16D zero divisor: (e1, e2) / sqrt(2)
    a = np.zeros(16)
    a[1] = 1.0 / np.sqrt(2.0)
    a[10] = 1.0 / np.sqrt(2.0)
    for m in range(5, n + 1):
        # Multiply a on the left by i_{m-1} = (0, 1) inside CD_{m-1}, then pair (a, i_{m-1}*a)/sqrt(2)
        half = len(a) // 2
        i_prev = np.zeros(len(a))
        i_prev[half] = 1.0
        b = cd_mul(i_prev, a)
        a = np.concatenate([a, b]) / np.sqrt(2.0)
    return a


print("=" * 78)
print("1. S^3 NOISE THEOREM (EXACT 1,000,000-STEP SEQUENCE ON 24 HURWITZ UNITS)")
print("=" * 78)

units = [tuple(sign * 2 if a == j else 0 for a in range(4))
         for j in range(4) for sign in (1, -1)]
units += list(product((1, -1), repeat=4))
one, minus_one, qi, minus_qi, qj, minus_qj, qk, minus_qk = range(8)


def h_mul(left, right):
    a, b, c, d = left
    e, f, g, h = right
    raw = (a * e - b * f - c * g - d * h, a * f + b * e + c * h - d * g,
           a * g - b * h + c * e + d * f, a * h + b * g - c * f + d * e)
    return units.index(tuple(x // 2 for x in raw))


times = [[h_mul(x, y) for y in units] for x in units]


def dist4(x, y):
    return sum((a - b) ** 2 for a, b in zip(units[x], units[y]))


n_steps, edit_pos = 1_000_000, 314_159
prng = Random(20261228)
pa, pb = bytearray([one]), bytearray([one])
for pos in range(1, n_steps + 1):
    x = prng.randrange(len(units))
    y = x
    if pos == edit_pos:
        x, y = qi, qj
    pa.append(times[pa[-1]][x])
    pb.append(times[pb[-1]][y])
    assert dist4(pa[-1], pb[-1]) == (0 if pos < edit_pos else dist4(qi, qj))

lo, hi, comps = 1, n_steps, 0
while lo < hi:
    mid = (lo + hi) // 2
    comps += 1
    if pa[mid] == pb[mid]:
        lo = mid + 1
    else:
        hi = mid

assert lo == edit_pos and comps <= (n_steps - 1).bit_length()
print(f"  Steps verified: {n_steps:,} | Edit position: {edit_pos:,} | Binary search comparisons: {comps}")
print(f"  Squared chord distance at edit = {dist4(qi, qj) // 4}, at step 1,000,000 = {dist4(pa[-1], pb[-1]) // 4} (EXACT)")
# Check swap vs insertion trace separation
swap_diff = np.array(units[times[qi][qj]]) - np.array(units[times[qj][qi]])
ins_diff = np.array(units[qi]) - np.array(units[one])
assert swap_diff[0] == 0 and ins_diff[0] != 0
print(f"  Trace test: swap ij-ji has Re = {swap_diff[0]/2:.1f} (purely imaginary); insert i-1 has Re = {ins_diff[0]/2:.1f}")


print("\n" + "=" * 78)
print("2. HYPERDIMENSIONAL NOISE PROPAGATION & ANY-BLOCK FOLDING (16D, 32D, 64D)")
print("=" * 78)

rng = np.random.default_rng(20261228)
L_cache = {}
for n in [4, 5, 6]:
    dim = 1 << n
    k = n - 3
    Lm = build_L_mats(dim)
    L_cache[dim] = Lm
    A = top_dim_zero_divisor(n)
    LA = np.tensordot(A, Lm, axes=(0, 0))
    U, S, Vt = np.linalg.svd(LA)
    ker_dim = int(np.sum(S < 1e-10))
    expected_max_ker = dim - 4 * n + 4
    assert ker_dim == expected_max_ker, f"Expected ker {expected_max_ker}, got {ker_dim}"

    # Pick a perturbation Delta strictly INSIDE ker(L_A) so A alone is 100% blind to it!
    ker_basis = Vt[-ker_dim:, :].T
    Delta = ker_basis @ rng.standard_normal(ker_dim)
    Delta /= np.linalg.norm(Delta)
    assert np.linalg.norm(cd_mul(A, Delta)) < 1e-12

    X = rng.standard_normal(dim)
    Xp = X + Delta
    signs = all_obs_signs(k)
    norm_A_sq = float(np.dot(A, A))

    # 2A. Exact hyperdimensional noise propagation across all 2^k sign-flipped twins
    readings_X = {}
    readings_Xp = {}
    sq_diff_sum = 0.0
    for s in signs:
        As = mk_observer(s, A)
        yX = cd_mul(As, X)
        yXp = cd_mul(As, Xp)
        readings_X[s] = yX
        readings_Xp[s] = yXp
        sq_diff_sum += float(np.dot(yX - yXp, yX - yXp))
    recovered_noise_sq = sq_diff_sum / ((1 << k) * norm_A_sq)
    true_noise_sq = float(np.dot(Delta, Delta))
    prop_err = abs(recovered_noise_sq - true_noise_sq)
    assert prop_err < 1e-12

    # 2B. Any-Block Octonionic Fold-Back Decoder across ALL 2^k 8D blocks
    max_block_err = 0.0
    for j in signs:
        aj = get_block(j, A)
        Ej = embed_block(j, aj)
        folded = np.zeros(dim)
        for s in signs:
            folded += hadamard_weight(s, j) * readings_X[s]
        X_rec = cd_mul(cd_conj(Ej), folded) / ((1 << k) * float(np.dot(aj, aj)))
        max_block_err = max(max_block_err, float(np.linalg.norm(X_rec - X)))
    assert max_block_err < 1e-12

    print(f"  {dim:2d}D (CD_{n}, k={k}, 2^k={1<<k} views): top-dim ZD blinds {ker_dim:2d}/{dim} dims ({100*ker_dim/dim:5.2f}%)")
    print(f"      Single view ||A * Delta|| = {np.linalg.norm(cd_mul(A, Delta)):.2e} (100% blind to Delta!)")
    print(f"      Folded noise propagation err = {prop_err:.2e} | Any-Block max err across all {1<<k} blocks = {max_block_err:.2e}")

# 2C. Continuous Tower Chain Propagation (S^7 both groupings + 16D/32D two-sided folded chains)
L8 = rng.standard_normal(8); L8 /= np.linalg.norm(L8)
R8 = rng.standard_normal(8); R8 /= np.linalg.norm(R8)
g8 = rng.standard_normal(8); g8p = rng.standard_normal(8)
true8 = float(np.dot(g8 - g8p, g8 - g8p))
err8_L = abs(float(np.dot(cd_mul(cd_mul(L8, g8), R8) - cd_mul(cd_mul(L8, g8p), R8),
                          cd_mul(cd_mul(L8, g8), R8) - cd_mul(cd_mul(L8, g8p), R8))) - true8)
err8_R = abs(float(np.dot(cd_mul(L8, cd_mul(g8, R8)) - cd_mul(L8, cd_mul(g8p, R8)),
                          cd_mul(L8, cd_mul(g8, R8)) - cd_mul(L8, cd_mul(g8p, R8)))) - true8)
assoc_diff8 = float(np.linalg.norm(cd_mul(cd_mul(L8, g8), R8) - cd_mul(L8, cd_mul(g8, R8))))
assert err8_L < 1e-13 and err8_R < 1e-13 and assoc_diff8 > 1e-3
print(f"  S^7 (8D, k=0, 1 view): (Lg)R err={err8_L:.2e}, L(gR) err={err8_R:.2e} | grouping shift ||(Lg)R - L(gR)|| = {assoc_diff8:.4f}")

for n in [4, 5]:
    dim = 1 << n
    k = n - 3
    signs = all_obs_signs(k)
    Lz = top_dim_zero_divisor(n)
    Rz = top_dim_zero_divisor(n)
    g = rng.standard_normal(dim)
    gp = rng.standard_normal(dim)
    true_d2 = float(np.dot(g - gp, g - gp))
    sum_L, sum_R = 0.0, 0.0
    for s1 in signs:
        L1 = mk_observer(s1, Lz)
        for s2 in signs:
            R2 = mk_observer(s2, Rz)
            dL = cd_mul(cd_mul(L1, g), R2) - cd_mul(cd_mul(L1, gp), R2)
            dR = cd_mul(L1, cd_mul(g, R2)) - cd_mul(L1, cd_mul(gp, R2))
            sum_L += float(np.dot(dL, dL))
            sum_R += float(np.dot(dR, dR))
    scale2 = float((1 << k) ** 2) * float(np.dot(Lz, Lz)) * float(np.dot(Rz, Rz))
    eL = abs(sum_L / scale2 - true_d2)
    eR = abs(sum_R / scale2 - true_d2)
    assert eL < 1e-12 and eR < 1e-12
    print(f"  {dim:2d}D two-sided ZD chain (4^k={1<<(2*k):2d} pairs): (Lg)R err={eL:.2e}, L(gR) err={eR:.2e}")


print("\n" + "=" * 78)
print("3. 32D MOD-5 EPISTEMOLOGICAL SEPARATION (DECODER FAILURE != INFORMATION LOSS)")
print("=" * 78)

# Integer 32D witness: probe = (sedWitnessA, 2 * sedWitnessA), sedWitnessA = (e1, e2) in CD_4
sedA = np.zeros(16, dtype=np.int64)
sedA[1] = 1
sedA[10] = 1
probe32 = np.concatenate([sedA, 2 * sedA])


def cd_conj_int(x):
    n = len(x)
    if n == 1:
        return x.copy()
    return np.concatenate([cd_conj_int(x[:n // 2]), -x[n // 2:]])


def cd_mul_int(x, y):
    n = len(x)
    if n == 1:
        return x * y
    a, b = x[:n // 2], x[n // 2:]
    c, d = y[:n // 2], y[n // 2:]
    return np.concatenate([
        cd_mul_int(a, c) - cd_mul_int(cd_conj_int(d), b),
        cd_mul_int(d, a) + cd_mul_int(b, cd_conj_int(c)),
    ])


Z_int = rng.integers(0, 5, size=32, dtype=np.int64)
signs2 = all_obs_signs(2)
raw_readings_mod5 = {}
glob_sum = np.zeros(32, dtype=np.int64)
for s in signs2:
    As = mk_observer(s, probe32.astype(np.float64)).astype(np.int64)
    Ys = cd_mul_int(As, Z_int) % 5
    raw_readings_mod5[s] = Ys
    glob_sum = (glob_sum + cd_mul_int(cd_conj_int(As), Ys)) % 5

assert np.all(glob_sum == 0), "Global decoder should collapse to 0 mod 5"
print(f"  Global conjugate-back decoder mod 5: max entry = {int(np.max(glob_sum))} (40*Z == 0 mod 5, TOTAL COLLAPSE)")
for idx, j in enumerate(signs2):
    aj = get_block(j, probe32.astype(np.float64)).astype(np.int64)
    Ej = embed_block(j, aj.astype(np.float64)).astype(np.int64)
    folded = np.zeros(32, dtype=np.int64)
    for s in signs2:
        w = int(hadamard_weight(s, j))
        folded = (folded + w * raw_readings_mod5[s]) % 5
    scale_mod5 = int((4 * int(np.dot(aj, aj))) % 5)
    inv_mod5 = pow(scale_mod5, -1, 5)
    Z_rec = (inv_mod5 * cd_mul_int(cd_conj_int(Ej), folded)) % 5
    assert np.array_equal(Z_rec, Z_int)
    print(f"  Any-Block decoder block j={idx} (4*||a_j||^2 = {scale_mod5} mod 5, inv = {inv_mod5}): 100% EXACT RECOVERY of all 32 entries!")


print("\n" + "=" * 78)
print("4. UNIVERSAL CODIMENSION-4 / beta_c = 2 HORIZON CHECK (16D, 32D, 64D)")
print("=" * 78)

for dim in [16, 32, 64]:
    Lm = L_cache[dim]
    half = dim // 2
    Ll = Lm[half]
    # Check two-reference spectral decomposition L_A^T L_A = (r^2 + s^2)I - L_w^2
    A = rng.standard_normal(dim)
    A /= np.linalg.norm(A)
    r, s_c = A[0], A[half]
    w = A.copy()
    w[0] = 0.0
    w[half] = 0.0
    LA = np.tensordot(A, Lm, axes=(0, 0))
    Lw = np.tensordot(w, Lm, axes=(0, 0))
    err_anti = float(np.linalg.norm(Lw @ Ll + Ll @ Lw))
    err_gram = float(np.linalg.norm(LA.T @ LA - ((r * r + s_c * s_c) * np.eye(dim) - Lw @ Lw)))
    assert err_anti < 1e-13 and err_gram < 1e-13

    # Check exact 16D complex partner Pfaffian Q_4(w) = <w, w'> + i <w, L_l w'>
    if dim == 16:
        U_plus = np.zeros((dim, half), dtype=np.complex128)
        for j in range(half):
            ej = np.zeros(dim)
            ej[j] = 1.0
            U_plus[:, j] = (ej - 1j * (Ll @ ej)) / np.sqrt(2.0)
        M = U_plus.T @ Lw @ U_plus
        wp = w.copy()
        wp[half:] *= -1.0
        Q4 = np.dot(w, wp) + 1j * np.dot(w, Ll @ wp)
        ratio = np.linalg.det(M) / ((np.dot(w, w) ** 2) * (Q4 ** 2))
        assert abs(ratio - 1.0) < 1e-12
        print(f"  16D exact complex Pfaffian check: det(M) / (||w||^4 Q_4(w)^2) = {ratio.real:.12f}{ratio.imag:+.2e}i")

    # Find generic 4D-kernel zero divisor w_zd in span{1, l}^perp via smooth bottom-4 gradient descent
    w0 = rng.standard_normal(dim)
    w0[0] = 0.0
    w0[half] = 0.0
    w0 /= np.linalg.norm(w0)
    for _ in range(350):
        Lw0 = np.tensordot(w0, Lm, axes=(0, 0))
        evals, evecs = np.linalg.eigh(Lw0.T @ Lw0)
        if evals[0] < 1e-18:
            break
        V = evecs[:, :4]
        LV = Lw0 @ V
        grad = 2.0 * np.einsum("kij,ja,ia->k", Lm, V, LV)
        grad[0] = 0.0
        grad[half] = 0.0
        grad -= np.dot(grad, w0) * w0
        f0 = float(np.sum(evals[:4]))
        step = 0.2
        while step > 1e-10:
            wt = w0 - step * grad
            wt[0] = 0.0
            wt[half] = 0.0
            wt /= np.linalg.norm(wt)
            Lwt = np.tensordot(wt, Lm, axes=(0, 0))
            if float(np.sum(np.linalg.eigvalsh(Lwt.T @ Lwt)[:4])) < f0:
                w0 = wt
                break
            step *= 0.5
        if step <= 1e-10:
            break

    Lw0 = np.tensordot(w0, Lm, axes=(0, 0))
    U, S, Vt = np.linalg.svd(Lw0)
    kdim = int(np.sum(S < 1e-6))
    assert kdim == 4
    mask = np.ones(dim, dtype=bool)
    mask[0] = False
    mask[half] = False
    idx = np.where(mask)[0]
    Q_tan, _ = np.linalg.qr(np.column_stack([w0[idx], np.eye(dim - 2)]))
    T = Q_tan[:, 1:]
    coker, ker = U[:, -4:], Vt[-4:, :].T
    B_flat = np.zeros((16, T.shape[1]))
    for j in range(T.shape[1]):
        vj = np.zeros(dim)
        vj[idx] = T[:, j]
        B_flat[:, j] = (coker.T @ np.tensordot(vj, Lm, axes=(0, 0)) @ ker).ravel()
    sv_B = np.linalg.svd(B_flat, compute_uv=False)
    rank_B = int(np.sum(sv_B > 1e-6))
    assert rank_B == 2
    print(f"  {dim:2d}D: anti-comm={err_anti:.1e}, gram_decomp={err_gram:.1e} | generic ZD ker={kdim}, transverse rank={rank_B} => total codim = 2+{rank_B} = {2+rank_B} (beta_c = {(2+rank_B)/2:.1f})")


print("\n" + "=" * 78)
print("5. ADDITIVE CHANNEL NOISE: ZERO AMPLIFICATION, 3k dB GAIN & SYNDROME CHECK")
print("=" * 78)

for k in [1, 2, 3]:
    dim = 1 << (k + 3)
    signs = all_obs_signs(k)
    n_views = len(signs)
    # Build top-blind zero-divisor reference A (norm 1) with nonzero octonion blocks
    A = top_dim_zero_divisor(k + 3)
    A /= np.linalg.norm(A)
    X = rng.standard_normal(dim)
    X /= np.linalg.norm(X)

    # 5a. Worst-case adversarial noise bound: ||sum conj(O_s(A)) E_s||^2 <= 2^k ||A||^2 sum ||E_s||^2
    # Construct adversarial worst-case E_s = O_s(A) * v (aligned to maximize decoded error)
    v_adv = rng.standard_normal(dim)
    v_adv /= np.linalg.norm(v_adv)
    E_adv = {s: cd_mul(mk_observer(s, A), v_adv) for s in signs}
    delta_adv = sum(cd_mul(cd_conj(mk_observer(s, A)), E_adv[s]) for s in signs)
    lhs_adv = float(np.dot(delta_adv, delta_adv))
    rhs_adv = float(n_views * np.dot(A, A) * sum(np.dot(E_adv[s], E_adv[s]) for s in signs))
    assert lhs_adv <= rhs_adv + 1e-12
    ratio_adv = lhs_adv / rhs_adv

    # 5b. Independent Gaussian noise across views: empirical SNR processing gain ~ 1 / 2^k (3k dB)
    sigma = 0.1
    trials = 400
    Lm = L_cache[dim]
    L_obs = {s: np.tensordot(mk_observer(s, A), Lm, axes=(0, 0)) for s in signs}
    L_conj = {s: np.tensordot(cd_conj(mk_observer(s, A)), Lm, axes=(0, 0)) for s in signs}
    normA2 = float(np.dot(A, A))
    err_sq_sum = 0.0
    for _ in range(trials):
        acc = np.zeros(dim)
        for s in signs:
            Ys = L_obs[s] @ X + sigma * rng.standard_normal(dim)
            acc += L_conj[s] @ Ys
        X_hat = acc / (n_views * normA2)
        diff = X_hat - X
        err_sq_sum += float(np.dot(diff, diff))
    mean_err_sq = err_sq_sum / trials
    expected_err_sq = (dim * (sigma ** 2)) / (n_views * normA2)
    gain_db = 10.0 * np.log10((dim * (sigma ** 2)) / mean_err_sq)
    assert abs(mean_err_sq / expected_err_sq - 1.0) < 0.15

    # 5c. Multi-block algebraic syndrome detection (compare two nonzero 8D blocks j0, j1)
    nonzero_blocks = [j for j in signs if np.dot(get_block(j, A), get_block(j, A)) > 1e-12]
    j0, j1 = nonzero_blocks[0], nonzero_blocks[1]

    def decode_block(j, readings):
        aj = get_block(j, A)
        Ej = embed_block(j, aj)
        folded = sum(hadamard_weight(s, j) * readings[s] for s in signs)
        return cd_mul(cd_conj(Ej), folded) / (n_views * float(np.dot(aj, aj)))

    Y_clean = {s: cd_mul(mk_observer(s, A), X) for s in signs}
    syn_clean = float(np.linalg.norm(decode_block(j0, Y_clean) - decode_block(j1, Y_clean)))
    Y_corrupt = dict(Y_clean)
    e_hit = np.zeros(dim)
    e_hit[0] = 1.0
    Y_corrupt[signs[0]] = Y_corrupt[signs[0]] + e_hit
    syn_corrupt = float(np.linalg.norm(decode_block(j0, Y_corrupt) - decode_block(j1, Y_corrupt)))
    assert syn_clean < 1e-12 and syn_corrupt > 0.1

    # 5d. Exact orthogonal projection & least-squares / ML optimality:
    #     sum ||Y_s - O_s(A) V||^2 = sum ||Y_s - O_s(A) X_hat||^2 + 2^k ||A||^2 ||X_hat - V||^2
    Y_rand = {s: rng.standard_normal(dim) for s in signs}
    V_cand = rng.standard_normal(dim)
    X_hat_ml = sum(cd_mul(cd_conj(mk_observer(s, A)), Y_rand[s]) for s in signs) / (n_views * float(np.dot(A, A)))
    lhs_ml = sum(float(np.sum((Y_rand[s] - cd_mul(mk_observer(s, A), V_cand)) ** 2)) for s in signs)
    rhs_ml = (
        sum(float(np.sum((Y_rand[s] - cd_mul(mk_observer(s, A), X_hat_ml)) ** 2)) for s in signs)
        + n_views * float(np.dot(A, A)) * float(np.sum((X_hat_ml - V_cand) ** 2))
    )
    ml_err = abs(lhs_ml - rhs_ml)
    assert ml_err < 1e-11
    print(f"  {dim:2d}D (2^k={n_views}): adv_ratio={ratio_adv:.4f}<=1 | Gaussian gain={gain_db:.2f} dB (theory {10*np.log10(n_views):.2f} dB) | ML split err={ml_err:.1e} | syndrome clean={syn_clean:.1e}, corrupt={syn_corrupt:.2f}")

# 5e. Irreducibility-Uncheckability Duality in 16D:
#     (a) On canonical 16D zero divisor sedA, view 0 is the sole witness to ker(A'), so E_0 = A*Delta
#         with Delta in ker(A') gives syndrome = 0 (uncheckable sole-witness corruption), whereas
#         corruptions outside A*ker(A') trigger syndrome > 0.
#     (b) On a generic invertible 16D reference (no sole-witness subspace), 100% of single-view
#         corruptions trigger syndrome > 0.
signs1 = all_obs_signs(1)
A_zd16 = sedA.astype(np.float64) / np.linalg.norm(sedA.astype(np.float64))
A_zd16_p = mk_observer(signs1[1], A_zd16)
LA_p = np.tensordot(A_zd16_p, L_cache[16], axes=(0, 0))
_, sv_p, Vt_p = np.linalg.svd(LA_p)
ker_Ap = Vt_p[sv_p < 1e-10]
assert ker_Ap.shape[0] == 4
delta_sole = ker_Ap[0]
e_sole = cd_mul(A_zd16, delta_sole)
assert np.linalg.norm(e_sole) > 0.5 and np.linalg.norm(cd_mul(A_zd16_p, delta_sole)) < 1e-12


def syn16(A_ref, readings):
    decs = []
    for j in signs1:
        aj = get_block(j, A_ref)
        Ej = embed_block(j, aj)
        folded = sum(hadamard_weight(s, j) * readings[s] for s in signs1)
        decs.append(cd_mul(cd_conj(Ej), folded) / (2.0 * float(np.dot(aj, aj))))
    return float(np.linalg.norm(decs[0] - decs[1]))


syn_sole = syn16(A_zd16, {signs1[0]: e_sole, signs1[1]: np.zeros(16)})
assert syn_sole < 1e-12

A_gen16 = rng.standard_normal(16)
A_gen16 /= np.linalg.norm(A_gen16)
min_gen_syn = min(
    syn16(A_gen16, {signs1[0]: rng.standard_normal(16), signs1[1]: np.zeros(16)})
    for _ in range(50)
)
assert min_gen_syn > 1e-2
print(f"  16D Irreducibility-Uncheckability Duality: ZD sole-witness error syn={syn_sole:.1e} (undetectable) | generic non-ZD 50/50 single-view errors caught (min syn={min_gen_syn:.2f})")

print("\nALL CHECKS PASSED.")
