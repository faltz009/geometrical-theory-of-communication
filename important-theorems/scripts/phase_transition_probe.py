#!/usr/bin/env python3
"""
First-principles numerical & symbolic probe of phase transitions across:
  1. S^15 sedenion zero-divisor order parameter delta in [0, 1] (Beta(6, 2) Haar measure):
     - Exact Monte Carlo verification on S^15 using imaginary parts a = Im(u), b = Im(v):
       delta = 2 * sqrt(|a|^2 |b|^2 - <a, b>^2) ~ Beta(6, 2), E[delta] = 3/4, E[delta^2] = 7/12.
     - [1A] Weakest-response action S_min = log lambda_min(L_A^T L_A) = log(1 - delta):
       exact Z_min(beta) = 42 * B(6, 2 - beta), condensation at beta_c = 2, g_{bb} ~ (2 - beta)^(-2).
     - [1B] Log-determinant action S_det = (1/4) log det(L_A^T L_A) = log(1 - delta^2):
       exact integral Z_det(beta) = 42 * int_0^1 r^5 (1 - r) (1 - r^2)^(-beta) dr,
       Z_det(1) = 42*(47/60 - ln 2), same critical beta_c = 2 and g_{bb} ~ (2 - beta)^(-2).
     - [1C] Bounded quadratic action S_quad = 1 - delta^2:
       specific-heat / Fisher-metric peak and overflow-safe complex-beta Fisher zeros.
  2. Canonical physical/chemical liquid-gas / 2D Ising model (exact 4x4 periodic transfer matrix):
     - Exact Lee-Yang zeros in complex fugacity z = exp(-2 beta h): |z_k| = 1 (S^1)
       to machine precision and pinch angle theta_min(T) -> 0 at T_c.
     - Exact 2x2 Fisher information metric g(beta, h) at h = 0:
       exact 90-degree orthogonality g_{bh} = 0 (E perp M) at all T,
       and exact continuous peak of sqrt(det g) in (beta, h) at T/T_c = 0.990690
       (plus coordinate-parameterization check in (T, h)).
  3. Primon-gas / Riemann zeta partition function Z(beta) = zeta(beta) on Re(beta) = 1/2.
  4. Exact 16x16 sedenion zero-divisor locus of xi(s) on D = {s : xi(s) xi'(s) != 0}:
     - [4A] det(L_{A_xi}^T L_{A_xi}) = cos^8(theta(s)) on real xi(s).
     - [4B] ~RH control xi_fake spawning an off-line sedenion zero divisor.
     - [4C] Directed complementary observer switch A <-> A' along Re(s) = 1/2:
       A -> A' (+ -> -) across zeros (14.134725, 21.022040) vs.
       A' -> A (- -> +) across the unique intermediate extremum (15.585709).
"""

import math
import cmath
import numpy as np


def simpson_quad(f, a, b, n=2000):
    x = np.linspace(a, b, n + 1)
    y = np.array([f(float(t)) for t in x])
    h = (b - a) / n
    return (h / 3.0) * (y[0] + y[-1] + 4.0 * np.sum(y[1:-1:2]) + 2.0 * np.sum(y[2:-2:2]))


def complex_newton(f, z0, max_iter=60, tol=1e-12):
    z = complex(z0)
    for _ in range(max_iter):
        fz = f(z)
        if fz is None or not (math.isfinite(fz.real) and math.isfinite(fz.imag)):
            return z, False
        if abs(fz) < tol:
            return z, True
        h = 1e-7 * (1.0 + abs(z))
        fp = f(z + h)
        fm = f(z - h)
        if fp is None or fm is None:
            return z, False
        dfz = (fp - fm) / (2.0 * h)
        if not (math.isfinite(dfz.real) and math.isfinite(dfz.imag)) or abs(dfz) < 1e-15:
            return z, False
        z = z - fz / dfz
        if abs(z) > 200.0:
            return z, False
    fz = f(z)
    return z, (fz is not None and math.isfinite(fz.real) and math.isfinite(fz.imag) and abs(fz) < tol)


print("=" * 78)
print("1. S^15 SEDENION ORDER PARAMETER (delta ~ Beta(6, 2) on Im(u), Im(v) under Haar)")
print("=" * 78)

# 1.0 Monte Carlo verification of Biss-Christensen-Dugger-Isaksen Prop. 3.10 on S^15
rng = np.random.default_rng(20261227)
N_mc = 200_000
raw = rng.standard_normal((N_mc, 16))
raw /= np.linalg.norm(raw, axis=1, keepdims=True)
a_im = raw[:, 1:8]
b_im = raw[:, 9:16]
aa = np.sum(a_im * a_im, axis=1)
bb = np.sum(b_im * b_im, axis=1)
ab = np.sum(a_im * b_im, axis=1)
delta_mc = 2.0 * np.sqrt(np.maximum(aa * bb - ab * ab, 0.0))
print(f"\n[1.0] Monte Carlo check on S^15 ({N_mc:,} Haar samples, a = Im(u), b = Im(v)):")
print(f"      E[delta]   = {np.mean(delta_mc):.6f}  (exact Beta(6,2): 3/4  = {3/4:.6f})")
print(f"      E[delta^2] = {np.mean(delta_mc**2):.6f}  (exact Beta(6,2): 7/12 = {7/12:.6f})")

# 1A. Weakest-response action: S_min(A) = log lambda_min(L_A^T L_A) = log(1 - delta) <= 0
# Boltzmann weight exp(-beta S_min) = (1 - r)^(-beta), r = delta ~ Beta(6, 2).
# Exact closed form: Z_min(beta) = 42 * int_0^1 r^5 (1 - r)^(1 - beta) dr = 42 * B(6, 2 - beta).
def Z_s15_min(beta):
    denom = 1.0
    for k in range(6):
        denom *= (2.0 - beta + k)
    return 42.0 * 120.0 / denom


def fisher_s15_min(beta):
    return sum(1.0 / (2.0 - beta + k) ** 2 for k in range(6))


def mean_1_minus_delta_min(beta):
    return (2.0 - beta) / (8.0 - beta)


print("\n[1A] Weakest-response action S_min = log lambda_min(L_A^T L_A) = log(1 - delta):")
print("     Exact Z_min(beta) = 42 B(6, 2 - beta); critical condensation at beta_c = 2.0")
print(f"{'beta':>8} | {'Z_min(beta)':>12} | {'<1-delta>':>12} | {'<delta>':>10} | {'Fisher g_bb':>14} | {'(2-b)^2*g_bb':>12}")
print("-" * 78)
for b in [-4.0, -1.0, 0.0, 1.0, 1.5, 1.8, 1.9, 1.95, 1.99]:
    zb = Z_s15_min(b)
    m = mean_1_minus_delta_min(b)
    gb = fisher_s15_min(b)
    if b <= 1.5:
        num = simpson_quad(lambda t: 84.0 * ((1.0 - t * t) ** 5) * (t ** (3.0 - 2.0 * b)), 0.0, 1.0, 2000)
        assert abs(num - zb) / zb < 1e-7, f"Mismatch at {b}: {num} vs {zb}"
    print(f"{b:8.2f} | {zb:12.4f} | {m:12.6f} | {1.0-m:10.6f} | {gb:14.4f} | {((2.0-b)**2)*gb:12.6f}")

# 1B. Exact log-determinant action: S_det(A) = (1/4) log det(L_A^T L_A) = log(1 - delta^2)
# Exact integral under delta ~ Beta(6, 2):
#   Z_det(beta) = 42 * int_0^1 r^5 (1 - r) (1 - r^2)^(-beta) dr
#               = 21 * int_0^1 u^(1 - beta) F(u) du,   u = 1 - r^2, F(u) = (1 - u)^2 / (1 + sqrt(1 - u)).
# Subtract F(0) = 1/2 analytically (integrating u^(1 - beta) (-log u)^k exactly as c_k / (2 - beta)^(k+1))
# and integrate the smooth remainder F(u) - 1/2 = u * f(u) with u = t^6 on 120 Gauss-Legendre nodes!
_gl_x, _gl_w = np.polynomial.legendre.leggauss(160)
_gl_t = 0.5 * (_gl_x + 1.0)
_gl_dt = 0.5 * _gl_w


def Z_s15_det_moments(beta):
    a = 2.0 - beta
    u = _gl_t ** 6
    s = np.sqrt(1.0 - u)
    f = (0.5 / (1.0 + s) - 2.0 + u) / (1.0 + s)
    log_u = -np.log(u)
    moms = []
    for k, c in enumerate([1.0, 1.0, 2.0]):
        exact_sing = 0.5 * c / (a ** (k + 1))
        rem = 6.0 * float(np.sum(_gl_dt * (_gl_t ** (5.0 + 6.0 * a)) * f * (log_u ** k)))
        moms.append(21.0 * (exact_sing + rem))
    Z, Z1, Z2 = moms
    g_bb = Z2 / Z - (Z1 / Z) ** 2
    # E[1 - delta^2] = Z_det(beta - 1) / Z_det(beta)
    a_prev = a + 1.0
    Z_prev = 21.0 * (0.5 / a_prev + 6.0 * float(np.sum(_gl_dt * (_gl_t ** (5.0 + 6.0 * a_prev)) * f)))
    mean_1_m_d2 = Z_prev / Z
    return Z, mean_1_m_d2, g_bb


def _Z_s15_det_direct_check(beta):
    # Independent direct quadrature in y = -log(1 - r^2) on [0, 10000]
    a = 2.0 - beta
    bounds = [0.0, 0.1, 1.0, 5.0, 20.0, 50.0, 100.0, 200.0, 500.0, 1000.0, 2000.0, 5000.0, 10000.0]
    moms = np.zeros(3)
    for lo, hi in zip(bounds, bounds[1:]):
        y = lo + (hi - lo) * _gl_t
        r2 = -np.expm1(-y)
        w = 21.0 * _gl_dt * (hi - lo) * np.exp(-a * y) * (r2 ** 2) / (1.0 + np.sqrt(r2))
        for k in range(3):
            moms[k] += float(np.sum(w * (y ** k)))
    return moms[0], moms[2] / moms[0] - (moms[1] / moms[0]) ** 2


z_det_1_exact = 42.0 * (47.0 / 60.0 - math.log(2.0))
z_det_1_num, _, _ = Z_s15_det_moments(1.0)
assert abs(z_det_1_num - z_det_1_exact) < 1e-12, f"Z_det(1) mismatch: {z_det_1_num} vs {z_det_1_exact}"
for b_chk in (0.0, 1.0, 1.99):
    zr, _, gr = Z_s15_det_moments(b_chk)
    zd, gd = _Z_s15_det_direct_check(b_chk)
    assert abs(zr - zd) / zr < 1e-10 and abs(gr - gd) / gr < 1e-10, f"Quadrature mismatch at {b_chk}"

print("\n[1B] Log-determinant action S_det = (1/4) log det(L_A^T L_A) = log(1 - delta^2):")
print(f"     Exact Z_det(1) = 42(47/60 - ln 2) = {z_det_1_exact:.11f} (quadrature err {abs(z_det_1_num - z_det_1_exact):.2e})")
print("     Same critical condensation at beta_c = 2.0: Z_det ~ (21/2)/(2 - beta), g_bb ~ (2 - beta)^(-2)")
print(f"{'beta':>8} | {'Z_det(beta)':>12} | {'<1-delta^2>':>12} | {'<delta^2>':>10} | {'Fisher g_bb':>14} | {'(2-b)^2*g_bb':>12}")
print("-" * 78)
for b in [-4.0, -1.0, 0.0, 1.0, 1.5, 1.8, 1.9, 1.95, 1.99]:
    zb, m, gb = Z_s15_det_moments(b)
    print(f"{b:8.2f} | {zb:12.4f} | {m:12.6f} | {1.0-m:10.6f} | {gb:14.4f} | {((2.0-b)**2)*gb:12.6f}")

# 1C. Bounded quadratic Landau-type action: S_quad(A) = 1 - delta^2 in [0, 1] under delta ~ Beta(6, 2)
# Z_quad(beta) = 42 * int_0^1 r^5 (1 - r) exp(-beta (1 - r^2)) dr
_gl_r = _gl_t
_gl_v_quad = 1.0 - _gl_r ** 2
_gl_wt_quad = _gl_dt * 42.0 * (_gl_r ** 5) * (1.0 - _gl_r)


def Z_s15_quad(beta):
    # Overflow-safe evaluation for complex Newton search
    expo = -beta * _gl_v_quad
    if np.max(np.real(expo)) > 500.0:
        return None
    return complex(np.sum(_gl_wt_quad * np.exp(expo)))


def Z_s15_quad_moments(beta):
    w = _gl_wt_quad * np.exp(-beta * _gl_v_quad)
    Z = float(np.sum(w))
    m1 = float(np.sum(w * _gl_v_quad)) / Z
    m2 = float(np.sum(w * (_gl_v_quad ** 2))) / Z
    return Z, m1, m2 - m1 ** 2


betas = np.linspace(-20.0, 30.0, 501)
g_vals = []
c_vals = []
for b in betas:
    _, _, gbb = Z_s15_quad_moments(float(b))
    g_vals.append(gbb)
    c_vals.append((b ** 2) * gbb)

idx_gmax = int(np.argmax(g_vals))
idx_cmax = int(np.argmax(c_vals))
print("\n[1C] Bounded quadratic action S_quad = 1 - delta^2 under exact delta ~ Beta(6, 2):")
print(f"     Peak Fisher metric g_bb = {g_vals[idx_gmax]:.6f} at beta = {betas[idx_gmax]:.2f}")
print(f"     Peak Specific Heat C(b) = {c_vals[idx_cmax]:.6f} at beta = {betas[idx_cmax]:.2f} (T_peak = {1.0/betas[idx_cmax]:.4f})")

fisher_zeros_s15 = []
for br in np.linspace(-15.0, 10.0, 14):
    for bi in np.linspace(2.0, 38.0, 19):
        zroot, ok = complex_newton(Z_s15_quad, complex(br, bi))
        if ok and zroot.imag > 0.5:
            val = Z_s15_quad(zroot)
            if val is not None and abs(val) < 1e-9:
                if not any(abs(zroot - prev) < 1e-3 for prev in fisher_zeros_s15):
                    fisher_zeros_s15.append(zroot)
fisher_zeros_s15.sort(key=lambda z: abs(z.imag))
print("     First 5 complex-beta Fisher zeros of Z_s15_quad(beta) = 0 (Im(beta) > 0):")
for k, zr in enumerate(fisher_zeros_s15[:5], 1):
    print(f"       z_{k} = {zr.real:+9.5f} + {zr.imag:9.5f} i   (|Z| = {abs(Z_s15_quad(zr)):.2e})")


print("\n" + "=" * 78)
print("2. CANONICAL PHYSICAL/CHEMICAL LIQUID-GAS / 2D ISING MODEL (EXACT 4x4 TORUS)")
print("=" * 78)

L = 4
N_sites = L * L
states = np.arange(1 << N_sites, dtype=np.uint32)
spins = np.empty((1 << N_sites, L, L), dtype=np.int8)
for r in range(L):
    for c in range(L):
        bit = r * L + c
        spins[:, r, c] = 2 * ((states >> bit) & 1).astype(np.int8) - 1

horiz = spins * np.roll(spins, -1, axis=2)
vert = spins * np.roll(spins, -1, axis=1)
E_all = -(horiz.sum(axis=(1, 2)) + vert.sum(axis=(1, 2)))
M_all = spins.sum(axis=(1, 2))

unique_E = np.unique(E_all)
unique_M = np.unique(M_all)
dos = np.zeros((len(unique_E), len(unique_M)), dtype=np.int64)
np.add.at(dos, (np.searchsorted(unique_E, E_all), np.searchsorted(unique_M, M_all)), 1)
assert dos.sum() == 65536

Tc_exact = 2.0 / math.log(1.0 + math.sqrt(2.0))
print(f"Exact Onsager T_c (2D Ising / lattice-gas critical point) = {Tc_exact:.6f}")

print("\n[2A] Exact Lee-Yang Circle Theorem check on 4x4 lattice gas (degree-16 polynomial in z = e^{-2bh}):")
print(f"{'T/Tc':>6} | {'T':>7} | {'max ||z|-1|':>12} | {'min angle (deg)':>15} | {'Pinch gap |z-1|':>15}")
print("-" * 68)
for ratio in [0.6, 0.8, 0.9, 1.0, 1.05, 1.15, 1.4, 2.0]:
    T = ratio * Tc_exact
    beta = 1.0 / T
    wE = np.exp(-beta * (unique_E - unique_E[0]))
    coeffs_asc = np.zeros(N_sites + 1, dtype=np.float64)
    for mi, m in enumerate(unique_M):
        k = (N_sites - int(m)) // 2
        coeffs_asc[k] = np.dot(wE, dos[:, mi])
    roots = np.roots(coeffs_asc[::-1])
    max_rad_err = np.max(np.abs(np.abs(roots) - 1.0))
    angles = np.abs(np.angle(roots))
    min_angle_deg = math.degrees(float(np.min(angles)))
    min_gap = float(np.min(np.abs(roots - 1.0)))
    print(f"{ratio:6.2f} | {T:7.4f} | {max_rad_err:12.3e} | {min_angle_deg:15.4f} | {min_gap:15.6f}")


def ising_fisher_at_ratio(ratio):
    T = ratio * Tc_exact
    beta = 1.0 / T
    wE = np.exp(-beta * (unique_E - unique_E[0]))
    Z = np.sum(wE[:, None] * dos)
    p = (wE[:, None] * dos) / Z
    E_grid = unique_E[:, None]
    M_grid = unique_M[None, :]
    meanE = np.sum(p * E_grid)
    meanM = np.sum(p * M_grid)
    varE = float(np.sum(p * (E_grid - meanE) ** 2))
    varM = float(np.sum(p * (M_grid - meanM) ** 2))
    covEM = float(np.sum(p * (E_grid - meanE) * (M_grid - meanM)))
    g_bb = varE
    g_hh = (beta ** 2) * varM
    g_bh = -beta * covEM
    sqrt_det_bh = math.sqrt(max(g_bb * g_hh - g_bh ** 2, 0.0))
    sqrt_det_Th = (beta ** 2) * sqrt_det_bh
    return g_bb, (beta ** 2) * g_bb, g_hh, g_bh, sqrt_det_bh, sqrt_det_Th


def golden_max(fn, a, b, iters=70):
    phi = 0.5 * (math.sqrt(5.0) - 1.0)
    c = b - phi * (b - a)
    d = a + phi * (b - a)
    fc, fd = fn(c), fn(d)
    for _ in range(iters):
        if fc < fd:
            a, c, fc = c, d, fd
            d = a + phi * (b - a)
            fd = fn(d)
        else:
            b, d, fd = d, c, fc
            c = b - phi * (b - a)
            fc = fn(c)
    x = 0.5 * (a + b)
    return x, fn(x)


print("\n[2B] Exact 2x2 Thermodynamic Fisher Metric g(beta, h) at h = 0 across T_c:")
print("     Check: Cov(E, M) = 0 -> E and M are EXACTLY 90-deg orthogonal conjugate observables!")
print(f"{'T/Tc':>6} | {'g_bb=Var(E)':>12} | {'C_V=b^2*g_bb':>12} | {'g_hh=b^2*Var(M)':>15} | {'|g_bh|':>8} | {'sqrt(det g)':>12}")
print("-" * 78)
for ratio in [0.5, 0.7, 0.85, 0.95, 0.9907, 1.0, 1.05, 1.15, 1.4, 2.0]:
    g_bb, cv, g_hh, g_bh, sdet, _ = ising_fisher_at_ratio(ratio)
    print(f"{ratio:6.4f} | {g_bb:12.4f} | {cv:12.4f} | {g_hh:15.4f} | {abs(g_bh):8.1e} | {sdet:12.4f}")

r_peak_bh, v_peak_bh = golden_max(lambda r: ising_fisher_at_ratio(r)[4], 0.90, 1.10)
r_peak_Th, v_peak_Th = golden_max(lambda r: ising_fisher_at_ratio(r)[5], 0.50, 1.10)
_, _, _, _, v_at_1, _ = ising_fisher_at_ratio(1.0)
slope_at_1 = (ising_fisher_at_ratio(1.0 + 1e-6)[4] - ising_fisher_at_ratio(1.0 - 1e-6)[4]) / 2e-6
print(f"     Exact continuous peak of sqrt(det g) in (beta, h): T/T_c = {r_peak_bh:.7f}, value = {v_peak_bh:.6f}")
print(f"     Value at T/T_c = 1.00: {v_at_1:.6f} (slope d/d(T/T_c) = {slope_at_1:.4f})")
print(f"     Note: integrated Fisher volume is coordinate-invariant; density peak in (T, h) sits at T/T_c = {r_peak_Th:.6f}.")


print("\n" + "=" * 78)
print("3. PRIMON GAS / ZETA PARTITION FUNCTION vs. LEE-YANG & S^15 ZERO GEOMETRY")
print("=" * 78)


def eta_accel(s, n=40):
    total = 0j
    for m in range(n):
        inner = 0j
        binom = 1.0
        for k in range(m + 1):
            if k > 0:
                binom = binom * (m - k + 1) / k
            sign = 1.0 if (k % 2 == 0) else -1.0
            inner += sign * binom * ((k + 1) ** (-s))
        total += inner / (2.0 ** (m + 1))
    return total


def zeta_complex(s):
    return eta_accel(s, 45) / (1.0 - 2.0 ** (1.0 - s))


gammas = [14.1347251417, 21.0220396388, 25.0108575801]
print("Checking complex-temperature Fisher zeros of Primon-gas Z(beta) = zeta(beta) on Re(beta) = 1/2:")
for idx, g in enumerate(gammas, 1):
    s = complex(0.5, g)
    val = zeta_complex(s)
    ratio_10 = abs(10.0 ** s) / abs(10.0 ** (1.0 - s))
    print(f"  rho_{idx} = 0.5 + {g:13.10f} i  |  |zeta(rho_{idx})| = {abs(val):.3e}  |  |10^s|/|10^(1-s)| = {ratio_10:.12f}")


print("\n" + "=" * 78)
print("4. EXACT 16x16 SEDENION ZERO-DIVISOR LOCUS OF xi(s) & DIRECTED A <-> A' SWITCH")
print("=" * 78)


def _cd_conj(x):
    n = len(x)
    if n == 1:
        return x.copy()
    return np.concatenate([_cd_conj(x[:n // 2]), -x[n // 2:]])


def _cd_mul(x, y):
    n = len(x)
    if n == 1:
        return x * y
    a, b = x[:n // 2], x[n // 2:]
    c, d = y[:n // 2], y[n // 2:]
    return np.concatenate([
        _cd_mul(a, c) - _cd_mul(_cd_conj(d), b),
        _cd_mul(d, a) + _cd_mul(b, _cd_conj(c)),
    ])


def _left_mat16(A):
    M = np.zeros((16, 16))
    for j in range(16):
        ej = np.zeros(16)
        ej[j] = 1.0
        M[:, j] = _cd_mul(A, ej)
    return M


# Quick verification that balanced non-imaginary (1, e1)/sqrt(2) is invertible (det = 1, rank 16)
A_real_anchor = np.zeros(16)
A_real_anchor[0] = 1.0 / math.sqrt(2.0)
A_real_anchor[9] = 1.0 / math.sqrt(2.0)
G_real_anchor = _left_mat16(A_real_anchor).T @ _left_mat16(A_real_anchor)
assert abs(float(np.linalg.det(G_real_anchor)) - 1.0) < 1e-12

_G_COEF = [
    0.99999999999980993, 676.5203681218851, -1259.1392167224028,
    771.32342877765313, -176.61502916214059, 12.507343278686905,
    -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7,
]


def _cgamma(z):
    if z.real < 0.5:
        return math.pi / (cmath.sin(math.pi * z) * _cgamma(1.0 - z))
    z -= 1.0
    x = _G_COEF[0]
    for i, c in enumerate(_G_COEF[1:], 1):
        x += c / (z + i)
    t = z + 7.5
    return cmath.sqrt(2.0 * math.pi) * (t ** (z + 0.5)) * cmath.exp(-t) * x


_BERN = [(2, 1 / 6), (4, -1 / 30), (6, 1 / 42), (8, -1 / 30), (10, 5 / 66), (12, -691 / 2730)]


def _czeta_em(s, N=40):
    tot = sum(n ** (-s) for n in range(1, N)) + 0.5 * (N ** (-s)) + (N ** (1.0 - s)) / (s - 1.0)
    for k, Bk in _BERN:
        prod = 1.0 + 0j
        for j in range(k - 1):
            prod *= (s + j)
        tot += (Bk / math.factorial(k)) * prod * (N ** (-(s + k - 1)))
    return tot


def _xi(s):
    return 0.5 * s * (s - 1.0) * (math.pi ** (-s / 2.0)) * _cgamma(s / 2.0) * _czeta_em(s)


def _xi_fake(s):
    return _xi(s) * ((s - complex(0.5, 10.0)) ** 2 - 0.04) * ((s - complex(0.5, -10.0)) ** 2 - 0.04)


def _sed_probe(fn, s, h=1e-6):
    v = fn(s)
    d = (fn(s + h) - fn(s - h)) / (2.0 * h)
    u_c = v / abs(v)
    v_c = d / abs(d)
    A = np.zeros(16)
    s2 = 1.0 / math.sqrt(2.0)
    A[1], A[2] = s2 * u_c.real, s2 * u_c.imag
    A[9], A[10] = s2 * v_c.real, s2 * v_c.imag
    G = _left_mat16(A).T @ _left_mat16(A)
    cos_th = (v.conjugate() * d).real / (abs(v) * abs(d))
    return float(np.linalg.det(G)), float(np.linalg.eigvalsh(G)[0]), cos_th, A


print("[4A] Real xi(s) at t = 14.3347 across Re(s) (domain D = {xi(s) xi'(s) != 0}):")
for sig in [0.25, 0.45, 0.50, 0.55, 0.75]:
    det_v, min_ev, cth, _ = _sed_probe(_xi, complex(sig, 14.3347))
    print(f"  sigma={sig:.2f} | min4_ev={min_ev:+.3e} | det={det_v:.6e} | cos^8={cth**8:.6e} | err={abs(det_v - cth**8):.2e}")

a_s, b_s = 0.55, 0.80
for _ in range(50):
    m_s = 0.5 * (a_s + b_s)
    if _sed_probe(_xi_fake, complex(a_s, 10.15))[2] * _sed_probe(_xi_fake, complex(m_s, 10.15))[2] <= 0:
        b_s = m_s
    else:
        a_s = m_s
s_off = complex(0.5 * (a_s + b_s), 10.15)
det_f, _, cth_f, _ = _sed_probe(_xi_fake, s_off)
det_r, _, cth_r, _ = _sed_probe(_xi, s_off)
print(f"[4B] ~RH Control (off-line quartet 0.7+-10i) spawns off-line sedenion ZD at s = {s_off.real:.8f} + 10.15i:")
print(f"  xi_fake: cos(theta)={cth_f:+.3e} | det(L_A^T L_A)={det_f:.3e}  (OFF-LINE S^3 BLIND KERNEL!)")
print(f"  real xi: cos(theta)={cth_r:+.6f} | det(L_A^T L_A)={det_r:.3e}  (strictly invertible)")

# [4C] Directed Complementary Observer Switch A <-> A' along Re(s) = 1/2
# Write F(t) = xi(1/2 + i t) in R; then xi'(1/2 + i t) = -i F'(t).
# On regular intervals (F(t) != 0, F'(t) != 0), up to overall sign +/- 1,
# A_xi(1/2 + i t) = sgn(F(t)) * (e1, eta * e2) / sqrt(2),  eta = -sgn(F(t) F'(t)).
# Thus A_+ = (e1, e2)/sqrt(2) and A_- = (e1, -e2)/sqrt(2) = A' switch:
#   A -> A' (+ -> -) across every Riemann zero;
#   A' -> A (- -> +) across the unique intermediate extremum of F^2.
def _F_crit(t):
    val = _xi(complex(0.5, t))
    assert abs(val.imag) < 1e-12 * max(1.0, abs(val.real))
    return val.real


def _F_prime_crit(t, h=1e-6):
    return (_F_crit(t + h) - _F_crit(t - h)) / (2.0 * h)


# Bisect intermediate extremum t_* between gamma_1 = 14.134725 and gamma_2 = 21.022040
lo_t, hi_t = 14.5, 19.0
for _ in range(60):
    mid_t = 0.5 * (lo_t + hi_t)
    if _F_prime_crit(lo_t) * _F_prime_crit(mid_t) <= 0:
        hi_t = mid_t
    else:
        lo_t = mid_t
t_ext = 0.5 * (lo_t + hi_t)

print("\n[4C] Directed complementary observer switch A_eta = (e1, eta e2)/sqrt(2) along Re(s) = 1/2:")
print(f"     Located first zero gamma_1 = {gammas[0]:.6f}, unique extremum t_* = {t_ext:.6f}, second zero gamma_2 = {gammas[1]:.6f}")
s2 = 1.0 / math.sqrt(2.0)
A_plus = np.zeros(16); A_plus[1] = s2; A_plus[10] = s2
A_minus = np.zeros(16); A_minus[1] = s2; A_minus[10] = -s2
sample_ts = [13.5, 14.8, 17.5, 21.8]
prev_label = None
for t_val in sample_ts:
    fv = _F_crit(t_val)
    fp = _F_prime_crit(t_val)
    eta = -1 if (fv * fp > 0) else +1
    _, _, _, A_vec = _sed_probe(_xi, complex(0.5, t_val))
    target = A_plus if eta == +1 else A_minus
    sgn = 1.0 if fv > 0 else -1.0
    err_vec = float(np.linalg.norm(A_vec - sgn * target))
    assert err_vec < 1e-7, f"Frame mismatch at t={t_val}: {err_vec}"
    label = "A  (+)" if eta == +1 else "A' (-)"
    trans = "" if prev_label is None else f"  [transition: {prev_label.strip()} -> {label.strip()}]"
    print(f"     t = {t_val:6.2f} | sgn(F)={int(sgn):+d} | sgn(F')={+1 if fp>0 else -1:+d} | eta={eta:+d} | frame = {label} | err={err_vec:.2e}{trans}")
    prev_label = label
