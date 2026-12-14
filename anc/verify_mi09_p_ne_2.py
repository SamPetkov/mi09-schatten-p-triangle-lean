#!/usr/bin/env python3
"""
Self-contained 50-digit mpmath + SymPy + adversarial complex-matrix verifier for
MI-09 (`mi09-schatten-p-triangle`):
Universal Non-Frobenius (p != 2) Schatten-p Triangle Upper Bounds, Fixed-Dimension
All-p Lower Bounds, Strict Parity Monotonicity, and Analytic Dimension-3 Pitchfork
Bifurcation for the Arithmetic Symmetric Modulus (MI-09 / Bourin-Zhang Prob. 7.14).

EXPLICIT PRIOR-ART ATTRIBUTION:
- Yi Yu (NYU), doi:10.5281/zenodo.24658455 (Nov 29, 2026): universal Frobenius (p = 2)
  upper bound c_2^{sym} <= 1.047488... < 419/400, exact n = 4 quartic C_4, and
  rational n = 4, 6 m = 2 Frobenius witnesses.
- Carptopus, doi:10.5281/zenodo.23395582 (Oct 15, 2026): balanced block-PSD cone
  equivalence (Prop. 2.1) and p-dependent beats of L_p on (1, 2) using growing n(p), m(p).
- Hernandez (Dec 1, 2026): exact n = 2 constants for all p and n >= 3 lower bound
  L_p = (2^{(p-3)/2} + 2^{-(p+1)/2})^{1/p}.
- T. Zhang (arXiv:2603.01046 Prob. 1.17) and J.-C. Bourin & T. Zhang (arXiv:2610.30538
  Prob. 7.14): problem formulation and baseline bound min(2^{1-1/p}, sqrt(2)).

This verifier checks ALL genuinely novel non-Frobenius (p != 2) theorems and standalone
Lemma 1B formalized in Lean 4.27 (`lean/OperatorContractionAndWordExpansions.lean` and
`lean/LowerBoundsAllPAndPitchfork.lean`).
"""

import os
# Enforce single-threaded BLAS before importing numpy/scipy
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["NUMEXPR_NUM_THREADS"] = "1"

import sys
import time
import math
import numpy as np
import mpmath as mp
import sympy as sp

mp.mp.dps = 55


def psd_sqrt_np(H: np.ndarray) -> np.ndarray:
    H = 0.5 * (H + H.conj().T)
    w, V = np.linalg.eigh(H)
    w = np.maximum(w, 0.0)
    return (V * np.sqrt(w)) @ V.conj().T


def sym_modulus_np(A: np.ndarray) -> np.ndarray:
    return 0.5 * (psd_sqrt_np(A.conj().T @ A) + psd_sqrt_np(A @ A.conj().T))


def schatten_p_psd_np(H: np.ndarray, p: float) -> float:
    H = 0.5 * (H + H.conj().T)
    w = np.linalg.eigvalsh(H)
    w = np.maximum(w, 0.0)
    return float(np.sum(w ** p) ** (1.0 / p))


def hernandez_Lp_mp(p):
    p = mp.mpf(p)
    return (mp.power(2, (p - 3) / 2) + mp.power(2, -(p + 1) / 2)) ** (1 / p)


# =============================================================================
# 1. STANDALONE LEMMA 1B (mi09_sqrt_contraction): 500 RANDOM COMPLEX PSD PAIRS
# =============================================================================
def verify_lemma_1b():
    print("=" * 78)
    print("SECTION 1: Standalone Lemma 1B (mi09_sqrt_contraction) — 500 complex PSD pairs")
    print("=" * 78)
    rng = np.random.default_rng(20261211)
    max_diff_contr = -1e100
    max_diff_cubic = -1e100
    violations = 0

    for trial in range(500):
        n = int(rng.choice([2, 3, 4, 5, 6]))
        # Mix full-rank and rank-deficient complex PSD pairs
        rP = n if trial % 4 != 0 else int(rng.integers(1, n + 1))
        rN = n if trial % 5 != 0 else int(rng.integers(1, n + 1))
        GP = rng.standard_normal((n, rP)) + 1j * rng.standard_normal((n, rP))
        GN = rng.standard_normal((n, rN)) + 1j * rng.standard_normal((n, rN))
        P = GP @ GP.conj().T
        N = GN @ GN.conj().T
        if trial % 25 == 0:
            # Near-proportional stress case
            N = P + 1e-3 * GN @ GN.conj().T
        P12 = psd_sqrt_np(P)
        X = psd_sqrt_np(P12 @ N @ P12)

        lhs1 = float(np.linalg.norm(X - P, "fro") ** 2)
        rhs1 = float(np.linalg.norm(N - P, "fro") ** 2)
        diff1 = lhs1 - rhs1
        if diff1 > max_diff_contr:
            max_diff_contr = diff1
        if diff1 > 1e-10 * (1.0 + rhs1):
            violations += 1

        # Second inequality: (Re Tr(P N))^3 <= ||N||_F^2 * (Re Tr(P X))^2
        rePN = float(np.real(np.trace(P @ N)))
        rePX = float(np.real(np.trace(P @ X)))
        nF2 = float(np.linalg.norm(N, "fro") ** 2)
        lhs2 = rePN ** 3
        rhs2 = nF2 * (rePX ** 2)
        diff2 = lhs2 - rhs2
        if diff2 > max_diff_cubic:
            max_diff_cubic = diff2
        if diff2 > 1e-8 * (1.0 + abs(rhs2)):
            violations += 1

    print(f"  Tested 500 complex PSD pairs (full-rank & rank-deficient, n in [2..6])")
    print(f"  max (||X - P||_F^2 - ||N - P||_F^2)             = {max_diff_contr:.3e}")
    print(f"  max ((Re Tr(PN))^3 - ||N||_F^2 (Re Tr(PX))^2)   = {max_diff_cubic:.3e}")
    print(f"  Violations                                      = {violations}")
    assert violations == 0
    print("  [PASS] Lemma 1B verified with 0 violations.\n")


# =============================================================================
# 2. THEOREM 2: UNIVERSAL NON-FROBENIUS (p != 2) UPPER BOUNDS + 2,000 ADVERSARIAL
# =============================================================================
def sup_lt2_mp(p):
    p = mp.mpf(p)
    f = lambda u: (2 * (1 + u ** (p / 2)) / ((1 + u) ** p + (1 - u) ** p)) ** (1 / p)
    # Dense scan + golden section refinement on [0, 1]
    best_u = mp.mpf(0)
    best_v = f(mp.mpf(0))
    for k in range(1, 200):
        u = mp.mpf(k) / 200
        v = f(u)
        if v > best_v:
            best_v, best_u = v, u
    a = max(mp.mpf(0), best_u - mp.mpf("0.01"))
    b = min(mp.mpf(1), best_u + mp.mpf("0.01"))
    phi = (mp.sqrt(5) - 1) / 2
    for _ in range(120):
        c = b - phi * (b - a)
        d = a + phi * (b - a)
        if f(c) < f(d):
            a = c
        else:
            b = d
    return f((a + b) / 2)


def sup_gt2_mp(p):
    p = mp.mpf(p)
    def f(u):
        num = ((1 + mp.sqrt(u)) ** p + (1 - mp.sqrt(u)) ** p) ** (1 / p)
        den = max((2 + 2 * u ** p) ** (1 / p), 2 * u)
        return num / den
    # Check smooth interior + kink where (2 + 2 u^p)^(1/p) = 2 u => u = (2 / (2^p - 2))^(1/p)
    u_kink = (mp.mpf(2) / (mp.power(2, p) - 2)) ** (1 / p)
    candidates = [mp.mpf(k) / 200 for k in range(201)] + [u_kink]
    best_u = max(candidates, key=f)
    # Refine on left and right of kink separately
    best_v = f(u_kink)
    for lo_init, hi_init in [(mp.mpf(0), min(mp.mpf(1), u_kink)), (min(mp.mpf(1), u_kink), mp.mpf(1))]:
        if hi_init <= lo_init:
            continue
        sub = [lo_init + (hi_init - lo_init) * k / 100 for k in range(101)]
        bu = max(sub, key=f)
        a = max(lo_init, bu - (hi_init - lo_init) / 50)
        b = min(hi_init, bu + (hi_init - lo_init) / 50)
        phi = (mp.sqrt(5) - 1) / 2
        for _ in range(120):
            c = b - phi * (b - a)
            d = a + phi * (b - a)
            if f(c) < f(d):
                a = c
            else:
                b = d
        v = f((a + b) / 2)
        if v > best_v:
            best_v = v
    return best_v


def sup_int_p_mp(p_int: int):
    p = mp.mpf(p_int)
    coef = mp.power(2, p_int) - 2
    def f(u):
        return (((1 + mp.sqrt(u)) ** p + (1 - mp.sqrt(u)) ** p) / (2 + coef * u ** p)) ** (1 / p)
    grid = [mp.mpf(k) / 200 for k in range(201)]
    bu = max(grid, key=f)
    a = max(mp.mpf(0), bu - mp.mpf("0.01"))
    b = min(mp.mpf(1), bu + mp.mpf("0.01"))
    phi = (mp.sqrt(5) - 1) / 2
    for _ in range(140):
        c = b - phi * (b - a)
        d = a + phi * (b - a)
        if f(c) < f(d):
            a = c
        else:
            b = d
    return f((a + b) / 2)


def verify_theorem_2():
    print("=" * 78)
    print("SECTION 2: Theorem 2 — Universal Non-Frobenius (p != 2) Schatten-p Upper Bounds")
    print("=" * 78)

    # 2A. 50-digit scalar crossovers & integer constants
    p_lo = mp.findroot(lambda p: sup_lt2_mp(p) - mp.power(2, 1 - 1 / p), mp.mpf("1.540727"))
    p_hi = mp.findroot(lambda p: sup_gt2_mp(p) - mp.sqrt(2), mp.mpf("3.62763"))
    c3 = sup_int_p_mp(3)
    c4 = sup_int_p_mp(4)
    c5 = sup_int_p_mp(5)
    s2 = mp.sqrt(2)

    print(f"  Exact lower crossover p_lo (50d) = {mp.nstr(p_lo, 35)}")
    print(f"  Exact upper crossover p_hi (50d) = {mp.nstr(p_hi, 35)}")
    assert mp.mpf("1.54072") < p_lo < mp.mpf("1.54073")
    assert mp.mpf("3.6276") < p_hi < mp.mpf("3.6277")

    print(f"  p = 3 exact bound (50d)          = {mp.nstr(c3, 35)} < 1.227413 < sqrt(2)")
    print(f"  p = 4 exact bound (50d)          = {mp.nstr(c4, 35)} < 1.320219 < sqrt(2)")
    print(f"  p = 5 exact bound (50d)          = {mp.nstr(c5, 35)} < 1.385484 < sqrt(2)")
    assert c3 < mp.mpf("1.227413") < s2
    assert c4 < mp.mpf("1.320219") < s2
    assert c5 < mp.mpf("1.385484") < s2

    # Check non-integer grid on (1.54073, 2) and (2, 3.6276)
    print("  Non-integer strict beats of Zhang's min(2^{1-1/p}, sqrt(2)):")
    for p_str in ["1.55", "1.60", "1.75", "1.90"]:
        p = mp.mpf(p_str)
        ub = sup_lt2_mp(p)
        zb = mp.power(2, 1 - 1 / p)
        assert ub < zb
        print(f"    p = {p_str}: U_p = {mp.nstr(ub, 12)} < Zhang 2^(1-1/p) = {mp.nstr(zb, 12)}")
    for p_str in ["2.25", "2.50", "3.00", "3.50", "3.62"]:
        p = mp.mpf(p_str)
        ub = sup_gt2_mp(p)
        assert ub < s2
        print(f"    p = {p_str}: U_p = {mp.nstr(ub, 12)} < Zhang sqrt(2)   = {mp.nstr(s2, 12)}")

    # 2B. Verify singular-valid p = 5 separated-word Frobenius factorization + trace expansions
    rng = np.random.default_rng(7714)
    max_word_err = 0.0
    max_p5_sep_err = 0.0
    for trial in range(50):
        n = 4
        # Force rank-deficient PSD matrices (rank 2 out of 4) to test singular validity!
        GA = rng.standard_normal((n, 2)) + 1j * rng.standard_normal((n, 2))
        GB = rng.standard_normal((n, 2)) + 1j * rng.standard_normal((n, 2))
        A = GA @ GA.conj().T
        B = GB @ GB.conj().T
        # Exact p = 3, 4, 5 word expansions
        e3 = abs(np.trace(np.linalg.matrix_power(A + B, 3)) - (
            np.trace(A@A@A) + 3*np.trace(A@A@B) + 3*np.trace(A@B@B) + np.trace(B@B@B))) / (1.0 + abs(np.trace(np.linalg.matrix_power(A + B, 3))))
        e4 = abs(np.trace(np.linalg.matrix_power(A + B, 4)) - (
            np.trace(A@A@A@A) + 4*np.trace(A@A@A@B) + 4*np.trace(A@A@B@B)
            + 2*np.trace(A@B@A@B) + 4*np.trace(A@B@B@B) + np.trace(B@B@B@B))) / (1.0 + abs(np.trace(np.linalg.matrix_power(A + B, 4))))
        e5 = abs(np.trace(np.linalg.matrix_power(A + B, 5)) - (
            np.trace(A@A@A@A@A) + 5*np.trace(A@A@A@A@B) + 5*np.trace(A@A@A@B@B)
            + 5*np.trace(A@A@B@A@B) + 5*np.trace(A@A@B@B@B) + 5*np.trace(A@B@A@B@B)
            + 5*np.trace(A@B@B@B@B) + np.trace(B@B@B@B@B))) / (1.0 + abs(np.trace(np.linalg.matrix_power(A + B, 5))))
        max_word_err = max(max_word_err, float(e3), float(e4), float(e5))

        # Verify singular-valid p = 5 separated-word factorization (`p5_separated_word_factorization`)
        # and full p = 5 word inequality (`word_ineq_p5`):
        #   2 Re Tr((A^{1/2} B A^{1/2})^{5/2}) <= Re Tr(A^2 B A B + A B^2 A B),
        #   Tr((A + B)^5) >= Tr(A^5) + Tr(B^5) + 30 Tr((A^{1/2} B A^{1/2})^{5/2}).
        A12 = psd_sqrt_np(A)
        X = A12 @ B @ A12
        C5 = schatten_p_psd_np(X, 2.5) ** 2.5  # = Tr((A^{1/2} B A^{1/2})^{5/2})
        # Exact singular-valid p = 5 separated-word factorization (`p5_separated_word_factorization`):
        # 2 Re Tr(X^{5/2}) <= Re Tr(A^2 B A B + A B^2 A B)
        sep_rhs = float(np.real(np.trace(A @ A @ B @ A @ B + A @ B @ B @ A @ B)))
        assert 2.0 * C5 <= sep_rhs + 1e-8 * (1.0 + abs(sep_rhs))
        lhs_w5 = float(np.real(np.trace(np.linalg.matrix_power(A + B, 5))))
        rhs_w5 = float(np.real(np.trace(np.linalg.matrix_power(A, 5))
                               + np.trace(np.linalg.matrix_power(B, 5)))) + 30.0 * C5
        if rhs_w5 - lhs_w5 > max_p5_sep_err:
            max_p5_sep_err = rhs_w5 - lhs_w5
        assert lhs_w5 + 1e-8 * (1.0 + rhs_w5) >= rhs_w5

    print(f"  Rank-deficient word expansion max err (50 trials) = {max_word_err:.3e}")
    print(f"  Rank-deficient p=5 word bound max gap (50 trials) = {max_p5_sep_err:.3e}")
    assert max_word_err < 1e-9

    # 2C. 2,000 adversarial complex matrix tuples across p in {1.6, 1.75, 2.5, 3, 4, 5}
    p_bounds = [
        (1.6, float(sup_lt2_mp(mp.mpf("1.6")))),
        (1.75, float(sup_lt2_mp(mp.mpf("1.75")))),
        (2.5, float(sup_gt2_mp(mp.mpf("2.5")))),
        (3.0, 1.227413),
        (4.0, 1.320219),
        (5.0, 1.385484),
    ]
    max_ratios = {p: 0.0 for p, _ in p_bounds}
    adv_violations = 0
    for trial in range(2000):
        n = int(rng.choice([2, 3, 4, 5]))
        m = int(rng.choice([2, 3, 4]))
        mode = trial % 5
        mats = []
        for k in range(m):
            if mode == 0:
                # Complex Ginibre
                A = rng.standard_normal((n, n)) + 1j * rng.standard_normal((n, n))
            elif mode == 1:
                # Complex rank-1 outer products
                u = rng.standard_normal(n) + 1j * rng.standard_normal(n)
                v = rng.standard_normal(n) + 1j * rng.standard_normal(n)
                A = np.outer(u, v.conj())
            elif mode == 2:
                # Nilpotent / upper-triangular Jordan-like + tiny perturbation
                A = np.triu(rng.standard_normal((n, n)) + 1j * rng.standard_normal((n, n)), k=1)
                A += 1e-2 * (rng.standard_normal((n, n)) + 1j * rng.standard_normal((n, n)))
            elif mode == 3:
                # Nearly cancelling opposite-sign shifted matrices
                base = np.diag(np.ones(n - 1), k=1) * (1.0 + 0.3j)
                sign = 1.0 if k % 2 == 0 else -1.0
                A = sign * base + 0.4 * (rng.standard_normal((n, n)) + 1j * rng.standard_normal((n, n)))
            else:
                # Rank-deficient complex matrices including exact zero-summand / G=0 edge case
                if trial == 4 and k == 0:
                    A = np.zeros((n, n), dtype=complex)
                else:
                    r = max(1, n // 2)
                    U = rng.standard_normal((n, r)) + 1j * rng.standard_normal((n, r))
                    V = rng.standard_normal((r, n)) + 1j * rng.standard_normal((r, n))
                    A = U @ V
            mats.append(A)

        S_sum = sym_modulus_np(sum(mats))
        sum_S = sum(sym_modulus_np(A) for A in mats)
        for p, ub in p_bounds:
            num = schatten_p_psd_np(S_sum, p)
            den = schatten_p_psd_np(sum_S, p)
            if den <= 1e-14:
                assert num <= 1e-12
                continue
            ratio = num / den
            if ratio > max_ratios[p]:
                max_ratios[p] = ratio
            if ratio > ub + 1e-10:
                adv_violations += 1

    print("  2,000 adversarial complex matrix tuples (5 stress families, n in [2..5], m in [2..4]):")
    for p, ub in p_bounds:
        print(f"    p = {p:4.2f}: max observed ratio = {max_ratios[p]:.8f} <= proved bound {ub:.8f}")
    print(f"  Adversarial violations = {adv_violations}")
    assert adv_violations == 0
    print("  [PASS] Theorem 2 verified with 0 violations.\n")


# =============================================================================
# 3. THEOREM 3C: FIXED (n=5, m=2) ALL-p WITNESS + PARITY MONOTONICITY
# =============================================================================
def palin_ratio_mp(v, p):
    # v has length k + 2 (n = k + 3)
    L = len(v)
    c = [mp.sqrt(v[j] * v[L - 1 - j]) for j in range(L)]
    N = c[0] ** p + sum((c[j] + c[j + 1]) ** p for j in range(L - 1)) + c[-1] ** p
    D = v[0] ** p + sum((v[j + 1] + v[L - 1 - j]) ** p for j in range(L - 1)) + v[0] ** p
    return (N / D) ** (1 / p)


def verify_theorem_3c():
    print("=" * 78)
    print("SECTION 3: Theorem 3C — Fixed (n=5, m=2) All-p Witness & Parity Monotonicity")
    print("=" * 78)

    p_list = ["1.001", "1.1", "1.25", "1.5", "2", "3", "5", "10", "50", "100"]
    print("  50-digit direct 5x5 matrix verification using Lean closed-form (t, delta):")
    for p_str in p_list:
        dps_needed = 1400 if p_str == "1.001" else (120 if float(p_str) >= 50 else 60)
        with mp.workdps(dps_needed):
            p = mp.mpf(p_str)
            a = mp.power(2, (1 - 1 / p) / 2)
            Lp_pow = mp.power(2, (p - 3) / 2) + mp.power(2, -(p + 1) / 2)
            Lp = Lp_pow ** (1 / p)
            # Exact closed-form (t, delta) from Lean lemma `tail_pad_strict_gt`:
            v0 = a ** 2
            c0 = a
            M = Lp_pow
            t = 2 * M * (v0 / c0) ** (p - 1)
            r32 = mp.power(mp.mpf(3) / 2, 1 / (p - 1))
            d1 = v0 * (r32 - 1)
            d2 = (p * v0 ** (p - 1) / (4 * t ** (2 * p))) ** (1 / (p - 1))
            delta = min(d1, d2)

            # Build exact 5x5 matrices wit5A1, wit5A2 in high-precision mpmath!
            sd = mp.sqrt(delta)
            u1p = [t * sd, mp.mpf(0), mp.mpf(0), sd, mp.mpf(0)]
            u1m = [t * sd, mp.mpf(0), mp.mpf(0), -sd, mp.mpf(0)]
            v1p = [mp.mpf(0), sd, mp.mpf(0), mp.mpf(0), t * sd]
            v1m = [mp.mpf(0), sd, mp.mpf(0), mp.mpf(0), -t * sd]
            u2p = [mp.mpf(0), a, mp.mpf(1), mp.mpf(0), mp.mpf(0)]
            u2m = [mp.mpf(0), a, mp.mpf(-1), mp.mpf(0), mp.mpf(0)]
            v2p = [mp.mpf(0), mp.mpf(0), mp.mpf(1), a, mp.mpf(0)]
            v2m = [mp.mpf(0), mp.mpf(0), mp.mpf(1), -a, mp.mpf(0)]

            A1 = mp.matrix([[u1p[i] * v1p[j] + u2p[i] * v2p[j] for j in range(5)] for i in range(5)])
            A2 = mp.matrix([[u1m[i] * v1m[j] + u2m[i] * v2m[j] for j in range(5)] for i in range(5)])

            # Verify S(A1) + S(A2) and S(A1+A2) via matrix squares!
            Asum = A1 + A2
            d_R = [mp.mpf(0), 2 * t * delta, 2 * a, 2 * a, 2 * t * delta]
            d_L = [2 * t * delta, 2 * a, 2 * a, 2 * t * delta, mp.mpf(0)]
            DR_sq = mp.diag([x ** 2 for x in d_R])
            DL_sq = mp.diag([x ** 2 for x in d_L])
            err_sum = mp.mnorm(Asum.T * Asum - DR_sq) + mp.mnorm(Asum * Asum.T - DL_sq)
            assert err_sum < mp.mpf("1e-45")

            R1 = mp.matrix([[v1p[i]*v1p[j] + v2p[i]*v2p[j] for j in range(5)] for i in range(5)])
            L1 = mp.matrix([[u1p[i]*u1p[j] + u2p[i]*u2p[j] for j in range(5)] for i in range(5)])
            R2 = mp.matrix([[v1m[i]*v1m[j] + v2m[i]*v2m[j] for j in range(5)] for i in range(5)])
            L2 = mp.matrix([[u1m[i]*u1m[j] + u2m[i]*u2m[j] for j in range(5)] for i in range(5)])
            err_12 = (mp.mnorm(R1 * R1 - A1.T * A1) + mp.mnorm(L1 * L1 - A1 * A1.T)
                      + mp.mnorm(R2 * R2 - A2.T * A2) + mp.mnorm(L2 * L2 - A2 * A2.T))
            assert err_12 < mp.mpf("1e-45")

            S_sum_diag = [t * delta, a + t * delta, 2 * a, a + t * delta, t * delta]
            sum_S_diag = [t ** 2 * delta, a ** 2 + delta, mp.mpf(2), a ** 2 + delta, t ** 2 * delta]
            err_diag = mp.mnorm(mp.mpf("0.5") * (R1 + L1 + R2 + L2) - mp.diag(sum_S_diag))
            assert err_diag < mp.mpf("1e-45")

            ratio = (sum(x ** p for x in S_sum_diag) / sum(x ** p for x in sum_S_diag)) ** (1 / p)
            gap = ratio - Lp
            assert gap > 0
            print(f"    p = {p_str:>5}: ratio = {mp.nstr(ratio, 15)} > L_p = {mp.nstr(Lp, 15)} (gap = +{mp.nstr(gap, 4)})")

    # Verify parity monotonicity via explicit tail-padding chain:
    # Odd chain: K_p^{(3)} < K_p^{(5)} < K_p^{(7)}
    # Even chain: 1 < K_p^{(4)} < K_p^{(6)} < K_p^{(8)} (starting from Lean base case K_p^{(4)} > 1!)
    print("  Parity monotonicity check (explicit tail-padding chain from Lean base cases):")
    for p_str in ["1.25", "1.5", "2", "3", "5"]:
        p = mp.mpf(p_str)
        # Odd chain starting at n = 3 (v = [a^2, 1])
        a = mp.power(2, (1 - 1 / p) / 2)
        v3 = [a ** 2, mp.mpf(1)]
        r3 = palin_ratio_mp(v3, p)
        # Pad twice using tail_pad_strict_gt
        def pad_once(v, p):
            M = palin_ratio_mp(v, p) ** p
            v0 = v[0]
            c0 = mp.sqrt(v[0] * v[-1])
            t = 2 * M * (v0 / c0) ** (p - 1)
            r32 = mp.power(mp.mpf(3) / 2, 1 / (p - 1))
            d1 = v0 * (r32 - 1)
            d2 = (p * v0 ** (p - 1) / (4 * t ** (2 * p))) ** (1 / (p - 1))
            delta = min(d1, d2)
            return [t ** 2 * delta] + list(v) + [delta]
        v5 = pad_once(v3, p)
        v7 = pad_once(v5, p)
        r5 = palin_ratio_mp(v5, p)
        r7 = palin_ratio_mp(v7, p)
        assert 1 < r3 < r5 < r7

        # Even chain starting at Lean base case Kpow_one_gt_one (n = 4, w = [4*delta, 1, delta])
        d_base = min(mp.mpf("0.25"), (p / (2 * mp.power(4, p))) ** (1 / (p - 1)))
        v4 = [4 * d_base, mp.mpf(1), d_base]
        r4 = palin_ratio_mp(v4, p)
        v6 = pad_once(v4, p)
        v8 = pad_once(v6, p)
        r6 = palin_ratio_mp(v6, p)
        r8 = palin_ratio_mp(v8, p)
        assert 1 < r4 < r6 < r8
        print(f"    p = {p_str:>4}: odd  1 < {mp.nstr(r3,10)} < {mp.nstr(r5,10)} < {mp.nstr(r7,10)} | "
              f"even 1 < {mp.nstr(r4,10)} < {mp.nstr(r6,10)} < {mp.nstr(r8,10)}")
    print("  [PASS] Theorem 3C verified in 50-digit arithmetic.\n")


# =============================================================================
# 4. THEOREM 3E: SYMBOLIC + 50-DIGIT DIMENSION-3 PITCHFORK BIFURCATION
# =============================================================================
def verify_theorem_3e():
    print("=" * 78)
    print("SECTION 4: Theorem 3E — Analytic Dimension-3 Pitchfork Bifurcation")
    print("=" * 78)

    # 4A. Exact SymPy verification of ALL identities used in the Lean 4 proof
    p, L, t = sp.symbols("p L t", positive=True)
    y, z = sp.symbols("y z", positive=True)
    a = sp.Symbol("a", positive=True)

    # (i) Closed-form g(p) reduces identically to p * H(y, z) / (4 y^2 (2 + z))
    # using a^2 = y, a^(2p) = z/2, 2^p = z:
    A = 2 * p - z - 4
    B = 4 * p + 2 * z
    C = -2 * p * z - 2 * p + z
    H_yz = A * y ** 2 + B * y + C
    g_from_line231 = p * (
        -(z * (y - 1) ** 2 + 4 * (y ** 2 + 1) - 2 * p * (y + 1) ** 2) / (4 * y ** 2 * (2 + z))
        - 8 * (z / 2) * (p - 1) / (4 * y ** 2 * (z + 2 * (z / 2)))
    )
    assert sp.simplify(g_from_line231 - p * H_yz / (4 * y ** 2 * (2 + z))) == 0

    # (ii) Region p >= 2 exact quadratic discriminant identity:
    # +4 A H = (2 A y + B)^2 + 8 (z - 2p)(z + 2)(p - 1)
    assert sp.expand(4 * A * H_yz - ((2 * A * y + B) ** 2 + 8 * (z - 2 * p) * (z + 2) * (p - 1))) == 0

    # (iii) Exact H'''(p) formulas on [1, 2]:
    f1 = (8 * p - 16) * sp.exp(-2 * L / p)
    f2 = 8 * p * sp.exp(-L / p)
    f3 = -(2 * p - 1) * sp.exp(L * p)
    f4 = -4 * sp.exp(L * (p - 2 / p))
    f5 = 4 * sp.exp(L * (p - 1 / p))
    H_sym = f1 + f2 + f3 + f4 + f5 - 2 * p
    x = 1 / p
    assert sp.simplify(sp.diff(f1, p, 3) - (-32 * L / p ** 6) * sp.exp(-2 * L / p) * (
        3 * (L + 2) * p ** 2 - 2 * L * (6 + L) * p + 4 * L ** 2)) == 0
    assert sp.simplify(sp.diff(f2, p, 3) - (-8 * L ** 2 * (3 * p - L) / p ** 5) * sp.exp(-L / p)) == 0
    assert sp.simplify(sp.diff(f4, p, 3) - (-4 * sp.exp(L * (p - 2 / p)) * L / (1 + 2 * x ** 2) * (
        (L * (1 + 2 * x ** 2) ** 2 - 6 * x ** 3) ** 2 + 12 * x ** 4 * (1 - x ** 2)))) == 0
    P1 = L ** 2 * (1 + x ** 2) ** 3 - 6 * L * x ** 3 * (1 + x ** 2) + 6 * x ** 4
    assert sp.simplify(sp.diff(f3 + f5, p, 3) - sp.exp(L * p) * (
        4 * sp.exp(-L * x) * L * P1 - (2 * p * L - L + 6) * L ** 2)) == 0

    # (iv) 7-term positive Bernstein certificate for P1_hi(x) <= 8/5 on x in [1/2, 1]
    u, v = sp.symbols("u v")
    xb = (2 * u + v) / 2
    P1_hom = (sp.Rational(694, 1000) ** 2 * ((u + v) ** 2 + xb ** 2) ** 3
              - 6 * sp.Rational(693, 1000) * xb ** 3 * (u + v) * ((u + v) ** 2 + xb ** 2)
              + 6 * xb ** 4 * (u + v) ** 2)
    bern_poly = sp.Poly(sp.expand(sp.Rational(8, 5) * (u + v) ** 6 - P1_hom), u, v)
    assert all(c > 0 for c in bern_poly.coeffs())

    # (v) Exact phi''(0) = N3(0) * g(p)
    tt = sp.Symbol("tt", real=True)
    s = a ** 2
    c1 = sp.sqrt((s + tt) * (1 + tt))
    c2 = sp.sqrt((1 - tt) * (s - tt))
    N3 = c1 ** p + (c1 + c2) ** p + c2 ** p
    D3 = (s + tt) ** p + 2 ** p + (s - tt) ** p
    N0 = 2 * a ** p + (2 * a) ** p
    D0 = 2 * a ** (2 * p) + 2 ** p
    phi_d2_0 = sp.simplify(sp.diff(N3 - (N0 / D0) * D3, tt, 2).subs(tt, 0))
    g_exact = p * (-a ** (p - 4) * D0 * (2 ** p * (a ** 2 - 1) ** 2 + 4 * (a ** 4 + 1) - 2 * p * (a ** 2 + 1) ** 2)
                   - 8 * a ** (2 * p - 4) * N0 * (p - 1)) / (4 * D0 * N0)
    assert sp.simplify(phi_d2_0 - N0 * g_exact) == 0
    print("  SymPy exact checks: g(p)<->H(p), +4AH SOS, H'''(p) 4-term & Bernstein, phi''(0) ALL diff = 0.")

    # 4B. 50-digit unique root p_* and global sign verification
    def H_mp(pv):
        pv = mp.mpf(pv)
        return ((8 * pv - 16) * mp.power(2, -2 / pv) + 8 * pv * mp.power(2, -1 / pv)
                - 2 * pv - (2 * pv - 1) * mp.power(2, pv)
                - 4 * mp.power(2, pv - 2 / pv) + 4 * mp.power(2, pv - 1 / pv))

    p_star = mp.findroot(H_mp, mp.mpf("1.4154666"))
    print(f"  Unique pitchfork root p_* (50d) = {mp.nstr(p_star, 50)}")
    assert mp.mpf("1.4154") < p_star < mp.mpf("1.4155")
    assert H_mp(mp.mpf("1.4154")) > 0
    assert H_mp(mp.mpf("1.4155")) < 0

    # Verify g(p) > 0 on (1, p_*) and g(p) < 0 on (p_*, 10]
    for pv in ["1.001", "1.1", "1.25", "1.4", "1.4154"]:
        assert H_mp(pv) > 0
    for pv in ["1.4155", "1.5", "1.75", "2.0", "3.0", "5.0", "10.0"]:
        assert H_mp(pv) < 0

    # 4C. Direct 50-digit 3x3 rank-1 matrix verification at p = 5/4
    p54 = mp.mpf(5) / 4
    Lp54 = hernandez_Lp_mp(p54)
    for label, s_val, t_val in [
        ("Algebraic-parameter witness (s = 2^(1/5), t = 2/5)", mp.power(2, mp.mpf(1) / 5), mp.mpf(2) / 5),
        ("Lean rational witness (s = 23/20, t = 2/5)", mp.mpf(23) / 20, mp.mpf(2) / 5),
    ]:
        up = [mp.sqrt(s_val + t_val), mp.sqrt(1 - t_val), mp.mpf(0)]
        um = [mp.sqrt(s_val + t_val), -mp.sqrt(1 - t_val), mp.mpf(0)]
        vp = [mp.mpf(0), mp.sqrt(1 + t_val), mp.sqrt(s_val - t_val)]
        vm = [mp.mpf(0), mp.sqrt(1 + t_val), -mp.sqrt(s_val - t_val)]
        A1 = mp.matrix([[up[i] * vp[j] for j in range(3)] for i in range(3)])
        A2 = mp.matrix([[um[i] * vm[j] for j in range(3)] for i in range(3)])
        # Verify S(A1)+S(A2) = diag(s+t, 2, s-t) and S(A1+A2) = diag(c1, c1+c2, c2)
        c1 = mp.sqrt((s_val + t_val) * (1 + t_val))
        c2 = mp.sqrt((1 - t_val) * (s_val - t_val))
        Asum = A1 + A2
        assert mp.mnorm(Asum.T * Asum - mp.diag([mp.mpf(0), 4 * c1 ** 2, 4 * c2 ** 2])) < mp.mpf("1e-45")
        assert mp.mnorm(Asum * Asum.T - mp.diag([4 * c1 ** 2, 4 * c2 ** 2, mp.mpf(0)])) < mp.mpf("1e-45")
        R1 = mp.matrix([[vp[i] * vp[j] for j in range(3)] for i in range(3)])
        L1 = mp.matrix([[up[i] * up[j] for j in range(3)] for i in range(3)])
        R2 = mp.matrix([[vm[i] * vm[j] for j in range(3)] for i in range(3)])
        L2 = mp.matrix([[um[i] * um[j] for j in range(3)] for i in range(3)])
        assert mp.mnorm(R1 * R1 - A1.T * A1) + mp.mnorm(L1 * L1 - A1 * A1.T) < mp.mpf("1e-45")
        assert mp.mnorm(R2 * R2 - A2.T * A2) + mp.mnorm(L2 * L2 - A2 * A2.T) < mp.mpf("1e-45")
        assert mp.mnorm(mp.mpf("0.5") * (R1 + L1 + R2 + L2) - mp.diag([s_val + t_val, mp.mpf(2), s_val - t_val])) < mp.mpf("1e-45")
        ratio = ((c1 ** p54 + (c1 + c2) ** p54 + c2 ** p54)
                 / ((s_val + t_val) ** p54 + mp.power(2, p54) + (s_val - t_val) ** p54)) ** (1 / p54)
        assert ratio > Lp54
        print(f"  {label}:")
        print(f"    ratio = {mp.nstr(ratio, 20)} > L_(5/4) = {mp.nstr(Lp54, 20)} (gap = +{mp.nstr(ratio - Lp54, 6)})")

    print("  [PASS] Theorem 3E verified symbolically and in 50-digit arithmetic.\n")


def main():
    t0 = time.perf_counter()
    verify_lemma_1b()
    verify_theorem_2()
    verify_theorem_3c()
    verify_theorem_3e()
    dt = time.perf_counter() - t0
    print("=" * 78)
    print(f"ALL VERIFICATIONS PASSED (0 failures, elapsed {dt:.2f}s)")
    print("=" * 78)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
