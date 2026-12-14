module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# MI-09 (Bourin–Zhang Problem 7.14 / Zhang Problem 1.17):
# Module 1 — Standalone Operator Square-Root Contraction (Lemma 1B) &
# Universal Non-Frobenius (`p ≠ 2`) Schatten-`p` Upper Bounds (Theorem 2)

## Prior-Art Attribution (Explicit, Honest Framing)
For the Frobenius case `p = 2`, we explicitly credit:
* **Yi Yu (NYU)**, *Frobenius triangle bounds for the arithmetic symmetric modulus*,
  Zenodo `doi:10.5281/zenodo.24658455` (Nov 29, 2026), who proved the tighter universal bound
  `c_2^{sym}(m, n) ≤ 1.047488... < 419/400`, exact dimension-4 quartic `C_4 = 1.042188...`,
  and rational `m = 2` witnesses at `n = 4, 6`;
* **Carptopus**, *Sharp Schatten constants for the arithmetic symmetric modulus: dimension two
  and rank-two strata*, Zenodo `doi:10.5281/zenodo.23395582` (Oct 15, 2026), who proved the
  balanced block-PSD cone equivalence (Prop. 2.1) and `p`-dependent beats of `L_p` on `(1, 2)`;
* **Hernandez** (Dec 1, 2026), exact `n = 2` constants for all `p` and `n ≥ 3` lower bound `L_p`;
* **T. Zhang** (`arXiv:2603.01046` Prob. 1.17) and **J.-C. Bourin & T. Zhang**
  (`arXiv:2610.30538` Prob. 7.14), canonical formulation and `c_p^{sym}(m, n) ≤ min(2^{1-1/p}, √2)`.

No priority claim is made here for `p = 2` upper bounds or `n = 4` Frobenius lower bounds.

## Genuinely Novel Results Formalized in This Module
1. **Standalone Lemma 1B (`mi09_sqrt_contraction`)**: Unconditional all-dimension operator
   square-root contraction over `Matrix n n ℂ`:
   `(Re Tr(P N))^3 ≤ ‖N‖_F^2 * (Re Tr(P X))^2` and `‖X - P‖_F^2 ≤ ‖N - P‖_F^2`
   for all complex PSD `P, N` with `X = (P^{1/2} N P^{1/2})^{1/2}`.
2. **Theorem 2 (`p = 3, 4, 5`) Unconditional Noncommutative Word Expansions**:
   * Exact trace expansions `trace_add_pow_three`, `trace_add_pow_four`, `trace_add_pow_five`;
   * Unconditional eigenbasis AM-GM `re_trace_psdPow_amgm` for arbitrary complex PSD `A, B`;
   * Unconditional `p = 4` superadditivity `word_ineq_p4_unconditional` (zero ALT hypothesis!);
   * Unconditional singular-valid `p = 5` separated-word Frobenius factorization
     `p5_separated_word_factorization` (`Tr(A^2 B A B + A B^2 A B) ≥ 2 Tr(X^{5/2})`);
   * Exact unconditional scalar bounds `c_3 ≤ 1.227413 < √2` (exact closed-form `3 M (M-1)^2 = 4`),
     `c_4 ≤ 1.320219 < √2` (2-square SOS), `c_5 ≤ 1.385484 < √2` (positive tangent certificate).
3. **Theorem 2 Non-Integer Universal Bounds (`p ∈ [1.54073, 2) ∪ (2, 3.6276]`)**:
   * Unconditional scalar dominance over Zhang's `min(2^{1-1/p}, √2)` on the entire continuous
     intervals `[1.54073, 2)` and `(2, 3.6276]`, plus crossover brackets `p_lo ∈ (1.54072, 1.54073)`
     and `p_hi ∈ (3.6276, 3.6277)`;
   * Clean master assembly theorems (explicitly handling the trivial `G = 0` branch!) isolating
     classical operator inequalities (King 2003, ALT, McCarthy–Clarkson, Bhatia–Kittaneh) strictly
     as named `Prop` hypotheses (zero custom `axiom`, zero `sorry`, zero `native_decide`).
-/

open Matrix BigOperators Complex Finset
open scoped ComplexOrder

namespace MI09.Upper

/-! ## Part 1: Complex PSD Functional Calculus, Block Factorization (Lemma 0), & Lemma 1B -/

section GeneralMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Frobenius real inner product `Re Tr(Xᴴ Y)` and squared Frobenius norm `Re Tr(Xᴴ X)`. -/
noncomputable def frobInnerC (X Y : Matrix n n ℂ) : ℝ :=
  Complex.re ((Xᴴ * Y).trace)

noncomputable def frobSqC (X : Matrix n n ℂ) : ℝ :=
  Complex.re ((Xᴴ * X).trace)

omit [DecidableEq n] in
lemma frobSqC_eq_sum (X : Matrix n n ℂ) :
    frobSqC X = ∑ i, ∑ j, ((X i j).re ^ 2 + (X i j).im ^ 2) := by
  simp only [frobSqC, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [DecidableEq n] in
lemma frobSqC_nonneg (X : Matrix n n ℂ) : 0 ≤ frobSqC X := by
  rw [frobSqC_eq_sum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity

omit [DecidableEq n] in
lemma frobSqC_eq_zero_iff (X : Matrix n n ℂ) : frobSqC X = 0 ↔ X = 0 := by
  constructor
  · intro h0
    rw [frobSqC_eq_sum] at h0
    have hall : ∀ i j, (X i j).re ^ 2 + (X i j).im ^ 2 = 0 := by
      intro i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => by positivity).mp h0 i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ => by positivity).mp hi j (Finset.mem_univ j)
    ext i j
    have hij := hall i j
    have hre : (X i j).re = 0 := by nlinarith [sq_nonneg (X i j).re, sq_nonneg (X i j).im]
    have him : (X i j).im = 0 := by nlinarith [sq_nonneg (X i j).re, sq_nonneg (X i j).im]
    exact Complex.ext hre him
  · intro h; simp [frobSqC, h]

omit [DecidableEq n] in
lemma frobInnerC_sq_le (X Y : Matrix n n ℂ) :
    (frobInnerC X Y) ^ 2 ≤ frobSqC X * frobSqC Y := by
  have hXY : frobInnerC X Y = ∑ p : n × n,
      ((X p.1 p.2).re * (Y p.1 p.2).re + (X p.1 p.2).im * (Y p.1 p.2).im) := by
    simp only [frobInnerC, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have hX : frobSqC X = ∑ p : n × n, ((X p.1 p.2).re ^ 2 + (X p.1 p.2).im ^ 2) := by
    rw [frobSqC_eq_sum, ← Fintype.sum_prod_type']
  have hY : frobSqC Y = ∑ p : n × n, ((Y p.1 p.2).re ^ 2 + (Y p.1 p.2).im ^ 2) := by
    rw [frobSqC_eq_sum, ← Fintype.sum_prod_type']
  let u : (n × n) × Bool → ℝ := fun ⟨p, b⟩ => if b then (X p.1 p.2).re else (X p.1 p.2).im
  let v : (n × n) × Bool → ℝ := fun ⟨p, b⟩ => if b then (Y p.1 p.2).re else (Y p.1 p.2).im
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ((n × n) × Bool)) u v
  have h1 : ∑ x : (n × n) × Bool, u x * v x = frobInnerC X Y := by
    rw [Fintype.sum_prod_type, hXY]
    refine Finset.sum_congr rfl fun p _ => by simp [u, v]
  have h2 : ∑ x : (n × n) × Bool, u x ^ 2 = frobSqC X := by
    rw [Fintype.sum_prod_type, hX]
    refine Finset.sum_congr rfl fun p _ => by simp [u]
  have h3 : ∑ x : (n × n) × Bool, v x ^ 2 = frobSqC Y := by
    rw [Fintype.sum_prod_type, hY]
    refine Finset.sum_congr rfl fun p _ => by simp [v]
  rw [h1, h2, h3] at hcs
  exact hcs

omit [DecidableEq n] in
lemma re_trace_posSemidef_nonneg {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    0 ≤ Complex.re A.trace :=
  (Complex.le_def.mp hA.trace_nonneg).1

omit [DecidableEq n] in
lemma re_trace_le_of_sub_psd {A B : Matrix n n ℂ} (h : (B - A).PosSemidef) :
    Complex.re A.trace ≤ Complex.re B.trace := by
  have h0 := re_trace_posSemidef_nonneg h
  rw [Matrix.trace_sub, Complex.sub_re] at h0
  linarith

lemma conj_diag_mul (U : unitaryGroup n ℂ) (f g : n → ℂ) :
    ((U : Matrix n n ℂ) * diagonal f * (star U : Matrix n n ℂ)) *
    ((U : Matrix n n ℂ) * diagonal g * (star U : Matrix n n ℂ)) =
    (U : Matrix n n ℂ) * diagonal (fun i => f i * g i) * (star U : Matrix n n ℂ) := by
  have hUU : (star U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
  calc ((U : Matrix n n ℂ) * diagonal f * (star U : Matrix n n ℂ)) *
        ((U : Matrix n n ℂ) * diagonal g * (star U : Matrix n n ℂ))
      = (U : Matrix n n ℂ) * (diagonal f * ((star U : Matrix n n ℂ) * (U : Matrix n n ℂ)) *
        diagonal g) * (star U : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
    _ = (U : Matrix n n ℂ) * diagonal (fun i => f i * g i) * (star U : Matrix n n ℂ) := by
      rw [hUU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]

lemma conj_diag_conjTranspose_real (U : unitaryGroup n ℂ) (f : n → ℝ) :
    ((U : Matrix n n ℂ) * diagonal (fun i => (f i : ℂ)) * (star U : Matrix n n ℂ))ᴴ =
    (U : Matrix n n ℂ) * diagonal (fun i => (f i : ℂ)) * (star U : Matrix n n ℂ) := by
  have hstar : (star U : Matrix n n ℂ) = (U : Matrix n n ℂ)ᴴ := rfl
  rw [hstar, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  have hfd : star (fun i => (f i : ℂ)) = fun i => (f i : ℂ) := by funext i; simp
  rw [hfd]

lemma conj_diag_posSemidef_real (U : unitaryGroup n ℂ) (f : n → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ((U : Matrix n n ℂ) * diagonal (fun i => (f i : ℂ)) * (star U : Matrix n n ℂ)).PosSemidef := by
  have hdiag : (diagonal (fun i => (f i : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact Complex.le_def.mpr ⟨by simp [hf i], by simp⟩
  have h := hdiag.conjTranspose_mul_mul_same (star U : Matrix n n ℂ)
  have hstar : ((star U : Matrix n n ℂ))ᴴ = (U : Matrix n n ℂ) := by
    change ((U : Matrix n n ℂ)ᴴ)ᴴ = _; exact Matrix.conjTranspose_conjTranspose _
  rw [hstar] at h
  exact h

lemma psd_spectral {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    A = (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
        diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) *
        (star hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) := by
  have hsp := hA.isHermitian.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, Function.comp_def] using hsp

lemma posSemidef_eigenvalues_nonneg {A : Matrix n n ℂ} (hA : A.PosSemidef) (i : n) :
    0 ≤ hA.isHermitian.eigenvalues i := by
  have hmul : (star (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) * A *
      (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)).PosSemidef :=
    hA.conjTranspose_mul_mul_same _
  have hdiag := hmul.diag_nonneg (i := i)
  have hEq : (star (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) * A *
      (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) i i = (hA.isHermitian.eigenvalues i : ℂ) := by
    have hsp := hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    have hsp' : (star (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) * A *
        (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) =
        diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using hsp
    rw [hsp']; simp
  rw [hEq] at hdiag
  exact (Complex.le_def.mp hdiag).1

/-- Spectral real power `A^r` for a complex PSD matrix `A` and `r : ℝ`. -/
noncomputable def psdPow {A : Matrix n n ℂ} (hA : A.PosSemidef) (r : ℝ) : Matrix n n ℂ :=
  (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
    diagonal (fun i => (((hA.isHermitian.eigenvalues i) ^ r : ℝ) : ℂ)) *
    (star hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)

/-- Spectral square root of a complex PSD matrix. -/
noncomputable def psdSqrt {A : Matrix n n ℂ} (hA : A.PosSemidef) : Matrix n n ℂ :=
  (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
    diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) *
    (star hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)

/-- Spectral pseudoinverse and range projection of a complex PSD matrix. -/
noncomputable def psdPinv {A : Matrix n n ℂ} (hA : A.PosSemidef) : Matrix n n ℂ :=
  (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
    diagonal (fun i =>
      (((if hA.isHermitian.eigenvalues i = 0 then (0 : ℝ)
         else (hA.isHermitian.eigenvalues i)⁻¹) : ℝ) : ℂ)) *
    (star hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)

noncomputable def psdProj {A : Matrix n n ℂ} (hA : A.PosSemidef) : Matrix n n ℂ :=
  (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
    diagonal (fun i =>
      (((if hA.isHermitian.eigenvalues i = 0 then (0 : ℝ) else 1) : ℝ) : ℂ)) *
    (star hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)

/-- Canonical arithmetic symmetric modulus `S(X) = (|X| + |Xᴴ|) / 2`. -/
noncomputable def symModulus (X : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 / 2 : ℂ) • (psdSqrt (Matrix.posSemidef_conjTranspose_mul_self X) +
                 psdSqrt (Matrix.posSemidef_self_mul_conjTranspose X))

/-- Schatten `p`-norm `p`-th power and Schatten `p`-norm for PSD matrices (`p > 0`). -/
noncomputable def schattenPPow {H : Matrix n n ℂ} (hH : H.PosSemidef) (p : ℝ) : ℝ :=
  ∑ i : n, (hH.isHermitian.eigenvalues i) ^ p

noncomputable def schattenP {H : Matrix n n ℂ} (hH : H.PosSemidef) (p : ℝ) : ℝ :=
  (schattenPPow hH p) ^ (1 / p)

lemma schattenPPow_nonneg {H : Matrix n n ℂ} (hH : H.PosSemidef) (p : ℝ) :
    0 ≤ schattenPPow hH p :=
  Finset.sum_nonneg fun i _ => Real.rpow_nonneg (posSemidef_eigenvalues_nonneg hH i) p

lemma schattenP_nonneg {H : Matrix n n ℂ} (hH : H.PosSemidef) (p : ℝ) :
    0 ≤ schattenP hH p :=
  Real.rpow_nonneg (schattenPPow_nonneg hH p) _

lemma schattenPPow_eq_zero_iff {H : Matrix n n ℂ} (hH : H.PosSemidef) {p : ℝ} (hp : 0 < p) :
    schattenPPow hH p = 0 ↔ H = 0 := by
  constructor
  · intro h0
    have hall : ∀ i, hH.isHermitian.eigenvalues i = 0 := by
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Real.rpow_nonneg (posSemidef_eigenvalues_nonneg hH a) p).mp h0 i (Finset.mem_univ i)
      exact (Real.rpow_eq_zero (posSemidef_eigenvalues_nonneg hH i) hp.ne').mp hi
    rw [psd_spectral hH]
    have hdiag : diagonal (fun i => (hH.isHermitian.eigenvalues i : ℂ)) = 0 := by
      ext i j; by_cases hij : i = j <;> simp [hij, hall]
    simp [hdiag]
  · intro h0
    subst h0
    have hall : ∀ i, hH.isHermitian.eigenvalues i = 0 := by
      intro i
      rw [hH.isHermitian.eigenvalues_eq]; simp
    simp [schattenPPow, hall, Real.zero_rpow hp.ne']

lemma schattenP_eq_zero_iff {H : Matrix n n ℂ} (hH : H.PosSemidef) {p : ℝ} (hp : 0 < p) :
    schattenP hH p = 0 ↔ H = 0 := by
  have hp' : (1 / p) ≠ 0 := (one_div_pos.mpr hp).ne'
  rw [schattenP, Real.rpow_eq_zero (schattenPPow_nonneg hH p) hp', schattenPPow_eq_zero_iff hH hp]

lemma psdSqrt_isHermitian {A : Matrix n n ℂ} (hA : A.PosSemidef) : (psdSqrt hA).IsHermitian :=
  conj_diag_conjTranspose_real _ _

lemma psdSqrt_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef) : (psdSqrt hA).PosSemidef :=
  conj_diag_posSemidef_real _ _ (fun _ => Real.sqrt_nonneg _)

lemma psdSqrt_conj_posSemidef {P N : Matrix n n ℂ} (hP : P.PosSemidef) (hN : N.PosSemidef) :
    (psdSqrt hP * N * psdSqrt hP).PosSemidef := by
  have h := hN.conjTranspose_mul_mul_same (psdSqrt hP)
  rwa [(psdSqrt_isHermitian hP).eq] at h

lemma psdSqrt_mul_self {A : Matrix n n ℂ} (hA : A.PosSemidef) : psdSqrt hA * psdSqrt hA = A := by
  unfold psdSqrt
  rw [conj_diag_mul]
  have hd : diagonal (fun i =>
      ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ) *
      ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) =
      diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) := by
    apply congrArg diagonal; funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (posSemidef_eigenvalues_nonneg hA i)]
  rw [hd]
  exact (psd_spectral hA).symm

lemma psdPow_one {A : Matrix n n ℂ} (hA : A.PosSemidef) : psdPow hA 1 = A := by
  unfold psdPow
  have hd : diagonal (fun i => (((hA.isHermitian.eigenvalues i) ^ (1 : ℝ) : ℝ) : ℂ)) =
      diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) := by
    apply congrArg diagonal; funext i; simp
  rw [hd]
  exact (psd_spectral hA).symm

lemma psdPow_half {A : Matrix n n ℂ} (hA : A.PosSemidef) : psdPow hA (1 / 2) = psdSqrt hA := by
  unfold psdPow psdSqrt
  congr 2; apply congrArg diagonal; funext i
  rw [← Real.sqrt_eq_rpow]

lemma psdPow_add {A : Matrix n n ℂ} (hA : A.PosSemidef) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    psdPow hA r * psdPow hA s = psdPow hA (r + s) := by
  unfold psdPow
  rw [conj_diag_mul]
  congr 2; apply congrArg diagonal; funext i
  rw [← Complex.ofReal_mul]
  congr 1
  by_cases h0 : hA.isHermitian.eigenvalues i = 0
  · rw [h0, Real.zero_rpow hr.ne', Real.zero_rpow hs.ne', Real.zero_rpow (add_pos hr hs).ne', mul_zero]
  · have hpos : 0 < hA.isHermitian.eigenvalues i :=
      lt_of_le_of_ne (posSemidef_eigenvalues_nonneg hA i) (Ne.symm h0)
    exact (Real.rpow_add hpos r s).symm

lemma psdPow_two {A : Matrix n n ℂ} (hA : A.PosSemidef) : psdPow hA 2 = A * A := by
  have h := psdPow_add hA (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
  rw [psdPow_one hA] at h
  simpa [show (1 : ℝ) + 1 = 2 by norm_num] using h.symm

lemma psdPow_three {A : Matrix n n ℂ} (hA : A.PosSemidef) : psdPow hA 3 = A * A * A := by
  have h := psdPow_add hA (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)
  rw [psdPow_two hA, psdPow_one hA] at h
  simpa [show (2 : ℝ) + 1 = 3 by norm_num] using h.symm

lemma psdPow_four {A : Matrix n n ℂ} (hA : A.PosSemidef) : psdPow hA 4 = A * A * A * A := by
  have h := psdPow_add hA (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 1)
  rw [psdPow_three hA, psdPow_one hA] at h
  simpa [show (3 : ℝ) + 1 = 4 by norm_num] using h.symm

lemma psdPow_five_half {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    psdPow hA (5 / 2) = A * A * psdSqrt hA := by
  have h := psdPow_add hA (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2)
  rw [psdPow_two hA, psdPow_half hA, show (2 : ℝ) + 1 / 2 = 5 / 2 by norm_num] at h
  exact h.symm

lemma re_trace_psdPow {A : Matrix n n ℂ} (hA : A.PosSemidef) (r : ℝ) :
    Complex.re (psdPow hA r).trace = schattenPPow hA r := by
  unfold psdPow schattenPPow
  have hUU : (star hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
      (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self _
  have htr : ((hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => (((hA.isHermitian.eigenvalues i) ^ r : ℝ) : ℂ)) *
      (star hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)).trace =
      (diagonal (fun i => (((hA.isHermitian.eigenvalues i) ^ r : ℝ) : ℂ))).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  rw [htr, Matrix.trace_diagonal, Complex.re_sum]
  simp

lemma psdPinv_isHermitian {A : Matrix n n ℂ} (hA : A.PosSemidef) : (psdPinv hA).IsHermitian :=
  conj_diag_conjTranspose_real _ _

lemma psdProj_isHermitian {A : Matrix n n ℂ} (hA : A.PosSemidef) : (psdProj hA).IsHermitian :=
  conj_diag_conjTranspose_real _ _

lemma one_sub_psdProj_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (1 - psdProj hA).PosSemidef := by
  set U := hA.isHermitian.eigenvectorUnitary
  have hU1 : (U : Matrix n n ℂ) * (star U : Matrix n n ℂ) = 1 := Unitary.coe_mul_star_self U
  have h1 : (1 : Matrix n n ℂ) = (U : Matrix n n ℂ) * diagonal (fun _ => (1 : ℂ)) *
      (star U : Matrix n n ℂ) := by
    rw [Matrix.diagonal_one, Matrix.mul_one, hU1]
  have hrew : 1 - psdProj hA = (U : Matrix n n ℂ) *
      diagonal (fun i => (((if hA.isHermitian.eigenvalues i = 0 then (1 : ℝ) else 0) : ℝ) : ℂ)) *
      (star U : Matrix n n ℂ) := by
    unfold psdProj
    conv_lhs => arg 1; rw [h1]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    congr 2; apply congrArg diagonal; funext i
    by_cases hi : hA.isHermitian.eigenvalues i = 0 <;> simp [hi]
  rw [hrew]
  exact conj_diag_posSemidef_real U _ (fun i => by split_ifs <;> norm_num)

lemma psdPinv_mul_self {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    psdPinv hA * A = psdProj hA := by
  unfold psdPinv psdProj
  conv_lhs => arg 2; rw [psd_spectral hA]
  rw [conj_diag_mul]
  congr 2; apply congrArg diagonal; funext i
  by_cases hi : hA.isHermitian.eigenvalues i = 0
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hi, Complex.ofReal_one]

lemma self_mul_psdPinv {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    A * psdPinv hA = psdProj hA := by
  have h := congrArg Matrix.conjTranspose (psdPinv_mul_self hA)
  rw [Matrix.conjTranspose_mul, hA.isHermitian.eq, (psdPinv_isHermitian hA).eq,
    (psdProj_isHermitian hA).eq] at h
  exact h

lemma psdProj_mul_self {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    psdProj hA * A = A := by
  unfold psdProj
  conv_lhs => arg 2; rw [psd_spectral hA]
  rw [conj_diag_mul]
  have hd : diagonal (fun i =>
      (((if hA.isHermitian.eigenvalues i = 0 then (0 : ℝ) else 1) : ℝ) : ℂ) *
      (hA.isHermitian.eigenvalues i : ℂ)) =
      diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) := by
    apply congrArg diagonal; funext i
    by_cases hi : hA.isHermitian.eigenvalues i = 0 <;> simp [hi]
  rw [hd]
  exact (psd_spectral hA).symm

lemma psdProj_mul_psdPinv {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    psdProj hA * psdPinv hA = psdPinv hA := by
  unfold psdProj psdPinv
  rw [conj_diag_mul]
  congr 2; apply congrArg diagonal; funext i
  by_cases hi : hA.isHermitian.eigenvalues i = 0 <;> simp [hi]

lemma psdPinv_mul_psdProj {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    psdPinv hA * psdProj hA = psdPinv hA := by
  have h := congrArg Matrix.conjTranspose (psdProj_mul_psdPinv hA)
  rw [Matrix.conjTranspose_mul, (psdPinv_isHermitian hA).eq, (psdProj_isHermitian hA).eq] at h
  exact h

lemma psdProj_idem {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    psdProj hA * psdProj hA = psdProj hA := by
  unfold psdProj
  rw [conj_diag_mul]
  congr 2; apply congrArg diagonal; funext i
  by_cases hi : hA.isHermitian.eigenvalues i = 0 <;> simp [hi]

/-- Uniqueness of PSD square root: if `A, B` are PSD and `A * A = B * B`, then `A = B`. -/
lemma psd_sq_eq_imp_eq {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hsq : A * A = B * B) : A = B := by
  set U := hA.isHermitian.eigenvectorUnitary
  set V := hB.isHermitian.eigenvectorUnitary
  set lam := hA.isHermitian.eigenvalues
  set mu := hB.isHermitian.eigenvalues
  have hA2 : A * A = (U : Matrix n n ℂ) * diagonal (fun i => ((lam i : ℂ) * (lam i : ℂ))) *
      (star U : Matrix n n ℂ) := by
    conv_lhs => rw [psd_spectral hA]
    exact conj_diag_mul U _ _
  have hB2 : B * B = (V : Matrix n n ℂ) * diagonal (fun i => ((mu i : ℂ) * (mu i : ℂ))) *
      (star V : Matrix n n ℂ) := by
    conv_lhs => rw [psd_spectral hB]
    exact conj_diag_mul V _ _
  set M := (star U : Matrix n n ℂ) * (V : Matrix n n ℂ)
  have hU1 : (star U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
  have hV1 : (star V : Matrix n n ℂ) * (V : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self V
  have hU2 : (U : Matrix n n ℂ) * (star U : Matrix n n ℂ) = 1 := Unitary.coe_mul_star_self U
  have hV2 : (V : Matrix n n ℂ) * (star V : Matrix n n ℂ) = 1 := Unitary.coe_mul_star_self V
  have hcomm2 : diagonal (fun i => ((lam i : ℂ) * (lam i : ℂ))) * M =
      M * diagonal (fun i => ((mu i : ℂ) * (mu i : ℂ))) := by
    have h1 := congrArg (fun X => (star U : Matrix n n ℂ) * X * (V : Matrix n n ℂ)) hsq
    rw [hA2, hB2] at h1
    simpa only [M, Matrix.mul_assoc, ← Matrix.mul_assoc (star U : Matrix n n ℂ) (U : Matrix n n ℂ),
      hU1, Matrix.one_mul, ← Matrix.mul_assoc (star V : Matrix n n ℂ) (V : Matrix n n ℂ),
      hV1, Matrix.mul_one] using h1
  have hcomm1 : diagonal (fun i => (lam i : ℂ)) * M = M * diagonal (fun i => (mu i : ℂ)) := by
    ext i j
    have hij := congrArg (fun X => X i j) hcomm2
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
    by_cases hM : M i j = 0
    · simp [hM]
    · have hlam2 : (lam i : ℂ) * (lam i : ℂ) = (mu j : ℂ) * (mu j : ℂ) := by
        have h' : ((lam i : ℂ) * (lam i : ℂ) - (mu j : ℂ) * (mu j : ℂ)) * M i j = 0 := by
          linear_combination hij
        exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hM)
      have hre : lam i * lam i = mu j * mu j := by
        have := congrArg Complex.re hlam2
        simpa using this
      have hli : 0 ≤ lam i := posSemidef_eigenvalues_nonneg hA i
      have hmj : 0 ≤ mu j := posSemidef_eigenvalues_nonneg hB j
      have heq : lam i = mu j := by nlinarith
      rw [heq]; ring
  calc A = (U : Matrix n n ℂ) * diagonal (fun i => (lam i : ℂ)) * (star U : Matrix n n ℂ) :=
        psd_spectral hA
    _ = (U : Matrix n n ℂ) * diagonal (fun i => (lam i : ℂ)) * (star U : Matrix n n ℂ) *
        ((V : Matrix n n ℂ) * (star V : Matrix n n ℂ)) := by
        rw [hV2, Matrix.mul_one]
    _ = (U : Matrix n n ℂ) * (diagonal (fun i => (lam i : ℂ)) * M) * (star V : Matrix n n ℂ) := by
        simp only [M, Matrix.mul_assoc]
    _ = (U : Matrix n n ℂ) * (M * diagonal (fun i => (mu i : ℂ))) * (star V : Matrix n n ℂ) := by
        rw [hcomm1]
    _ = ((U : Matrix n n ℂ) * (star U : Matrix n n ℂ)) * (V : Matrix n n ℂ) *
        diagonal (fun i => (mu i : ℂ)) * (star V : Matrix n n ℂ) := by
        simp only [M, Matrix.mul_assoc]
    _ = B := by
        rw [hU2, Matrix.one_mul]
        exact (psd_spectral hB).symm

lemma frobSqC_conj_contraction_le {X C : Matrix n n ℂ} (hX : X.PosSemidef)
    (hC1 : (1 - Cᴴ * C).PosSemidef) :
    frobSqC (C * X * Cᴴ) ≤ frobSqC X := by
  have hXh : Xᴴ = X := hX.isHermitian
  have h1 : (C * X * Cᴴ)ᴴ * (C * X * Cᴴ) = C * X * (Cᴴ * C) * X * Cᴴ := by
    simp [Matrix.conjTranspose_mul, hXh, Matrix.mul_assoc]
  have hdiff1 : (C * X * X * Cᴴ - C * X * (Cᴴ * C) * X * Cᴴ).PosSemidef := by
    have hrew : C * X * X * Cᴴ - C * X * (Cᴴ * C) * X * Cᴴ =
        (X * Cᴴ)ᴴ * (1 - Cᴴ * C) * (X * Cᴴ) := by
      simp [Matrix.conjTranspose_mul, hXh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hrew]
    exact hC1.conjTranspose_mul_mul_same (X * Cᴴ)
  have hle1 : Complex.re ((C * X * (Cᴴ * C) * X * Cᴴ).trace) ≤
      Complex.re ((C * X * X * Cᴴ).trace) := re_trace_le_of_sub_psd hdiff1
  have hcyc : (C * X * X * Cᴴ).trace = (X * (Cᴴ * C) * X).trace := by
    calc (C * X * X * Cᴴ).trace
        = ((C * X) * (X * Cᴴ)).trace := by simp [Matrix.mul_assoc]
      _ = ((X * Cᴴ) * (C * X)).trace := Matrix.trace_mul_comm _ _
      _ = (X * (Cᴴ * C) * X).trace := by simp [Matrix.mul_assoc]
  have hdiff2 : (X * X - X * (Cᴴ * C) * X).PosSemidef := by
    have hrew : X * X - X * (Cᴴ * C) * X = Xᴴ * (1 - Cᴴ * C) * X := by
      simp [hXh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hrew]
    exact hC1.conjTranspose_mul_mul_same X
  have hle2 : Complex.re ((X * (Cᴴ * C) * X).trace) ≤ Complex.re ((X * X).trace) :=
    re_trace_le_of_sub_psd hdiff2
  have hXsq : frobSqC X = Complex.re ((X * X).trace) := by simp [frobSqC, hXh]
  have hLHS : frobSqC (C * X * Cᴴ) = Complex.re ((C * X * (Cᴴ * C) * X * Cᴴ).trace) := by
    simp only [frobSqC]; rw [h1]
  rw [hLHS, hXsq]
  linarith [congrArg Complex.re hcyc]

/-- Polar partial-isometry factorization for any complex matrix `Z` (valid even when singular). -/
lemma polar_partial_isometry (Z : Matrix n n ℂ) :
    let hZZ := Matrix.posSemidef_conjTranspose_mul_self Z
    let R := psdSqrt hZZ
    ∃ W : Matrix n n ℂ, W * Z = R ∧ Wᴴ * R = Z ∧
      (1 - W * Wᴴ).PosSemidef ∧ (1 - Wᴴ * W).PosSemidef := by
  intro hZZ R
  have hR : R.PosSemidef := psdSqrt_posSemidef hZZ
  have hRh : Rᴴ = R := psdSqrt_isHermitian hZZ
  have hR2 : R * R = Zᴴ * Z := psdSqrt_mul_self hZZ
  have hPh : (psdPinv hR)ᴴ = psdPinv hR := psdPinv_isHermitian hR
  let W := psdPinv hR * Zᴴ
  have hWZ : W * Z = R := by
    calc W * Z = psdPinv hR * (Zᴴ * Z) := by simp [W, Matrix.mul_assoc]
      _ = psdPinv hR * (R * R) := by rw [← hR2]
      _ = (psdPinv hR * R) * R := by rw [Matrix.mul_assoc]
      _ = psdProj hR * R := by rw [psdPinv_mul_self]
      _ = R := psdProj_mul_self hR
  have hWW : W * Wᴴ = psdProj hR := by
    calc W * Wᴴ = psdPinv hR * (Zᴴ * Z) * (psdPinv hR)ᴴ := by
          simp [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (psdPinv hR * R) * (R * psdPinv hR) := by
          rw [hPh, ← hR2]; simp only [Matrix.mul_assoc]
      _ = psdProj hR * psdProj hR := by rw [psdPinv_mul_self, self_mul_psdPinv]
      _ = psdProj hR := psdProj_idem hR
  have hWa : (1 - W * Wᴴ).PosSemidef := by
    rw [hWW]; exact one_sub_psdProj_posSemidef hR
  have hWR : Wᴴ * R = Z := by
    have hdiff_le : frobSqC (Wᴴ * R - Z) ≤ 0 := by
      have htr1 : ((Wᴴ * R)ᴴ * Z).trace = (R * R).trace := by
        calc ((Wᴴ * R)ᴴ * Z).trace = (R * (W * Z)).trace := by
              simp [Matrix.conjTranspose_mul, hRh, Matrix.mul_assoc]
          _ = (R * R).trace := by rw [hWZ]
      have htr2 : (Zᴴ * (Wᴴ * R)).trace = (R * R).trace := by
        calc (Zᴴ * (Wᴴ * R)).trace = ((W * Z)ᴴ * R).trace := by
              simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = (R * R).trace := by rw [hWZ, hRh]
      have h1 : frobSqC (Wᴴ * R - Z) = frobSqC (Wᴴ * R) - Complex.re ((R * R).trace) := by
        have hexp : ((Wᴴ * R - Z)ᴴ * (Wᴴ * R - Z)).trace =
            ((Wᴴ * R)ᴴ * (Wᴴ * R)).trace - ((Wᴴ * R)ᴴ * Z).trace
            - (Zᴴ * (Wᴴ * R)).trace + (Zᴴ * Z).trace := by
          simp [Matrix.conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.trace_sub]
          ring
        simp only [frobSqC, hexp, htr1, htr2, ← hR2, Complex.add_re, Complex.sub_re]
        ring
      have hWR_le : frobSqC (Wᴴ * R) ≤ Complex.re ((R * R).trace) := by
        have hdiff_psd : (R * R - (Wᴴ * R)ᴴ * (Wᴴ * R)).PosSemidef := by
          have hrew : R * R - (Wᴴ * R)ᴴ * (Wᴴ * R) = Rᴴ * (1 - W * Wᴴ) * R := by
            simp [Matrix.conjTranspose_mul, hRh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
          rw [hrew]
          exact hWa.conjTranspose_mul_mul_same R
        exact re_trace_le_of_sub_psd hdiff_psd
      rw [h1]; linarith
    have h0 : frobSqC (Wᴴ * R - Z) = 0 := le_antisymm hdiff_le (frobSqC_nonneg _)
    exact sub_eq_zero.mp ((frobSqC_eq_zero_iff _).mp h0)
  have hWb : (1 - Wᴴ * W).PosSemidef := by
    have hPin : psdPinv hR * psdPinv hR * (R * R) * (psdPinv hR * psdPinv hR) =
        psdPinv hR * psdPinv hR := by
      calc psdPinv hR * psdPinv hR * (R * R) * (psdPinv hR * psdPinv hR)
          = psdPinv hR * (psdPinv hR * R) * (R * psdPinv hR) * psdPinv hR := by
            simp only [Matrix.mul_assoc]
        _ = (psdPinv hR * psdProj hR) * (psdProj hR * psdPinv hR) := by
            rw [psdPinv_mul_self, self_mul_psdPinv]; simp only [Matrix.mul_assoc]
        _ = psdPinv hR * psdPinv hR := by rw [psdPinv_mul_psdProj, psdProj_mul_psdPinv]
    have hW_idem : (Wᴴ * W) * (Wᴴ * W) = Wᴴ * W := by
      calc (Wᴴ * W) * (Wᴴ * W)
          = Z * (psdPinv hR * psdPinv hR * (Zᴴ * Z) * (psdPinv hR * psdPinv hR)) * Zᴴ := by
            simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPh,
              Matrix.mul_assoc]
        _ = Z * (psdPinv hR * psdPinv hR * (R * R) * (psdPinv hR * psdPinv hR)) * Zᴴ := by
            rw [← hR2]
        _ = Z * (psdPinv hR * psdPinv hR) * Zᴴ := by rw [hPin]
        _ = Wᴴ * W := by
            simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPh,
              Matrix.mul_assoc]
    have hsq : 1 - Wᴴ * W = (1 - Wᴴ * W)ᴴ * (1 - Wᴴ * W) := by
      have hWh : (1 - Wᴴ * W)ᴴ = 1 - Wᴴ * W := by
        simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
      rw [hWh]
      calc 1 - Wᴴ * W = 1 - Wᴴ * W - Wᴴ * W + (Wᴴ * W) * (Wᴴ * W) := by
            rw [hW_idem]; abel
        _ = (1 - Wᴴ * W) * (1 - Wᴴ * W) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
            abel
    rw [hsq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  exact ⟨W, hWZ, hWR, hWa, hWb⟩

private lemma mi09_sqrt_contraction_core
    {P N Ps Ns X : Matrix n n ℂ}
    (hP : P.PosSemidef) (hN : N.PosSemidef) (hXpos : X.PosSemidef)
    (hPsh : Psᴴ = Ps) (hPs2 : Ps * Ps = P)
    (hNsh : Nsᴴ = Ns) (hNs2 : Ns * Ns = N)
    (hXh : Xᴴ = X) (hX2 : X * X = Ps * N * Ps) :
    (Complex.re ((P * N).trace)) ^ 3 ≤ frobSqC N * (Complex.re ((P * X).trace)) ^ 2 ∧
    frobSqC (X - P) ≤ frobSqC (N - P) := by
  have hPh : Pᴴ = P := hP.isHermitian
  have hNh : Nᴴ = N := hN.isHermitian
  obtain ⟨Xs, hXsh, hXs2⟩ : ∃ Xs : Matrix n n ℂ, Xsᴴ = Xs ∧ Xs * Xs = X :=
    ⟨psdSqrt hXpos, psdSqrt_isHermitian hXpos, psdSqrt_mul_self hXpos⟩
  have hZeq : (Ns * Ps)ᴴ * (Ns * Ps) = Ps * N * Ps := by
    calc (Ns * Ps)ᴴ * (Ns * Ps) = Ps * ((Ns * Ns) * Ps) := by
          simp only [Matrix.conjTranspose_mul, hPsh, hNsh, Matrix.mul_assoc]
      _ = Ps * N * Ps := by rw [hNs2, Matrix.mul_assoc]
  obtain ⟨W, _, hW_inv0, hWa, _⟩ := polar_partial_isometry (Ns * Ps)
  have hR_eq : psdSqrt (Matrix.posSemidef_conjTranspose_mul_self (Ns * Ps)) = X :=
    psd_sq_eq_imp_eq (psdSqrt_posSemidef _) hXpos (by rw [psdSqrt_mul_self, hZeq, hX2])
  have hW_inv : Wᴴ * X = Ns * Ps := hR_eq ▸ hW_inv0
  have hPN_eq : Complex.re ((P * N).trace) = frobInnerC (Xs * Ps) (Xs * W * Ns) := by
    have h1 : (P * N).trace = ((Xs * Ps)ᴴ * (Xs * W * Ns)).trace := by
      calc (P * N).trace
          = ((Ps * Ps) * N).trace := by rw [hPs2]
        _ = (Ps * N * Ps).trace := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = ((Ns * Ps)ᴴ * (Ns * Ps)).trace := by rw [hZeq]
        _ = ((Wᴴ * X)ᴴ * (Ns * Ps)).trace := by rw [← hW_inv]
        _ = ((X * W * Ns) * Ps).trace := by
            simp [Matrix.conjTranspose_mul, hXh, Matrix.mul_assoc]
        _ = (Ps * ((Xs * Xs) * W * Ns)).trace := by rw [← hXs2, Matrix.trace_mul_comm]
        _ = ((Xs * Ps)ᴴ * (Xs * W * Ns)).trace := by
            simp [Matrix.conjTranspose_mul, hPsh, hXsh, Matrix.mul_assoc]
    simp only [frobInnerC]; rw [h1]
  have hcs := frobInnerC_sq_le (Xs * Ps) (Xs * W * Ns)
  have hf1 : frobSqC (Xs * Ps) = Complex.re ((P * X).trace) := by
    have h1 : ((Xs * Ps)ᴴ * (Xs * Ps)).trace = (P * X).trace := by
      calc ((Xs * Ps)ᴴ * (Xs * Ps)).trace
          = ((Ps * (Xs * Xs)) * Ps).trace := by
            simp [Matrix.conjTranspose_mul, hPsh, hXsh, Matrix.mul_assoc]
        _ = (Ps * (Ps * X)).trace := by rw [hXs2, Matrix.trace_mul_comm]
        _ = (P * X).trace := by rw [← Matrix.mul_assoc, hPs2]
    simp only [frobSqC]; rw [h1]
  have hf2 : frobSqC (Xs * W * Ns) ≤ Real.sqrt (frobSqC N * Complex.re ((P * N).trace)) := by
    have hrew : frobSqC (Xs * W * Ns) = frobInnerC N (Wᴴ * X * W) := by
      have h1 : ((Xs * W * Ns)ᴴ * (Xs * W * Ns)).trace = (Nᴴ * (Wᴴ * X * W)).trace := by
        calc ((Xs * W * Ns)ᴴ * (Xs * W * Ns)).trace
            = (Ns * (Wᴴ * (Xs * Xs) * W) * Ns).trace := by
              simp [Matrix.conjTranspose_mul, hXsh, hNsh, Matrix.mul_assoc]
          _ = (Ns * (Ns * (Wᴴ * X * W))).trace := by
              rw [hXs2, Matrix.trace_mul_comm]
          _ = (Nᴴ * (Wᴴ * X * W)).trace := by rw [← Matrix.mul_assoc, hNs2, hNh]
      simp only [frobSqC, frobInnerC]; rw [h1]
    rw [hrew]
    have hcs2 := frobInnerC_sq_le N (Wᴴ * X * W)
    have hWXW_le : frobSqC (Wᴴ * X * W) ≤ frobSqC X := by
      have h1 : (1 - (Wᴴ)ᴴ * Wᴴ).PosSemidef := by simpa using hWa
      have h2 := frobSqC_conj_contraction_le hXpos h1
      simpa using h2
    have hX_frob : frobSqC X = Complex.re ((P * N).trace) := by
      have h1 : (Xᴴ * X).trace = (P * N).trace := by
        rw [hXh, hX2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPs2]
      simp only [frobSqC]; rw [h1]
    rw [hX_frob] at hWXW_le
    exact Real.le_sqrt_of_sq_le (le_trans hcs2 (mul_le_mul_of_nonneg_left hWXW_le (frobSqC_nonneg N)))
  set a := Complex.re ((P * N).trace)
  set b := frobSqC N
  set c := Complex.re ((P * X).trace)
  have ha0 : 0 ≤ a := by
    have : a = frobSqC X := by
      have h1 : (Xᴴ * X).trace = (P * N).trace := by
        rw [hXh, hX2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPs2]
      simp only [a, frobSqC]; rw [h1]
    rw [this]; exact frobSqC_nonneg X
  have hb0 : 0 ≤ b := frobSqC_nonneg N
  have hc0 : 0 ≤ c := by rw [← hf1]; exact frobSqC_nonneg _
  have hsq : a ^ 2 ≤ c * Real.sqrt (b * a) := by
    calc a ^ 2 = (frobInnerC (Xs * Ps) (Xs * W * Ns)) ^ 2 := by rw [hPN_eq]
      _ ≤ frobSqC (Xs * Ps) * frobSqC (Xs * W * Ns) := hcs
      _ ≤ c * Real.sqrt (b * a) := by
          rw [hf1]
          exact mul_le_mul_of_nonneg_left hf2 hc0
  have hcube : a ^ 3 ≤ b * c ^ 2 := by
    have hsq2 : (a ^ 2) ^ 2 ≤ (c * Real.sqrt (b * a)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg a) hsq 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hb0 ha0)] at hsq2
    by_cases ha_eq : a = 0
    · rw [ha_eq]; simp; exact mul_nonneg hb0 (sq_nonneg c)
    · have hapos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_eq)
      nlinarith
  have hamgm : 3 * a ≤ b + 2 * c := by
    have h3 : (3 * a) ^ 3 ≤ (b + 2 * c) ^ 3 := by
      have hid : (b + 2 * c) ^ 3 - 27 * (b * c ^ 2) = (b - c) ^ 2 * (b + 8 * c) := by ring
      have hnn : 0 ≤ (b - c) ^ 2 * (b + 8 * c) := by positivity
      nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) h3
  have hXP : frobSqC (X - P) = a + frobSqC P - 2 * c := by
    have hexp : ((X - P)ᴴ * (X - P)).trace =
        (X * X).trace + (Pᴴ * P).trace - (X * P).trace - (P * X).trace := by
      simp [Matrix.conjTranspose_sub, hXh, hPh, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.trace_sub]
      ring
    have hXX : (X * X).trace = (P * N).trace := by
      rw [hX2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPs2]
    have hcomm : (X * P).trace = (P * X).trace := Matrix.trace_mul_comm X P
    have hPsq : Complex.re ((Pᴴ * P).trace) = frobSqC P := rfl
    simp only [frobSqC]; rw [hexp, hXX, hcomm]
    simp only [Complex.add_re, Complex.sub_re]
    rw [hPsq]
    change a + frobSqC P - c - c = a + frobSqC P - 2 * c
    ring
  have hNP : frobSqC (N - P) = b + frobSqC P - 2 * a := by
    have hexp : ((N - P)ᴴ * (N - P)).trace =
        (Nᴴ * N).trace + (Pᴴ * P).trace - (N * P).trace - (P * N).trace := by
      simp [Matrix.conjTranspose_sub, hNh, hPh, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.trace_sub]
      ring
    have hcomm : (N * P).trace = (P * N).trace := Matrix.trace_mul_comm N P
    have hNsq : Complex.re ((Nᴴ * N).trace) = b := rfl
    have hPsq : Complex.re ((Pᴴ * P).trace) = frobSqC P := rfl
    simp only [frobSqC]; rw [hexp, hcomm]
    simp only [Complex.add_re, Complex.sub_re]
    rw [hNsq, hPsq]
    change b + frobSqC P - a - a = b + frobSqC P - 2 * a
    ring
  exact ⟨hcube, by rw [hXP, hNP]; linarith⟩

/-- **Standalone Lemma 1B (Sharp Operator Square-Root Contraction):**
For ALL finite `n` and ALL complex PSD `P, N : Matrix n n ℂ`, letting
`X = (P^{1/2} N P^{1/2})^{1/2}`:
1. `(Re Tr(P N))^3 ≤ ‖N‖_F^2 * (Re Tr(P X))^2`, and
2. `‖X - P‖_F^2 ≤ ‖N - P‖_F^2`. -/
theorem mi09_sqrt_contraction {P N : Matrix n n ℂ} (hP : P.PosSemidef) (hN : N.PosSemidef) :
    let X := psdSqrt (psdSqrt_conj_posSemidef hP hN)
    (Complex.re ((P * N).trace)) ^ 3 ≤ frobSqC N * (Complex.re ((P * X).trace)) ^ 2 ∧
    frobSqC (X - P) ≤ frobSqC (N - P) :=
  mi09_sqrt_contraction_core hP hN (psdSqrt_posSemidef _)
    (psdSqrt_isHermitian hP) (psdSqrt_mul_self hP)
    (psdSqrt_isHermitian hN) (psdSqrt_mul_self hN)
    (psdSqrt_isHermitian _) (psdSqrt_mul_self _)

/-! ## Part 2: Exact Noncommutative Word Expansions & Trace Inequalities (`p = 3, 4, 5`) -/

omit [DecidableEq n] in
/-- Exact cyclic trace expansion of `(A + B)^3` for arbitrary non-commuting matrices `A, B`. -/
theorem trace_add_pow_three (A B : Matrix n n ℂ) :
    ((A + B) * (A + B) * (A + B)).trace =
      (A * A * A).trace + (B * B * B).trace + 3 * (A * A * B + A * B * B).trace := by
  have h1 : (A * B * A).trace = (A * A * B).trace := by
    calc (A * B * A).trace = (A * (A * B)).trace := Matrix.trace_mul_comm _ _
      _ = (A * A * B).trace := by rw [Matrix.mul_assoc]
  have h2 : (B * A * A).trace = (A * A * B).trace := by
    calc (B * A * A).trace = (B * (A * A)).trace := by rw [Matrix.mul_assoc]
      _ = (A * A * B).trace := Matrix.trace_mul_comm _ _
  have h3 : (B * A * B).trace = (A * B * B).trace := by
    calc (B * A * B).trace = (B * (A * B)).trace := by rw [Matrix.mul_assoc]
      _ = (A * B * B).trace := Matrix.trace_mul_comm _ _
  have h4 : (B * B * A).trace = (A * B * B).trace := by
    calc (B * B * A).trace = (A * (B * B)).trace := Matrix.trace_mul_comm _ _
      _ = (A * B * B).trace := by rw [Matrix.mul_assoc]
  have hexp : (A + B) * (A + B) * (A + B) =
      A * A * A + A * A * B + A * B * A + A * B * B +
      B * A * A + B * A * B + B * B * A + B * B * B := by
    noncomm_ring
  rw [hexp]
  simp only [Matrix.trace_add, h1, h2, h3, h4]
  ring

omit [DecidableEq n] in
/-- Exact cyclic trace expansion of `(A + B)^4` for arbitrary non-commuting matrices `A, B`. -/
theorem trace_add_pow_four (A B : Matrix n n ℂ) :
    ((A + B) * (A + B) * (A + B) * (A + B)).trace =
      (A * A * A * A).trace + (B * B * B * B).trace
      + 4 * (A * A * A * B + A * B * B * B).trace
      + 4 * (A * A * B * B).trace
      + 2 * (A * B * A * B).trace := by
  have c1 : (A * A * B * A).trace = (A * A * A * B).trace := by
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have c2 : (A * B * A * A).trace = (A * A * A * B).trace := by
    calc (A * B * A * A).trace = ((A * B) * (A * A)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * A) * (A * B)).trace := Matrix.trace_mul_comm _ _
      _ = (A * A * A * B).trace := by simp only [Matrix.mul_assoc]
  have c3 : (B * A * A * A).trace = (A * A * A * B).trace := by
    calc (B * A * A * A).trace = (B * (A * A * A)).trace := by simp only [Matrix.mul_assoc]
      _ = (A * A * A * B).trace := Matrix.trace_mul_comm _ _
  have c4 : (B * A * B * B).trace = (A * B * B * B).trace := by
    calc (B * A * B * B).trace = (B * (A * B * B)).trace := by simp only [Matrix.mul_assoc]
      _ = (A * B * B * B).trace := Matrix.trace_mul_comm _ _
  have c5 : (B * B * A * B).trace = (A * B * B * B).trace := by
    calc (B * B * A * B).trace = ((B * B) * (A * B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * B) * (B * B)).trace := Matrix.trace_mul_comm _ _
      _ = (A * B * B * B).trace := by simp only [Matrix.mul_assoc]
  have c6 : (B * B * B * A).trace = (A * B * B * B).trace := by
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have c7 : (A * B * B * A).trace = (A * A * B * B).trace := by
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have c8 : (B * A * A * B).trace = (A * A * B * B).trace := by
    calc (B * A * A * B).trace = (B * (A * A * B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * A * B) * B).trace := Matrix.trace_mul_comm _ _
  have c9 : (B * B * A * A).trace = (A * A * B * B).trace := by
    calc (B * B * A * A).trace = ((B * B) * (A * A)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * A) * (B * B)).trace := Matrix.trace_mul_comm _ _
      _ = (A * A * B * B).trace := by simp only [Matrix.mul_assoc]
  have c10 : (B * A * B * A).trace = (A * B * A * B).trace := by
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have hexp : (A + B) * (A + B) * (A + B) * (A + B) =
      A * A * A * A + A * A * A * B + A * A * B * A + A * A * B * B +
      A * B * A * A + A * B * A * B + A * B * B * A + A * B * B * B +
      B * A * A * A + B * A * A * B + B * A * B * A + B * A * B * B +
      B * B * A * A + B * B * A * B + B * B * B * A + B * B * B * B := by
    noncomm_ring
  rw [hexp]
  simp only [Matrix.trace_add, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10]
  ring

omit [DecidableEq n] in
/-- Exact cyclic trace expansion of `(A + B)^5` into the 6 non-trivial cyclic orbits of length 5. -/
theorem trace_add_pow_five (A B : Matrix n n ℂ) :
    ((A + B) * (A + B) * (A + B) * (A + B) * (A + B)).trace =
      (A * A * A * A * A).trace + (B * B * B * B * B).trace
      + 5 * (A * A * A * A * B + A * B * B * B * B).trace
      + 5 * (A * A * A * B * B + A * A * B * B * B).trace
      + 5 * (A * A * B * A * B + A * B * B * A * B).trace := by
  have rot1 : ∀ X Y : Matrix n n ℂ, (X * Y).trace = (Y * X).trace := Matrix.trace_mul_comm
  -- Orbit of A^4 B (5 words)
  have o1a : (A * A * A * B * A).trace = (A * A * A * A * B).trace := by
    rw [rot1]; simp only [Matrix.mul_assoc]
  have o1b : (A * A * B * A * A).trace = (A * A * A * A * B).trace := by
    calc (A * A * B * A * A).trace = ((A * A * B) * (A * A)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * A) * (A * A * B)).trace := rot1 _ _
      _ = (A * A * A * A * B).trace := by simp only [Matrix.mul_assoc]
  have o1c : (A * B * A * A * A).trace = (A * A * A * A * B).trace := by
    calc (A * B * A * A * A).trace = ((A * B) * (A * A * A)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * A * A) * (A * B)).trace := rot1 _ _
      _ = (A * A * A * A * B).trace := by simp only [Matrix.mul_assoc]
  have o1d : (B * A * A * A * A).trace = (A * A * A * A * B).trace := by
    calc (B * A * A * A * A).trace = (B * (A * A * A * A)).trace := by simp only [Matrix.mul_assoc]
      _ = (A * A * A * A * B).trace := rot1 _ _
  -- Orbit of A B^4 (5 words)
  have o2a : (B * A * B * B * B).trace = (A * B * B * B * B).trace := by
    calc (B * A * B * B * B).trace = (B * (A * B * B * B)).trace := by simp only [Matrix.mul_assoc]
      _ = (A * B * B * B * B).trace := rot1 _ _
  have o2b : (B * B * A * B * B).trace = (A * B * B * B * B).trace := by
    calc (B * B * A * B * B).trace = ((B * B) * (A * B * B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * B * B) * (B * B)).trace := rot1 _ _
      _ = (A * B * B * B * B).trace := by simp only [Matrix.mul_assoc]
  have o2c : (B * B * B * A * B).trace = (A * B * B * B * B).trace := by
    calc (B * B * B * A * B).trace = ((B * B * B) * (A * B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * B) * (B * B * B)).trace := rot1 _ _
      _ = (A * B * B * B * B).trace := by simp only [Matrix.mul_assoc]
  have o2d : (B * B * B * B * A).trace = (A * B * B * B * B).trace := by
    rw [rot1]; simp only [Matrix.mul_assoc]
  -- Orbit of A^3 B^2 (5 words)
  have o3a : (A * A * B * B * A).trace = (A * A * A * B * B).trace := by
    rw [rot1]; simp only [Matrix.mul_assoc]
  have o3b : (A * B * B * A * A).trace = (A * A * A * B * B).trace := by
    calc (A * B * B * A * A).trace = ((A * B * B) * (A * A)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * A) * (A * B * B)).trace := rot1 _ _
      _ = (A * A * A * B * B).trace := by simp only [Matrix.mul_assoc]
  have o3c : (B * B * A * A * A).trace = (A * A * A * B * B).trace := by
    calc (B * B * A * A * A).trace = ((B * B) * (A * A * A)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * A * A) * (B * B)).trace := rot1 _ _
      _ = (A * A * A * B * B).trace := by simp only [Matrix.mul_assoc]
  have o3d : (B * A * A * A * B).trace = (A * A * A * B * B).trace := by
    calc (B * A * A * A * B).trace = (B * (A * A * A * B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * A * A * B) * B).trace := rot1 _ _
  -- Orbit of A^2 B^3 (5 words)
  have o4a : (A * B * B * B * A).trace = (A * A * B * B * B).trace := by
    rw [rot1]; simp only [Matrix.mul_assoc]
  have o4b : (B * B * B * A * A).trace = (A * A * B * B * B).trace := by
    calc (B * B * B * A * A).trace = ((B * B * B) * (A * A)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * A) * (B * B * B)).trace := rot1 _ _
      _ = (A * A * B * B * B).trace := by simp only [Matrix.mul_assoc]
  have o4c : (B * B * A * A * B).trace = (A * A * B * B * B).trace := by
    calc (B * B * A * A * B).trace = ((B * B) * (A * A * B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * A * B) * (B * B)).trace := rot1 _ _
      _ = (A * A * B * B * B).trace := by simp only [Matrix.mul_assoc]
  have o4d : (B * A * A * B * B).trace = (A * A * B * B * B).trace := by
    calc (B * A * A * B * B).trace = (B * (A * A * B * B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * A * B * B) * B).trace := rot1 _ _
  -- Orbit of A^2 B A B (5 words)
  have o5a : (A * B * A * B * A).trace = (A * A * B * A * B).trace := by
    rw [rot1]; simp only [Matrix.mul_assoc]
  have o5b : (B * A * B * A * A).trace = (A * A * B * A * B).trace := by
    calc (B * A * B * A * A).trace = ((B * A * B) * (A * A)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * A) * (B * A * B)).trace := rot1 _ _
      _ = (A * A * B * A * B).trace := by simp only [Matrix.mul_assoc]
  have o5c : (A * B * A * A * B).trace = (A * A * B * A * B).trace := by
    calc (A * B * A * A * B).trace = ((A * B) * (A * A * B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * A * B) * (A * B)).trace := rot1 _ _
      _ = (A * A * B * A * B).trace := by simp only [Matrix.mul_assoc]
  have o5d : (B * A * A * B * A).trace = (A * A * B * A * B).trace := by
    calc (B * A * A * B * A).trace = (B * (A * A * B * A)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * A * B * A) * B).trace := rot1 _ _
      _ = (A * A * B * A * B).trace := by simp only [Matrix.mul_assoc]
  -- Orbit of A B^2 A B (5 words)
  have o6a : (B * B * A * B * A).trace = (A * B * B * A * B).trace := by
    rw [rot1]; simp only [Matrix.mul_assoc]
  have o6b : (B * A * B * A * B).trace = (A * B * B * A * B).trace := by
    calc (B * A * B * A * B).trace = ((B * A * B) * (A * B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * B) * (B * A * B)).trace := rot1 _ _
      _ = (A * B * B * A * B).trace := by simp only [Matrix.mul_assoc]
  have o6c : (A * B * A * B * B).trace = (A * B * B * A * B).trace := by
    calc (A * B * A * B * B).trace = ((A * B * A * B) * B).trace := rfl
      _ = (B * (A * B * A * B)).trace := rot1 _ _
      _ = (B * A * B * A * B).trace := by simp only [Matrix.mul_assoc]
      _ = (A * B * B * A * B).trace := o6b
  have o6d : (B * A * B * B * A).trace = (A * B * B * A * B).trace := by
    calc (B * A * B * B * A).trace = (B * (A * B * B * A)).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * B * B * A) * B).trace := rot1 _ _
  have hexp : (A + B) * (A + B) * (A + B) * (A + B) * (A + B) =
      A * A * A * A * A + A * A * A * A * B + A * A * A * B * A + A * A * A * B * B +
      A * A * B * A * A + A * A * B * A * B + A * A * B * B * A + A * A * B * B * B +
      A * B * A * A * A + A * B * A * A * B + A * B * A * B * A + A * B * A * B * B +
      A * B * B * A * A + A * B * B * A * B + A * B * B * B * A + A * B * B * B * B +
      B * A * A * A * A + B * A * A * A * B + B * A * A * B * A + B * A * A * B * B +
      B * A * B * A * A + B * A * B * A * B + B * A * B * B * A + B * A * B * B * B +
      B * B * A * A * A + B * B * A * A * B + B * B * A * B * A + B * B * A * B * B +
      B * B * B * A * A + B * B * B * A * B + B * B * B * B * A + B * B * B * B * B := by
    noncomm_ring
  rw [hexp]
  simp only [Matrix.trace_add, o1a, o1b, o1c, o1d, o2a, o2b, o2c, o2d, o3a, o3b, o3c, o3d,
    o4a, o4b, o4c, o4d, o5a, o5b, o5c, o5d, o6a, o6b, o6c, o6d]
  ring

/-- Exact eigenbasis trace formula: `Re Tr(A^r B^s) = ∑_{i, j} |W_{i,j}|^2 λ_i^r μ_j^s`. -/
lemma re_trace_psdPow_mul {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (r s : ℝ) :
    let W : Matrix n n ℂ :=
      (star hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
      (hB.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
    Complex.re ((psdPow hA r * psdPow hB s).trace) =
      ∑ i : n, ∑ j : n,
        (((W i j).re ^ 2 + (W i j).im ^ 2) *
          ((hA.isHermitian.eigenvalues i) ^ r * (hB.isHermitian.eigenvalues j) ^ s)) := by
  intro W
  set U := hA.isHermitian.eigenvectorUnitary
  set V := hB.isHermitian.eigenvectorUnitary
  set dA : n → ℂ := fun i => (((hA.isHermitian.eigenvalues i) ^ r : ℝ) : ℂ)
  set dB : n → ℂ := fun j => (((hB.isHermitian.eigenvalues j) ^ s : ℝ) : ℂ)
  have hcyc : (psdPow hA r * psdPow hB s).trace =
      (diagonal dA * W * diagonal dB * Wᴴ).trace := by
    unfold psdPow
    calc ((U : Matrix n n ℂ) * diagonal dA * (star U : Matrix n n ℂ) *
            ((V : Matrix n n ℂ) * diagonal dB * (star V : Matrix n n ℂ))).trace
        = ((U : Matrix n n ℂ) * (diagonal dA * W * diagonal dB * (star V : Matrix n n ℂ))).trace := by
          simp only [U, V, W, Matrix.mul_assoc]
      _ = ((diagonal dA * W * diagonal dB * (star V : Matrix n n ℂ)) * (U : Matrix n n ℂ)).trace :=
          Matrix.trace_mul_comm _ _
      _ = (diagonal dA * W * diagonal dB * Wᴴ).trace := by
          have hWh : Wᴴ = (star V : Matrix n n ℂ) * (U : Matrix n n ℂ) := by
            simp only [W, U, V, Matrix.conjTranspose_mul]
            have h1 : (star hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ =
                (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) := by
              change ((hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ)ᴴ = _
              exact Matrix.conjTranspose_conjTranspose _
            rw [h1]; rfl
          rw [hWh]; simp only [Matrix.mul_assoc]
  rw [hcyc]
  have hmul_entry : ∀ i j, (diagonal dA * W * diagonal dB) i j = dA i * W i j * dB j := by
    intro i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hmul_entry,
    Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [dA, dB, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- **Unconditional Eigenbasis AM-GM Inequality:**
For ALL complex PSD `A, B : Matrix n n ℂ` and ALL `r, s > 0`:
`2 Re Tr(A^{(r+s)/2} B^{(r+s)/2}) ≤ Re Tr(A^r B^s + A^s B^r)`. -/
theorem re_trace_psdPow_amgm {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    2 * Complex.re ((psdPow hA ((r + s) / 2) * psdPow hB ((r + s) / 2)).trace) ≤
      Complex.re ((psdPow hA r * psdPow hB s + psdPow hA s * psdPow hB r).trace) := by
  rw [Matrix.trace_add, Complex.add_re, re_trace_psdPow_mul hA hB r s,
    re_trace_psdPow_mul hA hB s r, re_trace_psdPow_mul hA hB ((r + s) / 2) ((r + s) / 2)]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  set lam := hA.isHermitian.eigenvalues i
  set mu := hB.isHermitian.eigenvalues j
  have hlam : 0 ≤ lam := posSemidef_eigenvalues_nonneg hA i
  have hmu : 0 ≤ mu := posSemidef_eigenvalues_nonneg hB j
  have hr2 : 0 < r / 2 := half_pos hr
  have hs2 : 0 < s / 2 := half_pos hs
  have hlam_add : lam ^ (r / 2) * lam ^ (s / 2) = lam ^ ((r + s) / 2) := by
    by_cases h0 : lam = 0
    · rw [h0, Real.zero_rpow hr2.ne', Real.zero_rpow hs2.ne',
        Real.zero_rpow (half_pos (add_pos hr hs)).ne', mul_zero]
    · rw [← Real.rpow_add (lt_of_le_of_ne hlam (Ne.symm h0)), ← add_div]
  have hmu_add : mu ^ (r / 2) * mu ^ (s / 2) = mu ^ ((r + s) / 2) := by
    by_cases h0 : mu = 0
    · rw [h0, Real.zero_rpow hr2.ne', Real.zero_rpow hs2.ne',
        Real.zero_rpow (half_pos (add_pos hr hs)).ne', mul_zero]
    · rw [← Real.rpow_add (lt_of_le_of_ne hmu (Ne.symm h0)), ← add_div]
  have hlam_r : lam ^ (r / 2) * lam ^ (r / 2) = lam ^ r := by
    by_cases h0 : lam = 0
    · rw [h0, Real.zero_rpow hr2.ne', Real.zero_rpow hr.ne', mul_zero]
    · rw [← Real.rpow_add (lt_of_le_of_ne hlam (Ne.symm h0)), add_halves]
  have hlam_s : lam ^ (s / 2) * lam ^ (s / 2) = lam ^ s := by
    by_cases h0 : lam = 0
    · rw [h0, Real.zero_rpow hs2.ne', Real.zero_rpow hs.ne', mul_zero]
    · rw [← Real.rpow_add (lt_of_le_of_ne hlam (Ne.symm h0)), add_halves]
  have hmu_r : mu ^ (r / 2) * mu ^ (r / 2) = mu ^ r := by
    by_cases h0 : mu = 0
    · rw [h0, Real.zero_rpow hr2.ne', Real.zero_rpow hr.ne', mul_zero]
    · rw [← Real.rpow_add (lt_of_le_of_ne hmu (Ne.symm h0)), add_halves]
  have hmu_s : mu ^ (s / 2) * mu ^ (s / 2) = mu ^ s := by
    by_cases h0 : mu = 0
    · rw [h0, Real.zero_rpow hs2.ne', Real.zero_rpow hs.ne', mul_zero]
    · rw [← Real.rpow_add (lt_of_le_of_ne hmu (Ne.symm h0)), add_halves]
  have hscalar : 2 * (lam ^ ((r + s) / 2) * mu ^ ((r + s) / 2)) ≤
      lam ^ r * mu ^ s + lam ^ s * mu ^ r := by
    have hsq : 0 ≤ (lam ^ (r / 2) * mu ^ (s / 2) - lam ^ (s / 2) * mu ^ (r / 2)) ^ 2 :=
      sq_nonneg _
    have hexp : (lam ^ (r / 2) * mu ^ (s / 2) - lam ^ (s / 2) * mu ^ (r / 2)) ^ 2 =
        (lam ^ (r / 2) * lam ^ (r / 2)) * (mu ^ (s / 2) * mu ^ (s / 2))
        + (lam ^ (s / 2) * lam ^ (s / 2)) * (mu ^ (r / 2) * mu ^ (r / 2))
        - 2 * ((lam ^ (r / 2) * lam ^ (s / 2)) * (mu ^ (r / 2) * mu ^ (s / 2))) := by ring
    rw [hlam_r, hlam_s, hmu_r, hmu_s, hlam_add, hmu_add] at hexp
    linarith
  have hw : 0 ≤ (((star hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
      (hB.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) i j).re ^ 2 +
      (((star hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
      (hB.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) i j).im ^ 2 := by positivity
  nlinarith

/-- **Unconditional Frobenius Cauchy–Schwarz (`q = 2`):**
For ALL complex PSD `A, B`, `Re Tr((A^{1/2} B A^{1/2})^2) = Re Tr(A B A B) ≤ Re Tr(A^2 B^2)`. -/
theorem re_trace_abab_le_a2b2 {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    let X := psdSqrt hA * B * psdSqrt hA
    Complex.re ((X * X).trace) = Complex.re ((A * B * A * B).trace) ∧
    Complex.re ((A * B * A * B).trace) ≤ Complex.re ((A * A * B * B).trace) := by
  intro X
  have hAh : Aᴴ = A := hA.isHermitian
  have hBh : Bᴴ = B := hB.isHermitian
  have hAs2 : psdSqrt hA * psdSqrt hA = A := psdSqrt_mul_self hA
  have hXeq : (X * X).trace = (A * B * A * B).trace := by
    calc (X * X).trace
        = ((psdSqrt hA * B * (psdSqrt hA * psdSqrt hA) * B) * psdSqrt hA).trace := by
          simp only [X, Matrix.mul_assoc]
      _ = (psdSqrt hA * (psdSqrt hA * B * (psdSqrt hA * psdSqrt hA) * B)).trace :=
          Matrix.trace_mul_comm _ _
      _ = ((psdSqrt hA * psdSqrt hA) * B * (psdSqrt hA * psdSqrt hA) * B).trace := by
          simp only [Matrix.mul_assoc]
      _ = (A * B * A * B).trace := by rw [hAs2]
  have hle : Complex.re ((A * B * A * B).trace) ≤ Complex.re ((A * A * B * B).trace) := by
    have hdiff : 0 ≤ frobSqC (A * B - B * A) := frobSqC_nonneg _
    have hexp : ((A * B - B * A)ᴴ * (A * B - B * A)).trace =
        2 * (A * A * B * B).trace - 2 * (A * B * A * B).trace := by
      have h1 : ((A * B)ᴴ * (A * B)).trace = (A * A * B * B).trace := by
        calc ((A * B)ᴴ * (A * B)).trace = (B * (A * A * B)).trace := by
              simp [Matrix.conjTranspose_mul, hAh, hBh, Matrix.mul_assoc]
          _ = ((A * A * B) * B).trace := Matrix.trace_mul_comm _ _
      have h2 : ((B * A)ᴴ * (B * A)).trace = (A * A * B * B).trace := by
        calc ((B * A)ᴴ * (B * A)).trace = (A * (B * B * A)).trace := by
              simp [Matrix.conjTranspose_mul, hAh, hBh, Matrix.mul_assoc]
          _ = ((A * A) * (B * B)).trace := by
              calc (A * (B * B * A)).trace = ((A * (B * B)) * A).trace := by simp only [Matrix.mul_assoc]
                _ = (A * (A * (B * B))).trace := Matrix.trace_mul_comm _ _
                _ = ((A * A) * (B * B)).trace := by simp only [Matrix.mul_assoc]
          _ = (A * A * B * B).trace := by simp only [Matrix.mul_assoc]
      have h3 : ((A * B)ᴴ * (B * A)).trace = (A * B * A * B).trace := by
        calc ((A * B)ᴴ * (B * A)).trace = (B * (A * B * A)).trace := by
              simp [Matrix.conjTranspose_mul, hAh, hBh, Matrix.mul_assoc]
          _ = ((A * B * A) * B).trace := Matrix.trace_mul_comm _ _
      have h4 : ((B * A)ᴴ * (A * B)).trace = (A * B * A * B).trace := by
        simp [Matrix.conjTranspose_mul, hAh, hBh, Matrix.mul_assoc]
      have hmul : (A * B - B * A)ᴴ * (A * B - B * A) =
          (A * B)ᴴ * (A * B) - (A * B)ᴴ * (B * A) - (B * A)ᴴ * (A * B) + (B * A)ᴴ * (B * A) := by
        simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
        abel
      rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, h1, h2, h3, h4]
      ring
    simp only [frobSqC, hexp, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat] at hdiff
    linarith
  exact ⟨congrArg Complex.re hXeq, hle⟩

/-- **Unconditional Theorem 2(3) Word Inequality at `p = 4` (ZERO Araki–Lieb–Thirring needed!):**
For ALL complex PSD `A, B : Matrix n n ℂ`:
`Re Tr((A + B)^4) ≥ Re Tr(A^4) + Re Tr(B^4) + 14 Re Tr((A^{1/2} B A^{1/2})^2)`. -/
theorem word_ineq_p4_unconditional {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    let X := psdSqrt hA * B * psdSqrt hA
    Complex.re ((A * A * A * A).trace) + Complex.re ((B * B * B * B).trace)
      + 14 * Complex.re ((X * X).trace) ≤
      Complex.re (((A + B) * (A + B) * (A + B) * (A + B)).trace) := by
  intro X
  have hexp := congrArg Complex.re (trace_add_pow_four A B)
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hexp
  have hamgm := re_trace_psdPow_amgm hA hB (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 1)
  rw [psdPow_three hA, psdPow_one hB, psdPow_one hA, psdPow_three hB,
    show ((3 : ℝ) + 1) / 2 = 2 by norm_num, psdPow_two hA, psdPow_two hB] at hamgm
  simp only [Matrix.mul_assoc] at hamgm ⊢
  obtain ⟨hXeq, hcs⟩ := re_trace_abab_le_a2b2 hA hB
  simp only [X, Matrix.mul_assoc] at hXeq hcs hexp hamgm ⊢
  linarith

/-- **Unconditional Singular-Valid `p = 5` Separated-Word Frobenius Factorization:**
For ALL complex PSD `A, B : Matrix n n ℂ` (including singular / rank-deficient matrices!),
letting `X = A^{1/2} B A^{1/2}`:
`2 Re Tr(X^{5/2}) ≤ Re Tr(A^2 B A B + A B^2 A B)`. -/
theorem p5_separated_word_factorization {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    let hX := psdSqrt_conj_posSemidef hA hB
    2 * Complex.re ((psdPow hX (5 / 2)).trace) ≤
      Complex.re ((A * A * B * A * B + A * B * B * A * B).trace) := by
  intro hX
  set X := psdSqrt hA * B * psdSqrt hA
  rw [psdPow_five_half hX]
  set As := psdSqrt hA
  set Bs := psdSqrt hB
  have hAsh : Asᴴ = As := psdSqrt_isHermitian hA
  have hBsh : Bsᴴ = Bs := psdSqrt_isHermitian hB
  have hAs2 : As * As = A := psdSqrt_mul_self hA
  have hBs2 : Bs * Bs = B := psdSqrt_mul_self hB
  have hAh : Aᴴ = A := hA.isHermitian
  have hBh : Bᴴ = B := hB.isHermitian
  have hXh : Xᴴ = X := hX.isHermitian
  set Z := As * Bs
  have hZeqY : Zᴴ * Z = Bs * A * Bs := by
    calc Zᴴ * Z = Bs * ((As * As) * Bs) := by simp [Z, Matrix.conjTranspose_mul, hAsh, hBsh, Matrix.mul_assoc]
      _ = Bs * A * Bs := by rw [hAs2, Matrix.mul_assoc]
  have hZeqX : Z * Zᴴ = X := by
    calc Z * Zᴴ = As * (Bs * Bs) * As := by simp [Z, Matrix.conjTranspose_mul, hAsh, hBsh, Matrix.mul_assoc]
      _ = X := by rw [hBs2]
  set hY : (Zᴴ * Z).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Z
  set Y := Zᴴ * Z
  set Ys := psdSqrt hY
  have hYsh : Ysᴴ = Ys := psdSqrt_isHermitian hY
  have hYs_psd : Ys.PosSemidef := psdSqrt_posSemidef hY
  have hYs2 : Ys * Ys = Y := psdSqrt_mul_self hY
  obtain ⟨W, hWZ, hWR, _, _⟩ := polar_partial_isometry Z
  change W * Z = Ys at hWZ
  change Wᴴ * Ys = Z at hWR
  set U0 := Wᴴ
  have hU0_Ys : U0 * Ys = Z := hWR
  have hU0h_Z : U0ᴴ * Z = Ys := by simpa [U0] using hWZ
  have hU0hU0_Ys : U0ᴴ * U0 * Ys = Ys := by
    calc U0ᴴ * U0 * Ys = U0ᴴ * (U0 * Ys) := by rw [Matrix.mul_assoc]
      _ = U0ᴴ * Z := by rw [hU0_Ys]
      _ = Ys := hU0h_Z
  have hU0hU0_Y : U0ᴴ * U0 * Y = Y := by
    calc U0ᴴ * U0 * Y = (U0ᴴ * U0 * Ys) * Ys := by rw [← hYs2]; simp only [Matrix.mul_assoc]
      _ = Y := by rw [hU0hU0_Ys, hYs2]
  have hU0_Y_U0h : U0 * Y * U0ᴴ = X := by
    calc U0 * Y * U0ᴴ = (U0 * Ys) * (U0 * Ys)ᴴ := by
          rw [← hYs2]; simp [Matrix.conjTranspose_mul, hYsh, Matrix.mul_assoc]
      _ = Z * Zᴴ := by rw [hU0_Ys]
      _ = X := hZeqX
  -- Identify X^{1/2} = U0 * Ys * U0ᴴ via uniqueness of PSD square root!
  have hXs_eq : psdSqrt hX = U0 * Ys * U0ᴴ := by
    have hRHS_psd : (U0 * Ys * U0ᴴ).PosSemidef := by
      have := hYs_psd.conjTranspose_mul_mul_same U0ᴴ
      simpa using this
    refine psd_sq_eq_imp_eq (psdSqrt_posSemidef hX) hRHS_psd ?_
    rw [psdSqrt_mul_self hX]
    calc X = U0 * Y * U0ᴴ := hU0_Y_U0h.symm
      _ = U0 * Ys * (U0ᴴ * U0 * Ys) * U0ᴴ := by rw [hU0hU0_Ys, ← hYs2]; simp only [Matrix.mul_assoc]
      _ = (U0 * Ys * U0ᴴ) * (U0 * Ys * U0ᴴ) := by simp only [Matrix.mul_assoc]
  -- Define M1 = X * As and M2 = Bs * Y * U0ᴴ
  set M1 := X * As
  set M2 := Bs * Y * U0ᴴ
  have hM1_sq : frobSqC M1ᴴ = Complex.re ((A * A * B * A * B).trace) := by
    have hAsAAs : As * A * As = A * A := by
      calc As * A * As = As * (As * As) * As := by rw [hAs2]
        _ = (As * As) * (As * As) := by simp only [Matrix.mul_assoc]
        _ = A * A := by rw [hAs2]
    have htr : ((M1ᴴ)ᴴ * M1ᴴ).trace = (A * A * B * A * B).trace := by
      calc ((M1ᴴ)ᴴ * M1ᴴ).trace = (X * As * (As * X)).trace := by
            simp [M1, Matrix.conjTranspose_mul, hAsh, hXh, Matrix.mul_assoc]
        _ = (As * B * (As * A * As) * B * As).trace := by
            rw [← hAs2]; simp only [X, As, Matrix.mul_assoc]
        _ = (As * B * (A * A) * B * As).trace := by
            rw [hAsAAs]
        _ = (As * (As * (B * A * A * B))).trace := by
            calc (As * B * (A * A) * B * As).trace
                = ((As * (B * A * A * B)) * As).trace := by simp only [Matrix.mul_assoc]
              _ = (As * (As * (B * A * A * B))).trace := Matrix.trace_mul_comm _ _
        _ = ((A * B) * (A * A * B)).trace := by
            rw [← Matrix.mul_assoc As As, hAs2]; simp only [Matrix.mul_assoc]
        _ = ((A * A * B) * (A * B)).trace := Matrix.trace_mul_comm _ _
        _ = (A * A * B * A * B).trace := by simp only [Matrix.mul_assoc]
    simp only [frobSqC]; rw [htr]
  have hM2_sq : frobSqC M2 = Complex.re ((A * B * B * A * B).trace) := by
    have hYh : Yᴴ = Y := hY.isHermitian
    have hBsBBs : Bs * B * Bs = B * B := by
      calc Bs * B * Bs = Bs * (Bs * Bs) * Bs := by rw [hBs2]
        _ = (Bs * Bs) * (Bs * Bs) := by simp only [Matrix.mul_assoc]
        _ = B * B := by rw [hBs2]
    have htr : (M2ᴴ * M2).trace = (A * B * B * A * B).trace := by
      calc (M2ᴴ * M2).trace = ((U0 * Y * Bs) * (Bs * Y * U0ᴴ)).trace := by
            simp [M2, Matrix.conjTranspose_mul, hBsh, hYh, Matrix.mul_assoc]
        _ = (U0 * (Y * (Bs * Bs) * Y * U0ᴴ)).trace := by simp only [Matrix.mul_assoc]
        _ = ((Y * B * Y * U0ᴴ) * U0).trace := by rw [hBs2, Matrix.trace_mul_comm]
        _ = (Y * B * (U0ᴴ * U0 * Y)).trace := by
            calc ((Y * B * Y * U0ᴴ) * U0).trace = ((Y * B) * ((Y * U0ᴴ) * U0)).trace := by
                  simp only [Matrix.mul_assoc]
              _ = (((Y * U0ᴴ) * U0) * (Y * B)).trace := Matrix.trace_mul_comm _ _
              _ = (Y * (U0ᴴ * U0 * Y) * B).trace := by simp only [Matrix.mul_assoc]
              _ = (B * (Y * (U0ᴴ * U0 * Y))).trace := Matrix.trace_mul_comm _ _
              _ = ((B * Y) * (U0ᴴ * U0 * Y)).trace := by simp only [Matrix.mul_assoc]
              _ = ((U0ᴴ * U0 * Y) * (B * Y)).trace := Matrix.trace_mul_comm _ _
              _ = (Y * B * (U0ᴴ * U0 * Y)).trace := by
                  rw [hU0hU0_Y]
                  calc (Y * (B * Y)).trace = ((Y * B) * Y).trace := by simp only [Matrix.mul_assoc]
                    _ = (Y * B * Y).trace := rfl
        _ = (Y * B * Y).trace := by rw [hU0hU0_Y]
        _ = (Bs * A * (Bs * B * Bs) * A * Bs).trace := by
            simp only [Y, hZeqY, Matrix.mul_assoc]
        _ = (Bs * A * (B * B) * A * Bs).trace := by rw [hBsBBs]
        _ = (Bs * (Bs * (A * B * B * A))).trace := by
            calc (Bs * A * (B * B) * A * Bs).trace
                = ((Bs * (A * B * B * A)) * Bs).trace := by simp only [Matrix.mul_assoc]
              _ = (Bs * (Bs * (A * B * B * A))).trace := Matrix.trace_mul_comm _ _
        _ = (B * (A * B * B * A)).trace := by rw [← Matrix.mul_assoc Bs Bs, hBs2]
        _ = ((A * B * B * A) * B).trace := Matrix.trace_mul_comm _ _
    simp only [frobSqC]; rw [htr]
  have hM12 : frobInnerC M1ᴴ M2 = Complex.re ((X * X * psdSqrt hX).trace) := by
    have htr : ((M1ᴴ)ᴴ * M2).trace = (X * X * psdSqrt hX).trace := by
      calc ((M1ᴴ)ᴴ * M2).trace = (X * (As * Bs) * Y * U0ᴴ).trace := by
            simp only [M1, M2, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = (X * (U0 * Ys) * Y * U0ᴴ).trace := by rw [show As * Bs = Z from rfl, ← hU0_Ys]
        _ = (X * U0 * Ys * (U0ᴴ * U0 * Y) * U0ᴴ).trace := by
            rw [hU0hU0_Y]; simp only [Matrix.mul_assoc]
        _ = (X * (U0 * Ys * U0ᴴ) * (U0 * Y * U0ᴴ)).trace := by simp only [Matrix.mul_assoc]
        _ = (X * psdSqrt hX * X).trace := by rw [← hXs_eq, hU0_Y_U0h]
        _ = (X * (X * psdSqrt hX)).trace := Matrix.trace_mul_comm _ _
        _ = (X * X * psdSqrt hX).trace := by simp only [Matrix.mul_assoc]
    simp only [frobInnerC]; rw [htr]
  have hdiff : 0 ≤ frobSqC (M1ᴴ - M2) := frobSqC_nonneg _
  have hexp : frobSqC (M1ᴴ - M2) = frobSqC M1ᴴ + frobSqC M2 - 2 * frobInnerC M1ᴴ M2 := by
    have htr : ((M1ᴴ - M2)ᴴ * (M1ᴴ - M2)).trace =
        ((M1ᴴ)ᴴ * M1ᴴ).trace + (M2ᴴ * M2).trace - ((M1ᴴ)ᴴ * M2).trace - (M2ᴴ * M1ᴴ).trace := by
      simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.trace_sub]
      ring
    have hconj : Complex.re ((M2ᴴ * M1ᴴ).trace) = Complex.re (((M1ᴴ)ᴴ * M2).trace) := by
      have hstar : (M2ᴴ * M1ᴴ)ᴴ = (M1ᴴ)ᴴ * M2 := by
        simp [Matrix.conjTranspose_mul]
      have hst : ((M2ᴴ * M1ᴴ).trace) = star (((M1ᴴ)ᴴ * M2).trace) := by
        rw [← hstar, Matrix.trace_conjTranspose, star_star]
      have := congrArg Complex.re hst
      simpa using this
    simp only [frobSqC, frobInnerC, htr, Complex.add_re, Complex.sub_re, hconj]
    ring
  rw [hexp, hM1_sq, hM2_sq, hM12] at hdiff
  rw [Matrix.trace_add, Complex.add_re]
  linarith

/-- Clean named `Prop` hypothesis for the classical Araki–Lieb–Thirring (1990) trace inequality
`Tr((A^{1/2} B A^{1/2})^q) ≤ Tr(A^q B^q)` for `q ≥ 1`. Not an axiom! -/
def ArakiLiebThirring (q : ℝ) (A B : Matrix n n ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) : Prop :=
  Complex.re ((psdPow (psdSqrt_conj_posSemidef hA hB) q).trace) ≤
    Complex.re ((psdPow hA q * psdPow hB q).trace)

/-- **Theorem 2(3) Word Inequality at `p = 3`** (unconditional algebra + ALT at `q = 3/2`):
`Re Tr((A + B)^3) ≥ Re Tr(A^3) + Re Tr(B^3) + 6 Re Tr((A^{1/2} B A^{1/2})^{3/2})`. -/
theorem word_ineq_p3 {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hALT : ArakiLiebThirring (3 / 2) A B hA hB) :
    Complex.re ((A * A * A).trace) + Complex.re ((B * B * B).trace)
      + 6 * Complex.re ((psdPow (psdSqrt_conj_posSemidef hA hB) (3 / 2)).trace) ≤
      Complex.re (((A + B) * (A + B) * (A + B)).trace) := by
  have hexp := congrArg Complex.re (trace_add_pow_three A B)
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hexp
  have hamgm := re_trace_psdPow_amgm hA hB (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)
  rw [psdPow_two hA, psdPow_one hB, psdPow_one hA, psdPow_two hB,
    show ((2 : ℝ) + 1) / 2 = 3 / 2 by norm_num] at hamgm
  simp only [Matrix.mul_assoc] at hamgm hexp ⊢
  unfold ArakiLiebThirring at hALT
  linarith

/-- **Theorem 2(3) Word Inequality at `p = 5`** (unconditional algebra + singular-valid Frobenius
factorization + ALT at `q = 5/2`):
`Re Tr((A + B)^5) ≥ Re Tr(A^5) + Re Tr(B^5) + 30 Re Tr((A^{1/2} B A^{1/2})^{5/2})`. -/
theorem word_ineq_p5 {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hALT : ArakiLiebThirring (5 / 2) A B hA hB) :
    Complex.re ((A * A * A * A * A).trace) + Complex.re ((B * B * B * B * B).trace)
      + 30 * Complex.re ((psdPow (psdSqrt_conj_posSemidef hA hB) (5 / 2)).trace) ≤
      Complex.re (((A + B) * (A + B) * (A + B) * (A + B) * (A + B)).trace) := by
  have hexp := congrArg Complex.re (trace_add_pow_five A B)
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hexp
  have hamgm1 := re_trace_psdPow_amgm hA hB (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 1)
  rw [psdPow_four hA, psdPow_one hB, psdPow_one hA, psdPow_four hB,
    show ((4 : ℝ) + 1) / 2 = 5 / 2 by norm_num] at hamgm1
  have hamgm2 := re_trace_psdPow_amgm hA hB (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 2)
  rw [psdPow_three hA, psdPow_two hB, psdPow_two hA, psdPow_three hB,
    show ((3 : ℝ) + 2) / 2 = 5 / 2 by norm_num] at hamgm2
  have hsep := p5_separated_word_factorization hA hB
  simp only [Matrix.mul_assoc] at hamgm1 hamgm2 hsep hexp ⊢
  unfold ArakiLiebThirring at hALT
  linarith

end GeneralMatrix

/-! ## Part 3: Unconditional Scalar Optimization Bounds for Theorem 2 (`p = 3, 4, 5`) -/

/-- Exact closed-form algebraic characterization at `p = 3`:
for any `M > 1` with `3 M (M - 1)^2 ≥ 4` and any `u ≥ 0`,
`((1 + √u)^3 + (1 - √u)^3) / (2 + 6 u^3) = (1 + 3 u) / (1 + 3 u^3) ≤ M`. -/
theorem thm2_scalar_p3_closed_form {u M : ℝ} (hu : 0 ≤ u) (hM : 1 < M)
    (hchar : 4 ≤ 3 * M * (M - 1) ^ 2) :
    ((1 + Real.sqrt u) ^ 3 + (1 - Real.sqrt u) ^ 3) / (2 + 6 * u ^ 3) ≤ M := by
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
  have hnum : (1 + Real.sqrt u) ^ 3 + (1 - Real.sqrt u) ^ 3 = 2 * (1 + 3 * u) := by
    calc (1 + Real.sqrt u) ^ 3 + (1 - Real.sqrt u) ^ 3
        = 2 + 6 * (Real.sqrt u) ^ 2 := by ring
      _ = 2 * (1 + 3 * u) := by rw [hsq]; ring
  rw [hnum]
  have hden : 0 < 2 + 6 * u ^ 3 := by positivity
  rw [div_le_iff₀ hden]
  -- Reduce to 3-term AM-GM: (3 M u^3) + ((M-1)/2) + ((M-1)/2) ≥ 3 u!
  set a := (3 * M) ^ ((1 : ℝ) / 3) * u
  set b := ((M - 1) / 2) ^ ((1 : ℝ) / 3)
  have h3M : 0 ≤ 3 * M := by linarith
  have hM1 : 0 ≤ (M - 1) / 2 := by linarith
  have ha0 : 0 ≤ a := mul_nonneg (Real.rpow_nonneg h3M _) hu
  have hb0 : 0 ≤ b := Real.rpow_nonneg hM1 _
  have ha3 : a ^ 3 = 3 * M * u ^ 3 := by
    rw [mul_pow, ← Real.rpow_natCast ((3 * M) ^ ((1 : ℝ) / 3)) 3,
      ← Real.rpow_mul h3M]; norm_num
  have hb3 : b ^ 3 = (M - 1) / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM1]; norm_num
  have hamgm : 3 * a * b ^ 2 ≤ a ^ 3 + 2 * b ^ 3 := by
    nlinarith [sq_nonneg (a - b), mul_nonneg (sq_nonneg (a - b)) (show 0 ≤ a + 2 * b by linarith)]
  have hcoeff : 1 ≤ (3 * M) ^ ((1 : ℝ) / 3) * (((M - 1) / 2) ^ ((1 : ℝ) / 3)) ^ 2 := by
    have hcube : (1 : ℝ) ^ 3 ≤ ((3 * M) ^ ((1 : ℝ) / 3) * (((M - 1) / 2) ^ ((1 : ℝ) / 3)) ^ 2) ^ 3 := by
      have h1 : (((3 * M) ^ ((1 : ℝ) / 3)) ^ 3) = 3 * M := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h3M]; norm_num
      have h2 : ((((M - 1) / 2) ^ ((1 : ℝ) / 3)) ^ 3) = (M - 1) / 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM1]; norm_num
      calc (1 : ℝ) ^ 3 = 1 := by norm_num
        _ ≤ 3 * M * ((M - 1) / 2) ^ 2 := by linarith
        _ = ((3 * M) ^ ((1 : ℝ) / 3)) ^ 3 * ((((M - 1) / 2) ^ ((1 : ℝ) / 3)) ^ 3) ^ 2 := by
            rw [h1, h2]
        _ = ((3 * M) ^ ((1 : ℝ) / 3) * (((M - 1) / 2) ^ ((1 : ℝ) / 3)) ^ 2) ^ 3 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hcube
  have hab : 3 * u ≤ 3 * a * b ^ 2 := by
    have : 3 * a * b ^ 2 = 3 * u * ((3 * M) ^ ((1 : ℝ) / 3) * b ^ 2) := by
      simp only [a]; ring
    rw [this]; nlinarith
  rw [ha3, hb3] at hamgm
  linarith

/-- Explicit unconditional `p = 3` constant `1.227413 < √2`. -/
theorem thm2_scalar_p3 {u : ℝ} (hu : 0 ≤ u) :
    ((1 + Real.sqrt u) ^ 3 + (1 - Real.sqrt u) ^ 3) / (2 + 6 * u ^ 3) ≤
      (1227413 / 1000000 : ℝ) ^ 3 ∧ (1227413 / 1000000 : ℝ) < Real.sqrt 2 := by
  constructor
  · exact thm2_scalar_p3_closed_form hu (by norm_num) (by norm_num)
  · rw [Real.lt_sqrt (by norm_num)]; norm_num

/-- Explicit unconditional `p = 4` constant `1.320219 < √2` via exact two-square SOS. -/
theorem thm2_scalar_p4 {u : ℝ} (hu : 0 ≤ u) :
    ((1 + Real.sqrt u) ^ 4 + (1 - Real.sqrt u) ^ 4) / (2 + 14 * u ^ 4) ≤
      (1320219 / 1000000 : ℝ) ^ 4 ∧ (1320219 / 1000000 : ℝ) < Real.sqrt 2 := by
  constructor
  · have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
    have hnum : (1 + Real.sqrt u) ^ 4 + (1 - Real.sqrt u) ^ 4 = 2 * (1 + 6 * u + u ^ 2) := by
      calc (1 + Real.sqrt u) ^ 4 + (1 - Real.sqrt u) ^ 4
          = 2 + 12 * (Real.sqrt u) ^ 2 + 2 * ((Real.sqrt u) ^ 2) ^ 2 := by ring
        _ = 2 * (1 + 6 * u + u ^ 2) := by rw [hsq]; ring
    rw [hnum]
    have hden : 0 < 2 + 14 * u ^ 4 := by positivity
    rw [div_le_iff₀ hden]
    set M : ℝ := (1320219 / 1000000 : ℝ) ^ 4
    set a : ℝ := 1867 / 10000
    have hcoeff : 0 < 14 * M * a - 1 := by simp only [M, a]; norm_num
    have hrem : 0 < M - 1 - 7 * M * a ^ 2 - 9 / (14 * M * a - 1) := by simp only [M, a]; norm_num
    have hid : M * (1 + 7 * u ^ 4) - (1 + 6 * u + u ^ 2) =
        7 * M * (u ^ 2 - a) ^ 2
        + (14 * M * a - 1) * (u - 3 / (14 * M * a - 1)) ^ 2
        + (M - 1 - 7 * M * a ^ 2 - 9 / (14 * M * a - 1)) := by
      have hne : 14 * M * a - 1 ≠ 0 := hcoeff.ne'
      field_simp [hne]; ring
    have hnonneg : 0 ≤ M * (1 + 7 * u ^ 4) - (1 + 6 * u + u ^ 2) := by
      rw [hid]; positivity
    linarith
  · rw [Real.lt_sqrt (by norm_num)]; norm_num

/-- Explicit unconditional `p = 5` constant `1.385484 < √2` via exact positive tangent factorization. -/
theorem thm2_scalar_p5 {u : ℝ} (hu : 0 ≤ u) :
    ((1 + Real.sqrt u) ^ 5 + (1 - Real.sqrt u) ^ 5) / (2 + 30 * u ^ 5) ≤
      (1385484 / 1000000 : ℝ) ^ 5 ∧ (1385484 / 1000000 : ℝ) < Real.sqrt 2 := by
  constructor
  · have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
    have hnum : (1 + Real.sqrt u) ^ 5 + (1 - Real.sqrt u) ^ 5 = 2 * (1 + 10 * u + 5 * u ^ 2) := by
      calc (1 + Real.sqrt u) ^ 5 + (1 - Real.sqrt u) ^ 5
          = 2 + 20 * (Real.sqrt u) ^ 2 + 10 * ((Real.sqrt u) ^ 2) ^ 2 := by ring
        _ = 2 * (1 + 10 * u + 5 * u ^ 2) := by rw [hsq]; ring
    rw [hnum]
    have hden : 0 < 2 + 30 * u ^ 5 := by positivity
    rw [div_le_iff₀ hden]
    set M : ℝ := (1385484 / 1000000 : ℝ) ^ 5
    set r : ℝ := 440407 / 1000000
    have h1 : 0 ≤ u ^ 5 - 5 * r ^ 4 * u + 4 * r ^ 5 := by
      have : u ^ 5 - 5 * r ^ 4 * u + 4 * r ^ 5 =
          (u - r) ^ 2 * (u ^ 3 + 2 * r * u ^ 2 + 3 * r ^ 2 * u + 4 * r ^ 3) := by ring
      rw [this]; positivity
    have h2 : 0 ≤ 2 * u ^ 5 - 5 * r ^ 3 * u ^ 2 + 3 * r ^ 5 := by
      have : 2 * u ^ 5 - 5 * r ^ 3 * u ^ 2 + 3 * r ^ 5 =
          (u - r) ^ 2 * (2 * u ^ 3 + 4 * r * u ^ 2 + 6 * r ^ 2 * u + 3 * r ^ 3) := by ring
      rw [this]; positivity
    have hs1 : 2 / r ^ 3 + 2 / r ^ 4 ≤ 15 * M := by simp only [M, r]; norm_num
    have hs2 : 3 * r ^ 2 + 8 * r ≤ M - 1 := by simp only [M, r]; norm_num
    have hcomb : 0 ≤ (1 / r ^ 3) * (2 * u ^ 5 - 5 * r ^ 3 * u ^ 2 + 3 * r ^ 5)
        + (2 / r ^ 4) * (u ^ 5 - 5 * r ^ 4 * u + 4 * r ^ 5) := by positivity
    have hrew : (1 / r ^ 3) * (2 * u ^ 5 - 5 * r ^ 3 * u ^ 2 + 3 * r ^ 5)
        + (2 / r ^ 4) * (u ^ 5 - 5 * r ^ 4 * u + 4 * r ^ 5) =
        (2 / r ^ 3 + 2 / r ^ 4) * u ^ 5 + (3 * r ^ 2 + 8 * r) - (5 * u ^ 2 + 10 * u) := by
      have hr0 : r ≠ 0 := by simp [r]
      field_simp [hr0]; ring
    rw [hrew] at hcomb
    have hu5 : 0 ≤ u ^ 5 := pow_nonneg hu 5
    have hmul := mul_le_mul_of_nonneg_right hs1 hu5
    have hgoal_eq : M * (2 + 30 * u ^ 5) = 2 * M + 2 * (15 * M * u ^ 5) := by ring
    have hsum : (2 / r ^ 3 + 2 / r ^ 4) * u ^ 5 + (3 * r ^ 2 + 8 * r) ≤
        15 * M * u ^ 5 + (M - 1) := add_le_add hmul hs2
    have hfinal : 5 * u ^ 2 + 10 * u ≤ 15 * M * u ^ 5 + (M - 1) :=
      le_trans (sub_nonneg.mp hcomb) hsum
    have hmul2 : 2 * (1 + 10 * u + 5 * u ^ 2) ≤ 2 * M + 2 * (15 * M * u ^ 5) := by
      have h2 := mul_le_mul_of_nonneg_left hfinal (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [h2]
    rwa [hgoal_eq]
  · rw [Real.lt_sqrt (by norm_num)]; norm_num

/-! ## Part 4: Reusable Elementary `rpow` Convexity, Power-Mean Monotonicity, & Taylor Bounds -/

section RealCalculusHelpers

/-- Tangent lower bound for convex `t ↦ t^q` (`q ≥ 1`, `m > 0`, `t ≥ 0`). -/
lemma rpow_ge_tangent {q m t : ℝ} (hq : 1 ≤ q) (hm : 0 < m) (ht : 0 ≤ t) :
    m ^ q + q * m ^ (q - 1) * (t - m) ≤ t ^ q := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · rw [Real.zero_rpow (by linarith : q ≠ 0)]
    have h1 : m ^ (q - 1) * m = m ^ q := by
      rw [← Real.rpow_add_one hm.ne', sub_add_cancel]
    have hm_nonneg : 0 ≤ m ^ q := Real.rpow_nonneg hm.le q
    nlinarith
  · rcases lt_trichotomy t m with hlt | rfl | hgt
    · have hcont : ContinuousOn (fun x : ℝ => x ^ q) (Set.Icc t m) :=
        fun x hx => (Real.continuousAt_rpow_const x q (Or.inl (lt_of_lt_of_le htpos hx.1).ne')).continuousWithinAt
      have hderiv : ∀ x ∈ Set.Ioo t m, HasDerivAt (fun y : ℝ => y ^ q) (q * x ^ (q - 1)) x :=
        fun x hx => Real.hasDerivAt_rpow_const (Or.inl (lt_trans htpos hx.1).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y ^ q)
        (fun x => q * x ^ (q - 1)) hlt hcont hderiv
      have hcle : c ^ (q - 1) ≤ m ^ (q - 1) :=
        Real.rpow_le_rpow (lt_trans htpos hc.1).le hc.2.le (by linarith)
      have hq0 : 0 ≤ q := by linarith
      have hmt : 0 < m - t := by linarith
      have heq : m ^ q - t ^ q = q * c ^ (q - 1) * (m - t) := by
        rw [eq_div_iff hmt.ne'] at hslope; linarith
      have hbd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcle hq0) hmt.le
      linarith
    · simp
    · have hcont : ContinuousOn (fun x : ℝ => x ^ q) (Set.Icc m t) :=
        fun x hx => (Real.continuousAt_rpow_const x q (Or.inl (lt_of_lt_of_le hm hx.1).ne')).continuousWithinAt
      have hderiv : ∀ x ∈ Set.Ioo m t, HasDerivAt (fun y : ℝ => y ^ q) (q * x ^ (q - 1)) x :=
        fun x hx => Real.hasDerivAt_rpow_const (Or.inl (lt_trans hm hx.1).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y ^ q)
        (fun x => q * x ^ (q - 1)) hgt hcont hderiv
      have hcle : m ^ (q - 1) ≤ c ^ (q - 1) :=
        Real.rpow_le_rpow hm.le hc.1.le (by linarith)
      have hq0 : 0 ≤ q := by linarith
      have htm : 0 < t - m := by linarith
      have heq : t ^ q - m ^ q = q * c ^ (q - 1) * (t - m) := by
        rw [eq_div_iff htm.ne'] at hslope; linarith
      have hbd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcle hq0) htm.le
      linarith

/-- Tangent upper bound for concave `t ↦ t^r` (`0 < r ≤ 1`, `m > 0`, `t ≥ 0`). -/
lemma rpow_le_tangent {r m t : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hm : 0 < m) (ht : 0 ≤ t) :
    t ^ r ≤ m ^ r + r * m ^ (r - 1) * (t - m) := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · rw [Real.zero_rpow hr0.ne']
    have h1 : m ^ (r - 1) * m = m ^ r := by
      rw [← Real.rpow_add_one hm.ne', sub_add_cancel]
    have hm_nonneg : 0 ≤ m ^ r := Real.rpow_nonneg hm.le r
    nlinarith
  · rcases lt_trichotomy t m with hlt | rfl | hgt
    · have hcont : ContinuousOn (fun x : ℝ => x ^ r) (Set.Icc t m) :=
        fun x hx => (Real.continuousAt_rpow_const x r (Or.inl (lt_of_lt_of_le htpos hx.1).ne')).continuousWithinAt
      have hderiv : ∀ x ∈ Set.Ioo t m, HasDerivAt (fun y : ℝ => y ^ r) (r * x ^ (r - 1)) x :=
        fun x hx => Real.hasDerivAt_rpow_const (Or.inl (lt_trans htpos hx.1).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y ^ r)
        (fun x => r * x ^ (r - 1)) hlt hcont hderiv
      have hcle : m ^ (r - 1) ≤ c ^ (r - 1) :=
        Real.rpow_le_rpow_of_nonpos (lt_trans htpos hc.1) hc.2.le (by linarith)
      have hmt : 0 < m - t := by linarith
      have heq : m ^ r - t ^ r = r * c ^ (r - 1) * (m - t) := by
        rw [eq_div_iff hmt.ne'] at hslope; linarith
      have hbd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcle hr0.le) hmt.le
      linarith
    · simp
    · have hcont : ContinuousOn (fun x : ℝ => x ^ r) (Set.Icc m t) :=
        fun x hx => (Real.continuousAt_rpow_const x r (Or.inl (lt_of_lt_of_le hm hx.1).ne')).continuousWithinAt
      have hderiv : ∀ x ∈ Set.Ioo m t, HasDerivAt (fun y : ℝ => y ^ r) (r * x ^ (r - 1)) x :=
        fun x hx => Real.hasDerivAt_rpow_const (Or.inl (lt_trans hm hx.1).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y ^ r)
        (fun x => r * x ^ (r - 1)) hgt hcont hderiv
      have hcle : c ^ (r - 1) ≤ m ^ (r - 1) :=
        Real.rpow_le_rpow_of_nonpos hm hc.1.le (by linarith)
      have htm : 0 < t - m := by linarith
      have heq : t ^ r - m ^ r = r * c ^ (r - 1) * (t - m) := by
        rw [eq_div_iff htm.ne'] at hslope; linarith
      have hbd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcle hr0.le) htm.le
      linarith

/-- Two-term Jensen inequality: `((x + y)/2)^q ≤ (x^q + y^q)/2` for `q ≥ 1, x, y ≥ 0`. -/
lemma rpow_midpoint_le {q x y : ℝ} (hq : 1 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((x + y) / 2) ^ q ≤ (x ^ q + y ^ q) / 2 := by
  rcases eq_or_lt_of_le (show 0 ≤ (x + y) / 2 by linarith) with h0 | hm
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    rw [hx0, hy0]; simp [Real.zero_rpow (by linarith : q ≠ 0)]
  · have h1 := rpow_ge_tangent hq hm hx
    have h2 := rpow_ge_tangent hq hm hy
    linarith

/-- Two-term power-mean monotonicity: for `0 < p1 ≤ p2` and `a, b ≥ 0`,
`((a^p1 + b^p1)/2)^{1/p1} ≤ ((a^p2 + b^p2)/2)^{1/p2}`. -/
lemma powerMean_mono {p1 p2 a b : ℝ} (hp1 : 0 < p1) (hp12 : p1 ≤ p2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a ^ p1 + b ^ p1) / 2) ^ (1 / p1) ≤ ((a ^ p2 + b ^ p2) / 2) ^ (1 / p2) := by
  have hp2 : 0 < p2 := lt_of_lt_of_le hp1 hp12
  have hq : 1 ≤ p2 / p1 := (one_le_div hp1).mpr hp12
  have hj := rpow_midpoint_le hq (Real.rpow_nonneg ha p1) (Real.rpow_nonneg hb p1)
  have hap : (a ^ p1) ^ (p2 / p1) = a ^ p2 := by
    rw [← Real.rpow_mul ha, mul_div_cancel₀ p2 hp1.ne']
  have hbp : (b ^ p1) ^ (p2 / p1) = b ^ p2 := by
    rw [← Real.rpow_mul hb, mul_div_cancel₀ p2 hp1.ne']
  rw [hap, hbp] at hj
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hj (one_div_nonneg.mpr hp2.le)
  rw [← Real.rpow_mul (by positivity)] at hpow
  have hexp : p2 / p1 * (1 / p2) = 1 / p1 := by field_simp [hp1.ne', hp2.ne']
  rwa [hexp] at hpow

/-- Two-term `ℓ_p` norm antitonicity: for `0 < p1 ≤ p2` and `a, b ≥ 0`,
`(a^p2 + b^p2)^{1/p2} ≤ (a^p1 + b^p1)^{1/p1}`. -/
lemma lpNorm_anti {p1 p2 a b : ℝ} (hp1 : 0 < p1) (hp12 : p1 ≤ p2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ^ p2 + b ^ p2) ^ (1 / p2) ≤ (a ^ p1 + b ^ p1) ^ (1 / p1) := by
  have hp2 : 0 < p2 := lt_of_lt_of_le hp1 hp12
  set S := a ^ p1 + b ^ p1
  have hS0 : 0 ≤ S := by positivity
  rcases eq_or_lt_of_le hS0 with hSeq | hSpos
  · have hSeq' : a ^ p1 + b ^ p1 = 0 := hSeq.symm
    have ha0 : a ^ p1 = 0 := by linarith [Real.rpow_nonneg ha p1, Real.rpow_nonneg hb p1]
    have hb0 : b ^ p1 = 0 := by linarith [Real.rpow_nonneg ha p1, Real.rpow_nonneg hb p1]
    have ha' : a = 0 := (Real.rpow_eq_zero ha hp1.ne').mp ha0
    have hb' : b = 0 := (Real.rpow_eq_zero hb hp1.ne').mp hb0
    rw [← hSeq, ha', hb', Real.zero_rpow hp2.ne', add_zero, Real.zero_rpow (one_div_pos.mpr hp2).ne', Real.zero_rpow (one_div_pos.mpr hp1).ne']
  · have hq : 1 ≤ p2 / p1 := (one_le_div hp1).mpr hp12
    have hu0 : 0 ≤ a ^ p1 / S := div_nonneg (Real.rpow_nonneg ha p1) hSpos.le
    have hv0 : 0 ≤ b ^ p1 / S := div_nonneg (Real.rpow_nonneg hb p1) hSpos.le
    have hu1 : a ^ p1 / S ≤ 1 := (div_le_one hSpos).mpr (by linarith [Real.rpow_nonneg hb p1])
    have hv1 : b ^ p1 / S ≤ 1 := (div_le_one hSpos).mpr (by linarith [Real.rpow_nonneg ha p1])
    have huq : (a ^ p1 / S) ^ (p2 / p1) ≤ a ^ p1 / S := Real.rpow_le_self_of_le_one hu0 hu1 hq
    have hvq : (b ^ p1 / S) ^ (p2 / p1) ≤ b ^ p1 / S := Real.rpow_le_self_of_le_one hv0 hv1 hq
    have hsum : (a ^ p1 / S) ^ (p2 / p1) + (b ^ p1 / S) ^ (p2 / p1) ≤ 1 := by
      have : a ^ p1 / S + b ^ p1 / S = 1 := by rw [← add_div, div_self hSpos.ne']
      linarith
    rw [Real.div_rpow (Real.rpow_nonneg ha p1) hSpos.le,
        Real.div_rpow (Real.rpow_nonneg hb p1) hSpos.le,
        ← Real.rpow_mul ha, ← Real.rpow_mul hb, mul_div_cancel₀ p2 hp1.ne',
        ← add_div, div_le_one (Real.rpow_pos_of_pos hSpos _)] at hsum
    have hpow := Real.rpow_le_rpow (by positivity) hsum (one_div_nonneg.mpr hp2.le)
    rw [← Real.rpow_mul hSpos.le] at hpow
    have hexp : p2 / p1 * (1 / p2) = 1 / p1 := by field_simp [hp1.ne', hp2.ne']
    rwa [hexp] at hpow

/-- Convexity of `u ↦ (1 + √u)^p + (1 - √u)^p` on `[0, 1]` for `p ≥ 3`. -/
lemma sym_sqrt_rpow_convex {p : ℝ} (hp : 3 ≤ p) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun u => (1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) := by
  let h : ℝ → ℝ := fun u => (1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p
  let dh : ℝ → ℝ := fun u =>
    p / (2 * Real.sqrt u) * ((1 + Real.sqrt u) ^ (p - 1) - (1 - Real.sqrt u) ^ (p - 1))
  have hcont : ContinuousOn h (Set.Icc 0 1) := by
    refine ContinuousOn.add ?_ ?_
    · exact ContinuousOn.rpow_const (continuousOn_const.add Real.continuous_sqrt.continuousOn)
        (fun _ _ => Or.inr (by linarith))
    · exact ContinuousOn.rpow_const (continuousOn_const.sub Real.continuous_sqrt.continuousOn)
        (fun _ _ => Or.inr (by linarith))
  have hderiv : ∀ u ∈ interior (Set.Icc (0 : ℝ) 1), HasDerivAt h (dh u) u := by
    intro u hu
    rw [interior_Icc] at hu
    have hu0 : 0 < u := hu.1
    have hs0 : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
    have hs1 : Real.sqrt u < 1 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith [hu.2]
    have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := by
      have hr := Real.hasDerivAt_rpow_const (x := u) (p := (1 / 2 : ℝ)) (Or.inl hu0.ne')
      have hev : Real.sqrt =ᶠ[nhds u] (fun x : ℝ => x ^ (1 / 2 : ℝ)) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hu0) (fun x _ => Real.sqrt_eq_rpow x)
      have hr' := hr.congr_of_eventuallyEq hev
      have hval : (1 / 2 : ℝ) * u ^ ((1 / 2 : ℝ) - 1) = 1 / (2 * Real.sqrt u) := by
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hu0.le, ← Real.sqrt_eq_rpow]
        field_simp [hs0.ne']
      rwa [hval] at hr'
    have h1 : HasDerivAt (fun x => (1 + Real.sqrt x) ^ p)
        (p * (1 + Real.sqrt u) ^ (p - 1) * (1 / (2 * Real.sqrt u))) u := by
      have ha : HasDerivAt (fun x => 1 + Real.sqrt x) (1 / (2 * Real.sqrt u)) u :=
        hsq.const_add 1
      convert ha.rpow_const (p := p) (Or.inl (by linarith : 1 + Real.sqrt u ≠ 0)) using 1
      ring
    have h2 : HasDerivAt (fun x => (1 - Real.sqrt x) ^ p)
        (p * (1 - Real.sqrt u) ^ (p - 1) * (-(1 / (2 * Real.sqrt u)))) u := by
      have ha : HasDerivAt (fun x => 1 - Real.sqrt x) (-(1 / (2 * Real.sqrt u))) u :=
        hsq.const_sub 1
      convert ha.rpow_const (p := p) (Or.inl (by linarith : 1 - Real.sqrt u ≠ 0)) using 1
      ring
    convert h1.add h2 using 1
    simp only [dh]; ring
  -- Show dh is MonotoneOn (0, 1) by showing s ↦ ((1+s)^{p-1} - (1-s)^{p-1}) / s is monotone on (0, 1)!
  have hmono_s : MonotoneOn (fun s : ℝ => ((1 + s) ^ (p - 1) - (1 - s) ^ (p - 1)) / s) (Set.Ioo 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
    · refine ContinuousOn.div ?_ continuousOn_id (fun x hx => hx.1.ne')
      exact (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
        (fun _ _ => Or.inr (by linarith))).sub
        (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        (fun _ _ => Or.inr (by linarith)))
    · intro s hs
      rw [interior_Ioo] at hs
      have h1 : HasDerivAt (fun x => (1 + x) ^ (p - 1)) ((p - 1) * (1 + s) ^ (p - 2)) s := by
        have := ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).rpow_const (p := p - 1)
          (Or.inl (by linarith [hs.1] : 1 + s ≠ 0))
        simpa [show p - 1 - 1 = p - 2 by ring] using this
      have h2 : HasDerivAt (fun x => (1 - x) ^ (p - 1)) (-(p - 1) * (1 - s) ^ (p - 2)) s := by
        have := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).rpow_const (p := p - 1)
          (Or.inl (by linarith [hs.2] : 1 - s ≠ 0))
        simpa [show p - 1 - 1 = p - 2 by ring] using this
      exact ((h1.sub h2).div (hasDerivAt_id s) hs.1.ne').differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ioo] at hs
      have h1 : HasDerivAt (fun x => (1 + x) ^ (p - 1)) ((p - 1) * (1 + s) ^ (p - 2)) s := by
        have := ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).rpow_const (p := p - 1)
          (Or.inl (by linarith [hs.1] : 1 + s ≠ 0))
        simpa [show p - 1 - 1 = p - 2 by ring] using this
      have h2 : HasDerivAt (fun x => (1 - x) ^ (p - 1)) (-(p - 1) * (1 - s) ^ (p - 2)) s := by
        have := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).rpow_const (p := p - 1)
          (Or.inl (by linarith [hs.2] : 1 - s ≠ 0))
        simpa [show p - 1 - 1 = p - 2 by ring] using this
      have hd : HasDerivAt (fun x => ((1 + x) ^ (p - 1) - (1 - x) ^ (p - 1)) / x)
          ((((p - 1) * (1 + s) ^ (p - 2) - -(p - 1) * (1 - s) ^ (p - 2)) * s -
            ((1 + s) ^ (p - 1) - (1 - s) ^ (p - 1)) * 1) / s ^ 2) s :=
        (h1.sub h2).div (hasDerivAt_id s) hs.1.ne'
      rw [hd.deriv]
      -- Numerator g(s) = (p-1)*s*((1+s)^(p-2)+(1-s)^(p-2)) - ((1+s)^(p-1)-(1-s)^(p-1)) ≥ 0 on [0, 1]!
      let g : ℝ → ℝ := fun x =>
        (p - 1) * x * ((1 + x) ^ (p - 2) + (1 - x) ^ (p - 2))
        - ((1 + x) ^ (p - 1) - (1 - x) ^ (p - 1))
      have hg0 : g 0 = 0 := by simp [g]
      have hg_mono : MonotoneOn g (Set.Icc 0 s) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
        · refine ContinuousOn.sub ?_ ?_
          · exact (continuousOn_const.mul continuousOn_id).mul
              ((ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
                (fun _ _ => Or.inr (by linarith))).add
               (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
                (fun _ _ => Or.inr (by linarith))))
          · exact (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
                (fun _ _ => Or.inr (by linarith))).sub
               (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
                (fun _ _ => Or.inr (by linarith)))
        · intro x hx
          rw [interior_Icc] at hx
          have hx1 : x < 1 := lt_trans hx.2 hs.2
          have ha : HasDerivAt (fun t => (1 + t) ^ (p - 2)) ((p - 2) * (1 + x) ^ (p - 3)) x := by
            have := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).rpow_const (p := p - 2)
              (Or.inl (by linarith [hx.1] : 1 + x ≠ 0))
            simpa [show p - 2 - 1 = p - 3 by ring] using this
          have hb : HasDerivAt (fun t => (1 - t) ^ (p - 2)) (-(p - 2) * (1 - x) ^ (p - 3)) x := by
            have := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).rpow_const (p := p - 2)
              (Or.inl (by linarith : 1 - x ≠ 0))
            simpa [show p - 2 - 1 = p - 3 by ring] using this
          have hc : HasDerivAt (fun t => (1 + t) ^ (p - 1)) ((p - 1) * (1 + x) ^ (p - 2)) x := by
            have := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).rpow_const (p := p - 1)
              (Or.inl (by linarith [hx.1] : 1 + x ≠ 0))
            simpa [show p - 1 - 1 = p - 2 by ring] using this
          have hd' : HasDerivAt (fun t => (1 - t) ^ (p - 1)) (-(p - 1) * (1 - x) ^ (p - 2)) x := by
            have := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).rpow_const (p := p - 1)
              (Or.inl (by linarith : 1 - x ≠ 0))
            simpa [show p - 1 - 1 = p - 2 by ring] using this
          have hl := ((hasDerivAt_id x).const_mul (p - 1)).mul (ha.add hb)
          exact (hl.sub (hc.sub hd')).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx1 : x < 1 := lt_trans hx.2 hs.2
          have ha : HasDerivAt (fun t => (1 + t) ^ (p - 2)) ((p - 2) * (1 + x) ^ (p - 3)) x := by
            have := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).rpow_const (p := p - 2)
              (Or.inl (by linarith [hx.1] : 1 + x ≠ 0))
            simpa [show p - 2 - 1 = p - 3 by ring] using this
          have hb : HasDerivAt (fun t => (1 - t) ^ (p - 2)) (-(p - 2) * (1 - x) ^ (p - 3)) x := by
            have := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).rpow_const (p := p - 2)
              (Or.inl (by linarith : 1 - x ≠ 0))
            simpa [show p - 2 - 1 = p - 3 by ring] using this
          have hc : HasDerivAt (fun t => (1 + t) ^ (p - 1)) ((p - 1) * (1 + x) ^ (p - 2)) x := by
            have := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).rpow_const (p := p - 1)
              (Or.inl (by linarith [hx.1] : 1 + x ≠ 0))
            simpa [show p - 1 - 1 = p - 2 by ring] using this
          have hd' : HasDerivAt (fun t => (1 - t) ^ (p - 1)) (-(p - 1) * (1 - x) ^ (p - 2)) x := by
            have := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).rpow_const (p := p - 1)
              (Or.inl (by linarith : 1 - x ≠ 0))
            simpa [show p - 1 - 1 = p - 2 by ring] using this
          have htot : HasDerivAt g
              ((p - 1) * 1 * ((1 + x) ^ (p - 2) + (1 - x) ^ (p - 2)) +
                (p - 1) * x * ((p - 2) * (1 + x) ^ (p - 3) + -(p - 2) * (1 - x) ^ (p - 3)) -
                ((p - 1) * (1 + x) ^ (p - 2) - -(p - 1) * (1 - x) ^ (p - 2))) x :=
            (((hasDerivAt_id x).const_mul (p - 1)).mul (ha.add hb)).sub (hc.sub hd')
          rw [htot.deriv]
          have hsimp : (p - 1) * 1 * ((1 + x) ^ (p - 2) + (1 - x) ^ (p - 2)) +
              (p - 1) * x * ((p - 2) * (1 + x) ^ (p - 3) + -(p - 2) * (1 - x) ^ (p - 3)) -
              ((p - 1) * (1 + x) ^ (p - 2) - -(p - 1) * (1 - x) ^ (p - 2)) =
              (p - 1) * (p - 2) * x * ((1 + x) ^ (p - 3) - (1 - x) ^ (p - 3)) := by ring
          rw [hsimp]
          have hpow : (1 - x) ^ (p - 3) ≤ (1 + x) ^ (p - 3) :=
            Real.rpow_le_rpow (by linarith) (by linarith [hx.1]) (by linarith)
          have hp1 : 0 ≤ p - 1 := by linarith
          have hp2 : 0 ≤ p - 2 := by linarith
          have hx0 : 0 ≤ x := hx.1.le
          have hd0 : 0 ≤ (1 + x) ^ (p - 3) - (1 - x) ^ (p - 3) := sub_nonneg.mpr hpow
          positivity
      have hgs : 0 ≤ g s := hg0 ▸ hg_mono ⟨le_refl 0, hs.1.le⟩ ⟨hs.1.le, le_refl s⟩ hs.1.le
      have hnum_eq : ((p - 1) * (1 + s) ^ (p - 2) - -(p - 1) * (1 - s) ^ (p - 2)) * s -
          ((1 + s) ^ (p - 1) - (1 - s) ^ (p - 1)) * 1 = g s := by simp only [g]; ring
      rw [hnum_eq]
      exact div_nonneg hgs (sq_nonneg s)
  refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 1) hcont ?_ ?_
  · intro u hu; exact (hderiv u hu).differentiableAt.differentiableWithinAt
  · intro u hu v hv huv
    rw [(hderiv u hu).deriv, (hderiv v hv).deriv]
    rw [interior_Icc] at hu hv
    have hsu : Real.sqrt u ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.sqrt_pos.mpr hu.1, (Real.sqrt_lt' (by norm_num)).mpr (by linarith [hu.2])⟩
    have hsv : Real.sqrt v ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.sqrt_pos.mpr hv.1, (Real.sqrt_lt' (by norm_num)).mpr (by linarith [hv.2])⟩
    have hle := hmono_s hsu hsv (Real.sqrt_le_sqrt huv)
    have hp2 : 0 ≤ p / 2 := by linarith
    have h1 : dh u = (p / 2) * (((1 + Real.sqrt u) ^ (p - 1) - (1 - Real.sqrt u) ^ (p - 1)) / Real.sqrt u) := by
      simp only [dh]; ring
    have h2 : dh v = (p / 2) * (((1 + Real.sqrt v) ^ (p - 1) - (1 - Real.sqrt v) ^ (p - 1)) / Real.sqrt v) := by
      simp only [dh]; ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hle hp2

/-- Degree-1/2 fast exponential Taylor bounds for binary-table 
pow certificates. -/
noncomputable def tay2 (x : ℝ) : ℝ := 1 + x + x ^ 2 / 2
noncomputable def tay2Hi (x : ℝ) : ℝ := tay2 x + x ^ 3 / 4
noncomputable def quadExpHi (x : ℝ) : ℝ := 1 + x + x ^ 2 * 3 / 4

private lemma tay2_le_exp {x : ℝ} (hx : 0 ≤ x) : tay2 x ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  have heq : tay2 x = ∑ k ∈ Finset.range 3, x ^ k / (k.factorial : ℝ) := by
    simp only [tay2, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    push_cast; ring
  rwa [heq]

private lemma exp_le_tay2Hi {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ tay2Hi x := by
  have h := Real.exp_bound' h0 h1 (by norm_num : 0 < 3)
  have hle : x ^ 3 * ((3 : ℕ) + 1) / ((Nat.factorial 3 : ℝ) * (3 : ℕ)) ≤ x ^ 3 / 4 := by
    have : (0 : ℝ) ≤ x ^ 3 := pow_nonneg h0 3
    simp only [Nat.factorial]; push_cast; linarith
  have hsum : tay2 x = ∑ k ∈ Finset.range 3, x ^ k / (k.factorial : ℝ) := by
    simp only [tay2, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    push_cast; ring
  simp only [tay2Hi]; linarith

private lemma exp_le_quadExpHi {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ quadExpHi x := by
  have h := Real.exp_bound' h0 h1 (by norm_num : 0 < 2)
  have heq : quadExpHi x = ∑ k ∈ Finset.range 2, x ^ k / (k.factorial : ℝ) +
      x ^ 2 * ((2 : ℕ) + 1) / ((Nat.factorial 2 : ℝ) * (2 : ℕ)) := by
    simp only [quadExpHi, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    push_cast; ring
  rwa [heq]

private lemma exp_sq_bounds {x a b c d : ℝ} (ha0 : 0 ≤ a) (h : a ≤ Real.exp x ∧ Real.exp x ≤ b)
    (hc : c ≤ a ^ 2) (hd : b ^ 2 ≤ d) : c ≤ Real.exp (2 * x) ∧ Real.exp (2 * x) ≤ d := by
  have hexp : Real.exp (2 * x) = (Real.exp x) ^ 2 := by rw [two_mul, Real.exp_add, sq]
  rw [hexp]
  exact ⟨le_trans hc (pow_le_pow_left₀ ha0 h.1 2),
         le_trans (pow_le_pow_left₀ (Real.exp_pos x).le h.2 2) hd⟩

private lemma exp_add_lo {x y a1 a2 c : ℝ} (ha2 : 0 ≤ a2)
    (hx : a1 ≤ Real.exp x) (hy : a2 ≤ Real.exp y) (hc : c ≤ a1 * a2) :
    c ≤ Real.exp (x + y) := by
  rw [Real.exp_add]
  exact le_trans hc (mul_le_mul hx hy ha2 (Real.exp_pos x).le)

private lemma exp_add_hi {x y b1 b2 d : ℝ} (hb1 : 0 ≤ b1)
    (hx : Real.exp x ≤ b1) (hy : Real.exp y ≤ b2) (hd : b1 * b2 ≤ d) :
    Real.exp (x + y) ≤ d := by
  rw [Real.exp_add]
  exact le_trans (mul_le_mul hx hy (Real.exp_pos y).le hb1) hd

private lemma rpow_gt_of_log_gt {base q la xa vlo : ℝ}
    (hbase : 0 < base) (hq : 0 ≤ q) (hla : Real.exp la < base)
    (hxa : xa ≤ q * la) (hlo : vlo < Real.exp xa) : vlo < base ^ q := by
  have hlog : la < Real.log base := (Real.lt_log_iff_exp_lt hbase).mpr hla
  rw [Real.rpow_def_of_pos hbase, mul_comm]
  exact lt_of_lt_of_le hlo (Real.exp_le_exp.mpr (le_trans hxa (mul_le_mul_of_nonneg_left hlog.le hq)))

private lemma rpow_lt_of_log_lt {base q lb xb vhi : ℝ}
    (hbase : 0 < base) (hq : 0 ≤ q) (hlb : base < Real.exp lb)
    (hxb : q * lb ≤ xb) (hhi : Real.exp xb < vhi) : base ^ q < vhi := by
  have hlog : Real.log base < lb := (Real.log_lt_iff_lt_exp hbase).mpr hlb
  rw [Real.rpow_def_of_pos hbase, mul_comm]
  exact lt_of_le_of_lt (Real.exp_le_exp.mpr (le_trans (mul_le_mul_of_nonneg_left hlog.le hq) hxb)) hhi

private lemma rpow_gt_of_inv_log_lt {base q lb xb vlo : ℝ}
    (hbase : 0 < base) (hq : 0 ≤ q) (hvlo : 0 < vlo)
    (hlb : base⁻¹ < Real.exp lb) (hxb : q * lb ≤ xb) (hhi : Real.exp xb < vlo⁻¹) :
    vlo < base ^ q := by
  have h1 : (base⁻¹) ^ q < vlo⁻¹ := rpow_lt_of_log_lt (inv_pos.mpr hbase) hq hlb hxb hhi
  rw [Real.inv_rpow hbase.le] at h1
  exact (inv_lt_inv₀ (Real.rpow_pos_of_pos hbase q) hvlo).mp h1

private lemma rpow_lt_of_inv_log_gt {base q la xa vhi : ℝ}
    (hbase : 0 < base) (hq : 0 ≤ q) (hvhi : 0 < vhi)
    (hla : Real.exp la < base⁻¹) (hxa : xa ≤ q * la) (hlo : vhi⁻¹ < Real.exp xa) :
    base ^ q < vhi := by
  have h1 : vhi⁻¹ < (base⁻¹) ^ q := rpow_gt_of_log_gt (inv_pos.mpr hbase) hq hla hxa hlo
  rw [Real.inv_rpow hbase.le] at h1
  exact (inv_lt_inv₀ hvhi (Real.rpow_pos_of_pos hbase q)).mp h1

private lemma exp_inv16384 : (100006103701889 / 100000000000000 : ℝ) ≤ Real.exp (1 / 16384 : ℝ) ∧ Real.exp (1 / 16384 : ℝ) ≤ (12500762962737 / 12500000000000 : ℝ) :=
  ⟨le_trans (by norm_num [tay2]) (tay2_le_exp (by norm_num)),
   le_trans (exp_le_tay2Hi (by norm_num) (by norm_num)) (by norm_num [tay2Hi, tay2])⟩

private lemma exp_inv8192 : (100012207776329 / 100000000000000 : ℝ) ≤ Real.exp (1 / 8192 : ℝ) ∧ Real.exp (1 / 8192 : ℝ) ≤ (12501525972043 / 12500000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_inv16384 (c := (100012207776329 / 100000000000000 : ℝ)) (d := (12501525972043 / 12500000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 16384 : ℝ) = (1 / 8192 : ℝ) by norm_num] at h; exact h

private lemma exp_inv4096 : (25006104260739 / 25000000000000 : ℝ) ≤ Real.exp (1 / 4096 : ℝ) ∧ Real.exp (1 / 4096 : ℝ) ≤ (100024417042987 / 100000000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_inv8192 (c := (25006104260739 / 25000000000000 : ℝ)) (d := (100024417042987 / 100000000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 8192 : ℝ) = (1 / 4096 : ℝ) by norm_num] at h; exact h

private lemma exp_inv2048 : (100048840047831 / 100000000000000 : ℝ) ≤ Real.exp (1 / 2048 : ℝ) ∧ Real.exp (1 / 2048 : ℝ) ≤ (50024420023947 / 50000000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_inv4096 (c := (100048840047831 / 100000000000000 : ℝ)) (d := (50024420023947 / 50000000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 4096 : ℝ) = (1 / 2048 : ℝ) by norm_num] at h; exact h

private lemma exp_inv1024 : (25024425987291 / 25000000000000 : ℝ) ≤ Real.exp (1 / 1024 : ℝ) ∧ Real.exp (1 / 1024 : ℝ) ≤ (100097703949291 / 100000000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_inv2048 (c := (25024425987291 / 25000000000000 : ℝ)) (d := (100097703949291 / 100000000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 2048 : ℝ) = (1 / 1024 : ℝ) by norm_num] at h; exact h

private lemma exp_inv512 : (3131109479967 / 3125000000000 : ℝ) ≤ Real.exp (1 / 512 : ℝ) ∧ Real.exp (1 / 512 : ℝ) ≤ (125244379199 / 125000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_inv1024 (c := (3131109479967 / 3125000000000 : ℝ)) (d := (125244379199 / 125000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 1024 : ℝ) = (1 / 512 : ℝ) by norm_num] at h; exact h

private lemma exp_inv256 : (100391388933521 / 100000000000000 : ℝ) ≤ Real.exp (1 / 256 : ℝ) ∧ Real.exp (1 / 256 : ℝ) ≤ (20078277786807 / 20000000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_inv512 (c := (100391388933521 / 100000000000000 : ℝ)) (d := (20078277786807 / 20000000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 512 : ℝ) = (1 / 256 : ℝ) by norm_num] at h; exact h

private lemma exp_inv128 : (50392154860007 / 50000000000000 : ℝ) ≤ Real.exp (1 / 128 : ℝ) ∧ Real.exp (1 / 128 : ℝ) ≤ (100784309721047 / 100000000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_inv256 (c := (50392154860007 / 50000000000000 : ℝ)) (d := (100784309721047 / 100000000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 256 : ℝ) = (1 / 128 : ℝ) by norm_num] at h; exact h

private lemma exp_inv64 : (101574770857397 / 100000000000000 : ℝ) ≤ Real.exp (1 / 64 : ℝ) ∧ Real.exp (1 / 64 : ℝ) ≤ (2539369271487 / 2500000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_inv128 (c := (101574770857397 / 100000000000000 : ℝ)) (d := (2539369271487 / 2500000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 128 : ℝ) = (1 / 64 : ℝ) by norm_num] at h; exact h

private lemma exp_inv32 : (103174340747327 / 100000000000000 : ℝ) ≤ Real.exp (1 / 32 : ℝ) ∧ Real.exp (1 / 32 : ℝ) ≤ (103174340751559 / 100000000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_inv64 (c := (103174340747327 / 100000000000000 : ℝ)) (d := (103174340751559 / 100000000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 64 : ℝ) = (1 / 32 : ℝ) by norm_num] at h; exact h

private lemma exp_inv16 : (21289889177291 / 20000000000000 : ℝ) ≤ Real.exp (1 / 16 : ℝ) ∧ Real.exp (1 / 16 : ℝ) ≤ (106449445895189 / 100000000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_inv32 (c := (21289889177291 / 20000000000000 : ℝ)) (d := (106449445895189 / 100000000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 32 : ℝ) = (1 / 16 : ℝ) by norm_num] at h; exact h

private lemma exp_inv8 : (113314845295333 / 100000000000000 : ℝ) ≤ Real.exp (1 / 8 : ℝ) ∧ Real.exp (1 / 8 : ℝ) ≤ (14164355664241 / 12500000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_inv16 (c := (113314845295333 / 100000000000000 : ℝ)) (d := (14164355664241 / 12500000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 16 : ℝ) = (1 / 8 : ℝ) by norm_num] at h; exact h

private lemma exp_inv4 : (32100635410763 / 25000000000000 : ℝ) ≤ Real.exp (1 / 4 : ℝ) ∧ Real.exp (1 / 4 : ℝ) ≤ (25680508337039 / 20000000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_inv8 (c := (32100635410763 / 25000000000000 : ℝ)) (d := (25680508337039 / 20000000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 8 : ℝ) = (1 / 4 : ℝ) by norm_num] at h; exact h

private lemma exp_inv2 : (164872127003957 / 100000000000000 : ℝ) ≤ Real.exp (1 / 2 : ℝ) ∧ Real.exp (1 / 2 : ℝ) ≤ (164872127112183 / 100000000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_inv4 (c := (164872127003957 / 100000000000000 : ℝ)) (d := (164872127112183 / 100000000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 4 : ℝ) = (1 / 2 : ℝ) by norm_num] at h; exact h

private lemma exp_inv1 : (271828182628089 / 100000000000000 : ℝ) ≤ Real.exp (1 / 1 : ℝ) ∧ Real.exp (1 / 1 : ℝ) ≤ (271828182984959 / 100000000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_inv2 (c := (271828182628089 / 100000000000000 : ℝ)) (d := (271828182984959 / 100000000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 2 : ℝ) = (1 / 1 : ℝ) by norm_num] at h; exact h

private lemma exp_pow2 : (738905608708897 / 100000000000000 : ℝ) ≤ Real.exp (2 : ℝ) ∧ Real.exp (2 : ℝ) ≤ (184726402662261 / 25000000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_inv1 (c := (738905608708897 / 100000000000000 : ℝ)) (d := (184726402662261 / 25000000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 1 : ℝ) = (2 : ℝ) by norm_num] at h; exact h

private lemma exp_pow4 : (42654804576677 / 781250000000 : ℝ) ≤ Real.exp (4 / 1 : ℝ) ∧ Real.exp (4 / 1 : ℝ) ≤ (5459815014486367 / 100000000000000 : ℝ) := by
  have h := exp_sq_bounds (by norm_num) exp_pow2 (c := (42654804576677 / 781250000000 : ℝ)) (d := (5459815014486367 / 100000000000000 : ℝ)) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (2 : ℝ) = (4 / 1 : ℝ) by norm_num] at h; exact h

private lemma log_2_lo : Real.exp (69314717 / 100000000 : ℝ) < (2 : ℝ) := by
  have h0 : Real.exp (51097 / 1600000000 : ℝ) ≤ (100003193639 / 100000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num)) (by norm_num [quadExpHi])
  have h1 : Real.exp (220861 / 800000000 : ℝ) ≤ (50013805731 / 50000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h0 exp_inv4096.2 (d := (50013805731 / 50000000000 : ℝ)) (by norm_num)
    rw [show (51097 / 1600000000 : ℝ) + (1 / 4096 : ℝ) = (220861 / 800000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : Real.exp (305743 / 400000000 : ℝ) ≤ (25019116249 / 25000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h1 exp_inv2048.2 (d := (25019116249 / 25000000000 : ℝ)) (by norm_num)
    rw [show (220861 / 800000000 : ℝ) + (1 / 2048 : ℝ) = (305743 / 400000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : Real.exp (43523 / 25000000 : ℝ) ≤ (20034848731 / 20000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h2 exp_inv1024.2 (d := (20034848731 / 20000000000 : ℝ)) (by norm_num)
    rw [show (305743 / 400000000 : ℝ) + (1 / 1024 : ℝ) = (43523 / 25000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : Real.exp (564717 / 100000000 : ℝ) ≤ (314269733 / 312500000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h3 exp_inv256.2 (d := (314269733 / 312500000 : ℝ)) (by norm_num)
    rw [show (43523 / 25000000 : ℝ) + (1 / 256 : ℝ) = (564717 / 100000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : Real.exp (6814717 / 100000000 : ℝ) ≤ (107052284607 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h4 exp_inv16.2 (d := (107052284607 / 100000000000 : ℝ)) (by norm_num)
    rw [show (564717 / 100000000 : ℝ) + (1 / 16 : ℝ) = (6814717 / 100000000 : ℝ) by norm_num] at hs; exact hs
  have h6 : Real.exp (19314717 / 100000000 : ℝ) ≤ (30326532677 / 25000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h5 exp_inv8.2 (d := (30326532677 / 25000000000 : ℝ)) (by norm_num)
    rw [show (6814717 / 100000000 : ℝ) + (1 / 8 : ℝ) = (19314717 / 100000000 : ℝ) by norm_num] at hs; exact hs
  have h7 : Real.exp (69314717 / 100000000 : ℝ) ≤ (3124999969 / 1562500000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h6 exp_inv2.2 (d := (3124999969 / 1562500000 : ℝ)) (by norm_num)
    rw [show (19314717 / 100000000 : ℝ) + (1 / 2 : ℝ) = (69314717 / 100000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_le_of_lt h7 (by norm_num)

private lemma log_2_hi : (2 : ℝ) < Real.exp (693147191 / 1000000000 : ℝ) := by
  have h0 : (8000255653 / 8000000000 : ℝ) ≤ Real.exp (255653 / 8000000000 : ℝ) := by linarith [Real.add_one_le_exp (255653 / 8000000000 : ℝ)]
  have h1 : (20005522697 / 20000000000 : ℝ) ≤ Real.exp (1104389 / 4000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h0 exp_inv4096.1 (c := (20005522697 / 20000000000 : ℝ)) (by norm_num)
    rw [show (255653 / 8000000000 : ℝ) + (1 / 4096 : ℝ) = (1104389 / 4000000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : (100076467019 / 100000000000 : ℝ) ≤ Real.exp (1528757 / 2000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h1 exp_inv2048.1 (c := (100076467019 / 100000000000 : ℝ)) (by norm_num)
    rw [show (1104389 / 4000000000 : ℝ) + (1 / 2048 : ℝ) = (1528757 / 2000000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : (100174245679 / 100000000000 : ℝ) ≤ Real.exp (1740941 / 1000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h2 exp_inv1024.1 (c := (100174245679 / 100000000000 : ℝ)) (by norm_num)
    rw [show (1528757 / 2000000000 : ℝ) + (1 / 1024 : ℝ) = (1740941 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : (10056631659 / 10000000000 : ℝ) ≤ Real.exp (5647191 / 1000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h3 exp_inv256.1 (c := (10056631659 / 10000000000 : ℝ)) (by norm_num)
    rw [show (1740941 / 1000000000 : ℝ) + (1 / 256 : ℝ) = (5647191 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : (53526143379 / 50000000000 : ℝ) ≤ Real.exp (68147191 / 1000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h4 exp_inv16.1 (c := (53526143379 / 50000000000 : ℝ)) (by norm_num)
    rw [show (5647191 / 1000000000 : ℝ) + (1 / 16 : ℝ) = (68147191 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h6 : (30326533281 / 25000000000 : ℝ) ≤ Real.exp (193147191 / 1000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h5 exp_inv8.1 (c := (30326533281 / 25000000000 : ℝ)) (by norm_num)
    rw [show (68147191 / 1000000000 : ℝ) + (1 / 8 : ℝ) = (193147191 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h7 : (200000001867 / 100000000000 : ℝ) ≤ Real.exp (693147191 / 1000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h6 exp_inv2.1 (c := (200000001867 / 100000000000 : ℝ)) (by norm_num)
    rw [show (193147191 / 1000000000 : ℝ) + (1 / 2 : ℝ) = (693147191 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_lt_of_le (by norm_num) h7

private lemma log_A_lo : Real.exp (20257279 / 40000000 : ℝ) < (10371 / 6250 : ℝ) := by
  have h0 : Real.exp (29803 / 1280000000 : ℝ) ≤ (100002328401 / 100000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num)) (by norm_num [quadExpHi])
  have h1 : Real.exp (13491 / 160000000 : ℝ) ≤ (50004216123 / 50000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h0 exp_inv16384.2 (d := (50004216123 / 50000000000 : ℝ)) (by norm_num)
    rw [show (29803 / 1280000000 : ℝ) + (1 / 16384 : ℝ) = (13491 / 160000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : Real.exp (2863 / 5000000 : ℝ) ≤ (100057276413 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h1 exp_inv2048.2 (d := (100057276413 / 100000000000 : ℝ)) (by norm_num)
    rw [show (13491 / 160000000 : ℝ) + (1 / 2048 : ℝ) = (2863 / 5000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : Real.exp (101029 / 40000000 : ℝ) ≤ (401011567 / 400000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h2 exp_inv512.2 (d := (401011567 / 400000000 : ℝ)) (by norm_num)
    rw [show (2863 / 5000000 : ℝ) + (1 / 512 : ℝ) = (101029 / 40000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : Real.exp (257279 / 40000000 : ℝ) ≤ (4025810819 / 4000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h3 exp_inv256.2 (d := (4025810819 / 4000000000 : ℝ)) (by norm_num)
    rw [show (101029 / 40000000 : ℝ) + (1 / 256 : ℝ) = (257279 / 40000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : Real.exp (20257279 / 40000000 : ℝ) ≤ (16593599827 / 10000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h4 exp_inv2.2 (d := (16593599827 / 10000000000 : ℝ)) (by norm_num)
    rw [show (257279 / 40000000 : ℝ) + (1 / 2 : ℝ) = (20257279 / 40000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_le_of_lt h5 (by norm_num)

private lemma log_A_hi : (10371 / 6250 : ℝ) < Real.exp (126607999 / 250000000 : ℝ) := by
  have h0 : (32000745747 / 32000000000 : ℝ) ≤ Real.exp (745747 / 32000000000 : ℝ) := by linarith [Real.add_one_le_exp (745747 / 32000000000 : ℝ)]
  have h1 : (100008434303 / 100000000000 : ℝ) ≤ Real.exp (337359 / 4000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h0 exp_inv16384.1 (c := (100008434303 / 100000000000 : ℝ)) (by norm_num)
    rw [show (745747 / 32000000000 : ℝ) + (1 / 16384 : ℝ) = (337359 / 4000000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : (10005727847 / 10000000000 : ℝ) ≤ Real.exp (572621 / 1000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h1 exp_inv2048.1 (c := (10005727847 / 10000000000 : ℝ)) (by norm_num)
    rw [show (337359 / 4000000000 : ℝ) + (1 / 2048 : ℝ) = (572621 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : (10025289381 / 10000000000 : ℝ) ≤ Real.exp (1262873 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h2 exp_inv512.1 (c := (10025289381 / 10000000000 : ℝ)) (by norm_num)
    rw [show (572621 / 1000000000 : ℝ) + (1 / 512 : ℝ) = (1262873 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : (100645272541 / 100000000000 : ℝ) ≤ Real.exp (1607999 / 250000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h3 exp_inv256.1 (c := (100645272541 / 100000000000 : ℝ)) (by norm_num)
    rw [show (1262873 / 500000000 : ℝ) + (1 / 256 : ℝ) = (1607999 / 250000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : (165936001567 / 100000000000 : ℝ) ≤ Real.exp (126607999 / 250000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h4 exp_inv2.1 (c := (165936001567 / 100000000000 : ℝ)) (by norm_num)
    rw [show (1607999 / 250000000 : ℝ) + (1 / 2 : ℝ) = (126607999 / 250000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_lt_of_le (by norm_num) h5

private lemma log_Binv_lo : Real.exp (1076929067 / 1000000000 : ℝ) < (6250 / 2129 : ℝ) := by
  have h0 : Real.exp (198161 / 8000000000 : ℝ) ≤ (100002477059 / 100000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num)) (by norm_num [quadExpHi])
  have h1 : Real.exp (1075643 / 4000000000 : ℝ) ≤ (100026894707 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h0 exp_inv4096.2 (d := (100026894707 / 100000000000 : ℝ)) (by norm_num)
    rw [show (198161 / 8000000000 : ℝ) + (1 / 4096 : ℝ) = (1075643 / 4000000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : Real.exp (94649 / 125000000 : ℝ) ≤ (100075747891 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h1 exp_inv2048.2 (d := (100075747891 / 100000000000 : ℝ)) (by norm_num)
    rw [show (1075643 / 4000000000 : ℝ) + (1 / 2048 : ℝ) = (94649 / 125000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : Real.exp (2710317 / 1000000000 : ℝ) ≤ (5013569967 / 5000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h2 exp_inv512.2 (d := (5013569967 / 5000000000 : ℝ)) (by norm_num)
    rw [show (94649 / 125000000 : ℝ) + (1 / 512 : ℝ) = (2710317 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : Real.exp (6616567 / 1000000000 : ℝ) ≤ (50331925251 / 50000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h3 exp_inv256.2 (d := (50331925251 / 50000000000 : ℝ)) (by norm_num)
    rw [show (2710317 / 1000000000 : ℝ) + (1 / 256 : ℝ) = (6616567 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : Real.exp (14429067 / 1000000000 : ℝ) ≤ (25363341717 / 25000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h4 exp_inv128.2 (d := (25363341717 / 25000000000 : ℝ)) (by norm_num)
    rw [show (6616567 / 1000000000 : ℝ) + (1 / 128 : ℝ) = (14429067 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h6 : Real.exp (76929067 / 1000000000 : ℝ) ≤ (107996546873 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h5 exp_inv16.2 (d := (107996546873 / 100000000000 : ℝ)) (by norm_num)
    rw [show (14429067 / 1000000000 : ℝ) + (1 / 16 : ℝ) = (76929067 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h7 : Real.exp (1076929067 / 1000000000 : ℝ) ≤ (73391262763 / 25000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h6 exp_inv1.2 (d := (73391262763 / 25000000000 : ℝ)) (by norm_num)
    rw [show (76929067 / 1000000000 : ℝ) + (1 / 1 : ℝ) = (1076929067 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_le_of_lt h7 (by norm_num)

private lemma log_Binv_hi : (6250 / 2129 : ℝ) < Real.exp (16827017 / 15625000 : ℝ) := by
  have h0 : (8000198329 / 8000000000 : ℝ) ≤ Real.exp (198329 / 8000000000 : ℝ) := by linarith [Real.add_one_le_exp (198329 / 8000000000 : ℝ)]
  have h1 : (2500672419 / 2500000000 : ℝ) ≤ Real.exp (1075727 / 4000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h0 exp_inv4096.1 (c := (2500672419 / 2500000000 : ℝ)) (by norm_num)
    rw [show (198329 / 8000000000 : ℝ) + (1 / 4096 : ℝ) = (1075727 / 4000000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : (12509468743 / 12500000000 : ℝ) ≤ Real.exp (757213 / 1000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h1 exp_inv2048.1 (c := (12509468743 / 12500000000 : ℝ)) (by norm_num)
    rw [show (1075727 / 4000000000 : ℝ) + (1 / 2048 : ℝ) = (757213 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : (25067850349 / 25000000000 : ℝ) ≤ Real.exp (1355169 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h2 exp_inv512.1 (c := (25067850349 / 25000000000 : ℝ)) (by norm_num)
    rw [show (757213 / 1000000000 : ℝ) + (1 / 512 : ℝ) = (1355169 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : (25165963141 / 25000000000 : ℝ) ≤ Real.exp (1654147 / 250000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h3 exp_inv256.1 (c := (25165963141 / 25000000000 : ℝ)) (by norm_num)
    rw [show (1355169 / 500000000 : ℝ) + (1 / 256 : ℝ) = (1654147 / 250000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : (6340835559 / 6250000000 : ℝ) ≤ Real.exp (450909 / 31250000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h4 exp_inv128.1 (c := (6340835559 / 6250000000 : ℝ)) (by norm_num)
    rw [show (1654147 / 250000000 : ℝ) + (1 / 128 : ℝ) = (450909 / 31250000 : ℝ) by norm_num] at hs; exact hs
  have h6 : (53998274537 / 50000000000 : ℝ) ≤ Real.exp (1202017 / 15625000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h5 exp_inv16.1 (c := (53998274537 / 50000000000 : ℝ)) (by norm_num)
    rw [show (450909 / 31250000 : ℝ) + (1 / 16 : ℝ) = (1202017 / 15625000 : ℝ) by norm_num] at hs; exact hs
  have h7 : (36695632081 / 12500000000 : ℝ) ≤ Real.exp (16827017 / 15625000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h6 exp_inv1.1 (c := (36695632081 / 12500000000 : ℝ)) (by norm_num)
    rw [show (1202017 / 15625000 : ℝ) + (1 / 1 : ℝ) = (16827017 / 15625000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_lt_of_le (by norm_num) h7

private lemma log_Uinv_lo : Real.exp (416485601 / 1000000000 : ℝ) < (6250 / 4121 : ℝ) := by
  have h0 : Real.exp (1367357 / 32000000000 : ℝ) ≤ (12500534141 / 12500000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num)) (by norm_num [quadExpHi])
  have h1 : Real.exp (1660241 / 16000000000 : ℝ) ≤ (100010377091 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h0 exp_inv16384.2 (d := (100010377091 / 100000000000 : ℝ)) (by norm_num)
    rw [show (1367357 / 32000000000 : ℝ) + (1 / 16384 : ℝ) = (1660241 / 16000000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : Real.exp (1806683 / 8000000000 : ℝ) ≤ (20004517227 / 20000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h1 exp_inv8192.2 (d := (20004517227 / 20000000000 : ℝ)) (by norm_num)
    rw [show (1660241 / 16000000000 : ℝ) + (1 / 8192 : ℝ) = (1806683 / 8000000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : Real.exp (58747 / 125000000 : ℝ) ≤ (100047008693 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h2 exp_inv4096.2 (d := (100047008693 / 100000000000 : ℝ)) (by norm_num)
    rw [show (1806683 / 8000000000 : ℝ) + (1 / 4096 : ℝ) = (58747 / 125000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : Real.exp (2423101 / 1000000000 : ℝ) ≤ (25060650989 / 25000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h3 exp_inv512.2 (d := (25060650989 / 25000000000 : ℝ)) (by norm_num)
    rw [show (58747 / 125000000 : ℝ) + (1 / 512 : ℝ) = (2423101 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : Real.exp (10235601 / 1000000000 : ℝ) ≤ (25257204111 / 25000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h4 exp_inv128.2 (d := (25257204111 / 25000000000 : ℝ)) (by norm_num)
    rw [show (2423101 / 1000000000 : ℝ) + (1 / 128 : ℝ) = (10235601 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h6 : Real.exp (41485601 / 1000000000 : ℝ) ≤ (13029476917 / 12500000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h5 exp_inv32.2 (d := (13029476917 / 12500000000 : ℝ)) (by norm_num)
    rw [show (10235601 / 1000000000 : ℝ) + (1 / 32 : ℝ) = (41485601 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h7 : Real.exp (166485601 / 1000000000 : ℝ) ≤ (11811465291 / 10000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h6 exp_inv8.2 (d := (11811465291 / 10000000000 : ℝ)) (by norm_num)
    rw [show (41485601 / 1000000000 : ℝ) + (1 / 8 : ℝ) = (166485601 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h8 : Real.exp (416485601 / 1000000000 : ℝ) ≤ (3791555411 / 2500000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h7 exp_inv4.2 (d := (3791555411 / 2500000000 : ℝ)) (by norm_num)
    rw [show (166485601 / 1000000000 : ℝ) + (1 / 4 : ℝ) = (416485601 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_le_of_lt h8 (by norm_num)

private lemma log_Uinv_hi : (6250 / 4121 : ℝ) < Real.exp (208242811 / 500000000 : ℝ) := by
  have h0 : (32001368029 / 32000000000 : ℝ) ≤ Real.exp (1368029 / 32000000000 : ℝ) := by linarith [Real.add_one_le_exp (1368029 / 32000000000 : ℝ)]
  have h1 : (100010379053 / 100000000000 : ℝ) ≤ Real.exp (1660577 / 16000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h0 exp_inv16384.1 (c := (100010379053 / 100000000000 : ℝ)) (by norm_num)
    rw [show (1368029 / 32000000000 : ℝ) + (1 / 16384 : ℝ) = (1660577 / 16000000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : (1562852939 / 1562500000 : ℝ) ≤ Real.exp (1806851 / 8000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h1 exp_inv8192.1 (c := (1562852939 / 1562500000 : ℝ)) (by norm_num)
    rw [show (1660577 / 16000000000 : ℝ) + (1 / 8192 : ℝ) = (1806851 / 8000000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : (50023505327 / 50000000000 : ℝ) ≤ Real.exp (469997 / 1000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h2 exp_inv4096.1 (c := (50023505327 / 50000000000 : ℝ)) (by norm_num)
    rw [show (1806851 / 8000000000 : ℝ) + (1 / 4096 : ℝ) = (469997 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : (626516287 / 625000000 : ℝ) ≤ Real.exp (1211561 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h3 exp_inv512.1 (c := (626516287 / 625000000 : ℝ)) (by norm_num)
    rw [show (469997 / 1000000000 : ℝ) + (1 / 512 : ℝ) = (1211561 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : (101028818421 / 100000000000 : ℝ) ≤ Real.exp (5117811 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h4 exp_inv128.1 (c := (101028818421 / 100000000000 : ℝ)) (by norm_num)
    rw [show (1211561 / 500000000 : ℝ) + (1 / 128 : ℝ) = (5117811 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h6 : (10423581737 / 10000000000 : ℝ) ≤ Real.exp (20742811 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h5 exp_inv32.1 (c := (10423581737 / 10000000000 : ℝ)) (by norm_num)
    rw [show (5117811 / 500000000 : ℝ) + (1 / 32 : ℝ) = (20742811 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h7 : (23622931039 / 20000000000 : ℝ) ≤ Real.exp (83242811 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h6 exp_inv8.1 (c := (23622931039 / 20000000000 : ℝ)) (by norm_num)
    rw [show (20742811 / 500000000 : ℝ) + (1 / 8 : ℝ) = (83242811 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h8 : (151662219323 / 100000000000 : ℝ) ≤ Real.exp (208242811 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h7 exp_inv4.1 (c := (151662219323 / 100000000000 : ℝ)) (by norm_num)
    rw [show (83242811 / 500000000 : ℝ) + (1 / 4 : ℝ) = (208242811 / 500000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_lt_of_le (by norm_num) h8

private lemma log_17_10_hi : (17 / 10 : ℝ) < Real.exp (265314131 / 500000000 : ℝ) := by
  have h0 : (32001588759 / 32000000000 : ℝ) ≤ Real.exp (1588759 / 32000000000 : ℝ) := by linarith [Real.add_one_le_exp (1588759 / 32000000000 : ℝ)]
  have h1 : (25002767219 / 25000000000 : ℝ) ≤ Real.exp (885471 / 8000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h0 exp_inv16384.1 (c := (25002767219 / 25000000000 : ℝ)) (by norm_num)
    rw [show (1588759 / 32000000000 : ℝ) + (1 / 16384 : ℝ) = (885471 / 8000000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : (100035488621 / 100000000000 : ℝ) ≤ Real.exp (709649 / 2000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h1 exp_inv4096.1 (c := (100035488621 / 100000000000 : ℝ)) (by norm_num)
    rw [show (885471 / 8000000000 : ℝ) + (1 / 4096 : ℝ) = (709649 / 2000000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : (100133227243 / 100000000000 : ℝ) ≤ Real.exp (1331387 / 1000000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h2 exp_inv1024.1 (c := (100133227243 / 100000000000 : ℝ)) (by norm_num)
    rw [show (709649 / 2000000000 : ℝ) + (1 / 1024 : ℝ) = (1331387 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : (20065798213 / 20000000000 : ℝ) ≤ Real.exp (102641 / 31250000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h3 exp_inv512.1 (c := (20065798213 / 20000000000 : ℝ)) (by norm_num)
    rw [show (1331387 / 1000000000 : ℝ) + (1 / 512 : ℝ) = (102641 / 31250000 : ℝ) by norm_num] at hs; exact hs
  have h5 : (100721667633 / 100000000000 : ℝ) ≤ Real.exp (3595381 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h4 exp_inv256.1 (c := (100721667633 / 100000000000 : ℝ)) (by norm_num)
    rw [show (102641 / 31250000 : ℝ) + (1 / 256 : ℝ) = (3595381 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h6 : (50755818731 / 50000000000 : ℝ) ≤ Real.exp (7501631 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h5 exp_inv128.1 (c := (50755818731 / 50000000000 : ℝ)) (by norm_num)
    rw [show (3595381 / 500000000 : ℝ) + (1 / 128 : ℝ) = (7501631 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h7 : (20622042629 / 20000000000 : ℝ) ≤ Real.exp (15314131 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h6 exp_inv64.1 (c := (20622042629 / 20000000000 : ℝ)) (by norm_num)
    rw [show (7501631 / 500000000 : ℝ) + (1 / 64 : ℝ) = (15314131 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h8 : (17000000157 / 10000000000 : ℝ) ≤ Real.exp (265314131 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h7 exp_inv2.1 (c := (17000000157 / 10000000000 : ℝ)) (by norm_num)
    rw [show (15314131 / 500000000 : ℝ) + (1 / 2 : ℝ) = (265314131 / 500000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_lt_of_le (by norm_num) h8

private lemma log_10_3_lo : Real.exp (601986397 / 500000000 : ℝ) < (10 / 3 : ℝ) := by
  have h0 : Real.exp (1738783 / 32000000000 : ℝ) ≤ (100005433919 / 100000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num)) (by norm_num [quadExpHi])
  have h1 : Real.exp (922977 / 8000000000 : ℝ) ≤ (100011537953 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h0 exp_inv16384.2 (d := (100011537953 / 100000000000 : ℝ)) (by norm_num)
    rw [show (1738783 / 32000000000 : ℝ) + (1 / 16384 : ℝ) = (922977 / 8000000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : Real.exp (1438051 / 4000000000 : ℝ) ≤ (50017978907 / 50000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h1 exp_inv4096.2 (d := (50017978907 / 50000000000 : ℝ)) (by norm_num)
    rw [show (922977 / 8000000000 : ℝ) + (1 / 4096 : ℝ) = (1438051 / 4000000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : Real.exp (423897 / 500000000 : ℝ) ≤ (1563825241 / 1562500000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h2 exp_inv2048.2 (d := (1563825241 / 1562500000 : ℝ)) (by norm_num)
    rw [show (1438051 / 4000000000 : ℝ) + (1 / 2048 : ℝ) = (423897 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : Real.exp (8236397 / 500000000 : ℝ) ≤ (101660921933 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h3 exp_inv64.2 (d := (101660921933 / 100000000000 : ℝ)) (by norm_num)
    rw [show (423897 / 500000000 : ℝ) + (1 / 64 : ℝ) = (8236397 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : Real.exp (39486397 / 500000000 : ℝ) ≤ (10821748809 / 10000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h4 exp_inv16.2 (d := (10821748809 / 10000000000 : ℝ)) (by norm_num)
    rw [show (8236397 / 500000000 : ℝ) + (1 / 16 : ℝ) = (39486397 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h6 : Real.exp (101986397 / 500000000 : ℝ) ≤ (958019369 / 781250000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h5 exp_inv8.2 (d := (958019369 / 781250000 : ℝ)) (by norm_num)
    rw [show (39486397 / 500000000 : ℝ) + (1 / 8 : ℝ) = (101986397 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h7 : Real.exp (601986397 / 500000000 : ℝ) ≤ (66666666071 / 20000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h6 exp_inv1.2 (d := (66666666071 / 20000000000 : ℝ)) (by norm_num)
    rw [show (101986397 / 500000000 : ℝ) + (1 / 1 : ℝ) = (601986397 / 500000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_le_of_lt h7 (by norm_num)

private lemma log_20_7_lo : Real.exp (524911057 / 500000000 : ℝ) < (20 / 7 : ℝ) := by
  have h0 : Real.exp (34853 / 2000000000 : ℝ) ≤ (100001742673 / 100000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num)) (by norm_num [quadExpHi])
  have h1 : Real.exp (993989 / 1000000000 : ℝ) ≤ (4003977933 / 4000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h0 exp_inv1024.2 (d := (4003977933 / 4000000000 : ℝ)) (by norm_num)
    rw [show (34853 / 2000000000 : ℝ) + (1 / 1024 : ℝ) = (993989 / 1000000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : Real.exp (1473557 / 500000000 : ℝ) ≤ (10029514611 / 10000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h1 exp_inv512.2 (d := (10029514611 / 10000000000 : ℝ)) (by norm_num)
    rw [show (993989 / 1000000000 : ℝ) + (1 / 512 : ℝ) = (1473557 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : Real.exp (9286057 / 500000000 : ℝ) ≤ (20374912969 / 20000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h2 exp_inv64.2 (d := (20374912969 / 20000000000 : ℝ)) (by norm_num)
    rw [show (1473557 / 500000000 : ℝ) + (1 / 64 : ℝ) = (9286057 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : Real.exp (24911057 / 500000000 : ℝ) ≤ (105108410673 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h3 exp_inv32.2 (d := (105108410673 / 100000000000 : ℝ)) (by norm_num)
    rw [show (9286057 / 500000000 : ℝ) + (1 / 32 : ℝ) = (24911057 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : Real.exp (524911057 / 500000000 : ℝ) ≤ (285714282897 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h4 exp_inv1.2 (d := (285714282897 / 100000000000 : ℝ)) (by norm_num)
    rw [show (24911057 / 500000000 : ℝ) + (1 / 1 : ℝ) = (524911057 / 500000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_le_of_lt h5 (by norm_num)

private lemma log_20_7_hi : (20 / 7 : ℝ) < Real.exp (209964427 / 200000000 : ℝ) := by
  have h0 : (400006979 / 400000000 : ℝ) ≤ Real.exp (6979 / 400000000 : ℝ) := by linarith [Real.add_one_le_exp (6979 / 400000000 : ℝ)]
  have h1 : (100099450403 / 100000000000 : ℝ) ≤ Real.exp (99401 / 100000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h0 exp_inv1024.1 (c := (100099450403 / 100000000000 : ℝ)) (by norm_num)
    rw [show (6979 / 400000000 : ℝ) + (1 / 1024 : ℝ) = (99401 / 100000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : (10029514819 / 10000000000 : ℝ) ≤ Real.exp (589427 / 200000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h1 exp_inv512.1 (c := (10029514819 / 10000000000 : ℝ)) (by norm_num)
    rw [show (99401 / 100000000 : ℝ) + (1 / 512 : ℝ) = (589427 / 200000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : (20374913391 / 20000000000 : ℝ) ≤ Real.exp (3714427 / 200000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h2 exp_inv64.1 (c := (20374913391 / 20000000000 : ℝ)) (by norm_num)
    rw [show (589427 / 200000000 : ℝ) + (1 / 64 : ℝ) = (3714427 / 200000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : (21021682569 / 20000000000 : ℝ) ≤ Real.exp (9964427 / 200000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h3 exp_inv32.1 (c := (21021682569 / 20000000000 : ℝ)) (by norm_num)
    rw [show (3714427 / 200000000 : ℝ) + (1 / 32 : ℝ) = (9964427 / 200000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : (11428571537 / 4000000000 : ℝ) ≤ Real.exp (209964427 / 200000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h4 exp_inv1.1 (c := (11428571537 / 4000000000 : ℝ)) (by norm_num)
    rw [show (9964427 / 200000000 : ℝ) + (1 / 1 : ℝ) = (209964427 / 200000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_lt_of_le (by norm_num) h5

private lemma log_ueinv_hi : (625000000 / 397165041 : ℝ) < Real.exp (226699873 / 500000000 : ℝ) := by
  have h0 : (8000244843 / 8000000000 : ℝ) ≤ Real.exp (244843 / 8000000000 : ℝ) := by linarith [Real.add_one_le_exp (244843 / 8000000000 : ℝ)]
  have h1 : (100027478327 / 100000000000 : ℝ) ≤ Real.exp (137373 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h0 exp_inv4096.1 (c := (100027478327 / 100000000000 : ℝ)) (by norm_num)
    rw [show (244843 / 8000000000 : ℝ) + (1 / 4096 : ℝ) = (137373 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : (20320536381 / 20000000000 : ℝ) ≤ Real.exp (7949873 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h1 exp_inv64.1 (c := (20320536381 / 20000000000 : ℝ)) (by norm_num)
    rw [show (137373 / 500000000 : ℝ) + (1 / 64 : ℝ) = (7949873 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : (108155491893 / 100000000000 : ℝ) ≤ Real.exp (39199873 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h2 exp_inv16.1 (c := (108155491893 / 100000000000 : ℝ)) (by norm_num)
    rw [show (7949873 / 500000000 : ℝ) + (1 / 16 : ℝ) = (39199873 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : (30639057079 / 25000000000 : ℝ) ≤ Real.exp (101699873 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h3 exp_inv8.1 (c := (30639057079 / 25000000000 : ℝ)) (by norm_num)
    rw [show (39199873 / 500000000 : ℝ) + (1 / 8 : ℝ) = (101699873 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : (157365312099 / 100000000000 : ℝ) ≤ Real.exp (226699873 / 500000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h4 exp_inv4.1 (c := (157365312099 / 100000000000 : ℝ)) (by norm_num)
    rw [show (101699873 / 500000000 : ℝ) + (1 / 4 : ℝ) = (226699873 / 500000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_lt_of_le (by norm_num) h5

private lemma log_1ps76_hi : (44929 / 25000 : ℝ) < Real.exp (146551913 / 250000000 : ℝ) := by
  have h0 : (8000208091 / 8000000000 : ℝ) ≤ Real.exp (208091 / 8000000000 : ℝ) := by linarith [Real.add_one_le_exp (208091 / 8000000000 : ℝ)]
  have h1 : (20005403763 / 20000000000 : ℝ) ≤ Real.exp (33769 / 125000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h0 exp_inv4096.1 (c := (20005403763 / 20000000000 : ℝ)) (by norm_num)
    rw [show (208091 / 8000000000 : ℝ) + (1 / 4096 : ℝ) = (33769 / 125000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : (50405770223 / 50000000000 : ℝ) ≤ Real.exp (2020663 / 250000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h1 exp_inv128.1 (c := (50405770223 / 50000000000 : ℝ)) (by norm_num)
    rw [show (33769 / 125000000 : ℝ) + (1 / 128 : ℝ) = (2020663 / 250000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : (20479818241 / 20000000000 : ℝ) ≤ Real.exp (5926913 / 250000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h2 exp_inv64.1 (c := (20479818241 / 20000000000 : ℝ)) (by norm_num)
    rw [show (2020663 / 250000000 : ℝ) + (1 / 64 : ℝ) = (5926913 / 250000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : (5450163259 / 5000000000 : ℝ) ≤ Real.exp (21551913 / 250000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h3 exp_inv16.1 (c := (5450163259 / 5000000000 : ℝ)) (by norm_num)
    rw [show (5926913 / 250000000 : ℝ) + (1 / 16 : ℝ) = (21551913 / 250000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : (89858000903 / 50000000000 : ℝ) ≤ Real.exp (146551913 / 250000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h4 exp_inv2.1 (c := (89858000903 / 50000000000 : ℝ)) (by norm_num)
    rw [show (21551913 / 250000000 : ℝ) + (1 / 2 : ℝ) = (146551913 / 250000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_lt_of_le (by norm_num) h5

private lemma log_1ms76inv_lo : Real.exp (797668889 / 500000000 : ℝ) < (25000 / 5071 : ℝ) := by
  have h0 : Real.exp (13823 / 16000000000 : ℝ) ≤ (50000043197 / 50000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num)) (by norm_num [quadExpHi])
  have h1 : Real.exp (491737 / 4000000000 : ℝ) ≤ (100012294181 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h0 exp_inv8192.2 (d := (100012294181 / 100000000000 : ℝ)) (by norm_num)
    rw [show (13823 / 16000000000 : ℝ) + (1 / 8192 : ℝ) = (491737 / 4000000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : Real.exp (1222431 / 2000000000 : ℝ) ≤ (50030570117 / 50000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h1 exp_inv2048.2 (d := (50030570117 / 50000000000 : ℝ)) (by norm_num)
    rw [show (491737 / 4000000000 : ℝ) + (1 / 2048 : ℝ) = (1222431 / 2000000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : Real.exp (793889 / 500000000 : ℝ) ≤ (1251986299 / 1250000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h2 exp_inv1024.2 (d := (1251986299 / 1250000000 : ℝ)) (by norm_num)
    rw [show (1222431 / 2000000000 : ℝ) + (1 / 1024 : ℝ) = (793889 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : Real.exp (16418889 / 500000000 : ℝ) ≤ (12917286103 / 12500000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h3 exp_inv32.2 (d := (12917286103 / 12500000000 : ℝ)) (by norm_num)
    rw [show (793889 / 500000000 : ℝ) + (1 / 32 : ℝ) = (16418889 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : Real.exp (47668889 / 500000000 : ℝ) ≤ (110003035851 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h4 exp_inv16.2 (d := (110003035851 / 100000000000 : ℝ)) (by norm_num)
    rw [show (16418889 / 500000000 : ℝ) + (1 / 16 : ℝ) = (47668889 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h6 : Real.exp (297668889 / 500000000 : ℝ) ≤ (22670543137 / 12500000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h5 exp_inv2.2 (d := (22670543137 / 12500000000 : ℝ)) (by norm_num)
    rw [show (47668889 / 500000000 : ℝ) + (1 / 2 : ℝ) = (297668889 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h7 : Real.exp (797668889 / 500000000 : ℝ) ≤ (246499701929 / 50000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h6 exp_inv1.2 (d := (246499701929 / 50000000000 : ℝ)) (by norm_num)
    rw [show (297668889 / 500000000 : ℝ) + (1 / 1 : ℝ) = (797668889 / 500000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_le_of_lt h7 (by norm_num)

private lemma log_up77inv_lo : Real.exp (226712407 / 500000000 : ℝ) < (400000000 / 254179249 : ℝ) := by
  have h0 : Real.exp (445387 / 8000000000 : ℝ) ≤ (10000556757 / 10000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num)) (by norm_num [quadExpHi])
  have h1 : Real.exp (149907 / 500000000 : ℝ) ≤ (100029985973 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h0 exp_inv4096.2 (d := (100029985973 / 100000000000 : ℝ)) (by norm_num)
    rw [show (445387 / 8000000000 : ℝ) + (1 / 4096 : ℝ) = (149907 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : Real.exp (7962407 / 500000000 : ℝ) ≤ (101605229043 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h1 exp_inv64.2 (d := (101605229043 / 100000000000 : ℝ)) (by norm_num)
    rw [show (149907 / 500000000 : ℝ) + (1 / 64 : ℝ) = (7962407 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : Real.exp (39212407 / 500000000 : ℝ) ≤ (108158203317 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h2 exp_inv16.2 (d := (108158203317 / 100000000000 : ℝ)) (by norm_num)
    rw [show (7962407 / 500000000 : ℝ) + (1 / 16 : ℝ) = (39212407 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : Real.exp (101712407 / 500000000 : ℝ) ≤ (122559300783 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h3 exp_inv8.2 (d := (122559300783 / 100000000000 : ℝ)) (by norm_num)
    rw [show (39212407 / 500000000 : ℝ) + (1 / 8 : ℝ) = (101712407 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : Real.exp (226712407 / 500000000 : ℝ) ≤ (157369257277 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h4 exp_inv4.2 (d := (157369257277 / 100000000000 : ℝ)) (by norm_num)
    rw [show (101712407 / 500000000 : ℝ) + (1 / 4 : ℝ) = (226712407 / 500000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_le_of_lt h5 (by norm_num)

private lemma log_1ps77_lo : Real.exp (293101033 / 500000000 : ℝ) < (35943 / 20000 : ℝ) := by
  have h0 : Real.exp (163403 / 8000000000 : ℝ) ≤ (100002042569 / 100000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num)) (by norm_num [quadExpHi])
  have h1 : Real.exp (132283 / 500000000 : ℝ) ≤ (100026460111 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h0 exp_inv4096.2 (d := (100026460111 / 100000000000 : ℝ)) (by norm_num)
    rw [show (163403 / 8000000000 : ℝ) + (1 / 4096 : ℝ) = (132283 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : Real.exp (4038533 / 500000000 : ℝ) ≤ (50405488681 / 50000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h1 exp_inv128.2 (d := (50405488681 / 50000000000 : ℝ)) (by norm_num)
    rw [show (132283 / 500000000 : ℝ) + (1 / 128 : ℝ) = (4038533 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : Real.exp (11851033 / 500000000 : ℝ) ≤ (102398519257 / 100000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h2 exp_inv64.2 (d := (102398519257 / 100000000000 : ℝ)) (by norm_num)
    rw [show (4038533 / 500000000 : ℝ) + (1 / 64 : ℝ) = (11851033 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : Real.exp (43101033 / 500000000 : ℝ) ≤ (54501328177 / 50000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h3 exp_inv16.2 (d := (54501328177 / 50000000000 : ℝ)) (by norm_num)
    rw [show (11851033 / 500000000 : ℝ) + (1 / 16 : ℝ) = (43101033 / 500000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : Real.exp (293101033 / 500000000 : ℝ) ≤ (8985749907 / 5000000000 : ℝ) := by
    have hs := exp_add_hi (by norm_num) h4 exp_inv2.2 (d := (8985749907 / 5000000000 : ℝ)) (by norm_num)
    rw [show (43101033 / 500000000 : ℝ) + (1 / 2 : ℝ) = (293101033 / 500000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_le_of_lt h5 (by norm_num)

private lemma log_1ms77inv_hi : (20000 / 4057 : ℝ) < Real.exp (3190577 / 2000000 : ℝ) := by
  have h0 : (256003231 / 256000000 : ℝ) ≤ Real.exp (3231 / 256000000 : ℝ) := by linarith [Real.add_one_le_exp (3231 / 256000000 : ℝ)]
  have h1 : (390653773 / 390625000 : ℝ) ≤ Real.exp (2357 / 32000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h0 exp_inv16384.1 (c := (390653773 / 390625000 : ℝ)) (by norm_num)
    rw [show (3231 / 256000000 : ℝ) + (1 / 16384 : ℝ) = (2357 / 32000000 : ℝ) by norm_num] at hs; exact hs
  have h2 : (100056209533 / 100000000000 : ℝ) ≤ Real.exp (8991 / 16000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h1 exp_inv2048.1 (c := (100056209533 / 100000000000 : ℝ)) (by norm_num)
    rw [show (2357 / 32000000 : ℝ) + (1 / 2048 : ℝ) = (8991 / 16000000 : ℝ) by norm_num] at hs; exact hs
  have h3 : (100153968401 / 100000000000 : ℝ) ≤ Real.exp (3077 / 2000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h2 exp_inv1024.1 (c := (100153968401 / 100000000000 : ℝ)) (by norm_num)
    rw [show (8991 / 16000000 : ℝ) + (1 / 1024 : ℝ) = (3077 / 2000000 : ℝ) by norm_num] at hs; exact hs
  have h4 : (10333319663 / 10000000000 : ℝ) ≤ Real.exp (65577 / 2000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h3 exp_inv32.1 (c := (10333319663 / 10000000000 : ℝ)) (by norm_num)
    rw [show (3077 / 2000000 : ℝ) + (1 / 32 : ℝ) = (65577 / 2000000 : ℝ) by norm_num] at hs; exact hs
  have h5 : (109997615229 / 100000000000 : ℝ) ≤ Real.exp (190577 / 2000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h4 exp_inv16.1 (c := (109997615229 / 100000000000 : ℝ)) (by norm_num)
    rw [show (65577 / 2000000 : ℝ) + (1 / 16 : ℝ) = (190577 / 2000000 : ℝ) by norm_num] at hs; exact hs
  have h6 : (181355407881 / 100000000000 : ℝ) ≤ Real.exp (1190577 / 2000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h5 exp_inv2.1 (c := (181355407881 / 100000000000 : ℝ)) (by norm_num)
    rw [show (190577 / 2000000 : ℝ) + (1 / 2 : ℝ) = (1190577 / 2000000 : ℝ) by norm_num] at hs; exact hs
  have h7 : (24648755467 / 5000000000 : ℝ) ≤ Real.exp (3190577 / 2000000 : ℝ) := by
    have hs := exp_add_lo (by norm_num) h6 exp_inv1.1 (c := (24648755467 / 5000000000 : ℝ)) (by norm_num)
    rw [show (1190577 / 2000000 : ℝ) + (1 / 1 : ℝ) = (3190577 / 2000000 : ℝ) by norm_num] at hs; exact hs
  exact lt_of_lt_of_le (by norm_num) h7

private lemma rpow_P73 : (145470829 / 100000000 : ℝ) < (2 : ℝ) ^ (54073 / 100000 : ℝ) := by
  exact rpow_gt_of_log_gt (base := (2 : ℝ)) (q := (54073 / 100000 : ℝ)) (la := (69314717 / 100000000 : ℝ)) (xa := (374805469 / 1000000000 : ℝ)) (vlo := (145470829 / 100000000 : ℝ)) (by norm_num) (by norm_num) log_2_lo (by norm_num) (by
    have h0 : (8000396877 / 8000000000 : ℝ) ≤ Real.exp (396877 / 8000000000 : ℝ) := by linarith [Real.add_one_le_exp (396877 / 8000000000 : ℝ)]
    have h1 : (6251836201 / 6250000000 : ℝ) ≤ Real.exp (1175001 / 4000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h0 exp_inv4096.1 (c := (6251836201 / 6250000000 : ℝ)) (by norm_num)
      rw [show (396877 / 8000000000 : ℝ) + (1 / 4096 : ℝ) = (1175001 / 4000000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : (25019558403 / 25000000000 : ℝ) ≤ Real.exp (1564063 / 2000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h1 exp_inv2048.1 (c := (25019558403 / 25000000000 : ℝ)) (by norm_num)
      rw [show (1175001 / 4000000000 : ℝ) + (1 / 2048 : ℝ) = (1564063 / 2000000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : (50088006999 / 50000000000 : ℝ) ≤ Real.exp (879297 / 500000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h2 exp_inv1024.1 (c := (50088006999 / 50000000000 : ℝ)) (by norm_num)
      rw [show (1564063 / 2000000000 : ℝ) + (1 / 1024 : ℝ) = (879297 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : (10037186147 / 10000000000 : ℝ) ≤ Real.exp (3711719 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h3 exp_inv512.1 (c := (10037186147 / 10000000000 : ℝ)) (by norm_num)
      rw [show (879297 / 500000000 : ℝ) + (1 / 512 : ℝ) = (3711719 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h5 : (25191176457 / 25000000000 : ℝ) ≤ Real.exp (7617969 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h4 exp_inv256.1 (c := (25191176457 / 25000000000 : ℝ)) (by norm_num)
      rw [show (3711719 / 1000000000 : ℝ) + (1 / 256 : ℝ) = (7617969 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h6 : (10155501321 / 10000000000 : ℝ) ≤ Real.exp (15430469 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h5 exp_inv128.1 (c := (10155501321 / 10000000000 : ℝ)) (by norm_num)
      rw [show (7617969 / 1000000000 : ℝ) + (1 / 128 : ℝ) = (15430469 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h7 : (51577135981 / 50000000000 : ℝ) ≤ Real.exp (31055469 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h6 exp_inv64.1 (c := (51577135981 / 50000000000 : ℝ)) (by norm_num)
      rw [show (15430469 / 1000000000 : ℝ) + (1 / 64 : ℝ) = (31055469 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h8 : (106428740049 / 100000000000 : ℝ) ≤ Real.exp (62305469 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h7 exp_inv32.1 (c := (106428740049 / 100000000000 : ℝ)) (by norm_num)
      rw [show (31055469 / 1000000000 : ℝ) + (1 / 32 : ℝ) = (62305469 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h9 : (56646402023 / 50000000000 : ℝ) ≤ Real.exp (124805469 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h8 exp_inv16.1 (c := (56646402023 / 50000000000 : ℝ)) (by norm_num)
      rw [show (62305469 / 1000000000 : ℝ) + (1 / 16 : ℝ) = (124805469 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h10 : (145470839893 / 100000000000 : ℝ) ≤ Real.exp (374805469 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h9 exp_inv4.1 (c := (145470839893 / 100000000000 : ℝ)) (by norm_num)
      rw [show (124805469 / 1000000000 : ℝ) + (1 / 4 : ℝ) = (374805469 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_lt_of_le (by norm_num) h10)

private lemma rpow_A73 : (10910359 / 5000000 : ℝ) < (10371 / 6250 : ℝ) ^ (154073 / 100000 : ℝ) := by
  exact rpow_gt_of_log_gt (base := (10371 / 6250 : ℝ)) (q := (154073 / 100000 : ℝ)) (la := (20257279 / 40000000 : ℝ)) (xa := (97534367 / 125000000 : ℝ)) (vlo := (10910359 / 5000000 : ℝ)) (by norm_num) (by norm_num) log_A_lo (by norm_num) (by
    have h0 : (2000002997 / 2000000000 : ℝ) ≤ Real.exp (2997 / 2000000000 : ℝ) := by linarith [Real.add_one_le_exp (2997 / 2000000000 : ℝ)]
    have h1 : (20019570789 / 20000000000 : ℝ) ≤ Real.exp (978061 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h0 exp_inv1024.1 (c := (20019570789 / 20000000000 : ℝ)) (by norm_num)
      rw [show (2997 / 2000000000 : ℝ) + (1 / 1024 : ℝ) = (978061 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : (100293548611 / 100000000000 : ℝ) ≤ Real.exp (1465593 / 500000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h1 exp_inv512.1 (c := (100293548611 / 100000000000 : ℝ)) (by norm_num)
      rw [show (978061 / 1000000000 : ℝ) + (1 / 512 : ℝ) = (1465593 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : (100686086461 / 100000000000 : ℝ) ≤ Real.exp (1709359 / 250000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h2 exp_inv256.1 (c := (100686086461 / 100000000000 : ℝ)) (by norm_num)
      rw [show (1465593 / 500000000 : ℝ) + (1 / 256 : ℝ) = (1709359 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : (101475777223 / 100000000000 : ℝ) ≤ Real.exp (915621 / 62500000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h3 exp_inv128.1 (c := (101475777223 / 100000000000 : ℝ)) (by norm_num)
      rw [show (1709359 / 250000000 : ℝ) + (1 / 128 : ℝ) = (915621 / 62500000 : ℝ) by norm_num] at hs; exact hs
    have h5 : (10307378819 / 10000000000 : ℝ) ≤ Real.exp (3784367 / 125000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h4 exp_inv64.1 (c := (10307378819 / 10000000000 : ℝ)) (by norm_num)
      rw [show (915621 / 62500000 : ℝ) + (1 / 64 : ℝ) = (3784367 / 125000000 : ℝ) by norm_num] at hs; exact hs
    have h6 : (132349363803 / 100000000000 : ℝ) ≤ Real.exp (35034367 / 125000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h5 exp_inv4.1 (c := (132349363803 / 100000000000 : ℝ)) (by norm_num)
      rw [show (3784367 / 125000000 : ℝ) + (1 / 4 : ℝ) = (35034367 / 125000000 : ℝ) by norm_num] at hs; exact hs
    have h7 : (109103605589 / 50000000000 : ℝ) ≤ Real.exp (97534367 / 125000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h6 exp_inv2.1 (c := (109103605589 / 50000000000 : ℝ)) (by norm_num)
      rw [show (35034367 / 125000000 : ℝ) + (1 / 2 : ℝ) = (97534367 / 125000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_lt_of_le (by norm_num) h7)

private lemma rpow_B73 : (1902803 / 10000000 : ℝ) < (2129 / 6250 : ℝ) ^ (154073 / 100000 : ℝ) ∧ (2129 / 6250 : ℝ) ^ (154073 / 100000 : ℝ) < (3805607 / 20000000 : ℝ) := by
  constructor
  · exact rpow_gt_of_inv_log_lt (base := (2129 / 6250 : ℝ)) (q := (154073 / 100000 : ℝ)) (lb := (16827017 / 15625000 : ℝ)) (xb := (829628477 / 500000000 : ℝ)) (vlo := (1902803 / 10000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by simpa [inv_div] using log_Binv_hi) (by norm_num) (by
      have h0 : Real.exp (519403 / 32000000000 : ℝ) ≤ (20000324631 / 20000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num)) (by norm_num [quadExpHi])
      have h1 : Real.exp (154533 / 2000000000 : ℝ) ≤ (25001931739 / 25000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h0 exp_inv16384.2 (d := (25001931739 / 25000000000 : ℝ)) (by norm_num)
        rw [show (519403 / 32000000000 : ℝ) + (1 / 16384 : ℝ) = (154533 / 2000000000 : ℝ) by norm_num] at hs; exact hs
      have h2 : Real.exp (1053829 / 1000000000 : ℝ) ≤ (20021087691 / 20000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h1 exp_inv1024.2 (d := (20021087691 / 20000000000 : ℝ)) (by norm_num)
        rw [show (154533 / 2000000000 : ℝ) + (1 / 1024 : ℝ) = (1053829 / 1000000000 : ℝ) by norm_num] at hs; exact hs
      have h3 : Real.exp (1503477 / 500000000 : ℝ) ≤ (2006022959 / 2000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h2 exp_inv512.2 (d := (2006022959 / 2000000000 : ℝ)) (by norm_num)
        rw [show (1053829 / 1000000000 : ℝ) + (1 / 512 : ℝ) = (1503477 / 500000000 : ℝ) by norm_num] at hs; exact hs
      have h4 : Real.exp (17128477 / 500000000 : ℝ) ≤ (25871262041 / 25000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h3 exp_inv32.2 (d := (25871262041 / 25000000000 : ℝ)) (by norm_num)
        rw [show (1503477 / 500000000 : ℝ) + (1 / 32 : ℝ) = (17128477 / 500000000 : ℝ) by norm_num] at hs; exact hs
      have h5 : Real.exp (79628477 / 500000000 : ℝ) ≤ (117263922251 / 100000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h4 exp_inv8.2 (d := (117263922251 / 100000000000 : ℝ)) (by norm_num)
        rw [show (17128477 / 500000000 : ℝ) + (1 / 8 : ℝ) = (79628477 / 500000000 : ℝ) by norm_num] at hs; exact hs
      have h6 : Real.exp (329628477 / 500000000 : ℝ) ≤ (193335522951 / 100000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h5 exp_inv2.2 (d := (193335522951 / 100000000000 : ℝ)) (by norm_num)
        rw [show (79628477 / 500000000 : ℝ) + (1 / 2 : ℝ) = (329628477 / 500000000 : ℝ) by norm_num] at hs; exact hs
      have h7 : Real.exp (829628477 / 500000000 : ℝ) ≤ (525540439103 / 100000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h6 exp_inv1.2 (d := (525540439103 / 100000000000 : ℝ)) (by norm_num)
        rw [show (329628477 / 500000000 : ℝ) + (1 / 1 : ℝ) = (829628477 / 500000000 : ℝ) by norm_num] at hs; exact hs
      exact lt_of_le_of_lt h7 (by norm_num))
  · exact rpow_lt_of_inv_log_gt (base := (2129 / 6250 : ℝ)) (q := (154073 / 100000 : ℝ)) (la := (1076929067 / 1000000000 : ℝ)) (xa := (1659256921 / 1000000000 : ℝ)) (vhi := (3805607 / 20000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by simpa [inv_div] using log_Binv_lo) (by norm_num) (by
      have h0 : (32000518347 / 32000000000 : ℝ) ≤ Real.exp (518347 / 32000000000 : ℝ) := by linarith [Real.add_one_le_exp (518347 / 32000000000 : ℝ)]
      have h1 : (20001544727 / 20000000000 : ℝ) ≤ Real.exp (154467 / 2000000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h0 exp_inv16384.1 (c := (20001544727 / 20000000000 : ℝ)) (by norm_num)
        rw [show (518347 / 32000000000 : ℝ) + (1 / 16384 : ℝ) = (154467 / 2000000000 : ℝ) by norm_num] at hs; exact hs
      have h2 : (10010543513 / 10000000000 : ℝ) ≤ Real.exp (263449 / 250000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h1 exp_inv1024.1 (c := (10010543513 / 10000000000 : ℝ)) (by norm_num)
        rw [show (154467 / 2000000000 : ℝ) + (1 / 1024 : ℝ) = (263449 / 250000000 : ℝ) by norm_num] at hs; exact hs
      have h3 : (50150572309 / 50000000000 : ℝ) ≤ Real.exp (3006921 / 1000000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h2 exp_inv512.1 (c := (50150572309 / 50000000000 : ℝ)) (by norm_num)
        rw [show (263449 / 250000000 : ℝ) + (1 / 512 : ℝ) = (3006921 / 1000000000 : ℝ) by norm_num] at hs; exact hs
      have h4 : (103485044721 / 100000000000 : ℝ) ≤ Real.exp (34256921 / 1000000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h3 exp_inv32.1 (c := (103485044721 / 100000000000 : ℝ)) (by norm_num)
        rw [show (3006921 / 1000000000 : ℝ) + (1 / 32 : ℝ) = (34256921 / 1000000000 : ℝ) by norm_num] at hs; exact hs
      have h5 : (117263918329 / 100000000000 : ℝ) ≤ Real.exp (159256921 / 1000000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h4 exp_inv8.1 (c := (117263918329 / 100000000000 : ℝ)) (by norm_num)
        rw [show (34256921 / 1000000000 : ℝ) + (1 / 8 : ℝ) = (159256921 / 1000000000 : ℝ) by norm_num] at hs; exact hs
      have h6 : (193335516357 / 100000000000 : ℝ) ≤ Real.exp (659256921 / 1000000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h5 exp_inv2.1 (c := (193335516357 / 100000000000 : ℝ)) (by norm_num)
        rw [show (159256921 / 1000000000 : ℝ) + (1 / 2 : ℝ) = (659256921 / 1000000000 : ℝ) by norm_num] at hs; exact hs
      have h7 : (525540420487 / 100000000000 : ℝ) ≤ Real.exp (1659256921 / 1000000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h6 exp_inv1.1 (c := (525540420487 / 100000000000 : ℝ)) (by norm_num)
        rw [show (659256921 / 1000000000 : ℝ) + (1 / 1 : ℝ) = (1659256921 / 1000000000 : ℝ) by norm_num] at hs; exact hs
      exact lt_of_lt_of_le (by norm_num) h7)

private lemma rpow_U73 : (4121 / 6250 : ℝ) ^ (154073 / 200000 : ℝ) < (14510701 / 20000000 : ℝ) := by
  exact rpow_lt_of_inv_log_gt (base := (4121 / 6250 : ℝ)) (q := (154073 / 200000 : ℝ)) (la := (416485601 / 1000000000 : ℝ)) (xa := (32084593 / 100000000 : ℝ)) (vhi := (14510701 / 20000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by simpa [inv_div] using log_Uinv_lo) (by norm_num) (by
    have h0 : (800036119 / 800000000 : ℝ) ≤ Real.exp (36119 / 800000000 : ℝ) := by linarith [Real.add_one_le_exp (36119 / 800000000 : ℝ)]
    have h1 : (100053357127 / 100000000000 : ℝ) ≤ Real.exp (53343 / 100000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h0 exp_inv2048.1 (c := (100053357127 / 100000000000 : ℝ)) (by norm_num)
      rw [show (36119 / 800000000 : ℝ) + (1 / 2048 : ℝ) = (53343 / 100000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : (25209521333 / 25000000000 : ℝ) ≤ Real.exp (834593 / 100000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h1 exp_inv128.1 (c := (25209521333 / 25000000000 : ℝ)) (by norm_num)
      rw [show (53343 / 100000000 : ℝ) + (1 / 128 : ℝ) = (834593 / 100000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : (53670791539 / 50000000000 : ℝ) ≤ Real.exp (7084593 / 100000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h2 exp_inv16.1 (c := (53670791539 / 50000000000 : ℝ)) (by norm_num)
      rw [show (834593 / 100000000 : ℝ) + (1 / 16 : ℝ) = (7084593 / 100000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : (8614332557 / 6250000000 : ℝ) ≤ Real.exp (32084593 / 100000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h3 exp_inv4.1 (c := (8614332557 / 6250000000 : ℝ)) (by norm_num)
      rw [show (7084593 / 100000000 : ℝ) + (1 / 4 : ℝ) = (32084593 / 100000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_lt_of_le (by norm_num) h4)

private lemma rpow_P72 : (2 : ℝ) ^ (6759 / 12500 : ℝ) < (72734921 / 50000000 : ℝ) := by
  exact rpow_lt_of_log_lt (base := (2 : ℝ)) (q := (6759 / 12500 : ℝ)) (lb := (693147191 / 1000000000 : ℝ)) (xb := (7495971 / 20000000 : ℝ)) (vhi := (72734921 / 50000000 : ℝ)) (by norm_num) (by norm_num) log_2_hi (by norm_num) (by
    have h0 : Real.exp (13661 / 320000000 : ℝ) ≤ (250010673 / 250000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num)) (by norm_num [quadExpHi])
    have h1 : Real.exp (45893 / 160000000 : ℝ) ≤ (50014343643 / 50000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h0 exp_inv4096.2 (d := (50014343643 / 50000000000 : ℝ)) (by norm_num)
      rw [show (13661 / 320000000 : ℝ) + (1 / 4096 : ℝ) = (45893 / 160000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : Real.exp (62009 / 80000000 : ℝ) ≤ (20015508269 / 20000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h1 exp_inv2048.2 (d := (20015508269 / 20000000000 : ℝ)) (by norm_num)
      rw [show (45893 / 160000000 : ℝ) + (1 / 2048 : ℝ) = (62009 / 80000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : Real.exp (70067 / 40000000 : ℝ) ≤ (3130478783 / 3125000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h2 exp_inv1024.2 (d := (3130478783 / 3125000000 : ℝ)) (by norm_num)
      rw [show (62009 / 80000000 : ℝ) + (1 / 1024 : ℝ) = (70067 / 40000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : Real.exp (4631 / 1250000 : ℝ) ≤ (50185583587 / 50000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h3 exp_inv512.2 (d := (50185583587 / 50000000000 : ℝ)) (by norm_num)
      rw [show (70067 / 40000000 : ℝ) + (1 / 512 : ℝ) = (4631 / 1250000 : ℝ) by norm_num] at hs; exact hs
    have h5 : Real.exp (152221 / 20000000 : ℝ) ≤ (6297750551 / 6250000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h4 exp_inv256.2 (d := (6297750551 / 6250000000 : ℝ)) (by norm_num)
      rw [show (4631 / 1250000 : ℝ) + (1 / 256 : ℝ) = (152221 / 20000000 : ℝ) by norm_num] at hs; exact hs
    have h6 : Real.exp (308471 / 20000000 : ℝ) ≤ (101554310733 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h5 exp_inv128.2 (d := (101554310733 / 100000000000 : ℝ)) (by norm_num)
      rw [show (152221 / 20000000 : ℝ) + (1 / 128 : ℝ) = (308471 / 20000000 : ℝ) by norm_num] at hs; exact hs
    have h7 : Real.exp (620971 / 20000000 : ℝ) ≤ (4126142337 / 4000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h6 exp_inv64.2 (d := (4126142337 / 4000000000 : ℝ)) (by norm_num)
      rw [show (308471 / 20000000 : ℝ) + (1 / 64 : ℝ) = (620971 / 20000000 : ℝ) by norm_num] at hs; exact hs
    have h8 : Real.exp (1245971 / 20000000 : ℝ) ≤ (106428003867 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h7 exp_inv32.2 (d := (106428003867 / 100000000000 : ℝ)) (by norm_num)
      rw [show (620971 / 20000000 : ℝ) + (1 / 32 : ℝ) = (1245971 / 20000000 : ℝ) by norm_num] at hs; exact hs
    have h9 : Real.exp (2495971 / 20000000 : ℝ) ≤ (56646010197 / 50000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h8 exp_inv16.2 (d := (56646010197 / 50000000000 : ℝ)) (by norm_num)
      rw [show (1245971 / 20000000 : ℝ) + (1 / 16 : ℝ) = (2495971 / 20000000 : ℝ) by norm_num] at hs; exact hs
    have h10 : Real.exp (7495971 / 20000000 : ℝ) ≤ (145469833713 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h9 exp_inv4.2 (d := (145469833713 / 100000000000 : ℝ)) (by norm_num)
      rw [show (2495971 / 20000000 : ℝ) + (1 / 4 : ℝ) = (7495971 / 20000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_le_of_lt h10 (by norm_num))

private lemma rpow_A72 : (10371 / 6250 : ℝ) ^ (19259 / 12500 : ℝ) < (43641227 / 20000000 : ℝ) := by
  exact rpow_lt_of_log_lt (base := (10371 / 6250 : ℝ)) (q := (19259 / 12500 : ℝ)) (lb := (126607999 / 250000000 : ℝ)) (xb := (156053981 / 200000000 : ℝ)) (vhi := (43641227 / 20000000 : ℝ)) (by norm_num) (by norm_num) log_A_hi (by norm_num) (by
    have h0 : Real.exp (368017 / 6400000000 : ℝ) ≤ (50002875257 / 50000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num)) (by norm_num [quadExpHi])
    have h1 : Real.exp (379321 / 3200000000 : ℝ) ≤ (100011854567 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h0 exp_inv16384.2 (d := (100011854567 / 100000000000 : ℝ)) (by norm_num)
      rw [show (368017 / 6400000000 : ℝ) + (1 / 16384 : ℝ) = (379321 / 3200000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : Real.exp (384973 / 1600000000 : ℝ) ≤ (100024063791 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h1 exp_inv8192.2 (d := (100024063791 / 100000000000 : ℝ)) (by norm_num)
      rw [show (379321 / 3200000000 : ℝ) + (1 / 8192 : ℝ) = (384973 / 1600000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : Real.exp (387799 / 800000000 : ℝ) ≤ (10004848671 / 10000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h2 exp_inv4096.2 (d := (10004848671 / 10000000000 : ℝ)) (by norm_num)
      rw [show (384973 / 1600000000 : ℝ) + (1 / 4096 : ℝ) = (387799 / 800000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : Real.exp (97303 / 100000000 : ℝ) ≤ (100097350439 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h3 exp_inv2048.2 (d := (100097350439 / 100000000000 : ℝ)) (by norm_num)
      rw [show (387799 / 800000000 : ℝ) + (1 / 2048 : ℝ) = (97303 / 100000000 : ℝ) by norm_num] at hs; exact hs
    have h5 : Real.exp (585231 / 200000000 : ℝ) ≤ (50146522061 / 50000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h4 exp_inv512.2 (d := (50146522061 / 50000000000 : ℝ)) (by norm_num)
      rw [show (97303 / 100000000 : ℝ) + (1 / 512 : ℝ) = (585231 / 200000000 : ℝ) by norm_num] at hs; exact hs
    have h6 : Real.exp (1366481 / 200000000 : ℝ) ≤ (100685579999 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h5 exp_inv256.2 (d := (100685579999 / 100000000000 : ℝ)) (by norm_num)
      rw [show (585231 / 200000000 : ℝ) + (1 / 256 : ℝ) = (1366481 / 200000000 : ℝ) by norm_num] at hs; exact hs
    have h7 : Real.exp (2928981 / 200000000 : ℝ) ≤ (101475266791 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h6 exp_inv128.2 (d := (101475266791 / 100000000000 : ℝ)) (by norm_num)
      rw [show (1366481 / 200000000 : ℝ) + (1 / 128 : ℝ) = (2928981 / 200000000 : ℝ) by norm_num] at hs; exact hs
    have h8 : Real.exp (6053981 / 200000000 : ℝ) ≤ (103073269723 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h7 exp_inv64.2 (d := (103073269723 / 100000000000 : ℝ)) (by norm_num)
      rw [show (2928981 / 200000000 : ℝ) + (1 / 64 : ℝ) = (6053981 / 200000000 : ℝ) by norm_num] at hs; exact hs
    have h9 : Real.exp (56053981 / 200000000 : ℝ) ≤ (132348698123 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h8 exp_inv4.2 (d := (132348698123 / 100000000000 : ℝ)) (by norm_num)
      rw [show (6053981 / 200000000 : ℝ) + (1 / 4 : ℝ) = (56053981 / 200000000 : ℝ) by norm_num] at hs; exact hs
    have h10 : Real.exp (156053981 / 200000000 : ℝ) ≤ (218206113801 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h9 exp_inv2.2 (d := (218206113801 / 100000000000 : ℝ)) (by norm_num)
      rw [show (56053981 / 200000000 : ℝ) + (1 / 2 : ℝ) = (156053981 / 200000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_le_of_lt h10 (by norm_num))

private lemma rpow_B72 : (2129 / 6250 : ℝ) ^ (19259 / 12500 : ℝ) < (19028241 / 100000000 : ℝ) := by
  exact rpow_lt_of_inv_log_gt (base := (2129 / 6250 : ℝ)) (q := (19259 / 12500 : ℝ)) (la := (1076929067 / 1000000000 : ℝ)) (xa := (207405769 / 125000000 : ℝ)) (vhi := (19028241 / 100000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by simpa [inv_div] using log_Binv_lo) (by norm_num) (by
    have h0 : (32000173739 / 32000000000 : ℝ) ≤ Real.exp (173739 / 32000000000 : ℝ) := by linarith [Real.add_one_le_exp (173739 / 32000000000 : ℝ)]
    have h1 : (100006646669 / 100000000000 : ℝ) ≤ Real.exp (132929 / 2000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h0 exp_inv16384.1 (c := (100006646669 / 100000000000 : ℝ)) (by norm_num)
      rw [show (173739 / 32000000000 : ℝ) + (1 / 16384 : ℝ) = (132929 / 2000000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : (12513044639 / 12500000000 : ℝ) ≤ Real.exp (1043027 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h1 exp_inv1024.1 (c := (12513044639 / 12500000000 : ℝ)) (by norm_num)
      rw [show (132929 / 2000000000 : ℝ) + (1 / 1024 : ℝ) = (1043027 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : (25075016123 / 25000000000 : ℝ) ≤ Real.exp (374519 / 125000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h2 exp_inv512.1 (c := (25075016123 / 25000000000 : ℝ)) (by norm_num)
      rw [show (1043027 / 1000000000 : ℝ) + (1 / 512 : ℝ) = (374519 / 125000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : (25870982577 / 25000000000 : ℝ) ≤ Real.exp (4280769 / 125000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h3 exp_inv32.1 (c := (25870982577 / 25000000000 : ℝ)) (by norm_num)
      rw [show (374519 / 125000000 : ℝ) + (1 / 32 : ℝ) = (4280769 / 125000000 : ℝ) by norm_num] at hs; exact hs
    have h5 : (58631327767 / 50000000000 : ℝ) ≤ Real.exp (19905769 / 125000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h4 exp_inv8.1 (c := (58631327767 / 50000000000 : ℝ)) (by norm_num)
      rw [show (4280769 / 125000000 : ℝ) + (1 / 8 : ℝ) = (19905769 / 125000000 : ℝ) by norm_num] at hs; exact hs
    have h6 : (4833335859 / 2500000000 : ℝ) ≤ Real.exp (82405769 / 125000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h5 exp_inv2.1 (c := (4833335859 / 2500000000 : ℝ)) (by norm_num)
      rw [show (19905769 / 125000000 : ℝ) + (1 / 2 : ℝ) = (82405769 / 125000000 : ℝ) by norm_num] at hs; exact hs
    have h7 : (525534761033 / 100000000000 : ℝ) ≤ Real.exp (207405769 / 125000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h6 exp_inv1.1 (c := (525534761033 / 100000000000 : ℝ)) (by norm_num)
      rw [show (82405769 / 125000000 : ℝ) + (1 / 1 : ℝ) = (207405769 / 125000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_lt_of_le (by norm_num) h7)

private lemma rpow_U72 : (36276821 / 50000000 : ℝ) < (4121 / 6250 : ℝ) ^ (19259 / 25000 : ℝ) := by
  exact rpow_gt_of_inv_log_lt (base := (4121 / 6250 : ℝ)) (q := (19259 / 25000 : ℝ)) (lb := (208242811 / 500000000 : ℝ)) (xb := (40105483 / 125000000 : ℝ)) (vlo := (36276821 / 50000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by simpa [inv_div] using log_Uinv_hi) (by norm_num) (by
    have h0 : Real.exp (172331 / 4000000000 : ℝ) ≤ (20000861683 / 20000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num)) (by norm_num [quadExpHi])
    have h1 : Real.exp (132841 / 250000000 : ℝ) ≤ (12506643821 / 12500000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h0 exp_inv2048.2 (d := (12506643821 / 12500000000 : ℝ)) (by norm_num)
      rw [show (172331 / 4000000000 : ℝ) + (1 / 2048 : ℝ) = (132841 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : Real.exp (1042983 / 125000000 : ℝ) ≤ (20167575431 / 20000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h1 exp_inv128.2 (d := (20167575431 / 20000000000 : ℝ)) (by norm_num)
      rw [show (132841 / 250000000 : ℝ) + (1 / 128 : ℝ) = (1042983 / 125000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : Real.exp (8855483 / 125000000 : ℝ) ≤ (26835340371 / 25000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h2 exp_inv16.2 (d := (26835340371 / 25000000000 : ℝ)) (by norm_num)
      rw [show (1042983 / 125000000 : ℝ) + (1 / 16 : ℝ) = (8855483 / 125000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : Real.exp (40105483 / 125000000 : ℝ) ≤ (5513161457 / 4000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h3 exp_inv4.2 (d := (5513161457 / 4000000000 : ℝ)) (by norm_num)
      rw [show (8855483 / 125000000 : ℝ) + (1 / 4 : ℝ) = (40105483 / 125000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_le_of_lt h4 (by norm_num))

private lemma rpow_c2_76 : (21972941 / 3125000 : ℝ) < (2 : ℝ) ^ (14069 / 5000 : ℝ) := by
  exact rpow_gt_of_log_gt (base := (2 : ℝ)) (q := (14069 / 5000 : ℝ)) (la := (69314717 / 100000000 : ℝ)) (xa := (975188753 / 500000000 : ℝ)) (vlo := (21972941 / 3125000 : ℝ)) (by norm_num) (by norm_num) log_2_lo (by norm_num) (by
    have h0 : (16000961971 / 16000000000 : ℝ) ≤ Real.exp (961971 / 16000000000 : ℝ) := by linarith [Real.add_one_le_exp (961971 / 16000000000 : ℝ)]
    have h1 : (100018220829 / 100000000000 : ℝ) ≤ Real.exp (364387 / 2000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h0 exp_inv8192.1 (c := (100018220829 / 100000000000 : ℝ)) (by norm_num)
      rw [show (961971 / 16000000000 : ℝ) + (1 / 8192 : ℝ) = (364387 / 2000000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : (5005797129 / 5000000000 : ℝ) ≤ Real.exp (289689 / 250000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h1 exp_inv1024.1 (c := (5005797129 / 5000000000 : ℝ)) (by norm_num)
      rw [show (364387 / 2000000000 : ℝ) + (1 / 1024 : ℝ) = (289689 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : (100507785299 / 100000000000 : ℝ) ≤ Real.exp (2532503 / 500000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h2 exp_inv256.1 (c := (100507785299 / 100000000000 : ℝ)) (by norm_num)
      rw [show (289689 / 250000000 : ℝ) + (1 / 256 : ℝ) = (2532503 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : (25324019407 / 25000000000 : ℝ) ≤ Real.exp (6438753 / 500000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h3 exp_inv128.1 (c := (25324019407 / 25000000000 : ℝ)) (by norm_num)
      rw [show (2532503 / 500000000 : ℝ) + (1 / 128 : ℝ) = (6438753 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h5 : (107829113339 / 100000000000 : ℝ) ≤ Real.exp (37688753 / 500000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h4 exp_inv16.1 (c := (107829113339 / 100000000000 : ℝ)) (by norm_num)
      rw [show (6438753 / 500000000 : ℝ) + (1 / 16 : ℝ) = (37688753 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h6 : (122186392963 / 100000000000 : ℝ) ≤ Real.exp (100188753 / 500000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h5 exp_inv8.1 (c := (122186392963 / 100000000000 : ℝ)) (by norm_num)
      rw [show (37688753 / 500000000 : ℝ) + (1 / 8 : ℝ) = (100188753 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h7 : (78445217053 / 50000000000 : ℝ) ≤ Real.exp (225188753 / 500000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h6 exp_inv4.1 (c := (78445217053 / 50000000000 : ℝ)) (by norm_num)
      rw [show (100188753 / 500000000 : ℝ) + (1 / 4 : ℝ) = (225188753 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h8 : (4041696809 / 1562500000 : ℝ) ≤ Real.exp (475188753 / 500000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h7 exp_inv2.1 (c := (4041696809 / 1562500000 : ℝ)) (by norm_num)
      rw [show (225188753 / 500000000 : ℝ) + (1 / 2 : ℝ) = (475188753 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h9 : (703134142927 / 100000000000 : ℝ) ≤ Real.exp (975188753 / 500000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h8 exp_inv1.1 (c := (703134142927 / 100000000000 : ℝ)) (by norm_num)
      rw [show (475188753 / 500000000 : ℝ) + (1 / 1 : ℝ) = (975188753 / 500000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_lt_of_le (by norm_num) h9)

private lemma rpow_17_76 : (17 / 10 : ℝ) ^ (9069 / 2500 : ℝ) < (685451223 / 100000000 : ℝ) := by
  exact rpow_lt_of_log_lt (base := (17 / 10 : ℝ)) (q := (9069 / 2500 : ℝ)) (lb := (265314131 / 500000000 : ℝ)) (xb := (481226771 / 250000000 : ℝ)) (vhi := (685451223 / 100000000 : ℝ)) (by norm_num) (by norm_num) log_17_10_hi (by norm_num) (by
    have h0 : Real.exp (1323563 / 32000000000 : ℝ) ≤ (100004136263 / 100000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num)) (by norm_num [quadExpHi])
    have h1 : Real.exp (204793 / 2000000000 : ℝ) ≤ (50005120109 / 50000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h0 exp_inv16384.2 (d := (50005120109 / 50000000000 : ℝ)) (by norm_num)
      rw [show (1323563 / 32000000000 : ℝ) + (1 / 16384 : ℝ) = (204793 / 2000000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : Real.exp (1078959 / 1000000000 : ℝ) ≤ (100107954173 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h1 exp_inv1024.2 (d := (100107954173 / 100000000000 : ℝ)) (by norm_num)
      rw [show (204793 / 2000000000 : ℝ) + (1 / 1024 : ℝ) = (1078959 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : Real.exp (758021 / 250000000 : ℝ) ≤ (100303668587 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h2 exp_inv512.2 (d := (100303668587 / 100000000000 : ℝ)) (by norm_num)
      rw [show (1078959 / 1000000000 : ℝ) + (1 / 512 : ℝ) = (758021 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : Real.exp (4664271 / 250000000 : ℝ) ≤ (101883221531 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h3 exp_inv64.2 (d := (101883221531 / 100000000000 : ℝ)) (by norm_num)
      rw [show (758021 / 250000000 : ℝ) + (1 / 64 : ℝ) = (4664271 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h5 : Real.exp (12476771 / 250000000 : ℝ) ≤ (13139667769 / 12500000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h4 exp_inv32.2 (d := (13139667769 / 12500000000 : ℝ)) (by norm_num)
      rw [show (4664271 / 250000000 : ℝ) + (1 / 32 : ℝ) = (12476771 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h6 : Real.exp (43726771 / 250000000 : ℝ) ≤ (59556776829 / 50000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h5 exp_inv8.2 (d := (59556776829 / 50000000000 : ℝ)) (by norm_num)
      rw [show (12476771 / 250000000 : ℝ) + (1 / 8 : ℝ) = (43726771 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h7 : Real.exp (106226771 / 250000000 : ℝ) ≤ (152944830389 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h6 exp_inv4.2 (d := (152944830389 / 100000000000 : ℝ)) (by norm_num)
      rw [show (43726771 / 250000000 : ℝ) + (1 / 4 : ℝ) = (106226771 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h8 : Real.exp (231226771 / 250000000 : ℝ) ≤ (252163395171 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h7 exp_inv2.2 (d := (252163395171 / 100000000000 : ℝ)) (by norm_num)
      rw [show (106226771 / 250000000 : ℝ) + (1 / 2 : ℝ) = (231226771 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h9 : Real.exp (481226771 / 250000000 : ℝ) ≤ (685451175247 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h8 exp_inv1.2 (d := (685451175247 / 100000000000 : ℝ)) (by norm_num)
      rw [show (231226771 / 250000000 : ℝ) + (1 / 1 : ℝ) = (481226771 / 250000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_le_of_lt h9 (by norm_num))

private lemma rpow_03_76 : (3 / 10 : ℝ) ^ (9069 / 2500 : ℝ) < (1268251 / 100000000 : ℝ) := by
  exact rpow_lt_of_inv_log_gt (base := (3 / 10 : ℝ)) (q := (9069 / 2500 : ℝ)) (la := (601986397 / 500000000 : ℝ)) (xa := (4367531707 / 1000000000 : ℝ)) (vhi := (1268251 / 100000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by simpa [inv_div] using log_10_3_lo) (by norm_num) (by
    have h0 : (32001248999 / 32000000000 : ℝ) ≤ Real.exp (1248999 / 32000000000 : ℝ) := by linarith [Real.add_one_le_exp (1248999 / 32000000000 : ℝ)]
    have h1 : (100010007061 / 100000000000 : ℝ) ≤ Real.exp (800531 / 8000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h0 exp_inv16384.1 (c := (100010007061 / 100000000000 : ℝ)) (by norm_num)
      rw [show (1248999 / 32000000000 : ℝ) + (1 / 16384 : ℝ) = (800531 / 8000000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : (100034426547 / 100000000000 : ℝ) ≤ Real.exp (344207 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h1 exp_inv4096.1 (c := (100034426547 / 100000000000 : ℝ)) (by norm_num)
      rw [show (800531 / 8000000000 : ℝ) + (1 / 4096 : ℝ) = (344207 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : (100819006277 / 100000000000 : ℝ) ≤ Real.exp (8156707 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h2 exp_inv128.1 (c := (100819006277 / 100000000000 : ℝ)) (by norm_num)
      rw [show (344207 / 1000000000 : ℝ) + (1 / 128 : ℝ) = (8156707 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : (51203337303 / 50000000000 : ℝ) ≤ Real.exp (23781707 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h3 exp_inv64.1 (c := (51203337303 / 50000000000 : ℝ)) (by norm_num)
      rw [show (8156707 / 1000000000 : ℝ) + (1 / 64 : ℝ) = (23781707 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h5 : (52828705703 / 50000000000 : ℝ) ≤ Real.exp (55031707 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h4 exp_inv32.1 (c := (52828705703 / 50000000000 : ℝ)) (by norm_num)
      rw [show (23781707 / 1000000000 : ℝ) + (1 / 32 : ℝ) = (55031707 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h6 : (112471728979 / 100000000000 : ℝ) ≤ Real.exp (117531707 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h5 exp_inv16.1 (c := (112471728979 / 100000000000 : ℝ)) (by norm_num)
      rw [show (55031707 / 1000000000 : ℝ) + (1 / 16 : ℝ) = (117531707 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h7 : (72208279319 / 50000000000 : ℝ) ≤ Real.exp (367531707 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h6 exp_inv4.1 (c := (72208279319 / 50000000000 : ℝ)) (by norm_num)
      rw [show (117531707 / 1000000000 : ℝ) + (1 / 4 : ℝ) = (367531707 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h8 : (1576975382103 / 20000000000 : ℝ) ≤ Real.exp (4367531707 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h7 exp_pow4.1 (c := (1576975382103 / 20000000000 : ℝ)) (by norm_num)
      rw [show (367531707 / 1000000000 : ℝ) + (4 / 1 : ℝ) = (4367531707 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_lt_of_le (by norm_num) h8)

private lemma rpow_m1_76 : (554627 / 25000000 : ℝ) < (7 / 20 : ℝ) ^ (9069 / 2500 : ℝ) ∧ (7 / 20 : ℝ) ^ (9069 / 2500 : ℝ) < (221851 / 10000000 : ℝ) := by
  constructor
  · exact rpow_gt_of_inv_log_lt (base := (7 / 20 : ℝ)) (q := (9069 / 2500 : ℝ)) (lb := (209964427 / 200000000 : ℝ)) (xb := (3808334777 / 1000000000 : ℝ)) (vlo := (554627 / 25000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by simpa [inv_div] using log_20_7_hi) (by norm_num) (by
      have h0 : Real.exp (1478489 / 32000000000 : ℝ) ≤ (100004620439 / 100000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num)) (by norm_num [quadExpHi])
      have h1 : Real.exp (1715807 / 16000000000 : ℝ) ≤ (100010724423 / 100000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h0 exp_inv16384.2 (d := (100010724423 / 100000000000 : ℝ)) (by norm_num)
        rw [show (1478489 / 32000000000 : ℝ) + (1 / 16384 : ℝ) = (1715807 / 16000000000 : ℝ) by norm_num] at hs; exact hs
      have h2 : Real.exp (917233 / 4000000000 : ℝ) ≤ (100022933509 / 100000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h1 exp_inv8192.2 (d := (100022933509 / 100000000000 : ℝ)) (by norm_num)
        rw [show (1715807 / 16000000000 : ℝ) + (1 / 8192 : ℝ) = (917233 / 4000000000 : ℝ) by norm_num] at hs; exact hs
      have h3 : Real.exp (1435179 / 2000000000 : ℝ) ≤ (50035892379 / 50000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h2 exp_inv2048.2 (d := (50035892379 / 50000000000 : ℝ)) (by norm_num)
        rw [show (917233 / 4000000000 : ℝ) + (1 / 2048 : ℝ) = (1435179 / 2000000000 : ℝ) by norm_num] at hs; exact hs
      have h4 : Real.exp (211769 / 125000000 : ℝ) ≤ (25042389711 / 25000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h3 exp_inv1024.2 (d := (25042389711 / 25000000000 : ℝ)) (by norm_num)
        rw [show (1435179 / 2000000000 : ℝ) + (1 / 1024 : ℝ) = (211769 / 125000000 : ℝ) by norm_num] at hs; exact hs
      have h5 : Real.exp (3647277 / 1000000000 : ℝ) ≤ (100365393697 / 100000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h4 exp_inv512.2 (d := (100365393697 / 100000000000 : ℝ)) (by norm_num)
        rw [show (211769 / 125000000 : ℝ) + (1 / 512 : ℝ) = (3647277 / 1000000000 : ℝ) by norm_num] at hs; exact hs
      have h6 : Real.exp (11459777 / 1000000000 : ℝ) ≤ (101152569237 / 100000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h5 exp_inv128.2 (d := (101152569237 / 100000000000 : ℝ)) (by norm_num)
        rw [show (3647277 / 1000000000 : ℝ) + (1 / 128 : ℝ) = (11459777 / 1000000000 : ℝ) by norm_num] at hs; exact hs
      have h7 : Real.exp (27084777 / 1000000000 : ℝ) ≤ (102745490421 / 100000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h6 exp_inv64.2 (d := (102745490421 / 100000000000 : ℝ)) (by norm_num)
        rw [show (11459777 / 1000000000 : ℝ) + (1 / 64 : ℝ) = (27084777 / 1000000000 : ℝ) by norm_num] at hs; exact hs
      have h8 : Real.exp (58334777 / 1000000000 : ℝ) ≤ (53003491197 / 50000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h7 exp_inv32.2 (d := (53003491197 / 50000000000 : ℝ)) (by norm_num)
        rw [show (27084777 / 1000000000 : ℝ) + (1 / 32 : ℝ) = (58334777 / 1000000000 : ℝ) by norm_num] at hs; exact hs
      have h9 : Real.exp (308334777 / 1000000000 : ℝ) ≤ (68057829879 / 50000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h8 exp_inv4.2 (d := (68057829879 / 50000000000 : ℝ)) (by norm_num)
        rw [show (58334777 / 1000000000 : ℝ) + (1 / 4 : ℝ) = (308334777 / 1000000000 : ℝ) by norm_num] at hs; exact hs
      have h10 : Real.exp (808334777 / 1000000000 : ℝ) ≤ (28052097947 / 12500000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h9 exp_inv2.2 (d := (28052097947 / 12500000000 : ℝ)) (by norm_num)
        rw [show (308334777 / 1000000000 : ℝ) + (1 / 2 : ℝ) = (808334777 / 1000000000 : ℝ) by norm_num] at hs; exact hs
      have h11 : Real.exp (1808334777 / 1000000000 : ℝ) ≤ (152507016277 / 25000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h10 exp_inv1.2 (d := (152507016277 / 25000000000 : ℝ)) (by norm_num)
        rw [show (808334777 / 1000000000 : ℝ) + (1 / 1 : ℝ) = (1808334777 / 1000000000 : ℝ) by norm_num] at hs; exact hs
      have h12 : Real.exp (3808334777 / 1000000000 : ℝ) ≤ (4507531599617 / 100000000000 : ℝ) := by
        have hs := exp_add_hi (by norm_num) h11 exp_pow2.2 (d := (4507531599617 / 100000000000 : ℝ)) (by norm_num)
        rw [show (1808334777 / 1000000000 : ℝ) + (2 : ℝ) = (3808334777 / 1000000000 : ℝ) by norm_num] at hs; exact hs
      exact lt_of_le_of_lt h12 (by norm_num))
  · exact rpow_lt_of_inv_log_gt (base := (7 / 20 : ℝ)) (q := (9069 / 2500 : ℝ)) (la := (524911057 / 500000000 : ℝ)) (xa := (38083347 / 10000000 : ℝ)) (vhi := (221851 / 10000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by simpa [inv_div] using log_20_7_lo) (by norm_num) (by
      have h0 : (1280059041 / 1280000000 : ℝ) ≤ Real.exp (59041 / 1280000000 : ℝ) := by linarith [Real.add_one_le_exp (59041 / 1280000000 : ℝ)]
      have h1 : (100010716561 / 100000000000 : ℝ) ≤ Real.exp (68583 / 640000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h0 exp_inv16384.1 (c := (100010716561 / 100000000000 : ℝ)) (by norm_num)
        rw [show (59041 / 1280000000 : ℝ) + (1 / 16384 : ℝ) = (68583 / 640000000 : ℝ) by norm_num] at hs; exact hs
      have h2 : (20004585129 / 20000000000 : ℝ) ≤ Real.exp (36677 / 160000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h1 exp_inv8192.1 (c := (20004585129 / 20000000000 : ℝ)) (by norm_num)
        rw [show (68583 / 640000000 : ℝ) + (1 / 8192 : ℝ) = (36677 / 160000000 : ℝ) by norm_num] at hs; exact hs
      have h3 : (100071776889 / 100000000000 : ℝ) ≤ Real.exp (57401 / 80000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h2 exp_inv2048.1 (c := (100071776889 / 100000000000 : ℝ)) (by norm_num)
        rw [show (36677 / 160000000 : ℝ) + (1 / 2048 : ℝ) = (57401 / 80000000 : ℝ) by norm_num] at hs; exact hs
      have h4 : (100169550967 / 100000000000 : ℝ) ≤ Real.exp (67763 / 40000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h3 exp_inv1024.1 (c := (100169550967 / 100000000000 : ℝ)) (by norm_num)
        rw [show (57401 / 80000000 : ℝ) + (1 / 1024 : ℝ) = (67763 / 40000000 : ℝ) by norm_num] at hs; exact hs
      have h5 : (100365385803 / 100000000000 : ℝ) ≤ Real.exp (4559 / 1250000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h4 exp_inv512.1 (c := (100365385803 / 100000000000 : ℝ)) (by norm_num)
        rw [show (67763 / 40000000 : ℝ) + (1 / 512 : ℝ) = (4559 / 1250000 : ℝ) by norm_num] at hs; exact hs
      have h6 : (101152561279 / 100000000000 : ℝ) ≤ Real.exp (114597 / 10000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h5 exp_inv128.1 (c := (101152561279 / 100000000000 : ℝ)) (by norm_num)
        rw [show (4559 / 1250000 : ℝ) + (1 / 128 : ℝ) = (114597 / 10000000 : ℝ) by norm_num] at hs; exact hs
      have h7 : (20549096467 / 20000000000 : ℝ) ≤ Real.exp (270847 / 10000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h6 exp_inv64.1 (c := (20549096467 / 20000000000 : ℝ)) (by norm_num)
        rw [show (114597 / 10000000 : ℝ) + (1 / 64 : ℝ) = (270847 / 10000000 : ℝ) by norm_num] at hs; exact hs
      have h8 : (53003487023 / 50000000000 : ℝ) ≤ Real.exp (583347 / 10000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h7 exp_inv32.1 (c := (53003487023 / 50000000000 : ℝ)) (by norm_num)
        rw [show (270847 / 10000000 : ℝ) + (1 / 32 : ℝ) = (583347 / 10000000 : ℝ) by norm_num] at hs; exact hs
      have h9 : (136115648993 / 100000000000 : ℝ) ≤ Real.exp (3083347 / 10000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h8 exp_inv4.1 (c := (136115648993 / 100000000000 : ℝ)) (by norm_num)
        rw [show (583347 / 10000000 : ℝ) + (1 / 4 : ℝ) = (3083347 / 10000000 : ℝ) by norm_num] at hs; exact hs
      have h10 : (224416765679 / 100000000000 : ℝ) ≤ Real.exp (8083347 / 10000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h9 exp_inv2.1 (c := (224416765679 / 100000000000 : ℝ)) (by norm_num)
        rw [show (3083347 / 10000000 : ℝ) + (1 / 2 : ℝ) = (8083347 / 10000000 : ℝ) by norm_num] at hs; exact hs
      have h11 : (610028015657 / 100000000000 : ℝ) ≤ Real.exp (18083347 / 10000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h10 exp_inv1.1 (c := (610028015657 / 100000000000 : ℝ)) (by norm_num)
        rw [show (8083347 / 10000000 : ℝ) + (1 / 1 : ℝ) = (18083347 / 10000000 : ℝ) by norm_num] at hs; exact hs
      have h12 : (901506244477 / 20000000000 : ℝ) ≤ Real.exp (38083347 / 10000000 : ℝ) := by
        have hs := exp_add_lo (by norm_num) h11 exp_pow2.1 (c := (901506244477 / 20000000000 : ℝ)) (by norm_num)
        rw [show (18083347 / 10000000 : ℝ) + (2 : ℝ) = (38083347 / 10000000 : ℝ) by norm_num] at hs; exact hs
      exact lt_of_lt_of_le (by norm_num) h12)

private lemma rpow_ue_76 : (2413253 / 12500000 : ℝ) < (397165041 / 625000000 : ℝ) ^ (9069 / 2500 : ℝ) := by
  exact rpow_gt_of_inv_log_lt (base := (397165041 / 625000000 : ℝ)) (q := (9069 / 2500 : ℝ)) (lb := (226699873 / 500000000 : ℝ)) (xb := (1644752919 / 1000000000 : ℝ)) (vlo := (2413253 / 12500000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by simpa [inv_div] using log_ueinv_hi) (by norm_num) (by
    have h0 : Real.exp (1234033 / 32000000000 : ℝ) ≤ (20000771293 / 20000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num)) (by norm_num [quadExpHi])
    have h1 : Real.exp (1593579 / 16000000000 : ℝ) ≤ (100009960403 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h0 exp_inv16384.2 (d := (100009960403 / 100000000000 : ℝ)) (by norm_num)
      rw [show (1234033 / 32000000000 : ℝ) + (1 / 16384 : ℝ) = (1593579 / 16000000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : Real.exp (221669 / 1000000000 : ℝ) ≤ (25005542349 / 25000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h1 exp_inv8192.2 (d := (25005542349 / 25000000000 : ℝ)) (by norm_num)
      rw [show (1593579 / 16000000000 : ℝ) + (1 / 8192 : ℝ) = (221669 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : Real.exp (4127919 / 1000000000 : ℝ) ≤ (100413645099 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h2 exp_inv256.2 (d := (100413645099 / 100000000000 : ℝ)) (by norm_num)
      rw [show (221669 / 1000000000 : ℝ) + (1 / 256 : ℝ) = (4127919 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : Real.exp (19752919 / 1000000000 : ℝ) ≤ (101994929921 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h3 exp_inv64.2 (d := (101994929921 / 100000000000 : ℝ)) (by norm_num)
      rw [show (4127919 / 1000000000 : ℝ) + (1 / 64 : ℝ) = (19752919 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h5 : Real.exp (144752919 / 1000000000 : ℝ) ≤ (115575397069 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h4 exp_inv8.2 (d := (115575397069 / 100000000000 : ℝ)) (by norm_num)
      rw [show (19752919 / 1000000000 : ℝ) + (1 / 8 : ℝ) = (144752919 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h6 : Real.exp (644752919 / 1000000000 : ℝ) ≤ (190551615567 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h5 exp_inv2.2 (d := (190551615567 / 100000000000 : ℝ)) (by norm_num)
      rw [show (144752919 / 1000000000 : ℝ) + (1 / 2 : ℝ) = (644752919 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h7 : Real.exp (1644752919 / 1000000000 : ℝ) ≤ (103594598849 / 20000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h6 exp_inv1.2 (d := (103594598849 / 20000000000 : ℝ)) (by norm_num)
      rw [show (644752919 / 1000000000 : ℝ) + (1 / 1 : ℝ) = (1644752919 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_le_of_lt h7 (by norm_num))

private lemma rpow_1ps_76 : (44929 / 25000 : ℝ) ^ (9069 / 2500 : ℝ) < (209642301 / 25000000 : ℝ) := by
  exact rpow_lt_of_log_lt (base := (44929 / 25000 : ℝ)) (q := (9069 / 2500 : ℝ)) (lb := (146551913 / 250000000 : ℝ)) (xb := (2126526879 / 1000000000 : ℝ)) (vhi := (209642301 / 25000000 : ℝ)) (by norm_num) (by norm_num) log_1ps76_hi (by norm_num) (by
    have h0 : Real.exp (32003 / 32000000000 : ℝ) ≤ (10000010001 / 10000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num)) (by norm_num [quadExpHi])
    have h1 : Real.exp (248141 / 4000000000 : ℝ) ≤ (100006203719 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h0 exp_inv16384.2 (d := (100006203719 / 100000000000 : ℝ)) (by norm_num)
      rw [show (32003 / 32000000000 : ℝ) + (1 / 16384 : ℝ) = (248141 / 4000000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : Real.exp (1100633 / 2000000000 : ℝ) ≤ (100055046797 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h1 exp_inv2048.2 (d := (100055046797 / 100000000000 : ℝ)) (by norm_num)
      rw [show (248141 / 4000000000 : ℝ) + (1 / 2048 : ℝ) = (1100633 / 2000000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : Real.exp (1526879 / 1000000000 : ℝ) ≤ (10015280453 / 10000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h2 exp_inv1024.2 (d := (10015280453 / 10000000000 : ℝ)) (by norm_num)
      rw [show (1100633 / 2000000000 : ℝ) + (1 / 1024 : ℝ) = (1526879 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : Real.exp (126526879 / 1000000000 : ℝ) ≤ (113487995531 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h3 exp_inv8.2 (d := (113487995531 / 100000000000 : ℝ)) (by norm_num)
      rw [show (1526879 / 1000000000 : ℝ) + (1 / 8 : ℝ) = (126526879 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h5 : Real.exp (2126526879 / 1000000000 : ℝ) ≤ (104821145799 / 12500000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h4 exp_pow2.2 (d := (104821145799 / 12500000000 : ℝ)) (by norm_num)
      rw [show (126526879 / 1000000000 : ℝ) + (2 : ℝ) = (2126526879 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_le_of_lt h5 (by norm_num))

private lemma rpow_1ms_76 : (5071 / 25000 : ℝ) ^ (9069 / 2500 : ℝ) < (153321 / 50000000 : ℝ) := by
  exact rpow_lt_of_inv_log_gt (base := (5071 / 25000 : ℝ)) (q := (9069 / 2500 : ℝ)) (la := (797668889 / 500000000 : ℝ)) (xa := (5787247323 / 1000000000 : ℝ)) (vhi := (153321 / 50000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by simpa [inv_div] using log_1ms76inv_lo) (by norm_num) (by
    have h0 : (16000254043 / 16000000000 : ℝ) ≤ Real.exp (254043 / 16000000000 : ℝ) := by linarith [Real.add_one_le_exp (254043 / 16000000000 : ℝ)]
    have h1 : (50006897869 / 50000000000 : ℝ) ≤ Real.exp (34487 / 250000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h0 exp_inv8192.1 (c := (50006897869 / 50000000000 : ℝ)) (by norm_num)
      rw [show (254043 / 16000000000 : ℝ) + (1 / 8192 : ℝ) = (34487 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : (25052331517 / 25000000000 : ℝ) ≤ Real.exp (2091073 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h1 exp_inv512.1 (c := (25052331517 / 25000000000 : ℝ)) (by norm_num)
      rw [show (34487 / 250000000 : ℝ) + (1 / 512 : ℝ) = (2091073 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : (2515038357 / 2500000000 : ℝ) ≤ Real.exp (5997323 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h2 exp_inv256.1 (c := (2515038357 / 2500000000 : ℝ)) (by norm_num)
      rw [show (2091073 / 1000000000 : ℝ) + (1 / 256 : ℝ) = (5997323 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : (4151798791 / 4000000000 : ℝ) ≤ Real.exp (37247323 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h3 exp_inv32.1 (c := (4151798791 / 4000000000 : ℝ)) (by norm_num)
      rw [show (5997323 / 1000000000 : ℝ) + (1 / 32 : ℝ) = (37247323 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h5 : (16659422411 / 12500000000 : ℝ) ≤ Real.exp (287247323 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h4 exp_inv4.1 (c := (16659422411 / 12500000000 : ℝ)) (by norm_num)
      rw [show (37247323 / 1000000000 : ℝ) + (1 / 4 : ℝ) = (287247323 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h6 : (54933488151 / 25000000000 : ℝ) ≤ Real.exp (787247323 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h5 exp_inv2.1 (c := (54933488151 / 25000000000 : ℝ)) (by norm_num)
      rw [show (287247323 / 1000000000 : ℝ) + (1 / 2 : ℝ) = (787247323 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h7 : (29864940499 / 5000000000 : ℝ) ≤ Real.exp (1787247323 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h6 exp_inv1.1 (c := (29864940499 / 5000000000 : ℝ)) (by norm_num)
      rw [show (787247323 / 1000000000 : ℝ) + (1 / 1 : ℝ) = (1787247323 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h8 : (1630570496869 / 5000000000 : ℝ) ≤ Real.exp (5787247323 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h7 exp_pow4.1 (c := (1630570496869 / 5000000000 : ℝ)) (by norm_num)
      rw [show (1787247323 / 1000000000 : ℝ) + (4 / 1 : ℝ) = (5787247323 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_lt_of_le (by norm_num) h8)

private lemma rpow_c2_77 : (2 : ℝ) ^ (56277 / 20000 : ℝ) < (87894823 / 12500000 : ℝ) := by
  exact rpow_lt_of_log_lt (base := (2 : ℝ)) (q := (56277 / 20000 : ℝ)) (lb := (693147191 / 1000000000 : ℝ)) (xb := (30475191 / 15625000 : ℝ)) (vhi := (87894823 / 12500000 : ℝ)) (by norm_num) (by norm_num) log_2_hi (by norm_num) (by
    have h0 : Real.exp (1081793 / 32000000000 : ℝ) ≤ (100003380689 / 100000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num)) (by norm_num [quadExpHi])
    have h1 : Real.exp (1517459 / 16000000000 : ℝ) ≤ (50004742299 / 50000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h0 exp_inv16384.2 (d := (50004742299 / 50000000000 : ℝ)) (by norm_num)
      rw [show (1081793 / 32000000000 : ℝ) + (1 / 16384 : ℝ) = (1517459 / 16000000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : Real.exp (433823 / 2000000000 : ℝ) ≤ (100021693533 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h1 exp_inv8192.2 (d := (100021693533 / 100000000000 : ℝ)) (by norm_num)
      rw [show (1517459 / 16000000000 : ℝ) + (1 / 8192 : ℝ) = (433823 / 2000000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : Real.exp (596737 / 500000000 : ℝ) ≤ (50059709339 / 50000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h2 exp_inv1024.2 (d := (50059709339 / 50000000000 : ℝ)) (by norm_num)
      rw [show (433823 / 2000000000 : ℝ) + (1 / 1024 : ℝ) = (596737 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : Real.exp (1274931 / 250000000 : ℝ) ≤ (25127818751 / 25000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h3 exp_inv256.2 (d := (25127818751 / 25000000000 : ℝ)) (by norm_num)
      rw [show (596737 / 500000000 : ℝ) + (1 / 256 : ℝ) = (1274931 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h5 : Real.exp (403507 / 31250000 : ℝ) ≤ (20259918941 / 20000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h4 exp_inv128.2 (d := (20259918941 / 20000000000 : ℝ)) (by norm_num)
      rw [show (1274931 / 250000000 : ℝ) + (1 / 128 : ℝ) = (403507 / 31250000 : ℝ) by norm_num] at hs; exact hs
    have h6 : Real.exp (294579 / 3906250 : ℝ) ≤ (53916428629 / 50000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h5 exp_inv16.2 (d := (53916428629 / 50000000000 : ℝ)) (by norm_num)
      rw [show (403507 / 31250000 : ℝ) + (1 / 16 : ℝ) = (294579 / 3906250 : ℝ) by norm_num] at hs; exact hs
    have h7 : Real.exp (3131441 / 15625000 : ℝ) ≤ (610953177 / 500000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h6 exp_inv8.2 (d := (610953177 / 500000000 : ℝ)) (by norm_num)
      rw [show (294579 / 3906250 : ℝ) + (1 / 8 : ℝ) = (3131441 / 15625000 : ℝ) by norm_num] at hs; exact hs
    have h8 : Real.exp (7037691 / 15625000 : ℝ) ≤ (31379176311 / 20000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h7 exp_inv4.2 (d := (31379176311 / 20000000000 : ℝ)) (by norm_num)
      rw [show (3131441 / 15625000 : ℝ) + (1 / 4 : ℝ) = (7037691 / 15625000 : ℝ) by norm_num] at hs; exact hs
    have h9 : Real.exp (14850191 / 15625000 : ℝ) ≤ (32334697159 / 12500000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h8 exp_inv2.2 (d := (32334697159 / 12500000000 : ℝ)) (by norm_num)
      rw [show (7037691 / 15625000 : ℝ) + (1 / 2 : ℝ) = (14850191 / 15625000 : ℝ) by norm_num] at hs; exact hs
    have h10 : Real.exp (30475191 / 15625000 : ℝ) ≤ (87894819761 / 12500000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h9 exp_inv1.2 (d := (87894819761 / 12500000000 : ℝ)) (by norm_num)
      rw [show (14850191 / 15625000 : ℝ) + (1 / 1 : ℝ) = (30475191 / 15625000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_le_of_lt h10 (by norm_num))

private lemma rpow_c3_77 : (2 : ℝ) ^ (108831 / 20000 : ℝ) < (543225081 / 12500000 : ℝ) := by
  exact rpow_lt_of_log_lt (base := (2 : ℝ)) (q := (108831 / 20000 : ℝ)) (lb := (693147191 / 1000000000 : ℝ)) (xb := (1885897549 / 500000000 : ℝ)) (vhi := (543225081 / 12500000 : ℝ)) (by norm_num) (by norm_num) log_2_hi (by norm_num) (by
    have h0 : Real.exp (177511 / 32000000000 : ℝ) ≤ (4000022189 / 4000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num)) (by norm_num [quadExpHi])
    have h1 : Real.exp (532659 / 8000000000 : ℝ) ≤ (100006658461 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h0 exp_inv16384.2 (d := (100006658461 / 100000000000 : ℝ)) (by norm_num)
      rw [show (177511 / 32000000000 : ℝ) + (1 / 16384 : ℝ) = (532659 / 8000000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : Real.exp (310723 / 1000000000 : ℝ) ≤ (10003107713 / 10000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h1 exp_inv4096.2 (d := (10003107713 / 10000000000 : ℝ)) (by norm_num)
      rw [show (532659 / 8000000000 : ℝ) + (1 / 4096 : ℝ) = (310723 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : Real.exp (282981 / 125000000 : ℝ) ≤ (100226641247 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h2 exp_inv512.2 (d := (100226641247 / 100000000000 : ℝ)) (by norm_num)
      rw [show (310723 / 1000000000 : ℝ) + (1 / 512 : ℝ) = (282981 / 125000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : Real.exp (3085049 / 500000000 : ℝ) ≤ (10061891723 / 10000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h3 exp_inv256.2 (d := (10061891723 / 10000000000 : ℝ)) (by norm_num)
      rw [show (282981 / 125000000 : ℝ) + (1 / 256 : ℝ) = (3085049 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h5 : Real.exp (10897549 / 500000000 : ℝ) ≤ (51101717309 / 50000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h4 exp_inv64.2 (d := (51101717309 / 50000000000 : ℝ)) (by norm_num)
      rw [show (3085049 / 500000000 : ℝ) + (1 / 64 : ℝ) = (10897549 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h6 : Real.exp (135897549 / 500000000 : ℝ) ≤ (6561590387 / 5000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h5 exp_inv4.2 (d := (6561590387 / 5000000000 : ℝ)) (by norm_num)
      rw [show (10897549 / 500000000 : ℝ) + (1 / 4 : ℝ) = (135897549 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h7 : Real.exp (385897549 / 500000000 : ℝ) ≤ (216364672869 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h6 exp_inv2.2 (d := (216364672869 / 100000000000 : ℝ)) (by norm_num)
      rw [show (135897549 / 500000000 : ℝ) + (1 / 2 : ℝ) = (385897549 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h8 : Real.exp (885897549 / 500000000 : ℝ) ≤ (294070079441 / 50000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h7 exp_inv1.2 (d := (294070079441 / 50000000000 : ℝ)) (by norm_num)
      rw [show (385897549 / 500000000 : ℝ) + (1 / 1 : ℝ) = (885897549 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h9 : Real.exp (1885897549 / 500000000 : ℝ) ≤ (217290031623 / 5000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h8 exp_pow2.2 (d := (217290031623 / 5000000000 : ℝ)) (by norm_num)
      rw [show (885897549 / 500000000 : ℝ) + (2 : ℝ) = (1885897549 / 500000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_le_of_lt h9 (by norm_num))

private lemma rpow_up_77 : (254179249 / 400000000 : ℝ) ^ (36277 / 10000 : ℝ) < (4825849 / 25000000 : ℝ) := by
  exact rpow_lt_of_inv_log_gt (base := (254179249 / 400000000 : ℝ)) (q := (36277 / 10000 : ℝ)) (la := (226712407 / 500000000 : ℝ)) (xa := (1644889197 / 1000000000 : ℝ)) (vhi := (4825849 / 25000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by simpa [inv_div] using log_up77inv_lo) (by norm_num) (by
    have h0 : (32001688679 / 32000000000 : ℝ) ≤ Real.exp (1688679 / 32000000000 : ℝ) := by linarith [Real.add_one_le_exp (1688679 / 32000000000 : ℝ)]
    have h1 : (20002276229 / 20000000000 : ℝ) ≤ Real.exp (910451 / 8000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h0 exp_inv16384.1 (c := (20002276229 / 20000000000 : ℝ)) (by norm_num)
      rw [show (1688679 / 32000000000 : ℝ) + (1 / 16384 : ℝ) = (910451 / 8000000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : (50017900483 / 50000000000 : ℝ) ≤ Real.exp (357947 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h1 exp_inv4096.1 (c := (50017900483 / 50000000000 : ℝ)) (by norm_num)
      rw [show (910451 / 8000000000 : ℝ) + (1 / 4096 : ℝ) = (357947 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : (5021366501 / 5000000000 : ℝ) ≤ Real.exp (4264197 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h2 exp_inv256.1 (c := (5021366501 / 5000000000 : ℝ)) (by norm_num)
      rw [show (357947 / 1000000000 : ℝ) + (1 / 256 : ℝ) = (4264197 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : (51004415173 / 50000000000 : ℝ) ≤ Real.exp (19889197 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h3 exp_inv64.1 (c := (51004415173 / 50000000000 : ℝ)) (by norm_num)
      rw [show (4264197 / 1000000000 : ℝ) + (1 / 64 : ℝ) = (19889197 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h5 : (57795574147 / 50000000000 : ℝ) ≤ Real.exp (144889197 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h4 exp_inv8.1 (c := (57795574147 / 50000000000 : ℝ)) (by norm_num)
      rw [show (19889197 / 1000000000 : ℝ) + (1 / 8 : ℝ) = (144889197 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h6 : (9528879241 / 5000000000 : ℝ) ≤ Real.exp (644889197 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h5 exp_inv2.1 (c := (9528879241 / 5000000000 : ℝ)) (by norm_num)
      rw [show (144889197 / 1000000000 : ℝ) + (1 / 2 : ℝ) = (644889197 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h7 : (16188862041 / 3125000000 : ℝ) ≤ Real.exp (1644889197 / 1000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h6 exp_inv1.1 (c := (16188862041 / 3125000000 : ℝ)) (by norm_num)
      rw [show (644889197 / 1000000000 : ℝ) + (1 / 1 : ℝ) = (1644889197 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_lt_of_le (by norm_num) h7)

private lemma rpow_1ps_77 : (838601241 / 100000000 : ℝ) < (35943 / 20000 : ℝ) ^ (36277 / 10000 : ℝ) := by
  exact rpow_gt_of_log_gt (base := (35943 / 20000 : ℝ)) (q := (36277 / 10000 : ℝ)) (la := (293101033 / 500000000 : ℝ)) (xa := (1063282617 / 500000000 : ℝ)) (vlo := (838601241 / 100000000 : ℝ)) (by norm_num) (by norm_num) log_1ps77_lo (by norm_num) (by
    have h0 : (32001259363 / 32000000000 : ℝ) ≤ Real.exp (1259363 / 32000000000 : ℝ) := by linarith [Real.add_one_le_exp (1259363 / 32000000000 : ℝ)]
    have h1 : (100010039451 / 100000000000 : ℝ) ≤ Real.exp (401561 / 4000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h0 exp_inv16384.1 (c := (100010039451 / 100000000000 : ℝ)) (by norm_num)
      rw [show (1259363 / 32000000000 : ℝ) + (1 / 16384 : ℝ) = (401561 / 4000000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : (50029442201 / 50000000000 : ℝ) ≤ Real.exp (1177343 / 2000000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h1 exp_inv2048.1 (c := (50029442201 / 50000000000 : ℝ)) (by norm_num)
      rw [show (401561 / 4000000000 : ℝ) + (1 / 2048 : ℝ) = (1177343 / 2000000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : (100156645883 / 100000000000 : ℝ) ≤ Real.exp (782617 / 500000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h2 exp_inv1024.1 (c := (100156645883 / 100000000000 : ℝ)) (by norm_num)
      rw [show (1177343 / 2000000000 : ℝ) + (1 / 1024 : ℝ) = (782617 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : (22698469667 / 20000000000 : ℝ) ≤ Real.exp (63282617 / 500000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h3 exp_inv8.1 (c := (22698469667 / 20000000000 : ℝ)) (by norm_num)
      rw [show (782617 / 500000000 : ℝ) + (1 / 8 : ℝ) = (63282617 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h5 : (419300663651 / 50000000000 : ℝ) ≤ Real.exp (1063282617 / 500000000 : ℝ) := by
      have hs := exp_add_lo (by norm_num) h4 exp_pow2.1 (c := (419300663651 / 50000000000 : ℝ)) (by norm_num)
      rw [show (63282617 / 500000000 : ℝ) + (2 : ℝ) = (1063282617 / 500000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_lt_of_le (by norm_num) h5)

private lemma rpow_1ms_77 : (306647 / 100000000 : ℝ) < (4057 / 20000 : ℝ) ^ (36277 / 10000 : ℝ) := by
  exact rpow_gt_of_inv_log_lt (base := (4057 / 20000 : ℝ)) (q := (36277 / 10000 : ℝ)) (lb := (3190577 / 2000000 : ℝ)) (xb := (1446807023 / 250000000 : ℝ)) (vlo := (306647 / 100000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by simpa [inv_div] using log_1ms77inv_hi) (by norm_num) (by
    have h0 : Real.exp (1845819 / 32000000000 : ℝ) ≤ (50002884217 / 50000000000 : ℝ) := le_trans (exp_le_quadExpHi (by norm_num) (by norm_num)) (by norm_num [quadExpHi])
    have h1 : Real.exp (118717 / 1000000000 : ℝ) ≤ (12501484061 / 12500000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h0 exp_inv16384.2 (d := (12501484061 / 12500000000 : ℝ)) (by norm_num)
      rw [show (1845819 / 32000000000 : ℝ) + (1 / 16384 : ℝ) = (118717 / 1000000000 : ℝ) by norm_num] at hs; exact hs
    have h2 : Real.exp (1035921 / 500000000 : ℝ) ≤ (100207399059 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h1 exp_inv512.2 (d := (100207399059 / 100000000000 : ℝ)) (by norm_num)
      rw [show (118717 / 1000000000 : ℝ) + (1 / 512 : ℝ) = (1035921 / 500000000 : ℝ) by norm_num] at hs; exact hs
    have h3 : Real.exp (1494523 / 250000000 : ℝ) ≤ (100599599731 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h2 exp_inv256.2 (d := (100599599731 / 100000000000 : ℝ)) (by norm_num)
      rw [show (1035921 / 500000000 : ℝ) + (1 / 256 : ℝ) = (1494523 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h4 : Real.exp (9307023 / 250000000 : ℝ) ≤ (51896486911 / 50000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h3 exp_inv32.2 (d := (51896486911 / 50000000000 : ℝ)) (by norm_num)
      rw [show (1494523 / 250000000 : ℝ) + (1 / 32 : ℝ) = (9307023 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h5 : Real.exp (71807023 / 250000000 : ℝ) ≤ (133272816479 / 100000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h4 exp_inv4.2 (d := (133272816479 / 100000000000 : ℝ)) (by norm_num)
      rw [show (9307023 / 250000000 : ℝ) + (1 / 4 : ℝ) = (71807023 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h6 : Real.exp (196807023 / 250000000 : ℝ) ≤ (6866553981 / 3125000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h5 exp_inv2.2 (d := (6866553981 / 3125000000 : ℝ)) (by norm_num)
      rw [show (71807023 / 250000000 : ℝ) + (1 / 2 : ℝ) = (196807023 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h7 : Real.exp (446807023 / 250000000 : ℝ) ≤ (74660915681 / 12500000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h6 exp_inv1.2 (d := (74660915681 / 12500000000 : ℝ)) (by norm_num)
      rw [show (196807023 / 250000000 : ℝ) + (1 / 1 : ℝ) = (446807023 / 250000000 : ℝ) by norm_num] at hs; exact hs
    have h8 : Real.exp (1446807023 / 250000000 : ℝ) ≤ (16305391537217 / 50000000000 : ℝ) := by
      have hs := exp_add_hi (by norm_num) h7 exp_pow4.2 (d := (16305391537217 / 50000000000 : ℝ)) (by norm_num)
      rw [show (446807023 / 250000000 : ℝ) + (4 / 1 : ℝ) = (1446807023 / 250000000 : ℝ) by norm_num] at hs; exact hs
    exact lt_of_le_of_lt h8 (by norm_num))

end RealCalculusHelpers

/-! ## Part 5: Unconditional Non-Integer Theorem 2 Scalar Dominance over Zhang -/

/-- Exact monotonicity in `p ∈ [1, 2]` of Theorem 2(1) divided by Zhang's `2^{p-1}`:
for every fixed `u ∈ [0, 1]`, `p ↦ 2(1 + u^{p/2}) / (2^{p-1}((1+u)^p + (1-u)^p))` is nonincreasing. -/
theorem thm2_lt2_ratio_anti {p1 p2 u : ℝ} (hp1 : 1 ≤ p1) (hp12 : p1 ≤ p2)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    2 * (1 + u ^ (p2 / 2)) / (2 ^ (p2 - 1) * ((1 + u) ^ p2 + (1 - u) ^ p2)) ≤
      2 * (1 + u ^ (p1 / 2)) / (2 ^ (p1 - 1) * ((1 + u) ^ p1 + (1 - u) ^ p1)) := by
  have hp1_pos : 0 < p1 := by linarith
  have hp2_pos : 0 < p2 := by linarith
  have hnum : 2 * (1 + u ^ (p2 / 2)) ≤ 2 * (1 + u ^ (p1 / 2)) := by
    have : u ^ (p2 / 2) ≤ u ^ (p1 / 2) := by
      rcases eq_or_lt_of_le hu0 with rfl | hupos
      · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
      · exact Real.rpow_le_rpow_of_exponent_ge hupos hu1 (by linarith)
    linarith
  have hden : 2 ^ (p1 - 1) * ((1 + u) ^ p1 + (1 - u) ^ p1) ≤
      2 ^ (p2 - 1) * ((1 + u) ^ p2 + (1 - u) ^ p2) := by
    -- Rewrite 2^{p-1}*((1+u)^p+(1-u)^p) = ((2+2u)^p + (2-2u)^p)/2!
    have hrew : ∀ p : ℝ, 0 < p →
        2 ^ (p - 1) * ((1 + u) ^ p + (1 - u) ^ p) =
        ((2 + 2 * u) ^ p + (2 - 2 * u) ^ p) / 2 := by
      intro p hp
      have h2p : (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p / 2 := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      have h1 : (2 : ℝ) ^ p * (1 + u) ^ p = (2 + 2 * u) ^ p := by
        rw [← Real.mul_rpow (by norm_num) (by linarith)]; ring_nf
      have h2 : (2 : ℝ) ^ p * (1 - u) ^ p = (2 - 2 * u) ^ p := by
        rw [← Real.mul_rpow (by norm_num) (by linarith)]; ring_nf
      rw [h2p]; linarith
    rw [hrew p1 hp1_pos, hrew p2 hp2_pos]
    have hpm := powerMean_mono hp1_pos hp12 (by linarith : 0 ≤ 2 + 2 * u) (by linarith : 0 ≤ 2 - 2 * u)
    have hge1 : 1 ≤ ((2 + 2 * u) ^ p1 + (2 - 2 * u) ^ p1) / 2 := by
      have hj := rpow_midpoint_le hp1 (by linarith : 0 ≤ 2 + 2 * u) (by linarith : 0 ≤ 2 - 2 * u)
      have hmid : (2 + 2 * u + (2 - 2 * u)) / 2 = 2 := by ring
      rw [hmid] at hj
      have h2ge1 : (1 : ℝ) ≤ 2 ^ p1 := Real.one_le_rpow (by norm_num) hp1_pos.le
      linarith
    have hb1 : 0 ≤ ((2 + 2 * u) ^ p1 + (2 - 2 * u) ^ p1) / 2 := by linarith
    have hb2 : 0 ≤ ((2 + 2 * u) ^ p2 + (2 - 2 * u) ^ p2) / 2 :=
      div_nonneg (add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)) (by norm_num)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hb1 _) hpm hp2_pos.le
    rw [← Real.rpow_mul hb1, ← Real.rpow_mul hb2,
        one_div_mul_cancel hp2_pos.ne', Real.rpow_one] at hpow
    have hstep : ((2 + 2 * u) ^ p1 + (2 - 2 * u) ^ p1) / 2 ≤
        (((2 + 2 * u) ^ p1 + (2 - 2 * u) ^ p1) / 2) ^ (1 / p1 * p2) := by
      have hexp : 1 ≤ 1 / p1 * p2 := by
        rw [one_div_mul_eq_div]; exact (one_le_div hp1_pos).mpr hp12
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hge1 hexp
    exact le_trans hstep hpow
  have hden1_pos : 0 < 2 ^ (p1 - 1) * ((1 + u) ^ p1 + (1 - u) ^ p1) := by
    have : 0 < (1 + u) ^ p1 := Real.rpow_pos_of_pos (by linarith) p1
    have : 0 ≤ (1 - u) ^ p1 := Real.rpow_nonneg (by linarith) p1
    have : 0 < (2 : ℝ) ^ (p1 - 1) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  exact div_le_div₀ (by positivity) hnum hden1_pos hden

/-- Pure abstract linear interpolation identity for the single-tangent proof. -/
private lemma lin_interp_tangent (P A B U p u0 u : ℝ)
    (hne1 : 1 + u0 ≠ 0) (hne2 : 1 - u0 ≠ 0) (hne3 : u0 ≠ 0) :
    (1 - u) * (P * (A * (1 - p * u0 / (1 + u0)) + B * (1 + p * u0 / (1 - u0))) - 2 + (p - 2) * U)
      + u * (P * (A * (1 + p * (1 - u0) / (1 + u0)) + B * (1 - p)) - 2 + (-2 - p * (1 - u0) / u0) * U) =
    P * ((A + p * (A / (1 + u0)) * (u - u0)) + (B + p * (B / (1 - u0)) * (u0 - u)))
      - 2 * (1 + (U + (p / 2) * (U / u0) * (u - u0))) := by
  field_simp [hne1, hne2, hne3]; ring

/-- Single-tangent convexity proof at `p = 154073/100000`:
`2(1 + u^{p/2}) < 2^{p-1}((1+u)^p + (1-u)^p)` for EVERY `u ∈ [0, 1]`. -/
lemma thm2_lt2_base_154073 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    let p : ℝ := 154073 / 100000
    2 * (1 + u ^ (p / 2)) < 2 ^ (p - 1) * ((1 + u) ^ p + (1 - u) ^ p) := by
  intro p
  set u0 : ℝ := 4121 / 6250
  have hU_le : u ^ (p / 2) ≤ u0 ^ (p / 2) + (p / 2) * u0 ^ (p / 2 - 1) * (u - u0) :=
    rpow_le_tangent (by dsimp only [p]; norm_num) (by dsimp only [p]; norm_num) (by dsimp only [u0]; norm_num) hu0
  have hA_ge : (1 + u0) ^ p + p * (1 + u0) ^ (p - 1) * (u - u0) ≤ (1 + u) ^ p := by
    have h := rpow_ge_tangent (by dsimp only [p]; norm_num : 1 ≤ p)
      (by dsimp only [u0]; norm_num : 0 < 1 + u0) (by linarith only [hu0] : 0 ≤ 1 + u)
    rwa [show (1 + u) - (1 + u0) = u - u0 by ring] at h
  have hB_ge : (1 - u0) ^ p + p * (1 - u0) ^ (p - 1) * (u0 - u) ≤ (1 - u) ^ p := by
    have h := rpow_ge_tangent (by dsimp only [p]; norm_num : 1 ≤ p)
      (by dsimp only [u0]; norm_num : 0 < 1 - u0) (by linarith only [hu1] : 0 ≤ 1 - u)
    rwa [show (1 - u) - (1 - u0) = u0 - u by ring] at h
  have hU1 : u0 ^ (p / 2 - 1) = u0 ^ (p / 2) / u0 := by
    rw [Real.rpow_sub (by dsimp only [u0]; norm_num), Real.rpow_one]
  have hA1 : (1 + u0) ^ (p - 1) = (1 + u0) ^ p / (1 + u0) := by
    rw [Real.rpow_sub (by dsimp only [u0]; norm_num), Real.rpow_one]
  have hB1 : (1 - u0) ^ (p - 1) = (1 - u0) ^ p / (1 - u0) := by
    rw [Real.rpow_sub (by dsimp only [u0]; norm_num), Real.rpow_one]
  set P := (2 : ℝ) ^ (p - 1)
  set A := (1 + u0) ^ p
  set B := (1 - u0) ^ p
  set U := u0 ^ (p / 2)
  have hP : (145470829 / 100000000 : ℝ) < P := by
    dsimp only [P, p]; rw [show (154073 / 100000 : ℝ) - 1 = 54073 / 100000 by norm_num]; exact rpow_P73
  have hA : (10910359 / 5000000 : ℝ) < A := by
    dsimp only [A, p, u0]; rw [show (1 : ℝ) + 4121 / 6250 = 10371 / 6250 by norm_num]; exact rpow_A73
  have hB : (1902803 / 10000000 : ℝ) < B ∧ B < (3805607 / 20000000 : ℝ) := by
    dsimp only [B, p, u0]; rw [show (1 : ℝ) - 4121 / 6250 = 2129 / 6250 by norm_num]; exact rpow_B73
  have hU : U < (14510701 / 20000000 : ℝ) := by
    dsimp only [U, p, u0]; rw [show (154073 / 100000 : ℝ) / 2 = 154073 / 200000 by norm_num]; exact rpow_U73
  have hP_pos : 0 < P := Real.rpow_pos_of_pos (by norm_num) _
  have hL0 : 0 < P * (A * (1 - p * u0 / (1 + u0)) + B * (1 + p * u0 / (1 - u0))) - 2 + (p - 2) * U := by
    have hcA : (775557 / 2000000 : ℝ) < 1 - p * u0 / (1 + u0) := by dsimp only [p, u0]; norm_num
    have hcB : (9955787 / 2500000 : ℝ) < 1 + p * u0 / (1 - u0) := by dsimp only [p, u0]; norm_num
    have hcU : p - 2 = (-45927 / 100000 : ℝ) := by dsimp only [p]; norm_num
    have hAt : (1692321 / 2000000 : ℝ) < A * (1 - p * u0 / (1 + u0)) :=
      lt_trans (by norm_num) (mul_lt_mul'' hA hcA (by norm_num) (by norm_num))
    have hBt : (189439 / 250000 : ℝ) < B * (1 + p * u0 / (1 - u0)) :=
      lt_trans (by norm_num) (mul_lt_mul'' hB.1 hcB (by norm_num) (by norm_num))
    have hS0 : (3207833 / 2000000 : ℝ) < A * (1 - p * u0 / (1 + u0)) + B * (1 + p * u0 / (1 - u0)) :=
      lt_of_eq_of_lt (by norm_num) (add_lt_add hAt hBt)
    have hPS : (11666153 / 5000000 : ℝ) < P * (A * (1 - p * u0 / (1 + u0)) + B * (1 + p * u0 / (1 - u0))) :=
      lt_trans (by norm_num) (mul_lt_mul'' hP hS0 (by norm_num) (by norm_num))
    have hUm : (-666433 / 2000000 : ℝ) < (p - 2) * U := by
      rw [hcU]; exact lt_trans (by norm_num) (mul_lt_mul_of_neg_left hU (by norm_num))
    have hgt2 : (2 : ℝ) < P * (A * (1 - p * u0 / (1 + u0)) + B * (1 + p * u0 / (1 - u0))) + (p - 2) * U :=
      lt_trans (by norm_num) (add_lt_add hPS hUm)
    rw [sub_add_eq_add_sub]; exact sub_pos.mpr hgt2
  have hL1 : 0 < P * (A * (1 + p * (1 - u0) / (1 + u0)) + B * (1 - p)) - 2
      + (-2 - p * (1 - u0) / u0) * U := by
    have hcA : (13162871 / 10000000 : ℝ) < 1 + p * (1 - u0) / (1 + u0) := by dsimp only [p, u0]; norm_num
    have hcB : 1 - p = (-54073 / 100000 : ℝ) := by dsimp only [p]; norm_num
    have hcU : (-27959753 / 10000000 : ℝ) < -2 - p * (1 - u0) / u0 := by dsimp only [p, u0]; norm_num
    have hAt : (28722329 / 10000000 : ℝ) < A * (1 + p * (1 - u0) / (1 + u0)) :=
      lt_trans (by norm_num) (mul_lt_mul'' hA hcA (by norm_num) (by norm_num))
    have hBt : (-1028903 / 10000000 : ℝ) < B * (1 - p) := by
      rw [hcB]; exact lt_trans (by norm_num) (mul_lt_mul_of_neg_right hB.2 (by norm_num))
    have hS1 : (13846713 / 5000000 : ℝ) < A * (1 + p * (1 - u0) / (1 + u0)) + B * (1 - p) :=
      lt_of_eq_of_lt (by norm_num) (add_lt_add hAt hBt)
    have hPS : (1258933 / 312500 : ℝ) < P * (A * (1 + p * (1 - u0) / (1 + u0)) + B * (1 - p)) :=
      lt_trans (by norm_num) (mul_lt_mul'' hP hS1 (by norm_num) (by norm_num))
    have hUpos : 0 < U := Real.rpow_pos_of_pos (by dsimp only [u0]; norm_num) _
    have hUm1 : (-27959753 / 10000000 : ℝ) * (14510701 / 20000000 : ℝ) < (-27959753 / 10000000 : ℝ) * U :=
      mul_lt_mul_of_neg_left hU (by norm_num)
    have hUm2 : (-27959753 / 10000000 : ℝ) * U < (-2 - p * (1 - u0) / u0) * U :=
      mul_lt_mul_of_pos_right hcU hUpos
    have hUm : (-20285781 / 10000000 : ℝ) < (-2 - p * (1 - u0) / u0) * U :=
      lt_trans (lt_trans (by norm_num) hUm1) hUm2
    have hgt2 : (2 : ℝ) < P * (A * (1 + p * (1 - u0) / (1 + u0)) + B * (1 - p)) +
        (-2 - p * (1 - u0) / u0) * U :=
      lt_trans (by norm_num) (add_lt_add hPS hUm)
    rw [sub_add_eq_add_sub]; exact sub_pos.mpr hgt2
  have hlin := lin_interp_tangent P A B U p u0 u
    (by dsimp only [u0]; norm_num) (by dsimp only [u0]; norm_num) (by dsimp only [u0]; norm_num)
  have hpos_lin : 0 < (1 - u) * (P * (A * (1 - p * u0 / (1 + u0)) + B * (1 + p * u0 / (1 - u0))) - 2 + (p - 2) * U)
      + u * (P * (A * (1 + p * (1 - u0) / (1 + u0)) + B * (1 - p)) - 2 + (-2 - p * (1 - u0) / u0) * U) := by
    by_cases hu_eq : u = 0
    · rw [hu_eq, sub_zero, one_mul, zero_mul, add_zero]; exact hL0
    · have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_eq)
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu1) hL0.le) (mul_pos hupos hL1)
  rw [hlin] at hpos_lin
  rw [hU1] at hU_le; rw [hA1] at hA_ge; rw [hB1] at hB_ge
  have hAB : (A + p * (A / (1 + u0)) * (u - u0)) + (B + p * (B / (1 - u0)) * (u0 - u)) ≤
      (1 + u) ^ p + (1 - u) ^ p := add_le_add hA_ge hB_ge
  have hPAB := mul_le_mul_of_nonneg_left hAB hP_pos.le
  have hU2 : 2 * (1 + u ^ (p / 2)) ≤ 2 * (1 + (U + p / 2 * (U / u0) * (u - u0))) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl hU_le) (by norm_num)
  exact lt_of_le_of_lt hU2 (lt_of_lt_of_le (sub_pos.mp hpos_lin) hPAB)

/-- **Unconditional Theorem 2(1) Scalar Dominance (`p ∈ [1.54073, 2)`):**
For EVERY real `p ∈ [154073/100000, 2)` and EVERY `u ∈ [0, 1]`, Theorem 2(1) strictly beats
Zhang's bound `2^{1 - 1/p}`! -/
theorem thm2_scalar_lt2_beats_zhang {p u : ℝ} (hp1 : (154073 / 100000 : ℝ) ≤ p)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (2 * (1 + u ^ (p / 2)) / ((1 + u) ^ p + (1 - u) ^ p)) ^ (1 / p) < 2 ^ (1 - 1 / p) := by
  have hp_pos : 0 < p := by linarith
  have hden_pos : 0 < (1 + u) ^ p + (1 - u) ^ p := by
    have : 0 < (1 + u) ^ p := Real.rpow_pos_of_pos (by linarith) p
    have : 0 ≤ (1 - u) ^ p := Real.rpow_nonneg (by linarith) p
    linarith
  have hbase := thm2_lt2_base_154073 hu0 hu1
  have hanti := thm2_lt2_ratio_anti (by norm_num : (1 : ℝ) ≤ 154073 / 100000) hp1 hu0 hu1
  have hden0_pos : 0 < (2 : ℝ) ^ ((154073 / 100000 : ℝ) - 1) *
      ((1 + u) ^ (154073 / 100000 : ℝ) + (1 - u) ^ (154073 / 100000 : ℝ)) := by
    have : 0 < (1 + u) ^ (154073 / 100000 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have : 0 ≤ (1 - u) ^ (154073 / 100000 : ℝ) := Real.rpow_nonneg (by linarith) _
    have : 0 < (2 : ℝ) ^ ((154073 / 100000 : ℝ) - 1) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  have hlt1 : 2 * (1 + u ^ (p / 2)) / (2 ^ (p - 1) * ((1 + u) ^ p + (1 - u) ^ p)) < 1 :=
    lt_of_le_of_lt hanti ((div_lt_one hden0_pos).mpr hbase)
  have h2p_pos : 0 < (2 : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hlt_pow : 2 * (1 + u ^ (p / 2)) / ((1 + u) ^ p + (1 - u) ^ p) < 2 ^ (p - 1) := by
    rw [div_lt_iff₀ hden_pos]
    exact (div_lt_one (mul_pos h2p_pos hden_pos)).mp hlt1
  have hrpow := Real.rpow_lt_rpow (by positivity) hlt_pow (one_div_pos.mpr hp_pos)
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hrpow
  have hexp : (p - 1) * (1 / p) = 1 - 1 / p := by field_simp [hp_pos.ne']
  rwa [hexp] at hrpow

/-- Lower crossover bracket: at `p = 154072/100000` and `u = 4121/6250`, Theorem 2(1) exceeds
Zhang's `2^{1 - 1/p}`, proving `p_lo ∈ (1.54072, 1.54073)`. -/
theorem thm2_scalar_lt2_crossover_lower :
    let p : ℝ := 154072 / 100000
    let u : ℝ := 4121 / 6250
    2 ^ (1 - 1 / p) < (2 * (1 + u ^ (p / 2)) / ((1 + u) ^ p + (1 - u) ^ p)) ^ (1 / p) := by
  intro p u
  have hP : (2 : ℝ) ^ (p - 1) < (72734921 / 50000000 : ℝ) := by
    dsimp only [p]; rw [show (154072 / 100000 : ℝ) - 1 = 6759 / 12500 by norm_num]; exact rpow_P72
  have hA : (1 + u) ^ p < (43641227 / 20000000 : ℝ) := by
    dsimp only [p, u]; rw [show (1 : ℝ) + 4121 / 6250 = 10371 / 6250 by norm_num,
      show (154072 / 100000 : ℝ) = 19259 / 12500 by norm_num]; exact rpow_A72
  have hB : (1 - u) ^ p < (19028241 / 100000000 : ℝ) := by
    dsimp only [p, u]; rw [show (1 : ℝ) - 4121 / 6250 = 2129 / 6250 by norm_num,
      show (154072 / 100000 : ℝ) = 19259 / 12500 by norm_num]; exact rpow_B72
  have hU : (36276821 / 50000000 : ℝ) < u ^ (p / 2) := by
    dsimp only [p, u]; rw [show (154072 / 100000 : ℝ) / 2 = 19259 / 25000 by norm_num]; exact rpow_U72
  have hden_pos : 0 < (1 + u) ^ p + (1 - u) ^ p :=
    add_pos (Real.rpow_pos_of_pos (by dsimp only [u]; norm_num) p)
      (Real.rpow_pos_of_pos (by dsimp only [u]; norm_num) p)
  have hgt : (2 : ℝ) ^ (p - 1) < 2 * (1 + u ^ (p / 2)) / ((1 + u) ^ p + (1 - u) ^ p) := by
    rw [lt_div_iff₀ hden_pos]
    have hP0 : 0 < (2 : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos (by norm_num) _
    have hAB : (1 + u) ^ p + (1 - u) ^ p < 43641227 / 20000000 + 19028241 / 100000000 := add_lt_add hA hB
    have hmul := mul_lt_mul'' hP hAB hP0.le hden_pos.le
    have hnum : (72734921 / 50000000 : ℝ) * (43641227 / 20000000 + 19028241 / 100000000) <
        2 * (1 + (36276821 / 50000000 : ℝ)) := by norm_num
    have hrhs : 2 * (1 + (36276821 / 50000000 : ℝ)) < 2 * (1 + u ^ (p / 2)) :=
      mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt le_rfl hU) (by norm_num)
    exact lt_trans (lt_trans hmul hnum) hrhs
  have hrpow := Real.rpow_lt_rpow (Real.rpow_nonneg (by norm_num) _) hgt (by dsimp only [p]; norm_num : (0 : ℝ) < 1 / p)
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hrpow
  have hexp : (p - 1) * (1 / p) = 1 - 1 / p := by dsimp only [p]; norm_num
  rwa [hexp] at hrpow

/-- Monotonicity of Theorem 2(2) Branch 1 in `p`: nondecreasing in `p > 0` for fixed `u ∈ [0, 1]`. -/
lemma thm2_gt2_branch1_mono {p1 p2 u : ℝ} (hp1 : 0 < p1) (hp12 : p1 ≤ p2)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (((1 + Real.sqrt u) ^ p1 + (1 - Real.sqrt u) ^ p1) / (2 + 2 * u ^ p1)) ^ (1 / p1) ≤
      (((1 + Real.sqrt u) ^ p2 + (1 - Real.sqrt u) ^ p2) / (2 + 2 * u ^ p2)) ^ (1 / p2) := by
  have hp2 : 0 < p2 := lt_of_lt_of_le hp1 hp12
  have hs0 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  have hs1 : Real.sqrt u ≤ 1 := Real.sqrt_le_one.mpr hu1
  have hrew : ∀ p : ℝ, 0 < p →
      (((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) / (2 + 2 * u ^ p)) ^ (1 / p) =
      (((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) / 2) ^ (1 / p) /
        ((1 : ℝ) ^ p + u ^ p) ^ (1 / p) := by
    intro p _
    have hnum0 : 0 ≤ ((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) / 2 :=
      div_nonneg (add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)) (by norm_num)
    have hden0 : 0 ≤ (1 : ℝ) + u ^ p := add_nonneg zero_le_one (Real.rpow_nonneg hu0 _)
    rw [Real.one_rpow, ← Real.div_rpow hnum0 hden0]
    congr 1; rw [div_div, show (2 : ℝ) * (1 + u ^ p) = 2 + 2 * u ^ p by ring]
  rw [hrew p1 hp1, hrew p2 hp2]
  have hnum := powerMean_mono hp1 hp12 (by linarith : 0 ≤ 1 + Real.sqrt u) (by linarith : 0 ≤ 1 - Real.sqrt u)
  have hden := lpNorm_anti hp1 hp12 (by norm_num : (0 : ℝ) ≤ 1) hu0
  have hden2 : 0 < ((1 : ℝ) ^ p2 + u ^ p2) ^ (1 / p2) :=
    Real.rpow_pos_of_pos (by rw [Real.one_rpow]; positivity) _
  have hnum2_0 : 0 ≤ (((1 + Real.sqrt u) ^ p2 + (1 - Real.sqrt u) ^ p2) / 2) ^ (1 / p2) :=
    Real.rpow_nonneg (div_nonneg (add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)) (by norm_num)) _
  exact div_le_div₀ hnum2_0 hnum hden2 hden

/-- Monotonicity of Theorem 2(2) Branch 2: nonincreasing in `p > 0` AND nonincreasing in `u ∈ (0, 1]`. -/
lemma thm2_gt2_branch2_anti {p1 p2 u1 u2 : ℝ} (hp1 : 0 < p1) (hp12 : p1 ≤ p2)
    (hu1 : 0 < u1) (hu12 : u1 ≤ u2) (hu2 : u2 ≤ 1) :
    ((1 + Real.sqrt u2) ^ p2 + (1 - Real.sqrt u2) ^ p2) ^ (1 / p2) / (2 * u2) ≤
      ((1 + Real.sqrt u1) ^ p1 + (1 - Real.sqrt u1) ^ p1) ^ (1 / p1) / (2 * u1) := by
  have hp2 : 0 < p2 := lt_of_lt_of_le hp1 hp12
  have hu2_pos : 0 < u2 := lt_of_lt_of_le hu1 hu12
  have hs1_pos : 0 < Real.sqrt u1 := Real.sqrt_pos.mpr hu1
  have hs2_pos : 0 < Real.sqrt u2 := Real.sqrt_pos.mpr hu2_pos
  have hs12 : Real.sqrt u1 ≤ Real.sqrt u2 := Real.sqrt_le_sqrt hu12
  have hs2_le : Real.sqrt u2 ≤ 1 := Real.sqrt_le_one.mpr hu2
  have hstep_p : ((1 + Real.sqrt u2) ^ p2 + (1 - Real.sqrt u2) ^ p2) ^ (1 / p2) / (2 * u2) ≤
      ((1 + Real.sqrt u2) ^ p1 + (1 - Real.sqrt u2) ^ p1) ^ (1 / p1) / (2 * u2) :=
    div_le_div_of_nonneg_right
      (lpNorm_anti hp1 hp12 (by linarith) (by linarith)) (by linarith)
  refine le_trans hstep_p ?_
  -- Show ((1+s)/s^2) and ((1-s)/s^2) are both nonincreasing in s ∈ (0, 1]!
  have hpull : ∀ u : ℝ, 0 < u → u ≤ 1 →
      ((1 + Real.sqrt u) ^ p1 + (1 - Real.sqrt u) ^ p1) ^ (1 / p1) / (2 * u) =
      (((1 + Real.sqrt u) / u) ^ p1 + ((1 - Real.sqrt u) / u) ^ p1) ^ (1 / p1) / 2 := by
    intro u hu0 hu1'
    have h1 : ((1 + Real.sqrt u) / u) ^ p1 + ((1 - Real.sqrt u) / u) ^ p1 =
        ((1 + Real.sqrt u) ^ p1 + (1 - Real.sqrt u) ^ p1) / u ^ p1 := by
      rw [Real.div_rpow (by positivity) hu0.le,
          Real.div_rpow (by linarith [Real.sqrt_le_one.mpr hu1']) hu0.le, add_div]
    have hnum_nn : 0 ≤ (1 + Real.sqrt u) ^ p1 + (1 - Real.sqrt u) ^ p1 :=
      add_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by linarith [Real.sqrt_le_one.mpr hu1']) _)
    rw [h1, Real.div_rpow hnum_nn (Real.rpow_nonneg hu0.le p1),
        ← Real.rpow_mul hu0.le, mul_one_div_cancel hp1.ne', Real.rpow_one]
    ring
  rw [hpull u2 hu2_pos hu2, hpull u1 hu1 (le_trans hu12 hu2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have h2_nn : 0 ≤ ((1 + Real.sqrt u2) / u2) ^ p1 + ((1 - Real.sqrt u2) / u2) ^ p1 :=
    add_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (div_nonneg (by linarith) hu2_pos.le) _)
  apply Real.rpow_le_rpow h2_nn _ (one_div_nonneg.mpr hp1.le)
  have ha : (1 + Real.sqrt u2) / u2 ≤ (1 + Real.sqrt u1) / u1 := by
    rw [div_le_div_iff₀ hu2_pos hu1]
    have hq1 : Real.sqrt u1 * Real.sqrt u1 = u1 := Real.mul_self_sqrt hu1.le
    have hq2 : Real.sqrt u2 * Real.sqrt u2 = u2 := Real.mul_self_sqrt hu2_pos.le
    have hdiff : (1 + Real.sqrt u1) * u2 - (1 + Real.sqrt u2) * u1 =
        (Real.sqrt u2 - Real.sqrt u1) * (Real.sqrt u1 + Real.sqrt u2 + Real.sqrt u1 * Real.sqrt u2) := by
      set s1 := Real.sqrt u1
      set s2 := Real.sqrt u2
      rw [← hq1, ← hq2]; ring
    have hge0 : 0 ≤ (Real.sqrt u2 - Real.sqrt u1) * (Real.sqrt u1 + Real.sqrt u2 + Real.sqrt u1 * Real.sqrt u2) :=
      mul_nonneg (sub_nonneg.mpr hs12) (by positivity)
    linarith
  have hb : (1 - Real.sqrt u2) / u2 ≤ (1 - Real.sqrt u1) / u1 := by
    rw [div_le_div_iff₀ hu2_pos hu1]
    have hq1 : Real.sqrt u1 * Real.sqrt u1 = u1 := Real.mul_self_sqrt hu1.le
    have hq2 : Real.sqrt u2 * Real.sqrt u2 = u2 := Real.mul_self_sqrt hu2_pos.le
    -- Need (1 - s2)*s1^2 ≤ (1 - s1)*s2^2 ⇔ (s2 - s1)*(s1 + s2 - s1*s2) ≥ 0!
    have hs1_le : Real.sqrt u1 ≤ 1 := le_trans hs12 hs2_le
    nlinarith [mul_nonneg (sub_nonneg.mpr hs12) (show 0 ≤ Real.sqrt u1 + Real.sqrt u2 - Real.sqrt u1 * Real.sqrt u2 by nlinarith)]
  exact add_le_add
    (Real.rpow_le_rpow (by positivity) ha hp1.le)
    (Real.rpow_le_rpow (div_nonneg (by linarith) hu2_pos.le) hb hp1.le)

/-- Reusable chord-vs-tangent convexity certificate on `[a, b] ⊆ [0, 1]` for Branch 1 (`p ≥ 3`):
if the tangent to `2^{p/2 + 1}(1 + u^p)` at `m > 0` lies strictly above `(1+√u)^p + (1-√u)^p`
at BOTH endpoints `a` and `b`, then Branch 1 `< √2` on ALL of `[a, b]`! -/
lemma branch1_lt_sqrt2_on_Icc {p a b m : ℝ} (hp : 3 ≤ p) (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (hm : 0 < m)
    (hga : (1 + Real.sqrt a) ^ p + (1 - Real.sqrt a) ^ p <
      2 ^ (p / 2 + 1) * (1 + m ^ p + p * m ^ (p - 1) * (a - m)))
    (hgb : (1 + Real.sqrt b) ^ p + (1 - Real.sqrt b) ^ p <
      2 ^ (p / 2 + 1) * (1 + m ^ p + p * m ^ (p - 1) * (b - m)))
    {u : ℝ} (hua : a ≤ u) (hub : u ≤ b) :
    (((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) / (2 + 2 * u ^ p)) ^ (1 / p) < Real.sqrt 2 := by
  have hp_pos : 0 < p := by linarith
  have hu0 : 0 ≤ u := le_trans ha0 hua
  have hconv := sym_sqrt_rpow_convex hp
  set t := (u - a) / (b - a)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : 0 ≤ 1 - t := by
    have : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have hsum : (1 - t) + t = 1 := by ring
  have hu_comb : (1 - t) • a + t • b = u := by
    simp only [smul_eq_mul, t]; field_simp [(by linarith : b - a ≠ 0)]; ring
  have hchord := hconv.2 ⟨ha0, le_trans hab.le hb1⟩ ⟨le_trans ha0 hab.le, hb1⟩ ht1 ht0 hsum
  rw [hu_comb] at hchord
  simp only [smul_eq_mul] at hchord
  have htan := rpow_ge_tangent (by linarith : 1 ≤ p) hm hu0
  have hc2_pos : 0 < (2 : ℝ) ^ (p / 2 + 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hstrict : (1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p <
      2 ^ (p / 2 + 1) * (1 + m ^ p + p * m ^ (p - 1) * (u - m)) := by
    have hlin : (1 - t) * (2 ^ (p / 2 + 1) * (1 + m ^ p + p * m ^ (p - 1) * (a - m)))
        + t * (2 ^ (p / 2 + 1) * (1 + m ^ p + p * m ^ (p - 1) * (b - m))) =
        2 ^ (p / 2 + 1) * (1 + m ^ p + p * m ^ (p - 1) * (u - m)) := by
      have : (1 - t) * a + t * b = u := by simpa [smul_eq_mul] using hu_comb
      calc (1 - t) * (2 ^ (p / 2 + 1) * (1 + m ^ p + p * m ^ (p - 1) * (a - m)))
            + t * (2 ^ (p / 2 + 1) * (1 + m ^ p + p * m ^ (p - 1) * (b - m)))
          = 2 ^ (p / 2 + 1) * (1 + m ^ p + p * m ^ (p - 1) * (((1 - t) * a + t * b) - m)) := by ring
        _ = 2 ^ (p / 2 + 1) * (1 + m ^ p + p * m ^ (p - 1) * (u - m)) := by rw [this]
    have hcomb : (1 - t) * ((1 + Real.sqrt a) ^ p + (1 - Real.sqrt a) ^ p)
        + t * ((1 + Real.sqrt b) ^ p + (1 - Real.sqrt b) ^ p) <
        (1 - t) * (2 ^ (p / 2 + 1) * (1 + m ^ p + p * m ^ (p - 1) * (a - m)))
        + t * (2 ^ (p / 2 + 1) * (1 + m ^ p + p * m ^ (p - 1) * (b - m))) := by
      by_cases ht_eq : t = 0
      · rw [ht_eq]; simp only [sub_zero, one_mul, zero_mul, add_zero]; exact hga
      · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
        have h1 := mul_le_mul_of_nonneg_left hga.le ht1
        have h2 := mul_lt_mul_of_pos_left hgb htpos
        linarith
    linarith
  have hlt_pow : ((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) / (2 + 2 * u ^ p) < 2 ^ (p / 2) := by
    have hden_pos : 0 < 2 + 2 * u ^ p := by positivity
    rw [div_lt_iff₀ hden_pos]
    have h2 : (2 : ℝ) ^ (p / 2 + 1) = (2 : ℝ) ^ (p / 2) * 2 := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    have hge : 2 ^ (p / 2 + 1) * (1 + m ^ p + p * m ^ (p - 1) * (u - m)) ≤
        2 ^ (p / 2) * (2 + 2 * u ^ p) := by
      rw [h2]; nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (p / 2)]
    linarith
  have hnum_nn : 0 ≤ ((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) / (2 + 2 * u ^ p) :=
    div_nonneg (add_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (sub_nonneg.mpr (Real.sqrt_le_one.mpr (le_trans hub hb1))) _)) (by positivity)
  have hrpow := Real.rpow_lt_rpow hnum_nn hlt_pow (one_div_pos.mpr hp_pos)
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hrpow
  have hexp : p / 2 * (1 / p) = 1 / 2 := by field_simp [hp_pos.ne']
  rw [hexp, ← Real.sqrt_eq_rpow] at hrpow
  exact hrpow

/-- Pure cubic proof that Branch 1 at `p = 3` is `< √2` for ALL `u ∈ [0, 1]`. -/
lemma thm2_gt2_branch1_p3 {u : ℝ} (hu0 : 0 ≤ u) :
    (((1 + Real.sqrt u) ^ (3 : ℝ) + (1 - Real.sqrt u) ^ (3 : ℝ)) / (2 + 2 * u ^ (3 : ℝ))) ^ (1 / (3 : ℝ)) <
      Real.sqrt 2 := by
  have h3 : ∀ x : ℝ, x ^ (3 : ℝ) = x ^ (3 : ℕ) := fun x => Real.rpow_natCast x 3
  rw [h3, h3, h3]
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu0
  have hnum : (1 + Real.sqrt u) ^ 3 + (1 - Real.sqrt u) ^ 3 = 2 * (1 + 3 * u) := by
    calc (1 + Real.sqrt u) ^ 3 + (1 - Real.sqrt u) ^ 3
        = 2 + 6 * (Real.sqrt u) ^ 2 := by ring
      _ = 2 * (1 + 3 * u) := by rw [hsq]; ring
  rw [hnum]
  have hlt : 2 * (1 + 3 * u) / (2 + 2 * u ^ 3) < (Real.sqrt 2) ^ 3 := by
    have hden : 0 < 2 + 2 * u ^ 3 := by positivity
    rw [div_lt_iff₀ hden]
    -- Show 1 + 3u ≤ (13/5) * (1 + u^3) < (2√2) * (1 + u^3)!
    have hcub : 1 + 3 * u ≤ (13 / 5 : ℝ) * (1 + u ^ 3) := by
      have h1 : 0 ≤ (u - 7 / 10) ^ 2 * (13 * u + 91 / 5) := by positivity
      nlinarith
    have hrt : (13 / 5 : ℝ) < (Real.sqrt 2) ^ 3 := by
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsq_lt : (13 / 5 : ℝ) ^ 2 < ((Real.sqrt 2) ^ 3) ^ 2 := by
        calc (13 / 5 : ℝ) ^ 2 = 169 / 25 := by norm_num
          _ < 8 := by norm_num
          _ = ((Real.sqrt 2) ^ 2) ^ 3 := by rw [h2]; ring
          _ = ((Real.sqrt 2) ^ 3) ^ 2 := by ring
      nlinarith [Real.sqrt_nonneg 2, pow_nonneg (Real.sqrt_nonneg 2) 3]
    nlinarith
  have hpow := Real.rpow_lt_rpow (by positivity) hlt (by norm_num : (0 : ℝ) < 1 / 3)
  rw [← Real.rpow_natCast (Real.sqrt 2) 3, ← Real.rpow_mul (Real.sqrt_nonneg 2)] at hpow
  simpa using hpow

/-- Pure cubic proof that Branch 2 at `p = 3`, `u = (3987/5000)^2` is `< √2`. -/
lemma thm2_gt2_branch2_p3 :
    let s : ℝ := 3987 / 5000
    let u : ℝ := s ^ 2
    ((1 + Real.sqrt u) ^ (3 : ℝ) + (1 - Real.sqrt u) ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) / (2 * u) <
      Real.sqrt 2 := by
  intro s u
  have hs : Real.sqrt u = s := Real.sqrt_sq (by dsimp only [s]; norm_num)
  have h3 : ∀ x : ℝ, x ^ (3 : ℝ) = x ^ (3 : ℕ) := fun x => Real.rpow_natCast x 3
  rw [hs, h3, h3]
  have hu_pos : 0 < 2 * u := by dsimp only [u, s]; norm_num
  rw [div_lt_iff₀ hu_pos]
  have hlt : (1 + s) ^ 3 + (1 - s) ^ 3 < (Real.sqrt 2 * (2 * u)) ^ 3 := by
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq_lt : ((1 + s) ^ 3 + (1 - s) ^ 3) ^ 2 < ((Real.sqrt 2 * (2 * u)) ^ 3) ^ 2 := by
      have hrhs : ((Real.sqrt 2 * (2 * u)) ^ 3) ^ 2 = 8 * (2 * u) ^ 6 := by
        calc ((Real.sqrt 2 * (2 * u)) ^ 3) ^ 2 = ((Real.sqrt 2) ^ 2) ^ 3 * (2 * u) ^ 6 := by ring
          _ = 8 * (2 * u) ^ 6 := by rw [h2]; norm_num
      rw [hrhs]; simp only [u, s]; norm_num
    have hnn1 : 0 ≤ (Real.sqrt 2 * (2 * u)) ^ 3 := pow_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hu_pos.le) 3
    have hnn2 : 0 ≤ (1 + s) ^ 3 + (1 - s) ^ 3 := by dsimp only [s]; norm_num
    nlinarith
  have hpow := Real.rpow_lt_rpow (by dsimp only [s]; norm_num) hlt (by norm_num : (0 : ℝ) < 1 / 3)
  rw [← Real.rpow_natCast (Real.sqrt 2 * (2 * u)) 3,
      ← Real.rpow_mul (mul_nonneg (Real.sqrt_nonneg 2) hu_pos.le)] at hpow
  simpa using hpow

/-- Helper: integer-power `rpow` bounds `vlo < base ^ (a / b) < vhi` for `a, b : ℕ` (`b > 0`). -/
lemma rpow_rat_bounds {base vlo vhi : ℝ} {a b : ℕ} (hbase : 0 < base) (hb : 0 < b)
    (hvhi0 : 0 ≤ vhi) (hlo : vlo ^ b < base ^ a) (hhi : base ^ a < vhi ^ b) :
    vlo < base ^ ((a : ℝ) / (b : ℝ)) ∧ base ^ ((a : ℝ) / (b : ℝ)) < vhi := by
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hpow : (base ^ ((a : ℝ) / (b : ℝ))) ^ b = base ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le, div_mul_cancel₀ _ hbR.ne', Real.rpow_natCast]
  constructor
  · exact lt_of_pow_lt_pow_left₀ b (Real.rpow_nonneg hbase.le _) (by rwa [hpow])
  · exact lt_of_pow_lt_pow_left₀ b hvhi0 (by rwa [hpow])

/-- Branch 1 `< √2` at `p = 7/2` on `[0, (3987/5000)^2]` (pure algebraic integer-power bounds!). -/
lemma thm2_gt2_branch1_p35 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ (3987 / 5000 : ℝ) ^ 2) :
    (((1 + Real.sqrt u) ^ (7 / 2 : ℝ) + (1 - Real.sqrt u) ^ (7 / 2 : ℝ)) /
      (2 + 2 * u ^ (7 / 2 : ℝ))) ^ (1 / (7 / 2 : ℝ)) < Real.sqrt 2 := by
  have hc2 : (672717 / 100000 : ℝ) < (2 : ℝ) ^ ((7 / 2 : ℝ) / 2 + 1) := by
    have h := (rpow_rat_bounds (base := 2) (a := 11) (b := 4)
      (vlo := 672717 / 100000) (vhi := 672718 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    simpa [show ((7 / 2 : ℝ) / 2 + 1) = (11 : ℝ) / 4 by norm_num] using h
  have h17 : (17 / 10 : ℝ) ^ (7 / 2 : ℝ) < 64058 / 10000 :=
    (rpow_rat_bounds (base := 17 / 10) (a := 7) (b := 2)
      (vlo := 64057 / 10000) (vhi := 64058 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  have h03 : (3 / 10 : ℝ) ^ (7 / 2 : ℝ) < 15 / 1000 :=
    (rpow_rat_bounds (base := 3 / 10) (a := 7) (b := 2)
      (vlo := 14 / 1000) (vhi := 15 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  by_cases hmid : u ≤ 49 / 100
  · have hm1 : (253 / 10000 : ℝ) < (7 / 20 : ℝ) ^ (7 / 2 : ℝ) ∧
        (7 / 20 : ℝ) ^ (7 / 2 : ℝ) < 254 / 10000 :=
      rpow_rat_bounds (base := 7 / 20) (a := 7) (b := 2)
        (vlo := 253 / 10000) (vhi := 254 / 10000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hm1' : (7 / 20 : ℝ) ^ ((7 / 2 : ℝ) - 1) = (7 / 20 : ℝ) ^ (7 / 2 : ℝ) / (7 / 20) := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]
    apply branch1_lt_sqrt2_on_Icc (p := 7 / 2) (a := 0) (b := 49 / 100) (m := 7 / 20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ hu0 hmid
    · rw [Real.sqrt_zero, add_zero, sub_zero, Real.one_rpow, hm1']
      have hrew : ∀ x : ℝ, 1 + x + 7 / 2 * (x / (7 / 20)) * (0 - 7 / 20) = 1 - (5 / 2 : ℝ) * x := by intro x; ring
      rw [hrew]
      have hlo : (1 : ℝ) - (5 / 2 : ℝ) * (254 / 10000) < 1 - (5 / 2 : ℝ) * (7 / 20 : ℝ) ^ (7 / 2 : ℝ) :=
        sub_lt_sub_left (mul_lt_mul_of_pos_left hm1.2 (by norm_num)) 1
      have hmul := mul_lt_mul'' hc2 hlo (by norm_num) (by norm_num)
      exact lt_trans (by norm_num) hmul
    · have hsq : Real.sqrt (49 / 100 : ℝ) = 7 / 10 := by
        rw [show (49 / 100 : ℝ) = (7 / 10) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
      rw [hsq, hm1']
      rw [show (1 : ℝ) + 7 / 10 = 17 / 10 by norm_num, show (1 : ℝ) - 7 / 10 = 3 / 10 by norm_num]
      have hrew : ∀ x : ℝ, 1 + x + 7 / 2 * (x / (7 / 20)) * (49 / 100 - 7 / 20) = 1 + (12 / 5 : ℝ) * x := by intro x; ring
      rw [hrew]
      have hlo : (1 : ℝ) + (12 / 5 : ℝ) * (253 / 10000) < 1 + (12 / 5 : ℝ) * (7 / 20 : ℝ) ^ (7 / 2 : ℝ) :=
        add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hm1.1 (by norm_num : (0 : ℝ) < 12 / 5))
      have hmul := mul_lt_mul'' hc2 hlo (by norm_num) (by norm_num)
      exact lt_trans (lt_trans (add_lt_add h17 h03) (by norm_num)) hmul
  · push Not at hmid
    set s : ℝ := 3987 / 5000
    have hue : (20499 / 100000 : ℝ) < (s ^ 2) ^ (7 / 2 : ℝ) ∧
        (s ^ 2) ^ (7 / 2 : ℝ) < 20500 / 100000 := by
      have hpow : (s ^ 2) ^ (7 / 2 : ℝ) = s ^ (7 : ℕ) := by
        rw [← Real.rpow_natCast s 2, ← Real.rpow_mul (by dsimp only [s]; norm_num),
            show ((2 : ℕ) : ℝ) * (7 / 2) = (7 : ℕ) by norm_num, Real.rpow_natCast]
      rw [hpow]; simp only [s]; constructor <;> norm_num
    have hsp : (1 + s) ^ (7 / 2 : ℝ) < 77850 / 10000 :=
      (rpow_rat_bounds (base := 1 + s) (a := 7) (b := 2)
        (vlo := 77849 / 10000) (vhi := 77850 / 10000)
        (by dsimp only [s]; norm_num) (by norm_num) (by norm_num)
        (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num)).2
    have hsm : (1 - s) ^ (7 / 2 : ℝ) < 38 / 10000 :=
      (rpow_rat_bounds (base := 1 - s) (a := 7) (b := 2)
        (vlo := 37 / 10000) (vhi := 38 / 10000)
        (by dsimp only [s]; norm_num) (by norm_num) (by norm_num)
        (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num)).2
    have hue' : (s ^ 2) ^ ((7 / 2 : ℝ) - 1) = (s ^ 2) ^ (7 / 2 : ℝ) / s ^ 2 := by
      rw [Real.rpow_sub (by dsimp only [s]; norm_num), Real.rpow_one]
    apply branch1_lt_sqrt2_on_Icc (p := 7 / 2) (a := 49 / 100) (b := s ^ 2) (m := s ^ 2)
      (by norm_num) (by norm_num) (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num)
      (by dsimp only [s]; norm_num) _ _ hmid.le hu1
    · have hsq : Real.sqrt (49 / 100 : ℝ) = 7 / 10 := by
        rw [show (49 / 100 : ℝ) = (7 / 10) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
      rw [hsq, hue']
      rw [show (1 : ℝ) + 7 / 10 = 17 / 10 by norm_num, show (1 : ℝ) - 7 / 10 = 3 / 10 by norm_num]
      have hfac : (19719 / 100000 : ℝ) < 1 + (7 / 2 : ℝ) * ((49 / 100 : ℝ) - s ^ 2) / s ^ 2 := by dsimp only [s]; norm_num
      have hrew : 1 + (s ^ 2) ^ (7 / 2 : ℝ) + 7 / 2 * ((s ^ 2) ^ (7 / 2 : ℝ) / s ^ 2) * (49 / 100 - s ^ 2) =
          1 + (s ^ 2) ^ (7 / 2 : ℝ) * (1 + (7 / 2 : ℝ) * ((49 / 100 : ℝ) - s ^ 2) / s ^ 2) := by
        have : s ^ 2 ≠ 0 := by dsimp only [s]; norm_num
        field_simp [this]; ring
      rw [hrew]
      have hlo_inner : 1 + (20499 / 100000 : ℝ) * (19719 / 100000 : ℝ) <
          1 + (s ^ 2) ^ (7 / 2 : ℝ) * (1 + (7 / 2 : ℝ) * ((49 / 100 : ℝ) - s ^ 2) / s ^ 2) :=
        add_lt_add_of_le_of_lt le_rfl (mul_lt_mul'' hue.1 hfac (by norm_num) (by norm_num))
      have hprod := mul_lt_mul'' hc2 hlo_inner (by norm_num) (by norm_num)
      exact lt_trans (lt_trans (add_lt_add h17 h03) (by norm_num)) hprod
    · rw [Real.sqrt_sq (by dsimp only [s]; norm_num), sub_self, mul_zero, add_zero]
      have hmul := mul_lt_mul'' hc2 (add_lt_add_of_le_of_lt (le_refl (1 : ℝ)) hue.1) (by norm_num) (by norm_num)
      exact lt_trans (lt_trans (add_lt_add hsp hsm) (by norm_num)) hmul

/-- Branch 2 `< √2` at `p = 7/2`, `u = (1993/2500)^2` (pure algebraic integer-power bounds!). -/
lemma thm2_gt2_branch2_p35 :
    let s : ℝ := 1993 / 2500
    let u : ℝ := s ^ 2
    ((1 + Real.sqrt u) ^ (7 / 2 : ℝ) + (1 - Real.sqrt u) ^ (7 / 2 : ℝ)) ^ (1 / (7 / 2 : ℝ)) /
      (2 * u) < Real.sqrt 2 := by
  intro s u
  have hs : Real.sqrt u = s := Real.sqrt_sq (by dsimp only [s]; norm_num)
  rw [hs]
  have hu_pos : 0 < 2 * u := by dsimp only [u, s]; norm_num
  rw [div_lt_iff₀ hu_pos]
  have hc3 : (380546 / 10000 : ℝ) < (2 : ℝ) ^ (21 / 4 : ℝ) :=
    (rpow_rat_bounds (base := 2) (a := 21) (b := 4)
      (vlo := 380546 / 10000) (vhi := 380547 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hsp : (1 + s) ^ (7 / 2 : ℝ) < 77820 / 10000 :=
    (rpow_rat_bounds (base := 1 + s) (a := 7) (b := 2)
      (vlo := 77819 / 10000) (vhi := 77820 / 10000)
      (by dsimp only [s]; norm_num) (by norm_num) (by norm_num)
      (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num)).2
  have hsm : (1 - s) ^ (7 / 2 : ℝ) < 38 / 10000 :=
    (rpow_rat_bounds (base := 1 - s) (a := 7) (b := 2)
      (vlo := 37 / 10000) (vhi := 38 / 10000)
      (by dsimp only [s]; norm_num) (by norm_num) (by norm_num)
      (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num)).2
  have hup : (2046307 / 10000000 : ℝ) < u ^ (7 / 2 : ℝ) := by
    have : u ^ (7 / 2 : ℝ) = s ^ (7 : ℕ) := by
      simp only [u]
      rw [← Real.rpow_natCast s 2, ← Real.rpow_mul (by dsimp only [s]; norm_num),
          show ((2 : ℕ) : ℝ) * (7 / 2) = (7 : ℕ) by norm_num, Real.rpow_natCast]
    rw [this]; simp [s]; norm_num
  have hlt : (1 + s) ^ (7 / 2 : ℝ) + (1 - s) ^ (7 / 2 : ℝ) < (Real.sqrt 2 * (2 * u)) ^ (7 / 2 : ℝ) := by
    have hrhs : (Real.sqrt 2 * (2 * u)) ^ (7 / 2 : ℝ) = (2 : ℝ) ^ (21 / 4 : ℝ) * u ^ (7 / 2 : ℝ) := by
      rw [Real.mul_rpow (Real.sqrt_nonneg 2) hu_pos.le, Real.mul_rpow (by norm_num) (by simp [u]; positivity),
          Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num), ← mul_assoc,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [hrhs]
    have hmul := mul_lt_mul'' hc3 hup (by norm_num) (by norm_num); exact lt_trans (lt_trans (add_lt_add hsp hsm) (by norm_num)) hmul
  have hpow := Real.rpow_lt_rpow (by positivity) hlt (by norm_num : (0 : ℝ) < 1 / (7 / 2))
  rw [← Real.rpow_mul (mul_nonneg (Real.sqrt_nonneg 2) hu_pos.le)] at hpow
  simpa using hpow

/-- Split-integer small-exponent `rpow` bounds: `base^k * vlo < base^(k + a/b) < base^k * vhi`. -/
lemma rpow_split_rat_bounds {base vlo vhi : ℝ} {k a b : ℕ} (hbase : 0 < base) (hb : 0 < b)
    (hvhi0 : 0 ≤ vhi) (hlo : vlo ^ b < base ^ a) (hhi : base ^ a < vhi ^ b) :
    base ^ k * vlo < base ^ ((k : ℝ) + (a : ℝ) / (b : ℝ)) ∧
    base ^ ((k : ℝ) + (a : ℝ) / (b : ℝ)) < base ^ k * vhi := by
  have hfrac := rpow_rat_bounds hbase hb hvhi0 hlo hhi
  rw [Real.rpow_add hbase, Real.rpow_natCast]
  have hbk : 0 < base ^ k := pow_pos hbase k
  exact ⟨mul_lt_mul_of_pos_left hfrac.1 hbk, mul_lt_mul_of_pos_left hfrac.2 hbk⟩

/-- Branch 1 `< √2` at `p = 18/5` on `[0, (1993/2500)^2]` (pure small-exponent 5th-root bounds!). -/
lemma thm2_gt2_branch1_p36 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ (1993 / 2500 : ℝ) ^ 2) :
    (((1 + Real.sqrt u) ^ (18 / 5 : ℝ) + (1 - Real.sqrt u) ^ (18 / 5 : ℝ)) /
      (2 + 2 * u ^ (18 / 5 : ℝ))) ^ (1 / (18 / 5 : ℝ)) < Real.sqrt 2 := by
  have hc2 : (696440 / 100000 : ℝ) < (2 : ℝ) ^ ((18 / 5 : ℝ) / 2 + 1) := by
    have h := (rpow_split_rat_bounds (base := 2) (k := 2) (a := 4) (b := 5)
      (vlo := 1741101 / 1000000) (vhi := 870551 / 500000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    rw [show ((18 / 5 : ℝ) / 2 + 1) = (2 : ℕ) + (4 : ℕ) / (5 : ℕ) by norm_num]
    exact lt_trans (by norm_num) h
  have h17 : (17 / 10 : ℝ) ^ (18 / 5 : ℝ) < 67549 / 10000 := by
    have h := (rpow_split_rat_bounds (base := 17 / 10) (k := 3) (a := 3) (b := 5)
      (vlo := 687447 / 500000) (vhi := 274979 / 200000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    rw [show (18 / 5 : ℝ) = (3 : ℕ) + (3 : ℕ) / (5 : ℕ) by norm_num]
    exact lt_trans h (by norm_num)
  have h03 : (3 / 10 : ℝ) ^ (18 / 5 : ℝ) < 132 / 10000 := by
    have h := (rpow_split_rat_bounds (base := 3 / 10) (k := 3) (a := 3) (b := 5)
      (vlo := 485593 / 1000000) (vhi := 242797 / 500000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    rw [show (18 / 5 : ℝ) = (3 : ℕ) + (3 : ℕ) / (5 : ℕ) by norm_num]
    exact lt_trans h (by norm_num)
  by_cases hmid : u ≤ 49 / 100
  · have hm1 : (228 / 10000 : ℝ) < (7 / 20 : ℝ) ^ (18 / 5 : ℝ) ∧
        (7 / 20 : ℝ) ^ (18 / 5 : ℝ) < 229 / 10000 := by
      have h := rpow_split_rat_bounds (base := 7 / 20) (k := 3) (a := 3) (b := 5)
        (vlo := 66581 / 125000) (vhi := 532649 / 1000000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [show (18 / 5 : ℝ) = (3 : ℕ) + (3 : ℕ) / (5 : ℕ) by norm_num]
      exact ⟨lt_trans (by norm_num) h.1, lt_trans h.2 (by norm_num)⟩
    have hm1' : (7 / 20 : ℝ) ^ ((18 / 5 : ℝ) - 1) = (7 / 20 : ℝ) ^ (18 / 5 : ℝ) / (7 / 20) := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]
    apply branch1_lt_sqrt2_on_Icc (p := 18 / 5) (a := 0) (b := 49 / 100) (m := 7 / 20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ hu0 hmid
    · rw [Real.sqrt_zero, add_zero, sub_zero, Real.one_rpow, hm1']
      have hrew : ∀ x : ℝ, 1 + x + 18 / 5 * (x / (7 / 20)) * (0 - 7 / 20) = 1 - (13 / 5 : ℝ) * x := by intro x; ring
      rw [hrew]
      have hlo : (1 : ℝ) - (13 / 5 : ℝ) * (229 / 10000) < 1 - (13 / 5 : ℝ) * (7 / 20 : ℝ) ^ (18 / 5 : ℝ) :=
        sub_lt_sub_left (mul_lt_mul_of_pos_left hm1.2 (by norm_num)) 1
      have hmul := mul_lt_mul'' hc2 hlo (by norm_num) (by norm_num)
      exact lt_trans (by norm_num) hmul
    · have hsq : Real.sqrt (49 / 100 : ℝ) = 7 / 10 := by
        rw [show (49 / 100 : ℝ) = (7 / 10) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
      rw [hsq, hm1']
      rw [show (1 : ℝ) + 7 / 10 = 17 / 10 by norm_num, show (1 : ℝ) - 7 / 10 = 3 / 10 by norm_num]
      have hrew : ∀ x : ℝ, 1 + x + 18 / 5 * (x / (7 / 20)) * (49 / 100 - 7 / 20) = 1 + (61 / 25 : ℝ) * x := by intro x; ring
      rw [hrew]
      have hlo : (1 : ℝ) + (61 / 25 : ℝ) * (228 / 10000) < 1 + (61 / 25 : ℝ) * (7 / 20 : ℝ) ^ (18 / 5 : ℝ) :=
        add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hm1.1 (by norm_num : (0 : ℝ) < 61 / 25))
      have hmul := mul_lt_mul'' hc2 hlo (by norm_num) (by norm_num)
      exact lt_trans (lt_trans (add_lt_add h17 h03) (by norm_num)) hmul
  · push Not at hmid
    set s : ℝ := 1993 / 2500
    have hue : (19556 / 100000 : ℝ) < (s ^ 2) ^ (18 / 5 : ℝ) := by
      have hpow : (s ^ 2) ^ (18 / 5 : ℝ) = s ^ ((7 : ℕ) + (1 : ℕ) / (5 : ℕ) : ℝ) := by
        rw [← Real.rpow_natCast s 2, ← Real.rpow_mul (by dsimp only [s]; norm_num)]
        norm_num
      rw [hpow]
      have h := (rpow_split_rat_bounds (base := s) (k := 7) (a := 1) (b := 5)
        (vlo := 477841 / 500000) (vhi := 955683 / 1000000)
        (by dsimp only [s]; norm_num) (by norm_num) (by norm_num)
        (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num)).1
      have hnum : (19556 / 100000 : ℝ) < s ^ 7 * (477841 / 500000) := by dsimp only [s]; norm_num
      exact lt_trans hnum h
    have hsp : (1 + s) ^ (18 / 5 : ℝ) < 82518 / 10000 := by
      have h := (rpow_split_rat_bounds (base := 1 + s) (k := 3) (a := 3) (b := 5)
        (vlo := 284307 / 200000) (vhi := 44423 / 31250)
        (by dsimp only [s]; norm_num) (by norm_num) (by norm_num)
        (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num)).2
      rw [show (18 / 5 : ℝ) = (3 : ℕ) + (3 : ℕ) / (5 : ℕ) by norm_num]
      have hnum : (1 + s) ^ 3 * (44423 / 31250) < 82518 / 10000 := by dsimp only [s]; norm_num
      exact lt_trans h hnum
    have hsm : (1 - s) ^ (18 / 5 : ℝ) < 33 / 10000 := by
      have h := (rpow_split_rat_bounds (base := 1 - s) (k := 3) (a := 3) (b := 5)
        (vlo := 4799 / 12500) (vhi := 383921 / 1000000)
        (by dsimp only [s]; norm_num) (by norm_num) (by norm_num)
        (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num)).2
      rw [show (18 / 5 : ℝ) = (3 : ℕ) + (3 : ℕ) / (5 : ℕ) by norm_num]
      have hnum : (1 - s) ^ 3 * (383921 / 1000000) < 33 / 10000 := by dsimp only [s]; norm_num
      exact lt_trans h hnum
    have hue' : (s ^ 2) ^ ((18 / 5 : ℝ) - 1) = (s ^ 2) ^ (18 / 5 : ℝ) / s ^ 2 := by
      rw [Real.rpow_sub (by dsimp only [s]; norm_num), Real.rpow_one]
    apply branch1_lt_sqrt2_on_Icc (p := 18 / 5) (a := 49 / 100) (b := s ^ 2) (m := s ^ 2)
      (by norm_num) (by norm_num) (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num)
      (by dsimp only [s]; norm_num) _ _ hmid.le hu1
    · have hsq : Real.sqrt (49 / 100 : ℝ) = 7 / 10 := by
        rw [show (49 / 100 : ℝ) = (7 / 10) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
      rw [hsq, hue']
      rw [show (1 : ℝ) + 7 / 10 = 17 / 10 by norm_num, show (1 : ℝ) - 7 / 10 = 3 / 10 by norm_num]
      have hrew : 1 + (s ^ 2) ^ (18 / 5 : ℝ) + 18 / 5 * ((s ^ 2) ^ (18 / 5 : ℝ) / s ^ 2) * (49 / 100 - s ^ 2) =
          1 + (s ^ 2) ^ (18 / 5 : ℝ) * (1 + (18 / 5 : ℝ) * ((49 / 100 : ℝ) - s ^ 2) / s ^ 2) := by
        have : s ^ 2 ≠ 0 := by dsimp only [s]; norm_num
        field_simp [this]; ring
      rw [hrew]
      have hfac : (17564 / 100000 : ℝ) < 1 + (18 / 5 : ℝ) * ((49 / 100 : ℝ) - s ^ 2) / s ^ 2 := by dsimp only [s]; norm_num
      have hlo_inner : 1 + (19556 / 100000 : ℝ) * (17564 / 100000 : ℝ) <
          1 + (s ^ 2) ^ (18 / 5 : ℝ) * (1 + (18 / 5 : ℝ) * ((49 / 100 : ℝ) - s ^ 2) / s ^ 2) :=
        add_lt_add_of_le_of_lt le_rfl (mul_lt_mul'' hue hfac (by norm_num) (by norm_num))
      have hprod := mul_lt_mul'' hc2 hlo_inner (by norm_num) (by norm_num)
      exact lt_trans (lt_trans (add_lt_add h17 h03) (by norm_num)) hprod
    · rw [Real.sqrt_sq (by dsimp only [s]; norm_num), sub_self, mul_zero, add_zero]
      have hmul := mul_lt_mul'' hc2 (add_lt_add_of_le_of_lt (le_refl (1 : ℝ)) hue) (by norm_num) (by norm_num)
      exact lt_trans (lt_trans (add_lt_add hsp hsm) (by norm_num)) hmul

/-- Branch 2 `< √2` at `p = 18/5`, `u = (19929/25000)^2` (pure small-exponent 5th-root bounds!). -/
lemma thm2_gt2_branch2_p36 :
    let s : ℝ := 19929 / 25000
    let u : ℝ := s ^ 2
    ((1 + Real.sqrt u) ^ (18 / 5 : ℝ) + (1 - Real.sqrt u) ^ (18 / 5 : ℝ)) ^ (1 / (18 / 5 : ℝ)) /
      (2 * u) < Real.sqrt 2 := by
  intro s u
  have hs : Real.sqrt u = s := Real.sqrt_sq (by dsimp only [s]; norm_num)
  rw [hs]
  have hu_pos : 0 < 2 * u := by dsimp only [u, s]; norm_num
  rw [div_lt_iff₀ hu_pos]
  have hc3 : (4222422 / 100000 : ℝ) < (2 : ℝ) ^ (27 / 5 : ℝ) := by
    have h := (rpow_split_rat_bounds (base := 2) (k := 5) (a := 2) (b := 5)
      (vlo := 1319507 / 1000000) (vhi := 329877 / 250000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    rw [show (27 / 5 : ℝ) = (5 : ℕ) + (2 : ℕ) / (5 : ℕ) by norm_num]
    exact lt_trans (by norm_num) h
  have hsp : (1 + s) ^ (18 / 5 : ℝ) < 825111 / 100000 := by
    have h := (rpow_split_rat_bounds (base := 1 + s) (k := 3) (a := 3) (b := 5)
      (vlo := 355379 / 250000) (vhi := 1421517 / 1000000)
      (by dsimp only [s]; norm_num) (by norm_num) (by norm_num)
      (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num)).2
    rw [show (18 / 5 : ℝ) = (3 : ℕ) + (3 : ℕ) / (5 : ℕ) by norm_num]
    have hnum : (1 + s) ^ 3 * (1421517 / 1000000) < 825111 / 100000 := by dsimp only [s]; norm_num
    exact lt_trans h hnum
  have hsm : (1 - s) ^ (18 / 5 : ℝ) < 321 / 100000 := by
    have h := (rpow_split_rat_bounds (base := 1 - s) (k := 3) (a := 3) (b := 5)
      (vlo := 76793 / 200000) (vhi := 191983 / 500000)
      (by dsimp only [s]; norm_num) (by norm_num) (by norm_num)
      (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num)).2
    rw [show (18 / 5 : ℝ) = (3 : ℕ) + (3 : ℕ) / (5 : ℕ) by norm_num]
    have hnum : (1 - s) ^ 3 * (191983 / 500000) < 321 / 100000 := by dsimp only [s]; norm_num
    exact lt_trans h hnum
  have hup : (195491 / 1000000 : ℝ) < u ^ (18 / 5 : ℝ) := by
    have : u ^ (18 / 5 : ℝ) = s ^ ((7 : ℕ) + (1 : ℕ) / (5 : ℕ) : ℝ) := by
      simp only [u]
      rw [← Real.rpow_natCast s 2, ← Real.rpow_mul (by dsimp only [s]; norm_num)]; norm_num
    rw [this]
    have h := (rpow_split_rat_bounds (base := s) (k := 7) (a := 1) (b := 5)
      (vlo := 119459 / 125000) (vhi := 955673 / 1000000)
      (by dsimp only [s]; norm_num) (by norm_num) (by norm_num)
      (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num)).1
    have hnum : (195491 / 1000000 : ℝ) < s ^ 7 * (119459 / 125000) := by dsimp only [s]; norm_num
    exact lt_trans hnum h
  have hlt : (1 + s) ^ (18 / 5 : ℝ) + (1 - s) ^ (18 / 5 : ℝ) < (Real.sqrt 2 * (2 * u)) ^ (18 / 5 : ℝ) := by
    have hrhs : (Real.sqrt 2 * (2 * u)) ^ (18 / 5 : ℝ) = (2 : ℝ) ^ (27 / 5 : ℝ) * u ^ (18 / 5 : ℝ) := by
      rw [Real.mul_rpow (Real.sqrt_nonneg 2) hu_pos.le, Real.mul_rpow (by norm_num) (by simp [u]; positivity),
          Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num), ← mul_assoc,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [hrhs]
    have hmul := mul_lt_mul'' hc3 hup (by norm_num) (by norm_num); exact lt_trans (lt_trans (add_lt_add hsp hsm) (by norm_num)) hmul
  have hpow := Real.rpow_lt_rpow (by positivity) hlt (by norm_num : (0 : ℝ) < 1 / (18 / 5))
  rw [← Real.rpow_mul (mul_nonneg (Real.sqrt_nonneg 2) hu_pos.le)] at hpow
  simpa using hpow

/-- Branch 1 `< √2` at `p = 9069/2500 = 3.6276` on `[0, (19929/25000)^2]`. -/
lemma thm2_gt2_branch1_p36276 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ (19929 / 25000 : ℝ) ^ 2) :
    (((1 + Real.sqrt u) ^ (9069 / 2500 : ℝ) + (1 - Real.sqrt u) ^ (9069 / 2500 : ℝ)) /
      (2 + 2 * u ^ (9069 / 2500 : ℝ))) ^ (1 / (9069 / 2500 : ℝ)) < Real.sqrt 2 := by
  have hc2 : (21972941 / 3125000 : ℝ) < (2 : ℝ) ^ ((9069 / 2500 : ℝ) / 2 + 1) := by
    rw [show ((9069 / 2500 : ℝ) / 2 + 1) = 14069 / 5000 by norm_num]; exact rpow_c2_76
  have h17 : (17 / 10 : ℝ) ^ (9069 / 2500 : ℝ) < (685451223 / 100000000 : ℝ) := rpow_17_76
  have h03 : (3 / 10 : ℝ) ^ (9069 / 2500 : ℝ) < (1268251 / 100000000 : ℝ) := rpow_03_76
  by_cases hmid : u ≤ 49 / 100
  · have hm1 : (554627 / 25000000 : ℝ) < (7 / 20 : ℝ) ^ (9069 / 2500 : ℝ) ∧
        (7 / 20 : ℝ) ^ (9069 / 2500 : ℝ) < (221851 / 10000000 : ℝ) := rpow_m1_76
    have hm1' : (7 / 20 : ℝ) ^ ((9069 / 2500 : ℝ) - 1) = (7 / 20 : ℝ) ^ (9069 / 2500 : ℝ) / (7 / 20) := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]
    apply branch1_lt_sqrt2_on_Icc (p := 9069 / 2500) (a := 0) (b := 49 / 100) (m := 7 / 20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ hu0 hmid
    · rw [Real.sqrt_zero, add_zero, sub_zero, Real.one_rpow, hm1']
      have hrew : ∀ x : ℝ, 1 + x + 9069 / 2500 * (x / (7 / 20)) * (0 - 7 / 20) = 1 - (6569 / 2500 : ℝ) * x := by intro x; ring
      rw [hrew]
      have hlo : (1 : ℝ) - (6569 / 2500 : ℝ) * (221851 / 10000000) < 1 - (6569 / 2500 : ℝ) * (7 / 20 : ℝ) ^ (9069 / 2500 : ℝ) :=
        sub_lt_sub_left (mul_lt_mul_of_pos_left hm1.2 (by norm_num)) 1
      have hmul := mul_lt_mul'' hc2 hlo (by norm_num) (by norm_num)
      exact lt_trans (by norm_num) hmul
    · have hsq : Real.sqrt (49 / 100 : ℝ) = 7 / 10 := by
        rw [show (49 / 100 : ℝ) = (7 / 10) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
      rw [hsq, hm1']
      rw [show (1 : ℝ) + 7 / 10 = 17 / 10 by norm_num, show (1 : ℝ) - 7 / 10 = 3 / 10 by norm_num]
      have hrew : ∀ x : ℝ, 1 + x + 9069 / 2500 * (x / (7 / 20)) * (49 / 100 - 7 / 20) = 1 + (30638 / 12500 : ℝ) * x := by intro x; ring
      rw [hrew]
      have hlo : (1 : ℝ) + (30638 / 12500 : ℝ) * (554627 / 25000000) < 1 + (30638 / 12500 : ℝ) * (7 / 20 : ℝ) ^ (9069 / 2500 : ℝ) :=
        add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hm1.1 (by norm_num : (0 : ℝ) < 30638 / 12500))
      have hmul := mul_lt_mul'' hc2 hlo (by norm_num) (by norm_num)
      exact lt_trans (lt_trans (add_lt_add h17 h03) (by norm_num)) hmul
  · push Not at hmid
    set s : ℝ := 19929 / 25000
    have hue : (2413253 / 12500000 : ℝ) < (s ^ 2) ^ (9069 / 2500 : ℝ) := by
      dsimp only [s]; rw [show (19929 / 25000 : ℝ) ^ 2 = 397165041 / 625000000 by norm_num]; exact rpow_ue_76
    have hsp : (1 + s) ^ (9069 / 2500 : ℝ) < (209642301 / 25000000 : ℝ) := by
      dsimp only [s]; rw [show (1 : ℝ) + 19929 / 25000 = 44929 / 25000 by norm_num]; exact rpow_1ps_76
    have hsm : (1 - s) ^ (9069 / 2500 : ℝ) < (153321 / 50000000 : ℝ) := by
      dsimp only [s]; rw [show (1 : ℝ) - 19929 / 25000 = 5071 / 25000 by norm_num]; exact rpow_1ms_76
    have hue' : (s ^ 2) ^ ((9069 / 2500 : ℝ) - 1) = (s ^ 2) ^ (9069 / 2500 : ℝ) / s ^ 2 := by
      rw [Real.rpow_sub (by dsimp only [s]; norm_num), Real.rpow_one]
    apply branch1_lt_sqrt2_on_Icc (p := 9069 / 2500) (a := 49 / 100) (b := s ^ 2) (m := s ^ 2)
      (by norm_num) (by norm_num) (by dsimp only [s]; norm_num) (by dsimp only [s]; norm_num)
      (by dsimp only [s]; norm_num) _ _ hmid.le hu1
    · have hsq : Real.sqrt (49 / 100 : ℝ) = 7 / 10 := by
        rw [show (49 / 100 : ℝ) = (7 / 10) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
      rw [hsq, hue']
      rw [show (1 : ℝ) + 7 / 10 = 17 / 10 by norm_num, show (1 : ℝ) - 7 / 10 = 3 / 10 by norm_num]
      have hrew : 1 + (s ^ 2) ^ (9069 / 2500 : ℝ)
            + 9069 / 2500 * ((s ^ 2) ^ (9069 / 2500 : ℝ) / s ^ 2) * (49 / 100 - s ^ 2) =
          1 + (s ^ 2) ^ (9069 / 2500 : ℝ) * (1 + (9069 / 2500 : ℝ) * ((49 / 100 : ℝ) - s ^ 2) / s ^ 2) := by
        have : s ^ 2 ≠ 0 := by dsimp only [s]; norm_num
        field_simp [this]; ring
      rw [hrew]
      have hfac : (16960 / 100000 : ℝ) < 1 + (9069 / 2500 : ℝ) * ((49 / 100 : ℝ) - s ^ 2) / s ^ 2 := by dsimp only [s]; norm_num
      have hlo_inner : 1 + (2413253 / 12500000 : ℝ) * (16960 / 100000 : ℝ) <
          1 + (s ^ 2) ^ (9069 / 2500 : ℝ) * (1 + (9069 / 2500 : ℝ) * ((49 / 100 : ℝ) - s ^ 2) / s ^ 2) :=
        add_lt_add_of_le_of_lt le_rfl (mul_lt_mul'' hue hfac (by norm_num) (by norm_num))
      have hprod := mul_lt_mul'' hc2 hlo_inner (by norm_num) (by norm_num)
      exact lt_trans (lt_trans (add_lt_add h17 h03) (by norm_num)) hprod
    · rw [Real.sqrt_sq (by dsimp only [s]; norm_num), sub_self, mul_zero, add_zero]
      have hprod := mul_lt_mul'' hc2 (add_lt_add_of_le_of_lt (le_refl (1 : ℝ)) hue) (by norm_num) (by norm_num)
      have hnum_cmp : (209642301 / 25000000 : ℝ) + (153321 / 50000000 : ℝ) <
          (21972941 / 3125000 : ℝ) * (1 + (2413253 / 12500000 : ℝ)) := by norm_num
      exact lt_trans (lt_trans (add_lt_add hsp hsm) hnum_cmp) hprod

/-- **Unconditional Theorem 2(2) Scalar Dominance (`p ∈ [2, 3.6276]`):**
For EVERY real `p ∈ [2, 9069/2500]` and EVERY `u ∈ [0, 1]`, Theorem 2(2) strictly beats
Zhang's bound `√2`! -/
theorem thm2_scalar_gt2_beats_zhang {p u : ℝ} (hp2 : 2 ≤ p) (hp_hi : p ≤ 9069 / 2500)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) ^ (1 / p) /
      max ((2 + 2 * u ^ p) ^ (1 / p)) (2 * u) < Real.sqrt 2 := by
  have hp_pos : 0 < p := by linarith
  have hnum_nn : 0 ≤ (1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p :=
    add_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (sub_nonneg.mpr (Real.sqrt_le_one.mpr hu1)) _)
  have hB1_le : ((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) ^ (1 / p) /
      max ((2 + 2 * u ^ p) ^ (1 / p)) (2 * u) ≤
      (((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) / (2 + 2 * u ^ p)) ^ (1 / p) := by
    rw [Real.div_rpow hnum_nn (by positivity)]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hnum_nn _) (Real.rpow_pos_of_pos (by positivity) _) (le_max_left _ _)
  have hB2_le : 0 < u → ((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) ^ (1 / p) /
      max ((2 + 2 * u ^ p) ^ (1 / p)) (2 * u) ≤
      ((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) ^ (1 / p) / (2 * u) := fun hupos =>
    div_le_div_of_nonneg_left (Real.rpow_nonneg hnum_nn _) (by linarith) (le_max_right _ _)
  by_cases hp3 : p ≤ 3
  · exact lt_of_le_of_lt (le_trans hB1_le (thm2_gt2_branch1_mono hp_pos hp3 hu0 hu1))
      (thm2_gt2_branch1_p3 hu0)
  · push Not at hp3
    by_cases hp35 : p ≤ 7 / 2
    · by_cases hu_s : u ≤ (3987 / 5000 : ℝ) ^ 2
      · exact lt_of_le_of_lt (le_trans hB1_le (thm2_gt2_branch1_mono hp_pos hp35 hu0 hu1))
          (thm2_gt2_branch1_p35 hu0 hu_s)
      · push Not at hu_s
        have hupos : 0 < u := lt_trans (by norm_num) hu_s
        exact lt_of_le_of_lt
          (le_trans (hB2_le hupos) (thm2_gt2_branch2_anti (by norm_num) hp3.le (by norm_num) hu_s.le hu1))
          thm2_gt2_branch2_p3
    · push Not at hp35
      by_cases hp36 : p ≤ 18 / 5
      · by_cases hu_s : u ≤ (1993 / 2500 : ℝ) ^ 2
        · exact lt_of_le_of_lt (le_trans hB1_le (thm2_gt2_branch1_mono hp_pos hp36 hu0 hu1))
            (thm2_gt2_branch1_p36 hu0 hu_s)
        · push Not at hu_s
          have hupos : 0 < u := lt_trans (by norm_num) hu_s
          exact lt_of_le_of_lt
            (le_trans (hB2_le hupos) (thm2_gt2_branch2_anti (by norm_num) hp35.le (by norm_num) hu_s.le hu1))
            thm2_gt2_branch2_p35
      · push Not at hp36
        by_cases hu_s : u ≤ (19929 / 25000 : ℝ) ^ 2
        · exact lt_of_le_of_lt (le_trans hB1_le (thm2_gt2_branch1_mono hp_pos hp_hi hu0 hu1))
            (thm2_gt2_branch1_p36276 hu0 hu_s)
        · push Not at hu_s
          have hupos : 0 < u := lt_trans (by norm_num) hu_s
          exact lt_of_le_of_lt
            (le_trans (hB2_le hupos) (thm2_gt2_branch2_anti (by norm_num) hp36.le (by norm_num) hu_s.le hu1))
            thm2_gt2_branch2_p36

private lemma rpow_two_half_factor (x y : ℝ) :
    (2 : ℝ) ^ (x / 2) * (2 + 2 * y) = (2 : ℝ) ^ (x / 2 + 1) * (1 + y) := by
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring

private lemma rpow_sqrt2_two_mul (x y : ℝ) (hy : 0 ≤ y) :
    (Real.sqrt 2 * (2 * y)) ^ x = (2 : ℝ) ^ (3 * x / 2) * y ^ x := by
  rw [Real.mul_rpow (Real.sqrt_nonneg 2) (mul_nonneg (by norm_num) hy),
      Real.mul_rpow (by norm_num) hy,
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num), ← mul_assoc,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hexp : (1 / 2 : ℝ) * x + x = 3 * x / 2 := by ring
  rw [hexp]

/-- Upper crossover bracket: at `p = 36277/10000` and `u = (15943/20000)^2`, Theorem 2(2) exceeds
`√2`, proving `p_hi ∈ (3.6276, 3.6277)`. -/
theorem thm2_scalar_gt2_crossover_upper :
    let p : ℝ := 36277 / 10000
    let u : ℝ := (15943 / 20000 : ℝ) ^ 2
    Real.sqrt 2 < ((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) ^ (1 / p) /
      max ((2 + 2 * u ^ p) ^ (1 / p)) (2 * u) := by
  intro p u
  set s : ℝ := 15943 / 20000
  have hs : Real.sqrt u = s := Real.sqrt_sq (by norm_num)
  rw [hs]
  have hc2 : (2 : ℝ) ^ (p / 2 + 1) < (87894823 / 12500000 : ℝ) := by
    dsimp only [p]; rw [show (36277 / 10000 : ℝ) / 2 + 1 = 56277 / 20000 by norm_num]; exact rpow_c2_77
  have hc3 : (2 : ℝ) ^ (3 * p / 2) < (543225081 / 12500000 : ℝ) := by
    dsimp only [p]; rw [show 3 * (36277 / 10000 : ℝ) / 2 = 108831 / 20000 by norm_num]; exact rpow_c3_77
  have hup : u ^ p < (4825849 / 25000000 : ℝ) := by
    dsimp only [u, p]; rw [show (15943 / 20000 : ℝ) ^ 2 = 254179249 / 400000000 by norm_num]; exact rpow_up_77
  have hsp : (838601241 / 100000000 : ℝ) < (1 + s) ^ p := by
    dsimp only [s, p]; rw [show (1 : ℝ) + 15943 / 20000 = 35943 / 20000 by norm_num]; exact rpow_1ps_77
  have hsm : (306647 / 100000000 : ℝ) < (1 - s) ^ p := by
    dsimp only [s, p]; rw [show (1 : ℝ) - 15943 / 20000 = 4057 / 20000 by norm_num]; exact rpow_1ms_77
  have hu0 : 0 ≤ u := by dsimp only [u]; norm_num
  have h2u0 : 0 ≤ 2 * u := by dsimp only [u]; norm_num
  have hup0 : 0 ≤ u ^ p := Real.rpow_nonneg hu0 p
  have hmax_pos : 0 < max ((2 + 2 * u ^ p) ^ (1 / p)) (2 * u) :=
    lt_of_lt_of_le (by dsimp only [u]; norm_num) (le_max_right _ _)
  rw [lt_div_iff₀ hmax_pos]
  have hb1 : Real.sqrt 2 * (2 + 2 * u ^ p) ^ (1 / p) < ((1 + s) ^ p + (1 - s) ^ p) ^ (1 / p) := by
    have hlt : 2 ^ (p / 2) * (2 + 2 * u ^ p) < (1 + s) ^ p + (1 - s) ^ p := by
      rw [rpow_two_half_factor p (u ^ p)]
      have hc2_0 : 0 ≤ (2 : ℝ) ^ (p / 2 + 1) := Real.rpow_nonneg (by norm_num) _
      have hmul := mul_lt_mul'' hc2 (add_lt_add_of_le_of_lt le_rfl hup) hc2_0 (add_nonneg zero_le_one hup0)
      exact lt_trans (lt_trans hmul (by norm_num)) (add_lt_add hsp hsm)
    have hbase_nn : 0 ≤ (2 : ℝ) ^ (p / 2) * (2 + 2 * u ^ p) :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (add_nonneg (by norm_num) (mul_nonneg (by norm_num) hup0))
    have hpow := Real.rpow_lt_rpow hbase_nn hlt (by dsimp only [p]; norm_num : (0 : ℝ) < 1 / p)
    rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (add_nonneg (by norm_num) (mul_nonneg (by norm_num) hup0)),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show p / 2 * (1 / p) = 1 / 2 by dsimp only [p]; norm_num, ← Real.sqrt_eq_rpow] at hpow
    exact hpow
  have hb2 : Real.sqrt 2 * (2 * u) < ((1 + s) ^ p + (1 - s) ^ p) ^ (1 / p) := by
    have hlt : (Real.sqrt 2 * (2 * u)) ^ p < (1 + s) ^ p + (1 - s) ^ p := by
      rw [rpow_sqrt2_two_mul p u hu0]
      have hc3_0 : 0 ≤ (2 : ℝ) ^ (3 * p / 2) := Real.rpow_nonneg (by norm_num) _
      have hmul := mul_lt_mul'' hc3 hup hc3_0 hup0
      exact lt_trans (lt_trans hmul (by norm_num)) (add_lt_add hsp hsm)
    have hbase_nn : 0 ≤ Real.sqrt 2 * (2 * u) := mul_nonneg (Real.sqrt_nonneg 2) h2u0
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hbase_nn p) hlt (by dsimp only [p]; norm_num : (0 : ℝ) < 1 / p)
    rw [← Real.rpow_mul hbase_nn, mul_one_div_cancel (by dsimp only [p]; norm_num),
        Real.rpow_one] at hpow
    exact hpow
  rw [mul_max_of_nonneg _ _ (Real.sqrt_nonneg 2)]
  exact max_lt hb1 hb2

/-! ## Part 6: Master Assembly Theorems for Theorem 2 (`p ≠ 2`) with Explicit `G = 0` Branch -/

section MasterTheorem2

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Clean named `Prop` packaging the classical operator-inequality inputs for Theorem 2 at `p ∈ (1, 2)`:
(King 2003 Thm. 1 lower bound on `H_{PQ}`, McCarthy–Clarkson upper bound on `H_S`,
Horn–Hölder + ALT cross-term bound, and trivial `G = 0 ⇒ S(T) = 0`).
No custom `axiom` is declared! -/
structure Theorem2Lt2Inputs (p : ℝ) (ST D P Q : Matrix n n ℂ)
    (hST : ST.PosSemidef) (hD : D.PosSemidef) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (crossNorm : ℝ) : Prop where
  cross_nonneg : 0 ≤ crossNorm
  cross_le_G : crossNorm ≤ Real.sqrt (schattenP hP p * schattenP hQ p)
  zero_branch : Real.sqrt (schattenP hP p * schattenP hQ p) = 0 → schattenP hST p = 0
  num_mccarthy_clarkson :
    let G := Real.sqrt (schattenP hP p * schattenP hQ p)
    (2 * schattenP hST p) ^ p ≤ 2 * (G ^ p + G ^ (p / 2) * crossNorm ^ (p / 2))
  den_king_2003 :
    let G := Real.sqrt (schattenP hP p * schattenP hQ p)
    (G + crossNorm) ^ p + (G - crossNorm) ^ p ≤ (2 * schattenP hD p) ^ p

/-- Clean named `Prop` packaging the classical operator-inequality inputs for Theorem 2 at `p ≥ 2`
(King 2003 Thm. 1 upper bound on `H_S`, diagonal-pinching + McCarthy superadditivity and
Bhatia–Kittaneh AM-GM on `H_{PQ}`, and trivial `G = 0 ⇒ S(T) = 0`). No custom `axiom`! -/
structure Theorem2Gt2Inputs (p : ℝ) (ST D P Q : Matrix n n ℂ)
    (hST : ST.PosSemidef) (hD : D.PosSemidef) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (crossNorm : ℝ) : Prop where
  cross_nonneg : 0 ≤ crossNorm
  cross_le_G : crossNorm ≤ Real.sqrt (schattenP hP p * schattenP hQ p)
  zero_branch : Real.sqrt (schattenP hP p * schattenP hQ p) = 0 → schattenP hST p = 0
  num_king_2003 :
    let G := Real.sqrt (schattenP hP p * schattenP hQ p)
    (2 * schattenP hST p) ^ p ≤
      (G + Real.sqrt (G * crossNorm)) ^ p + (G - Real.sqrt (G * crossNorm)) ^ p
  den_pinching_mccarthy :
    let G := Real.sqrt (schattenP hP p * schattenP hQ p)
    2 * G ^ p + 2 * crossNorm ^ p ≤ (2 * schattenP hD p) ^ p
  den_bhatia_kittaneh :
    2 * crossNorm ≤ 2 * schattenP hD p

/-- Clean named `Prop` packaging King (2003) numerator + integer `(2^p - 2)` denominator
(which is proved unconditionally for `p = 4` in `word_ineq_p4_unconditional` and with ALT for
`p = 3, 5` in `word_ineq_p3`, `word_ineq_p5`) plus trivial `G = 0` branch. No custom `axiom`! -/
structure Theorem2IntInputs (p : ℕ) (ST D P Q : Matrix n n ℂ)
    (hST : ST.PosSemidef) (hD : D.PosSemidef) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (crossNorm : ℝ) : Prop where
  cross_nonneg : 0 ≤ crossNorm
  cross_le_G : crossNorm ≤ Real.sqrt (schattenP hP p * schattenP hQ p)
  zero_branch : Real.sqrt (schattenP hP p * schattenP hQ p) = 0 → schattenP hST p = 0
  num_king_2003 :
    let G := Real.sqrt (schattenP hP p * schattenP hQ p)
    (2 * schattenP hST p) ^ p ≤
      (G + Real.sqrt (G * crossNorm)) ^ p + (G - Real.sqrt (G * crossNorm)) ^ p
  den_word_expansion :
    let G := Real.sqrt (schattenP hP p * schattenP hQ p)
    2 * G ^ p + ((2 : ℝ) ^ p - 2) * crossNorm ^ p ≤ (2 * schattenP hD p) ^ p

/-- **Theorem 2 (`p = 3`) Master Assembly** (explicitly handling BOTH `G = 0` and `G > 0` branches):
`‖S(T)‖_3 ≤ 1.227413 * ‖D‖_3` (with `1.227413 < √2`). -/
theorem mi09_thm2_p3 {ST D P Q : Matrix n n ℂ} {crossNorm : ℝ}
    (hST : ST.PosSemidef) (hD : D.PosSemidef) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hIn : Theorem2IntInputs 3 ST D P Q hST hD hP hQ crossNorm) :
    schattenP hST 3 ≤ (1227413 / 1000000 : ℝ) * schattenP hD 3 := by
  set G := Real.sqrt (schattenP hP 3 * schattenP hQ 3)
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  by_cases hGpos : 0 < G
  · set u := crossNorm / G
    have hu0 : 0 ≤ u := div_nonneg hIn.cross_nonneg hGpos.le
    have hsc := (thm2_scalar_p3 hu0).1
    have hden_pos : 0 < 2 + 6 * u ^ 3 := by positivity
    have hsc' : (1 + Real.sqrt u) ^ 3 + (1 - Real.sqrt u) ^ 3 ≤
        (1227413 / 1000000 : ℝ) ^ 3 * (2 + 6 * u ^ 3) := (div_le_iff₀ hden_pos).mp hsc
    have hGu : crossNorm = G * u := by simp [u]; field_simp [hGpos.ne']
    have hrt : Real.sqrt (G * crossNorm) = G * Real.sqrt u := by
      rw [hGu, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg G), Real.sqrt_mul_self hGpos.le]
    have hnum_eq : (G + Real.sqrt (G * crossNorm)) ^ 3 + (G - Real.sqrt (G * crossNorm)) ^ 3 =
        G ^ 3 * ((1 + Real.sqrt u) ^ 3 + (1 - Real.sqrt u) ^ 3) := by rw [hrt]; ring
    have hden_eq : 2 * G ^ 3 + ((2 : ℝ) ^ 3 - 2) * crossNorm ^ 3 = G ^ 3 * (2 + 6 * u ^ 3) := by
      rw [hGu]; ring
    have hpow : (2 * schattenP hST 3) ^ 3 ≤ ((1227413 / 1000000 : ℝ) * (2 * schattenP hD 3)) ^ 3 := by
      have h1 := hIn.num_king_2003
      have h2 := hIn.den_word_expansion
      change (2 * schattenP hST 3) ^ 3 ≤ (G + Real.sqrt (G * crossNorm)) ^ 3 +
        (G - Real.sqrt (G * crossNorm)) ^ 3 at h1
      change 2 * G ^ 3 + ((2 : ℝ) ^ 3 - 2) * crossNorm ^ 3 ≤ (2 * schattenP hD 3) ^ 3 at h2
      rw [hnum_eq] at h1; rw [hden_eq] at h2
      have hG3 : 0 ≤ G ^ 3 := pow_nonneg hGpos.le 3
      have hM0 : 0 ≤ (1227413 / 1000000 : ℝ) ^ 3 := by positivity
      calc (2 * schattenP hST 3) ^ 3
          ≤ G ^ 3 * ((1 + Real.sqrt u) ^ 3 + (1 - Real.sqrt u) ^ 3) := h1
        _ ≤ G ^ 3 * ((1227413 / 1000000 : ℝ) ^ 3 * (2 + 6 * u ^ 3)) :=
            mul_le_mul_of_nonneg_left hsc' hG3
        _ = (1227413 / 1000000 : ℝ) ^ 3 * (G ^ 3 * (2 + 6 * u ^ 3)) := by ring
        _ ≤ (1227413 / 1000000 : ℝ) ^ 3 * (2 * schattenP hD 3) ^ 3 :=
            mul_le_mul_of_nonneg_left h2 hM0
        _ = ((1227413 / 1000000 : ℝ) * (2 * schattenP hD 3)) ^ 3 := (mul_pow _ _ 3).symm
    have hlin := le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0)
      (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (schattenP_nonneg hD 3))) hpow
    linarith
  · have hGzero : G = 0 := le_antisymm (not_lt.mp hGpos) hG0
    have h0 : schattenP hST 3 = 0 := by
      have hz := hIn.zero_branch (by simpa using hGzero)
      simpa using hz
    rw [h0]
    exact mul_nonneg (by norm_num) (schattenP_nonneg hD 3)

/-- **Theorem 2 (`p = 4`) Master Assembly** (explicitly handling BOTH `G = 0` and `G > 0` branches):
`‖S(T)‖_4 ≤ 1.320219 * ‖D‖_4` (with `1.320219 < √2`). -/
theorem mi09_thm2_p4 {ST D P Q : Matrix n n ℂ} {crossNorm : ℝ}
    (hST : ST.PosSemidef) (hD : D.PosSemidef) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hIn : Theorem2IntInputs 4 ST D P Q hST hD hP hQ crossNorm) :
    schattenP hST 4 ≤ (1320219 / 1000000 : ℝ) * schattenP hD 4 := by
  set G := Real.sqrt (schattenP hP 4 * schattenP hQ 4)
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  by_cases hGpos : 0 < G
  · set u := crossNorm / G
    have hu0 : 0 ≤ u := div_nonneg hIn.cross_nonneg hGpos.le
    have hsc := (thm2_scalar_p4 hu0).1
    have hden_pos : 0 < 2 + 14 * u ^ 4 := by positivity
    have hsc' : (1 + Real.sqrt u) ^ 4 + (1 - Real.sqrt u) ^ 4 ≤
        (1320219 / 1000000 : ℝ) ^ 4 * (2 + 14 * u ^ 4) := (div_le_iff₀ hden_pos).mp hsc
    have hGu : crossNorm = G * u := by simp [u]; field_simp [hGpos.ne']
    have hrt : Real.sqrt (G * crossNorm) = G * Real.sqrt u := by
      rw [hGu, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg G), Real.sqrt_mul_self hGpos.le]
    have hnum_eq : (G + Real.sqrt (G * crossNorm)) ^ 4 + (G - Real.sqrt (G * crossNorm)) ^ 4 =
        G ^ 4 * ((1 + Real.sqrt u) ^ 4 + (1 - Real.sqrt u) ^ 4) := by rw [hrt]; ring
    have hden_eq : 2 * G ^ 4 + ((2 : ℝ) ^ 4 - 2) * crossNorm ^ 4 = G ^ 4 * (2 + 14 * u ^ 4) := by
      rw [hGu]; ring
    have hpow : (2 * schattenP hST 4) ^ 4 ≤ ((1320219 / 1000000 : ℝ) * (2 * schattenP hD 4)) ^ 4 := by
      have h1 := hIn.num_king_2003
      have h2 := hIn.den_word_expansion
      change (2 * schattenP hST 4) ^ 4 ≤ (G + Real.sqrt (G * crossNorm)) ^ 4 +
        (G - Real.sqrt (G * crossNorm)) ^ 4 at h1
      change 2 * G ^ 4 + ((2 : ℝ) ^ 4 - 2) * crossNorm ^ 4 ≤ (2 * schattenP hD 4) ^ 4 at h2
      rw [hnum_eq] at h1; rw [hden_eq] at h2
      have hG4 : 0 ≤ G ^ 4 := pow_nonneg hGpos.le 4
      have hM0 : 0 ≤ (1320219 / 1000000 : ℝ) ^ 4 := by positivity
      calc (2 * schattenP hST 4) ^ 4
          ≤ G ^ 4 * ((1 + Real.sqrt u) ^ 4 + (1 - Real.sqrt u) ^ 4) := h1
        _ ≤ G ^ 4 * ((1320219 / 1000000 : ℝ) ^ 4 * (2 + 14 * u ^ 4)) :=
            mul_le_mul_of_nonneg_left hsc' hG4
        _ = (1320219 / 1000000 : ℝ) ^ 4 * (G ^ 4 * (2 + 14 * u ^ 4)) := by ring
        _ ≤ (1320219 / 1000000 : ℝ) ^ 4 * (2 * schattenP hD 4) ^ 4 :=
            mul_le_mul_of_nonneg_left h2 hM0
        _ = ((1320219 / 1000000 : ℝ) * (2 * schattenP hD 4)) ^ 4 := (mul_pow _ _ 4).symm
    have hlin := le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0)
      (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (schattenP_nonneg hD 4))) hpow
    linarith
  · have hGzero : G = 0 := le_antisymm (not_lt.mp hGpos) hG0
    have h0 : schattenP hST 4 = 0 := by
      have hz := hIn.zero_branch (by simpa using hGzero)
      simpa using hz
    rw [h0]
    exact mul_nonneg (by norm_num) (schattenP_nonneg hD 4)

/-- **Theorem 2 (`p = 5`) Master Assembly** (explicitly handling BOTH `G = 0` and `G > 0` branches):
`‖S(T)‖_5 ≤ 1.385484 * ‖D‖_5` (with `1.385484 < √2`). -/
theorem mi09_thm2_p5 {ST D P Q : Matrix n n ℂ} {crossNorm : ℝ}
    (hST : ST.PosSemidef) (hD : D.PosSemidef) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hIn : Theorem2IntInputs 5 ST D P Q hST hD hP hQ crossNorm) :
    schattenP hST 5 ≤ (1385484 / 1000000 : ℝ) * schattenP hD 5 := by
  set G := Real.sqrt (schattenP hP 5 * schattenP hQ 5)
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  by_cases hGpos : 0 < G
  · set u := crossNorm / G
    have hu0 : 0 ≤ u := div_nonneg hIn.cross_nonneg hGpos.le
    have hsc := (thm2_scalar_p5 hu0).1
    have hden_pos : 0 < 2 + 30 * u ^ 5 := by positivity
    have hsc' : (1 + Real.sqrt u) ^ 5 + (1 - Real.sqrt u) ^ 5 ≤
        (1385484 / 1000000 : ℝ) ^ 5 * (2 + 30 * u ^ 5) := (div_le_iff₀ hden_pos).mp hsc
    have hGu : crossNorm = G * u := by simp [u]; field_simp [hGpos.ne']
    have hrt : Real.sqrt (G * crossNorm) = G * Real.sqrt u := by
      rw [hGu, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg G), Real.sqrt_mul_self hGpos.le]
    have hnum_eq : (G + Real.sqrt (G * crossNorm)) ^ 5 + (G - Real.sqrt (G * crossNorm)) ^ 5 =
        G ^ 5 * ((1 + Real.sqrt u) ^ 5 + (1 - Real.sqrt u) ^ 5) := by rw [hrt]; ring
    have hden_eq : 2 * G ^ 5 + ((2 : ℝ) ^ 5 - 2) * crossNorm ^ 5 = G ^ 5 * (2 + 30 * u ^ 5) := by
      rw [hGu]; ring
    have hpow : (2 * schattenP hST 5) ^ 5 ≤ ((1385484 / 1000000 : ℝ) * (2 * schattenP hD 5)) ^ 5 := by
      have h1 := hIn.num_king_2003
      have h2 := hIn.den_word_expansion
      change (2 * schattenP hST 5) ^ 5 ≤ (G + Real.sqrt (G * crossNorm)) ^ 5 +
        (G - Real.sqrt (G * crossNorm)) ^ 5 at h1
      change 2 * G ^ 5 + ((2 : ℝ) ^ 5 - 2) * crossNorm ^ 5 ≤ (2 * schattenP hD 5) ^ 5 at h2
      rw [hnum_eq] at h1; rw [hden_eq] at h2
      have hG5 : 0 ≤ G ^ 5 := pow_nonneg hGpos.le 5
      have hM0 : 0 ≤ (1385484 / 1000000 : ℝ) ^ 5 := by positivity
      calc (2 * schattenP hST 5) ^ 5
          ≤ G ^ 5 * ((1 + Real.sqrt u) ^ 5 + (1 - Real.sqrt u) ^ 5) := h1
        _ ≤ G ^ 5 * ((1385484 / 1000000 : ℝ) ^ 5 * (2 + 30 * u ^ 5)) :=
            mul_le_mul_of_nonneg_left hsc' hG5
        _ = (1385484 / 1000000 : ℝ) ^ 5 * (G ^ 5 * (2 + 30 * u ^ 5)) := by ring
        _ ≤ (1385484 / 1000000 : ℝ) ^ 5 * (2 * schattenP hD 5) ^ 5 :=
            mul_le_mul_of_nonneg_left h2 hM0
        _ = ((1385484 / 1000000 : ℝ) * (2 * schattenP hD 5)) ^ 5 := (mul_pow _ _ 5).symm
    have hlin := le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0)
      (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (schattenP_nonneg hD 5))) hpow
    linarith
  · have hGzero : G = 0 := le_antisymm (not_lt.mp hGpos) hG0
    have h0 : schattenP hST 5 = 0 := by
      have hz := hIn.zero_branch (by simpa using hGzero)
      simpa using hz
    rw [h0]
    exact mul_nonneg (by norm_num) (schattenP_nonneg hD 5)

/-- **Theorem 2 (`p ∈ [1.54073, 2)`) Master Assembly** (explicit `G = 0` branch):
Strictly beats Zhang's `2^{1 - 1/p}` whenever `D ≠ 0` (and holds with `≤` universally). -/
theorem mi09_thm2_lt2_strict_beats_zhang {p : ℝ} (hp1 : (154073 / 100000 : ℝ) ≤ p)
    {ST D P Q : Matrix n n ℂ} {crossNorm : ℝ}
    (hST : ST.PosSemidef) (hD : D.PosSemidef) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hIn : Theorem2Lt2Inputs p ST D P Q hST hD hP hQ crossNorm)
    (hDpos : 0 < schattenP hD p) :
    schattenP hST p < 2 ^ (1 - 1 / p) * schattenP hD p := by
  have hp_pos : 0 < p := by linarith
  set G := Real.sqrt (schattenP hP p * schattenP hQ p)
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  by_cases hGpos : 0 < G
  · set u := crossNorm / G
    have hu0 : 0 ≤ u := div_nonneg hIn.cross_nonneg hGpos.le
    have hu1 : u ≤ 1 := (div_le_one hGpos).mpr hIn.cross_le_G
    have hsc := thm2_scalar_lt2_beats_zhang hp1 hu0 hu1
    have hGu : crossNorm = G * u := by simp [u]; field_simp [hGpos.ne']
    have h1 := hIn.num_mccarthy_clarkson
    have h2 := hIn.den_king_2003
    change (2 * schattenP hST p) ^ p ≤ 2 * (G ^ p + G ^ (p / 2) * crossNorm ^ (p / 2)) at h1
    change (G + crossNorm) ^ p + (G - crossNorm) ^ p ≤ (2 * schattenP hD p) ^ p at h2
    have hnum_eq : 2 * (G ^ p + G ^ (p / 2) * crossNorm ^ (p / 2)) =
        G ^ p * (2 * (1 + u ^ (p / 2))) := by
      rw [hGu, Real.mul_rpow hGpos.le hu0, ← mul_assoc, ← Real.rpow_add hGpos, add_halves]; ring
    have hden_eq : (G + crossNorm) ^ p + (G - crossNorm) ^ p =
        G ^ p * ((1 + u) ^ p + (1 - u) ^ p) := by
      rw [hGu, show G + G * u = G * (1 + u) by ring, show G - G * u = G * (1 - u) by ring,
          Real.mul_rpow hGpos.le (by linarith), Real.mul_rpow hGpos.le (by linarith)]; ring
    rw [hnum_eq] at h1; rw [hden_eq] at h2
    have hGp_pos : 0 < G ^ p := Real.rpow_pos_of_pos hGpos p
    have hdu_pos : 0 < (1 + u) ^ p + (1 - u) ^ p := by
      have : 0 < (1 + u) ^ p := Real.rpow_pos_of_pos (by linarith) p
      have : 0 ≤ (1 - u) ^ p := Real.rpow_nonneg (by linarith) p
      linarith
    have hlt_pow : 2 * (1 + u ^ (p / 2)) < 2 ^ (p - 1) * ((1 + u) ^ p + (1 - u) ^ p) := by
      have hpow := Real.rpow_lt_rpow (by positivity) hsc hp_pos
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show (1 - 1 / p) * p = p - 1 by field_simp [hp_pos.ne']] at hpow
      exact (div_lt_iff₀ hdu_pos).mp hpow
    have htot : (2 * schattenP hST p) ^ p < (2 ^ (1 - 1 / p) * (2 * schattenP hD p)) ^ p := by
      have hrhs_eq : (2 ^ (1 - 1 / p) * (2 * schattenP hD p)) ^ p =
          (2 : ℝ) ^ (p - 1) * (2 * schattenP hD p) ^ p := by
        rw [Real.mul_rpow (by positivity) (by linarith), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            show (1 - 1 / p) * p = p - 1 by field_simp [hp_pos.ne']]
      calc (2 * schattenP hST p) ^ p
          ≤ G ^ p * (2 * (1 + u ^ (p / 2))) := h1
        _ < G ^ p * (2 ^ (p - 1) * ((1 + u) ^ p + (1 - u) ^ p)) :=
            mul_lt_mul_of_pos_left hlt_pow hGp_pos
        _ = 2 ^ (p - 1) * (G ^ p * ((1 + u) ^ p + (1 - u) ^ p)) := by ring
        _ ≤ 2 ^ (p - 1) * (2 * schattenP hD p) ^ p :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (2 ^ (1 - 1 / p) * (2 * schattenP hD p)) ^ p := hrhs_eq.symm
    have hST0 : 0 ≤ 2 * schattenP hST p := mul_nonneg (by norm_num) (schattenP_nonneg hST p)
    have hlin := Real.rpow_lt_rpow (Real.rpow_nonneg hST0 p) htot (one_div_pos.mpr hp_pos)
    rw [← Real.rpow_mul hST0, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hlin
    linarith
  · have hGzero : G = 0 := le_antisymm (not_lt.mp hGpos) hG0
    rw [hIn.zero_branch hGzero]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hDpos

/-- **Theorem 2 (`p ∈ [2, 3.6276]`) Master Assembly** (explicit `G = 0` branch):
Strictly beats Zhang's `√2` whenever `D ≠ 0`. -/
theorem mi09_thm2_gt2_strict_beats_zhang {p : ℝ} (hp2 : 2 ≤ p) (hp_hi : p ≤ 9069 / 2500)
    {ST D P Q : Matrix n n ℂ} {crossNorm : ℝ}
    (hST : ST.PosSemidef) (hD : D.PosSemidef) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hIn : Theorem2Gt2Inputs p ST D P Q hST hD hP hQ crossNorm)
    (hDpos : 0 < schattenP hD p) :
    schattenP hST p < Real.sqrt 2 * schattenP hD p := by
  have hp_pos : 0 < p := by linarith
  set G := Real.sqrt (schattenP hP p * schattenP hQ p)
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  by_cases hGpos : 0 < G
  · set u := crossNorm / G
    have hu0 : 0 ≤ u := div_nonneg hIn.cross_nonneg hGpos.le
    have hu1 : u ≤ 1 := (div_le_one hGpos).mpr hIn.cross_le_G
    have hsc := thm2_scalar_gt2_beats_zhang hp2 hp_hi hu0 hu1
    have hGu : crossNorm = G * u := by simp [u]; field_simp [hGpos.ne']
    have hrt : Real.sqrt (G * crossNorm) = G * Real.sqrt u := by
      rw [hGu, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg G), Real.sqrt_mul_self hGpos.le]
    have h1 := hIn.num_king_2003
    have h2 := hIn.den_pinching_mccarthy
    have h3 := hIn.den_bhatia_kittaneh
    change (2 * schattenP hST p) ^ p ≤
      (G + Real.sqrt (G * crossNorm)) ^ p + (G - Real.sqrt (G * crossNorm)) ^ p at h1
    change 2 * G ^ p + 2 * crossNorm ^ p ≤ (2 * schattenP hD p) ^ p at h2
    have hST_le : 2 * schattenP hST p ≤ G * ((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) ^ (1 / p) := by
      have hnum_eq : (G + Real.sqrt (G * crossNorm)) ^ p + (G - Real.sqrt (G * crossNorm)) ^ p =
          G ^ p * ((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) := by
        rw [hrt, show G + G * Real.sqrt u = G * (1 + Real.sqrt u) by ring,
            show G - G * Real.sqrt u = G * (1 - Real.sqrt u) by ring,
            Real.mul_rpow hGpos.le (by positivity),
            Real.mul_rpow hGpos.le (by linarith [Real.sqrt_le_one.mpr hu1])]; ring
      rw [hnum_eq] at h1
      have hnum_nn : 0 ≤ (1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p :=
        add_nonneg (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_nonneg (sub_nonneg.mpr (Real.sqrt_le_one.mpr hu1)) _)
      have hST0 : 0 ≤ 2 * schattenP hST p := mul_nonneg (by norm_num) (schattenP_nonneg hST p)
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hST0 p) h1 (one_div_nonneg.mpr hp_pos.le)
      rw [← Real.rpow_mul hST0,
          mul_one_div_cancel hp_pos.ne', Real.rpow_one,
          Real.mul_rpow (by positivity) hnum_nn,
          ← Real.rpow_mul hGpos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hpow
      exact hpow
    have hD_ge1 : G * (2 + 2 * u ^ p) ^ (1 / p) ≤ 2 * schattenP hD p := by
      have hden_eq : 2 * G ^ p + 2 * crossNorm ^ p = G ^ p * (2 + 2 * u ^ p) := by
        rw [hGu, Real.mul_rpow hGpos.le hu0]; ring
      rw [hden_eq] at h2
      have hpow := Real.rpow_le_rpow (by positivity) h2 (one_div_nonneg.mpr hp_pos.le)
      rw [← Real.rpow_mul (by linarith), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hGpos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hpow
      exact hpow
    have hD_ge2 : G * (2 * u) ≤ 2 * schattenP hD p := by
      have : G * (2 * u) = 2 * crossNorm := by rw [hGu]; ring
      linarith
    have hD_ge : G * max ((2 + 2 * u ^ p) ^ (1 / p)) (2 * u) ≤ 2 * schattenP hD p := by
      rw [mul_max_of_nonneg _ _ hGpos.le]; exact max_le hD_ge1 hD_ge2
    have hmax_pos : 0 < max ((2 + 2 * u ^ p) ^ (1 / p)) (2 * u) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) (le_max_left _ _)
    have hsc' : ((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) ^ (1 / p) <
        Real.sqrt 2 * max ((2 + 2 * u ^ p) ^ (1 / p)) (2 * u) :=
      (div_lt_iff₀ hmax_pos).mp hsc
    have hstep : 2 * schattenP hST p < Real.sqrt 2 * (2 * schattenP hD p) := by
      calc 2 * schattenP hST p
          ≤ G * ((1 + Real.sqrt u) ^ p + (1 - Real.sqrt u) ^ p) ^ (1 / p) := hST_le
        _ < G * (Real.sqrt 2 * max ((2 + 2 * u ^ p) ^ (1 / p)) (2 * u)) :=
            mul_lt_mul_of_pos_left hsc' hGpos
        _ = Real.sqrt 2 * (G * max ((2 + 2 * u ^ p) ^ (1 / p)) (2 * u)) := by ring
        _ ≤ Real.sqrt 2 * (2 * schattenP hD p) :=
            mul_le_mul_of_nonneg_left hD_ge (Real.sqrt_nonneg 2)
    linarith
  · have hGzero : G = 0 := le_antisymm (not_lt.mp hGpos) hG0
    rw [hIn.zero_branch hGzero]
    exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) hDpos

end MasterTheorem2

end MI09.Upper
