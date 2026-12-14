module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# MI-09 (Bourin–Zhang Problem 7.14 / Zhang Problem 1.17):
# Module 2 — Fixed-Dimension All-`p` Lower Bounds, Strict Parity Monotonicity (Theorem 3C),
# and Analytic Dimension-3 Pitchfork Bifurcation (Theorem 3E)

## Prior-Art Attribution (Explicit, Honest Framing)
* **Yi Yu (NYU)** (`doi:10.5281/zenodo.24658455`, Nov 29, 2026) proved the tighter universal
  Frobenius bound `c_2^{sym} ≤ 1.047488... < 419/400`, exact `n = 4` quartic `C_4`, and
  rational `n = 4, 6` `m = 2` Frobenius witnesses.
* **Carptopus** (`doi:10.5281/zenodo.23395582`, Oct 15, 2026) established the balanced
  block-PSD cone equivalence (Prop. 2.1) and `p`-dependent beats of `L_p` on `(1, 2)`
  using growing dimensions `n(p)` and `m(p)`.
* **Hernandez** (Dec 1, 2026) established the exact `n = 2` constants for all `p` and the
  `n ≥ 3` lower bound `L_p = (2^{(p-3)/2} + 2^{-(p+1)/2})^{1/p}`.
* **T. Zhang** (`arXiv:2603.01046` Prob. 1.17) and **J.-C. Bourin & T. Zhang**
  (`arXiv:2610.30538` Prob. 7.14) formulated the canonical arithmetic symmetric modulus problem.

## Genuinely Novel Results Formalized Unconditionally in This Module (ZERO External Hypotheses!)
1. **Theorem 3C Part 1 (`mi09_thm3C_dim5_beats_hernandez`):** At FIXED dimension `n = 5` and
   FIXED `m = 2` real matrices, an explicit pair `(A₁, A₂) : Matrix (Fin 5) (Fin 5) ℂ` strictly
   beats Hernandez's `L_p` for EVERY finite `p ∈ (1, ∞)`.
2. **Theorem 3C Part 2 (`mi09_thm3C_parity_strict_mono`):** Complete strict parity
   monotonicity `K_p^{(n+2)} > K_p^{(n)}` for EVERY `n ≥ 3` and EVERY `p ∈ (1, ∞)`
   (compactness on `stdSimplex`, base cases `K_p^{(3)} > 1` and
   `K_p^{(4)} > 1`, unified elimination of `v*_0 = 0 ∨ v*_{n-2} = 0`, and closed-form
   tail-padding perturbation).
3. **Theorem 3E (`mi09_thm3E_pitchfork_unique_threshold`, `mi09_thm3E_dim3_beats_hernandez_all_lt_pstar`,
   `mi09_thm3E_dim3_witness_p_five_fourths`):** Full analytic proof
   that the `n = 3, m = 2` rank-1 pitchfork bifurcation function `g(p)` has a UNIQUE root
   `p_* ∈ (1.4154, 1.4155)` on `(1, ∞)`, is strictly positive on `(1, p_*)` and strictly negative
   on `(p_*, ∞)`, yielding strict beats of `L_p` in `n = 3, m = 2` for ALL `p ∈ (1, p_*)`, plus
   an explicit concrete `3 × 3` rank-1 witness at `p = 5/4`.
-/

open scoped Matrix ComplexOrder
open Matrix Real

namespace MI09.Lower

/-! ## Part 1: Canonical PSD Square Root, Symmetric Modulus, Schatten-`p`, & Diagonal Spectrum -/

section CanonicalMatrixTheory

variable {n : Type*} [Fintype n] [DecidableEq n]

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

/-- Canonical PSD square root via spectral decomposition. -/
noncomputable def psdSqrt {H : Matrix n n ℂ} (hH : H.PosSemidef) : Matrix n n ℂ :=
  (hH.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
    diagonal (fun i => ((Real.sqrt (hH.isHermitian.eigenvalues i) : ℝ) : ℂ)) *
    (star hH.isHermitian.eigenvectorUnitary : Matrix n n ℂ)

lemma psdSqrt_posSemidef {H : Matrix n n ℂ} (hH : H.PosSemidef) :
    (psdSqrt hH).PosSemidef :=
  conj_diag_posSemidef_real _ _ fun _ => Real.sqrt_nonneg _

lemma psdSqrt_mul_self {H : Matrix n n ℂ} (hH : H.PosSemidef) :
    psdSqrt hH * psdSqrt hH = H := by
  unfold psdSqrt
  rw [conj_diag_mul]
  have hd : diagonal (fun i =>
      ((Real.sqrt (hH.isHermitian.eigenvalues i) : ℝ) : ℂ) *
      ((Real.sqrt (hH.isHermitian.eigenvalues i) : ℝ) : ℂ)) =
      diagonal (fun i => (hH.isHermitian.eigenvalues i : ℂ)) := by
    apply congrArg diagonal; funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (posSemidef_eigenvalues_nonneg hH i)]
  rw [hd]
  exact (psd_spectral hH).symm

/-- Uniqueness of PSD square roots: `A ≥ 0, B ≥ 0, A^2 = B^2 ⇒ A = B`. -/
theorem psd_sq_eq_imp_eq {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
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

lemma psdSqrt_eq_of_sq {H S : Matrix n n ℂ} (hH : H.PosSemidef) (hS : S.PosSemidef)
    (hsq : S * S = H) : psdSqrt hH = S :=
  psd_sq_eq_imp_eq (psdSqrt_posSemidef hH) hS (by rw [psdSqrt_mul_self hH, hsq])

/-- Canonical arithmetic symmetric modulus `S(A) = (1/2) (|A| + |A^*|)`. -/
noncomputable def symModulus (A : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 / 2 : ℂ) • (psdSqrt (Matrix.posSemidef_conjTranspose_mul_self A) +
    psdSqrt (Matrix.posSemidef_self_mul_conjTranspose A))

lemma symModulus_posSemidef (A : Matrix n n ℂ) : (symModulus A).PosSemidef := by
  unfold symModulus
  have hsum := (psdSqrt_posSemidef (Matrix.posSemidef_conjTranspose_mul_self A)).add
    (psdSqrt_posSemidef (Matrix.posSemidef_self_mul_conjTranspose A))
  have hsmul := hsum.smul (a := (1 / 2 : ℝ)) (by norm_num)
  have hEq : (1 / 2 : ℂ) • (psdSqrt (Matrix.posSemidef_conjTranspose_mul_self A) +
      psdSqrt (Matrix.posSemidef_self_mul_conjTranspose A)) =
      (1 / 2 : ℝ) • (psdSqrt (Matrix.posSemidef_conjTranspose_mul_self A) +
      psdSqrt (Matrix.posSemidef_self_mul_conjTranspose A)) := by
    ext i j; simp [Complex.real_smul]; ring
  rw [hEq]
  exact hsmul

lemma symModulus_add_posSemidef (A₁ A₂ : Matrix n n ℂ) :
    (symModulus A₁ + symModulus A₂).PosSemidef :=
  (symModulus_posSemidef A₁).add (symModulus_posSemidef A₂)

/-- Schatten-`p` norm `p`-th power `‖H‖_p^p = ∑ i, (λ_i(H))^p` for complex PSD `H`. -/
noncomputable def schattenPPow {H : Matrix n n ℂ} (hH : H.PosSemidef) (p : ℝ) : ℝ :=
  ∑ i : n, (hH.isHermitian.eigenvalues i) ^ p

/-- Schatten-`p` norm `‖H‖_p = (∑ i, (λ_i(H))^p)^{1/p}` for complex PSD `H`. -/
noncomputable def schattenP {H : Matrix n n ℂ} (hH : H.PosSemidef) (p : ℝ) : ℝ :=
  (schattenPPow hH p) ^ (1 / p)

lemma schattenPPow_nonneg {H : Matrix n n ℂ} (hH : H.PosSemidef) (p : ℝ) :
    0 ≤ schattenPPow hH p :=
  Finset.sum_nonneg fun i _ => Real.rpow_nonneg (posSemidef_eigenvalues_nonneg hH i) p

lemma schattenP_nonneg {H : Matrix n n ℂ} (hH : H.PosSemidef) (p : ℝ) :
    0 ≤ schattenP hH p :=
  Real.rpow_nonneg (schattenPPow_nonneg hH p) _

omit [Fintype n] in
/-- Real-diagonal complex matrix with nonnegative entries is PSD. -/
lemma diagonal_ofReal_posSemidef {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal (fun i => (d i : ℂ))).PosSemidef := by
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  exact Complex.le_def.mpr ⟨by simp [hd i], by simp⟩

/-- **Canonical Diagonal Schatten-`p` Formula:** For any real-diagonal complex PSD matrix
`H = diagonal (ofReal ∘ d)` with `d i ≥ 0`, `‖H‖_p^p = ∑ i, (d i)^p` for EVERY real `p`! -/
theorem schattenPPow_diagonal {H : Matrix n n ℂ} (hH : H.PosSemidef) {d : n → ℝ}
    (hHeq : H = Matrix.diagonal (fun i => (d i : ℂ))) (p : ℝ) :
    schattenPPow hH p = ∑ i : n, (d i) ^ p := by
  set U := hH.isHermitian.eigenvectorUnitary
  set eig := hH.isHermitian.eigenvalues
  set Λ : Matrix n n ℂ := Matrix.diagonal (fun i => (eig i : ℂ))
  have hUhU : (star U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
  have hspec : H = (U : Matrix n n ℂ) * Λ * (star U : Matrix n n ℂ) := psd_spectral hH
  have hchar : (Matrix.diagonal (fun i => (d i : ℂ))).charpoly = Λ.charpoly := by
    calc (Matrix.diagonal (fun i => (d i : ℂ))).charpoly
        = H.charpoly := by rw [← hHeq]
      _ = (((U : Matrix n n ℂ) * Λ) * (star U : Matrix n n ℂ)).charpoly := by rw [hspec]
      _ = ((star U : Matrix n n ℂ) * ((U : Matrix n n ℂ) * Λ)).charpoly := Matrix.charpoly_mul_comm _ _
      _ = (((star U : Matrix n n ℂ) * (U : Matrix n n ℂ)) * Λ).charpoly := by rw [Matrix.mul_assoc]
      _ = Λ.charpoly := by rw [hUhU, Matrix.one_mul]
  rw [Matrix.charpoly_diagonal, Matrix.charpoly_diagonal] at hchar
  have hne_d : (∏ i : n, (Polynomial.X - Polynomial.C (d i : ℂ))) ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)).ne_zero
  have hne_e : (∏ i : n, (Polynomial.X - Polynomial.C (eig i : ℂ))) ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)).ne_zero
  have hroots := congrArg Polynomial.roots hchar
  rw [Polynomial.roots_prod _ _ hne_d, Polynomial.roots_prod _ _ hne_e] at hroots
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hroots
  have hre := congrArg (Multiset.map Complex.re) hroots
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at hre
  have hpow := congrArg (fun m : Multiset ℝ => (m.map (fun x => x ^ p)).sum) hre
  simp only [Multiset.map_map, Function.comp_def] at hpow
  unfold schattenPPow
  exact hpow.symm

/-- Real rank-1 outer product `u v^T` embedded in `Matrix n n ℂ`. -/
def realRank1 (u v : n → ℝ) : Matrix n n ℂ :=
  Matrix.of fun i j => ((u i * v j : ℝ) : ℂ)

omit [Fintype n] [DecidableEq n] in
lemma realRank1_conjTranspose (u v : n → ℝ) :
    (realRank1 u v)ᴴ = realRank1 v u := by
  ext i j
  simp [realRank1, Matrix.conjTranspose_apply, mul_comm]

omit [DecidableEq n] in
lemma realRank1_mul (u₁ v₁ u₂ v₂ : n → ℝ) :
    realRank1 u₁ v₁ * realRank1 u₂ v₂ =
      ((∑ k : n, v₁ k * u₂ k : ℝ) : ℂ) • realRank1 u₁ v₂ := by
  ext i j
  simp only [realRank1, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

omit [Fintype n] [DecidableEq n] in
lemma realRank1_self_posSemidef (u : n → ℝ) : (realRank1 u u).PosSemidef := by
  refine ⟨realRank1_conjTranspose u u, fun x => ?_⟩
  have hval : (x.sum fun i xi => x.sum fun j xj => star xi * realRank1 u u i j * xj) =
      star (x.sum fun i xi => (u i : ℂ) * xi) * (x.sum fun j xj => (u j : ℂ) * xj) := by
    simp only [Finsupp.sum, realRank1, Matrix.of_apply, star_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; simp [star_mul']; ring
  rw [hval]
  exact star_mul_self_nonneg _

/-- Exact symmetric modulus of a sum of two orthogonal balanced real rank-1 components:
if `u₁ ⊥ u₂`, `v₁ ⊥ v₂`, `‖u₁‖² = ‖v₁‖²`, and `‖u₂‖² = ‖v₂‖²`, then for
`A = realRank1 u₁ v₁ + realRank1 u₂ v₂`,
`symModulus A = (1/2) • (realRank1 v₁ v₁ + realRank1 v₂ v₂ + realRank1 u₁ u₁ + realRank1 u₂ u₂)`! -/
lemma symModulus_orth_pair {u₁ v₁ u₂ v₂ : n → ℝ}
    (hu_orth : ∑ k : n, u₁ k * u₂ k = 0)
    (hv_orth : ∑ k : n, v₁ k * v₂ k = 0)
    (h1 : ∑ k : n, u₁ k * u₁ k = ∑ k : n, v₁ k * v₁ k)
    (h2 : ∑ k : n, u₂ k * u₂ k = ∑ k : n, v₂ k * v₂ k) :
    symModulus (realRank1 u₁ v₁ + realRank1 u₂ v₂) =
      (1 / 2 : ℂ) • (realRank1 v₁ v₁ + realRank1 v₂ v₂ +
        realRank1 u₁ u₁ + realRank1 u₂ u₂) := by
  set A := realRank1 u₁ v₁ + realRank1 u₂ v₂
  have hu_orth' : ∑ k : n, u₂ k * u₁ k = 0 := by
    rw [← hu_orth]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hv_orth' : ∑ k : n, v₂ k * v₁ k = 0 := by
    rw [← hv_orth]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hR_psd : (realRank1 v₁ v₁ + realRank1 v₂ v₂).PosSemidef :=
    (realRank1_self_posSemidef v₁).add (realRank1_self_posSemidef v₂)
  have hL_psd : (realRank1 u₁ u₁ + realRank1 u₂ u₂).PosSemidef :=
    (realRank1_self_posSemidef u₁).add (realRank1_self_posSemidef u₂)
  have hR_sq : (realRank1 v₁ v₁ + realRank1 v₂ v₂) * (realRank1 v₁ v₁ + realRank1 v₂ v₂) =
      Aᴴ * A := by
    have hAh : Aᴴ = realRank1 v₁ u₁ + realRank1 v₂ u₂ := by
      simp [A, Matrix.conjTranspose_add, realRank1_conjTranspose]
    rw [hAh, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [realRank1_mul, hu_orth, hu_orth', hv_orth, hv_orth', h1, h2,
      Complex.ofReal_zero, zero_smul, add_zero, zero_add]
  have hL_sq : (realRank1 u₁ u₁ + realRank1 u₂ u₂) * (realRank1 u₁ u₁ + realRank1 u₂ u₂) =
      A * Aᴴ := by
    have hAh : Aᴴ = realRank1 v₁ u₁ + realRank1 v₂ u₂ := by
      simp [A, Matrix.conjTranspose_add, realRank1_conjTranspose]
    rw [hAh, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [realRank1_mul, hu_orth, hu_orth', hv_orth, hv_orth', h1, h2,
      Complex.ofReal_zero, zero_smul, add_zero, zero_add]
  unfold symModulus
  rw [psdSqrt_eq_of_sq (Matrix.posSemidef_conjTranspose_mul_self A) hR_psd hR_sq,
      psdSqrt_eq_of_sq (Matrix.posSemidef_self_mul_conjTranspose A) hL_psd hL_sq,
      ← add_assoc]

end CanonicalMatrixTheory

/-! ## Part 2: Elementary `rpow` Perturbation Lemma & Theorem 3C Part 1 (Fixed `n = 5, m = 2`) -/

section TailPaddingAndDim5

/-- Tangent lower bound for convex `t ↦ t^p` (`p ≥ 1`, `c > 0`, `h ≥ 0`):
`c^p + p * c^{p-1} * h ≤ (c + h)^p`. -/
lemma rpow_add_ge_linear {p c h : ℝ} (hp : 1 ≤ p) (hc : 0 < c) (hh : 0 ≤ h) :
    c ^ p + p * c ^ (p - 1) * h ≤ (c + h) ^ p := by
  rcases eq_or_lt_of_le hh with rfl | hhpos
  · simp
  · have hcont : ContinuousOn (fun x : ℝ => x ^ p) (Set.Icc c (c + h)) :=
      fun x hx => (Real.continuousAt_rpow_const x p (Or.inl (lt_of_lt_of_le hc hx.1).ne')).continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo c (c + h), HasDerivAt (fun y : ℝ => y ^ p) (p * x ^ (p - 1)) x :=
      fun x hx => Real.hasDerivAt_rpow_const (Or.inl (lt_trans hc hx.1).ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y ^ p)
      (fun x => p * x ^ (p - 1)) (by linarith : c < c + h) hcont hderiv
    have hξ_ge : c ^ (p - 1) ≤ ξ ^ (p - 1) :=
      Real.rpow_le_rpow hc.le hξ.1.le (by linarith)
    have heq : (c + h) ^ p - c ^ p = p * ξ ^ (p - 1) * h := by
      have hne : (c + h) - c ≠ 0 := by linarith
      rw [eq_div_iff hne] at hslope; linarith
    have hbd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_ge (by linarith : 0 ≤ p)) hhpos.le
    linarith

/-- MVT upper bound for convex `t ↦ t^p` (`p ≥ 1`, `v > 0`, `h ≥ 0`):
`(v + h)^p - v^p ≤ p * (v + h)^{p-1} * h`. -/
lemma rpow_add_sub_le_linear {p v h : ℝ} (hp : 1 ≤ p) (hv : 0 < v) (hh : 0 ≤ h) :
    (v + h) ^ p - v ^ p ≤ p * (v + h) ^ (p - 1) * h := by
  rcases eq_or_lt_of_le hh with rfl | hhpos
  · simp
  · have hcont : ContinuousOn (fun x : ℝ => x ^ p) (Set.Icc v (v + h)) :=
      fun x hx => (Real.continuousAt_rpow_const x p (Or.inl (lt_of_lt_of_le hv hx.1).ne')).continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo v (v + h), HasDerivAt (fun y : ℝ => y ^ p) (p * x ^ (p - 1)) x :=
      fun x hx => Real.hasDerivAt_rpow_const (Or.inl (lt_trans hv hx.1).ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y ^ p)
      (fun x => p * x ^ (p - 1)) (by linarith : v < v + h) hcont hderiv
    have hξ_le : ξ ^ (p - 1) ≤ (v + h) ^ (p - 1) :=
      Real.rpow_le_rpow (lt_trans hv hξ.1).le hξ.2.le (by linarith)
    have heq : (v + h) ^ p - v ^ p = p * ξ ^ (p - 1) * h := by
      have hne : (v + h) - v ≠ 0 := by linarith
      rw [eq_div_iff hne] at hslope; linarith
    have hbd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_le (by linarith : 0 ≤ p)) hhpos.le
    linarith

/-- **Universal Explicit-`δ` Tail-Padding Increment Lemma** (ZERO `Filter.Tendsto`!):
For ANY `p > 1`, `M > 0`, `v0 > 0`, `c0 > 0`, there exist explicit `t > 0` and `δ > 0` such that
`M * (2 * (t^2 * δ)^p + 2 * ((v0 + δ)^p - v0^p)) < 2 * (t * δ)^p + 2 * ((c0 + t * δ)^p - c0^p)`. -/
lemma tail_pad_strict_gt {p M v0 c0 : ℝ} (hp : 1 < p) (hM : 0 < M) (hv0 : 0 < v0) (hc0 : 0 < c0) :
    ∃ t δ : ℝ, 0 < t ∧ 0 < δ ∧
      M * (2 * (t ^ 2 * δ) ^ p + 2 * ((v0 + δ) ^ p - v0 ^ p)) <
        2 * (t * δ) ^ p + 2 * ((c0 + t * δ) ^ p - c0 ^ p) := by
  have hp1 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  set t : ℝ := 2 * M * (v0 / c0) ^ (p - 1)
  have ht : 0 < t := mul_pos (mul_pos (by norm_num) hM) (Real.rpow_pos_of_pos (div_pos hv0 hc0) _)
  set r32 : ℝ := (3 / 2 : ℝ) ^ (1 / (p - 1))
  have hr32_gt : 1 < r32 := by
    have : (1 : ℝ) ^ (1 / (p - 1)) < (3 / 2 : ℝ) ^ (1 / (p - 1)) :=
      Real.rpow_lt_rpow (by norm_num) (by norm_num) (one_div_pos.mpr hp1)
    simpa [r32] using this
  set δ1 : ℝ := v0 * (r32 - 1)
  have hδ1 : 0 < δ1 := mul_pos hv0 (by linarith)
  set δ2 : ℝ := (p * v0 ^ (p - 1) / (4 * t ^ (2 * p))) ^ (1 / (p - 1))
  have ht2p : 0 < t ^ (2 * p) := Real.rpow_pos_of_pos ht _
  have hv0p1 : 0 < v0 ^ (p - 1) := Real.rpow_pos_of_pos hv0 _
  have hδ2 : 0 < δ2 := Real.rpow_pos_of_pos (div_pos (mul_pos hp0 hv0p1) (mul_pos (by norm_num) ht2p)) _
  set δ : ℝ := min δ1 δ2
  have hδ : 0 < δ := lt_min hδ1 hδ2
  refine ⟨t, δ, ht, hδ, ?_⟩
  -- 1. Lower bound on numerator increment: ≥ 2 * (2 * M * p * v0^{p-1} * δ)
  have hnum_ge : 2 * (2 * M * p * v0 ^ (p - 1) * δ) ≤
      2 * (t * δ) ^ p + 2 * ((c0 + t * δ) ^ p - c0 ^ p) := by
    have htan := rpow_add_ge_linear hp.le hc0 (mul_pos ht hδ).le
    have hct : c0 ^ (p - 1) * t = 2 * M * v0 ^ (p - 1) := by
      simp only [t]
      rw [Real.div_rpow hv0.le hc0.le]
      have hcp : c0 ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hc0 _).ne'
      field_simp [hcp]
    have hlin : 2 * M * p * v0 ^ (p - 1) * δ ≤ (c0 + t * δ) ^ p - c0 ^ p := by
      have : p * c0 ^ (p - 1) * (t * δ) = 2 * M * p * v0 ^ (p - 1) * δ := by
        calc p * c0 ^ (p - 1) * (t * δ) = p * (c0 ^ (p - 1) * t) * δ := by ring
          _ = p * (2 * M * v0 ^ (p - 1)) * δ := by rw [hct]
          _ = 2 * M * p * v0 ^ (p - 1) * δ := by ring
      linarith
    have htd : 0 ≤ (t * δ) ^ p := Real.rpow_nonneg (mul_pos ht hδ).le p
    linarith
  -- 2. Upper bound on (v0 + δ)^p - v0^p ≤ (3/2) * p * v0^{p-1} * δ
  have hden1 : (v0 + δ) ^ p - v0 ^ p ≤ (3 / 2 : ℝ) * p * v0 ^ (p - 1) * δ := by
    have hmvt := rpow_add_sub_le_linear hp.le hv0 hδ.le
    have hle1 : v0 + δ ≤ v0 * r32 := by
      have : δ ≤ δ1 := min_le_left _ _
      simp only [δ1] at this; linarith
    have hpow : (v0 + δ) ^ (p - 1) ≤ (3 / 2 : ℝ) * v0 ^ (p - 1) := by
      calc (v0 + δ) ^ (p - 1)
          ≤ (v0 * r32) ^ (p - 1) := Real.rpow_le_rpow (by linarith) hle1 hp1.le
        _ = v0 ^ (p - 1) * r32 ^ (p - 1) := Real.mul_rpow hv0.le (by linarith)
        _ = v0 ^ (p - 1) * (3 / 2 : ℝ) := by
            rw [show r32 ^ (p - 1) = 3 / 2 by
              simp only [r32]; rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hp1.ne', Real.rpow_one]]
        _ = (3 / 2 : ℝ) * v0 ^ (p - 1) := by ring
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hp0.le) hδ.le
    linarith
  -- 3. Upper bound on (t^2 * δ)^p ≤ (1/4) * p * v0^{p-1} * δ
  have hden2 : (t ^ 2 * δ) ^ p ≤ (1 / 4 : ℝ) * p * v0 ^ (p - 1) * δ := by
    have hle2 : δ ^ (p - 1) ≤ p * v0 ^ (p - 1) / (4 * t ^ (2 * p)) := by
      calc δ ^ (p - 1) ≤ δ2 ^ (p - 1) := Real.rpow_le_rpow hδ.le (min_le_right _ _) hp1.le
        _ = p * v0 ^ (p - 1) / (4 * t ^ (2 * p)) := by
            simp only [δ2]
            rw [← Real.rpow_mul (div_nonneg (mul_nonneg hp0.le hv0p1.le) (mul_nonneg (by norm_num) ht2p.le)),
                one_div_mul_cancel hp1.ne', Real.rpow_one]
    have hrew : (t ^ 2 * δ) ^ p = t ^ (2 * p) * δ ^ (p - 1) * δ := by
      rw [Real.mul_rpow (sq_nonneg t) hδ.le,
          show (t ^ 2) ^ p = t ^ (2 * p) by
            rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]; norm_num,
          show δ ^ p = δ ^ (p - 1) * δ by
            rw [← Real.rpow_add_one hδ.ne', sub_add_cancel]]
      ring
    rw [hrew]
    have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle2 ht2p.le) hδ.le
    have hsimp : t ^ (2 * p) * (p * v0 ^ (p - 1) / (4 * t ^ (2 * p))) * δ =
        (1 / 4 : ℝ) * p * v0 ^ (p - 1) * δ := by
      field_simp [ht2p.ne']
    linarith
  -- 4. Combine: M * (2*(1/4 + 3/2)*...) = (7/2)*M*p*v0^{p-1}*δ < 4*M*p*v0^{p-1}*δ
  have hpos : 0 < M * p * v0 ^ (p - 1) * δ := mul_pos (mul_pos (mul_pos hM hp0) hv0p1) hδ
  have hden_tot : M * (2 * (t ^ 2 * δ) ^ p + 2 * ((v0 + δ) ^ p - v0 ^ p)) ≤
      (7 / 2 : ℝ) * (M * p * v0 ^ (p - 1) * δ) := by
    have hsum : 2 * (t ^ 2 * δ) ^ p + 2 * ((v0 + δ) ^ p - v0 ^ p) ≤
        (7 / 2 : ℝ) * (p * v0 ^ (p - 1) * δ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hM.le
    linarith
  linarith

/-- Hernandez's `n ≥ 3` symmetric lower bound `p`-th power: `L_p^p = 2^{(p-3)/2} + 2^{-(p+1)/2}`. -/
noncomputable def hernandezLP_pow (p : ℝ) : ℝ :=
  (2 : ℝ) ^ ((p - 3) / 2) + (2 : ℝ) ^ (-(p + 1) / 2)

/-- Hernandez's `n ≥ 3` symmetric lower bound `L_p = (2^{(p-3)/2} + 2^{-(p+1)/2})^{1/p}`. -/
noncomputable def hernandezLP (p : ℝ) : ℝ :=
  (hernandezLP_pow p) ^ (1 / p)

lemma hernandezLP_pow_pos (p : ℝ) : 0 < hernandezLP_pow p :=
  add_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)

/-- Hernandez's `L_p^p > 1` for every `p > 1` (by AM-GM on `x = 2^{(p-1)/2} > 1`). -/
lemma hernandezLP_pow_gt_one {p : ℝ} (hp : 1 < p) : 1 < hernandezLP_pow p := by
  set x : ℝ := (2 : ℝ) ^ ((p - 1) / 2)
  have hx1 : 1 < x := by
    have : (2 : ℝ) ^ (0 : ℝ) < (2 : ℝ) ^ ((p - 1) / 2) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    simpa [x] using this
  have hrew : hernandezLP_pow p = (x + x⁻¹) / 2 := by
    unfold hernandezLP_pow
    have h1 : (2 : ℝ) ^ ((p - 3) / 2) = x / 2 := by
      simp only [x]
      rw [show (p - 3) / 2 = (p - 1) / 2 - 1 by ring, Real.rpow_sub (by norm_num), Real.rpow_one]
    have h2 : (2 : ℝ) ^ (-(p + 1) / 2) = x⁻¹ / 2 := by
      simp only [x]
      rw [show -(p + 1) / 2 = -((p - 1) / 2) - 1 by ring, Real.rpow_sub (by norm_num),
          Real.rpow_one, Real.rpow_neg (by norm_num)]
    rw [h1, h2]; ring
  rw [hrew]
  have hxpos : 0 < x := by linarith
  have hsq : 0 < (x - 1) ^ 2 := sq_pos_of_pos (by linarith)
  have hmul : 2 * x < x ^ 2 + 1 := by linarith
  have hdiv : 2 < x + x⁻¹ := by
    have h1 : 2 < (x ^ 2 + 1) / x := (lt_div_iff₀ hxpos).mpr hmul
    have h2 : (x ^ 2 + 1) / x = x + x⁻¹ := by field_simp [hxpos.ne']
    linarith
  linarith

/-- Exact `n = 3` balance identity at `a = 2^{(1 - 1/p)/2}`:
`2 a^p + (2 a)^p = L_p^p * (2 (a^2)^p + 2^p)`. -/
lemma hernandez_balance_eq {p : ℝ} (hp : 0 < p) :
    let a : ℝ := (2 : ℝ) ^ ((1 - 1 / p) / 2)
    2 * a ^ p + (2 * a) ^ p = hernandezLP_pow p * (2 * (a ^ 2) ^ p + (2 : ℝ) ^ p) := by
  intro a
  have ha0 : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
  have hap : a ^ p = (2 : ℝ) ^ ((p - 1) / 2) := by
    simp only [a, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; field_simp [hp.ne']
  have ha2p : (a ^ 2) ^ p = (2 : ℝ) ^ (p - 1) := by
    rw [show (a ^ 2) ^ p = (a ^ p) ^ (2 : ℕ) by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha0, ← Real.rpow_natCast (a ^ p) 2,
          ← Real.rpow_mul ha0, mul_comm]]
    rw [hap, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  have hden : 2 * (a ^ 2) ^ p + (2 : ℝ) ^ p = (2 : ℝ) ^ (p + 1) := by
    rw [ha2p, show (2 : ℝ) * (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p by
      rw [← Real.rpow_one_add' (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 1 + (p - 1) ≠ 0)]
      · congr 1; ring]
    rw [show (2 : ℝ) ^ p + (2 : ℝ) ^ p = (2 : ℝ) ^ p * 2 by ring,
        ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
  rw [hden, Real.mul_rpow (by norm_num) ha0, hap]
  unfold hernandezLP_pow
  rw [add_mul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have he1 : (p - 3) / 2 + (p + 1) = p + (p - 1) / 2 := by ring
  have he2 : -(p + 1) / 2 + (p + 1) = 1 + (p - 1) / 2 := by ring
  rw [he1, he2, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  ring

/-- Explicit `5 × 5` two-matrix witness `(wit5A1, wit5A2)` for Theorem 3C (`m = 2`, ALL `p > 1`). -/
noncomputable def wit5_u1p (t δ : ℝ) : Fin 5 → ℝ := ![t * Real.sqrt δ, 0, 0, Real.sqrt δ, 0]
noncomputable def wit5_u1m (t δ : ℝ) : Fin 5 → ℝ := ![t * Real.sqrt δ, 0, 0, -Real.sqrt δ, 0]
noncomputable def wit5_v1p (t δ : ℝ) : Fin 5 → ℝ := ![0, Real.sqrt δ, 0, 0, t * Real.sqrt δ]
noncomputable def wit5_v1m (t δ : ℝ) : Fin 5 → ℝ := ![0, Real.sqrt δ, 0, 0, -t * Real.sqrt δ]
def wit5_u2p (a : ℝ) : Fin 5 → ℝ := ![0, a, 1, 0, 0]
def wit5_u2m (a : ℝ) : Fin 5 → ℝ := ![0, a, -1, 0, 0]
def wit5_v2p (a : ℝ) : Fin 5 → ℝ := ![0, 0, 1, a, 0]
def wit5_v2m (a : ℝ) : Fin 5 → ℝ := ![0, 0, 1, -a, 0]

noncomputable def wit5A1 (a t δ : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  realRank1 (wit5_u1p t δ) (wit5_v1p t δ) + realRank1 (wit5_u2p a) (wit5_v2p a)

noncomputable def wit5A2 (a t δ : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  realRank1 (wit5_u1m t δ) (wit5_v1m t δ) + realRank1 (wit5_u2m a) (wit5_v2m a)

lemma wit5_sum_symModulus {a t δ : ℝ} (hδ : 0 ≤ δ) :
    symModulus (wit5A1 a t δ) + symModulus (wit5A2 a t δ) =
      Matrix.diagonal (fun i : Fin 5 => ((![t ^ 2 * δ, a ^ 2 + δ, 2, a ^ 2 + δ, t ^ 2 * δ] i : ℝ) : ℂ)) := by
  have hS1 : symModulus (wit5A1 a t δ) =
      (1 / 2 : ℂ) • (realRank1 (wit5_v1p t δ) (wit5_v1p t δ) + realRank1 (wit5_v2p a) (wit5_v2p a) +
        realRank1 (wit5_u1p t δ) (wit5_u1p t δ) + realRank1 (wit5_u2p a) (wit5_u2p a)) := by
    apply symModulus_orth_pair
    · simp [Fin.sum_univ_five, wit5_u1p, wit5_u2p]
    · simp [Fin.sum_univ_five, wit5_v1p, wit5_v2p]
    · simp [Fin.sum_univ_five, wit5_u1p, wit5_v1p]; ring
    · simp [Fin.sum_univ_five, wit5_u2p, wit5_v2p]; ring
  have hS2 : symModulus (wit5A2 a t δ) =
      (1 / 2 : ℂ) • (realRank1 (wit5_v1m t δ) (wit5_v1m t δ) + realRank1 (wit5_v2m a) (wit5_v2m a) +
        realRank1 (wit5_u1m t δ) (wit5_u1m t δ) + realRank1 (wit5_u2m a) (wit5_u2m a)) := by
    apply symModulus_orth_pair
    · simp [Fin.sum_univ_five, wit5_u1m, wit5_u2m]
    · simp [Fin.sum_univ_five, wit5_v1m, wit5_v2m]
    · simp [Fin.sum_univ_five, wit5_u1m, wit5_v1m]; ring
    · simp [Fin.sum_univ_five, wit5_u2m, wit5_v2m]; ring
  rw [hS1, hS2]
  have hsqC : ((Real.sqrt δ : ℝ) : ℂ) ^ 2 = (δ : ℂ) := by exact_mod_cast Real.sq_sqrt hδ
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hhalf]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realRank1, wit5_u1p, wit5_u1m, wit5_v1p, wit5_v1m, wit5_u2p, wit5_u2m, wit5_v2p, wit5_v2m] <;>
    ring_nf <;> rw [hsqC]
  ring

lemma wit5_sum_eq {a t δ : ℝ} (hδ : 0 ≤ δ) :
    wit5A1 a t δ + wit5A2 a t δ = Matrix.of ![
      ![0, ((2 * (t * δ) : ℝ) : ℂ), 0, 0, 0],
      ![0, 0, ((2 * a : ℝ) : ℂ), 0, 0],
      ![0, 0, 0, ((2 * a : ℝ) : ℂ), 0],
      ![0, 0, 0, 0, ((2 * (t * δ) : ℝ) : ℂ)],
      ![0, 0, 0, 0, 0]] := by
  have hsqC : ((Real.sqrt δ : ℝ) : ℂ) ^ 2 = (δ : ℂ) := by exact_mod_cast Real.sq_sqrt hδ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [wit5A1, wit5A2, realRank1, wit5_u1p, wit5_u1m, wit5_v1p, wit5_v1m,
      wit5_u2p, wit5_u2m, wit5_v2p, wit5_v2m] <;>
    ring_nf <;> rw [hsqC]
  ring

lemma wit5_symModulus_sum {a t δ : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hδ : 0 ≤ δ) :
    symModulus (wit5A1 a t δ + wit5A2 a t δ) =
      Matrix.diagonal (fun i : Fin 5 => ((![t * δ, a + t * δ, 2 * a, a + t * δ, t * δ] i : ℝ) : ℂ)) := by
  set S := wit5A1 a t δ + wit5A2 a t δ
  have hS_eq := wit5_sum_eq (a := a) (t := t) hδ
  set dR : Fin 5 → ℝ := ![0, 2 * (t * δ), 2 * a, 2 * a, 2 * (t * δ)]
  set dL : Fin 5 → ℝ := ![2 * (t * δ), 2 * a, 2 * a, 2 * (t * δ), 0]
  have hdR_nn : ∀ i, 0 ≤ dR i := by
    intro i; fin_cases i <;> simp [dR] <;> positivity
  have hdL_nn : ∀ i, 0 ≤ dL i := by
    intro i; fin_cases i <;> simp [dL] <;> positivity
  have hR_sq : Matrix.diagonal (fun i => (dR i : ℂ)) * Matrix.diagonal (fun i => (dR i : ℂ)) =
      Sᴴ * S := by
    change Matrix.diagonal (fun i => (dR i : ℂ)) * Matrix.diagonal (fun i => (dR i : ℂ)) =
      (wit5A1 a t δ + wit5A2 a t δ)ᴴ * (wit5A1 a t δ + wit5A2 a t δ)
    rw [hS_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_five, Matrix.mul_apply, dR, map_ofNat]
  have hL_sq : Matrix.diagonal (fun i => (dL i : ℂ)) * Matrix.diagonal (fun i => (dL i : ℂ)) =
      S * Sᴴ := by
    change Matrix.diagonal (fun i => (dL i : ℂ)) * Matrix.diagonal (fun i => (dL i : ℂ)) =
      (wit5A1 a t δ + wit5A2 a t δ) * (wit5A1 a t δ + wit5A2 a t δ)ᴴ
    rw [hS_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_five, Matrix.mul_apply, dL, map_ofNat]
  unfold symModulus
  rw [psdSqrt_eq_of_sq (Matrix.posSemidef_conjTranspose_mul_self S)
        (diagonal_ofReal_posSemidef hdR_nn) hR_sq,
      psdSqrt_eq_of_sq (Matrix.posSemidef_self_mul_conjTranspose S)
        (diagonal_ofReal_posSemidef hdL_nn) hL_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dR, dL] <;> ring

/-- **Theorem 3C Part 1 (Unconditional Fixed `n = 5, m = 2` All-`p` Improvement Over Hernandez):**
For EVERY finite real `p ∈ (1, ∞)`, there exist TWO explicit real-valued `5 × 5` matrices
`A₁, A₂ : Matrix (Fin 5) (Fin 5) ℂ` whose canonical arithmetic symmetric modulus strictly beats
Hernandez's lower bound `L_p = (2^{(p-3)/2} + 2^{-(p+1)/2})^{1/p}`! -/
theorem mi09_thm3C_dim5_beats_hernandez {p : ℝ} (hp : 1 < p) :
    ∃ A1 A2 : Matrix (Fin 5) (Fin 5) ℂ,
      hernandezLP p * schattenP (symModulus_add_posSemidef A1 A2) p <
        schattenP (symModulus_posSemidef (A1 + A2)) p := by
  have hp0 : 0 < p := by linarith
  set a : ℝ := (2 : ℝ) ^ ((1 - 1 / p) / 2)
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  set M : ℝ := hernandezLP_pow p
  have hM : 0 < M := hernandezLP_pow_pos p
  obtain ⟨t, δ, ht, hδ, hinc⟩ := tail_pad_strict_gt hp hM (sq_pos_of_pos ha) ha
  refine ⟨wit5A1 a t δ, wit5A2 a t δ, ?_⟩
  set hN := symModulus_posSemidef (wit5A1 a t δ + wit5A2 a t δ)
  set hD := symModulus_add_posSemidef (wit5A1 a t δ) (wit5A2 a t δ)
  have hN_val : schattenPPow hN p =
      2 * (t * δ) ^ p + 2 * (a + t * δ) ^ p + (2 * a) ^ p := by
    rw [schattenPPow_diagonal hN (wit5_symModulus_sum ha.le ht.le hδ.le) p]
    simp [Fin.sum_univ_five]; ring
  have hD_val : schattenPPow hD p =
      2 * (t ^ 2 * δ) ^ p + 2 * (a ^ 2 + δ) ^ p + (2 : ℝ) ^ p := by
    rw [schattenPPow_diagonal hD (wit5_sum_symModulus hδ.le) p]
    simp [Fin.sum_univ_five]; ring
  have hbal : 2 * a ^ p + (2 * a) ^ p = M * (2 * (a ^ 2) ^ p + (2 : ℝ) ^ p) :=
    hernandez_balance_eq hp0
  have hpow_lt : M * schattenPPow hD p < schattenPPow hN p := by
    rw [hN_val, hD_val]; linarith
  have hrpow := Real.rpow_lt_rpow (mul_nonneg hM.le (schattenPPow_nonneg hD p)) hpow_lt
    (one_div_pos.mpr hp0)
  rw [Real.mul_rpow hM.le (schattenPPow_nonneg hD p)] at hrpow
  exact hrpow

end TailPaddingAndDim5

/-! ## Part 3: Strict Parity Monotonicity `K_p^{(n+2)} > K_p^{(n)}` -/

section ParityMonotonicity

/-- Palindromic edge weight `c_j = √(v_j * v_{k+1-j})` for dimension `n = k + 3` (`v : Fin (k + 2) → ℝ`). -/
noncomputable def palinEdge (k : ℕ) (v : Fin (k + 2) → ℝ) (j : Fin (k + 2)) : ℝ :=
  Real.sqrt (v j * v j.rev)

/-- Palindromic numerator `N_{k+3}(p, v) = c_0^p + ∑_{j=0}^{k} (c_j + c_{j+1})^p + c_{k+1}^p`. -/
noncomputable def palinNum (k : ℕ) (p : ℝ) (v : Fin (k + 2) → ℝ) : ℝ :=
  (palinEdge k v 0) ^ p +
    (∑ j : Fin (k + 1), (palinEdge k v j.castSucc + palinEdge k v j.succ) ^ p) +
    (palinEdge k v (Fin.last (k + 1))) ^ p

/-- Palindromic denominator `D_{k+3}(p, v) = v_0^p + ∑_{j=0}^{k} (v_{j+1} + v_{k+1-j})^p + v_0^p`. -/
noncomputable def palinDen (k : ℕ) (p : ℝ) (v : Fin (k + 2) → ℝ) : ℝ :=
  (v 0) ^ p +
    (∑ j : Fin (k + 1), (v j.succ + v j.castSucc.rev) ^ p) +
    (v 0) ^ p

/-- Supremum `p`-th power ratio `K_p^{(k+3)} ^ p` over the standard unit simplex. -/
noncomputable def Kpow (k : ℕ) (p : ℝ) : ℝ :=
  sSup ((fun v : Fin (k + 2) → ℝ => palinNum k p v / palinDen k p v) ''
    { v : Fin (k + 2) → ℝ | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 })

/-- Palindromic weighted-shift supremum `K_p^{(k+3)} = (Kpow k p)^{1/p}` for dimension `n = k + 3`. -/
noncomputable def Kval (k : ℕ) (p : ℝ) : ℝ :=
  (Kpow k p) ^ (1 / p)

lemma palinEdge_rev (k : ℕ) (v : Fin (k + 2) → ℝ) (j : Fin (k + 2)) :
    palinEdge k v j.rev = palinEdge k v j := by
  simp only [palinEdge, Fin.rev_rev, mul_comm]

lemma palinEdge_nonneg (k : ℕ) (v : Fin (k + 2) → ℝ) (j : Fin (k + 2)) :
    0 ≤ palinEdge k v j := Real.sqrt_nonneg _

lemma palinNum_nonneg (k : ℕ) (p : ℝ) (v : Fin (k + 2) → ℝ) :
    0 ≤ palinNum k p v := by
  unfold palinNum
  have h1 : 0 ≤ (palinEdge k v 0) ^ p := Real.rpow_nonneg (palinEdge_nonneg k v 0) p
  have h2 : 0 ≤ ∑ j : Fin (k + 1), (palinEdge k v j.castSucc + palinEdge k v j.succ) ^ p :=
    Finset.sum_nonneg fun j _ =>
      Real.rpow_nonneg (add_nonneg (palinEdge_nonneg k v _) (palinEdge_nonneg k v _)) p
  have h3 : 0 ≤ (palinEdge k v (Fin.last (k + 1))) ^ p :=
    Real.rpow_nonneg (palinEdge_nonneg k v _) p
  linarith

lemma palinDen_pos {k : ℕ} {p : ℝ} {v : Fin (k + 2) → ℝ}
    (hv_nn : ∀ i, 0 ≤ v i) (hv_sum : 0 < ∑ i, v i) : 0 < palinDen k p v := by
  obtain ⟨i, _, hi⟩ : ∃ i ∈ (Finset.univ : Finset (Fin (k + 2))), 0 < v i := by
    by_contra hall
    push Not at hall
    have hle : ∑ i : Fin (k + 2), v i ≤ 0 := Finset.sum_nonpos fun i _ => hall i (Finset.mem_univ i)
    linarith
  unfold palinDen
  have h0_nn : 0 ≤ (v 0) ^ p := Real.rpow_nonneg (hv_nn 0) p
  have hs_nn : 0 ≤ ∑ j : Fin (k + 1), (v j.succ + v j.castSucc.rev) ^ p :=
    Finset.sum_nonneg fun j _ => Real.rpow_nonneg (add_nonneg (hv_nn _) (hv_nn _)) p
  cases i using Fin.cases with
  | zero =>
    have hpos : 0 < (v 0) ^ p := Real.rpow_pos_of_pos hi p
    linarith
  | succ j =>
    have hj_pos : 0 < (v j.succ + v j.castSucc.rev) ^ p :=
      Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg hi (hv_nn _)) p
    have hle : (v j.succ + v j.castSucc.rev) ^ p ≤
        ∑ m : Fin (k + 1), (v m.succ + v m.castSucc.rev) ^ p :=
      Finset.single_le_sum
        (f := fun m : Fin (k + 1) => (v m.succ + v m.castSucc.rev) ^ p)
        (fun m _ => Real.rpow_nonneg (add_nonneg (hv_nn _) (hv_nn _)) p)
        (Finset.mem_univ j)
    linarith

lemma palinNum_scale {k : ℕ} {p c : ℝ} (hc : 0 < c) (v : Fin (k + 2) → ℝ) :
    palinNum k p (c • v) = c ^ p * palinNum k p v := by
  have hedge : ∀ j : Fin (k + 2), palinEdge k (c • v) j = c * palinEdge k v j := by
    intro j
    simp only [palinEdge, Pi.smul_apply, smul_eq_mul]
    rw [show c * v j * (c * v j.rev) = (c * c) * (v j * v j.rev) by ring,
        Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc.le]
  unfold palinNum
  simp only [hedge, ← mul_add, Real.mul_rpow hc.le (palinEdge_nonneg k v _),
    Real.mul_rpow hc.le (add_nonneg (palinEdge_nonneg k v _) (palinEdge_nonneg k v _)),
    ← Finset.mul_sum]

lemma palinDen_scale {k : ℕ} {p c : ℝ} (hc : 0 < c) {v : Fin (k + 2) → ℝ} (hv_nn : ∀ i, 0 ≤ v i) :
    palinDen k p (c • v) = c ^ p * palinDen k p v := by
  unfold palinDen
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_add,
    Real.mul_rpow hc.le (hv_nn 0),
    Real.mul_rpow hc.le (add_nonneg (hv_nn _) (hv_nn _)), ← Finset.mul_sum]

lemma ratio_scale_invariant {k : ℕ} {p c : ℝ} (hc : 0 < c) {v : Fin (k + 2) → ℝ} (hv_nn : ∀ i, 0 ≤ v i) :
    palinNum k p (c • v) / palinDen k p (c • v) = palinNum k p v / palinDen k p v := by
  rw [palinNum_scale hc v, palinDen_scale hc hv_nn,
      mul_div_mul_left _ _ (Real.rpow_pos_of_pos hc p).ne']

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hcont : Continuous (fun x => f a x + ∑ i ∈ s, f i x) :=
      (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using hcont

lemma palinNum_continuous {k : ℕ} {p : ℝ} (hp : 0 < p) :
    Continuous (fun v : Fin (k + 2) → ℝ => palinNum k p v) := by
  have he : ∀ j : Fin (k + 2), Continuous (fun v : Fin (k + 2) → ℝ => palinEdge k v j) := fun j =>
    Real.continuous_sqrt.comp ((continuous_apply j).mul (continuous_apply j.rev))
  unfold palinNum
  refine ((Continuous.rpow_const (he 0) (fun _ => Or.inr hp.le)).add ?_).add
    (Continuous.rpow_const (he (Fin.last (k + 1))) (fun _ => Or.inr hp.le))
  exact continuous_finset_sum_real _ fun j _ =>
    Continuous.rpow_const ((he j.castSucc).add (he j.succ)) (fun _ => Or.inr hp.le)

lemma palinDen_continuous {k : ℕ} {p : ℝ} (hp : 0 < p) :
    Continuous (fun v : Fin (k + 2) → ℝ => palinDen k p v) := by
  unfold palinDen
  refine ((Continuous.rpow_const (continuous_apply 0) (fun _ => Or.inr hp.le)).add ?_).add
    (Continuous.rpow_const (continuous_apply 0) (fun _ => Or.inr hp.le))
  exact continuous_finset_sum_real _ fun j _ =>
    Continuous.rpow_const ((continuous_apply j.succ).add (continuous_apply j.castSucc.rev))
      (fun _ => Or.inr hp.le)

/-- **Compactness / Existence of Maximizer on the Standard Simplex**:
For every `k ≥ 0` (`n = k + 3`) and `p > 0`, `Kpow k p` is attained on the unit simplex. -/
lemma exists_simplex_maximizer {k : ℕ} {p : ℝ} (hp : 0 < p) :
    ∃ vstar ∈ { v : Fin (k + 2) → ℝ | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 },
      palinNum k p vstar / palinDen k p vstar = Kpow k p ∧
      ∀ v ∈ { v : Fin (k + 2) → ℝ | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 },
        palinNum k p v / palinDen k p v ≤ Kpow k p := by
  set S : Set (Fin (k + 2) → ℝ) := { v | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 }
  have hcomp : IsCompact S := by
    have hbox : IsCompact (Set.univ.pi fun _ : Fin (k + 2) => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    refine hbox.of_isClosed_subset ?_ ?_
    · have h1 : IsClosed (⋂ i : Fin (k + 2), { v : Fin (k + 2) → ℝ | 0 ≤ v i }) :=
        isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed { v : Fin (k + 2) → ℝ | ∑ i : Fin (k + 2), v i = 1 } :=
        isClosed_eq (continuous_finset_sum_real Finset.univ fun i _ => continuous_apply i)
          continuous_const
      convert h1.inter h2 using 1
      ext v; simp [S, Set.mem_iInter]
    · intro v hv i _
      exact ⟨hv.1 i, hv.2 ▸ Finset.single_le_sum (fun j _ => hv.1 j) (Finset.mem_univ i)⟩
  have hne : S.Nonempty := by
    refine ⟨Pi.single 0 1, ?_, ?_⟩
    · intro i; by_cases hi : i = 0 <;> simp [hi]
    · simp
  have hcont : ContinuousOn (fun v : Fin (k + 2) → ℝ => palinNum k p v / palinDen k p v) S := by
    refine ContinuousOn.div (palinNum_continuous hp).continuousOn
      (palinDen_continuous hp).continuousOn ?_
    intro v hv
    exact (palinDen_pos hv.1 (by rw [hv.2]; norm_num)).ne'
  obtain ⟨vstar, hvstar_mem, hvstar_max⟩ := hcomp.exists_isMaxOn hne hcont
  have hsup : Kpow k p = palinNum k p vstar / palinDen k p vstar := by
    unfold Kpow
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨v, hv, rfl⟩
      exact hvstar_max hv
    · refine le_csSup ?_ ⟨vstar, hvstar_mem, rfl⟩
      refine ⟨palinNum k p vstar / palinDen k p vstar, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      exact hvstar_max hv
  exact ⟨vstar, hvstar_mem, hsup.symm, fun v hv => hsup ▸ hvstar_max hv⟩

/-- Any nonzero nonnegative vector `w` gives a lower bound `N(w)/D(w) ≤ Kpow k p` via normalization. -/
lemma ratio_le_Kpow {k : ℕ} {p : ℝ} (hp : 0 < p) {w : Fin (k + 2) → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) :
    palinNum k p w / palinDen k p w ≤ Kpow k p := by
  obtain ⟨_, _, _, hmax⟩ := exists_simplex_maximizer (k := k) hp
  set S := ∑ i, w i
  set w' : Fin (k + 2) → ℝ := S⁻¹ • w
  have hw'_mem : w' ∈ { v : Fin (k + 2) → ℝ | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 } := by
    refine ⟨fun i => mul_nonneg (inv_nonneg.mpr hw_sum.le) (hw_nn i), ?_⟩
    simp only [w', S, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hw_sum.ne']
  have hinv := ratio_scale_invariant (inv_pos.mpr hw_sum) hw_nn (k := k) (p := p)
  rw [← hinv]
  exact hmax w' hw'_mem

/-- Base case `k = 0` (`n = 3`): `Kpow 0 p > 1` for every `p > 1` (since `Kpow 0 p ≥ L_p^p > 1`). -/
lemma Kpow_zero_gt_one {p : ℝ} (hp : 1 < p) : 1 < Kpow 0 p := by
  have hp0 : 0 < p := by linarith
  set a : ℝ := (2 : ℝ) ^ ((1 - 1 / p) / 2)
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  set w : Fin 2 → ℝ := ![a ^ 2, 1]
  have hw_nn : ∀ i, 0 ≤ w i := by
    intro i; fin_cases i
    · simp [w]; positivity
    · simp [w]
  have hw_sum : 0 < ∑ i, w i := by simp [w, Fin.sum_univ_two]; positivity
  have hle := ratio_le_Kpow hp0 hw_nn hw_sum
  have hN : palinNum 0 p w = 2 * a ^ p + (2 * a) ^ p := by
    unfold palinNum palinEdge
    simp [w, Real.sqrt_sq ha.le]
    ring_nf
  have hD : palinDen 0 p w = 2 * (a ^ 2) ^ p + (2 : ℝ) ^ p := by
    unfold palinDen
    simp [w]
    norm_num; ring
  have hDpos : 0 < palinDen 0 p w := palinDen_pos hw_nn hw_sum
  have hbal : palinNum 0 p w / palinDen 0 p w = hernandezLP_pow p := by
    rw [div_eq_iff hDpos.ne', hN, hD]
    exact hernandez_balance_eq hp0
  rw [hbal] at hle
  exact lt_of_lt_of_le (hernandezLP_pow_gt_one hp) hle

/-- Base case `k = 1` (`n = 4`): `Kpow 1 p > 1` for every `p > 1`.
Constructive explicit witness `w = (4δ, 1, δ)` with `δ = min (1/4) ((p / (2 * 4^p))^{1/(p-1)})`! -/
lemma Kpow_one_gt_one {p : ℝ} (hp : 1 < p) : 1 < Kpow 1 p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  set δ : ℝ := min (1 / 4) ((p / (2 * (4 : ℝ) ^ p)) ^ (1 / (p - 1)))
  have h4p : 0 < (4 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have hδ : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hp0 (mul_pos (by norm_num) h4p)) _)
  set w : Fin 3 → ℝ := ![4 * δ, 1, δ]
  have hw_nn : ∀ i, 0 ≤ w i := by intro i; fin_cases i <;> simp [w] <;> positivity
  have hw_sum : 0 < ∑ i, w i := by simp [w, Fin.sum_univ_three]; linarith
  have hle := ratio_le_Kpow hp0 hw_nn hw_sum
  have hN : palinNum 1 p w = 2 * (2 * δ) ^ p + 2 * (1 + 2 * δ) ^ p := by
    unfold palinNum palinEdge
    have hrt : Real.sqrt (4 * δ * δ) = 2 * δ := by
      rw [show 4 * δ * δ = (2 * δ) ^ 2 by ring]; exact Real.sqrt_sq (by linarith)
    have hrt' : Real.sqrt (δ * (4 * δ)) = 2 * δ := by
      rw [show δ * (4 * δ) = (2 * δ) ^ 2 by ring]; exact Real.sqrt_sq (by linarith)
    simp [Fin.sum_univ_succ, w, hrt, hrt']
    ring_nf
  have hD : palinDen 1 p w = 2 * (4 * δ) ^ p + 2 * (1 + δ) ^ p := by
    unfold palinDen
    simp [Fin.sum_univ_succ, w]
    ring_nf
  have hDpos : 0 < palinDen 1 p w := palinDen_pos hw_nn hw_sum
  -- Prove N > D: (1 + 2δ)^p - (1 + δ)^p ≥ p * (1 + δ)^{p-1} * δ ≥ p * δ > (p/2) * δ ≥ (4δ)^p!
  have hdiff_ge : p * δ ≤ (1 + 2 * δ) ^ p - (1 + δ) ^ p := by
    have htan := rpow_add_ge_linear hp.le (by linarith : 0 < 1 + δ) hδ.le
    have h1ge : (1 : ℝ) ≤ (1 + δ) ^ (p - 1) := Real.one_le_rpow (by linarith) hp1.le
    have hmul : p * 1 * δ ≤ p * (1 + δ) ^ (p - 1) * δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1ge hp0.le) hδ.le
    rw [show (1 + δ) + δ = 1 + 2 * δ by ring] at htan
    linarith
  have h4δ_le : (4 * δ) ^ p ≤ (p / 2) * δ := by
    have hδ_le : δ ^ (p - 1) ≤ p / (2 * (4 : ℝ) ^ p) := by
      calc δ ^ (p - 1)
          ≤ ((p / (2 * (4 : ℝ) ^ p)) ^ (1 / (p - 1))) ^ (p - 1) :=
            Real.rpow_le_rpow hδ.le (min_le_right _ _) hp1.le
        _ = p / (2 * (4 : ℝ) ^ p) := by
            rw [← Real.rpow_mul (div_nonneg hp0.le (mul_nonneg (by norm_num) h4p.le)),
                one_div_mul_cancel hp1.ne', Real.rpow_one]
    have hrew : (4 * δ) ^ p = (4 : ℝ) ^ p * δ ^ (p - 1) * δ := by
      rw [Real.mul_rpow (by norm_num) hδ.le,
          show δ ^ p = δ ^ (p - 1) * δ by rw [← Real.rpow_add_one hδ.ne', sub_add_cancel]]
      ring
    rw [hrew]
    have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_le h4p.le) hδ.le
    have hsimp : (4 : ℝ) ^ p * (p / (2 * (4 : ℝ) ^ p)) * δ = (p / 2) * δ := by
      field_simp [h4p.ne']
    linarith
  have hNgtD : palinDen 1 p w < palinNum 1 p w := by
    rw [hN, hD]
    have h2δ : 0 ≤ (2 * δ) ^ p := Real.rpow_nonneg (by linarith) p
    have hpδ : 0 < p * δ := mul_pos hp0 hδ
    linarith
  have hgt1 : 1 < palinNum 1 p w / palinDen 1 p w := (one_lt_div hDpos).mpr hNgtD
  exact lt_of_lt_of_le hgt1 hle

/-- Tail-padding vector `padVec t δ v : Fin (k + 4) → ℝ` given by `(t^2 δ, v_0, ..., v_{k+1}, δ)`. -/
def padVec {k : ℕ} (t δ : ℝ) (v : Fin (k + 2) → ℝ) : Fin (k + 4) → ℝ :=
  Fin.cons (t ^ 2 * δ) (Fin.snoc v δ)

lemma padVec_zero {k : ℕ} (t δ : ℝ) (v : Fin (k + 2) → ℝ) :
    padVec t δ v 0 = t ^ 2 * δ := by simp [padVec]

lemma padVec_last {k : ℕ} (t δ : ℝ) (v : Fin (k + 2) → ℝ) :
    padVec t δ v (Fin.last (k + 3)) = δ := by
  have hlast : (Fin.last (k + 3) : Fin (k + 4)) = (Fin.last (k + 2)).succ := rfl
  rw [hlast, padVec, Fin.cons_succ, Fin.snoc_last]

lemma padVec_mid {k : ℕ} (t δ : ℝ) (v : Fin (k + 2) → ℝ) (j : Fin (k + 2)) :
    padVec t δ v j.castSucc.succ = v j := by
  simp [padVec, Fin.cons_succ, Fin.snoc_castSucc]

lemma padVec_nonneg {k : ℕ} {t δ : ℝ} (hδ : 0 ≤ δ) {v : Fin (k + 2) → ℝ} (hv : ∀ i, 0 ≤ v i) :
    ∀ i, 0 ≤ padVec t δ v i := by
  intro i
  cases i using Fin.cases with
  | zero => rw [padVec_zero]; positivity
  | succ i' =>
    cases i' using Fin.lastCases with
    | last => rw [show (Fin.last (k + 2)).succ = Fin.last (k + 3) from rfl, padVec_last]; exact hδ
    | cast j => rw [padVec_mid]; exact hv j

/-- Exact `palinNum` identity under tail-padding `padVec t δ v`! -/
lemma palinNum_padVec {k : ℕ} {p t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ) (v : Fin (k + 2) → ℝ) :
    palinNum (k + 2) p (padVec t δ v) =
      palinNum k p v + 2 * (t * δ) ^ p + 2 * ((palinEdge k v 0 + t * δ) ^ p - (palinEdge k v 0) ^ p) := by
  have he0 : palinEdge (k + 2) (padVec t δ v) 0 = t * δ := by
    simp only [palinEdge, Fin.rev_zero, padVec_zero, padVec_last]
    rw [show t ^ 2 * δ * δ = (t * δ) ^ 2 by ring]; exact Real.sqrt_sq (mul_nonneg ht hδ)
  have heL : palinEdge (k + 2) (padVec t δ v) (Fin.last (k + 3)) = t * δ := by
    rw [show Fin.last (k + 3) = (0 : Fin (k + 4)).rev from rfl, palinEdge_rev]; exact he0
  have heMid : ∀ j : Fin (k + 2), palinEdge (k + 2) (padVec t δ v) j.castSucc.succ = palinEdge k v j := by
    intro j
    simp only [palinEdge]
    have hrev : j.castSucc.succ.rev = j.rev.castSucc.succ := by
      ext; simp [Fin.rev]; omega
    rw [hrev, padVec_mid, padVec_mid]
  unfold palinNum
  rw [he0, heL]
  -- Peel first term (j = 0) and last term (j = k + 2) from ∑ j : Fin (k + 3)
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, he0]
  have hfirst : (1 : Fin (k + 4)) = (0 : Fin (k + 2)).castSucc.succ := by ext; simp
  rw [hfirst, heMid 0]
  have hlast1 : (Fin.last (k + 1) : Fin (k + 2)).succ.castSucc = (Fin.last (k + 1)).castSucc.succ := by
    ext; simp
  have hlast2 : (Fin.last (k + 1) : Fin (k + 2)).succ.succ = Fin.last (k + 3) := by
    ext; simp
  rw [hlast1, hlast2, heMid (Fin.last (k + 1)), heL]
  have hmid_sum : ∑ x : Fin (k + 1),
      (palinEdge (k + 2) (padVec t δ v) x.castSucc.succ.castSucc +
        palinEdge (k + 2) (padVec t δ v) x.castSucc.succ.succ) ^ p =
      ∑ j : Fin (k + 1), (palinEdge k v j.castSucc + palinEdge k v j.succ) ^ p := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : j.castSucc.succ.castSucc = j.castSucc.castSucc.succ := by ext; simp
    have h2 : j.castSucc.succ.succ = j.succ.castSucc.succ := by ext; simp
    rw [h1, h2, heMid j.castSucc, heMid j.succ]
  rw [hmid_sum]
  have he_sym : palinEdge k v (Fin.last (k + 1)) = palinEdge k v 0 := by
    rw [show Fin.last (k + 1) = (0 : Fin (k + 2)).rev from rfl, palinEdge_rev]
  rw [he_sym]
  have hcomm : t * δ + palinEdge k v 0 = palinEdge k v 0 + t * δ := add_comm _ _
  rw [hcomm]; ring

/-- Exact `palinDen` identity under tail-padding `padVec t δ v`! -/
lemma palinDen_padVec {k : ℕ} {p t δ : ℝ} (v : Fin (k + 2) → ℝ) :
    palinDen (k + 2) p (padVec t δ v) =
      palinDen k p v + 2 * (t ^ 2 * δ) ^ p + 2 * ((v 0 + δ) ^ p - (v 0) ^ p) := by
  unfold palinDen
  rw [padVec_zero]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0_s : (0 : Fin (k + 3)).succ = (0 : Fin (k + 2)).castSucc.succ := by ext; simp
  have h0_r : (0 : Fin (k + 3)).castSucc.rev = Fin.last (k + 3) := by ext; simp [Fin.rev]
  rw [h0_s, h0_r, padVec_mid t δ v 0, padVec_last]
  have hL_s : (Fin.last (k + 1) : Fin (k + 2)).succ.succ = Fin.last (k + 3) := by ext; simp
  have hL_r : (Fin.last (k + 1) : Fin (k + 2)).succ.castSucc.rev = (0 : Fin (k + 2)).castSucc.succ := by
    ext; simp [Fin.rev]
  rw [hL_s, hL_r, padVec_last, padVec_mid t δ v 0]
  have hmid_sum : ∑ x : Fin (k + 1),
      (padVec t δ v x.castSucc.succ.succ + padVec t δ v x.castSucc.succ.castSucc.rev) ^ p =
      ∑ j : Fin (k + 1), (v j.succ + v j.castSucc.rev) ^ p := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : j.castSucc.succ.succ = j.succ.castSucc.succ := by ext; simp
    have h2 : j.castSucc.succ.castSucc.rev = j.castSucc.rev.castSucc.succ := by
      ext; simp [Fin.rev]; omega
    rw [h1, h2, padVec_mid, padVec_mid]
  rw [hmid_sum, add_comm δ (v 0)]; ring

/-- Trimming operator `trimVec v : Fin (k + 2) → ℝ` taking the middle `k + 2` entries of `v : Fin (k + 4) → ℝ`. -/
def trimVec {k : ℕ} (v : Fin (k + 4) → ℝ) : Fin (k + 2) → ℝ :=
  fun j => v j.castSucc.succ

/-- Unified boundary reduction: whenever `v 0 = 0 ∨ v (Fin.last (k + 3)) = 0` (`n = k + 5`),
the trimmed vector `u = trimVec v` satisfies `palinNum (k + 2) p v = palinNum k p u`
and `palinDen k p u ≤ palinDen (k + 2) p v`! -/
lemma boundary_trim_reduction {k : ℕ} {p : ℝ} (hp : 0 < p) {v : Fin (k + 4) → ℝ}
    (hv_nn : ∀ i, 0 ≤ v i) (hbd : v 0 = 0 ∨ v (Fin.last (k + 3)) = 0) :
    palinNum (k + 2) p v = palinNum k p (trimVec v) ∧
    palinDen k p (trimVec v) ≤ palinDen (k + 2) p v := by
  have he0 : palinEdge (k + 2) v 0 = 0 := by
    simp only [palinEdge, Fin.rev_zero]
    rcases hbd with h0 | hL
    · rw [h0, zero_mul, Real.sqrt_zero]
    · rw [hL, mul_zero, Real.sqrt_zero]
  have heL : palinEdge (k + 2) v (Fin.last (k + 3)) = 0 := by
    rw [show Fin.last (k + 3) = (0 : Fin (k + 4)).rev from rfl, palinEdge_rev]; exact he0
  have heMid : ∀ j : Fin (k + 2), palinEdge (k + 2) v j.castSucc.succ = palinEdge k (trimVec v) j := by
    intro j
    simp only [palinEdge, trimVec]
    have hrev : j.castSucc.succ.rev = j.rev.castSucc.succ := by ext; simp [Fin.rev]; omega
    rw [hrev]
  constructor
  · unfold palinNum
    rw [he0, heL, Real.zero_rpow hp.ne', zero_add, add_zero]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, he0, zero_add]
    have hfirst : (1 : Fin (k + 4)) = (0 : Fin (k + 2)).castSucc.succ := by ext; simp
    have hlast1 : (Fin.last (k + 1) : Fin (k + 2)).succ.castSucc = (Fin.last (k + 1)).castSucc.succ := by
      ext; simp
    have hlast2 : (Fin.last (k + 1) : Fin (k + 2)).succ.succ = Fin.last (k + 3) := by ext; simp
    rw [hfirst, heMid 0, hlast1, hlast2, heMid (Fin.last (k + 1)), heL, add_zero]
    have hmid : ∑ x : Fin (k + 1),
        (palinEdge (k + 2) v x.castSucc.succ.castSucc +
          palinEdge (k + 2) v x.castSucc.succ.succ) ^ p =
        ∑ j : Fin (k + 1), (palinEdge k (trimVec v) j.castSucc + palinEdge k (trimVec v) j.succ) ^ p := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : j.castSucc.succ.castSucc = j.castSucc.castSucc.succ := by ext; simp
      have h2 : j.castSucc.succ.succ = j.succ.castSucc.succ := by ext; simp
      rw [h1, h2, heMid j.castSucc, heMid j.succ]
    rw [hmid]; ring
  · unfold palinDen
    conv_rhs => rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0_s : (0 : Fin (k + 3)).succ = (0 : Fin (k + 2)).castSucc.succ := by ext; simp
    have h0_r : (0 : Fin (k + 3)).castSucc.rev = Fin.last (k + 3) := by ext; simp [Fin.rev]
    have hL_s : (Fin.last (k + 1) : Fin (k + 2)).succ.succ = Fin.last (k + 3) := by ext; simp
    have hL_r : (Fin.last (k + 1) : Fin (k + 2)).succ.castSucc.rev = (0 : Fin (k + 2)).castSucc.succ := by
      ext; simp [Fin.rev]
    rw [h0_s, h0_r, hL_s, hL_r]
    have hmid : ∑ x : Fin (k + 1),
        (v x.castSucc.succ.succ + v x.castSucc.succ.castSucc.rev) ^ p =
        ∑ j : Fin (k + 1), (trimVec v j.succ + trimVec v j.castSucc.rev) ^ p := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : j.castSucc.succ.succ = j.succ.castSucc.succ := by ext; simp
      have h2 : j.castSucc.succ.castSucc.rev = j.castSucc.rev.castSucc.succ := by
        ext; simp [Fin.rev]; omega
      rw [h1, h2]; rfl
    rw [hmid]
    have h1 : (trimVec v 0) ^ p ≤ (v (0 : Fin (k + 2)).castSucc.succ + v (Fin.last (k + 3))) ^ p :=
      Real.rpow_le_rpow (hv_nn _) (le_add_of_nonneg_right (hv_nn _)) hp.le
    have h2 : (trimVec v 0) ^ p ≤ (v (Fin.last (k + 3)) + v (0 : Fin (k + 2)).castSucc.succ) ^ p :=
      Real.rpow_le_rpow (hv_nn _) (le_add_of_nonneg_left (hv_nn _)) hp.le
    have h0_nn : 0 ≤ (v 0) ^ p := Real.rpow_nonneg (hv_nn 0) p
    linarith

/-- **Strong-Induction Theorem for Palindromic Constants:**
For EVERY `k : ℕ` (dimension `n = k + 3 ≥ 3`) and EVERY `p > 1`, we have simultaneously
`1 < Kpow k p` AND `Kpow k p < Kpow (k + 2) p`! -/
theorem Kpow_gt_one_and_strict_mono {p : ℝ} (hp : 1 < p) :
    ∀ k : ℕ, 1 < Kpow k p ∧ Kpow k p < Kpow (k + 2) p := by
  have hp0 : 0 < p := by linarith
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    -- Step 1: 1 < Kpow k p (base cases k = 0, 1; inductive step k ≥ 2 via ih (k - 2))
    have hgt1 : 1 < Kpow k p := by
      match k with
      | 0 => exact Kpow_zero_gt_one hp
      | 1 => exact Kpow_one_gt_one hp
      | k' + 2 =>
        have hprev := ih k' (by omega)
        exact lt_trans hprev.1 hprev.2
    refine ⟨hgt1, ?_⟩
    -- Step 2: Obtain simplex maximizer v* attaining Kpow k p
    obtain ⟨v, hv_mem, hv_att, _⟩ := exists_simplex_maximizer (k := k) hp0
    have hDpos : 0 < palinDen k p v := palinDen_pos hv_mem.1 (by rw [hv_mem.2]; norm_num)
    -- Step 3: Prove BOTH v 0 > 0 AND v (Fin.last (k + 1)) > 0!
    have h_end_pos : 0 < v 0 ∧ 0 < v (Fin.last (k + 1)) := by
      by_contra hnot
      have hbd : v 0 = 0 ∨ v (Fin.last (k + 1)) = 0 := by
        rcases eq_or_lt_of_le (hv_mem.1 0) with h0 | h0
        · exact Or.inl h0.symm
        · rcases eq_or_lt_of_le (hv_mem.1 (Fin.last (k + 1))) with hL | hL
          · exact Or.inr hL.symm
          · exact absurd ⟨h0, hL⟩ hnot
      match k with
      | 0 =>
        -- k = 0 (n = 3): edge c_0 = √(v_0 v_1) = 0 ⇒ palinNum = 0, contradicting Kpow 0 p > 1
        have he0 : palinEdge 0 v 0 = 0 := by
          simp only [palinEdge, Fin.rev_zero]
          rcases hbd with h0 | hL
          · rw [h0, zero_mul, Real.sqrt_zero]
          · rw [hL, mul_zero, Real.sqrt_zero]
        have he1 : palinEdge 0 v 1 = 0 := by
          rw [show (1 : Fin 2) = (0 : Fin 2).rev from rfl, palinEdge_rev]; exact he0
        have hN0 : palinNum 0 p v = 0 := by
          unfold palinNum
          simp [he0, he1, Real.zero_rpow hp0.ne']
        rw [hN0, zero_div] at hv_att
        linarith
      | 1 =>
        -- k = 1 (n = 4): c_0 = c_2 = 0, c_1 = v_1 ⇒ N = 2 v_1^p ≤ 2 (v_1 + v_2)^p ≤ D ⇒ ratio ≤ 1
        have he0 : palinEdge 1 v 0 = 0 := by
          simp only [palinEdge, Fin.rev_zero]
          rcases hbd with h0 | hL
          · rw [h0, zero_mul, Real.sqrt_zero]
          · rw [hL, mul_zero, Real.sqrt_zero]
        have he2 : palinEdge 1 v (Fin.last 2) = 0 := by
          rw [show Fin.last 2 = (0 : Fin 3).rev from rfl, palinEdge_rev]; exact he0
        have he1 : palinEdge 1 v 1 = v 1 := by
          simp only [palinEdge]
          have hrev1 : (1 : Fin 3).rev = 1 := rfl
          rw [hrev1, Real.sqrt_mul_self (hv_mem.1 1)]
        have hN_le_D : palinNum 1 p v ≤ palinDen 1 p v := by
          unfold palinNum palinDen
          have he2' : palinEdge 1 v 2 = 0 := he2
          simp [Fin.sum_univ_succ, he0, he1, he2', Real.zero_rpow hp0.ne']
          have h1 : (v 1) ^ p ≤ (v 1 + v 2) ^ p :=
            Real.rpow_le_rpow (hv_mem.1 1) (le_add_of_nonneg_right (hv_mem.1 2)) hp0.le
          have h2 : (v 1) ^ p ≤ (v 2 + v 1) ^ p :=
            Real.rpow_le_rpow (hv_mem.1 1) (le_add_of_nonneg_left (hv_mem.1 2)) hp0.le
          have h0_nn : 0 ≤ (v 0) ^ p := Real.rpow_nonneg (hv_mem.1 0) p
          linarith
        have hle1 : palinNum 1 p v / palinDen 1 p v ≤ 1 := (div_le_one hDpos).mpr hN_le_D
        linarith
      | k' + 2 =>
        -- k = k' + 2 (n ≥ 5): trim to u = trimVec v, contradicting ih k' (Kpow k' p < Kpow (k'+2) p)!
        have hred := boundary_trim_reduction (k := k') hp0 hv_mem.1 hbd
        set u := trimVec v
        have hu_nn : ∀ i, 0 ≤ u i := fun i => hv_mem.1 i.castSucc.succ
        by_cases hu_sum : ∑ i, u i = 0
        · have hu0 : ∀ i, u i = 0 := fun i =>
            (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hu_nn j)).mp hu_sum i (Finset.mem_univ i)
          have hNu0 : palinNum k' p u = 0 := by
            unfold palinNum palinEdge
            simp only [hu0, mul_zero, Real.sqrt_zero, add_zero, Real.zero_rpow hp0.ne',
              Finset.sum_const_zero]
          rw [hred.1, hNu0, zero_div] at hv_att
          linarith
        · have hu_pos : 0 < ∑ i, u i :=
            lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hu_nn i) (Ne.symm hu_sum)
          have hDu_pos : 0 < palinDen k' p u := palinDen_pos hu_nn hu_pos
          have hle_prev : palinNum (k' + 2) p v / palinDen (k' + 2) p v ≤ Kpow k' p := by
            calc palinNum (k' + 2) p v / palinDen (k' + 2) p v
                = palinNum k' p u / palinDen (k' + 2) p v := by rw [hred.1]
              _ ≤ palinNum k' p u / palinDen k' p u :=
                  div_le_div_of_nonneg_left (palinNum_nonneg k' p u) hDu_pos hred.2
              _ ≤ Kpow k' p := ratio_le_Kpow hp0 hu_nn hu_pos
          have hprev := (ih k' (by omega)).2
          linarith
    -- Step 4: Both endpoints > 0 ⇒ c_0 = √(v_0 * v_{last}) > 0 ⇒ explicit tail-padding beats Kpow k p!
    have hc0_pos : 0 < palinEdge k v 0 := by
      simp only [palinEdge, Fin.rev_zero]
      exact Real.sqrt_pos.mpr (mul_pos h_end_pos.1 h_end_pos.2)
    have hKpos : 0 < Kpow k p := by linarith
    obtain ⟨t, δ, ht, hδ, hinc⟩ := tail_pad_strict_gt hp hKpos h_end_pos.1 hc0_pos
    set w := padVec t δ v
    have hw_nn : ∀ i, 0 ≤ w i := padVec_nonneg hδ.le hv_mem.1
    have hw_sum : 0 < ∑ i, w i := by
      have h0 : w 0 ≤ ∑ i, w i := Finset.single_le_sum (fun i _ => hw_nn i) (Finset.mem_univ 0)
      simp only [w, padVec_zero] at h0
      linarith [mul_pos (sq_pos_of_pos ht) hδ]
    have hDw_pos : 0 < palinDen (k + 2) p w := palinDen_pos hw_nn hw_sum
    have hN_eq : palinNum k p v = Kpow k p * palinDen k p v := by
      rw [← hv_att, div_mul_cancel₀ _ hDpos.ne']
    have hstrict : Kpow k p * palinDen (k + 2) p w < palinNum (k + 2) p w := by
      rw [palinNum_padVec ht.le hδ.le v, palinDen_padVec v]
      linarith
    have hgt : Kpow k p < palinNum (k + 2) p w / palinDen (k + 2) p w :=
      (lt_div_iff₀ hDw_pos).mpr hstrict
    exact lt_of_lt_of_le hgt (ratio_le_Kpow hp0 hw_nn hw_sum)

/-- **Theorem 3C Part 2 (Strict Parity Monotonicity of Palindromic Constants):**
For EVERY dimension `n = k + 3 ≥ 3` and EVERY finite real `p ∈ (1, ∞)`,
`K_p^{(n)} < K_p^{(n + 2)}` strictly! -/
theorem mi09_thm3C_parity_strict_mono (k : ℕ) {p : ℝ} (hp : 1 < p) :
    Kval k p < Kval (k + 2) p := by
  have hp0 : 0 < p := by linarith
  have h := Kpow_gt_one_and_strict_mono hp k
  unfold Kval
  exact Real.rpow_lt_rpow (by linarith) h.2 (one_div_pos.mpr hp0)

end ParityMonotonicity


/-! ## Part 4: Analytic Dimension-3 Pitchfork Bifurcation & Concrete `p = 5/4` Witness (Theorem 3E) -/

section PitchforkBifurcation

/-- Explicit `3 × 3` balanced real rank-1 family `(wit3A1 s t, wit3A2 s t)` for Theorem 3E. -/
noncomputable def wit3_up (s t : ℝ) : Fin 3 → ℝ := ![Real.sqrt (s + t), Real.sqrt (1 - t), 0]
noncomputable def wit3_um (s t : ℝ) : Fin 3 → ℝ := ![Real.sqrt (s + t), -Real.sqrt (1 - t), 0]
noncomputable def wit3_vp (s t : ℝ) : Fin 3 → ℝ := ![0, Real.sqrt (1 + t), Real.sqrt (s - t)]
noncomputable def wit3_vm (s t : ℝ) : Fin 3 → ℝ := ![0, Real.sqrt (1 + t), -Real.sqrt (s - t)]

noncomputable def wit3A1 (s t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  realRank1 (wit3_up s t) (wit3_vp s t)

noncomputable def wit3A2 (s t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  realRank1 (wit3_um s t) (wit3_vm s t)

/-- Exact numerator `N₃(p, s, t) = c₁^p + (c₁ + c₂)^p + c₂^p` of the `n = 3, m = 2` rank-1 family. -/
noncomputable def N3_fn (p s t : ℝ) : ℝ :=
  (Real.sqrt ((s + t) * (1 + t))) ^ p +
    (Real.sqrt ((s + t) * (1 + t)) + Real.sqrt ((1 - t) * (s - t))) ^ p +
    (Real.sqrt ((1 - t) * (s - t))) ^ p

/-- Exact denominator `D₃(p, s, t) = (s + t)^p + 2^p + (s - t)^p` of the `n = 3, m = 2` rank-1 family. -/
noncomputable def D3_fn (p s t : ℝ) : ℝ :=
  (s + t) ^ p + (2 : ℝ) ^ p + (s - t) ^ p

lemma wit3_sum_symModulus {s t : ℝ} (h1 : 0 ≤ s + t) (h2 : 0 ≤ 1 - t)
    (h3 : 0 ≤ 1 + t) (h4 : 0 ≤ s - t) :
    symModulus (wit3A1 s t) + symModulus (wit3A2 s t) =
      Matrix.diagonal (fun i : Fin 3 => ((![s + t, 2, s - t] i : ℝ) : ℂ)) := by
  have hsq1 : Real.sqrt (s + t) ^ 2 = s + t := Real.sq_sqrt h1
  have hsq2 : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt h2
  have hsq3 : Real.sqrt (1 + t) ^ 2 = 1 + t := Real.sq_sqrt h3
  have hsq4 : Real.sqrt (s - t) ^ 2 = s - t := Real.sq_sqrt h4
  have hS1 : symModulus (wit3A1 s t) =
      (1 / 2 : ℂ) • (realRank1 (wit3_vp s t) (wit3_vp s t) + realRank1 0 0 +
        realRank1 (wit3_up s t) (wit3_up s t) + realRank1 0 0) := by
    have hA : wit3A1 s t = realRank1 (wit3_up s t) (wit3_vp s t) + realRank1 0 0 := by
      ext i j; simp [wit3A1, realRank1]
    rw [hA]
    apply symModulus_orth_pair
    · simp
    · simp
    · simp [Fin.sum_univ_three, wit3_up, wit3_vp, ← sq, hsq1, hsq2, hsq3, hsq4]; ring
    · simp
  have hS2 : symModulus (wit3A2 s t) =
      (1 / 2 : ℂ) • (realRank1 (wit3_vm s t) (wit3_vm s t) + realRank1 0 0 +
        realRank1 (wit3_um s t) (wit3_um s t) + realRank1 0 0) := by
    have hA : wit3A2 s t = realRank1 (wit3_um s t) (wit3_vm s t) + realRank1 0 0 := by
      ext i j; simp [wit3A2, realRank1]
    rw [hA]
    apply symModulus_orth_pair
    · simp
    · simp
    · simp [Fin.sum_univ_three, wit3_um, wit3_vm, ← sq, hsq1, hsq2, hsq3, hsq4]; ring
    · simp
  rw [hS1, hS2]
  have hsq1C : ((Real.sqrt (s + t) : ℝ) : ℂ) ^ 2 = ((s + t : ℝ) : ℂ) := by exact_mod_cast hsq1
  have hsq2C : ((Real.sqrt (1 - t) : ℝ) : ℂ) ^ 2 = ((1 - t : ℝ) : ℂ) := by exact_mod_cast hsq2
  have hsq3C : ((Real.sqrt (1 + t) : ℝ) : ℂ) ^ 2 = ((1 + t : ℝ) : ℂ) := by exact_mod_cast hsq3
  have hsq4C : ((Real.sqrt (s - t) : ℝ) : ℂ) ^ 2 = ((s - t : ℝ) : ℂ) := by exact_mod_cast hsq4
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hhalf]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realRank1, wit3_up, wit3_um, wit3_vp, wit3_vm] <;>
    (ring_nf; simp only [hsq1C, hsq2C, hsq3C, hsq4C]; push_cast; ring)

lemma wit3_sum_eq {s t : ℝ} (h1 : 0 ≤ s + t) (h2 : 0 ≤ 1 - t) :
    wit3A1 s t + wit3A2 s t = Matrix.of ![
      ![0, ((2 * Real.sqrt ((s + t) * (1 + t)) : ℝ) : ℂ), 0],
      ![0, 0, ((2 * Real.sqrt ((1 - t) * (s - t)) : ℝ) : ℂ)],
      ![0, 0, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [wit3A1, wit3A2, realRank1, wit3_up, wit3_um, wit3_vp, wit3_vm] <;>
    (rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul];
     apply congrArg Complex.ofReal;
     first | (rw [← Real.sqrt_mul h1]; ring) | (rw [← Real.sqrt_mul h2]; ring))

lemma wit3_symModulus_sum {s t : ℝ} (h1 : 0 ≤ s + t) (h2 : 0 ≤ 1 - t) :
    symModulus (wit3A1 s t + wit3A2 s t) =
      Matrix.diagonal (fun i : Fin 3 =>
        ((![Real.sqrt ((s + t) * (1 + t)),
            Real.sqrt ((s + t) * (1 + t)) + Real.sqrt ((1 - t) * (s - t)),
            Real.sqrt ((1 - t) * (s - t))] i : ℝ) : ℂ)) := by
  set S := wit3A1 s t + wit3A2 s t
  have hS_eq := wit3_sum_eq h1 h2
  set c1 : ℝ := Real.sqrt ((s + t) * (1 + t))
  set c2 : ℝ := Real.sqrt ((1 - t) * (s - t))
  set dR : Fin 3 → ℝ := ![0, 2 * c1, 2 * c2]
  set dL : Fin 3 → ℝ := ![2 * c1, 2 * c2, 0]
  have hdR_nn : ∀ i, 0 ≤ dR i := by
    intro i; fin_cases i <;> simp [dR, c1, c2]
  have hdL_nn : ∀ i, 0 ≤ dL i := by
    intro i; fin_cases i <;> simp [dL, c1, c2]
  have hR_sq : Matrix.diagonal (fun i => (dR i : ℂ)) * Matrix.diagonal (fun i => (dR i : ℂ)) =
      Sᴴ * S := by
    change Matrix.diagonal (fun i => (dR i : ℂ)) * Matrix.diagonal (fun i => (dR i : ℂ)) =
      (wit3A1 s t + wit3A2 s t)ᴴ * (wit3A1 s t + wit3A2 s t)
    rw [hS_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_three, Matrix.mul_apply, dR, c1, c2, map_ofNat]
  have hL_sq : Matrix.diagonal (fun i => (dL i : ℂ)) * Matrix.diagonal (fun i => (dL i : ℂ)) =
      S * Sᴴ := by
    change Matrix.diagonal (fun i => (dL i : ℂ)) * Matrix.diagonal (fun i => (dL i : ℂ)) =
      (wit3A1 s t + wit3A2 s t) * (wit3A1 s t + wit3A2 s t)ᴴ
    rw [hS_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_three, Matrix.mul_apply, dL, c1, c2, map_ofNat]
  unfold symModulus
  rw [psdSqrt_eq_of_sq (Matrix.posSemidef_conjTranspose_mul_self S)
        (diagonal_ofReal_posSemidef hdR_nn) hR_sq,
      psdSqrt_eq_of_sq (Matrix.posSemidef_self_mul_conjTranspose S)
        (diagonal_ofReal_posSemidef hdL_nn) hL_sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dR, dL, c1, c2]
  ring

lemma wit3_beats_of_N3_gt {p s t : ℝ} (hp : 0 < p)
    (h1 : 0 ≤ s + t) (h2 : 0 ≤ 1 - t) (h3 : 0 ≤ 1 + t) (h4 : 0 ≤ s - t)
    (hgt : hernandezLP_pow p * D3_fn p s t < N3_fn p s t) :
    hernandezLP p * schattenP (symModulus_add_posSemidef (wit3A1 s t) (wit3A2 s t)) p <
      schattenP (symModulus_posSemidef (wit3A1 s t + wit3A2 s t)) p := by
  set hN := symModulus_posSemidef (wit3A1 s t + wit3A2 s t)
  set hD := symModulus_add_posSemidef (wit3A1 s t) (wit3A2 s t)
  have hN_val : schattenPPow hN p = N3_fn p s t := by
    rw [schattenPPow_diagonal hN (wit3_symModulus_sum h1 h2) p]
    simp [Fin.sum_univ_three, N3_fn]
  have hD_val : schattenPPow hD p = D3_fn p s t := by
    rw [schattenPPow_diagonal hD (wit3_sum_symModulus h1 h2 h3 h4) p]
    simp [Fin.sum_univ_three, D3_fn]
  have hpow : hernandezLP_pow p * schattenPPow hD p < schattenPPow hN p := by
    rw [hN_val, hD_val]; exact hgt
  have hr := Real.rpow_lt_rpow
    (mul_nonneg (hernandezLP_pow_pos p).le (schattenPPow_nonneg hD p))
    hpow (one_div_pos.mpr hp)
  rw [Real.mul_rpow (hernandezLP_pow_pos p).le (schattenPPow_nonneg hD p)] at hr
  exact hr

/-- Exact closed-form pitchfork bifurcation function `g(p) = (N₃''/N₃ - D₃''/D₃)|_{t=0}`. -/
noncomputable def g_pitchfork (p : ℝ) : ℝ :=
  let a : ℝ := (2 : ℝ) ^ ((1 - 1 / p) / 2)
  p * (-a ^ (p - 4) * ((2 : ℝ) ^ p + 2 * a ^ (2 * p)) *
        ((2 : ℝ) ^ p * (a ^ 2 - 1) ^ 2 + 4 * (a ^ 4 + 1) - 2 * p * (a ^ 2 + 1) ^ 2) -
      8 * a ^ (2 * p - 4) * (2 * a ^ p + (2 * a) ^ p) * (p - 1)) /
    (4 * ((2 : ℝ) ^ p + 2 * a ^ (2 * p)) * (2 * a ^ p + (2 * a) ^ p))

/-- Reduced numerator `H(p)` with `g(p) = p * H(p) / (4 * a^4 * (2 + 2^p))`. -/
noncomputable def H_pitchfork (p : ℝ) : ℝ :=
  (8 * p - 16) * (2 : ℝ) ^ (-2 / p) + 8 * p * (2 : ℝ) ^ (-1 / p) - 2 * p -
    (2 * p - 1) * (2 : ℝ) ^ p - 4 * (2 : ℝ) ^ (p - 2 / p) + 4 * (2 : ℝ) ^ (p - 1 / p)

/-- Exact algebraic factorization `H(p) = A y^2 + B y + C` with `y = 2^{1 - 1/p}`, `z = 2^p`. -/
lemma H_pitchfork_eq_quad {p : ℝ} (hp : 0 < p) :
    let y : ℝ := (2 : ℝ) ^ (1 - 1 / p)
    let z : ℝ := (2 : ℝ) ^ p
    H_pitchfork p = (2 * p - z - 4) * y ^ 2 + (4 * p + 2 * z) * y + (-2 * p * z - 2 * p + z) := by
  intro y z
  have hy2 : y ^ 2 = 4 * (2 : ℝ) ^ (-2 / p) := by
    simp only [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show (1 - 1 / p) * (2 : ℕ) = (2 : ℝ) + (-2 / p) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hy1 : y = 2 * (2 : ℝ) ^ (-1 / p) := by
    simp only [y]
    rw [show 1 - 1 / p = 1 + (-1 / p) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  have hzy2 : z * y ^ 2 = 4 * (2 : ℝ) ^ (p - 2 / p) := by
    rw [hy2]
    have hmul : z * (2 : ℝ) ^ (-2 / p) = (2 : ℝ) ^ (p - 2 / p) := by
      simp only [z, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    linarith
  have hzy1 : z * y = 2 * (2 : ℝ) ^ (p - 1 / p) := by
    rw [hy1]
    have hmul : z * (2 : ℝ) ^ (-1 / p) = (2 : ℝ) ^ (p - 1 / p) := by
      simp only [z, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    linarith
  have _ := hp
  unfold H_pitchfork
  have h1 : (2 * p - z - 4) * y ^ 2 = (8 * p - 16) * (2 : ℝ) ^ (-2 / p) - 4 * (2 : ℝ) ^ (p - 2 / p) := by
    linear_combination (2 * p - 4) * hy2 - hzy2
  have h2 : (4 * p + 2 * z) * y = 8 * p * (2 : ℝ) ^ (-1 / p) + 4 * (2 : ℝ) ^ (p - 1 / p) := by
    linear_combination 4 * p * hy1 + 2 * hzy1
  rw [h1, h2]; ring

/-- Exact algebraic reduction of `g_pitchfork p` to `H_pitchfork p`. -/
lemma g_pitchfork_eq_H {p : ℝ} (hp : 0 < p) :
    g_pitchfork p =
      p * H_pitchfork p / (4 * ((2 : ℝ) ^ (1 - 1 / p)) ^ 2 * (2 + (2 : ℝ) ^ p)) := by
  unfold g_pitchfork
  dsimp only
  set a : ℝ := (2 : ℝ) ^ ((1 - 1 / p) / 2)
  set y : ℝ := (2 : ℝ) ^ (1 - 1 / p)
  set z : ℝ := (2 : ℝ) ^ p
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have hy : 0 < y := Real.rpow_pos_of_pos (by norm_num) _
  have hz : 0 < z := Real.rpow_pos_of_pos (by norm_num) _
  have ha2 : a ^ 2 = y := by
    simp only [a, y, ← Real.rpow_natCast a 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; norm_num
  have ha4 : a ^ 4 = y ^ 2 := by rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha2]
  have ha2p : a ^ (2 * p) = z / 2 := by
    simp only [a, z, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show (1 - 1 / p) / 2 * (2 * p) = p - 1 by field_simp [hp.ne'],
        Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  have hap : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  have h2a : (2 * a) ^ p = z * a ^ p := Real.mul_rpow (by norm_num) ha.le
  have hap4 : a ^ (p - 4) = a ^ p / y ^ 2 := by
    rw [Real.rpow_sub ha, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ha4]
  have ha2p4 : a ^ (2 * p - 4) = (z / 2) / y ^ 2 := by
    rw [Real.rpow_sub ha, ha2p, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ha4]
  have hH : H_pitchfork p = (2 * p - z - 4) * y ^ 2 + (4 * p + 2 * z) * y + (-2 * p * z - 2 * p + z) :=
    H_pitchfork_eq_quad hp
  rw [hH, ha2, ha4, ha2p, h2a, hap4, ha2p4]
  have hden1 : z + 2 * (z / 2) ≠ 0 := by linarith
  have hden2 : 2 * a ^ p + z * a ^ p ≠ 0 := by positivity
  have hden3 : (2 : ℝ) + z ≠ 0 := by linarith
  have hy2_ne : y ^ 2 ≠ 0 := (sq_pos_of_pos hy).ne'
  field_simp [hden1, hden2, hden3, hy2_ne, hap.ne', hz.ne']
  ring


/-- Certified binary exp(1/2^k) table for Theorem 3E bracket proofs (k = 14 .. -1). -/
private lemma exp_ge_tay2 {u : ℝ} (hu0 : 0 ≤ u) :
    1 + u + u ^ 2 / 2 ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu0 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma exp_le_tay3_small {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 3 := by
  have h := Real.exp_bound (x := u) (n := 3) (by rw [abs_of_nonneg hu0]; linarith) (by norm_num)
  have h1 : Real.exp u - (1 + u + u ^ 2 / 2) ≤ u ^ 3 * 4 / 18 := by
    have hle := (abs_le.mp h).2
    simp [Finset.sum_range_succ, Nat.factorial, abs_of_nonneg hu0] at hle
    linarith
  have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu0 3
  linarith

private lemma exp_le_quad_small {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    Real.exp u ≤ 1 + u + u ^ 2 * (3 / 4) := by
  have h := exp_le_tay3_small hu0 hu1
  have : u ^ 3 / 3 ≤ u ^ 2 / 4 := by nlinarith [sq_nonneg u]
  linarith

private lemma exp_mul_lo {a b al bl c : ℝ} (hal : al ≤ Real.exp a) (hbl : bl ≤ Real.exp b)
    (_ : 0 ≤ al) (hbl0 : 0 ≤ bl) (hc : c ≤ al * bl) : c ≤ Real.exp (a + b) := by
  rw [Real.exp_add]; exact le_trans hc (mul_le_mul hal hbl hbl0 (Real.exp_pos a).le)

private lemma exp_mul_hi {a b ah bh c : ℝ} (hah : Real.exp a ≤ ah) (hbh : Real.exp b ≤ bh)
    (_ : 0 ≤ bh) (hc : ah * bh ≤ c) : Real.exp (a + b) ≤ c := by
  rw [Real.exp_add]; exact le_trans (mul_le_mul hah hbh (Real.exp_pos b).le (le_trans (Real.exp_pos a).le hah)) hc

private lemma exp_sq_lo {a al c : ℝ} (hal : al ≤ Real.exp a) (hal0 : 0 ≤ al) (hc : c ≤ al * al) :
    c ≤ Real.exp (a + a) := exp_mul_lo hal hal hal0 hal0 hc

private lemma exp_sq_hi {a ah c : ℝ} (hah : Real.exp a ≤ ah) (hah0 : 0 ≤ ah) (hc : ah * ah ≤ c) :
    Real.exp (a + a) ≤ c := exp_mul_hi hah hah hah0 hc

private lemma exp_tab_14_lo : (500030518509 / 500000000000 : ℝ) ≤ Real.exp (1 / 16384 : ℝ) :=
  le_trans (by norm_num) (exp_ge_tay2 (by norm_num))
private lemma exp_tab_14_hi : Real.exp (1 / 16384 : ℝ) ≤ (1000061037019 / 1000000000000 : ℝ) :=
  le_trans (exp_le_tay3_small (by norm_num) (by norm_num)) (by norm_num)
private lemma exp_tab_13_lo : (1000122077761 / 1000000000000 : ℝ) ≤ Real.exp (1 / 8192 : ℝ) := by
  rw [show (1 / 8192 : ℝ) = (1 / 16384 : ℝ) + (1 / 16384 : ℝ) by norm_num]
  exact exp_sq_lo exp_tab_14_lo (by norm_num) (by norm_num)
private lemma exp_tab_13_hi : Real.exp (1 / 8192 : ℝ) ≤ (250030519441 / 250000000000 : ℝ) := by
  rw [show (1 / 8192 : ℝ) = (1 / 16384 : ℝ) + (1 / 16384 : ℝ) by norm_num]
  exact exp_sq_hi exp_tab_14_hi (by norm_num) (by norm_num)
private lemma exp_tab_12_lo : (125030521303 / 125000000000 : ℝ) ≤ Real.exp (1 / 4096 : ℝ) := by
  rw [show (1 / 4096 : ℝ) = (1 / 8192 : ℝ) + (1 / 8192 : ℝ) by norm_num]
  exact exp_sq_lo exp_tab_13_lo (by norm_num) (by norm_num)
private lemma exp_tab_12_hi : Real.exp (1 / 4096 : ℝ) ≤ (1000244170431 / 1000000000000 : ℝ) := by
  rw [show (1 / 4096 : ℝ) = (1 / 8192 : ℝ) + (1 / 8192 : ℝ) by norm_num]
  exact exp_sq_hi exp_tab_13_hi (by norm_num) (by norm_num)
private lemma exp_tab_11_lo : (1000488400467 / 1000000000000 : ℝ) ≤ Real.exp (1 / 2048 : ℝ) := by
  rw [show (1 / 2048 : ℝ) = (1 / 4096 : ℝ) + (1 / 4096 : ℝ) by norm_num]
  exact exp_sq_lo exp_tab_12_lo (by norm_num) (by norm_num)
private lemma exp_tab_11_hi : Real.exp (1 / 2048 : ℝ) ≤ (500244200241 / 500000000000 : ℝ) := by
  rw [show (1 / 2048 : ℝ) = (1 / 4096 : ℝ) + (1 / 4096 : ℝ) by norm_num]
  exact exp_sq_hi exp_tab_12_hi (by norm_num) (by norm_num)
private lemma exp_tab_10_lo : (1000977039469 / 1000000000000 : ℝ) ≤ Real.exp (1 / 1024 : ℝ) := by
  rw [show (1 / 1024 : ℝ) = (1 / 2048 : ℝ) + (1 / 2048 : ℝ) by norm_num]
  exact exp_sq_lo exp_tab_11_lo (by norm_num) (by norm_num)
private lemma exp_tab_10_hi : Real.exp (1 / 1024 : ℝ) ≤ (2001954079 / 2000000000 : ℝ) := by
  rw [show (1 / 1024 : ℝ) = (1 / 2048 : ℝ) + (1 / 2048 : ℝ) by norm_num]
  exact exp_sq_hi exp_tab_11_hi (by norm_num) (by norm_num)
private lemma exp_tab_9_lo : (125244379193 / 125000000000 : ℝ) ≤ Real.exp (1 / 512 : ℝ) := by
  rw [show (1 / 512 : ℝ) = (1 / 1024 : ℝ) + (1 / 1024 : ℝ) by norm_num]
  exact exp_sq_lo exp_tab_10_lo (by norm_num) (by norm_num)
private lemma exp_tab_9_hi : Real.exp (1 / 512 : ℝ) ≤ (1001955033607 / 1000000000000 : ℝ) := by
  rw [show (1 / 512 : ℝ) = (1 / 1024 : ℝ) + (1 / 1024 : ℝ) by norm_num]
  exact exp_sq_hi exp_tab_10_hi (by norm_num) (by norm_num)
private lemma exp_tab_8_lo : (250978472311 / 250000000000 : ℝ) ≤ Real.exp (1 / 256 : ℝ) := by
  rw [show (1 / 256 : ℝ) = (1 / 512 : ℝ) + (1 / 512 : ℝ) by norm_num]
  exact exp_sq_lo exp_tab_9_lo (by norm_num) (by norm_num)
private lemma exp_tab_8_hi : Real.exp (1 / 256 : ℝ) ≤ (1003913889371 / 1000000000000 : ℝ) := by
  rw [show (1 / 256 : ℝ) = (1 / 512 : ℝ) + (1 / 512 : ℝ) by norm_num]
  exact exp_sq_hi exp_tab_9_hi (by norm_num) (by norm_num)
private lemma exp_tab_7_lo : (1007843097017 / 1000000000000 : ℝ) ≤ Real.exp (1 / 128 : ℝ) := by
  rw [show (1 / 128 : ℝ) = (1 / 256 : ℝ) + (1 / 256 : ℝ) by norm_num]
  exact exp_sq_lo exp_tab_8_lo (by norm_num) (by norm_num)
private lemma exp_tab_7_hi : Real.exp (1 / 128 : ℝ) ≤ (1007843097273 / 1000000000000 : ℝ) := by
  rw [show (1 / 128 : ℝ) = (1 / 256 : ℝ) + (1 / 256 : ℝ) by norm_num]
  exact exp_sq_hi exp_tab_8_hi (by norm_num) (by norm_num)
private lemma exp_tab_6_lo : (253936927051 / 250000000000 : ℝ) ≤ Real.exp (1 / 64 : ℝ) := by
  rw [show (1 / 64 : ℝ) = (1 / 128 : ℝ) + (1 / 128 : ℝ) by norm_num]
  exact exp_sq_lo exp_tab_7_lo (by norm_num) (by norm_num)
private lemma exp_tab_6_hi : Real.exp (1 / 64 : ℝ) ≤ (1015747708721 / 1000000000000 : ℝ) := by
  rw [show (1 / 64 : ℝ) = (1 / 128 : ℝ) + (1 / 128 : ℝ) by norm_num]
  exact exp_sq_hi exp_tab_7_hi (by norm_num) (by norm_num)
private lemma exp_tab_5_lo : (1031743406721 / 1000000000000 : ℝ) ≤ Real.exp (1 / 32 : ℝ) := by
  rw [show (1 / 32 : ℝ) = (1 / 64 : ℝ) + (1 / 64 : ℝ) by norm_num]
  exact exp_sq_lo exp_tab_6_lo (by norm_num) (by norm_num)
private lemma exp_tab_5_hi : Real.exp (1 / 32 : ℝ) ≤ (257935851943 / 250000000000 : ℝ) := by
  rw [show (1 / 32 : ℝ) = (1 / 64 : ℝ) + (1 / 64 : ℝ) by norm_num]
  exact exp_sq_hi exp_tab_6_hi (by norm_num) (by norm_num)
private lemma exp_tab_4_lo : (33265451791 / 31250000000 : ℝ) ≤ Real.exp (1 / 16 : ℝ) := by
  rw [show (1 / 16 : ℝ) = (1 / 32 : ℝ) + (1 / 32 : ℝ) by norm_num]
  exact exp_sq_lo exp_tab_5_lo (by norm_num) (by norm_num)
private lemma exp_tab_4_hi : Real.exp (1 / 16 : ℝ) ≤ (1064494459481 / 1000000000000 : ℝ) := by
  rw [show (1 / 16 : ℝ) = (1 / 32 : ℝ) + (1 / 32 : ℝ) by norm_num]
  exact exp_sq_hi exp_tab_5_hi (by norm_num) (by norm_num)
private lemma exp_tab_3_lo : (1133148449647 / 1000000000000 : ℝ) ≤ Real.exp (1 / 8 : ℝ) := by
  rw [show (1 / 8 : ℝ) = (1 / 16 : ℝ) + (1 / 16 : ℝ) by norm_num]
  exact exp_sq_lo exp_tab_4_lo (by norm_num) (by norm_num)
private lemma exp_tab_3_hi : Real.exp (1 / 8 : ℝ) ≤ (566574227133 / 500000000000 : ℝ) := by
  rw [show (1 / 8 : ℝ) = (1 / 16 : ℝ) + (1 / 16 : ℝ) by norm_num]
  exact exp_sq_hi exp_tab_4_hi (by norm_num) (by norm_num)
private lemma exp_tab_2_lo : (1284025408937 / 1000000000000 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := by
  rw [show (1 / 4 : ℝ) = (1 / 8 : ℝ) + (1 / 8 : ℝ) by norm_num]
  exact exp_sq_lo exp_tab_3_lo (by norm_num) (by norm_num)
private lemma exp_tab_2_hi : Real.exp (1 / 4 : ℝ) ≤ (642012709703 / 500000000000 : ℝ) := by
  rw [show (1 / 4 : ℝ) = (1 / 8 : ℝ) + (1 / 8 : ℝ) by norm_num]
  exact exp_sq_hi exp_tab_3_hi (by norm_num) (by norm_num)
private lemma exp_tab_1_lo : (329744250159 / 200000000000 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
  rw [show (1 / 2 : ℝ) = (1 / 4 : ℝ) + (1 / 4 : ℝ) by norm_num]
  exact exp_sq_lo exp_tab_2_lo (by norm_num) (by norm_num)
private lemma exp_tab_1_hi : Real.exp (1 / 2 : ℝ) ≤ (1648721277681 / 1000000000000 : ℝ) := by
  rw [show (1 / 2 : ℝ) = (1 / 4 : ℝ) + (1 / 4 : ℝ) by norm_num]
  exact exp_sq_hi exp_tab_2_hi (by norm_num) (by norm_num)
private lemma exp_tab_0_lo : (2718281762823 / 1000000000000 : ℝ) ≤ Real.exp (1 / 1 : ℝ) := by
  rw [show (1 / 1 : ℝ) = (1 / 2 : ℝ) + (1 / 2 : ℝ) by norm_num]
  exact exp_sq_lo exp_tab_1_lo (by norm_num) (by norm_num)
private lemma exp_tab_0_hi : Real.exp (1 / 1 : ℝ) ≤ (2718281851479 / 1000000000000 : ℝ) := by
  rw [show (1 / 1 : ℝ) = (1 / 2 : ℝ) + (1 / 2 : ℝ) by norm_num]
  exact exp_sq_hi exp_tab_1_hi (by norm_num) (by norm_num)
private lemma exp_tab_m1_lo : (461815983881 / 62500000000 : ℝ) ≤ Real.exp (2 / 1 : ℝ) := by
  rw [show (2 / 1 : ℝ) = (1 / 1 : ℝ) + (1 / 1 : ℝ) by norm_num]
  exact exp_sq_lo exp_tab_0_lo (by norm_num) (by norm_num)
private lemma exp_tab_m1_hi : Real.exp (2 / 1 : ℝ) ≤ (7389056224081 / 1000000000000 : ℝ) := by
  rw [show (2 / 1 : ℝ) = (1 / 1 : ℝ) + (1 / 1 : ℝ) by norm_num]
  exact exp_sq_hi exp_tab_0_hi (by norm_num) (by norm_num)

private lemma exp_Llo_hi : Real.exp (693147 / 1000000 : ℝ) ≤ (99999983 / 50000000 : ℝ) := by
  have h0 : Real.exp (2033 / 64000000 : ℝ) ≤ (500015883191 / 500000000000 : ℝ) :=
    le_trans (exp_le_quad_small (by norm_num) (by norm_num)) (by norm_num)
  have h1 : Real.exp (8829 / 32000000 : ℝ) ≤ (100027594457 / 100000000000 : ℝ) := by
    rw [show (8829 / 32000000 : ℝ) = (1 / 4096 : ℝ) + (2033 / 64000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_12_hi h0 (by norm_num) (by norm_num)
  have h2 : Real.exp (12227 / 16000000 : ℝ) ≤ (62547779989 / 62500000000 : ℝ) := by
    rw [show (12227 / 16000000 : ℝ) = (1 / 2048 : ℝ) + (8829 / 32000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_11_hi h1 (by norm_num) (by norm_num)
  have h3 : Real.exp (6963 / 4000000 : ℝ) ≤ (1001742266251 / 1000000000000 : ℝ) := by
    rw [show (6963 / 4000000 : ℝ) = (1 / 1024 : ℝ) + (12227 / 16000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_10_hi h2 (by norm_num) (by norm_num)
  have h4 : Real.exp (5647 / 1000000 : ℝ) ≤ (50283148733 / 50000000000 : ℝ) := by
    rw [show (5647 / 1000000 : ℝ) = (1 / 256 : ℝ) + (6963 / 4000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_8_hi h3 (by norm_num) (by norm_num)
  have h5 : Real.exp (68147 / 1000000 : ℝ) ≤ (1070522664631 / 1000000000000 : ℝ) := by
    rw [show (68147 / 1000000 : ℝ) = (1 / 16 : ℝ) + (5647 / 1000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_4_hi h4 (by norm_num) (by norm_num)
  have h6 : Real.exp (193147 / 1000000 : ℝ) ≤ (303265275671 / 250000000000 : ℝ) := by
    rw [show (193147 / 1000000 : ℝ) = (1 / 8 : ℝ) + (68147 / 1000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_3_hi h5 (by norm_num) (by norm_num)
  have h7 : Real.exp (693147 / 1000000 : ℝ) ≤ (1999999651123 / 1000000000000 : ℝ) := by
    rw [show (693147 / 1000000 : ℝ) = (1 / 2 : ℝ) + (193147 / 1000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_1_hi h6 (by norm_num) (by norm_num)
  exact le_trans h7 (by norm_num)

private lemma exp_Lhi_lo : (1250001 / 625000 : ℝ) ≤ Real.exp (173287 / 250000 : ℝ) := by
  have h0 : (64002097 / 64000000 : ℝ) ≤ Real.exp (2097 / 64000000 : ℝ) := by
    have := Real.add_one_le_exp (2097 / 64000000 : ℝ); linarith
  have h1 : (1000276944049 / 1000000000000 : ℝ) ≤ Real.exp (8861 / 32000000 : ℝ) := by
    rw [show (8861 / 32000000 : ℝ) = (1 / 4096 : ℝ) + (2097 / 64000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_12_lo h0 (by norm_num) (by norm_num) (by norm_num)
  have h2 : (40030619191 / 40000000000 : ℝ) ≤ Real.exp (12243 / 16000000 : ℝ) := by
    rw [show (12243 / 16000000 : ℝ) = (1 / 2048 : ℝ) + (8861 / 32000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_11_lo h1 (by norm_num) (by norm_num) (by norm_num)
  have h3 : (1001743267147 / 1000000000000 : ℝ) ≤ Real.exp (6967 / 4000000 : ℝ) := by
    rw [show (6967 / 4000000 : ℝ) = (1 / 1024 : ℝ) + (12243 / 16000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_10_lo h2 (by norm_num) (by norm_num) (by norm_num)
  have h4 : (201132795869 / 200000000000 : ℝ) ≤ Real.exp (353 / 62500 : ℝ) := by
    rw [show (353 / 62500 : ℝ) = (1 / 256 : ℝ) + (6967 / 4000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_8_lo h3 (by norm_num) (by norm_num) (by norm_num)
  have h5 : (1070523731931 / 1000000000000 : ℝ) ≤ Real.exp (17037 / 250000 : ℝ) := by
    rw [show (17037 / 250000 : ℝ) = (1 / 16 : ℝ) + (353 / 62500 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_4_lo h4 (by norm_num) (by norm_num) (by norm_num)
  have h6 : (1213062307147 / 1000000000000 : ℝ) ≤ Real.exp (48287 / 250000 : ℝ) := by
    rw [show (48287 / 250000 : ℝ) = (1 / 8 : ℝ) + (17037 / 250000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_3_lo h5 (by norm_num) (by norm_num) (by norm_num)
  have h7 : (2000001604331 / 1000000000000 : ℝ) ≤ Real.exp (173287 / 250000 : ℝ) := by
    rw [show (173287 / 250000 : ℝ) = (1 / 2 : ℝ) + (48287 / 250000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_1_lo h6 (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h7

lemma log_two_bounds : (693147 / 1000000 : ℝ) < Real.log 2 ∧ Real.log 2 < (173287 / 250000 : ℝ) := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact lt_of_le_of_lt exp_Llo_hi (by norm_num)
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact lt_of_lt_of_le (by norm_num) exp_Lhi_lo

private lemma two_rpow_pos_lo {e x b : ℝ} (he : 0 ≤ e) (hx : x ≤ e * (693147 / 1000000 : ℝ))
    (hb : b ≤ Real.exp x) : b ≤ (2 : ℝ) ^ e := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine le_trans hb (Real.exp_le_exp.mpr ?_)
  have hL := log_two_bounds.1
  have : e * (693147 / 1000000 : ℝ) ≤ Real.log 2 * e := by nlinarith
  linarith

private lemma two_rpow_pos_hi {e x b : ℝ} (he : 0 ≤ e) (hx : e * (173287 / 250000 : ℝ) ≤ x)
    (hb : Real.exp x ≤ b) : (2 : ℝ) ^ e ≤ b := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine le_trans (Real.exp_le_exp.mpr ?_) hb
  have hL := log_two_bounds.2
  have : Real.log 2 * e ≤ e * (173287 / 250000 : ℝ) := by nlinarith
  linarith

private lemma two_rpow_neg_lo {a x bh b : ℝ} (ha : 0 ≤ a) (hx : a * (173287 / 250000 : ℝ) ≤ x)
    (hbh : Real.exp x ≤ bh) (hbh0 : 0 < bh) (hb : b * bh ≤ 1) : b ≤ (2 : ℝ) ^ (-a) := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have h2a : (2 : ℝ) ^ a ≤ bh := two_rpow_pos_hi ha hx hbh
  have hpos : 0 < (2 : ℝ) ^ a := Real.rpow_pos_of_pos (by norm_num) a
  have hinv : bh⁻¹ ≤ ((2 : ℝ) ^ a)⁻¹ := inv_anti₀ hpos h2a
  have hb1 : b ≤ bh⁻¹ := by rw [← one_div]; exact (le_div_iff₀ hbh0).mpr hb
  exact le_trans hb1 hinv

private lemma two_rpow_neg_hi {a x bl b : ℝ} (ha : 0 ≤ a) (hx : x ≤ a * (693147 / 1000000 : ℝ))
    (hbl : bl ≤ Real.exp x) (hbl0 : 0 < bl) (hb : 1 ≤ b * bl) : (2 : ℝ) ^ (-a) ≤ b := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have h2a : bl ≤ (2 : ℝ) ^ a := two_rpow_pos_lo ha hx hbl
  have hinv : ((2 : ℝ) ^ a)⁻¹ ≤ bl⁻¹ := inv_anti₀ hbl0 h2a
  have hb1 : bl⁻¹ ≤ b := (inv_le_iff_one_le_mul₀ hbl0).mpr (by linarith)
  exact le_trans hinv hb1

private lemma H_comb_pos {p e1 e2 e3 e4 e5 b1 b2 b3 b4 b5 : ℝ}
    (h1 : e1 ≤ b1) (h2 : b2 ≤ e2) (h3 : e3 ≤ b3) (h4 : e4 ≤ b4) (h5 : b5 ≤ e5)
    (hc1 : 8 * p - 16 ≤ 0) (hc2 : 0 ≤ 8 * p) (hc3 : 0 ≤ 2 * p - 1)
    (hval : 0 < (8 * p - 16) * b1 + 8 * p * b2 - 2 * p - (2 * p - 1) * b3 - 4 * b4 + 4 * b5) :
    0 < (8 * p - 16) * e1 + 8 * p * e2 - 2 * p - (2 * p - 1) * e3 - 4 * e4 + 4 * e5 := by
  have t1 : (8 * p - 16) * b1 ≤ (8 * p - 16) * e1 := mul_le_mul_of_nonpos_left h1 hc1
  have t2 : 8 * p * b2 ≤ 8 * p * e2 := mul_le_mul_of_nonneg_left h2 hc2
  have t3 : (2 * p - 1) * e3 ≤ (2 * p - 1) * b3 := mul_le_mul_of_nonneg_left h3 hc3
  linarith

private lemma H_comb_neg {p e1 e2 e3 e4 e5 b1 b2 b3 b4 b5 : ℝ}
    (h1 : b1 ≤ e1) (h2 : e2 ≤ b2) (h3 : b3 ≤ e3) (h4 : b4 ≤ e4) (h5 : e5 ≤ b5)
    (hc1 : 8 * p - 16 ≤ 0) (hc2 : 0 ≤ 8 * p) (hc3 : 0 ≤ 2 * p - 1)
    (hval : (8 * p - 16) * b1 + 8 * p * b2 - 2 * p - (2 * p - 1) * b3 - 4 * b4 + 4 * b5 < 0) :
    (8 * p - 16) * e1 + 8 * p * e2 - 2 * p - (2 * p - 1) * e3 - 4 * e4 + 4 * e5 < 0 := by
  have t1 : (8 * p - 16) * e1 ≤ (8 * p - 16) * b1 := mul_le_mul_of_nonpos_left h1 hc1
  have t2 : 8 * p * e2 ≤ 8 * p * b2 := mul_le_mul_of_nonneg_left h2 hc2
  have t3 : (2 * p - 1) * b3 ≤ (2 * p - 1) * e3 := mul_le_mul_of_nonneg_left h3 hc3
  linarith

private lemma cert_14154_m2_exp : (133147719 / 50000000 : ℝ) ≤ Real.exp (4897181 / 5000000 : ℝ) := by
  have h0 : (1280006461 / 1280000000 : ℝ) ≤ Real.exp (6461 / 1280000000 : ℝ) := by
    have := Real.add_one_le_exp (6461 / 1280000000 : ℝ); linarith
  have h1 : (500033042491 / 500000000000 : ℝ) ≤ Real.exp (42293 / 640000000 : ℝ) := by
    rw [show (42293 / 640000000 : ℝ) = (1 / 16384 : ℝ) + (6461 / 1280000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_14_lo h0 (by norm_num) (by norm_num) (by norm_num)
  have h2 : (100018817081 / 100000000000 : ℝ) ≤ Real.exp (60209 / 320000000 : ℝ) := by
    rw [show (60209 / 320000000 : ℝ) = (1 / 8192 : ℝ) + (42293 / 640000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_13_lo h1 (by norm_num) (by norm_num) (by norm_num)
  have h3 : (1000432387179 / 1000000000000 : ℝ) ≤ Real.exp (69167 / 160000000 : ℝ) := by
    rw [show (69167 / 160000000 : ℝ) = (1 / 4096 : ℝ) + (60209 / 320000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_12_lo h2 (by norm_num) (by norm_num) (by norm_num)
  have h4 : (125115124853 / 125000000000 : ℝ) ≤ Real.exp (36823 / 40000000 : ℝ) := by
    rw [show (36823 / 40000000 : ℝ) = (1 / 2048 : ℝ) + (69167 / 160000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_11_lo h3 (by norm_num) (by norm_num) (by norm_num)
  have h5 : (1002877832951 / 1000000000000 : ℝ) ≤ Real.exp (28737 / 10000000 : ℝ) := by
    rw [show (28737 / 10000000 : ℝ) = (1 / 512 : ℝ) + (36823 / 40000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_9_lo h4 (by norm_num) (by norm_num) (by norm_num)
  have h6 : (1010743501091 / 1000000000000 : ℝ) ≤ Real.exp (53431 / 5000000 : ℝ) := by
    rw [show (53431 / 5000000 : ℝ) = (1 / 128 : ℝ) + (28737 / 10000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_7_lo h5 (by norm_num) (by norm_num) (by norm_num)
  have h7 : (32588373223 / 31250000000 : ℝ) ≤ Real.exp (209681 / 5000000 : ℝ) := by
    rw [show (209681 / 5000000 : ℝ) = (1 / 32 : ℝ) + (53431 / 5000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_5_lo h6 (by norm_num) (by norm_num) (by norm_num)
  have h8 : (555042282699 / 500000000000 : ℝ) ≤ Real.exp (522181 / 5000000 : ℝ) := by
    rw [show (522181 / 5000000 : ℝ) = (1 / 16 : ℝ) + (209681 / 5000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_4_lo h7 (by norm_num) (by norm_num) (by norm_num)
  have h9 : (1257890604257 / 1000000000000 : ℝ) ≤ Real.exp (1147181 / 5000000 : ℝ) := by
    rw [show (1147181 / 5000000 : ℝ) = (1 / 8 : ℝ) + (522181 / 5000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_3_lo h8 (by norm_num) (by norm_num) (by norm_num)
  have h10 : (1615163497529 / 1000000000000 : ℝ) ≤ Real.exp (2397181 / 5000000 : ℝ) := by
    rw [show (2397181 / 5000000 : ℝ) = (1 / 4 : ℝ) + (1147181 / 5000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_2_lo h9 (by norm_num) (by norm_num) (by norm_num)
  have h11 : (665738595471 / 250000000000 : ℝ) ≤ Real.exp (4897181 / 5000000 : ℝ) := by
    rw [show (4897181 / 5000000 : ℝ) = (1 / 2 : ℝ) + (2397181 / 5000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_1_lo h10 (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h11

private lemma cert_14154_m1_exp : Real.exp (48971881 / 100000000 : ℝ) ≤ (163185731 / 100000000 : ℝ) := by
  have h0 : Real.exp (216009 / 6400000000 : ℝ) ≤ (1000033752261 / 1000000000000 : ℝ) :=
    le_trans (exp_le_quad_small (by norm_num) (by norm_num)) (by norm_num)
  have h1 : Real.exp (303317 / 3200000000 : ℝ) ≤ (1000094791341 / 1000000000000 : ℝ) := by
    rw [show (303317 / 3200000000 : ℝ) = (1 / 16384 : ℝ) + (216009 / 6400000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_14_hi h0 (by norm_num) (by norm_num)
  have h2 : Real.exp (346971 / 1600000000 : ℝ) ≤ (1000216880677 / 1000000000000 : ℝ) := by
    rw [show (346971 / 1600000000 : ℝ) = (1 / 8192 : ℝ) + (303317 / 3200000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_13_hi h1 (by norm_num) (by norm_num)
  have h3 : Real.exp (184399 / 400000000 : ℝ) ≤ (15632204751 / 15625000000 : ℝ) := by
    rw [show (184399 / 400000000 : ℝ) = (1 / 4096 : ℝ) + (346971 / 1600000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_12_hi h2 (by norm_num) (by norm_num)
  have h4 : Real.exp (35939 / 25000000 : ℝ) ≤ (1001438594081 / 1000000000000 : ℝ) := by
    rw [show (35939 / 25000000 : ℝ) = (1 / 1024 : ℝ) + (184399 / 400000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_10_hi h3 (by norm_num) (by norm_num)
  have h5 : Real.exp (534381 / 100000000 : ℝ) ≤ (1005358113951 / 1000000000000 : ℝ) := by
    rw [show (534381 / 100000000 : ℝ) = (1 / 256 : ℝ) + (35939 / 25000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_8_hi h4 (by norm_num) (by norm_num)
  have h6 : Real.exp (2096881 / 100000000 : ℝ) ≤ (102119020069 / 100000000000 : ℝ) := by
    rw [show (2096881 / 100000000 : ℝ) = (1 / 64 : ℝ) + (534381 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_6_hi h5 (by norm_num) (by norm_num)
  have h7 : Real.exp (5221881 / 100000000 : ℝ) ≤ (263401564411 / 250000000000 : ℝ) := by
    rw [show (5221881 / 100000000 : ℝ) = (1 / 32 : ℝ) + (2096881 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_5_hi h6 (by norm_num) (by norm_num)
  have h8 : Real.exp (11471881 / 100000000 : ℝ) ≤ (1121558023737 / 1000000000000 : ℝ) := by
    rw [show (11471881 / 100000000 : ℝ) = (1 / 16 : ℝ) + (5221881 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_4_hi h7 (by norm_num) (by norm_num)
  have h9 : Real.exp (23971881 / 100000000 : ℝ) ≤ (158861467621 / 125000000000 : ℝ) := by
    rw [show (23971881 / 100000000 : ℝ) = (1 / 8 : ℝ) + (11471881 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_3_hi h8 (by norm_num) (by norm_num)
  have h10 : Real.exp (48971881 / 100000000 : ℝ) ≤ (1631857300717 / 1000000000000 : ℝ) := by
    rw [show (48971881 / 100000000 : ℝ) = (1 / 4 : ℝ) + (23971881 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_2_hi h9 (by norm_num) (by norm_num)
  exact le_trans h10 (by norm_num)

private lemma cert_14154_p_exp : Real.exp (12263521 / 12500000 : ℝ) ≤ (33341749 / 12500000 : ℝ) := by
  have h0 : Real.exp (8251 / 3200000000 : ℝ) ≤ (1000002578443 / 1000000000000 : ℝ) :=
    le_trans (exp_le_quad_small (by norm_num) (by norm_num)) (by norm_num)
  have h1 : Real.exp (99719 / 800000000 : ℝ) ≤ (500062328261 / 500000000000 : ℝ) := by
    rw [show (99719 / 800000000 : ℝ) = (1 / 8192 : ℝ) + (8251 / 3200000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_13_hi h0 (by norm_num) (by norm_num)
  have h2 : Real.exp (61293 / 100000000 : ℝ) ≤ (1000613117887 / 1000000000000 : ℝ) := by
    rw [show (61293 / 100000000 : ℝ) = (1 / 2048 : ℝ) + (99719 / 800000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_11_hi h1 (by norm_num) (by norm_num)
  have h3 : Real.exp (225959 / 50000000 : ℝ) ≤ (502264703467 / 500000000000 : ℝ) := by
    rw [show (225959 / 50000000 : ℝ) = (1 / 256 : ℝ) + (61293 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_8_hi h2 (by norm_num) (by norm_num)
  have h4 : Real.exp (77073 / 6250000 : ℝ) ≤ (1012408028787 / 1000000000000 : ℝ) := by
    rw [show (77073 / 6250000 : ℝ) = (1 / 128 : ℝ) + (225959 / 50000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_7_hi h3 (by norm_num) (by norm_num)
  have h5 : Real.exp (544771 / 12500000 : ℝ) ≤ (1044545309677 / 1000000000000 : ℝ) := by
    rw [show (544771 / 12500000 : ℝ) = (1 / 32 : ℝ) + (77073 / 6250000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_5_hi h4 (by norm_num) (by norm_num)
  have h6 : Real.exp (1326021 / 12500000 : ℝ) ≤ (1111912694829 / 1000000000000 : ℝ) := by
    rw [show (1326021 / 12500000 : ℝ) = (1 / 16 : ℝ) + (544771 / 12500000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_4_hi h5 (by norm_num) (by norm_num)
  have h7 : Real.exp (2888521 / 12500000 : ℝ) ≤ (50398486057 / 40000000000 : ℝ) := by
    rw [show (2888521 / 12500000 : ℝ) = (1 / 8 : ℝ) + (1326021 / 12500000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_3_hi h6 (by norm_num) (by norm_num)
  have h8 : Real.exp (6013521 / 12500000 : ℝ) ≤ (10111396437 / 6250000000 : ℝ) := by
    rw [show (6013521 / 12500000 : ℝ) = (1 / 4 : ℝ) + (2888521 / 12500000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_2_hi h7 (by norm_num) (by norm_num)
  have h9 : Real.exp (12263521 / 12500000 : ℝ) ≤ (66683497811 / 25000000000 : ℝ) := by
    rw [show (12263521 / 12500000 : ℝ) = (1 / 2 : ℝ) + (6013521 / 12500000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_1_hi h8 (by norm_num) (by norm_num)
  exact le_trans h9 (by norm_num)

private lemma cert_14154_pm2_exp : Real.exp (164407 / 100000000 : ℝ) ≤ (100164543 / 100000000 : ℝ) := by
  have h0 : Real.exp (182899 / 3200000000 : ℝ) ≤ (250014289597 / 250000000000 : ℝ) :=
    le_trans (exp_le_quad_small (by norm_num) (by norm_num)) (by norm_num)
  have h1 : Real.exp (143381 / 800000000 : ℝ) ≤ (100017924313 / 100000000000 : ℝ) := by
    rw [show (143381 / 800000000 : ℝ) = (1 / 8192 : ℝ) + (182899 / 3200000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_13_hi h0 (by norm_num) (by norm_num)
  have h2 : Real.exp (267003 / 400000000 : ℝ) ≤ (200133546231 / 200000000000 : ℝ) := by
    rw [show (267003 / 400000000 : ℝ) = (1 / 2048 : ℝ) + (143381 / 800000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_11_hi h1 (by norm_num) (by norm_num)
  have h3 : Real.exp (164407 / 100000000 : ℝ) ≤ (200329084611 / 200000000000 : ℝ) := by
    rw [show (164407 / 100000000 : ℝ) = (1 / 1024 : ℝ) + (267003 / 400000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_10_hi h2 (by norm_num) (by norm_num)
  exact le_trans h3 (by norm_num)

private lemma cert_14154_pm1_exp : (163454119 / 100000000 : ℝ) ≤ Real.exp (6142027 / 12500000 : ℝ) := by
  have h0 : (3200093287 / 3200000000 : ℝ) ≤ Real.exp (93287 / 3200000000 : ℝ) := by
    have := Real.add_one_le_exp (93287 / 3200000000 : ℝ); linarith
  have h1 : (1000151233507 / 1000000000000 : ℝ) ≤ Real.exp (60489 / 400000000 : ℝ) := by
    rw [show (60489 / 400000000 : ℝ) = (1 / 8192 : ℝ) + (93287 / 3200000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_13_lo h0 (by norm_num) (by norm_num) (by norm_num)
  have h2 : (1001128420737 / 1000000000000 : ℝ) ≤ Real.exp (225557 / 200000000 : ℝ) := by
    rw [show (225557 / 200000000 : ℝ) = (1 / 1024 : ℝ) + (60489 / 400000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_10_lo h1 (by norm_num) (by norm_num) (by norm_num)
  have h3 : (1003085660381 / 1000000000000 : ℝ) ≤ Real.exp (308091 / 100000000 : ℝ) := by
    rw [show (308091 / 100000000 : ℝ) = (1 / 512 : ℝ) + (225557 / 200000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_9_lo h2 (by norm_num) (by norm_num) (by norm_num)
  have h4 : (1007011626557 / 1000000000000 : ℝ) ≤ Real.exp (174679 / 25000000 : ℝ) := by
    rw [show (174679 / 25000000 : ℝ) = (1 / 256 : ℝ) + (308091 / 100000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_8_lo h3 (by norm_num) (by norm_num) (by norm_num)
  have h5 : (102286975181 / 100000000000 : ℝ) ≤ Real.exp (70663 / 3125000 : ℝ) := by
    rw [show (70663 / 3125000 : ℝ) = (1 / 64 : ℝ) + (174679 / 25000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_6_lo h4 (by norm_num) (by norm_num) (by norm_num)
  have h6 : (263834780591 / 250000000000 : ℝ) ≤ Real.exp (673277 / 12500000 : ℝ) := by
    rw [show (673277 / 12500000 : ℝ) = (1 / 32 : ℝ) + (70663 / 3125000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_5_lo h5 (by norm_num) (by norm_num) (by norm_num)
  have h7 : (56170132317 / 50000000000 : ℝ) ≤ Real.exp (1454527 / 12500000 : ℝ) := by
    rw [show (1454527 / 12500000 : ℝ) = (1 / 16 : ℝ) + (673277 / 12500000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_4_lo h6 (by norm_num) (by norm_num) (by norm_num)
  have h8 : (1272981967029 / 1000000000000 : ℝ) ≤ Real.exp (3017027 / 12500000 : ℝ) := by
    rw [show (3017027 / 12500000 : ℝ) = (1 / 8 : ℝ) + (1454527 / 12500000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_3_lo h7 (by norm_num) (by norm_num) (by norm_num)
  have h9 : (1634541190783 / 1000000000000 : ℝ) ≤ Real.exp (6142027 / 12500000 : ℝ) := by
    rw [show (6142027 / 12500000 : ℝ) = (1 / 4 : ℝ) + (3017027 / 12500000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_2_lo h8 (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h9

lemma H_pitchfork_pos_14154 : 0 < H_pitchfork (7077 / 5000 : ℝ) := by
  unfold H_pitchfork
  have h1 : (2 : ℝ) ^ (-2 / (7077 / 5000 : ℝ)) ≤ (37552277 / 100000000 : ℝ) := by
    rw [show -2 / (7077 / 5000 : ℝ) = -((10000 / 7077 : ℝ)) by norm_num]; exact two_rpow_neg_hi (a := (10000 / 7077 : ℝ)) (by norm_num) (by norm_num) cert_14154_m2_exp (by norm_num) (by norm_num)
  have h2 : (61279867 / 100000000 : ℝ) ≤ (2 : ℝ) ^ (-1 / (7077 / 5000 : ℝ)) := by
    rw [show -1 / (7077 / 5000 : ℝ) = -((5000 / 7077 : ℝ)) by norm_num]; exact two_rpow_neg_lo (a := (5000 / 7077 : ℝ)) (by norm_num) (by norm_num) cert_14154_m1_exp (by norm_num) (by norm_num)
  have h3 : (2 : ℝ) ^ (7077 / 5000 : ℝ) ≤ (33341749 / 12500000 : ℝ) := two_rpow_pos_hi (e := (7077 / 5000 : ℝ)) (by norm_num) (by norm_num) cert_14154_p_exp
  have h4 : (2 : ℝ) ^ ((7077 / 5000 : ℝ) - 2 / (7077 / 5000 : ℝ)) ≤ (100164543 / 100000000 : ℝ) := by
    rw [show (7077 / 5000 : ℝ) - 2 / (7077 / 5000 : ℝ) = (83929 / 35385000 : ℝ) by norm_num]; exact two_rpow_pos_hi (e := (83929 / 35385000 : ℝ)) (by norm_num) (by norm_num) cert_14154_pm2_exp
  have h5 : (163454119 / 100000000 : ℝ) ≤ (2 : ℝ) ^ ((7077 / 5000 : ℝ) - 1 / (7077 / 5000 : ℝ)) := by
    rw [show (7077 / 5000 : ℝ) - 1 / (7077 / 5000 : ℝ) = (25083929 / 35385000 : ℝ) by norm_num]; exact two_rpow_pos_lo (e := (25083929 / 35385000 : ℝ)) (by norm_num) (by norm_num) cert_14154_pm1_exp
  exact H_comb_pos h1 h2 h3 h4 h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)


private lemma cert_14155_m2_exp : Real.exp (97936843 / 100000000 : ℝ) ≤ (266277401 / 100000000 : ℝ) := by
  have h0 : Real.exp (379827 / 6400000000 : ℝ) ≤ (1000059350611 / 1000000000000 : ℝ) :=
    le_trans (exp_le_quad_small (by norm_num) (by norm_num)) (by norm_num)
  have h1 : Real.exp (192613 / 1600000000 : ℝ) ≤ (1000120391253 / 1000000000000 : ℝ) := by
    rw [show (192613 / 1600000000 : ℝ) = (1 / 16384 : ℝ) + (379827 / 6400000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_14_hi h0 (by norm_num) (by norm_num)
  have h2 : Real.exp (291619 / 800000000 : ℝ) ≤ (25009114777 / 25000000000 : ℝ) := by
    rw [show (291619 / 800000000 : ℝ) = (1 / 4096 : ℝ) + (192613 / 1600000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_12_hi h1 (by norm_num) (by norm_num)
  have h3 : Real.exp (170561 / 200000000 : ℝ) ≤ (1000853169629 / 1000000000000 : ℝ) := by
    rw [show (170561 / 200000000 : ℝ) = (1 / 2048 : ℝ) + (291619 / 800000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_11_hi h2 (by norm_num) (by norm_num)
  have h4 : Real.exp (280593 / 100000000 : ℝ) ≤ (250702467803 / 250000000000 : ℝ) := by
    rw [show (280593 / 100000000 : ℝ) = (1 / 512 : ℝ) + (170561 / 200000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_9_hi h3 (by norm_num) (by norm_num)
  have h5 : Real.exp (1061843 / 100000000 : ℝ) ≤ (1010675006579 / 1000000000000 : ℝ) := by
    rw [show (1061843 / 100000000 : ℝ) = (1 / 128 : ℝ) + (280593 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_7_hi h4 (by norm_num) (by norm_num)
  have h6 : Real.exp (4186843 / 100000000 : ℝ) ≤ (521378637719 / 500000000000 : ℝ) := by
    rw [show (4186843 / 100000000 : ℝ) = (1 / 32 : ℝ) + (1061843 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_5_hi h5 (by norm_num) (by norm_num)
  have h7 : Real.exp (10436843 / 100000000 : ℝ) ≤ (69375583893 / 62500000000 : ℝ) := by
    rw [show (10436843 / 100000000 : ℝ) = (1 / 16 : ℝ) + (4186843 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_4_hi h6 (by norm_num) (by norm_num)
  have h8 : Real.exp (22936843 / 100000000 : ℝ) ≤ (251561074087 / 200000000000 : ℝ) := by
    rw [show (22936843 / 100000000 : ℝ) = (1 / 8 : ℝ) + (10436843 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_3_hi h7 (by norm_num) (by norm_num)
  have h9 : Real.exp (47936843 / 100000000 : ℝ) ≤ (100940879269 / 62500000000 : ℝ) := by
    rw [show (47936843 / 100000000 : ℝ) = (1 / 4 : ℝ) + (22936843 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_2_hi h8 (by norm_num) (by norm_num)
  have h10 : Real.exp (97936843 / 100000000 : ℝ) ≤ (2662774007019 / 1000000000000 : ℝ) := by
    rw [show (97936843 / 100000000 : ℝ) = (1 / 2 : ℝ) + (47936843 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_1_hi h9 (by norm_num) (by norm_num)
  exact le_trans h10 (by norm_num)

private lemma cert_14155_m1_exp : (32635993 / 20000000 : ℝ) ≤ Real.exp (979367 / 2000000 : ℝ) := by
  have h0 : (128007613 / 128000000 : ℝ) ≤ Real.exp (7613 / 128000000 : ℝ) := by
    have := Real.add_one_le_exp (7613 / 128000000 : ℝ); linarith
  have h1 : (62511347599 / 62500000000 : ℝ) ≤ Real.exp (11619 / 64000000 : ℝ) := by
    rw [show (11619 / 64000000 : ℝ) = (1 / 8192 : ℝ) + (7613 / 128000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_13_lo h0 (by norm_num) (by norm_num) (by norm_num)
  have h2 : (1000425776339 / 1000000000000 : ℝ) ≤ Real.exp (6811 / 16000000 : ℝ) := by
    rw [show (6811 / 16000000 : ℝ) = (1 / 4096 : ℝ) + (11619 / 64000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_12_lo h1 (by norm_num) (by norm_num) (by norm_num)
  have h3 : (15646925497 / 15625000000 : ℝ) ≤ Real.exp (5609 / 4000000 : ℝ) := by
    rw [show (5609 / 4000000 : ℝ) = (1 / 1024 : ℝ) + (6811 / 16000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_10_lo h2 (by norm_num) (by norm_num) (by norm_num)
  have h4 : (201064522629 / 200000000000 : ℝ) ≤ Real.exp (10617 / 2000000 : ℝ) := by
    rw [show (10617 / 2000000 : ℝ) = (1 / 256 : ℝ) + (5609 / 4000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_8_lo h3 (by norm_num) (by norm_num) (by norm_num)
  have h5 : (1021154140307 / 1000000000000 : ℝ) ≤ Real.exp (41867 / 2000000 : ℝ) := by
    rw [show (41867 / 2000000 : ℝ) = (1 / 64 : ℝ) + (10617 / 2000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_6_lo h4 (by norm_num) (by norm_num) (by norm_num)
  have h6 : (1053569051507 / 1000000000000 : ℝ) ≤ Real.exp (104367 / 2000000 : ℝ) := by
    rw [show (104367 / 2000000 : ℝ) = (1 / 32 : ℝ) + (41867 / 2000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_5_lo h5 (by norm_num) (by norm_num) (by norm_num)
  have h7 : (280379603931 / 250000000000 : ℝ) ≤ Real.exp (229367 / 2000000 : ℝ) := by
    rw [show (229367 / 2000000 : ℝ) = (1 / 16 : ℝ) + (104367 / 2000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_4_lo h6 (by norm_num) (by norm_num) (by norm_num)
  have h8 : (317711713507 / 250000000000 : ℝ) ≤ Real.exp (479367 / 2000000 : ℝ) := by
    rw [show (479367 / 2000000 : ℝ) = (1 / 8 : ℝ) + (229367 / 2000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_3_lo h7 (by norm_num) (by norm_num) (by norm_num)
  have h9 : (1631799651439 / 1000000000000 : ℝ) ≤ Real.exp (979367 / 2000000 : ℝ) := by
    rw [show (979367 / 2000000 : ℝ) = (1 / 4 : ℝ) + (479367 / 2000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_2_lo h8 (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h9

private lemma cert_14155_p_exp : (266752091 / 100000000 : ℝ) ≤ Real.exp (98114957 / 100000000 : ℝ) := by
  have h0 : (6400060373 / 6400000000 : ℝ) ≤ Real.exp (60373 / 6400000000 : ℝ) := by
    have := Real.add_one_le_exp (60373 / 6400000000 : ℝ); linarith
  have h1 : (8000563767 / 8000000000 : ℝ) ≤ Real.exp (225499 / 3200000000 : ℝ) := by
    rw [show (225499 / 3200000000 : ℝ) = (1 / 16384 : ℝ) + (60373 / 6400000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_14_lo h0 (by norm_num) (by norm_num) (by norm_num)
  have h2 : (500096278619 / 500000000000 : ℝ) ≤ Real.exp (154031 / 800000000 : ℝ) := by
    rw [show (154031 / 800000000 : ℝ) = (1 / 8192 : ℝ) + (225499 / 3200000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_13_lo h1 (by norm_num) (by norm_num) (by norm_num)
  have h3 : (4002724207 / 4000000000 : ℝ) ≤ Real.exp (34041 / 50000000 : ℝ) := by
    rw [show (34041 / 50000000 : ℝ) = (1 / 2048 : ℝ) + (154031 / 800000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_11_lo h2 (by norm_num) (by norm_num) (by norm_num)
  have h4 : (200919521311 / 200000000000 : ℝ) ≤ Real.exp (458707 / 100000000 : ℝ) := by
    rw [show (458707 / 100000000 : ℝ) = (1 / 256 : ℝ) + (34041 / 50000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_8_lo h3 (by norm_num) (by norm_num) (by norm_num)
  have h5 : (506238381523 / 500000000000 : ℝ) ≤ Real.exp (1239957 / 100000000 : ℝ) := by
    rw [show (1239957 / 100000000 : ℝ) = (1 / 128 : ℝ) + (458707 / 100000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_7_lo h4 (by norm_num) (by norm_num) (by norm_num)
  have h6 : (104461622473 / 100000000000 : ℝ) ≤ Real.exp (4364957 / 100000000 : ℝ) := by
    rw [show (4364957 / 100000000 : ℝ) = (1 / 32 : ℝ) + (1239957 / 100000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_5_lo h5 (by norm_num) (by norm_num) (by norm_num)
  have h7 : (1111988181243 / 1000000000000 : ℝ) ≤ Real.exp (10614957 / 100000000 : ℝ) := by
    rw [show (10614957 / 100000000 : ℝ) = (1 / 16 : ℝ) + (4364957 / 100000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_4_lo h6 (by norm_num) (by norm_num) (by norm_num)
  have h8 : (1260047683601 / 1000000000000 : ℝ) ≤ Real.exp (23114957 / 100000000 : ℝ) := by
    rw [show (23114957 / 100000000 : ℝ) = (1 / 8 : ℝ) + (10614957 / 100000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_3_lo h7 (by norm_num) (by norm_num) (by norm_num)
  have h9 : (323586648443 / 200000000000 : ℝ) ≤ Real.exp (48114957 / 100000000 : ℝ) := by
    rw [show (48114957 / 100000000 : ℝ) = (1 / 4 : ℝ) + (23114957 / 100000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_2_lo h8 (by norm_num) (by norm_num) (by norm_num)
  have h10 : (2667520918807 / 1000000000000 : ℝ) ≤ Real.exp (98114957 / 100000000 : ℝ) := by
    rw [show (98114957 / 100000000 : ℝ) = (1 / 2 : ℝ) + (48114957 / 100000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_1_lo h9 (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h10

private lemma cert_14155_pm2_exp : (20035683 / 20000000 : ℝ) ≤ Real.exp (178257 / 100000000 : ℝ) := by
  have h0 : (6400080323 / 6400000000 : ℝ) ≤ Real.exp (80323 / 6400000000 : ℝ) := by
    have := Real.add_one_le_exp (80323 / 6400000000 : ℝ); linarith
  have h1 : (250018397063 / 250000000000 : ℝ) ≤ Real.exp (117737 / 1600000000 : ℝ) := by
    rw [show (117737 / 1600000000 : ℝ) = (1 / 16384 : ℝ) + (80323 / 6400000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_14_lo h0 (by norm_num) (by norm_num) (by norm_num)
  have h2 : (250079444161 / 250000000000 : ℝ) ≤ Real.exp (254181 / 800000000 : ℝ) := by
    rw [show (254181 / 800000000 : ℝ) = (1 / 4096 : ℝ) + (117737 / 1600000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_12_lo h1 (by norm_num) (by norm_num) (by norm_num)
  have h3 : (1000806332313 / 1000000000000 : ℝ) ≤ Real.exp (322403 / 400000000 : ℝ) := by
    rw [show (322403 / 400000000 : ℝ) = (1 / 2048 : ℝ) + (254181 / 800000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_11_lo h2 (by norm_num) (by norm_num) (by norm_num)
  have h4 : (2504460399 / 2500000000 : ℝ) ≤ Real.exp (178257 / 100000000 : ℝ) := by
    rw [show (178257 / 100000000 : ℝ) = (1 / 1024 : ℝ) + (322403 / 400000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_10_lo h3 (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h4

private lemma cert_14155_pm1_exp : Real.exp (49146679 / 100000000 : ℝ) ≤ (6538849 / 4000000 : ℝ) := by
  have h0 : Real.exp (18739 / 1600000000 : ℝ) ≤ (500005855989 / 500000000000 : ℝ) :=
    le_trans (exp_le_quad_small (by norm_num) (by norm_num)) (by norm_num)
  have h1 : Real.exp (102341 / 400000000 : ℝ) ≤ (1000255885269 / 1000000000000 : ℝ) := by
    rw [show (102341 / 400000000 : ℝ) = (1 / 4096 : ℝ) + (18739 / 1600000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_12_hi h0 (by norm_num) (by norm_num)
  have h2 : Real.exp (246483 / 200000000 : ℝ) ≤ (50061658739 / 50000000000 : ℝ) := by
    rw [show (246483 / 200000000 : ℝ) = (1 / 1024 : ℝ) + (102341 / 400000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_10_hi h1 (by norm_num) (by norm_num)
  have h3 : Real.exp (159277 / 50000000 : ℝ) ≤ (501595309643 / 500000000000 : ℝ) := by
    rw [show (159277 / 50000000 : ℝ) = (1 / 512 : ℝ) + (246483 / 200000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_9_hi h2 (by norm_num) (by norm_num)
  have h4 : Real.exp (709179 / 100000000 : ℝ) ≤ (251779249097 / 250000000000 : ℝ) := by
    rw [show (709179 / 100000000 : ℝ) = (1 / 256 : ℝ) + (159277 / 50000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_8_hi h3 (by norm_num) (by norm_num)
  have h5 : Real.exp (2271679 / 100000000 : ℝ) ≤ (127872097687 / 125000000000 : ℝ) := by
    rw [show (2271679 / 100000000 : ℝ) = (1 / 64 : ℝ) + (709179 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_6_hi h4 (by norm_num) (by norm_num)
  have h6 : Real.exp (5396679 / 100000000 : ℝ) ≤ (1055449550613 / 1000000000000 : ℝ) := by
    rw [show (5396679 / 100000000 : ℝ) = (1 / 32 : ℝ) + (2271679 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_5_hi h5 (by norm_num) (by norm_num)
  have h7 : Real.exp (11646679 / 100000000 : ℝ) ≤ (112352019889 / 100000000000 : ℝ) := by
    rw [show (11646679 / 100000000 : ℝ) = (1 / 16 : ℝ) + (5396679 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_4_hi h6 (by norm_num) (by norm_num)
  have h8 : Real.exp (24146679 / 100000000 : ℝ) ≤ (1273115176709 / 1000000000000 : ℝ) := by
    rw [show (24146679 / 100000000 : ℝ) = (1 / 8 : ℝ) + (11646679 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_3_hi h7 (by norm_num) (by norm_num)
  have h9 : Real.exp (49146679 / 100000000 : ℝ) ≤ (817356124363 / 500000000000 : ℝ) := by
    rw [show (49146679 / 100000000 : ℝ) = (1 / 4 : ℝ) + (24146679 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_2_hi h8 (by norm_num) (by norm_num)
  exact le_trans h9 (by norm_num)

lemma H_pitchfork_neg_14155 : H_pitchfork (2831 / 2000 : ℝ) < 0 := by
  unfold H_pitchfork
  have h1 : (1877741 / 5000000 : ℝ) ≤ (2 : ℝ) ^ (-2 / (2831 / 2000 : ℝ)) := by
    rw [show -2 / (2831 / 2000 : ℝ) = -((4000 / 2831 : ℝ)) by norm_num]; exact two_rpow_neg_lo (a := (4000 / 2831 : ℝ)) (by norm_num) (by norm_num) cert_14155_m2_exp (by norm_num) (by norm_num)
  have h2 : (2 : ℝ) ^ (-1 / (2831 / 2000 : ℝ)) ≤ (61282033 / 100000000 : ℝ) := by
    rw [show -1 / (2831 / 2000 : ℝ) = -((2000 / 2831 : ℝ)) by norm_num]; exact two_rpow_neg_hi (a := (2000 / 2831 : ℝ)) (by norm_num) (by norm_num) cert_14155_m1_exp (by norm_num) (by norm_num)
  have h3 : (266752091 / 100000000 : ℝ) ≤ (2 : ℝ) ^ (2831 / 2000 : ℝ) := two_rpow_pos_lo (e := (2831 / 2000 : ℝ)) (by norm_num) (by norm_num) cert_14155_p_exp
  have h4 : (20035683 / 20000000 : ℝ) ≤ (2 : ℝ) ^ ((2831 / 2000 : ℝ) - 2 / (2831 / 2000 : ℝ)) := by
    rw [show (2831 / 2000 : ℝ) - 2 / (2831 / 2000 : ℝ) = (14561 / 5662000 : ℝ) by norm_num]; exact two_rpow_pos_lo (e := (14561 / 5662000 : ℝ)) (by norm_num) (by norm_num) cert_14155_pm2_exp
  have h5 : (2 : ℝ) ^ ((2831 / 2000 : ℝ) - 1 / (2831 / 2000 : ℝ)) ≤ (6538849 / 4000000 : ℝ) := by
    rw [show (2831 / 2000 : ℝ) - 1 / (2831 / 2000 : ℝ) = (4014561 / 5662000 : ℝ) by norm_num]; exact two_rpow_pos_hi (e := (4014561 / 5662000 : ℝ)) (by norm_num) (by norm_num) cert_14155_pm1_exp
  exact H_comb_neg h1 h2 h3 h4 h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)


/-- Elementary strict lower bound `2 * p < 2^p` for all `p > 2`. -/
lemma two_mul_lt_two_rpow {p : ℝ} (hp : 2 < p) : 2 * p < (2 : ℝ) ^ p := by
  set f : ℝ → ℝ := fun x => Real.exp (Real.log 2 * x) - 2 * x
  have hfderiv : ∀ x, HasDerivAt f (Real.log 2 * Real.exp (Real.log 2 * x) - 2) x := by
    intro x
    have h1 : HasDerivAt (fun t => Real.log 2 * t) (Real.log 2) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.log 2)
    have h2 := h1.exp
    have h3 : HasDerivAt (fun t => 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    simpa [f, mul_comm] using h2.fun_sub h3
  have hcont : ContinuousOn f (Set.Icc 2 p) :=
    fun x _ => (hfderiv x).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f _ hp hcont (fun x _ => hfderiv x)
  have hξ2 : (4 : ℝ) ≤ Real.exp (Real.log 2 * ξ) := by
    have h1 : (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ ξ :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hξ.1.le
    rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    exact h1
  have hL : (693 / 1000 : ℝ) < Real.log 2 := lt_trans (by norm_num) log_two_bounds.1
  have hdpos : 0 < Real.log 2 * Real.exp (Real.log 2 * ξ) - 2 := by nlinarith
  have hf2 : f 2 = 0 := by
    simp only [f]
    rw [show Real.log 2 * 2 = ((2 : ℕ) : ℝ) * Real.log 2 by norm_num; ring,
        Real.exp_nat_mul, Real.exp_log (by norm_num)]
    norm_num
  have hfp_pos : 0 < f p := by
    have hdiv : 0 < (f p - f 2) / (p - 2) := by linarith
    have hsub : 0 < f p - f 2 := (div_pos_iff_of_pos_right (by linarith)).mp hdiv
    linarith
  simp only [f] at hfp_pos
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Elementary lower bound `2 * p ≤ 2^p` for all `p ≥ 2`. -/
lemma two_mul_le_two_rpow {p : ℝ} (hp : 2 ≤ p) : 2 * p ≤ (2 : ℝ) ^ p := by
  rcases eq_or_lt_of_le hp with rfl | hgt
  · norm_num
  · exact (two_mul_lt_two_rpow hgt).le

/-- **Region `p ≥ 2`:** Pure algebraic identity `+4 A H(p) = (2 A y + B)^2 + 8(z - 2p)(z + 2)(p - 1) > 0`
with `A = 2p - z - 4 < 0`, proving `H_pitchfork p < 0` for ALL `p ≥ 2`! -/
lemma H_pitchfork_neg_of_ge_two {p : ℝ} (hp : 2 ≤ p) : H_pitchfork p < 0 := by
  have hp0 : 0 < p := by linarith
  set y : ℝ := (2 : ℝ) ^ (1 - 1 / p)
  set z : ℝ := (2 : ℝ) ^ p
  set A : ℝ := 2 * p - z - 4
  set B : ℝ := 4 * p + 2 * z
  set C : ℝ := -2 * p * z - 2 * p + z
  have hH : H_pitchfork p = A * y ^ 2 + B * y + C := H_pitchfork_eq_quad hp0
  have hid : 4 * A * H_pitchfork p =
      (2 * A * y + B) ^ 2 + 8 * (z - 2 * p) * (z + 2) * (p - 1) := by
    rw [hH]; simp only [A, B, C]; ring
  have hz_ge : 2 * p ≤ z := two_mul_le_two_rpow hp
  have hA_neg : A < 0 := by simp only [A]; linarith
  have hprod_pos : 0 < 4 * A * H_pitchfork p := by
    rw [hid]
    rcases eq_or_lt_of_le hp with rfl | hgt
    · have hz4 : z = 4 := by simp only [z]; norm_num
      have hy_lt : y < 2 := by
        simp only [y]
        have : (2 : ℝ) ^ (1 - 1 / (2 : ℝ)) < (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
        simpa using this
      have hlin : 0 < 2 * A * y + B := by
        simp only [A, B, hz4]; linarith
      have hsq : 0 < (2 * A * y + B) ^ 2 := sq_pos_of_pos hlin
      rw [hz4]; linarith
    · have hz_gt : 2 * p < z := two_mul_lt_two_rpow hgt
      have hz_pos : 0 < z := Real.rpow_pos_of_pos (by norm_num) p
      have hterm : 0 < 8 * (z - 2 * p) * (z + 2) * (p - 1) := by
        have h1 : 0 < z - 2 * p := by linarith
        have h2 : 0 < z + 2 := by linarith
        have h3 : 0 < p - 1 := by linarith
        positivity
      nlinarith [sq_nonneg (2 * A * y + B)]
  nlinarith

/-! ### Exact Third Derivative `H'''(p) < 0` on `[1, 2]` (Rolle Uniqueness of `p_*`) -/

private noncomputable def H_exp (p : ℝ) : ℝ :=
  let L := Real.log 2
  (8 * p - 16) * Real.exp (-2 * L / p) +
  8 * p * Real.exp (-L / p) -
  (2 * p - 1) * Real.exp (L * p) -
  4 * Real.exp (L * (p - 2 / p)) +
  4 * Real.exp (L * (p - 1 / p)) - 2 * p

private noncomputable def H1_exp (p : ℝ) : ℝ :=
  let L := Real.log 2
  8 * (2 * L * (p - 2) + p ^ 2) / p ^ 2 * Real.exp (-2 * L / p) +
  8 * (L + p) / p * Real.exp (-L / p) +
  (-2 * L * p + L - 2) * Real.exp (L * p) -
  4 * L * (p ^ 2 + 2) / p ^ 2 * Real.exp (L * (p - 2 / p)) +
  4 * L * (p ^ 2 + 1) / p ^ 2 * Real.exp (L * (p - 1 / p)) - 2

private noncomputable def H2_exp (p : ℝ) : ℝ :=
  let L := Real.log 2
  32 * L * (p ^ 2 + (L - p) * (p - 2)) / p ^ 4 * Real.exp (-2 * L / p) +
  8 * L ^ 2 / p ^ 3 * Real.exp (-L / p) +
  L * (-2 * L * p + L - 4) * Real.exp (L * p) -
  4 * L * (L * (p ^ 2 + 2) ^ 2 - 4 * p) / p ^ 4 * Real.exp (L * (p - 2 / p)) +
  4 * L * (L * (p ^ 2 + 1) ^ 2 - 2 * p) / p ^ 4 * Real.exp (L * (p - 1 / p))

private noncomputable def H3_exp (p : ℝ) : ℝ :=
  let L := Real.log 2
  32 * L * (2 * L ^ 2 * p - 4 * L ^ 2 - 3 * L * p ^ 2 + 12 * L * p - 6 * p ^ 2) / p ^ 6 * Real.exp (-2 * L / p) +
  8 * L ^ 2 * (L - 3 * p) / p ^ 5 * Real.exp (-L / p) +
  L ^ 2 * (-2 * L * p + L - 6) * Real.exp (L * p) -
  4 * L * (L ^ 2 * (p ^ 2 + 2) ^ 3 - 12 * L * p * (p ^ 2 + 2) + 12 * p ^ 2) / p ^ 6 * Real.exp (L * (p - 2 / p)) +
  4 * L * (L ^ 2 * (p ^ 2 + 1) ^ 3 - 6 * L * p * (p ^ 2 + 1) + 6 * p ^ 2) / p ^ 6 * Real.exp (L * (p - 1 / p))

private lemma H_pitchfork_eq_H_exp (p : ℝ) : H_pitchfork p = H_exp p := by
  unfold H_pitchfork H_exp
  simp only [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : Real.log 2 * (-2 / p) = -2 * Real.log 2 / p := by ring
  have h2 : Real.log 2 * (-1 / p) = -Real.log 2 / p := by ring
  rw [h1, h2]; ring

/-- Helper: derivative of `c / p^k * exp(g p)` when `p ≠ 0`. -/
private lemma hasDerivAt_neg_c_div {c p : ℝ} (hp : p ≠ 0) :
    HasDerivAt (fun x => -c / x) (c / p ^ 2) p := by
  have h1 : HasDerivAt (fun x => x⁻¹) (-(p ^ 2)⁻¹) p := hasDerivAt_inv hp
  have h2 := h1.const_mul (-c)
  have heq : (fun x => -c / x) = fun x => -c * x⁻¹ := by funext x; ring
  rw [heq]
  convert h2 using 1
  field_simp [hp]

private lemma hasDerivAt_sub_c_div {c L p : ℝ} (hp : p ≠ 0) :
    HasDerivAt (fun x => L * (x - c / x)) (L * (1 + c / p ^ 2)) p := by
  have h1 : HasDerivAt (fun x => x) 1 p := hasDerivAt_id p
  have h2 : HasDerivAt (fun x => c * x⁻¹) (c * -(p ^ 2)⁻¹) p := (hasDerivAt_inv hp).const_mul c
  have h3 := (h1.sub h2).const_mul L
  have heq : (fun x => L * (x - c / x)) = fun x => L * (x - c * x⁻¹) := by funext x; ring
  rw [heq]
  convert h3 using 1
  field_simp [hp]; ring

private lemma hasDerivAt_H_exp {p : ℝ} (hp : 0 < p) :
    HasDerivAt H_exp (H1_exp p) p := by
  have hpne : p ≠ 0 := hp.ne'
  set L := Real.log 2
  have he1 : HasDerivAt (fun x => Real.exp (-2 * L / x))
      (Real.exp (-2 * L / p) * (2 * L / p ^ 2)) p := by
    have h := (hasDerivAt_neg_c_div (c := 2 * L) hpne).exp
    simpa [neg_mul] using h
  have hd1 : HasDerivAt (fun x => (8 * x - 16) * Real.exp (-2 * L / x))
      (8 * (2 * L * (p - 2) + p ^ 2) / p ^ 2 * Real.exp (-2 * L / p)) p := by
    have ha : HasDerivAt (fun x => 8 * x - 16) 8 p := by
      simpa using ((hasDerivAt_id p).const_mul (8 : ℝ)).sub_const 16
    convert ha.mul he1 using 1; field_simp [hpne]; ring
  have he2 : HasDerivAt (fun x => Real.exp (-L / x))
      (Real.exp (-L / p) * (L / p ^ 2)) p := (hasDerivAt_neg_c_div (c := L) hpne).exp
  have hd2 : HasDerivAt (fun x => 8 * x * Real.exp (-L / x))
      (8 * (L + p) / p * Real.exp (-L / p)) p := by
    have ha : HasDerivAt (fun x => 8 * x) 8 p := by
      simpa using (hasDerivAt_id p).const_mul (8 : ℝ)
    convert ha.mul he2 using 1; field_simp [hpne]; ring
  have he3 : HasDerivAt (fun x => Real.exp (L * x)) (Real.exp (L * p) * L) p := by
    have h : HasDerivAt (fun x => L * x) L p := by simpa using (hasDerivAt_id p).const_mul L
    exact h.exp
  have hd3 : HasDerivAt (fun x => -(2 * x - 1) * Real.exp (L * x))
      ((-2 * L * p + L - 2) * Real.exp (L * p)) p := by
    have ha : HasDerivAt (fun x => -(2 * x - 1)) (-2) p := by
      have h := (((hasDerivAt_id p).const_mul (2 : ℝ)).sub_const 1).fun_neg
      simpa using h
    convert ha.mul he3 using 1; ring
  have he4 : HasDerivAt (fun x => Real.exp (L * (x - 2 / x)))
      (Real.exp (L * (p - 2 / p)) * (L * (1 + 2 / p ^ 2))) p :=
    (hasDerivAt_sub_c_div (c := 2) (L := L) hpne).exp
  have hd4 : HasDerivAt (fun x => 4 * Real.exp (L * (x - 2 / x)))
      (4 * L * (p ^ 2 + 2) / p ^ 2 * Real.exp (L * (p - 2 / p))) p := by
    convert he4.const_mul 4 using 1; field_simp [hpne]
  have he5 : HasDerivAt (fun x => Real.exp (L * (x - 1 / x)))
      (Real.exp (L * (p - 1 / p)) * (L * (1 + 1 / p ^ 2))) p :=
    (hasDerivAt_sub_c_div (c := 1) (L := L) hpne).exp
  have hd5 : HasDerivAt (fun x => 4 * Real.exp (L * (x - 1 / x)))
      (4 * L * (p ^ 2 + 1) / p ^ 2 * Real.exp (L * (p - 1 / p))) p := by
    convert he5.const_mul 4 using 1; field_simp [hpne]
  have hd6 : HasDerivAt (fun x => 2 * x) 2 p := by
    simpa using (hasDerivAt_id p).const_mul (2 : ℝ)
  have htot := ((((hd1.fun_add hd2).fun_add hd3).fun_sub hd4).fun_add hd5).fun_sub hd6
  have hfun : (fun x => (8 * x - 16) * Real.exp (-2 * L / x) +
      8 * x * Real.exp (-L / x) +
      -(2 * x - 1) * Real.exp (L * x) -
      4 * Real.exp (L * (x - 2 / x)) +
      4 * Real.exp (L * (x - 1 / x)) -
      2 * x) = H_exp := by
    funext x; unfold H_exp; ring
  rw [hfun] at htot
  simpa [H1_exp, L] using htot

private lemma hasDerivAt_H1_exp {p : ℝ} (hp : 0 < p) :
    HasDerivAt H1_exp (H2_exp p) p := by
  have hpne : p ≠ 0 := hp.ne'
  set L := Real.log 2
  have he1 : HasDerivAt (fun x => Real.exp (-2 * L / x))
      (Real.exp (-2 * L / p) * (2 * L / p ^ 2)) p := by
    simpa [neg_mul] using (hasDerivAt_neg_c_div (c := 2 * L) hpne).exp
  have hd1 : HasDerivAt (fun x => 8 * (2 * L * (x - 2) + x ^ 2) / x ^ 2 * Real.exp (-2 * L / x))
      (32 * L * (p ^ 2 + (L - p) * (p - 2)) / p ^ 4 * Real.exp (-2 * L / p)) p := by
    have hnum : HasDerivAt (fun x => 8 * (2 * L * (x - 2) + x ^ 2)) (8 * (2 * L + 2 * p)) p := by
      have ha : HasDerivAt (fun x => 2 * L * (x - 2)) (2 * L) p := by
        simpa using ((hasDerivAt_id p).sub_const 2).const_mul (2 * L)
      have hb : HasDerivAt (fun x => x ^ 2) (2 * p) p := by
        simpa using hasDerivAt_pow 2 p
      exact (ha.add hb).const_mul 8
    have hden : HasDerivAt (fun x => x ^ 2) (2 * p) p := by simpa using hasDerivAt_pow 2 p
    have hq := hnum.div hden (pow_ne_zero 2 hpne)
    convert hq.mul he1 using 1
    simp only [Pi.div_apply]; field_simp [hpne]; ring
  have he2 : HasDerivAt (fun x => Real.exp (-L / x))
      (Real.exp (-L / p) * (L / p ^ 2)) p := (hasDerivAt_neg_c_div (c := L) hpne).exp
  have hd2 : HasDerivAt (fun x => 8 * (L + x) / x * Real.exp (-L / x))
      (8 * L ^ 2 / p ^ 3 * Real.exp (-L / p)) p := by
    have hnum : HasDerivAt (fun x => 8 * (L + x)) 8 p := by
      simpa using ((hasDerivAt_id p).const_add L).const_mul 8
    have hid : HasDerivAt (fun x : ℝ => x) 1 p := hasDerivAt_id p
    have hq := hnum.fun_div hid hpne
    convert hq.fun_mul he2 using 1
    field_simp [hpne]; ring
  have he3 : HasDerivAt (fun x => Real.exp (L * x)) (Real.exp (L * p) * L) p := by
    have h : HasDerivAt (fun x => L * x) L p := by simpa using (hasDerivAt_id p).const_mul L
    exact h.exp
  have hd3 : HasDerivAt (fun x => (-2 * L * x + L - 2) * Real.exp (L * x))
      (L * (-2 * L * p + L - 4) * Real.exp (L * p)) p := by
    have ha : HasDerivAt (fun x => -2 * L * x + L - 2) (-2 * L) p := by
      simpa using (((hasDerivAt_id p).const_mul (-2 * L)).add_const L).sub_const 2
    convert ha.mul he3 using 1; ring
  have he4 : HasDerivAt (fun x => Real.exp (L * (x - 2 / x)))
      (Real.exp (L * (p - 2 / p)) * (L * (1 + 2 / p ^ 2))) p :=
    (hasDerivAt_sub_c_div (c := 2) (L := L) hpne).exp
  have hd4 : HasDerivAt (fun x => 4 * L * (x ^ 2 + 2) / x ^ 2 * Real.exp (L * (x - 2 / x)))
      (4 * L * (L * (p ^ 2 + 2) ^ 2 - 4 * p) / p ^ 4 * Real.exp (L * (p - 2 / p))) p := by
    have hnum : HasDerivAt (fun x => 4 * L * (x ^ 2 + 2)) (4 * L * (2 * p)) p := by
      simpa using ((hasDerivAt_pow 2 p).add_const 2).const_mul (4 * L)
    have hden : HasDerivAt (fun x => x ^ 2) (2 * p) p := by simpa using hasDerivAt_pow 2 p
    have hq := hnum.div hden (pow_ne_zero 2 hpne)
    convert hq.mul he4 using 1
    simp only [Pi.div_apply]; field_simp [hpne]; ring
  have he5 : HasDerivAt (fun x => Real.exp (L * (x - 1 / x)))
      (Real.exp (L * (p - 1 / p)) * (L * (1 + 1 / p ^ 2))) p :=
    (hasDerivAt_sub_c_div (c := 1) (L := L) hpne).exp
  have hd5 : HasDerivAt (fun x => 4 * L * (x ^ 2 + 1) / x ^ 2 * Real.exp (L * (x - 1 / x)))
      (4 * L * (L * (p ^ 2 + 1) ^ 2 - 2 * p) / p ^ 4 * Real.exp (L * (p - 1 / p))) p := by
    have hnum : HasDerivAt (fun x => 4 * L * (x ^ 2 + 1)) (4 * L * (2 * p)) p := by
      simpa using ((hasDerivAt_pow 2 p).add_const 1).const_mul (4 * L)
    have hden : HasDerivAt (fun x => x ^ 2) (2 * p) p := by simpa using hasDerivAt_pow 2 p
    have hq := hnum.div hden (pow_ne_zero 2 hpne)
    convert hq.mul he5 using 1
    simp only [Pi.div_apply]; field_simp [hpne]; ring
  have htot := ((((hd1.fun_add hd2).fun_add hd3).fun_sub hd4).fun_add hd5).sub_const 2
  have hfun : (fun x =>
      8 * (2 * L * (x - 2) + x ^ 2) / x ^ 2 * Real.exp (-2 * L / x) +
      8 * (L + x) / x * Real.exp (-L / x) +
      (-2 * L * x + L - 2) * Real.exp (L * x) -
      4 * L * (x ^ 2 + 2) / x ^ 2 * Real.exp (L * (x - 2 / x)) +
      4 * L * (x ^ 2 + 1) / x ^ 2 * Real.exp (L * (x - 1 / x)) - 2) = H1_exp := by
    funext x; unfold H1_exp; rfl
  rw [hfun] at htot
  exact htot

private lemma hasDerivAt_H2_exp {p : ℝ} (hp : 0 < p) :
    HasDerivAt H2_exp (H3_exp p) p := by
  have hpne : p ≠ 0 := hp.ne'
  set L := Real.log 2
  have he1 : HasDerivAt (fun x => Real.exp (-2 * L / x))
      (Real.exp (-2 * L / p) * (2 * L / p ^ 2)) p := by
    simpa [neg_mul] using (hasDerivAt_neg_c_div (c := 2 * L) hpne).exp
  have hd1 : HasDerivAt (fun x => 32 * L * (x ^ 2 + (L - x) * (x - 2)) / x ^ 4 * Real.exp (-2 * L / x))
      (32 * L * (2 * L ^ 2 * p - 4 * L ^ 2 - 3 * L * p ^ 2 + 12 * L * p - 6 * p ^ 2) / p ^ 6 * Real.exp (-2 * L / p)) p := by
    have hnum : HasDerivAt (fun x => 32 * L * (x ^ 2 + (L - x) * (x - 2)))
        (32 * L * (2 * p + ((-1) * (p - 2) + (L - p) * 1))) p := by
      have ha : HasDerivAt (fun x => x ^ 2) (2 * p) p := by simpa using hasDerivAt_pow 2 p
      have hb1 : HasDerivAt (fun x => L - x) (-1) p := by simpa using (hasDerivAt_id p).const_sub L
      have hb2 : HasDerivAt (fun x => x - 2) 1 p := (hasDerivAt_id p).sub_const 2
      exact (ha.add (hb1.mul hb2)).const_mul (32 * L)
    have hden : HasDerivAt (fun x => x ^ 4) (4 * p ^ 3) p := by simpa using hasDerivAt_pow 4 p
    have hq := hnum.div hden (pow_ne_zero 4 hpne)
    convert hq.mul he1 using 1
    simp only [Pi.div_apply]; field_simp [hpne]; ring
  have he2 : HasDerivAt (fun x => Real.exp (-L / x))
      (Real.exp (-L / p) * (L / p ^ 2)) p := (hasDerivAt_neg_c_div (c := L) hpne).exp
  have hd2 : HasDerivAt (fun x => 8 * L ^ 2 / x ^ 3 * Real.exp (-L / x))
      (8 * L ^ 2 * (L - 3 * p) / p ^ 5 * Real.exp (-L / p)) p := by
    have hnum : HasDerivAt (fun _ : ℝ => 8 * L ^ 2) 0 p := hasDerivAt_const p _
    have hden : HasDerivAt (fun x => x ^ 3) (3 * p ^ 2) p := by simpa using hasDerivAt_pow 3 p
    have hq := hnum.div hden (pow_ne_zero 3 hpne)
    convert hq.mul he2 using 1
    simp only [Pi.div_apply]; field_simp [hpne]; ring
  have he3 : HasDerivAt (fun x => Real.exp (L * x)) (Real.exp (L * p) * L) p := by
    have h : HasDerivAt (fun x => L * x) L p := by simpa using (hasDerivAt_id p).const_mul L
    exact h.exp
  have hd3 : HasDerivAt (fun x => L * (-2 * L * x + L - 4) * Real.exp (L * x))
      (L ^ 2 * (-2 * L * p + L - 6) * Real.exp (L * p)) p := by
    have ha : HasDerivAt (fun x => L * (-2 * L * x + L - 4)) (L * (-2 * L)) p := by
      simpa using ((((hasDerivAt_id p).const_mul (-2 * L)).add_const L).sub_const 4).const_mul L
    convert ha.mul he3 using 1; ring
  have he4 : HasDerivAt (fun x => Real.exp (L * (x - 2 / x)))
      (Real.exp (L * (p - 2 / p)) * (L * (1 + 2 / p ^ 2))) p :=
    (hasDerivAt_sub_c_div (c := 2) (L := L) hpne).exp
  have hd4 : HasDerivAt (fun x => 4 * L * (L * (x ^ 2 + 2) ^ 2 - 4 * x) / x ^ 4 * Real.exp (L * (x - 2 / x)))
      (4 * L * (L ^ 2 * (p ^ 2 + 2) ^ 3 - 12 * L * p * (p ^ 2 + 2) + 12 * p ^ 2) / p ^ 6 * Real.exp (L * (p - 2 / p))) p := by
    have hnum : HasDerivAt (fun x => 4 * L * (L * (x ^ 2 + 2) ^ 2 - 4 * x))
        (4 * L * (L * (2 * (p ^ 2 + 2) * (2 * p)) - 4)) p := by
      have ha : HasDerivAt (fun x => x ^ 2 + 2) (2 * p) p := by simpa using (hasDerivAt_pow 2 p).add_const 2
      have hb : HasDerivAt (fun x => (x ^ 2 + 2) ^ 2) (2 * (p ^ 2 + 2) ^ 1 * (2 * p)) p := ha.pow 2
      have hc : HasDerivAt (fun x => 4 * x) 4 p := by simpa using (hasDerivAt_id p).const_mul (4 : ℝ)
      have hsub := (hb.const_mul L).sub hc
      convert hsub.const_mul (4 * L) using 1; ring
    have hden : HasDerivAt (fun x => x ^ 4) (4 * p ^ 3) p := by simpa using hasDerivAt_pow 4 p
    have hq := hnum.div hden (pow_ne_zero 4 hpne)
    convert hq.mul he4 using 1
    simp only [Pi.div_apply]; field_simp [hpne]; ring
  have he5 : HasDerivAt (fun x => Real.exp (L * (x - 1 / x)))
      (Real.exp (L * (p - 1 / p)) * (L * (1 + 1 / p ^ 2))) p :=
    (hasDerivAt_sub_c_div (c := 1) (L := L) hpne).exp
  have hd5 : HasDerivAt (fun x => 4 * L * (L * (x ^ 2 + 1) ^ 2 - 2 * x) / x ^ 4 * Real.exp (L * (x - 1 / x)))
      (4 * L * (L ^ 2 * (p ^ 2 + 1) ^ 3 - 6 * L * p * (p ^ 2 + 1) + 6 * p ^ 2) / p ^ 6 * Real.exp (L * (p - 1 / p))) p := by
    have hnum : HasDerivAt (fun x => 4 * L * (L * (x ^ 2 + 1) ^ 2 - 2 * x))
        (4 * L * (L * (2 * (p ^ 2 + 1) * (2 * p)) - 2)) p := by
      have ha : HasDerivAt (fun x => x ^ 2 + 1) (2 * p) p := by simpa using (hasDerivAt_pow 2 p).add_const 1
      have hb : HasDerivAt (fun x => (x ^ 2 + 1) ^ 2) (2 * (p ^ 2 + 1) ^ 1 * (2 * p)) p := ha.pow 2
      have hc : HasDerivAt (fun x => 2 * x) 2 p := by simpa using (hasDerivAt_id p).const_mul (2 : ℝ)
      have hsub := (hb.const_mul L).sub hc
      convert hsub.const_mul (4 * L) using 1; ring
    have hden : HasDerivAt (fun x => x ^ 4) (4 * p ^ 3) p := by simpa using hasDerivAt_pow 4 p
    have hq := hnum.div hden (pow_ne_zero 4 hpne)
    convert hq.mul he5 using 1
    simp only [Pi.div_apply]; field_simp [hpne]; ring
  exact (((hd1.add hd2).add hd3).sub hd4).add hd5

private lemma H_exp_at_one : H_exp 1 = 0 := by
  unfold H_exp; dsimp only
  have h1 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have h2 : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, h1]; norm_num
  have h3 : Real.exp (-2 * Real.log 2) = 1 / 4 := by
    rw [show -2 * Real.log 2 = -(Real.log 2 + Real.log 2) by ring, Real.exp_neg, Real.exp_add, h1]; norm_num
  have h4 : Real.exp (Real.log 2 * (1 - 2 / 1)) = 1 / 2 := by
    rw [show Real.log 2 * (1 - 2 / (1 : ℝ)) = -Real.log 2 by ring, h2]
  have h5 : Real.exp (Real.log 2 * (1 - 1 / 1)) = 1 := by
    rw [show Real.log 2 * (1 - 1 / (1 : ℝ)) = 0 by ring, Real.exp_zero]
  have h6 : Real.exp (-2 * Real.log 2 / 1) = 1 / 4 := by simpa using h3
  have h7 : Real.exp (-Real.log 2 / 1) = 1 / 2 := by simpa using h2
  have h8 : Real.exp (Real.log 2 * 1) = 2 := by simpa using h1
  rw [h6, h7, h8, h4, h5]; norm_num

private lemma H1_exp_at_one : H1_exp 1 = 0 := by
  unfold H1_exp; dsimp only
  have h1 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have h2 : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, h1]; norm_num
  have h3 : Real.exp (-2 * Real.log 2) = 1 / 4 := by
    rw [show -2 * Real.log 2 = -(Real.log 2 + Real.log 2) by ring, Real.exp_neg, Real.exp_add, h1]; norm_num
  have h4 : Real.exp (Real.log 2 * (1 - 2 / 1)) = 1 / 2 := by
    rw [show Real.log 2 * (1 - 2 / (1 : ℝ)) = -Real.log 2 by ring, h2]
  have h5 : Real.exp (Real.log 2 * (1 - 1 / 1)) = 1 := by
    rw [show Real.log 2 * (1 - 1 / (1 : ℝ)) = 0 by ring, Real.exp_zero]
  have h6 : Real.exp (-2 * Real.log 2 / 1) = 1 / 4 := by simpa using h3
  have h7 : Real.exp (-Real.log 2 / 1) = 1 / 2 := by simpa using h2
  have h8 : Real.exp (Real.log 2 * 1) = 2 := by simpa using h1
  rw [h6, h7, h8, h4, h5]; ring

private lemma H2_exp_at_one_pos : 0 < H2_exp 1 := by
  unfold H2_exp; dsimp only
  have h1 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have h2 : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, h1]; norm_num
  have h3 : Real.exp (-2 * Real.log 2) = 1 / 4 := by
    rw [show -2 * Real.log 2 = -(Real.log 2 + Real.log 2) by ring, Real.exp_neg, Real.exp_add, h1]; norm_num
  have h4 : Real.exp (Real.log 2 * (1 - 2 / 1)) = 1 / 2 := by
    rw [show Real.log 2 * (1 - 2 / (1 : ℝ)) = -Real.log 2 by ring, h2]
  have h5 : Real.exp (Real.log 2 * (1 - 1 / 1)) = 1 := by
    rw [show Real.log 2 * (1 - 1 / (1 : ℝ)) = 0 by ring, Real.exp_zero]
  have h6 : Real.exp (-2 * Real.log 2 / 1) = 1 / 4 := by simpa using h3
  have h7 : Real.exp (-Real.log 2 / 1) = 1 / 2 := by simpa using h2
  have h8 : Real.exp (Real.log 2 * 1) = 2 := by simpa using h1
  rw [h6, h7, h8, h4, h5]
  have hLlo : (693 / 1000 : ℝ) < Real.log 2 := lt_trans (by norm_num) log_two_bounds.1
  have hLhi : Real.log 2 < (694 / 1000 : ℝ) := lt_trans log_two_bounds.2 (by norm_num)
  have heq : 32 * Real.log 2 * (1 ^ 2 + (Real.log 2 - 1) * (1 - 2)) / 1 ^ 4 * (1 / 4) +
      8 * Real.log 2 ^ 2 / 1 ^ 3 * (1 / 2) +
      Real.log 2 * (-2 * Real.log 2 * 1 + Real.log 2 - 4) * 2 -
      4 * Real.log 2 * (Real.log 2 * (1 ^ 2 + 2) ^ 2 - 4 * 1) / 1 ^ 4 * (1 / 2) +
      4 * Real.log 2 * (Real.log 2 * (1 ^ 2 + 1) ^ 2 - 2 * 1) / 1 ^ 4 * 1 =
      8 * Real.log 2 * (1 - Real.log 2) := by ring
  rw [heq]; nlinarith

/-- Exact 7-term positive Bernstein certificate proving `P₁(x) ≤ 8/5` on `x ∈ [1/2, 1]`! -/
private lemma P1_bernstein_bound {L x : ℝ} (hLlo : (693 / 1000 : ℝ) < L)
    (hLhi : L < (694 / 1000 : ℝ)) (hx1 : (1 / 2 : ℝ) ≤ x) (hx2 : x ≤ 1) :
    L ^ 2 * (1 + x ^ 2) ^ 3 - 6 * L * x ^ 3 * (1 + x ^ 2) + 6 * x ^ 4 ≤ 8 / 5 := by
  have hx0 : 0 ≤ x := by linarith
  have h1 : L ^ 2 * (1 + x ^ 2) ^ 3 ≤ (694 / 1000 : ℝ) ^ 2 * (1 + x ^ 2) ^ 3 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have h2 : -6 * L * x ^ 3 * (1 + x ^ 2) ≤ -6 * (693 / 1000 : ℝ) * x ^ 3 * (1 + x ^ 2) := by
    have : 0 ≤ 6 * x ^ 3 * (1 + x ^ 2) := by positivity
    nlinarith
  set a : ℝ := 2 * x - 1
  set b : ℝ := 2 - 2 * x
  have ha : 0 ≤ a := by simp only [a]; linarith
  have hb : 0 ≤ b := by simp only [b]; linarith
  have hbern : (8 / 5 : ℝ) - ((694 / 1000 : ℝ) ^ 2 * (1 + x ^ 2) ^ 3 -
      6 * (693 / 1000 : ℝ) * x ^ 3 * (1 + x ^ 2) + 6 * x ^ 4) =
      (983 / 15625 : ℝ) * a ^ 6 + (95319 / 62500 : ℝ) * a ^ 5 * b +
      (857577 / 125000 : ℝ) * a ^ 4 * b ^ 2 + (6329479 / 500000 : ℝ) * a ^ 3 * b ^ 3 +
      (4601229 / 400000 : ℝ) * a ^ 2 * b ^ 4 + (829449 / 160000 : ℝ) * a * b ^ 5 +
      (119551 / 128000 : ℝ) * b ^ 6 := by
    simp only [a, b]; ring
  have hnn : 0 ≤ (8 / 5 : ℝ) - ((694 / 1000 : ℝ) ^ 2 * (1 + x ^ 2) ^ 3 -
      6 * (693 / 1000 : ℝ) * x ^ 3 * (1 + x ^ 2) + 6 * x ^ 4) := by
    rw [hbern]; positivity
  linarith

/-- **Key Analytic Sign Lemma:** `H'''(p) < 0` for EVERY `p ∈ [1, 2]`! -/
private lemma H3_exp_neg_on_Icc {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) : H3_exp p < 0 := by
  set L := Real.log 2
  have hLlo : (693 / 1000 : ℝ) < L := lt_trans (by norm_num) log_two_bounds.1
  have hLhi : L < (694 / 1000 : ℝ) := lt_trans log_two_bounds.2 (by norm_num)
  have hp0 : 0 < p := by linarith
  have hpne : p ≠ 0 := hp0.ne'
  set x : ℝ := 1 / p
  have hx1 : (1 / 2 : ℝ) ≤ x := by simp only [x]; rw [div_le_div_iff₀ (by norm_num) hp0]; linarith
  have hx2 : x ≤ 1 := by simp only [x]; rw [div_le_one hp0]; exact hp1
  have hx0 : 0 < x := by linarith
  unfold H3_exp
  -- Term 1: 32 * L * (...) / p^6 * exp(-2L/p) < 0
  have ht1 : 32 * L * (2 * L ^ 2 * p - 4 * L ^ 2 - 3 * L * p ^ 2 + 12 * L * p - 6 * p ^ 2) /
      p ^ 6 * Real.exp (-2 * L / p) < 0 := by
    set u : ℝ := p - 1
    have hu : 0 ≤ u := by simp only [u]; linarith
    have hpoly : -(2 * L ^ 2 * p - 4 * L ^ 2 - 3 * L * p ^ 2 + 12 * L * p - 6 * p ^ 2) =
        (6 - 9 * L + 2 * L ^ 2) + (12 - 6 * L - 2 * L ^ 2) * u + (6 + 3 * L) * u ^ 2 := by
      simp only [u]; ring
    have hc0 : 0 < 6 - 9 * L + 2 * L ^ 2 := by nlinarith
    have hc1 : 0 < 12 - 6 * L - 2 * L ^ 2 := by nlinarith
    have hc2 : 0 < 6 + 3 * L := by linarith
    have hneg : 2 * L ^ 2 * p - 4 * L ^ 2 - 3 * L * p ^ 2 + 12 * L * p - 6 * p ^ 2 < 0 := by
      nlinarith [sq_nonneg u]
    have hpos : 0 < 32 * L / p ^ 6 * Real.exp (-2 * L / p) := by positivity
    have hrew : 32 * L * (2 * L ^ 2 * p - 4 * L ^ 2 - 3 * L * p ^ 2 + 12 * L * p - 6 * p ^ 2) /
        p ^ 6 * Real.exp (-2 * L / p) =
        (32 * L / p ^ 6 * Real.exp (-2 * L / p)) *
        (2 * L ^ 2 * p - 4 * L ^ 2 - 3 * L * p ^ 2 + 12 * L * p - 6 * p ^ 2) := by ring
    rw [hrew]; nlinarith
  -- Term 2: 8 * L^2 * (L - 3 * p) / p^5 * exp(-L/p) < 0
  have ht2 : 8 * L ^ 2 * (L - 3 * p) / p ^ 5 * Real.exp (-L / p) < 0 := by
    have hneg : L - 3 * p < 0 := by linarith
    have hpos : 0 < 8 * L ^ 2 / p ^ 5 * Real.exp (-L / p) := by positivity
    have hrew : 8 * L ^ 2 * (L - 3 * p) / p ^ 5 * Real.exp (-L / p) =
        (8 * L ^ 2 / p ^ 5 * Real.exp (-L / p)) * (L - 3 * p) := by ring
    rw [hrew]; nlinarith
  -- Term 4: -4 * L * (...) / p^6 * exp(L*(p - 2/p)) ≤ 0 by EXACT SOS!
  have ht4 : 0 ≤ 4 * L * (L ^ 2 * (p ^ 2 + 2) ^ 3 - 12 * L * p * (p ^ 2 + 2) + 12 * p ^ 2) /
      p ^ 6 * Real.exp (L * (p - 2 / p)) := by
    have hsos : (1 + 2 * x ^ 2) *
        ((L ^ 2 * (p ^ 2 + 2) ^ 3 - 12 * L * p * (p ^ 2 + 2) + 12 * p ^ 2) / p ^ 6) =
        (L * (1 + 2 * x ^ 2) ^ 2 - 6 * x ^ 3) ^ 2 + 12 * x ^ 4 * (1 - x ^ 2) := by
      simp only [x]; field_simp [hpne]; ring
    have h1mx2 : 0 ≤ 1 - x ^ 2 := by nlinarith
    have hrhs_nn : 0 ≤ (L * (1 + 2 * x ^ 2) ^ 2 - 6 * x ^ 3) ^ 2 + 12 * x ^ 4 * (1 - x ^ 2) := by
      positivity
    have hfac_pos : 0 < 1 + 2 * x ^ 2 := by positivity
    have hq_nn : 0 ≤ (L ^ 2 * (p ^ 2 + 2) ^ 3 - 12 * L * p * (p ^ 2 + 2) + 12 * p ^ 2) / p ^ 6 := by
      nlinarith
    have hrew : 4 * L * (L ^ 2 * (p ^ 2 + 2) ^ 3 - 12 * L * p * (p ^ 2 + 2) + 12 * p ^ 2) /
        p ^ 6 * Real.exp (L * (p - 2 / p)) =
        (4 * L * Real.exp (L * (p - 2 / p))) *
        ((L ^ 2 * (p ^ 2 + 2) ^ 3 - 12 * L * p * (p ^ 2 + 2) + 12 * p ^ 2) / p ^ 6) := by ring
    rw [hrew]
    exact mul_nonneg (by positivity) hq_nn
  -- Terms 3 + 5: exp(L*p) * (4 * exp(-L*x) * L * P₁(x) - (2*p*L - L + 6) * L^2) < 0
  have ht35 : L ^ 2 * (-2 * L * p + L - 6) * Real.exp (L * p) +
      4 * L * (L ^ 2 * (p ^ 2 + 1) ^ 3 - 6 * L * p * (p ^ 2 + 1) + 6 * p ^ 2) /
        p ^ 6 * Real.exp (L * (p - 1 / p)) < 0 := by
    have hP1_eq : (L ^ 2 * (p ^ 2 + 1) ^ 3 - 6 * L * p * (p ^ 2 + 1) + 6 * p ^ 2) / p ^ 6 =
        L ^ 2 * (1 + x ^ 2) ^ 3 - 6 * L * x ^ 3 * (1 + x ^ 2) + 6 * x ^ 4 := by
      simp only [x]; field_simp [hpne]
    have hP1_le : L ^ 2 * (1 + x ^ 2) ^ 3 - 6 * L * x ^ 3 * (1 + x ^ 2) + 6 * x ^ 4 ≤ 8 / 5 :=
      P1_bernstein_bound hLlo hLhi hx1 hx2
    have hexp_split : Real.exp (L * (p - 1 / p)) = Real.exp (L * p) * Real.exp (-L * x) := by
      rw [← Real.exp_add]; congr 1; simp only [x]; ring
    have hexp_le : Real.exp (-L * x) ≤ 71 / 100 := by
      have h1 : Real.exp (-L * x) ≤ Real.exp (-L / 2) :=
        Real.exp_le_exp.mpr (by nlinarith only [hLlo, hx1])
      have hsq : Real.exp (-L / 2) ^ 2 = 1 / 2 := by
        rw [sq, ← Real.exp_add, show -L / 2 + -L / 2 = -L by ring,
            Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      have h2 : Real.exp (-L / 2) ≤ 71 / 100 := by
        have hpos := (Real.exp_pos (-L / 2)).le
        nlinarith only [hsq, hpos]
      exact le_trans h1 h2
    have hterm5_le : 4 * Real.exp (-L * x) * L *
        (L ^ 2 * (1 + x ^ 2) ^ 3 - 6 * L * x ^ 3 * (1 + x ^ 2) + 6 * x ^ 4) ≤
        4 * (71 / 100) * (694 / 1000) * (8 / 5) := by
      by_cases hP1_nn : 0 ≤ L ^ 2 * (1 + x ^ 2) ^ 3 - 6 * L * x ^ 3 * (1 + x ^ 2) + 6 * x ^ 4
      · have hA : 4 * Real.exp (-L * x) * L ≤ 4 * (71 / 100) * (694 / 1000) := by
          have hexp_pos : 0 < Real.exp (-L * x) := Real.exp_pos _
          nlinarith only [hexp_le, hexp_pos, hLlo, hLhi]
        exact mul_le_mul hA hP1_le hP1_nn (by norm_num)
      · push Not at hP1_nn
        have hleft_neg : 4 * Real.exp (-L * x) * L *
            (L ^ 2 * (1 + x ^ 2) ^ 3 - 6 * L * x ^ 3 * (1 + x ^ 2) + 6 * x ^ 4) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hP1_nn.le
        exact le_trans hleft_neg (by norm_num)
    have hterm3_ge : (693 / 1000 + 6 : ℝ) * (693 / 1000) ^ 2 ≤ (2 * L * p - L + 6) * L ^ 2 := by
      have hA : (693 / 1000 + 6 : ℝ) ≤ 2 * L * p - L + 6 := by nlinarith only [hLlo, hp1]
      have hB : (693 / 1000 : ℝ) ^ 2 ≤ L ^ 2 := by nlinarith only [hLlo]
      exact mul_le_mul hA hB (by norm_num) (by linarith only [hA])
    have hnum_strict : 4 * (71 / 100 : ℝ) * (694 / 1000) * (8 / 5) <
        (693 / 1000 + 6) * (693 / 1000) ^ 2 := by norm_num
    have hrew : L ^ 2 * (-2 * L * p + L - 6) * Real.exp (L * p) +
        4 * L * (L ^ 2 * (p ^ 2 + 1) ^ 3 - 6 * L * p * (p ^ 2 + 1) + 6 * p ^ 2) /
          p ^ 6 * Real.exp (L * (p - 1 / p)) =
        Real.exp (L * p) *
          (4 * Real.exp (-L * x) * L *
              (L ^ 2 * (1 + x ^ 2) ^ 3 - 6 * L * x ^ 3 * (1 + x ^ 2) + 6 * x ^ 4) -
            (2 * L * p - L + 6) * L ^ 2) := by
      rw [hexp_split, ← hP1_eq]; ring
    rw [hrew]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith only [hterm5_le, hterm3_ge, hnum_strict])
  linarith only [ht1, ht2, ht4, ht35]

/-- Helper: if `f a = 0` and `HasDerivAt f d a` with `d > 0`, then `f > 0` on `(a, a + δ)`. -/
private lemma exists_pos_right_of_hasDerivAt_pos {f : ℝ → ℝ} {a d : ℝ}
    (hf : HasDerivAt f d a) (hf0 : f a = 0) (hd : 0 < d) :
    ∃ δ > 0, ∀ x, a < x → x < a + δ → 0 < f x := by
  have ht := hasDerivAt_iff_tendsto_slope.mp hf
  rw [Metric.tendsto_nhds] at ht
  have hev := ht (d / 2) (half_pos hd)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨δ, hδ, fun x hax hxd => ?_⟩
  have hne : x ≠ a := hax.ne'
  have hdist : dist x a < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hax)]; linarith
  have hsl : dist (slope f a x) d < d / 2 := hball ⟨Metric.mem_ball.mpr hdist, hne⟩
  rw [Real.dist_eq, slope_def_field, hf0, sub_zero] at hsl
  have hgt : d / 2 < f x / (x - a) := by linarith [(abs_lt.mp hsl).1]
  have hmul : (d / 2) * (x - a) < f x := (lt_div_iff₀ (sub_pos.mpr hax)).mp hgt
  have hpos : 0 < (d / 2) * (x - a) := mul_pos (half_pos hd) (sub_pos.mpr hax)
  linarith

/-- **Theorem 3E Part 1 (Analytic Uniqueness & Global Sign Theorem):**
There exists a UNIQUE root `p_* ∈ (1, ∞)` of `g_pitchfork p = 0`, satisfying
`1.4154 < p_* < 1.4155`, such that `g_pitchfork p > 0` for ALL `p ∈ (1, p_*)` and
`g_pitchfork p < 0` for ALL `p ∈ (p_*, ∞)`! -/
theorem mi09_thm3E_pitchfork_unique_threshold :
    ∃ pstar : ℝ,
      (14154 / 10000 : ℝ) < pstar ∧ pstar < (14155 / 10000 : ℝ) ∧
      g_pitchfork pstar = 0 ∧
      (∀ p : ℝ, 1 < p → p < pstar → 0 < g_pitchfork p) ∧
      (∀ p : ℝ, pstar < p → g_pitchfork p < 0) ∧
      (∀ q : ℝ, 1 < q → g_pitchfork q = 0 → q = pstar) := by
  have hsign : ∀ p : ℝ, 0 < p → (0 < g_pitchfork p ↔ 0 < H_exp p) ∧
      (g_pitchfork p < 0 ↔ H_exp p < 0) ∧ (g_pitchfork p = 0 ↔ H_exp p = 0) := by
    intro p hp
    rw [g_pitchfork_eq_H hp, H_pitchfork_eq_H_exp]
    have hden : 0 < 4 * ((2 : ℝ) ^ (1 - 1 / p)) ^ 2 * (2 + (2 : ℝ) ^ p) := by positivity
    refine ⟨?_, ?_, ?_⟩
    · rw [div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_left hp]
    · constructor <;> intro h
      · by_contra hge; push Not at hge
        exact not_lt.mpr (div_nonneg (mul_nonneg hp.le hge) hden.le) h
      · exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp h) hden
    · rw [div_eq_zero_iff, or_iff_left hden.ne', mul_eq_zero, or_iff_right hp.ne']
  -- Step 1: H2_exp is strictly decreasing on [1, 2]
  have hH2_anti : StrictAntiOn H2_exp (Set.Icc 1 2) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 1 2)
    · intro x hx; exact (hasDerivAt_H2_exp (by linarith [hx.1])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_H2_exp (by linarith [hx.1])).deriv]
      exact H3_exp_neg_on_Icc hx.1.le hx.2.le
  -- Step 2: At most ONE root of H_exp in (1, 2] via Rolle twice!
  have h_uniq_Ioc : ∀ p₁ p₂ : ℝ, 1 < p₁ → p₁ < p₂ → p₂ ≤ 2 →
      H_exp p₁ = 0 → H_exp p₂ = 0 → False := by
    intro p₁ p₂ hp1 h12 hp2 h01 h02
    have hH_cont : ∀ a b : ℝ, 1 ≤ a → ContinuousOn H_exp (Set.Icc a b) := fun a b ha x hx =>
      (hasDerivAt_H_exp (by linarith [hx.1])).continuousAt.continuousWithinAt
    have hH1_cont : ∀ a b : ℝ, 1 ≤ a → ContinuousOn H1_exp (Set.Icc a b) := fun a b ha x hx =>
      (hasDerivAt_H1_exp (by linarith [hx.1])).continuousAt.continuousWithinAt
    obtain ⟨c₁, hc1, hHc1⟩ := exists_hasDerivAt_eq_zero hp1 (hH_cont 1 p₁ le_rfl)
      (by rw [H_exp_at_one, h01]) (fun x hx => hasDerivAt_H_exp (by linarith [hx.1]))
    obtain ⟨c₂, hc2, hHc2⟩ := exists_hasDerivAt_eq_zero h12 (hH_cont p₁ p₂ hp1.le)
      (by rw [h01, h02]) (fun x hx => hasDerivAt_H_exp (by linarith [hx.1]))
    have hc12 : c₁ < c₂ := lt_trans hc1.2 hc2.1
    obtain ⟨d₁, hd1, hHd1⟩ := exists_hasDerivAt_eq_zero hc1.1 (hH1_cont 1 c₁ le_rfl)
      (by rw [H1_exp_at_one, hHc1]) (fun x hx => hasDerivAt_H1_exp (by linarith [hx.1]))
    obtain ⟨d₂, hd2, hHd2⟩ := exists_hasDerivAt_eq_zero hc12 (hH1_cont c₁ c₂ hc1.1.le)
      (by rw [hHc1, hHc2]) (fun x hx => hasDerivAt_H1_exp (by linarith [hx.1, hc1.1]))
    have hd1_mem : d₁ ∈ Set.Icc (1 : ℝ) 2 := ⟨hd1.1.le, by linarith [hd1.2, hc1.2, h12, hp2]⟩
    have hd2_mem : d₂ ∈ Set.Icc (1 : ℝ) 2 := ⟨by linarith [hd2.1, hc1.1], by linarith [hd2.2, hc2.2, hp2]⟩
    have hlt := hH2_anti hd1_mem hd2_mem (lt_trans hd1.2 hd2.1)
    linarith
  -- Step 3: Existence of p_* ∈ (1.4154, 1.4155) by IVT on [-H_exp]
  have hpos_a : 0 < H_exp (14154 / 10000 : ℝ) := by
    rw [show (14154 / 10000 : ℝ) = (7077 / 5000 : ℝ) by norm_num, ← H_pitchfork_eq_H_exp]
    exact H_pitchfork_pos_14154
  have hneg_b : H_exp (14155 / 10000 : ℝ) < 0 := by
    rw [show (14155 / 10000 : ℝ) = (2831 / 2000 : ℝ) by norm_num, ← H_pitchfork_eq_H_exp]
    exact H_pitchfork_neg_14155
  have hcont_neg : ContinuousOn (fun x => -H_exp x) (Set.Icc (14154 / 10000 : ℝ) (14155 / 10000)) :=
    fun x hx => (hasDerivAt_H_exp (by linarith [hx.1])).continuousAt.neg.continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-H_exp (14154 / 10000 : ℝ)) (-H_exp (14155 / 10000 : ℝ)) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨pstar, hpstar_mem, hpstar_eq⟩ :=
    intermediate_value_Icc (by norm_num : (14154 / 10000 : ℝ) ≤ 14155 / 10000) hcont_neg h0_mem
  have hpstar_zero : H_exp pstar = 0 := by linarith
  have hpstar_gt : (14154 / 10000 : ℝ) < pstar := by
    rcases eq_or_lt_of_le hpstar_mem.1 with rfl | h; · linarith
    · exact h
  have hpstar_lt : pstar < (14155 / 10000 : ℝ) := by
    rcases eq_or_lt_of_le hpstar_mem.2 with rfl | h; · linarith
    · exact h
  -- Step 4: H_exp > 0 on ALL (1, pstar)
  have h_all_pos : ∀ p : ℝ, 1 < p → p < pstar → 0 < H_exp p := by
    -- First find some p0 ∈ (1, pstar) with H_exp p0 > 0 via H1(1)=0, H2(1)>0
    obtain ⟨δ, hδ, hH1_pos⟩ := exists_pos_right_of_hasDerivAt_pos
      (hasDerivAt_H1_exp (by norm_num)) H1_exp_at_one H2_exp_at_one_pos
    intro p hp1 hpp
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with h0 | hneg
    · exact h_uniq_Ioc p pstar hp1 hpp (by linarith) h0 hpstar_zero
    · set p0 : ℝ := 1 + min (δ / 2) ((p - 1) / 2)
      have hp0_gt1 : 1 < p0 := by
        have : 0 < min (δ / 2) ((p - 1) / 2) := lt_min (by linarith) (by linarith)
        simp only [p0]; linarith
      have hp0_ltp : p0 < p := by
        have : min (δ / 2) ((p - 1) / 2) ≤ (p - 1) / 2 := min_le_right _ _
        simp only [p0]; linarith
      have hH_p0_pos : 0 < H_exp p0 := by
        have hcont : ContinuousOn H_exp (Set.Icc 1 p0) := fun x hx =>
          (hasDerivAt_H_exp (by linarith [hx.1])).continuousAt.continuousWithinAt
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope H_exp H1_exp hp0_gt1 hcont
          (fun x hx => hasDerivAt_H_exp (by linarith [hx.1]))
        have hξ_lt : ξ < 1 + δ := by
          have hmin : min (δ / 2) ((p - 1) / 2) ≤ δ / 2 := min_le_left _ _
          have hξ2 : ξ < 1 + min (δ / 2) ((p - 1) / 2) := hξ.2
          linarith
        have hdpos : 0 < H1_exp ξ := hH1_pos ξ hξ.1 hξ_lt
        rw [H_exp_at_one, sub_zero] at hslope
        have : 0 < H_exp p0 / (p0 - 1) := by linarith
        exact (div_pos_iff_of_pos_right (by linarith)).mp this
      have hcont : ContinuousOn (fun x => -H_exp x) (Set.Icc p0 p) := fun x hx =>
        (hasDerivAt_H_exp (by linarith [hx.1])).continuousAt.neg.continuousWithinAt
      have h0_sub : (0 : ℝ) ∈ Set.Icc (-H_exp p0) (-H_exp p) := ⟨by linarith, by linarith⟩
      obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hp0_ltp.le hcont h0_sub
      have hr_zero : H_exp r = 0 := by linarith
      exact h_uniq_Ioc r pstar (by linarith [hr_mem.1]) (by linarith [hr_mem.2])
        (by linarith) hr_zero hpstar_zero
  -- Step 5: H_exp < 0 on ALL (pstar, ∞)
  have h_all_neg : ∀ p : ℝ, pstar < p → H_exp p < 0 := by
    intro p hpp
    by_cases hp2 : 2 ≤ p
    · rw [← H_pitchfork_eq_H_exp]; exact H_pitchfork_neg_of_ge_two hp2
    · push Not at hp2
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with h0 | hpos
      · exact h_uniq_Ioc pstar p (by linarith) hpp hp2.le hpstar_zero h0.symm
      · have hH2_neg : H_exp 2 < 0 := by
          rw [← H_pitchfork_eq_H_exp]; exact H_pitchfork_neg_of_ge_two le_rfl
        have hcont : ContinuousOn (fun x => -H_exp x) (Set.Icc p 2) := fun x hx =>
          (hasDerivAt_H_exp (by linarith [hx.1])).continuousAt.neg.continuousWithinAt
        have h0_sub : (0 : ℝ) ∈ Set.Icc (-H_exp p) (-H_exp 2) := ⟨by linarith, by linarith⟩
        obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hp2.le hcont h0_sub
        have hr_zero : H_exp r = 0 := by linarith
        exact h_uniq_Ioc pstar r (by linarith) (by linarith [hr_mem.1]) hr_mem.2 hpstar_zero hr_zero
  -- Step 6: Package everything via hsign!
  refine ⟨pstar, hpstar_gt, hpstar_lt, (hsign pstar (by linarith)).2.2.mpr hpstar_zero,
    fun p hp1 hpp => (hsign p (by linarith)).1.mpr (h_all_pos p hp1 hpp),
    fun p hpp => (hsign p (by linarith)).2.1.mpr (h_all_neg p hpp),
    fun q hq1 hq0 => ?_⟩
  have hH0 : H_exp q = 0 := (hsign q (by linarith)).2.2.mp hq0
  rcases lt_trichotomy q pstar with hlt | rfl | hgt
  · linarith [h_all_pos q hq1 hlt]
  · rfl
  · linarith [h_all_neg q hgt]

/-! ### From `g_pitchfork p > 0` to `n = 3, m = 2` Rank-1 Witnesses for ALL `p ∈ (1, p_*)` -/

/-- Generic second-derivative rule at `0` for `t ↦ (f t)^p`:
given `HasDerivAt f (f' t) t` near `0` and `HasDerivAt f' f''0 0` with `f 0 > 0`. -/
private lemma hasDerivAt_rpow_comp_first {f f' : ℝ → ℝ} {p t : ℝ}
    (hf : HasDerivAt f (f' t) t) (hft : 0 < f t) :
    HasDerivAt (fun x => (f x) ^ p) (p * (f t) ^ (p - 1) * f' t) t := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ p) (p * (f t) ^ (p - 1)) (f t) :=
    Real.hasDerivAt_rpow_const (Or.inl hft.ne')
  simpa [Function.comp_def, mul_assoc] using h1.comp t hf

private lemma hasDerivAt_rpow_comp_second {f f' : ℝ → ℝ} {p f''0 : ℝ}
    (hf0 : HasDerivAt f (f' 0) 0) (hf'0 : HasDerivAt f' f''0 0) (hpos : 0 < f 0) :
    HasDerivAt (fun x => p * (f x) ^ (p - 1) * f' x)
      (p * (p - 1) * (f 0) ^ (p - 2) * (f' 0) ^ 2 + p * (f 0) ^ (p - 1) * f''0) 0 := by
  have h1 : HasDerivAt (fun x => (f x) ^ (p - 1)) ((p - 1) * (f 0) ^ ((p - 1) - 1) * f' 0) 0 :=
    hasDerivAt_rpow_comp_first hf0 hpos
  have h2 := (h1.const_mul p).mul hf'0
  convert h2 using 1
  rw [show (p - 1) - 1 = p - 2 by ring]; ring

/-- **Theorem 3E Part 2 (Strict Improvement Over Hernandez in `n = 3, m = 2` for ALL `p ∈ (1, p_*)`):**
For EVERY `p > 1` with `g_pitchfork p > 0` (in particular, EVERY `p ∈ (1, p_*)`), there exist TWO
explicit real rank-1 `3 × 3` matrices `A₁ = u₁ v₁ᵀ, A₂ = u₂ v₂ᵀ` strictly beating `hernandezLP p`! -/
theorem mi09_thm3E_dim3_beats_hernandez_of_g_pos {p : ℝ} (hp : 1 < p) (hg : 0 < g_pitchfork p) :
    ∃ u₁ v₁ u₂ v₂ : Fin 3 → ℝ,
      let A1 := realRank1 u₁ v₁
      let A2 := realRank1 u₂ v₂
      hernandezLP p * schattenP (symModulus_add_posSemidef A1 A2) p <
        schattenP (symModulus_posSemidef (A1 + A2)) p := by
  have hp0 : 0 < p := by linarith
  set a : ℝ := (2 : ℝ) ^ ((1 - 1 / p) / 2)
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  set s : ℝ := a ^ 2
  have hs1 : 1 < s := by
    have he : (0 : ℝ) < 1 - 1 / p := by rw [sub_pos, div_lt_one hp0]; exact hp
    have h1 : (2 : ℝ) ^ (0 : ℝ) < (2 : ℝ) ^ ((1 - 1 / p) / 2) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    simp only [Real.rpow_zero] at h1
    simp only [s]; nlinarith
  set M : ℝ := hernandezLP_pow p
  -- Define c1(t) = √((s+t)(1+t)), c2(t) = √((1-t)(s-t)) and their exact derivatives on (-1, 1)
  set c1 : ℝ → ℝ := fun t => Real.sqrt ((s + t) * (1 + t))
  set c2 : ℝ → ℝ := fun t => Real.sqrt ((1 - t) * (s - t))
  set c1' : ℝ → ℝ := fun t => (s + 1 + 2 * t) / (2 * c1 t)
  set c2' : ℝ → ℝ := fun t => (-(s + 1) + 2 * t) / (2 * c2 t)
  have hc1_pos : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 < c1 t := fun t ht =>
    Real.sqrt_pos.mpr (mul_pos (by linarith [ht.1]) (by linarith [ht.1]))
  have hc2_pos : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 < c2 t := fun t ht =>
    Real.sqrt_pos.mpr (mul_pos (by linarith [ht.2]) (by linarith [ht.2]))
  have hc1_0 : c1 0 = a := by
    simp only [c1, s, add_zero, mul_one, Real.sqrt_sq ha.le]
  have hc2_0 : c2 0 = a := by
    simp only [c2, s, sub_zero, one_mul, Real.sqrt_sq ha.le]
  have hc1_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt c1 (c1' t) t := by
    intro t ht
    have hq_pos : 0 < (s + t) * (1 + t) := mul_pos (by linarith [ht.1]) (by linarith [ht.1])
    have hq : HasDerivAt (fun x => (s + x) * (1 + x)) (s + 1 + 2 * t) t := by
      have ha' : HasDerivAt (fun x => s + x) 1 t := (hasDerivAt_id t).const_add s
      have hb' : HasDerivAt (fun x => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
      convert ha'.mul hb' using 1; ring
    have hsqrt : HasDerivAt (fun y : ℝ => y ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * ((s + t) * (1 + t)) ^ ((1 / 2 : ℝ) - 1))
        ((s + t) * (1 + t)) := Real.hasDerivAt_rpow_const (Or.inl hq_pos.ne')
    have hcomp := hsqrt.comp t hq
    have heq : ((fun y : ℝ => y ^ (1 / 2 : ℝ)) ∘ fun x => (s + x) * (1 + x)) = c1 := by
      funext x; exact (Real.sqrt_eq_rpow _).symm
    rw [heq] at hcomp
    convert hcomp using 1
    simp only [c1', c1]
    rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg hq_pos.le]
    field_simp [(Real.rpow_pos_of_pos hq_pos _).ne']
  have hc2_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt c2 (c2' t) t := by
    intro t ht
    have hq_pos : 0 < (1 - t) * (s - t) := mul_pos (by linarith [ht.2]) (by linarith [ht.2])
    have hq : HasDerivAt (fun x => (1 - x) * (s - x)) (-(s + 1) + 2 * t) t := by
      have ha' : HasDerivAt (fun x => 1 - x) (-1) t := by simpa using (hasDerivAt_id t).const_sub 1
      have hb' : HasDerivAt (fun x => s - x) (-1) t := by simpa using (hasDerivAt_id t).const_sub s
      convert ha'.mul hb' using 1; ring
    have hsqrt : HasDerivAt (fun y : ℝ => y ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * ((1 - t) * (s - t)) ^ ((1 / 2 : ℝ) - 1))
        ((1 - t) * (s - t)) := Real.hasDerivAt_rpow_const (Or.inl hq_pos.ne')
    have hcomp := hsqrt.comp t hq
    have heq : ((fun y : ℝ => y ^ (1 / 2 : ℝ)) ∘ fun x => (1 - x) * (s - x)) = c2 := by
      funext x; exact (Real.sqrt_eq_rpow _).symm
    rw [heq] at hcomp
    convert hcomp using 1
    simp only [c2', c2]
    rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg hq_pos.le]
    field_simp [(Real.rpow_pos_of_pos hq_pos _).ne']
  have hc1'_0 : c1' 0 = (a ^ 2 + 1) / (2 * a) := by simp [c1', hc1_0, s]
  have hc2'_0 : c2' 0 = -(a ^ 2 + 1) / (2 * a) := by simp [c2', hc2_0, s]
  have hc1''_0 : HasDerivAt c1' (-(a ^ 2 - 1) ^ 2 / (4 * a ^ 3)) 0 := by
    have hnum : HasDerivAt (fun x => s + 1 + 2 * x) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_add (s + 1)
    have hden : HasDerivAt (fun x => 2 * c1 x) (2 * c1' 0) 0 :=
      (hc1_deriv 0 ⟨by norm_num, by norm_num⟩).const_mul 2
    have hq := hnum.div hden (by rw [hc1_0]; positivity)
    convert hq using 1
    rw [hc1_0, hc1'_0]; simp only [s]; field_simp [ha.ne']; ring
  have hc2''_0 : HasDerivAt c2' (-(a ^ 2 - 1) ^ 2 / (4 * a ^ 3)) 0 := by
    have hnum : HasDerivAt (fun x => -(s + 1) + 2 * x) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_add (-(s + 1))
    have hden : HasDerivAt (fun x => 2 * c2 x) (2 * c2' 0) 0 :=
      (hc2_deriv 0 ⟨by norm_num, by norm_num⟩).const_mul 2
    have hq := hnum.div hden (by rw [hc2_0]; positivity)
    convert hq using 1
    rw [hc2_0, hc2'_0]; simp only [s]; field_simp [ha.ne']; ring
  -- Now define φ(t) = N3_fn p s t - M * D3_fn p s t and its exact first derivative φ1(t)
  set φ : ℝ → ℝ := fun t => N3_fn p s t - M * D3_fn p s t
  set φ1 : ℝ → ℝ := fun t =>
    p * (c1 t) ^ (p - 1) * c1' t +
    p * (c1 t + c2 t) ^ (p - 1) * (c1' t + c2' t) +
    p * (c2 t) ^ (p - 1) * c2' t -
    M * (p * (s + t) ^ (p - 1) * 1 + p * (s - t) ^ (p - 1) * (-1))
  have hφ_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt φ (φ1 t) t := by
    intro t ht
    have hN1 := hasDerivAt_rpow_comp_first (p := p) (hc1_deriv t ht) (hc1_pos t ht)
    have h12 : HasDerivAt (fun x => c1 x + c2 x) (c1' t + c2' t) t :=
      (hc1_deriv t ht).add (hc2_deriv t ht)
    have hN2 := hasDerivAt_rpow_comp_first (f := fun x => c1 x + c2 x) (f' := fun x => c1' x + c2' x)
      (p := p) h12 (add_pos (hc1_pos t ht) (hc2_pos t ht))
    have hN3 := hasDerivAt_rpow_comp_first (p := p) (hc2_deriv t ht) (hc2_pos t ht)
    have hD1 := hasDerivAt_rpow_comp_first (f := fun x => s + x) (f' := fun _ => 1)
      (p := p) ((hasDerivAt_id t).const_add s) (by linarith [ht.1])
    have hD3 := hasDerivAt_rpow_comp_first (f := fun x => s - x) (f' := fun _ => -1)
      (p := p) (by simpa using (hasDerivAt_id t).const_sub s) (by linarith [ht.2])
    have hD := (hD1.add_const ((2 : ℝ) ^ p)).fun_add hD3
    have htot := ((hN1.fun_add hN2).fun_add hN3).fun_sub (hD.const_mul M)
    have hfun : (fun x => c1 x ^ p + (c1 x + c2 x) ^ p + c2 x ^ p -
        M * ((s + x) ^ p + 2 ^ p + (s - x) ^ p)) = φ := by
      funext x; simp only [φ, N3_fn, D3_fn, c1, c2]
    rw [hfun] at htot
    exact htot
  have hφ_0 : φ 0 = 0 := by
    simp only [φ, N3_fn, D3_fn, add_zero, sub_zero, mul_one, one_mul, s, Real.sqrt_sq ha.le, M]
    have hbal := hernandez_balance_eq hp0
    dsimp only at hbal
    have h2a : a + a = 2 * a := by ring
    rw [h2a]
    linarith
  have hφ1_0 : φ1 0 = 0 := by
    simp only [φ1, hc1_0, hc2_0, hc1'_0, hc2'_0, add_zero, sub_zero]
    ring
  -- Compute exact φ''(0) = N3(0) * g_pitchfork p > 0!
  set N0 : ℝ := 2 * a ^ p + (2 * a) ^ p
  have hN0_pos : 0 < N0 := by positivity
  have hφ2_0 : HasDerivAt φ1 (N0 * g_pitchfork p) 0 := by
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hA := hasDerivAt_rpow_comp_second (p := p) (hc1_deriv 0 h0_mem) hc1''_0 (hc1_pos 0 h0_mem)
    have h12_0 : HasDerivAt (fun x => c1 x + c2 x) (c1' 0 + c2' 0) 0 :=
      (hc1_deriv 0 h0_mem).add (hc2_deriv 0 h0_mem)
    have h12'_0 : HasDerivAt (fun x => c1' x + c2' x)
        (-(a ^ 2 - 1) ^ 2 / (4 * a ^ 3) + -(a ^ 2 - 1) ^ 2 / (4 * a ^ 3)) 0 :=
      hc1''_0.add hc2''_0
    have hB := hasDerivAt_rpow_comp_second (f := fun x => c1 x + c2 x) (f' := fun x => c1' x + c2' x)
      (p := p) h12_0 h12'_0 (add_pos (hc1_pos 0 h0_mem) (hc2_pos 0 h0_mem))
    have hC := hasDerivAt_rpow_comp_second (p := p) (hc2_deriv 0 h0_mem) hc2''_0 (hc2_pos 0 h0_mem)
    have hD1 := hasDerivAt_rpow_comp_second (f := fun x => s + x) (f' := fun _ => 1)
      (p := p) ((hasDerivAt_id (0 : ℝ)).const_add s) (hasDerivAt_const 0 (1 : ℝ)) (by linarith)
    have hD3 := hasDerivAt_rpow_comp_second (f := fun x => s - x) (f' := fun _ => -1)
      (p := p) (by simpa using (hasDerivAt_id (0 : ℝ)).const_sub s) (hasDerivAt_const 0 (-1 : ℝ)) (by linarith)
    have htot := ((hA.add hB).add hC).sub ((hD1.add hD3).const_mul M)
    convert htot using 1
    -- Pure algebraic identity: φ''(0) = N0 * g_pitchfork p!
    simp only [hc1_0, hc2_0, hc1'_0, hc2'_0, add_zero, sub_zero, s, M, N0]
    have hD0 : (2 : ℝ) ^ p + 2 * a ^ (2 * p) ≠ 0 := by positivity
    have hM_eq : hernandezLP_pow p = (2 * a ^ p + (2 * a) ^ p) / ((2 : ℝ) ^ p + 2 * a ^ (2 * p)) := by
      have hbal : 2 * a ^ p + (2 * a) ^ p = hernandezLP_pow p * (2 * (a ^ 2) ^ p + (2 : ℝ) ^ p) :=
        hernandez_balance_eq hp0
      have ha2p : (a ^ 2) ^ p = a ^ (2 * p) := by
        rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le]; norm_num
      rw [ha2p] at hbal
      rw [eq_div_iff hD0]; linarith
    have ha_pm1 : a ^ (p - 1) = a ^ (p - 4) * a ^ 3 := by
      rw [← Real.rpow_natCast a 3, ← Real.rpow_add ha]; congr 1; push_cast; ring
    have ha_pm2 : a ^ (p - 2) = a ^ (p - 4) * a ^ 2 := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha]; congr 1; push_cast; ring
    have h2a_pm1 : (a + a) ^ (p - 1) = (2 : ℝ) ^ p / 2 * (a ^ (p - 4) * a ^ 3) := by
      rw [show a + a = 2 * a by ring, Real.mul_rpow (by norm_num) ha.le,
          Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, ha_pm1]
    have ha2_pm2 : (a ^ 2) ^ (p - 2) = a ^ (2 * p - 4) := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le]; congr 1; push_cast; ring
    have hg_eq : g_pitchfork p =
        p * (-a ^ (p - 4) * ((2 : ℝ) ^ p + 2 * a ^ (2 * p)) *
              ((2 : ℝ) ^ p * (a ^ 2 - 1) ^ 2 + 4 * (a ^ 4 + 1) - 2 * p * (a ^ 2 + 1) ^ 2) -
            8 * a ^ (2 * p - 4) * (2 * a ^ p + (2 * a) ^ p) * (p - 1)) /
          (4 * ((2 : ℝ) ^ p + 2 * a ^ (2 * p)) * (2 * a ^ p + (2 * a) ^ p)) := rfl
    rw [hg_eq, hM_eq, ha_pm1, ha_pm2, h2a_pm1, ha2_pm2]
    have hN0_ne : 2 * a ^ p + (2 * a) ^ p ≠ 0 := by positivity
    field_simp [ha.ne', hD0, hN0_ne]
    ring
  -- Step 3: From φ1(0) = 0 and φ1'(0) > 0, get δ > 0 with φ1 > 0 on (0, δ), then MVT!
  obtain ⟨δ, hδ, hφ1_pos⟩ := exists_pos_right_of_hasDerivAt_pos hφ2_0 hφ1_0 (mul_pos hN0_pos hg)
  set t0 : ℝ := min (δ / 2) (1 / 2)
  have ht0_pos : 0 < t0 := lt_min (by linarith) (by norm_num)
  have ht0_lt1 : t0 < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have ht0_ltδ : t0 < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hcont : ContinuousOn φ (Set.Icc 0 t0) := fun t ht =>
    (hφ_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ1 ht0_pos hcont
    (fun t ht => hφ_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hφ1_ξ : 0 < φ1 ξ := hφ1_pos ξ hξ.1 (by linarith [hξ.2, ht0_ltδ])
  rw [hφ_0, sub_zero, sub_zero] at hslope
  have hφ_t0_pos : 0 < φ t0 := (div_pos_iff_of_pos_right ht0_pos).mp (by linarith)
  have hgt : hernandezLP_pow p * D3_fn p s t0 < N3_fn p s t0 := by
    simp only [φ, M] at hφ_t0_pos; linarith
  refine ⟨wit3_up s t0, wit3_vp s t0, wit3_um s t0, wit3_vm s t0, ?_⟩
  exact wit3_beats_of_N3_gt hp0 (by linarith) (by linarith) (by linarith) (by linarith) hgt

/-- **Theorem 3E Master Corollary:** Unifies Parts 1 & 2 into a single headline statement. -/
theorem mi09_thm3E_dim3_beats_hernandez_all_lt_pstar :
    ∃ pstar : ℝ,
      (14154 / 10000 : ℝ) < pstar ∧ pstar < (14155 / 10000 : ℝ) ∧
      g_pitchfork pstar = 0 ∧
      (∀ p : ℝ, pstar < p → g_pitchfork p < 0) ∧
      (∀ p : ℝ, 1 < p → p < pstar →
        ∃ u₁ v₁ u₂ v₂ : Fin 3 → ℝ,
          let A1 := realRank1 u₁ v₁
          let A2 := realRank1 u₂ v₂
          hernandezLP p * schattenP (symModulus_add_posSemidef A1 A2) p <
            schattenP (symModulus_posSemidef (A1 + A2)) p) := by
  obtain ⟨pstar, hlo, hhi, hz, hpos, hneg, _⟩ := mi09_thm3E_pitchfork_unique_threshold
  exact ⟨pstar, hlo, hhi, hz, hneg, fun p hp1 hpp =>
    mi09_thm3E_dim3_beats_hernandez_of_g_pos hp1 (hpos p hp1 hpp)⟩

/-! ### Concrete `p = 5/4` Real Rank-1 `3 × 3` Witness (Pure Integer Powers!) -/

private lemma rpow_five_fourths_ge {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (h : b ^ 4 ≤ x ^ 5) :
    b ≤ x ^ (5 / 4 : ℝ) := by
  have h1 : (b ^ (4 : ℕ)) ^ (1 / 4 : ℝ) ≤ (x ^ (5 : ℕ)) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) h (by norm_num)
  rw [← Real.rpow_natCast b 4, ← Real.rpow_mul hb,
      ← Real.rpow_natCast x 5, ← Real.rpow_mul hx] at h1
  norm_num at h1
  exact h1

private lemma rpow_five_fourths_le {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (h : x ^ 5 ≤ b ^ 4) :
    x ^ (5 / 4 : ℝ) ≤ b := by
  have h1 : (x ^ (5 : ℕ)) ^ (1 / 4 : ℝ) ≤ (b ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) h (by norm_num)
  rw [← Real.rpow_natCast b 4, ← Real.rpow_mul hb,
      ← Real.rpow_natCast x 5, ← Real.rpow_mul hx] at h1
  norm_num at h1
  exact h1

private lemma two_rpow_neg_eighth_le {k : ℕ} {b : ℝ} (hb : 0 < b) (h : 1 ≤ b ^ 8 * (2 : ℝ) ^ k) :
    (2 : ℝ) ^ (-(k : ℝ) / 8) ≤ b := by
  have h1 : (1 : ℝ) ≤ (b * (2 : ℝ) ^ ((k : ℝ) / 8)) ^ (8 : ℕ) := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((k : ℝ) / 8)) 8,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : (k : ℝ) / 8 * ((8 : ℕ) : ℝ) = (k : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]; exact h
  have h2 : (1 : ℝ) ≤ b * (2 : ℝ) ^ ((k : ℝ) / 8) := by
    by_contra hlt; push Not at hlt
    have hnn : 0 ≤ b * (2 : ℝ) ^ ((k : ℝ) / 8) := by positivity
    have hpow : (b * (2 : ℝ) ^ ((k : ℝ) / 8)) ^ (8 : ℕ) < 1 ^ (8 : ℕ) :=
      pow_lt_pow_left₀ hlt hnn (by norm_num)
    norm_num at hpow; linarith
  have h2pos : 0 < (2 : ℝ) ^ ((k : ℝ) / 8) := Real.rpow_pos_of_pos (by norm_num) _
  rw [show -(k : ℝ) / 8 = -((k : ℝ) / 8) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  exact (inv_le_iff_one_le_mul₀ h2pos).mpr (by linarith)

/-- **Theorem 3E Part 3 (Explicit Concrete `n = 3, m = 2` Rank-1 Witness at `p = 5/4`):**
The explicit rational-parameter rank-1 pair `wit3A1 (23/20) (2/5)`, `wit3A2 (23/20) (2/5)` strictly
beats `hernandezLP (5/4)` (proved unconditionally via pure 2nd/4th/5th/8th integer powers!). -/
theorem mi09_thm3E_dim3_witness_p_five_fourths :
    let A1 := wit3A1 (23 / 20) (2 / 5)
    let A2 := wit3A2 (23 / 20) (2 / 5)
    hernandezLP (5 / 4) * schattenP (symModulus_add_posSemidef A1 A2) (5 / 4) <
      schattenP (symModulus_posSemidef (A1 + A2)) (5 / 4) := by
  apply wit3_beats_of_N3_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold N3_fn D3_fn hernandezLP_pow
  have hc1 : (147309 / 100000 : ℝ) ≤ Real.sqrt ((23 / 20 + 2 / 5) * (1 + 2 / 5)) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hc2 : (33541 / 50000 : ℝ) ≤ Real.sqrt ((1 - 2 / 5) * (23 / 20 - 2 / 5)) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hn1 : (10143 / 6250 : ℝ) ≤ (Real.sqrt ((23 / 20 + 2 / 5) * (1 + 2 / 5))) ^ (5 / 4 : ℝ) :=
    le_trans (rpow_five_fourths_ge (x := 147309 / 100000) (by norm_num) (by norm_num) (by norm_num))
      (Real.rpow_le_rpow (by norm_num) hc1 (by norm_num))
  have hn2 : (129711 / 50000 : ℝ) ≤
      (Real.sqrt ((23 / 20 + 2 / 5) * (1 + 2 / 5)) + Real.sqrt ((1 - 2 / 5) * (23 / 20 - 2 / 5))) ^ (5 / 4 : ℝ) :=
    le_trans (rpow_five_fourths_ge (x := 147309 / 100000 + 33541 / 50000) (by norm_num) (by norm_num) (by norm_num))
      (Real.rpow_le_rpow (by norm_num) (by linarith only [hc1, hc2]) (by norm_num))
  have hn3 : (60709 / 100000 : ℝ) ≤ (Real.sqrt ((1 - 2 / 5) * (23 / 20 - 2 / 5))) ^ (5 / 4 : ℝ) :=
    le_trans (rpow_five_fourths_ge (x := 33541 / 50000) (by norm_num) (by norm_num) (by norm_num))
      (Real.rpow_le_rpow (by norm_num) hc2 (by norm_num))
  have hd1 : (23 / 20 + 2 / 5 : ℝ) ^ (5 / 4 : ℝ) ≤ 43237 / 25000 :=
    rpow_five_fourths_le (by norm_num) (by norm_num) (by norm_num)
  have hd2 : (2 : ℝ) ^ (5 / 4 : ℝ) ≤ 118921 / 50000 :=
    rpow_five_fourths_le (by norm_num) (by norm_num) (by norm_num)
  have hd3 : (23 / 20 - 2 / 5 : ℝ) ^ (5 / 4 : ℝ) ≤ 17449 / 25000 :=
    rpow_five_fourths_le (by norm_num) (by norm_num) (by norm_num)
  have hr1 : (2 : ℝ) ^ (((5 / 4 : ℝ) - 3) / 2) ≤ 27263 / 50000 := by
    rw [show ((5 / 4 : ℝ) - 3) / 2 = -((7 : ℕ) : ℝ) / 8 by norm_num]
    exact two_rpow_neg_eighth_le (by norm_num) (by norm_num)
  have hr2 : (2 : ℝ) ^ (-((5 / 4 : ℝ) + 1) / 2) ≤ 45851 / 100000 := by
    rw [show -((5 / 4 : ℝ) + 1) / 2 = -((9 : ℕ) : ℝ) / 8 by norm_num]
    exact two_rpow_neg_eighth_le (by norm_num) (by norm_num)
  have hLp : (2 : ℝ) ^ (((5 / 4 : ℝ) - 3) / 2) + (2 : ℝ) ^ (-((5 / 4 : ℝ) + 1) / 2) ≤
      27263 / 50000 + 45851 / 100000 := add_le_add hr1 hr2
  have hD : (23 / 20 + 2 / 5 : ℝ) ^ (5 / 4 : ℝ) + (2 : ℝ) ^ (5 / 4 : ℝ) +
      (23 / 20 - 2 / 5 : ℝ) ^ (5 / 4 : ℝ) ≤ 43237 / 25000 + 118921 / 50000 + 17449 / 25000 := by
    linarith
  have hD_nn : 0 ≤ (23 / 20 + 2 / 5 : ℝ) ^ (5 / 4 : ℝ) + (2 : ℝ) ^ (5 / 4 : ℝ) +
      (23 / 20 - 2 / 5 : ℝ) ^ (5 / 4 : ℝ) := by positivity
  have hmul : ((2 : ℝ) ^ (((5 / 4 : ℝ) - 3) / 2) + (2 : ℝ) ^ (-((5 / 4 : ℝ) + 1) / 2)) *
      ((23 / 20 + 2 / 5 : ℝ) ^ (5 / 4 : ℝ) + (2 : ℝ) ^ (5 / 4 : ℝ) +
        (23 / 20 - 2 / 5 : ℝ) ^ (5 / 4 : ℝ)) ≤
      (27263 / 50000 + 45851 / 100000) * (43237 / 25000 + 118921 / 50000 + 17449 / 25000) :=
    mul_le_mul hLp hD hD_nn (by norm_num)
  have hN : (10143 / 6250 + 129711 / 50000 + 60709 / 100000 : ℝ) ≤
      (Real.sqrt ((23 / 20 + 2 / 5) * (1 + 2 / 5))) ^ (5 / 4 : ℝ) +
      (Real.sqrt ((23 / 20 + 2 / 5) * (1 + 2 / 5)) + Real.sqrt ((1 - 2 / 5) * (23 / 20 - 2 / 5))) ^ (5 / 4 : ℝ) +
      (Real.sqrt ((1 - 2 / 5) * (23 / 20 - 2 / 5))) ^ (5 / 4 : ℝ) := by linarith
  have hgap : (27263 / 50000 + 45851 / 100000 : ℝ) *
      (43237 / 25000 + 118921 / 50000 + 17449 / 25000) <
      10143 / 6250 + 129711 / 50000 + 60709 / 100000 := by norm_num
  linarith

end PitchforkBifurcation

end MI09.Lower
