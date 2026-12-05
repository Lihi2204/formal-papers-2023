module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rabia Hameed, Sidra Nosheen, "Relationship
   between the 2n-points binary and (3n-1)-points quaternary approximating subdivision schemes",
   arXiv:2305.07115 (v1), https://arxiv.org/abs/2305.07115. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07115.HolderBasics

import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Spectral, Determinant, and Hölder Bounding Tools for Concrete Schemes

This module provides reusable tools for deriving sharp lower and upper bounds on the Hölder
regularities (`holderRegularity` and `paperHolderRegularity`) of concrete binary and quaternary
subdivision schemes: 1-step and 2-step `L^∞` operator-norm bounds, Perron-root lower bounds via
similarity invariance, Collatz–Wielandt, intermediate-value determinant sign changes, and LU
triangularization determinant formulas. All results are proved under standard Lean axioms.

## Main declarations

* `holderRegularity_gt_of_opNorm_pow_lt`, `paperHolderRegularity_gt_of_opNorm_pow_lt`:
  strict lower bounds from 1-step `L^∞` operator-norm bounds.
* `holderRegularity_gt_of_prod2_opNorm_pow_lt`, `paperHolderRegularity_gt_of_prod2_opNorm_pow_lt`:
  strict lower bounds from 2-step product `L^∞` operator-norm bounds.
* `holderRegularity_lt_of_perronRoot_pow_gt`, `paperHolderRegularity_lt_of_perronRoot_pow_gt`:
  strict upper bounds from Perron-root lower bounds.
* `perronRoot_eq_of_similar`: similarity invariance of `Matrix.perronRoot`.
* `collatz_wielandt_le_perronRoot`: Collatz–Wielandt lower bound for nonnegative matrices.
* `le_perronRoot_of_det_sign_change`, `le_perronRoot_of_det_neg_pos`:
  intermediate-value determinant sign-change lower bounds on `Matrix.perronRoot`.
* `det_eq_of_unitLower_mul_eq_upper`: LU-factorization determinant identity.

## Source correspondence

Supports the concrete Hölder regularity evaluations in Section 4 of
Rabia Hameed and Sidra Nosheen, *Relationship Between the $2n$-points Binary and
$(3n-1)$-points Quaternary Approximating Subdivision Schemes*, `arXiv:2305.07115v1`.
-/

public section

namespace Papers.arxiv_2305_07115

open scoped Matrix NNReal Matrix.Norms.Operator

private lemma sub_logb_gt_of_le_of_pow_lt {s p a b : ℕ} {ξ M r₀ : ℝ}
    (hs : 2 ≤ s) (hb : 0 < b) (hM : 0 < M) (hξ_pos : 0 < ξ) (hξ_le : ξ ≤ M)
    (hpow : M ^ b < (s : ℝ) ^ a) (hgap : (a : ℝ) / (b : ℝ) ≤ (p : ℝ) - r₀) :
    r₀ < (p : ℝ) - Real.logb (s : ℝ) ξ := by
  have hs1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (show 1 < s by omega)
  have hlog_le := Real.logb_le_logb_of_le hs1 hξ_pos hξ_le
  have hlog_lt := Real.logb_lt_logb hs1 (pow_pos hM b) hpow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one hs1, mul_one] at hlog_lt
  have hM_lt : Real.logb (s : ℝ) M < (a : ℝ) / (b : ℝ) :=
    (lt_div_iff₀ (Nat.cast_pos.mpr hb)).mpr (by linarith)
  linarith

private lemma sub_logb_gt_of_sq_le_of_pow_lt {s p a b : ℕ} {ξ M r₀ : ℝ}
    (hs : 2 ≤ s) (hb : 0 < b) (hM : 0 < M) (hξ_pos : 0 < ξ) (hξ_sq : ξ ^ 2 ≤ M)
    (hpow : M ^ b < ((s : ℝ) ^ 2) ^ a) (hgap : (a : ℝ) / (b : ℝ) ≤ (p : ℝ) - r₀) :
    r₀ < (p : ℝ) - Real.logb (s : ℝ) ξ := by
  have hs1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (show 1 < s by omega)
  have hlog_le := Real.logb_le_logb_of_le hs1 (pow_pos hξ_pos 2) hξ_sq
  have hlog_lt := Real.logb_lt_logb hs1 (pow_pos hM b) (by simpa [← pow_mul] using hpow)
  rw [Real.logb_pow] at hlog_le
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one hs1, mul_one] at hlog_lt
  push_cast at hlog_le hlog_lt
  have hM_lt : Real.logb (s : ℝ) M < 2 * ((a : ℝ) / (b : ℝ)) := by
    rw [← mul_div_assoc, lt_div_iff₀ (Nat.cast_pos.mpr hb)]; linarith
  linarith

private lemma sub_logb_lt_of_ge_of_pow_gt {s p a b : ℕ} {ξ L r₁ : ℝ}
    (hs : 2 ≤ s) (hb : 0 < b) (hL : 0 < L) (hξ_ge : L ≤ ξ)
    (hpow : (s : ℝ) ^ a < L ^ b) (hgap : (p : ℝ) - r₁ ≤ (a : ℝ) / (b : ℝ)) :
    (p : ℝ) - Real.logb (s : ℝ) ξ < r₁ := by
  have hs1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (show 1 < s by omega)
  have hlog_le := Real.logb_le_logb_of_le hs1 hL hξ_ge
  have hlog_lt := Real.logb_lt_logb hs1 (pow_pos (lt_trans zero_lt_one hs1) a) hpow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one hs1, mul_one] at hlog_lt
  have hL_gt : (a : ℝ) / (b : ℝ) < Real.logb (s : ℝ) L :=
    (div_lt_iff₀ (Nat.cast_pos.mpr hb)).mpr (by linarith)
  linarith

/-- Strict lower bound on `holderRegularity` from a 1-step `L^∞` operator-norm bound `M`
satisfying `M ^ b < s ^ a` with `a / b ≤ p - r₀`. -/
theorem holderRegularity_gt_of_opNorm_pow_lt {s p t a b : ℕ} {e : Fin (t + 1) → ℝ}
    {r₀ M : ℝ} (hs : 2 ≤ s) (hb : 0 < b) (hM : 0 < M)
    (hnorm : ∀ q : Fin s, ‖transitionMatrix s e q.1‖ ≤ M)
    (hpow : M ^ b < (s : ℝ) ^ a) (hgap : (a : ℝ) / (b : ℝ) ≤ (p : ℝ) - r₀)
    (hpos : 0 < Matrix.jointSpectralRadius (dynLevinFamily s e)) :
    r₀ < holderRegularity s p e := by
  rw [holderRegularity_def]
  exact sub_logb_gt_of_le_of_pow_lt hs hb hM hpos
    (jointSpectralRadius_dynLevin_le_of_norm_le hM.le hnorm) hpow hgap

/-- Strict lower bound on `paperHolderRegularity` from a 1-step `L^∞` operator-norm bound `M`
satisfying `M ^ b < s ^ a` with `a / b ≤ p - r₀`. -/
theorem paperHolderRegularity_gt_of_opNorm_pow_lt {s p t a b : ℕ} {e : Fin (t + 1) → ℝ}
    {r₀ M : ℝ} (hs : 2 ≤ s) (hb : 0 < b) (hM : 0 < M)
    (hnorm : ∀ q : Fin (t + 1), ‖transitionMatrix s e q.1‖ ≤ M)
    (hpow : M ^ b < (s : ℝ) ^ a) (hgap : (a : ℝ) / (b : ℝ) ≤ (p : ℝ) - r₀)
    (hpos : 0 < Matrix.jointSpectralRadius (paperTransitionFamily s e)) :
    r₀ < paperHolderRegularity s p e := by
  rw [paperHolderRegularity_def]
  exact sub_logb_gt_of_le_of_pow_lt hs hb hM hpos
    (jointSpectralRadius_paperTransition_le_of_norm_le hM.le hnorm) hpow hgap

private lemma jointSpectralRadius_sq_le_of_prod2_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Set (Matrix ι ι ℝ)} {M : ℝ} (hM : 0 ≤ M)
    (hnorm : ∀ A ∈ S, ∀ B ∈ S, ‖A * B‖ ≤ M) :
    (Matrix.jointSpectralRadius S) ^ 2 ≤ M := by
  have hsup2 : Matrix.jointProductOpNormSup S 2 ≤ M := by
    rw [Matrix.jointProductOpNormSup_def]
    refine Real.sSup_le ?_ hM
    rintro _ ⟨_, _, _, f, hf, rfl⟩
    have hprod : (List.ofFn f).prod = f 0 * f 1 := by simp [List.ofFn_succ]
    rw [hprod]; exact hnorm (f 0) (hf 0) (f 1) (hf 1)
  have hjsr : Matrix.jointSpectralRadius S ≤ Matrix.jointProductOpNormSup S 2 ^ (2 : ℝ)⁻¹ := by
    simpa using Matrix.jointSpectralRadius_le_jointProductOpNormSup_rpow S (k := 2) (by norm_num)
  calc (Matrix.jointSpectralRadius S) ^ 2
      ≤ (Matrix.jointProductOpNormSup S 2 ^ (2 : ℝ)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (Matrix.jointSpectralRadius_nonneg S) hjsr 2
    _ = Matrix.jointProductOpNormSup S 2 :=
        Real.rpow_inv_natCast_pow (Matrix.jointProductOpNormSup_nonneg S 2) (by norm_num)
    _ ≤ M := hsup2

/-- Strict lower bound on `holderRegularity` from a 2-step product `L^∞` operator-norm bound `M`
satisfying `M ^ b < (s ^ 2) ^ a` with `a / b ≤ p - r₀`. -/
theorem holderRegularity_gt_of_prod2_opNorm_pow_lt {s p t a b : ℕ} {e : Fin (t + 1) → ℝ}
    {r₀ M : ℝ} (hs : 2 ≤ s) (hb : 0 < b) (hM : 0 < M)
    (hnorm : ∀ q₁ q₂ : Fin s, ‖transitionMatrix s e q₁.1 * transitionMatrix s e q₂.1‖ ≤ M)
    (hpow : M ^ b < ((s : ℝ) ^ 2) ^ a) (hgap : (a : ℝ) / (b : ℝ) ≤ (p : ℝ) - r₀)
    (hpos : 0 < Matrix.jointSpectralRadius (dynLevinFamily s e)) :
    r₀ < holderRegularity s p e := by
  rw [holderRegularity_def]
  exact sub_logb_gt_of_sq_le_of_pow_lt hs hb hM hpos
    (jointSpectralRadius_sq_le_of_prod2_norm_le hM.le fun _ hA _ hB ↦ by
      obtain ⟨q₁, rfl⟩ := (mem_dynLevinFamily_iff s e _).mp hA
      obtain ⟨q₂, rfl⟩ := (mem_dynLevinFamily_iff s e _).mp hB
      exact hnorm q₁ q₂) hpow hgap

/-- Strict lower bound on `paperHolderRegularity` from a 2-step product `L^∞` operator-norm
bound `M` satisfying `M ^ b < (s ^ 2) ^ a` with `a / b ≤ p - r₀`. -/
theorem paperHolderRegularity_gt_of_prod2_opNorm_pow_lt {s p t a b : ℕ} {e : Fin (t + 1) → ℝ}
    {r₀ M : ℝ} (hs : 2 ≤ s) (hb : 0 < b) (hM : 0 < M)
    (hnorm : ∀ q₁ q₂ : Fin (t + 1),
      ‖transitionMatrix s e q₁.1 * transitionMatrix s e q₂.1‖ ≤ M)
    (hpow : M ^ b < ((s : ℝ) ^ 2) ^ a) (hgap : (a : ℝ) / (b : ℝ) ≤ (p : ℝ) - r₀)
    (hpos : 0 < Matrix.jointSpectralRadius (paperTransitionFamily s e)) :
    r₀ < paperHolderRegularity s p e := by
  rw [paperHolderRegularity_def]
  exact sub_logb_gt_of_sq_le_of_pow_lt hs hb hM hpos
    (jointSpectralRadius_sq_le_of_prod2_norm_le hM.le fun _ hA _ hB ↦ by
      obtain ⟨q₁, rfl⟩ := (mem_paperTransitionFamily_iff s e _).mp hA
      obtain ⟨q₂, rfl⟩ := (mem_paperTransitionFamily_iff s e _).mp hB
      exact hnorm q₁ q₂) hpow hgap

/-- Strict upper bound on `holderRegularity` from a Perron-root lower bound `L` on some member
`q : Fin s` satisfying `s ^ a < L ^ b` with `p - r₁ ≤ a / b`. -/
theorem holderRegularity_lt_of_perronRoot_pow_gt {s p t a b : ℕ} {e : Fin (t + 1) → ℝ}
    {r₁ L : ℝ} (hs : 2 ≤ s) (hb : 0 < b) (hL : 0 < L)
    (q : Fin s) (hρ : L ≤ Matrix.perronRoot (transitionMatrix s e q.1))
    (hpow : (s : ℝ) ^ a < L ^ b) (hgap : (p : ℝ) - r₁ ≤ (a : ℝ) / (b : ℝ)) :
    holderRegularity s p e < r₁ := by
  rw [holderRegularity_def]
  exact sub_logb_lt_of_ge_of_pow_gt hs hb hL
    (hρ.trans (perronRoot_le_jointSpectralRadius_dynLevin s e q)) hpow hgap

/-- Strict upper bound on `paperHolderRegularity` from a Perron-root lower bound `L` on some
member `q : Fin (t + 1)` satisfying `s ^ a < L ^ b` with `p - r₁ ≤ a / b`. -/
theorem paperHolderRegularity_lt_of_perronRoot_pow_gt {s p t a b : ℕ} {e : Fin (t + 1) → ℝ}
    {r₁ L : ℝ} (hs : 2 ≤ s) (hb : 0 < b) (hL : 0 < L)
    (q : Fin (t + 1)) (hρ : L ≤ Matrix.perronRoot (transitionMatrix s e q.1))
    (hpow : (s : ℝ) ^ a < L ^ b) (hgap : (p : ℝ) - r₁ ≤ (a : ℝ) / (b : ℝ)) :
    paperHolderRegularity s p e < r₁ := by
  rw [paperHolderRegularity_def]
  exact sub_logb_lt_of_ge_of_pow_gt hs hb hL
    (hρ.trans (perronRoot_le_jointSpectralRadius_paperTransition s e q)) hpow hgap

/-- Similarity invariance of `Matrix.perronRoot`: if `P * Q = 1` and `Q * P = 1`, then
`Q * A * P` and `A` have the exact same Perron root. -/
theorem perronRoot_eq_of_similar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A P Q : Matrix ι ι ℝ) (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    Matrix.perronRoot (Q * A * P) = Matrix.perronRoot A := by
  rw [Matrix.perronRoot_def, Matrix.perronRoot_def]
  let Aℂ : Matrix ι ι ℂ := A.map Complex.ofReal
  let Pℂ : Matrix ι ι ℂ := P.map Complex.ofReal
  let Qℂ : Matrix ι ι ℂ := Q.map Complex.ofReal
  have hmap : (Q * A * P).map Complex.ofReal = Qℂ * Aℂ * Pℂ := by
    change (Q * A * P).map Complex.ofRealHom =
      Q.map Complex.ofRealHom * A.map Complex.ofRealHom * P.map Complex.ofRealHom
    rw [Matrix.map_mul, Matrix.map_mul]
  have hPQℂ : Pℂ * Qℂ = 1 := by
    change P.map Complex.ofRealHom * Q.map Complex.ofRealHom = 1
    rw [← Matrix.map_mul, hPQ, Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)]
  have hQPℂ : Qℂ * Pℂ = 1 := by
    change Q.map Complex.ofRealHom * P.map Complex.ofRealHom = 1
    rw [← Matrix.map_mul, hQP, Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)]
  have hPunit : IsUnit Pℂ := ⟨⟨Pℂ, Qℂ, hPQℂ, hQPℂ⟩, rfl⟩
  have hQunit : IsUnit Qℂ := ⟨⟨Qℂ, Pℂ, hQPℂ, hPQℂ⟩, rfl⟩
  have hspec : spectrum ℂ (Qℂ * Aℂ * Pℂ) = spectrum ℂ Aℂ := by
    ext z
    simp only [spectrum.mem_iff]
    have hconj : algebraMap ℂ (Matrix ι ι ℂ) z - Qℂ * Aℂ * Pℂ =
        Qℂ * (algebraMap ℂ (Matrix ι ι ℂ) z - Aℂ) * Pℂ := by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, hQPℂ]
    rw [hconj]
    refine not_congr ⟨fun h ↦ ?_, fun h ↦ (hQunit.mul h).mul hPunit⟩
    have hEq : algebraMap ℂ (Matrix ι ι ℂ) z - Aℂ =
        Pℂ * (Qℂ * (algebraMap ℂ (Matrix ι ι ℂ) z - Aℂ) * Pℂ) * Qℂ := by
      calc algebraMap ℂ (Matrix ι ι ℂ) z - Aℂ
          = 1 * (algebraMap ℂ (Matrix ι ι ℂ) z - Aℂ) * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (Pℂ * Qℂ) * (algebraMap ℂ (Matrix ι ι ℂ) z - Aℂ) * (Pℂ * Qℂ) := by rw [hPQℂ]
        _ = Pℂ * (Qℂ * (algebraMap ℂ (Matrix ι ι ℂ) z - Aℂ) * Pℂ) * Qℂ := by
          simp only [Matrix.mul_assoc]
    rw [hEq]
    exact (hPunit.mul h).mul hQunit
  rw [hmap, spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hspec]

/-- Collatz–Wielandt lower bound for the Perron root of an entrywise nonnegative real matrix:
if `u > 0` satisfies `c * u i ≤ (A *ᵥ u) i` for every `i`, then `c ≤ Matrix.perronRoot A`. -/
theorem collatz_wielandt_le_perronRoot {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) {c : ℝ} (hc : 0 ≤ c)
    (hrow : ∀ i, c * u i ≤ ∑ j, A i j * u j) :
    c ≤ Matrix.perronRoot A := by
  classical
  let P : Matrix ι ι ℝ := Matrix.diagonal u
  let Q : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ (u i)⁻¹
  have hPQ : P * Q = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij, (hu j).ne']
  have hQP : Q * P = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij, (hu j).ne']
  let B : Matrix ι ι ℝ := Q * A * P
  have hB_apply (i j : ι) : B i j = (u i)⁻¹ * A i j * u j := by
    simp [B, P, Q, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc]
  have hB_nn : ∀ i j, 0 ≤ B i j := fun i j ↦ by
    rw [hB_apply]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (hu i).le) (hA i j)) (hu j).le
  have hB_row : ∀ i, c ≤ ∑ j, B i j := fun i ↦ by
    have hsum : ∑ j, B i j = (u i)⁻¹ * ∑ j, A i j * u j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hB_apply, mul_assoc]
    rw [hsum]
    calc c = (u i)⁻¹ * (c * u i) := by field_simp [(hu i).ne']
      _ ≤ (u i)⁻¹ * ∑ j, A i j * u j :=
        mul_le_mul_of_nonneg_left (hrow i) (inv_nonneg.mpr (hu i).le)
  calc c ≤ Matrix.perronRoot B := Matrix.le_perronRoot_of_le_rowSum hB_nn hc hB_row
    _ = Matrix.perronRoot A := perronRoot_eq_of_similar A P Q hPQ hQP

/-- Intermediate-value eigenvalue lower bound for `Matrix.perronRoot`: if `0 ≤ lam₁ ≤ lam₂` and
`det (lam₁ • 1 - A)` and `det (lam₂ • 1 - A)` have opposite signs (product `≤ 0`), then `A` has
a real eigenvalue in `[lam₁, lam₂]`, hence `lam₁ ≤ Matrix.perronRoot A`. -/
theorem le_perronRoot_of_det_sign_change {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {lam₁ lam₂ : ℝ} (hlam : 0 ≤ lam₁) (h12 : lam₁ ≤ lam₂)
    (hsign : (lam₁ • (1 : Matrix ι ι ℝ) - A).det *
      (lam₂ • (1 : Matrix ι ι ℝ) - A).det ≤ 0) :
    lam₁ ≤ Matrix.perronRoot A := by
  let f : ℝ → ℝ := fun x ↦ (x • (1 : Matrix ι ι ℝ) - A).det
  have hf_eq : f = fun x ↦ A.charpoly.eval x := by
    funext x
    dsimp only [f]
    rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1; ext i j
    by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]
  have hcont : Continuous f := hf_eq ▸ A.charpoly.continuous
  have hex : ∃ r ∈ Set.Icc lam₁ lam₂, f r = 0 := by
    rcases mul_nonpos_iff.mp hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact intermediate_value_Icc' h12 hcont.continuousOn ⟨h2, h1⟩
    · exact intermediate_value_Icc h12 hcont.continuousOn ⟨h1, h2⟩
  obtain ⟨r, ⟨hr1, _⟩, hfr⟩ := hex
  have hr_nn : 0 ≤ r := le_trans hlam hr1
  have hdet0 : (algebraMap ℂ (Matrix ι ι ℂ) (r : ℂ) - A.map Complex.ofReal).det = 0 := by
    have hmap : algebraMap ℂ (Matrix ι ι ℂ) (r : ℂ) - A.map Complex.ofReal =
        Complex.ofRealHom.mapMatrix (r • (1 : Matrix ι ι ℝ) - A) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.algebraMap_eq_diagonal, hij]
    rw [hmap, ← RingHom.map_det Complex.ofRealHom,
      show (r • (1 : Matrix ι ι ℝ) - A).det = f r from rfl, hfr, map_zero]
  have hmem : (r : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
    rw [spectrum.mem_iff]
    intro hunit
    have hdet_unit := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    rw [hdet0] at hdet_unit
    exact not_isUnit_zero hdet_unit
  have hle_sr : (‖(r : ℂ)‖₊ : ENNReal) ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le (r : ℂ) hmem le_rfl
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot A] at hle_sr
  have hnorm_eq : (‖(r : ℂ)‖₊ : ENNReal) = ENNReal.ofReal r := by
    rw [ENNReal.ofReal_eq_coe_nnreal hr_nn]
    congr 1; ext; simp [abs_of_nonneg hr_nn]
  rw [hnorm_eq, ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg A)] at hle_sr
  exact le_trans hr1 hle_sr

/-- Convenience corollary of `le_perronRoot_of_det_sign_change` when `det (lam₁ • 1 - A) < 0`
and `0 < det (lam₂ • 1 - A)`. -/
theorem le_perronRoot_of_det_neg_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {lam₁ lam₂ : ℝ} (hlam : 0 ≤ lam₁) (h12 : lam₁ ≤ lam₂)
    (hneg : (lam₁ • (1 : Matrix ι ι ℝ) - A).det < 0)
    (hpos : 0 < (lam₂ • (1 : Matrix ι ι ℝ) - A).det) :
    lam₁ ≤ Matrix.perronRoot A :=
  le_perronRoot_of_det_sign_change hlam h12 (mul_nonpos_of_nonpos_of_nonneg hneg.le hpos.le)

/-- LU-factorization determinant identity: if `P` is unit lower-triangular, `U` is
upper-triangular, and `P * A = U`, then `A.det = ∏ i, U i i`. -/
theorem det_eq_of_unitLower_mul_eq_upper {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {R : Type*} [CommRing R] {P A U : Matrix ι ι R}
    (hP_lower : P.BlockTriangular OrderDual.toDual) (hP_diag : ∀ i, P i i = 1)
    (hU_upper : U.BlockTriangular id) (hPA : P * A = U) :
    A.det = ∏ i : ι, U i i := by
  have hP_det : P.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular P hP_lower]
    exact Finset.prod_eq_one fun i _ ↦ hP_diag i
  have hmul : P.det * A.det = U.det := by rw [← Matrix.det_mul, hPA]
  rw [hP_det, one_mul, Matrix.det_of_isUpperTriangular hU_upper] at hmul
  exact hmul

end Papers.arxiv_2305_07115
