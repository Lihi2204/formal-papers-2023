module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Schiavoni Piazza, David Meadon,
   Stefano Serra-Capizzano, "The $\beta$ Maps: Strong Clustering and Distribution Results on the
   Complex Unit Circle", arXiv:2311.12568, https://arxiv.org/abs/2311.12568. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12568.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Spectral Condition Number Lower Bound for $\beta > 1$

This module formalizes under standard Lean axioms the Section 5 spectral condition number lower
bound for the $\beta$-matrix sequence (`β > 1`) from *The $\beta$ Maps: Strong Clustering and
Distribution Results on the Complex Unit Circle*:

- **Smallest singular value**: injectivity `injective_toEuclideanLin_betaMatrix` and strict
  positivity `singularValues_last_betaMatrix_pos` for `β > 1` and `n ≥ 1`, plus the upper bound
  `singularValues_last_betaMatrix_le` (`σ_n(B_n) ≤ 1 / √n` for `n ≥ 2`).
- **Largest singular value**: lower bound `le_singularValues_zero_betaMatrix`
  (`σ_1(B_n) ≥ (1 - β⁻¹) √n` for `β > 1` and `n ≥ 1`).
- **Spectral condition number**: `spectralCond`, linear lower bound
  `le_spectralCond_betaMatrix` (`κ_2(B_n) ≥ (1 - β⁻¹) n`), divergence
  `tendsto_spectralCond_betaMatrix`, and the asymptotic bound
  `eventually_max_sq_le_spectralCond_betaMatrix` (`κ_2(B_n) ≥ max(β - 1, (β - 1)⁻¹)^2`).

## Source correspondence

Corresponds to `Beta-matrix-sequence.tex` (Section 5,
lines 545–549): the $\kappa_2(B_n)$ condition-number lower bound.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_12568

open Filter
open scoped Matrix

/-! ### 1. Spectral Condition Number Lower Bound for $\beta > 1$ -/

section SpectralConditionNumber

/-- Spectral condition number `κ_2(A) = σ_1(A) / σ_n(A)` of a complex `n × n` matrix `A`. -/
def spectralCond {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (Matrix.toEuclideanLin A).singularValues 0 / (Matrix.toEuclideanLin A).singularValues (n - 1)

/-- Definitional unfolding of `spectralCond`. -/
theorem spectralCond_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    spectralCond A =
      (Matrix.toEuclideanLin A).singularValues 0 /
        (Matrix.toEuclideanLin A).singularValues (n - 1) :=
  rfl

/-- For `β > 1`, `B_n(β)` is injective (invertible) for every `n : ℕ`. -/
theorem injective_toEuclideanLin_betaMatrix {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    Function.Injective (Matrix.toEuclideanLin (betaMatrix (β : ℂ) n)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hmul : betaMatrix (β : ℂ) n *ᵥ x.ofLp = 0 := by
    simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hx
  ext i
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have h0 := congrFun hmul 0
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at h0
    have hsum_eq : (∑ j : Fin (m + 1), betaMatrix (β : ℂ) (m + 1) 0 j * x.ofLp j) =
        (((β⁻¹ - 1 : ℝ) : ℂ)) * ∑ j : Fin (m + 1), x.ofLp j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [betaMatrix_apply_zero_row (by simp)]; push_cast; rfl
    have hinv_ne : ((β⁻¹ - 1 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ hβ).ne)
    have hsum0 : ∑ j : Fin (m + 1), x.ofLp j = 0 := by
      rw [hsum_eq, mul_eq_zero] at h0; exact h0.resolve_left hinv_ne
    have hlt_zero : ∀ j : Fin m, x.ofLp j.castSucc = 0 := by
      intro j
      have hj := congrFun hmul j.succ
      rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at hj
      have hterm : ∀ l : Fin (m + 1),
          betaMatrix (β : ℂ) (m + 1) j.succ l * x.ofLp l =
            ((β : ℂ)⁻¹) ^ ((j.succ : ℕ) + 1) * x.ofLp l +
              if l = j.castSucc then x.ofLp j.castSucc else 0 := by
        intro l
        rw [betaMatrix_apply]
        have hj0 : (j.succ : ℕ) ≠ 0 := by simp [Fin.val_succ]
        have hiff : ((j.succ : ℕ) = (l : ℕ) + 1) ↔ l = j.castSucc := by
          simp [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, eq_comm]
        simp only [hj0, ↓reduceIte, hiff]
        split_ifs with hl
        · rw [hl]; ring
        · ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum] at hj
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hsum0, mul_zero,
        zero_add] at hj
      exact hj
    have hlast0 : x.ofLp (Fin.last m) = 0 := by
      rw [Fin.sum_univ_castSucc] at hsum0
      simpa [hlt_zero] using hsum0
    exact Fin.lastCases hlast0 hlt_zero i

/-- For `β > 1` and `n ≥ 1`, the smallest singular value `σ_n(B_n)` is strictly positive. -/
theorem singularValues_last_betaMatrix_pos {β : ℝ} (hβ : 1 < β) {n : ℕ} (hn : 1 ≤ n) :
    0 < (Matrix.toEuclideanLin (betaMatrix (β : ℂ) n)).singularValues (n - 1) := by
  have hinj := injective_toEuclideanLin_betaMatrix hβ n
  rw [LinearMap.injective_iff_forall_lt_finrank_singularValues_pos] at hinj
  refine hinj (n - 1) ?_
  rw [finrank_euclideanSpace_fin]
  omega

/-- Lower bound `(1 - β⁻¹) √n ≤ σ_1(B_n)` for `β > 1` and `n ≥ 1`. -/
theorem le_singularValues_zero_betaMatrix {β : ℝ} (hβ : 1 < β) {n : ℕ} (hn : 1 ≤ n) :
    (1 - β⁻¹) * √(n : ℝ) ≤ (Matrix.toEuclideanLin (betaMatrix (β : ℂ) n)).singularValues 0 := by
  let T := Matrix.toEuclideanLin (betaMatrix (β : ℂ) n)
  let u : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (allOnes ℂ n)
  have hu_mem : u ∈ T.rightSingularBasis.spanIndices {i | 0 ≤ (i : ℕ)} :=
    (T.rightSingularBasis.mem_spanIndices_iff).mpr fun i hi ↦ False.elim (hi (Nat.zero_le _))
  have hnorm_le : ‖T u‖ ≤ T.singularValues 0 * ‖u‖ :=
    T.norm_apply_le_singularValues_mul_norm hu_mem
  have hu_norm : ‖u‖ = √(n : ℝ) := by rw [EuclideanSpace.norm_eq]; simp [u, allOnes_apply]
  have hTu_coord : (T u).ofLp ⟨0, hn⟩ = ((n : ℝ) * (β⁻¹ - 1) : ℂ) := by
    simp only [T, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, u]
    have hterm : ∀ j : Fin n, betaMatrix (β : ℂ) n ⟨0, hn⟩ j * allOnes ℂ n j =
        (β : ℂ)⁻¹ - 1 := fun j ↦ by
      rw [betaMatrix_apply_zero_row (by simp), allOnes_apply, mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    push_cast; rfl
  have hTu_norm : (1 - β⁻¹) * (n : ℝ) ≤ ‖T u‖ := by
    have h0_le : ‖(T u).ofLp ⟨0, hn⟩‖ ≤ ‖T u‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖(T u).ofLp i‖)
        (Finset.mem_univ (⟨0, hn⟩ : Fin n))
    have h0_val : ‖(T u).ofLp ⟨0, hn⟩‖ = (1 - β⁻¹) * (n : ℝ) := by
      rw [hTu_coord]
      have hcast : ((n : ℝ) * (β⁻¹ - 1) : ℂ) = (((n : ℝ) * (β⁻¹ - 1) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n)
          (sub_nonpos.mpr (inv_lt_one_of_one_lt₀ hβ).le))]
      ring
    linarith
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hmul : ((1 - β⁻¹) * √(n : ℝ)) * √(n : ℝ) ≤ T.singularValues 0 * √(n : ℝ) := by
    calc
      ((1 - β⁻¹) * √(n : ℝ)) * √(n : ℝ)
          = (1 - β⁻¹) * (√(n : ℝ) * √(n : ℝ)) := by ring
      _ = (1 - β⁻¹) * (n : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
      _ ≤ ‖T u‖ := hTu_norm
      _ ≤ T.singularValues 0 * ‖u‖ := hnorm_le
      _ = T.singularValues 0 * √(n : ℝ) := by rw [hu_norm]
  exact le_of_mul_le_mul_right hmul hsqrt_pos

/-- Upper bound `σ_n(B_n) ≤ (√n)⁻¹` for `n ≥ 2`, using the trial vector
`(1, …, 1, -(n - 1))ᵀ` orthogonal to `e`. -/
theorem singularValues_last_betaMatrix_le {β : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    (Matrix.toEuclideanLin (betaMatrix (β : ℂ) n)).singularValues (n - 1) ≤ (√(n : ℝ))⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  let T := Matrix.toEuclideanLin (betaMatrix (β : ℂ) (m + 2))
  let xVec : Fin (m + 2) → ℂ := fun j ↦
    if (j : ℕ) = m + 1 then -((m + 1 : ℕ) : ℂ) else 1
  let x : EuclideanSpace ℂ (Fin (m + 2)) := WithLp.toLp 2 xVec
  have hx_mem : x ∈ T.rightSingularBasis.spanIndices {i | (i : ℕ) ≤ m + 1} := by
    refine (T.rightSingularBasis.mem_spanIndices_iff).mpr fun i hi ↦ False.elim (hi ?_)
    have hlt := i.isLt
    have hfr : Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 2))) = m + 2 :=
      finrank_euclideanSpace_fin
    have hlt' : (i : ℕ) < m + 2 := hlt.trans_eq hfr
    change (i : ℕ) ≤ m + 1
    omega
  have hnorm_le : T.singularValues (m + 1) * ‖x‖ ≤ ‖T x‖ :=
    T.singularValues_mul_norm_le_norm_apply hx_mem
  have hx_sum : ∑ j : Fin (m + 2), xVec j = 0 := by
    rw [Fin.sum_univ_castSucc]
    have hfront : ∀ j : Fin (m + 1), xVec j.castSucc = 1 := fun j ↦ by
      simp [xVec, show (j : ℕ) ≠ m + 1 by omega]
    have hlast : xVec (Fin.last (m + 1)) = -((m + 1 : ℕ) : ℂ) := by simp [xVec, Fin.val_last]
    simp [hfront, hlast]
  have hTx_eq : ∀ i : Fin (m + 2), (T x).ofLp i = if (i : ℕ) = 0 then 0 else 1 := by
    intro i
    simp only [T, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, x]
    by_cases hi : (i : ℕ) = 0
    · simp only [hi, ↓reduceIte]
      have hterm : ∀ j : Fin (m + 2), betaMatrix (β : ℂ) (m + 2) i j * xVec j =
          ((β : ℂ)⁻¹ - 1) * xVec j := fun j ↦ by rw [betaMatrix_apply_zero_row hi]
      simp_rw [hterm, ← Finset.mul_sum, hx_sum, mul_zero]
    · simp only [hi, ↓reduceIte]
      have hterm : ∀ j : Fin (m + 2), betaMatrix (β : ℂ) (m + 2) i j * xVec j =
          ((β : ℂ)⁻¹) ^ ((i : ℕ) + 1) * xVec j +
            if (i : ℕ) = (j : ℕ) + 1 then xVec j else 0 := fun j ↦ by
        rw [betaMatrix_apply]; simp only [hi, ↓reduceIte]; split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hx_sum, mul_zero, zero_add]
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hi
      rw [Finset.sum_eq_single ⟨r, by omega⟩
        (fun j _ hj ↦ ite_eq_right fun h ↦ by
          have hne : (j : ℕ) ≠ r := Fin.val_ne_of_ne hj
          omega)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [hr, xVec, show r ≠ m + 1 by omega]
  have hTx_norm : ‖T x‖ = √((m + 1 : ℕ) : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    simp_rw [hTx_eq]
    rw [Fin.sum_univ_succ]
    simp
  have hx_norm : ‖x‖ = √((m + 1 : ℕ) : ℝ) * √((m + 2 : ℕ) : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ j : Fin (m + 2), ‖x.ofLp j‖ ^ 2 =
        ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) := by
      rw [Fin.sum_univ_castSucc]
      have hfront : ∀ j : Fin (m + 1), ‖x.ofLp j.castSucc‖ ^ 2 = 1 := fun j ↦ by
        simp [x, xVec, show (j : ℕ) ≠ m + 1 by omega]
      have hlast : ‖x.ofLp (Fin.last (m + 1))‖ ^ 2 = ((m + 1 : ℕ) : ℝ) ^ 2 := by
        simp only [x, xVec, Fin.val_last, ↓reduceIte, norm_neg]; norm_cast
      simp_rw [hfront, hlast, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      push_cast; ring
    rw [hsq, Real.sqrt_mul (Nat.cast_nonneg _)]
  rw [hTx_norm, hx_norm] at hnorm_le
  have hm1_pos : 0 < √((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hm2_pos : 0 < √((m + 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hmul_le : T.singularValues (m + 1) * √((m + 2 : ℕ) : ℝ) ≤ 1 := by
    have hle : (T.singularValues (m + 1) * √((m + 2 : ℕ) : ℝ)) * √((m + 1 : ℕ) : ℝ) ≤
        1 * √((m + 1 : ℕ) : ℝ) := by
      linarith [show (T.singularValues (m + 1) * √((m + 2 : ℕ) : ℝ)) * √((m + 1 : ℕ) : ℝ) =
        T.singularValues (m + 1) * (√((m + 1 : ℕ) : ℝ) * √((m + 2 : ℕ) : ℝ)) by ring]
    exact le_of_mul_le_mul_right hle hm1_pos
  rw [show m + 2 - 1 = m + 1 by omega, ← one_div]
  exact (le_div_iff₀ hm2_pos).mpr (by simpa [mul_comm] using hmul_le)

/-- Linear lower bound `(1 - β⁻¹) * n ≤ κ_2(B_n)` for `β > 1` and `n ≥ 2`. -/
theorem le_spectralCond_betaMatrix {β : ℝ} (hβ : 1 < β) {n : ℕ} (hn : 2 ≤ n) :
    (1 - β⁻¹) * (n : ℝ) ≤ spectralCond (betaMatrix (β : ℂ) n) := by
  rw [spectralCond_def]
  have hσ0 := le_singularValues_zero_betaMatrix hβ (by omega : 1 ≤ n)
  have hσn_pos := singularValues_last_betaMatrix_pos hβ (by omega : 1 ≤ n)
  have hσn_le := singularValues_last_betaMatrix_le (β := β) hn
  have hnum_nn : 0 ≤ (1 - β⁻¹) * √(n : ℝ) :=
    mul_nonneg (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hβ).le) (Real.sqrt_nonneg _)
  have hdiv : ((1 - β⁻¹) * √(n : ℝ)) / (√(n : ℝ))⁻¹ ≤
      (Matrix.toEuclideanLin (betaMatrix (β : ℂ) n)).singularValues 0 /
        (Matrix.toEuclideanLin (betaMatrix (β : ℂ) n)).singularValues (n - 1) :=
    div_le_div₀ (hnum_nn.trans hσ0) hσ0 hσn_pos hσn_le
  calc
    (1 - β⁻¹) * (n : ℝ) = (1 - β⁻¹) * (√(n : ℝ) * √(n : ℝ)) := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
    _ = ((1 - β⁻¹) * √(n : ℝ)) / (√(n : ℝ))⁻¹ := by rw [div_inv_eq_mul]; ring
    _ ≤ (Matrix.toEuclideanLin (betaMatrix (β : ℂ) n)).singularValues 0 /
          (Matrix.toEuclideanLin (betaMatrix (β : ℂ) n)).singularValues (n - 1) := hdiv

/-- For every `β > 1`, the spectral condition number `κ_2(B_n)` tends to `+∞` as `n → ∞`. -/
theorem tendsto_spectralCond_betaMatrix {β : ℝ} (hβ : 1 < β) :
    Tendsto (fun n : ℕ ↦ spectralCond (betaMatrix (β : ℂ) n)) atTop atTop := by
  have hlin : Tendsto (fun n : ℕ ↦ (1 - β⁻¹) * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (sub_pos.mpr (inv_lt_one_of_one_lt₀ hβ)) tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact le_spectralCond_betaMatrix hβ hn

/-- For every `β > 1`, eventually `max(β - 1, (β - 1)⁻¹)^2 ≤ κ_2(B_n)`. -/
theorem eventually_max_sq_le_spectralCond_betaMatrix {β : ℝ} (hβ : 1 < β) :
    ∀ᶠ n : ℕ in atTop, (max (β - 1) (β - 1)⁻¹) ^ 2 ≤ spectralCond (betaMatrix (β : ℂ) n) :=
  (tendsto_spectralCond_betaMatrix hβ).eventually_ge_atTop _

end SpectralConditionNumber

end Papers.arxiv_2311_12568
