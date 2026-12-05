module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yingnan Cui and Anuradha M. Annaswamy,
"Discrete-Time High Order Tuner With A Time-Varying Learning Rate", arXiv:2303.10250,
https://arxiv.org/abs/2303.10250. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2303_10250.ProblemAndAlgorithm

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Hyperparameter Admissibility and Uniform Gain-Matrix Bounds Under Persistent Excitation

This module formalizes the hyperparameter admissibility conditions and uniform upper and lower
Loewner bounds on the time-varying learning-rate matrix `F_k` under persistent excitation from
Section 4 of `arXiv:2303.10250`:

1. **Hyperparameter admissibility thresholds** (`etaThresholdOne`, `etaThresholdTwo`,
   `IsAdmissibleHyperparams`, `etaThresholdOne_gt_kappa`, `etaThresholdTwo_nonneg`,
   `quad_eta_one_nonneg`, `quad_eta_two_nonneg`): defines the lower thresholds on `η` from
   Theorem 4.1 and proves strict positivity `η > κ`, nonnegativity of the governing quadratics, and
   non-increase of the scalar Lyapunov coefficient.
2. **Loewner scalar-multiple inversion API** (`posDef_le_smul_one_iff_inv_le_inv`,
   `smul_one_le_posDef_iff_inv_le`): proves `A ≤ c • I ↔ c⁻¹ • I ≤ A⁻¹` and
   `c • I ≤ A ↔ A⁻¹ ≤ c⁻¹ • I` for positive-definite matrices `A` and scalars `c > 0`.
3. **Uniform upper bound on `F_k` (Lemma 4.1)** (`fMaxInv`, `fMax`, `gainMatrixHist_le_fMax`,
   `gainMatrixHist_le_fMax_of_one`): proves `gainMatrixHist lmd κ η φ F₀ k ≤ F_max • I` for all
   `k ≥ 0`, both in the forgetting regime `λ > 1` under persistent excitation and in the
   non-forgetting regime `λ = 1`.
4. **Uniform lower bound on `F_k` (Lemma 4.2)** (`fMinInv`, `fMin`,
   `inv_gainMatrixHist_le_of_ge_window`, `fMin_le_gainMatrixHist`): proves the exact matrix inverse
   upper bound for `k ≥ ΔT` and the uniform scalar Loewner lower bound
   `F_min • I ≤ gainMatrixHist lmd κ η φ F₀ k` for all `k ≥ 0` under persistent excitation when
   `λ > 1`.

## Main declarations

* `Papers.arxiv_2303_10250.etaThresholdOne`, `Papers.arxiv_2303_10250.etaThresholdTwo`,
  `Papers.arxiv_2303_10250.IsAdmissibleHyperparams`,
  `Papers.arxiv_2303_10250.etaThresholdOne_gt_kappa`,
  `Papers.arxiv_2303_10250.etaThresholdTwo_nonneg`,
  `Papers.arxiv_2303_10250.quad_eta_one_nonneg`,
  `Papers.arxiv_2303_10250.quad_eta_two_nonneg`.
* `Papers.arxiv_2303_10250.posDef_le_smul_one_iff_inv_le_inv`,
  `Papers.arxiv_2303_10250.smul_one_le_posDef_iff_inv_le`.
* `Papers.arxiv_2303_10250.fMaxInv`, `Papers.arxiv_2303_10250.fMax`,
  `Papers.arxiv_2303_10250.gainMatrixHist_le_fMax`,
  `Papers.arxiv_2303_10250.gainMatrixHist_le_fMax_of_one`.
* `Papers.arxiv_2303_10250.fMinInv`, `Papers.arxiv_2303_10250.fMin`,
  `Papers.arxiv_2303_10250.inv_gainMatrixHist_le_of_ge_window`,
  `Papers.arxiv_2303_10250.fMin_le_gainMatrixHist`.

## Source correspondence

`main.tex` (compiled lines 234–277):
* Lemma 4.1 (`\label{lemma:1}`, lines 235–248): `fMaxInv`, `fMax`, `gainMatrixHist_le_fMax`,
  `gainMatrixHist_le_fMax_of_one`.
* Lemma 4.2 (lines 253–267): `fMinInv`, `fMin`, `inv_gainMatrixHist_le_of_ge_window`,
  `fMin_le_gainMatrixHist`.
* Theorem 4.1 hyperparameter conditions (`\label{theo:1}`, lines 274–277): `etaThresholdOne`,
  `etaThresholdTwo`, `IsAdmissibleHyperparams`.

## Formalization Notes

* Section 4 (Lemma 4.2, lines 253–255): the statement writes
  `F_{\min}^{-1} I = F_{\Delta T - 1}^{-1} + \frac{\kappa \epsilon_2 I}
  {\lambda (1 - 1 / \lambda^{\Delta T})}`
  and `F_k \ge F_{\min}` for all `k \ge 0`, conflating a scalar multiple of `I` with a matrix
  expression involving `F_{\Delta T - 1}^{-1}` and omitting the factor `\lambda^{\Delta T - 1}`
  required on the initial transient `0 \le k < \Delta T`
  (`F_k^{-1} \le \lambda^{\Delta T - 1 - k} F_{\Delta T - 1}^{-1}`).
  `inv_gainMatrixHist_le_of_ge_window` proves the exact matrix bound for `k \ge \Delta T`, and
  `fMin_le_gainMatrixHist` proves the uniform scalar Loewner bound `F_{\min} I \le F_k` for all
  `k \ge 0` with `F_{\min}^{-1} = \lambda^{\Delta T - 1} M_{\Delta T - 1} +
  \frac{\kappa \epsilon_2}{\lambda (1 - 1 / \lambda^{\Delta T})}`.
-/

@[expose] public section

open Filter InnerProductSpace
open scoped ENNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2303_10250

/-! ### 1. Hyperparameter Admissibility Thresholds -/

section Hyperparameters

/-- First lower threshold on `η` from Theorem 4.1:
`(λ (κ + 2 λ) + λ √(5 κ² - 4 λ κ + 4 λ²)) / (2 λ - κ)`. -/
noncomputable def etaThresholdOne (lmd κ : ℝ) : ℝ :=
  (lmd * (κ + 2 * lmd) + lmd * Real.sqrt (5 * κ ^ 2 - 4 * lmd * κ + 4 * lmd ^ 2)) /
    (2 * lmd - κ)

/-- Definitional expansion of `etaThresholdOne`. -/
theorem etaThresholdOne_def (lmd κ : ℝ) :
    etaThresholdOne lmd κ =
      (lmd * (κ + 2 * lmd) + lmd * Real.sqrt (5 * κ ^ 2 - 4 * lmd * κ + 4 * lmd ^ 2)) /
        (2 * lmd - κ) := rfl

/-- Second lower threshold on `η` from Theorem 4.1:
`4 λ (1 - β)² / (λ - (1 - β)²)`. -/
noncomputable def etaThresholdTwo (lmd β : ℝ) : ℝ :=
  4 * lmd * (1 - β) ^ 2 / (lmd - (1 - β) ^ 2)

/-- Definitional expansion of `etaThresholdTwo`. -/
theorem etaThresholdTwo_def (lmd β : ℝ) :
    etaThresholdTwo lmd β = 4 * lmd * (1 - β) ^ 2 / (lmd - (1 - β) ^ 2) := rfl

/-- Hyperparameter admissibility conditions of Theorem 4.1:
`λ ≥ 1`, `0 < κ < 2 λ`, `0 < β < 2`, and `η ≥ max {etaThresholdOne λ κ, etaThresholdTwo λ β}`. -/
def IsAdmissibleHyperparams (lmd κ β η : ℝ) : Prop :=
  1 ≤ lmd ∧ 0 < κ ∧ κ < 2 * lmd ∧ 0 < β ∧ β < 2 ∧
    max (etaThresholdOne lmd κ) (etaThresholdTwo lmd β) ≤ η

/-- Definitional equality for `IsAdmissibleHyperparams`. -/
theorem isAdmissibleHyperparams_def (lmd κ β η : ℝ) :
    IsAdmissibleHyperparams lmd κ β η =
      (1 ≤ lmd ∧ 0 < κ ∧ κ < 2 * lmd ∧ 0 < β ∧ β < 2 ∧
        max (etaThresholdOne lmd κ) (etaThresholdTwo lmd β) ≤ η) := rfl

/-- Characterization of `IsAdmissibleHyperparams`. -/
@[simp, grind =]
theorem isAdmissibleHyperparams_iff (lmd κ β η : ℝ) :
    IsAdmissibleHyperparams lmd κ β η ↔
      1 ≤ lmd ∧ 0 < κ ∧ κ < 2 * lmd ∧ 0 < β ∧ β < 2 ∧
        max (etaThresholdOne lmd κ) (etaThresholdTwo lmd β) ≤ η := Iff.rfl

/-- Strict positivity of the discriminant `5 κ² - 4 λ κ + 4 λ²` when `0 < κ`. -/
theorem discriminant_pos {lmd κ : ℝ} (hκ : 0 < κ) :
    0 < 5 * κ ^ 2 - 4 * lmd * κ + 4 * lmd ^ 2 := by
  have hsq : 0 ≤ (κ - 2 * lmd) ^ 2 := sq_nonneg _
  nlinarith [sq_pos_of_pos hκ]

/-- Strict inequality `κ < etaThresholdOne lmd κ` whenever `1 ≤ lmd` and `κ < 2 lmd`. -/
theorem etaThresholdOne_gt_kappa {lmd κ : ℝ} (hlmd : 1 ≤ lmd) (hκ2 : κ < 2 * lmd) :
    κ < etaThresholdOne lmd κ := by
  rw [etaThresholdOne_def, lt_div_iff₀ (sub_pos.mpr hκ2)]
  have hsqrt : 0 ≤ lmd * Real.sqrt (5 * κ ^ 2 - 4 * lmd * κ + 4 * lmd ^ 2) :=
    mul_nonneg (zero_le_one.trans hlmd) (Real.sqrt_nonneg _)
  have hsq1 : 0 ≤ (κ - lmd) ^ 2 := sq_nonneg _
  have hsq2 : 0 < lmd ^ 2 := sq_pos_of_pos (zero_lt_one.trans_le hlmd)
  nlinarith

/-- Nonnegativity of `etaThresholdTwo lmd β` whenever `1 ≤ lmd` and `0 < β < 2`. -/
theorem etaThresholdTwo_nonneg {lmd β : ℝ} (hlmd : 1 ≤ lmd) (hβ0 : 0 < β) (hβ2 : β < 2) :
    0 ≤ etaThresholdTwo lmd β := by
  rw [etaThresholdTwo_def]
  have hb : (1 - β) ^ 2 < 1 := by nlinarith
  have hden : 0 < lmd - (1 - β) ^ 2 := by linarith
  exact div_nonneg (by positivity) hden.le

/-- Nonnegativity of the quadratic `(2 λ - κ) η² - 2 λ (κ + 2 λ) η + 4 λ² κ` when
`etaThresholdOne lmd κ ≤ η`. -/
theorem quad_eta_one_nonneg {lmd κ η : ℝ} (hlmd : 1 ≤ lmd) (hκ : 0 < κ) (hκ2 : κ < 2 * lmd)
    (hη : etaThresholdOne lmd κ ≤ η) :
    0 ≤ (2 * lmd - κ) * η ^ 2 - 2 * lmd * (κ + 2 * lmd) * η + 4 * lmd ^ 2 * κ := by
  have hden : 0 < 2 * lmd - κ := sub_pos.mpr hκ2
  rw [etaThresholdOne_def, div_le_iff₀ hden] at hη
  have hlmd_pos : 0 < lmd := zero_lt_one.trans_le hlmd
  have hdisc : 0 ≤ 5 * κ ^ 2 - 4 * lmd * κ + 4 * lmd ^ 2 :=
    (discriminant_pos hκ).le
  have h1 : lmd * Real.sqrt (5 * κ ^ 2 - 4 * lmd * κ + 4 * lmd ^ 2) ≤
      (2 * lmd - κ) * η - lmd * (κ + 2 * lmd) := by linarith
  have h2 : (lmd * Real.sqrt (5 * κ ^ 2 - 4 * lmd * κ + 4 * lmd ^ 2)) ^ 2 ≤
      ((2 * lmd - κ) * η - lmd * (κ + 2 * lmd)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, Real.sq_sqrt hdisc] at h2
  have hid :
      ((2 * lmd - κ) * η - lmd * (κ + 2 * lmd)) ^ 2 -
          lmd ^ 2 * (5 * κ ^ 2 - 4 * lmd * κ + 4 * lmd ^ 2) =
        (2 * lmd - κ) *
          ((2 * lmd - κ) * η ^ 2 - 2 * lmd * (κ + 2 * lmd) * η + 4 * lmd ^ 2 * κ) := by
    ring
  have hprod : 0 ≤ (2 * lmd - κ) *
      ((2 * lmd - κ) * η ^ 2 - 2 * lmd * (κ + 2 * lmd) * η + 4 * lmd ^ 2 * κ) := by
    linarith
  exact nonneg_of_mul_nonneg_right hprod hden

/-- Nonnegativity of `(4 λ - κ) η² - 4 λ (λ + κ) η + 4 λ² κ` when `etaThresholdOne lmd κ ≤ η`. -/
theorem quad_eta_two_nonneg {lmd κ η : ℝ} (hlmd : 1 ≤ lmd) (hκ : 0 < κ) (hκ2 : κ < 2 * lmd)
    (hη : etaThresholdOne lmd κ ≤ η) :
    0 ≤ (4 * lmd - κ) * η ^ 2 - 4 * lmd * (lmd + κ) * η + 4 * lmd ^ 2 * κ := by
  have hq1 := quad_eta_one_nonneg hlmd hκ hκ2 hη
  have hκ_lt_η : κ < η := lt_of_lt_of_le (etaThresholdOne_gt_kappa hlmd hκ2) hη
  have hlmd_pos : 0 < lmd := zero_lt_one.trans_le hlmd
  have hid :
      (4 * lmd - κ) * η ^ 2 - 4 * lmd * (lmd + κ) * η + 4 * lmd ^ 2 * κ =
        ((2 * lmd - κ) * η ^ 2 - 2 * lmd * (κ + 2 * lmd) * η + 4 * lmd ^ 2 * κ) +
          2 * lmd * η * (η - κ) := by
    ring
  rw [hid]
  have hrem : 0 ≤ 2 * lmd * η * (η - κ) := by
    have hη_pos : 0 < η := hκ.trans hκ_lt_η
    have hsub : 0 < η - κ := sub_pos.mpr hκ_lt_η
    positivity
  linarith

/-- Strict inequality `κ < η` under `IsAdmissibleHyperparams lmd κ β η`. -/
theorem IsAdmissibleHyperparams.kappa_lt_eta {lmd κ β η : ℝ}
    (h : IsAdmissibleHyperparams lmd κ β η) : κ < η :=
  lt_of_lt_of_le (etaThresholdOne_gt_kappa h.1 h.2.2.1)
    ((le_max_left _ _).trans h.2.2.2.2.2)

end Hyperparameters

/-! ### 2. Loewner Scalar-Multiple Inversion Helpers -/

section MatrixLoewnerInv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inv_le_smul_one_of_smul_one_le {A : Matrix ι ι ℝ} (hA : A.PosDef) {c : ℝ}
    (hc : 0 < c) (hle : c • (1 : Matrix ι ι ℝ) ≤ A) :
    A⁻¹ ≤ c⁻¹ • (1 : Matrix ι ι ℝ) := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun y ↦ ?_
  · exact ((Matrix.PosSemidef.one (n := ι) (R := ℝ)).smul (inv_pos.mpr hc).le).isHermitian.sub
      hA.inv.isHermitian
  · set x : ι → ℝ := A⁻¹ *ᵥ y
    have hAx : A *ᵥ x = y := by
      dsimp [x]
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
        Matrix.one_mulVec]
    have hle_x : c * (x ⬝ᵥ x) ≤ x ⬝ᵥ y := by
      have hquad := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg x
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, star_trivial, hAx] at hquad
      linarith
    have hcs : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
      let xv : EuclideanSpace ℝ ι := WithLp.toLp 2 x
      let yv : EuclideanSpace ℝ ι := WithLp.toLp 2 y
      have hinner : ⟪xv, yv⟫_ℝ = x ⬝ᵥ y := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
          dotProduct, xv, yv]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      have hxx : ‖xv‖ ^ 2 = x ⬝ᵥ x := by
        have hi := real_inner_self_eq_norm_sq xv
        simpa only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
          dotProduct, xv] using hi.symm
      have hyy : ‖yv‖ ^ 2 = y ⬝ᵥ y := by
        have hi := real_inner_self_eq_norm_sq yv
        simpa only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
          dotProduct, yv] using hi.symm
      have h1 : |⟪xv, yv⟫_ℝ| ≤ ‖xv‖ * ‖yv‖ := abs_real_inner_le_norm xv yv
      have h2 : |⟪xv, yv⟫_ℝ| ^ 2 ≤ (‖xv‖ * ‖yv‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, mul_pow, hinner, hxx, hyy] at h2
      exact h2
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, star_trivial]
    by_cases hy0 : y = 0
    · subst hy0
      simp
    · have hxy_pos : 0 < x ⬝ᵥ y := by
        have hx0 : x ≠ 0 := by
          intro hx
          apply hy0
          rw [← hAx, hx, Matrix.mulVec_zero]
        have hpos := hA.dotProduct_mulVec_pos hx0
        simpa [hAx, star_trivial] using hpos
      have hmul : c * (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ y) * (y ⬝ᵥ y) := by
        calc c * (x ⬝ᵥ y) ^ 2
            ≤ c * ((x ⬝ᵥ x) * (y ⬝ᵥ y)) :=
              mul_le_mul_of_nonneg_left hcs hc.le
          _ = (c * (x ⬝ᵥ x)) * (y ⬝ᵥ y) := by ring
          _ ≤ (x ⬝ᵥ y) * (y ⬝ᵥ y) :=
              mul_le_mul_of_nonneg_right hle_x (dotProduct_self_star_nonneg y)
      have hdiv : c * (x ⬝ᵥ y) ≤ y ⬝ᵥ y := by
        have h1 : (x ⬝ᵥ y) * (c * (x ⬝ᵥ y)) ≤ (x ⬝ᵥ y) * (y ⬝ᵥ y) := by linarith
        exact le_of_mul_le_mul_left h1 hxy_pos
      have hdiv2 : y ⬝ᵥ A⁻¹ *ᵥ y ≤ c⁻¹ * (y ⬝ᵥ y) := by
        have hcomm : y ⬝ᵥ (A⁻¹ *ᵥ y) = x ⬝ᵥ y := dotProduct_comm y x
        rw [hcomm]
        calc x ⬝ᵥ y = c⁻¹ * (c * (x ⬝ᵥ y)) := by field_simp [hc.ne']
          _ ≤ c⁻¹ * (y ⬝ᵥ y) := mul_le_mul_of_nonneg_left hdiv (inv_pos.mpr hc).le
      linarith

private lemma smul_one_inv_le_of_le_smul_one {A : Matrix ι ι ℝ} (hA : A.PosDef) {c : ℝ}
    (hc : 0 < c) (hle : A ≤ c • (1 : Matrix ι ι ℝ)) :
    c⁻¹ • (1 : Matrix ι ι ℝ) ≤ A⁻¹ := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun y ↦ ?_
  · exact hA.inv.isHermitian.sub
      ((Matrix.PosSemidef.one (n := ι) (R := ℝ)).smul (inv_pos.mpr hc).le).isHermitian
  · set x : ι → ℝ := A⁻¹ *ᵥ y
    have hAx : A *ᵥ x = y := by
      dsimp [x]
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
        Matrix.one_mulVec]
    have hnonneg : 0 ≤ (x - c⁻¹ • y) ⬝ᵥ (A *ᵥ (x - c⁻¹ • y)) :=
      hA.posSemidef.dotProduct_mulVec_nonneg (x - c⁻¹ • y)
    have hAy_le : y ⬝ᵥ (A *ᵥ y) ≤ c * (y ⬝ᵥ y) := by
      have hq := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg y
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, star_trivial] at hq
      linarith
    have hcross2 : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ y := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (A *ᵥ x) i = y i := congrFun hAx i
      simp only [Matrix.mulVec, dotProduct] at hi
      calc ∑ j : ι, x j * (A j i * y i)
          = ∑ j : ι, (A i j * x j) * y i :=
            Finset.sum_congr rfl fun j _ ↦ by
              have hsym : A j i = A i j := by
                simpa [star_trivial] using hA.isHermitian.apply i j
              rw [hsym]
              ring
        _ = (∑ j : ι, A i j * x j) * y i := (Finset.sum_mul _ _ _).symm
        _ = y i * y i := by rw [hi]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hAx, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, hcross2, ← mul_assoc] at hnonneg
    have hc2 : c⁻¹ ^ 2 * (y ⬝ᵥ (A *ᵥ y)) ≤ c⁻¹ * (y ⬝ᵥ y) := by
      calc c⁻¹ ^ 2 * (y ⬝ᵥ (A *ᵥ y))
          ≤ c⁻¹ ^ 2 * (c * (y ⬝ᵥ y)) :=
            mul_le_mul_of_nonneg_left hAy_le (sq_nonneg _)
        _ = c⁻¹ * (y ⬝ᵥ y) := by field_simp [hc.ne']
    rw [sq] at hc2
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, star_trivial, dotProduct_comm y x]
    linarith

/-- For a positive-definite matrix `A` and scalar `c > 0`, `c • I ≤ A` if and only if
`A⁻¹ ≤ c⁻¹ • I`. -/
theorem smul_one_le_posDef_iff_inv_le {A : Matrix ι ι ℝ} (hA : A.PosDef) {c : ℝ}
    (hc : 0 < c) :
    c • (1 : Matrix ι ι ℝ) ≤ A ↔ A⁻¹ ≤ c⁻¹ • (1 : Matrix ι ι ℝ) := by
  constructor
  · exact inv_le_smul_one_of_smul_one_le hA hc
  · intro h
    have hinv := smul_one_inv_le_of_le_smul_one hA.inv (inv_pos.mpr hc) h
    let _ := hA.isUnit.invertible
    rwa [Matrix.inv_inv_of_invertible, inv_inv] at hinv

/-- For a positive-definite matrix `A` and scalar `c > 0`, `A ≤ c • I` if and only if
`c⁻¹ • I ≤ A⁻¹`. -/
theorem posDef_le_smul_one_iff_inv_le_inv {A : Matrix ι ι ℝ} (hA : A.PosDef) {c : ℝ}
    (hc : 0 < c) :
    A ≤ c • (1 : Matrix ι ι ℝ) ↔ c⁻¹ • (1 : Matrix ι ι ℝ) ≤ A⁻¹ := by
  constructor
  · exact smul_one_inv_le_of_le_smul_one hA hc
  · intro h
    have hinv := inv_le_smul_one_of_smul_one_le hA.inv (inv_pos.mpr hc) h
    let _ := hA.isUnit.invertible
    rwa [Matrix.inv_inv_of_invertible, inv_inv] at hinv

end MatrixLoewnerInv

/-! ### 3. Uniform Gain-Matrix Upper Bound Under Persistent Excitation (Lemma 4.1) -/

section GainUpperBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Inverse upper gain constant `F_{\max}^{-1}` from Lemma 4.1:
`\frac{\kappa \epsilon_1 (\lambda - 1)}{\lambda (\lambda^{\Delta T} - 1)} - (\eta - \kappa) M`. -/
noncomputable def fMaxInv (lmd κ η ε₁ M : ℝ) (ΔT : ℕ) : ℝ :=
  κ * ε₁ * (lmd - 1) / (lmd * (lmd ^ ΔT - 1)) - (η - κ) * M

/-- Definitional expansion of `fMaxInv`. -/
theorem fMaxInv_def (lmd κ η ε₁ M : ℝ) (ΔT : ℕ) :
    fMaxInv lmd κ η ε₁ M ΔT =
      κ * ε₁ * (lmd - 1) / (lmd * (lmd ^ ΔT - 1)) - (η - κ) * M := rfl

/-- Upper gain constant `F_{\max} = (F_{\max}^{-1})⁻¹` from Lemma 4.1. -/
noncomputable def fMax (lmd κ η ε₁ M : ℝ) (ΔT : ℕ) : ℝ :=
  (fMaxInv lmd κ η ε₁ M ΔT)⁻¹

/-- Definitional expansion of `fMax`. -/
theorem fMax_def (lmd κ η ε₁ M : ℝ) (ΔT : ℕ) :
    fMax lmd κ η ε₁ M ΔT = (fMaxInv lmd κ η ε₁ M ΔT)⁻¹ := rfl

/-- In the non-forgetting regime `λ = 1`, if `F₀ ≤ F_max • I`, then
`gainMatrixHist 1 κ η φ F₀ k ≤ F_max • I` for all `k ≥ 0`. -/
theorem gainMatrixHist_le_fMax_of_one {κ η Fmax : ℝ} (hκ : 0 ≤ κ) (hκη : κ ≤ η)
    (φ : ℕ → EuclideanSpace ℝ ι) {F₀ : Matrix ι ι ℝ} (hF₀ : F₀.PosDef)
    (hF₀_le : F₀ ≤ Fmax • (1 : Matrix ι ι ℝ)) (k : ℕ) :
    gainMatrixHist 1 κ η φ F₀ k ≤ Fmax • (1 : Matrix ι ι ℝ) := by
  have hstep := gainMatrixHist_add_le_pow_smul zero_lt_one hκ hκη φ hF₀ 0 k
  rw [Nat.zero_add, one_pow, one_smul, gainMatrixHist_zero] at hstep
  exact hstep.trans hF₀_le

/-- **Lemma 4.1**: under persistent excitation with `λ > 1`, `0 < κ ≤ η`,
`F_{\max}^{-1} > 0`, and `F₀ ≤ (F_{\max} / λ^{\Delta T - 1}) • I`, the gain matrix trajectory
satisfies `gainMatrixHist lmd κ η φ F₀ k ≤ F_{\max} • I` for all `k ≥ 0`. -/
theorem gainMatrixHist_le_fMax {lmd κ η ε₁ ε₂ : ℝ} {ΔT : ℕ}
    (hlmd : 1 < lmd) (hκ : 0 < κ) (hκη : κ ≤ η)
    {φ : ℕ → EuclideanSpace ℝ ι} (hpe : IsPersistentlyExciting φ ΔT ε₁ ε₂)
    {F₀ : Matrix ι ι ℝ} (hF₀ : F₀.PosDef)
    (hinv_pos : 0 < fMaxInv lmd κ η ε₁ (sSup (Set.range fun i ↦ ‖φ i‖ ^ 2)) ΔT)
    (hF₀_le : F₀ ≤
      (fMax lmd κ η ε₁ (sSup (Set.range fun i ↦ ‖φ i‖ ^ 2)) ΔT / lmd ^ (ΔT - 1)) •
        (1 : Matrix ι ι ℝ)) (k : ℕ) :
    gainMatrixHist lmd κ η φ F₀ k ≤
      fMax lmd κ η ε₁ (sSup (Set.range fun i ↦ ‖φ i‖ ^ 2)) ΔT • (1 : Matrix ι ι ℝ) := by
  set M : ℝ := sSup (Set.range fun i ↦ ‖φ i‖ ^ 2)
  set Fmax : ℝ := fMax lmd κ η ε₁ M ΔT
  have hlmd_pos : 0 < lmd := zero_lt_one.trans hlmd
  have hFmax_pos : 0 < Fmax := inv_pos.mpr hinv_pos
  have hFmax_inv : Fmax⁻¹ = fMaxInv lmd κ η ε₁ M ΔT := inv_inv _
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < ΔT
    · have hpow_le : lmd ^ k ≤ lmd ^ (ΔT - 1) :=
        pow_le_pow_right₀ hlmd.le (by omega)
      have h0k := gainMatrixHist_add_le_pow_smul hlmd_pos hκ.le hκη φ hF₀ 0 k
      rw [Nat.zero_add, gainMatrixHist_zero] at h0k
      have hsmul : lmd ^ k • F₀ ≤
          lmd ^ k • ((Fmax / lmd ^ (ΔT - 1)) • (1 : Matrix ι ι ℝ)) := by
        rw [Matrix.le_iff] at hF₀_le ⊢
        simpa [smul_sub] using hF₀_le.smul (pow_nonneg hlmd_pos.le k)
      have hcoeff : lmd ^ k * (Fmax / lmd ^ (ΔT - 1)) ≤ Fmax := by
        have hden : 0 < lmd ^ (ΔT - 1) := pow_pos hlmd_pos _
        rw [mul_div_assoc', div_le_iff₀ hden]
        calc lmd ^ k * Fmax ≤ lmd ^ (ΔT - 1) * Fmax :=
              mul_le_mul_of_nonneg_right hpow_le hFmax_pos.le
          _ = Fmax * lmd ^ (ΔT - 1) := mul_comm _ _
      have h1 : lmd ^ k • ((Fmax / lmd ^ (ΔT - 1)) • (1 : Matrix ι ι ℝ)) ≤
          Fmax • (1 : Matrix ι ι ℝ) := by
        rw [smul_smul, Matrix.le_iff, ← sub_smul]
        exact (Matrix.PosSemidef.one (n := ι) (R := ℝ)).smul (sub_nonneg.mpr hcoeff)
      exact (h0k.trans hsmul).trans h1
    · have hkΔ : ΔT ≤ k := Nat.not_lt.mp hk
      have hHk_pos : (gainMatrixHist lmd κ η φ F₀ k).PosDef :=
        gainMatrixHist_posDef hlmd_pos hκ.le hκη φ hF₀ k
      rw [posDef_le_smul_one_iff_inv_le_inv hHk_pos hFmax_pos]
      set Δmax : ℝ := 1 + (η - κ) * Fmax * M
      have hM_nn : 0 ≤ M :=
        le_csSup_of_le hpe.bddAbove_norm_sq ⟨0, rfl⟩ (sq_nonneg _)
      have hΔmax_pos : 0 < Δmax := by
        have hsub : 0 ≤ η - κ := sub_nonneg.mpr hκη
        dsimp [Δmax]
        positivity
      have hunroll := inv_gainMatrixHist_add_eq hlmd_pos hκ.le hκη φ hF₀ (k - ΔT) ΔT
      rw [Nat.sub_add_cancel hkΔ] at hunroll
      have hterm_ge :
          ∀ j ∈ Finset.range ΔT,
            (lmd⁻¹ ^ ΔT * (κ / Δmax)) • outerSelf (φ (k - ΔT + j)) ≤
              (lmd⁻¹ ^ (ΔT - j) * (κ / (1 + (η - κ) *
                ((φ (k - ΔT + j)).ofLp ⬝ᵥ
                  gainMatrixHist lmd κ η φ F₀ (k - ΔT + j) *ᵥ
                    (φ (k - ΔT + j)).ofLp)))) •
                outerSelf (φ (k - ΔT + j)) := by
        intro j hj
        have hj_lt : j < ΔT := Finset.mem_range.mp hj
        have hidx_lt : k - ΔT + j < k := by omega
        have hH_le : gainMatrixHist lmd κ η φ F₀ (k - ΔT + j) ≤
            Fmax • (1 : Matrix ι ι ℝ) := ih (k - ΔT + j) hidx_lt
        have hq_le :
            (φ (k - ΔT + j)).ofLp ⬝ᵥ
              gainMatrixHist lmd κ η φ F₀ (k - ΔT + j) *ᵥ (φ (k - ΔT + j)).ofLp ≤
              Fmax * M := by
          have hquad := (Matrix.le_iff.mp hH_le).dotProduct_mulVec_nonneg
            (φ (k - ΔT + j)).ofLp
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
            dotProduct_smul, smul_eq_mul, star_trivial] at hquad
          have hself : (φ (k - ΔT + j)).ofLp ⬝ᵥ (φ (k - ΔT + j)).ofLp =
              ‖φ (k - ΔT + j)‖ ^ 2 := by
            have hi := real_inner_self_eq_norm_sq (φ (k - ΔT + j))
            simpa only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
              dotProduct] using hi
          rw [hself] at hquad
          have hnorm_le : ‖φ (k - ΔT + j)‖ ^ 2 ≤ M :=
            le_csSup hpe.bddAbove_norm_sq ⟨k - ΔT + j, rfl⟩
          have hmul_le : Fmax * ‖φ (k - ΔT + j)‖ ^ 2 ≤ Fmax * M :=
            mul_le_mul_of_nonneg_left hnorm_le hFmax_pos.le
          linarith
        have hden_le :
            1 + (η - κ) * ((φ (k - ΔT + j)).ofLp ⬝ᵥ
              gainMatrixHist lmd κ η φ F₀ (k - ΔT + j) *ᵥ (φ (k - ΔT + j)).ofLp) ≤ Δmax := by
          have hsub : 0 ≤ η - κ := sub_nonneg.mpr hκη
          dsimp [Δmax]
          nlinarith
        have hden_pos :
            0 < 1 + (η - κ) * ((φ (k - ΔT + j)).ofLp ⬝ᵥ
              gainMatrixHist lmd κ η φ F₀ (k - ΔT + j) *ᵥ (φ (k - ΔT + j)).ofLp) :=
          one_add_sub_pos hκη _
            (gainMatrixHist_posDef hlmd_pos hκ.le hκη φ hF₀ (k - ΔT + j)).posSemidef
        have hfrac_le :
            κ / Δmax ≤ κ / (1 + (η - κ) * ((φ (k - ΔT + j)).ofLp ⬝ᵥ
              gainMatrixHist lmd κ η φ F₀ (k - ΔT + j) *ᵥ (φ (k - ΔT + j)).ofLp)) :=
          div_le_div_of_nonneg_left hκ.le hden_pos hden_le
        have hpow_inv : lmd⁻¹ ^ ΔT ≤ lmd⁻¹ ^ (ΔT - j) := by
          rw [inv_pow, inv_pow]
          exact inv_anti₀ (pow_pos hlmd_pos _) (pow_le_pow_right₀ hlmd.le (by omega))
        have hcoeff_le :
            lmd⁻¹ ^ ΔT * (κ / Δmax) ≤
              lmd⁻¹ ^ (ΔT - j) * (κ / (1 + (η - κ) * ((φ (k - ΔT + j)).ofLp ⬝ᵥ
                gainMatrixHist lmd κ η φ F₀ (k - ΔT + j) *ᵥ (φ (k - ΔT + j)).ofLp))) :=
          mul_le_mul hpow_inv hfrac_le (div_nonneg hκ.le hΔmax_pos.le)
            (pow_nonneg (inv_pos.mpr hlmd_pos).le _)
        rw [Matrix.le_iff, ← sub_smul]
        exact (posSemidef_outerSelf _).smul (sub_nonneg.mpr hcoeff_le)
      have hsum_ge :
          (lmd⁻¹ ^ ΔT * (κ / Δmax)) • peGramSum φ k ΔT ≤
            (gainMatrixHist lmd κ η φ F₀ k)⁻¹ := by
        rw [hunroll]
        have hfirst : (0 : Matrix ι ι ℝ) ≤
            lmd⁻¹ ^ ΔT • (gainMatrixHist lmd κ η φ F₀ (k - ΔT))⁻¹ :=
          ((gainMatrixHist_posDef hlmd_pos hκ.le hκη φ hF₀ (k - ΔT)).inv.posSemidef.smul
            (pow_nonneg (inv_pos.mpr hlmd_pos).le ΔT)).nonneg
        have hpe_eq : peGramSum φ k ΔT =
            ∑ j ∈ Finset.range ΔT, outerSelf (φ (k - ΔT + j)) := by
          rw [peGramSum_def, Finset.sum_Ico_eq_sum_range, Nat.sub_sub_self hkΔ]
        rw [hpe_eq, Finset.smul_sum]
        have hsum_le :
            (∑ j ∈ Finset.range ΔT,
              (lmd⁻¹ ^ ΔT * (κ / Δmax)) • outerSelf (φ (k - ΔT + j))) ≤
            ∑ j ∈ Finset.range ΔT,
              (lmd⁻¹ ^ (ΔT - j) * (κ / (1 + (η - κ) *
                ((φ (k - ΔT + j)).ofLp ⬝ᵥ
                  gainMatrixHist lmd κ η φ F₀ (k - ΔT + j) *ᵥ
                    (φ (k - ΔT + j)).ofLp)))) •
                outerSelf (φ (k - ΔT + j)) :=
          Finset.sum_le_sum hterm_ge
        exact (add_le_add hfirst hsum_le).trans_eq' (zero_add _)
      have hpe_low :
          (lmd⁻¹ ^ ΔT * (κ / Δmax) * ε₁) • (1 : Matrix ι ι ℝ) ≤
            (lmd⁻¹ ^ ΔT * (κ / Δmax)) • peGramSum φ k ΔT := by
        have hc_nn : 0 ≤ lmd⁻¹ ^ ΔT * (κ / Δmax) :=
          mul_nonneg (pow_nonneg (inv_pos.mpr hlmd_pos).le _)
            (div_nonneg hκ.le hΔmax_pos.le)
        rw [mul_smul, Matrix.le_iff]
        have h1 := Matrix.le_iff.mp (hpe.2.2.2 k hkΔ).1
        simpa [smul_sub] using h1.smul hc_nn
      have hscalar_ge : Fmax⁻¹ ≤ lmd⁻¹ ^ ΔT * (κ / Δmax) * ε₁ := by
        have hpow_gt : 1 < lmd ^ ΔT := one_lt_pow₀ hlmd hpe.1.ne'
        have hden1 : 0 < lmd * (lmd ^ ΔT - 1) := mul_pos hlmd_pos (sub_pos.mpr hpow_gt)
        have hgeom_le : (lmd - 1) / (lmd * (lmd ^ ΔT - 1)) ≤ lmd⁻¹ ^ ΔT := by
          rw [inv_pow, div_le_iff₀ hden1]
          have hpow_ge : lmd ≤ lmd ^ ΔT := le_self_pow₀ hlmd.le hpe.1.ne'
          have hmul : (lmd ^ ΔT)⁻¹ * (lmd * (lmd ^ ΔT - 1)) = lmd - lmd / lmd ^ ΔT := by
            field_simp [(pow_pos hlmd_pos ΔT).ne']
          rw [hmul]
          have hdiv_le : lmd / lmd ^ ΔT ≤ 1 := div_le_one_of_le₀ hpow_ge (pow_nonneg hlmd_pos.le _)
          linarith
        have hId_eq : Fmax⁻¹ = κ * ε₁ * (lmd - 1) / (lmd * (lmd ^ ΔT - 1)) / Δmax := by
          have hne_Δmax : Δmax ≠ 0 := hΔmax_pos.ne'
          rw [eq_div_iff hne_Δmax]
          dsimp [Δmax]
          calc Fmax⁻¹ * (1 + (η - κ) * Fmax * M)
              = Fmax⁻¹ + (η - κ) * M * (Fmax⁻¹ * Fmax) := by ring
            _ = fMaxInv lmd κ η ε₁ M ΔT + (η - κ) * M * 1 := by
                have hprod : Fmax⁻¹ * Fmax = 1 := inv_mul_cancel₀ hFmax_pos.ne'
                rw [hprod, hFmax_inv]
            _ = κ * ε₁ * (lmd - 1) / (lmd * (lmd ^ ΔT - 1)) := by
                rw [fMaxInv_def]; ring
        rw [hId_eq]
        have h1 : κ * ε₁ * (lmd - 1) / (lmd * (lmd ^ ΔT - 1)) ≤ κ * ε₁ * lmd⁻¹ ^ ΔT := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hgeom_le (mul_nonneg hκ.le hpe.2.1.le)
        calc κ * ε₁ * (lmd - 1) / (lmd * (lmd ^ ΔT - 1)) / Δmax
            ≤ (κ * ε₁ * lmd⁻¹ ^ ΔT) / Δmax :=
              div_le_div_of_nonneg_right h1 hΔmax_pos.le
          _ = lmd⁻¹ ^ ΔT * (κ / Δmax) * ε₁ := by ring
      have hfinal : Fmax⁻¹ • (1 : Matrix ι ι ℝ) ≤
          (lmd⁻¹ ^ ΔT * (κ / Δmax) * ε₁) • (1 : Matrix ι ι ℝ) := by
        rw [Matrix.le_iff, ← sub_smul]
        exact (Matrix.PosSemidef.one (n := ι) (R := ℝ)).smul (sub_nonneg.mpr hscalar_ge)
      exact (hfinal.trans hpe_low).trans hsum_ge

end GainUpperBound

/-! ### 4. Uniform Gain-Matrix Lower Bound Under Persistent Excitation (Lemma 4.2) -/

section GainLowerBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Inverse lower gain constant `F_{\min}^{-1}` for `k ≥ 0`:
`\lambda^{\Delta T - 1} M_{\Delta T - 1} +
\frac{\kappa \epsilon_2}{\lambda (1 - \lambda^{-\Delta T})}`, where `M_{\Delta T - 1}`
upper-bounds `F_{\Delta T - 1}^{-1}`. -/
noncomputable def fMinInv (lmd κ ε₂ M₀ : ℝ) (ΔT : ℕ) : ℝ :=
  lmd ^ (ΔT - 1) * M₀ + κ * ε₂ / (lmd * (1 - lmd⁻¹ ^ ΔT))

/-- Definitional expansion of `fMinInv`. -/
theorem fMinInv_def (lmd κ ε₂ M₀ : ℝ) (ΔT : ℕ) :
    fMinInv lmd κ ε₂ M₀ ΔT =
      lmd ^ (ΔT - 1) * M₀ + κ * ε₂ / (lmd * (1 - lmd⁻¹ ^ ΔT)) := rfl

/-- Lower gain constant `F_{\min} = (F_{\min}^{-1})⁻¹` from Lemma 4.2. -/
noncomputable def fMin (lmd κ ε₂ M₀ : ℝ) (ΔT : ℕ) : ℝ :=
  (fMinInv lmd κ ε₂ M₀ ΔT)⁻¹

/-- Definitional expansion of `fMin`. -/
theorem fMin_def (lmd κ ε₂ M₀ : ℝ) (ΔT : ℕ) :
    fMin lmd κ ε₂ M₀ ΔT = (fMinInv lmd κ ε₂ M₀ ΔT)⁻¹ := rfl

/-- Positivity of `fMinInv` when `1 < lmd`, `0 < κ`, `0 < ε₂`, `0 < M₀`, and `0 < ΔT`. -/
theorem fMinInv_pos {lmd κ ε₂ M₀ : ℝ} {ΔT : ℕ} (hlmd : 1 < lmd) (hκ : 0 < κ) (hε₂ : 0 < ε₂)
    (hM₀ : 0 < M₀) (hΔT : 0 < ΔT) :
    0 < fMinInv lmd κ ε₂ M₀ ΔT := by
  rw [fMinInv_def]
  have hlmd_pos : 0 < lmd := zero_lt_one.trans hlmd
  have hinv_lt : lmd⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlmd
  have hpow_lt : lmd⁻¹ ^ ΔT < 1 := pow_lt_one₀ (inv_pos.mpr hlmd_pos).le hinv_lt hΔT.ne'
  have hden : 0 < lmd * (1 - lmd⁻¹ ^ ΔT) := mul_pos hlmd_pos (sub_pos.mpr hpow_lt)
  positivity

/-- Exact matrix inverse upper bound from the proof of Lemma 4.2 for `k ≥ ΔT`:
`H(k)⁻¹ ≤ H(ΔT - 1)⁻¹ + \frac{\kappa \epsilon_2}{\lambda (1 - \lambda^{-\Delta T})} I`. -/
theorem inv_gainMatrixHist_le_of_ge_window {lmd κ η ε₁ ε₂ : ℝ} {ΔT : ℕ}
    (hlmd : 1 < lmd) (hκ : 0 < κ) (hκη : κ ≤ η)
    {φ : ℕ → EuclideanSpace ℝ ι} (hpe : IsPersistentlyExciting φ ΔT ε₁ ε₂)
    {F₀ : Matrix ι ι ℝ} (hF₀ : F₀.PosDef) {k : ℕ} (hk : ΔT ≤ k) :
    (gainMatrixHist lmd κ η φ F₀ k)⁻¹ ≤
      (gainMatrixHist lmd κ η φ F₀ (ΔT - 1))⁻¹ +
        (κ * ε₂ / (lmd * (1 - lmd⁻¹ ^ ΔT))) • (1 : Matrix ι ι ℝ) := by
  have hlmd_pos : 0 < lmd := zero_lt_one.trans hlmd
  have hinv_pos : 0 < lmd⁻¹ := inv_pos.mpr hlmd_pos
  have hinv_lt : lmd⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlmd
  have hpow_lt : lmd⁻¹ ^ ΔT < 1 := pow_lt_one₀ hinv_pos.le hinv_lt hpe.1.ne'
  have hgeom_den : 0 < 1 - lmd⁻¹ ^ ΔT := sub_pos.mpr hpow_lt
  have hgeom_eq :
      (∑ j ∈ Finset.range ΔT, lmd⁻¹ ^ j) = (1 - lmd⁻¹ ^ ΔT) / (1 - lmd⁻¹) := by
    rw [geom_sum_eq (ne_of_lt hinv_lt) ΔT, ← neg_div_neg_eq, neg_sub, neg_sub]
  have hstep_le : ∀ n : ℕ,
      (gainMatrixHist lmd κ η φ F₀ (n + 1))⁻¹ ≤
        lmd⁻¹ • (gainMatrixHist lmd κ η φ F₀ n)⁻¹ + (κ / lmd) • outerSelf (φ n) := by
    intro n
    rw [gainMatrixHist_succ,
      inv_gainMatrixStep_eq hlmd_pos hκ.le hκη (φ n)
        (gainMatrixHist_posDef hlmd_pos hκ.le hκη φ hF₀ n),
      Matrix.le_iff, add_sub_add_left_eq_sub, ← sub_smul]
    have hq_ge := one_le_one_add_sub hκη (φ n)
      (gainMatrixHist_posDef hlmd_pos hκ.le hκη φ hF₀ n).posSemidef
    have hden_pos : 0 < lmd * (1 + (η - κ) *
        ((φ n).ofLp ⬝ᵥ gainMatrixHist lmd κ η φ F₀ n *ᵥ (φ n).ofLp)) := by nlinarith
    have hfrac : κ / (lmd * (1 + (η - κ) *
        ((φ n).ofLp ⬝ᵥ gainMatrixHist lmd κ η φ F₀ n *ᵥ (φ n).ofLp))) ≤ κ / lmd := by
      rw [div_le_div_iff₀ hden_pos hlmd_pos]
      have hmul_le : lmd ≤ lmd * (1 + (η - κ) *
          ((φ n).ofLp ⬝ᵥ gainMatrixHist lmd κ η φ F₀ n *ᵥ (φ n).ofLp)) :=
        le_mul_of_one_le_right hlmd_pos.le hq_ge
      exact mul_le_mul_of_nonneg_left hmul_le hκ.le
    exact (posSemidef_outerSelf (φ n)).smul (sub_nonneg.mpr hfrac)
  let S : ℕ → Matrix ι ι ℝ := fun m ↦
    ∑ j ∈ Finset.range ΔT, (gainMatrixHist lmd κ η φ F₀ (m + j))⁻¹
  have hS_rec : ∀ m : ℕ,
      S (m + 1) ≤ lmd⁻¹ • S m + (κ * ε₂ / lmd) • (1 : Matrix ι ι ℝ) := by
    intro m
    dsimp [S]
    have hsum1 :
        (∑ j ∈ Finset.range ΔT, (gainMatrixHist lmd κ η φ F₀ (m + 1 + j))⁻¹) ≤
          ∑ j ∈ Finset.range ΔT,
            (lmd⁻¹ • (gainMatrixHist lmd κ η φ F₀ (m + j))⁻¹ +
              (κ / lmd) • outerSelf (φ (m + j))) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hidx : m + 1 + j = m + j + 1 := by omega
      rw [hidx]
      exact hstep_le (m + j)
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum] at hsum1
    have hpe_sum :
        (∑ j ∈ Finset.range ΔT, outerSelf (φ (m + j))) ≤
          ε₂ • (1 : Matrix ι ι ℝ) := by
      have heq : (∑ j ∈ Finset.range ΔT, outerSelf (φ (m + j))) =
          peGramSum φ (m + ΔT) ΔT := by
        rw [peGramSum_def, Nat.add_sub_cancel, Finset.sum_Ico_eq_sum_range,
          Nat.add_sub_cancel_left]
      rw [heq]
      exact (hpe.2.2.2 (m + ΔT) (by omega)).2
    have hpe_smul :
        (κ / lmd) • (∑ j ∈ Finset.range ΔT, outerSelf (φ (m + j))) ≤
          (κ * ε₂ / lmd) • (1 : Matrix ι ι ℝ) := by
      rw [← div_mul_eq_mul_div, mul_smul, Matrix.le_iff]
      have h1 := Matrix.le_iff.mp hpe_sum
      simpa [smul_sub] using h1.smul (div_nonneg hκ.le hlmd_pos.le)
    exact hsum1.trans (add_le_add_right hpe_smul _)
  have hS_iter : ∀ m : ℕ,
      S m ≤ lmd⁻¹ ^ m • S 0 +
        ((κ * ε₂ / lmd) * ((1 - lmd⁻¹ ^ m) / (1 - lmd⁻¹))) • (1 : Matrix ι ι ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsmul : lmd⁻¹ • S m ≤
          lmd⁻¹ • (lmd⁻¹ ^ m • S 0 +
            ((κ * ε₂ / lmd) * ((1 - lmd⁻¹ ^ m) / (1 - lmd⁻¹))) • (1 : Matrix ι ι ℝ)) := by
        rw [Matrix.le_iff] at ih ⊢
        simpa [smul_sub] using ih.smul hinv_pos.le
      have h1 := (hS_rec m).trans (add_le_add_left hsmul _)
      rw [smul_add, smul_smul, ← pow_succ', smul_smul, add_assoc] at h1
      have hcoeff :
          lmd⁻¹ * ((κ * ε₂ / lmd) * ((1 - lmd⁻¹ ^ m) / (1 - lmd⁻¹))) + κ * ε₂ / lmd =
            (κ * ε₂ / lmd) * ((1 - lmd⁻¹ ^ (m + 1)) / (1 - lmd⁻¹)) := by
        have hne : 1 - lmd⁻¹ ≠ 0 := (sub_pos.mpr hinv_lt).ne'
        field_simp [hlmd_pos.ne', hne]
        simp only [one_div]
        rw [pow_succ']
        have hmul1 : lmd * ε₂ * (lmd⁻¹ * lmd⁻¹ ^ m) = ε₂ * lmd⁻¹ ^ m := by
          calc lmd * ε₂ * (lmd⁻¹ * lmd⁻¹ ^ m)
              = (lmd * lmd⁻¹) * ε₂ * lmd⁻¹ ^ m := by ring
            _ = 1 * ε₂ * lmd⁻¹ ^ m := by rw [mul_inv_cancel₀ hlmd_pos.ne']
            _ = ε₂ * lmd⁻¹ ^ m := by ring
        rw [mul_sub, mul_one, hmul1]
        ring
      rwa [← add_smul, hcoeff] at h1
  have hS0_le :
      S 0 ≤ (lmd ^ (ΔT - 1) * ((1 - lmd⁻¹ ^ ΔT) / (1 - lmd⁻¹))) •
        (gainMatrixHist lmd κ η φ F₀ (ΔT - 1))⁻¹ := by
    dsimp [S]
    have hterm : ∀ j ∈ Finset.range ΔT,
        (gainMatrixHist lmd κ η φ F₀ (0 + j))⁻¹ ≤
          lmd ^ (ΔT - 1 - j) • (gainMatrixHist lmd κ η φ F₀ (ΔT - 1))⁻¹ := by
      intro j hj
      have hj_lt : j < ΔT := Finset.mem_range.mp hj
      have hmon := inv_gainMatrixHist_le_pow_smul_inv_add hlmd_pos hκ.le hκη φ hF₀ j
        (ΔT - 1 - j)
      have hidx : j + (ΔT - 1 - j) = ΔT - 1 := by omega
      rw [Nat.zero_add]
      rwa [hidx] at hmon
    have hsum : (∑ j ∈ Finset.range ΔT, (gainMatrixHist lmd κ η φ F₀ (0 + j))⁻¹) ≤
        (∑ j ∈ Finset.range ΔT, lmd ^ (ΔT - 1 - j)) •
          (gainMatrixHist lmd κ η φ F₀ (ΔT - 1))⁻¹ := by
      rw [Finset.sum_smul]
      exact Finset.sum_le_sum hterm
    have hpow_split : (∑ j ∈ Finset.range ΔT, lmd ^ (ΔT - 1 - j)) =
        lmd ^ (ΔT - 1) * ∑ j ∈ Finset.range ΔT, lmd⁻¹ ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < ΔT := Finset.mem_range.mp hj
      have hsub : ΔT - 1 = (ΔT - 1 - j) + j := by omega
      calc lmd ^ (ΔT - 1 - j)
          = lmd ^ ((ΔT - 1 - j) + j) * lmd⁻¹ ^ j := by
            rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hlmd_pos.ne', one_pow, mul_one]
        _ = lmd ^ (ΔT - 1) * lmd⁻¹ ^ j := by rw [← hsub]
    rwa [hpow_split, hgeom_eq] at hsum
  have hSk_lower :
      ((1 - lmd⁻¹ ^ ΔT) / (1 - lmd⁻¹)) • (gainMatrixHist lmd κ η φ F₀ k)⁻¹ ≤ S k := by
    dsimp [S]
    have hterm : ∀ j ∈ Finset.range ΔT,
        lmd⁻¹ ^ j • (gainMatrixHist lmd κ η φ F₀ k)⁻¹ ≤
          (gainMatrixHist lmd κ η φ F₀ (k + j))⁻¹ := by
      intro j _
      have hmon := inv_gainMatrixHist_le_pow_smul_inv_add hlmd_pos hκ.le hκη φ hF₀ k j
      have hsmul : lmd⁻¹ ^ j • (gainMatrixHist lmd κ η φ F₀ k)⁻¹ ≤
          lmd⁻¹ ^ j • (lmd ^ j • (gainMatrixHist lmd κ η φ F₀ (k + j))⁻¹) := by
        rw [Matrix.le_iff] at hmon ⊢
        simpa [smul_sub] using hmon.smul (pow_nonneg hinv_pos.le _)
      rwa [smul_smul, ← mul_pow, inv_mul_cancel₀ hlmd_pos.ne', one_pow, one_smul] at hsmul
    rw [← hgeom_eq, Finset.sum_smul]
    exact Finset.sum_le_sum hterm
  have hscale : 0 < (1 - lmd⁻¹) / (1 - lmd⁻¹ ^ ΔT) :=
    div_pos (sub_pos.mpr hinv_lt) hgeom_den
  have hSk_upper :
      S k ≤ ((1 - lmd⁻¹ ^ ΔT) / (1 - lmd⁻¹)) •
        ((gainMatrixHist lmd κ η φ F₀ (ΔT - 1))⁻¹ +
          (κ * ε₂ / (lmd * (1 - lmd⁻¹ ^ ΔT))) • (1 : Matrix ι ι ℝ)) := by
    have h1 := hS_iter k
    have hpow_k : lmd⁻¹ ^ k * lmd ^ (ΔT - 1) ≤ 1 := by
      have hk_le : lmd⁻¹ ^ k ≤ lmd⁻¹ ^ ΔT :=
        pow_le_pow_of_le_one hinv_pos.le hinv_lt.le hk
      have hΔ_le : lmd ^ (ΔT - 1) ≤ lmd ^ ΔT :=
        pow_le_pow_right₀ hlmd.le (by omega)
      calc lmd⁻¹ ^ k * lmd ^ (ΔT - 1)
          ≤ lmd⁻¹ ^ ΔT * lmd ^ ΔT :=
            mul_le_mul hk_le hΔ_le (pow_nonneg hlmd_pos.le _) (pow_nonneg hinv_pos.le _)
        _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hlmd_pos.ne', one_pow]
    have hS0_nonneg : (0 : Matrix ι ι ℝ) ≤ S 0 := by
      rw [Matrix.le_iff, sub_zero]
      exact Matrix.posSemidef_sum _ fun j _ ↦
        (gainMatrixHist_posDef hlmd_pos hκ.le hκη φ hF₀ (0 + j)).inv.posSemidef
    have hfirst : lmd⁻¹ ^ k • S 0 ≤
        ((1 - lmd⁻¹ ^ ΔT) / (1 - lmd⁻¹)) • (gainMatrixHist lmd κ η φ F₀ (ΔT - 1))⁻¹ := by
      have ha : lmd⁻¹ ^ k • S 0 ≤
          (lmd⁻¹ ^ k * (lmd ^ (ΔT - 1) * ((1 - lmd⁻¹ ^ ΔT) / (1 - lmd⁻¹)))) •
            (gainMatrixHist lmd κ η φ F₀ (ΔT - 1))⁻¹ := by
        have hS0' := Matrix.le_iff.mp hS0_le
        rw [Matrix.le_iff]
        simpa [smul_sub, smul_smul] using hS0'.smul (pow_nonneg hinv_pos.le k)
      have hb :
          (lmd⁻¹ ^ k * (lmd ^ (ΔT - 1) * ((1 - lmd⁻¹ ^ ΔT) / (1 - lmd⁻¹)))) •
              (gainMatrixHist lmd κ η φ F₀ (ΔT - 1))⁻¹ ≤
            ((1 - lmd⁻¹ ^ ΔT) / (1 - lmd⁻¹)) • (gainMatrixHist lmd κ η φ F₀ (ΔT - 1))⁻¹ := by
        rw [Matrix.le_iff, ← sub_smul, ← mul_assoc]
        have hgeom_nn : 0 ≤ (1 - lmd⁻¹ ^ ΔT) / (1 - lmd⁻¹) :=
          div_nonneg hgeom_den.le (sub_pos.mpr hinv_lt).le
        have hcoeff_le :
            lmd⁻¹ ^ k * lmd ^ (ΔT - 1) * ((1 - lmd⁻¹ ^ ΔT) / (1 - lmd⁻¹)) ≤
              (1 - lmd⁻¹ ^ ΔT) / (1 - lmd⁻¹) :=
          mul_le_of_le_one_left hgeom_nn hpow_k
        exact (gainMatrixHist_posDef hlmd_pos hκ.le hκη φ hF₀ (ΔT - 1)).inv.posSemidef.smul
          (sub_nonneg.mpr hcoeff_le)
      exact ha.trans hb
    have h1_sub_k : 1 - lmd⁻¹ ^ k ≤ 1 := by
      have hp : 0 ≤ lmd⁻¹ ^ k := pow_nonneg hinv_pos.le k
      linarith
    have hsecond_coeff :
        (κ * ε₂ / lmd) * ((1 - lmd⁻¹ ^ k) / (1 - lmd⁻¹)) ≤
          ((1 - lmd⁻¹ ^ ΔT) / (1 - lmd⁻¹)) * (κ * ε₂ / (lmd * (1 - lmd⁻¹ ^ ΔT))) := by
      have hne1 : 1 - lmd⁻¹ ≠ 0 := (sub_pos.mpr hinv_lt).ne'
      have hne2 : 1 - lmd⁻¹ ^ ΔT ≠ 0 := hgeom_den.ne'
      have hmul : (κ * ε₂ / lmd) * ((1 - lmd⁻¹ ^ k) / (1 - lmd⁻¹)) ≤
          (κ * ε₂ / lmd) * (1 / (1 - lmd⁻¹)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right h1_sub_k (sub_nonneg.mpr hinv_lt.le))
          (div_nonneg (mul_nonneg hκ.le hpe.2.2.1.le) hlmd_pos.le)
      have hid : (κ * ε₂ / lmd) * (1 / (1 - lmd⁻¹)) =
          ((1 - lmd⁻¹ ^ ΔT) / (1 - lmd⁻¹)) * (κ * ε₂ / (lmd * (1 - lmd⁻¹ ^ ΔT))) := by
        field_simp [hlmd_pos.ne', hne1, hne2]
        simp only [one_div]
        rw [mul_div_cancel_right₀ _ hne2]
      linarith
    have hsecond :
        ((κ * ε₂ / lmd) * ((1 - lmd⁻¹ ^ k) / (1 - lmd⁻¹))) • (1 : Matrix ι ι ℝ) ≤
          (((1 - lmd⁻¹ ^ ΔT) / (1 - lmd⁻¹)) * (κ * ε₂ / (lmd * (1 - lmd⁻¹ ^ ΔT)))) •
            (1 : Matrix ι ι ℝ) := by
      rw [Matrix.le_iff, ← sub_smul]
      exact (Matrix.PosSemidef.one (n := ι) (R := ℝ)).smul (sub_nonneg.mpr hsecond_coeff)
    rw [smul_add, smul_smul]
    exact h1.trans (add_le_add hfirst hsecond)
  have hcomb := hSk_lower.trans hSk_upper
  rw [Matrix.le_iff] at hcomb ⊢
  have hscaled := hcomb.smul hscale.le
  have hcancel :
      ((1 - lmd⁻¹) / (1 - lmd⁻¹ ^ ΔT)) * ((1 - lmd⁻¹ ^ ΔT) / (1 - lmd⁻¹)) = 1 := by
    have hne1 : 1 - lmd⁻¹ ≠ 0 := (sub_pos.mpr hinv_lt).ne'
    have hne2 : 1 - lmd⁻¹ ^ ΔT ≠ 0 := hgeom_den.ne'
    field_simp [hne1, hne2]
    simp only [one_div]
    exact div_self hne2
  simpa only [smul_sub, smul_add, smul_smul, ← mul_assoc, hcancel, one_mul, one_smul] using hscaled

/-- **Lemma 4.2**: under persistent excitation with `λ > 1`, `0 < κ ≤ η`, and
`(gainMatrixHist lmd κ η φ F₀ (ΔT - 1))⁻¹ ≤ M₀ • I` (`0 < M₀`), the gain matrix trajectory
satisfies `fMin lmd κ ε₂ M₀ ΔT • I ≤ gainMatrixHist lmd κ η φ F₀ k` for all `k ≥ 0`. -/
theorem fMin_le_gainMatrixHist {lmd κ η ε₁ ε₂ M₀ : ℝ} {ΔT : ℕ}
    (hlmd : 1 < lmd) (hκ : 0 < κ) (hκη : κ ≤ η) (hM₀ : 0 < M₀)
    {φ : ℕ → EuclideanSpace ℝ ι} (hpe : IsPersistentlyExciting φ ΔT ε₁ ε₂)
    {F₀ : Matrix ι ι ℝ} (hF₀ : F₀.PosDef)
    (hM₀_bound : (gainMatrixHist lmd κ η φ F₀ (ΔT - 1))⁻¹ ≤ M₀ • (1 : Matrix ι ι ℝ)) (k : ℕ) :
    fMin lmd κ ε₂ M₀ ΔT • (1 : Matrix ι ι ℝ) ≤ gainMatrixHist lmd κ η φ F₀ k := by
  have hlmd_pos : 0 < lmd := zero_lt_one.trans hlmd
  have hFminInv_pos : 0 < fMinInv lmd κ ε₂ M₀ ΔT :=
    fMinInv_pos hlmd hκ hpe.2.2.1 hM₀ hpe.1
  have hFmin_pos : 0 < fMin lmd κ ε₂ M₀ ΔT := inv_pos.mpr hFminInv_pos
  have hHk_pos : (gainMatrixHist lmd κ η φ F₀ k).PosDef :=
    gainMatrixHist_posDef hlmd_pos hκ.le hκη φ hF₀ k
  rw [smul_one_le_posDef_iff_inv_le hHk_pos hFmin_pos, fMin_def, inv_inv]
  have hpow_ge : 1 ≤ lmd ^ (ΔT - 1) := one_le_pow₀ hlmd.le
  have hinv_lt : lmd⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlmd
  have hpow_lt : lmd⁻¹ ^ ΔT < 1 := pow_lt_one₀ (inv_pos.mpr hlmd_pos).le hinv_lt hpe.1.ne'
  have htail_nn : 0 ≤ κ * ε₂ / (lmd * (1 - lmd⁻¹ ^ ΔT)) :=
    div_nonneg (mul_nonneg hκ.le hpe.2.2.1.le) (mul_pos hlmd_pos (sub_pos.mpr hpow_lt)).le
  have hM₀_le_pow : M₀ ≤ lmd ^ (ΔT - 1) * M₀ := le_mul_of_one_le_left hM₀.le hpow_ge
  by_cases hk : ΔT ≤ k
  · have hmat := inv_gainMatrixHist_le_of_ge_window hlmd hκ hκη hpe hF₀ hk
    have h1 : (gainMatrixHist lmd κ η φ F₀ (ΔT - 1))⁻¹ ≤
        (lmd ^ (ΔT - 1) * M₀) • (1 : Matrix ι ι ℝ) := by
      have hscale : M₀ • (1 : Matrix ι ι ℝ) ≤ (lmd ^ (ΔT - 1) * M₀) • (1 : Matrix ι ι ℝ) := by
        rw [Matrix.le_iff, ← sub_smul]
        exact (Matrix.PosSemidef.one (n := ι) (R := ℝ)).smul (sub_nonneg.mpr hM₀_le_pow)
      exact hM₀_bound.trans hscale
    rw [fMinInv_def, add_smul]
    exact hmat.trans (add_le_add_left h1 _)
  · have hk_lt : k < ΔT := Nat.not_le.mp hk
    have hmon := inv_gainMatrixHist_le_pow_smul_inv_add hlmd_pos hκ.le hκη φ hF₀ k
      (ΔT - 1 - k)
    have hidx : k + (ΔT - 1 - k) = ΔT - 1 := by omega
    rw [hidx] at hmon
    have hpow_le : lmd ^ (ΔT - 1 - k) ≤ lmd ^ (ΔT - 1) :=
      pow_le_pow_right₀ hlmd.le (by omega)
    have h1 : lmd ^ (ΔT - 1 - k) • (gainMatrixHist lmd κ η φ F₀ (ΔT - 1))⁻¹ ≤
        (lmd ^ (ΔT - 1) * M₀) • (1 : Matrix ι ι ℝ) := by
      have ha : lmd ^ (ΔT - 1 - k) • (gainMatrixHist lmd κ η φ F₀ (ΔT - 1))⁻¹ ≤
          lmd ^ (ΔT - 1 - k) • (M₀ • (1 : Matrix ι ι ℝ)) := by
        rw [Matrix.le_iff] at hM₀_bound ⊢
        simpa [smul_sub] using hM₀_bound.smul (pow_nonneg hlmd_pos.le _)
      have hb : lmd ^ (ΔT - 1 - k) • (M₀ • (1 : Matrix ι ι ℝ)) ≤
          (lmd ^ (ΔT - 1) * M₀) • (1 : Matrix ι ι ℝ) := by
        rw [smul_smul, Matrix.le_iff, ← sub_smul]
        exact (Matrix.PosSemidef.one (n := ι) (R := ℝ)).smul
          (sub_nonneg.mpr (mul_le_mul_of_nonneg_right hpow_le hM₀.le))
      exact ha.trans hb
    have h2 : (lmd ^ (ΔT - 1) * M₀) • (1 : Matrix ι ι ℝ) ≤
        fMinInv lmd κ ε₂ M₀ ΔT • (1 : Matrix ι ι ℝ) := by
      rw [fMinInv_def, add_smul, Matrix.le_iff, add_sub_cancel_left]
      exact (Matrix.PosSemidef.one (n := ι) (R := ℝ)).smul htail_nn
    exact (hmon.trans h1).trans h2

end GainLowerBound

end Papers.arxiv_2303_10250
