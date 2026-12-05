module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viveck R. Cadambe, Ateet Devulapalli,
   Haewon Jeong, Flavio P. Calmon, "Differentially Private Secure Multiplication: Hiding
   Information in the Rubble of Noise", arXiv:2309.16105 (v1), https://arxiv.org/abs/2309.16105.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16105.Defs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.Probability.Distributions.Laplace.Basic
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Signal-to-Noise Ratios, Linear MMSE Estimation, and Single-Node DP Variance Bounds

Formalization of `C.accNoiseCov η` positive semidefiniteness, Lemma 2.1 (`lem:theSNRlemma`),
Lemma 2.2 (`lem:LMSE_SNR`), and the `optimalDPVar` lower, upper, and strict-gap perturbation
bounds (`arXiv:2309.16105v1`, Section 2, Appendix B, and `achievable.tex:app:DP`).

## Source correspondence

* `model.tex`: `lem:theSNRlemma`, `lem:LMSE_SNR`, `optimalDPVar`.
* `appendix1.tex`: Section B (`app:SNRlemmaproof`, L37-90).
* `achievable.tex`: `exists_singleNodeDP_lt_var` (`app:DP`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2309_16105

/-! ### 1. Positive Semidefiniteness of Accuracy Covariances -/

section AccNoisePSD

variable {N : ℕ}

/-- For `η ≥ 0` and finite-second-moment noise, `C.accNoiseCov η` is positive semidefinite. -/
theorem CodingScheme.posSemidef_accNoiseCov {C : CodingScheme N}
    (hSm : C.HasFiniteSecondMoment) {η : ℝ} (hη : 0 ≤ η) :
    (C.accNoiseCov η).PosSemidef := by
  have heq : C.accNoiseCov η = (η • Matrix.vecMulVec C.a C.a) ⊙ C.noiseCovS +
      (η • Matrix.vecMulVec C.b C.b) ⊙ C.noiseCovR + C.noiseCovR ⊙ C.noiseCovS := by
    ext i j; simp [Matrix.vecMulVec_apply]; ring
  rw [heq]
  exact (((Matrix.posSemidef_vecMulVec_self_star C.a).smul hη).hadamard
      (C.posSemidef_noiseCovS hSm)).add
    (((Matrix.posSemidef_vecMulVec_self_star C.b).smul hη).hadamard
      (C.posSemidef_noiseCovR hSm)) |>.add
    ((C.posSemidef_noiseCovR hSm).hadamard (C.posSemidef_noiseCovS hSm))

/-- For `η ≥ 0` and finite-second-moment noise, `C.accFullCov η` is positive semidefinite. -/
theorem CodingScheme.posSemidef_accFullCov {C : CodingScheme N}
    (hSm : C.HasFiniteSecondMoment) {η : ℝ} (hη : 0 ≤ η) :
    (C.accFullCov η).PosSemidef := by
  have heq : C.accFullCov η =
      η ^ 2 • Matrix.vecMulVec (fun i ↦ C.a i * C.b i) (fun i ↦ C.a i * C.b i) +
        C.accNoiseCov η := by ext i j; simp [Matrix.vecMulVec_apply]
  rw [heq]
  exact ((Matrix.posSemidef_vecMulVec_self_star _).smul (sq_nonneg η)).add
    (C.posSemidef_accNoiseCov hSm hη)

end AccNoisePSD

/-! ### 2. Linear MMSE Estimation and Extended-Real SNR (Lemma 2.1) -/

/-- Adding a nonnegative rank-one symmetric term `γSq • vecMulVec ν ν` preserves positive
definiteness. -/
lemma posDef_add_smul_vecMulVec {ι : Type*} [Finite ι] {K₂ : Matrix ι ι ℝ} (hK₂ : K₂.PosDef)
    (ν : ι → ℝ) {γSq : ℝ} (hγ : 0 ≤ γSq) : (K₂ + γSq • Matrix.vecMulVec ν ν).PosDef := by
  have heq : γSq • Matrix.vecMulVec ν ν =
      Matrix.vecMulVec (Real.sqrt γSq • ν) (star (Real.sqrt γSq • ν)) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, star_trivial, Pi.smul_apply]
    rw [show Real.sqrt γSq * ν i * (Real.sqrt γSq * ν j) =
      (Real.sqrt γSq * Real.sqrt γSq) * (ν i * ν j) by ring, Real.mul_self_sqrt hγ]
  rw [heq]; exact hK₂.add_vecMulVec_self_star (Real.sqrt γSq • ν)

section SNRLemmaAlgebra

variable {ι : Type*} [Fintype ι]

/-- Matrix determinant lemma for the rank-one SNR ratio when `K₂` is positive definite. -/
theorem snr_posDef_eq [DecidableEq ι] {K₂ : Matrix ι ι ℝ} (hK₂ : K₂.PosDef) (ν : ι → ℝ)
    {γSq : ℝ} :
    (K₂ + γSq • Matrix.vecMulVec ν ν).det / K₂.det - 1 = γSq * (ν ⬝ᵥ (K₂⁻¹ *ᵥ ν)) := by
  have hsmul : γSq • Matrix.vecMulVec ν ν = Matrix.vecMulVec (γSq • ν) ν := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_assoc]
  rw [hsmul, Matrix.det_add_vecMulVec hK₂.isUnit (γSq • ν) ν, Matrix.mulVec_smul,
    dotProduct_smul, smul_eq_mul, mul_div_cancel_left₀ _ hK₂.det_pos.ne']
  ring

/-- Nonnegativity of the determinant-ratio SNR when `K₂` is positive definite and `0 ≤ γSq`. -/
private lemma snr_posDef_nonneg [DecidableEq ι] {K₂ : Matrix ι ι ℝ} (hK₂ : K₂.PosDef) (ν : ι → ℝ)
    {γSq : ℝ} (hγ : 0 ≤ γSq) : 0 ≤ (K₂ + γSq • Matrix.vecMulVec ν ν).det / K₂.det - 1 := by
  rw [snr_posDef_eq hK₂ ν]; exact mul_nonneg hγ (hK₂.inv.posSemidef.dotProduct_mulVec_nonneg ν)

private lemma vecMulVec_mulVec_self (ν w : ι → ℝ) :
    Matrix.vecMulVec ν ν *ᵥ w = (ν ⬝ᵥ w) • ν := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma rankOne_mulVec_wStar [DecidableEq ι] (ν : ι → ℝ) {K₂ : Matrix ι ι ℝ}
    (hK₂ : K₂.PosDef) {γSq : ℝ} (hγ : 0 ≤ γSq) :
    (K₂ + γSq • Matrix.vecMulVec ν ν) *ᵥ
      ((K₂ + γSq • Matrix.vecMulVec ν ν)⁻¹ *ᵥ (γSq • ν)) = γSq • ν := by
  have hK₁ := posDef_add_smul_vecMulVec hK₂ ν hγ
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ hK₁.det_pos.ne'),
    Matrix.one_mulVec]

private lemma wStar_dotProduct_one_sub [DecidableEq ι] (ν : ι → ℝ) {K₂ : Matrix ι ι ℝ}
    (hK₂ : K₂.PosDef) {γSq : ℝ} (hγ : 0 ≤ γSq) :
    let K₁ := K₂ + γSq • Matrix.vecMulVec ν ν
    let wStar := K₁⁻¹ *ᵥ (γSq • ν)
    1 - wStar ⬝ᵥ ν = (1 + γSq * (ν ⬝ᵥ (K₂⁻¹ *ᵥ ν)))⁻¹ := by
  intro K₁ wStar
  set r := γSq * (ν ⬝ᵥ (K₂⁻¹ *ᵥ ν))
  have hK₂w : K₂ *ᵥ wStar = (γSq * (1 - ν ⬝ᵥ wStar)) • ν := by
    have hexp : K₂ *ᵥ wStar + (γSq * (ν ⬝ᵥ wStar)) • ν = γSq • ν := by
      have h := rankOne_mulVec_wStar ν hK₂ hγ; dsimp only [K₁, wStar] at h ⊢
      rwa [Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_self, smul_smul] at h
    ext i; have hi := congrFun hexp i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
  have hw_eq : wStar = (γSq * (1 - ν ⬝ᵥ wStar)) • (K₂⁻¹ *ᵥ ν) := by
    calc wStar = (K₂⁻¹ * K₂) *ᵥ wStar := by
          rw [Matrix.nonsing_inv_mul K₂ (IsUnit.mk0 _ hK₂.det_pos.ne'), Matrix.one_mulVec]
      _ = K₂⁻¹ *ᵥ (K₂ *ᵥ wStar) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (γSq * (1 - ν ⬝ᵥ wStar)) • (K₂⁻¹ *ᵥ ν) := by rw [hK₂w, Matrix.mulVec_smul]
  have hdot : ν ⬝ᵥ wStar = r * (1 - ν ⬝ᵥ wStar) := by
    conv_lhs => rw [hw_eq]
    rw [dotProduct_smul, smul_eq_mul]; dsimp only [r]; ring
  have hmul : (1 - ν ⬝ᵥ wStar) * (1 + r) = 1 := by
    calc (1 - ν ⬝ᵥ wStar) * (1 + r) = (1 - ν ⬝ᵥ wStar) + r * (1 - ν ⬝ᵥ wStar) := by ring
      _ = 1 := by linarith [hdot]
  rw [dotProduct_comm]; exact eq_inv_of_mul_eq_one_left hmul

private lemma quad_at_wStar [DecidableEq ι] (ν : ι → ℝ) {K₂ : Matrix ι ι ℝ} (hK₂ : K₂.PosDef)
    {γSq : ℝ} (hγ : 0 ≤ γSq) (γ'Sq : ℝ) :
    let K₁ := K₂ + γSq • Matrix.vecMulVec ν ν
    let wStar := K₁⁻¹ *ᵥ (γSq • ν)
    let r := K₁.det / K₂.det - 1
    (wStar ⬝ᵥ ν - 1) ^ 2 * γ'Sq + wStar ⬝ᵥ (K₂ *ᵥ wStar) =
      γSq / (1 + r) - (1 + r)⁻¹ ^ 2 * (γSq - γ'Sq) := by
  intro K₁ wStar r
  have h1t := wStar_dotProduct_one_sub ν hK₂ hγ
  rw [← snr_posDef_eq hK₂ ν] at h1t
  have hr : 0 ≤ r := snr_posDef_nonneg hK₂ ν hγ
  have hr1 : 1 + r ≠ 0 := by linarith
  have hK₂w : wStar ⬝ᵥ (K₂ *ᵥ wStar) = γSq * (wStar ⬝ᵥ ν) - γSq * (wStar ⬝ᵥ ν) ^ 2 := by
    have hK₁dot : wStar ⬝ᵥ (K₁ *ᵥ wStar) = wStar ⬝ᵥ (γSq • ν) :=
      congrArg (wStar ⬝ᵥ ·) (rankOne_mulVec_wStar ν hK₂ hγ)
    have hexp : wStar ⬝ᵥ (K₁ *ᵥ wStar) = wStar ⬝ᵥ (K₂ *ᵥ wStar) + γSq * (wStar ⬝ᵥ ν) ^ 2 := by
      dsimp only [K₁]
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
        vecMulVec_mulVec_self, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm ν wStar]
      ring
    rw [dotProduct_smul, smul_eq_mul] at hK₁dot; linarith
  have ht : wStar ⬝ᵥ ν = 1 - (1 + r)⁻¹ := by linarith
  have hsq : (wStar ⬝ᵥ ν - 1) ^ 2 = (1 + r)⁻¹ ^ 2 := by
    rw [show wStar ⬝ᵥ ν - 1 = -(1 - wStar ⬝ᵥ ν) by ring, neg_sq, h1t]
  rw [hsq, hK₂w, ht]; field_simp [hr1]; ring

/-- Value of the quadratic objective at the optimal linear weight `wStar = K₁⁻¹ *ᵥ (γSq • ν)`. -/
theorem mmseQuad_attained_of_posDef [DecidableEq ι] (ν : ι → ℝ) {K₂ : Matrix ι ι ℝ}
    (hK₂ : K₂.PosDef) {γSq : ℝ} (hγ : 0 ≤ γSq) :
    let K₁ := K₂ + γSq • Matrix.vecMulVec ν ν
    let wStar := K₁⁻¹ *ᵥ (γSq • ν)
    (wStar ⬝ᵥ ν - 1) ^ 2 * γSq + wStar ⬝ᵥ (K₂ *ᵥ wStar) = γSq / (1 + (K₁.det / K₂.det - 1)) := by
  intro K₁ wStar; have h := quad_at_wStar ν hK₂ hγ γSq; dsimp only at h
  simpa only [sub_self, mul_zero, sub_zero] using h

/-- Upper bound at `wStar` when the signal variance `γ'Sq ≤ γSq` (used for `X'` in Lemma 2.1). -/
theorem mmseQuad_attained_le [DecidableEq ι] (ν : ι → ℝ) {K₂ : Matrix ι ι ℝ} (hK₂ : K₂.PosDef)
    {γSq γ'Sq : ℝ} (hγ : 0 ≤ γSq) (hγ' : γ'Sq ≤ γSq) :
    let K₁ := K₂ + γSq • Matrix.vecMulVec ν ν
    let wStar := K₁⁻¹ *ᵥ (γSq • ν)
    (wStar ⬝ᵥ ν - 1) ^ 2 * γ'Sq + wStar ⬝ᵥ (K₂ *ᵥ wStar) ≤
      γSq / (1 + (K₁.det / K₂.det - 1)) := by
  intro K₁ wStar; rw [quad_at_wStar ν hK₂ hγ γ'Sq]
  linarith [mul_nonneg (sq_nonneg (1 + (K₁.det / K₂.det - 1))⁻¹) (sub_nonneg.mpr hγ')]

/-- Strict inequality at `wStar` when `γ'Sq < γSq` (used for the equality iff in Lemma 2.2). -/
theorem mmseQuad_attained_lt [DecidableEq ι] (ν : ι → ℝ) {K₂ : Matrix ι ι ℝ} (hK₂ : K₂.PosDef)
    {γSq γ'Sq : ℝ} (hγ : 0 ≤ γSq) (hγ' : γ'Sq < γSq) :
    let K₁ := K₂ + γSq • Matrix.vecMulVec ν ν
    let wStar := K₁⁻¹ *ᵥ (γSq • ν)
    (wStar ⬝ᵥ ν - 1) ^ 2 * γ'Sq + wStar ⬝ᵥ (K₂ *ᵥ wStar) <
      γSq / (1 + (K₁.det / K₂.det - 1)) := by
  intro K₁ wStar; rw [quad_at_wStar ν hK₂ hγ γ'Sq]
  have hr : 0 ≤ K₁.det / K₂.det - 1 := snr_posDef_nonneg hK₂ ν hγ
  have hpos : 0 < (1 + (K₁.det / K₂.det - 1))⁻¹ ^ 2 * (γSq - γ'Sq) :=
    mul_pos (sq_pos_of_pos (inv_pos.mpr (by linarith))) (sub_pos.mpr hγ')
  linarith

/-- For positive-definite `K₂` and `0 ≤ γSq`, `mmseQuad ν K₂ γSq = γSq / (1 + SNR)`. -/
theorem mmseQuad_eq_of_posDef [DecidableEq ι] (ν : ι → ℝ) {K₂ : Matrix ι ι ℝ} (hK₂ : K₂.PosDef)
    {γSq : ℝ} (hγ : 0 ≤ γSq) :
    let K₁ := K₂ + γSq • Matrix.vecMulVec ν ν
    mmseQuad ν K₂ γSq = γSq / (1 + (K₁.det / K₂.det - 1)) := by
  intro K₁; set wStar := K₁⁻¹ *ᵥ (γSq • ν)
  have hK₁ := posDef_add_smul_vecMulVec hK₂ ν hγ
  have hK₁w : K₁ *ᵥ wStar = γSq • ν := rankOne_mulVec_wStar ν hK₂ hγ
  have hatt := mmseQuad_attained_of_posDef ν hK₂ hγ
  have hlower (w : ι → ℝ) : (wStar ⬝ᵥ ν - 1) ^ 2 * γSq + wStar ⬝ᵥ (K₂ *ᵥ wStar) ≤
      (w ⬝ᵥ ν - 1) ^ 2 * γSq + w ⬝ᵥ (K₂ *ᵥ w) := by
    have hid (u : ι → ℝ) : (u ⬝ᵥ ν - 1) ^ 2 * γSq + u ⬝ᵥ (K₂ *ᵥ u) =
        γSq - 2 * (u ⬝ᵥ (K₁ *ᵥ wStar)) + u ⬝ᵥ (K₁ *ᵥ u) := by
      rw [hK₁w, dotProduct_smul, smul_eq_mul]; dsimp only [K₁]
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
        vecMulVec_mulVec_self, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm ν u]
      ring
    have hK₁T : K₁ᵀ = K₁ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hK₁.isHermitian.eq
    have hsym : w ⬝ᵥ (K₁ *ᵥ wStar) = wStar ⬝ᵥ (K₁ *ᵥ w) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK₁T, dotProduct_comm]
    have hcomp : ((w ⬝ᵥ ν - 1) ^ 2 * γSq + w ⬝ᵥ (K₂ *ᵥ w)) -
        ((wStar ⬝ᵥ ν - 1) ^ 2 * γSq + wStar ⬝ᵥ (K₂ *ᵥ wStar)) =
        (w - wStar) ⬝ᵥ (K₁ *ᵥ (w - wStar)) := by
      rw [hid w, hid wStar, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hsym]
      ring
    have hnn : 0 ≤ (w - wStar) ⬝ᵥ (K₁ *ᵥ (w - wStar)) := by
      simpa using hK₁.posSemidef.dotProduct_mulVec_nonneg (w - wStar)
    linarith
  apply le_antisymm
  · rw [← hatt]; exact mmseQuad_le ν hγ hK₂.posSemidef wStar
  · rw [mmseQuad_def, ← hatt]; exact le_csInf ⟨_, ⟨wStar, rfl⟩⟩ fun v ⟨w, hw⟩ ↦ hw ▸ hlower w

/-- Reciprocal of `1 + snrENNReal` equals `ENNReal.ofReal (mmseQuad / γSq)` for general PSD `K₂`. -/
theorem one_add_snrENNReal_inv (ν : ι → ℝ) {K₂ : Matrix ι ι ℝ} {γSq : ℝ}
    (hγ : 0 < γSq) (hK₂ : K₂.PosSemidef) :
    (1 + snrENNReal ν K₂ γSq)⁻¹ = ENNReal.ofReal (mmseQuad ν K₂ γSq / γSq) := by
  rw [one_add_snrENNReal ν hγ hK₂, onePlusSnrENNReal_def,
    ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inr (ENNReal.ofReal_pos.mpr hγ).ne'),
    ENNReal.ofReal_div_of_pos hγ]

/-- Variational recovery identity `γSq / (1 + snrENNReal) = ENNReal.ofReal (mmseQuad)` for PSD
`K₂`. -/
theorem div_one_add_snrENNReal (ν : ι → ℝ) {K₂ : Matrix ι ι ℝ} {γSq : ℝ}
    (hγ : 0 < γSq) (hK₂ : K₂.PosSemidef) :
    ENNReal.ofReal γSq / (1 + snrENNReal ν K₂ γSq) = ENNReal.ofReal (mmseQuad ν K₂ γSq) := by
  rw [div_eq_mul_inv, one_add_snrENNReal_inv ν hγ hK₂,
    ← ENNReal.ofReal_mul hγ.le, mul_div_cancel₀ _ hγ.ne']

/-- When `K₂` is positive definite and `0 < γSq`, `onePlusSnrENNReal` equals the determinant
ratio. -/
theorem onePlusSnrENNReal_eq_ofReal_det_div [DecidableEq ι] (ν : ι → ℝ) {K₂ : Matrix ι ι ℝ}
    (hK₂ : K₂.PosDef) {γSq : ℝ} (hγ : 0 < γSq) :
    onePlusSnrENNReal ν K₂ γSq =
      ENNReal.ofReal ((K₂ + γSq • Matrix.vecMulVec ν ν).det / K₂.det) := by
  set K₁ := K₂ + γSq • Matrix.vecMulVec ν ν
  have hr : 0 ≤ K₁.det / K₂.det - 1 := snr_posDef_nonneg hK₂ ν hγ.le
  have hden_pos : 0 < γSq / (1 + (K₁.det / K₂.det - 1)) := div_pos hγ (by linarith)
  rw [onePlusSnrENNReal_def, mmseQuad_eq_of_posDef ν hK₂ hγ.le,
    ← ENNReal.ofReal_div_of_pos hden_pos]
  congr 1; field_simp [hγ.ne']; ring

/-- When `K₂` is positive definite and `0 < γSq`, `snrENNReal` equals `det K₁ / det K₂ - 1`. -/
theorem snrENNReal_eq_ofReal_det_div_sub_one [DecidableEq ι] (ν : ι → ℝ) {K₂ : Matrix ι ι ℝ}
    (hK₂ : K₂.PosDef) {γSq : ℝ} (hγ : 0 < γSq) :
    snrENNReal ν K₂ γSq =
      ENNReal.ofReal ((K₂ + γSq • Matrix.vecMulVec ν ν).det / K₂.det - 1) := by
  rw [snrENNReal_def, onePlusSnrENNReal_eq_ofReal_det_div ν hK₂ hγ, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ zero_le_one]

end SNRLemmaAlgebra

private lemma integral_add_sq_of_ortho {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Ω → ℝ} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) (hUV : ∫ ω, U ω * V ω ∂μ = 0) :
    ∫ ω, (U ω + V ω) ^ 2 ∂μ = ∫ ω, U ω ^ 2 ∂μ + ∫ ω, V ω ^ 2 ∂μ := by
  have h1 : Integrable (fun ω ↦ U ω ^ 2) μ := hU.integrable_sq
  have h2 : Integrable (fun ω ↦ 2 * (U ω * V ω)) μ := (hU.integrable_mul hV).const_mul 2
  calc ∫ ω, (U ω + V ω) ^ 2 ∂μ = ∫ ω, (U ω ^ 2 + 2 * (U ω * V ω) + V ω ^ 2) ∂μ :=
        integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
    _ = ∫ ω, U ω ^ 2 ∂μ + ∫ ω, 2 * (U ω * V ω) ∂μ + ∫ ω, V ω ^ 2 ∂μ := by
        rw [integral_add (f := fun ω ↦ U ω ^ 2 + 2 * (U ω * V ω)) (h1.add h2) hV.integrable_sq,
          integral_add (f := fun ω ↦ U ω ^ 2) (g := fun ω ↦ 2 * (U ω * V ω)) h1 h2]
    _ = ∫ ω, U ω ^ 2 ∂μ + ∫ ω, V ω ^ 2 ∂μ := by rw [integral_const_mul, hUV, mul_zero, add_zero]

private lemma integral_sum_mul_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*}
    [Fintype ι] (α : ι → ℝ) {f : ι → Ω → ℝ} (hf : ∀ i, MemLp (f i) 2 μ) :
    ∫ ω, (∑ i, α i * f i ω) ^ 2 ∂μ = ∑ i, ∑ j, α i * α j * ∫ ω, f i ω * f j ω ∂μ := by
  have hpt : ∀ ω, (∑ i, α i * f i ω) ^ 2 = ∑ i, ∑ j, (α i * α j) * (f i ω * f j ω) := fun ω ↦ by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [integral_congr_ae (ae_of_all _ hpt),
    integral_finsetSum Finset.univ (f := fun i ω ↦ ∑ j, (α i * α j) * (f i ω * f j ω))
      fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
        ((hf i).integrable_mul (hf j)).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ (f := fun j ω ↦ (α i * α j) * (f i ω * f j ω))
    fun j _ ↦ ((hf i).integrable_mul (hf j)).const_mul _]
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

section SNRLemmaProb

/-- Quadratic expansion of linear estimation error for uncorrelated signal and noise. -/
theorem integral_sq_linear_estimator_of_uncorr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} [Fintype ι] (ν : ι → ℝ) (K₂ : Matrix ι ι ℝ) (γSq : ℝ) {X : Ω → ℝ}
    {Z : ι → Ω → ℝ} (hX : MemLp X 2 P) (hZ : ∀ i, MemLp (Z i) 2 P)
    (huncorr : ∀ i, ∫ ω, X ω * Z i ω ∂P = 0) (hXsq : ∫ ω, X ω ^ 2 ∂P = γSq)
    (hK₂ : ∀ i j, K₂ i j = ∫ ω, Z i ω * Z j ω ∂P) (w : ι → ℝ) :
    ∫ ω, ((∑ i, w i * (ν i * X ω + Z i ω)) - X ω) ^ 2 ∂P =
      (w ⬝ᵥ ν - 1) ^ 2 * γSq + w ⬝ᵥ (K₂ *ᵥ w) := by
  let c : ℝ := w ⬝ᵥ ν - 1
  let L : Ω → ℝ := fun ω ↦ ∑ i, w i * Z i ω
  have hL : MemLp L 2 P := memLp_finsetSum Finset.univ fun i _ ↦ (hZ i).const_mul (w i)
  have hpt : ∀ ω, ((∑ i, w i * (ν i * X ω + Z i ω)) - X ω) ^ 2 = (c * X ω + L ω) ^ 2 :=
    fun ω ↦ by
      have h1 : ∑ i, w i * (ν i * X ω + Z i ω) = (∑ i, w i * ν i) * X ω + L ω := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1]; dsimp only [c, dotProduct]; ring
  have hcross : ∫ ω, (c * X ω) * L ω ∂P = 0 := by
    have hptL : ∀ ω, (c * X ω) * L ω = ∑ i, (c * w i) * (X ω * Z i ω) := fun ω ↦ by
      simp only [L, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hptL]
    rw [integral_finsetSum Finset.univ (f := fun i ω ↦ (c * w i) * (X ω * Z i ω))
      fun i _ ↦ (hX.integrable_mul (hZ i)).const_mul _]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, huncorr i, mul_zero]
  have hLsq : ∫ ω, L ω ^ 2 ∂P = w ⬝ᵥ (K₂ *ᵥ w) := by
    rw [show (fun ω ↦ L ω ^ 2) = fun ω ↦ (∑ i, w i * Z i ω) ^ 2 from rfl,
      integral_sum_mul_sq w hZ]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, hK₂]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  calc ∫ ω, ((∑ i, w i * (ν i * X ω + Z i ω)) - X ω) ^ 2 ∂P
      = ∫ ω, (c * X ω + L ω) ^ 2 ∂P := integral_congr_ae (ae_of_all _ hpt)
    _ = ∫ ω, (c * X ω) ^ 2 ∂P + ∫ ω, L ω ^ 2 ∂P :=
        integral_add_sq_of_ortho (hX.const_mul c) hL hcross
    _ = c ^ 2 * γSq + w ⬝ᵥ (K₂ *ᵥ w) := by simp only [mul_pow, integral_const_mul, hXsq, hLsq]

private lemma uncorr_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} {X : Ω → ℝ} {Z : ι → Ω → ℝ}
    (hIndep : IndepFun X (fun ω i ↦ Z i ω) P) (hX : MemLp X 2 P) (hZ : ∀ i, MemLp (Z i) 2 P)
    (hXzero : ∫ ω, X ω ∂P = 0) (i : ι) : ∫ ω, X ω * Z i ω ∂P = 0 := by
  have hcov : cov[X, Z i; P] = 0 :=
    (hIndep.comp measurable_id (measurable_pi_apply i)).covariance_eq_zero hX (hZ i)
  rwa [covariance_eq_sub hX (hZ i), hXzero, zero_mul, sub_zero] at hcov

/-- Quadratic expansion of linear estimation error when `X` is zero-mean and independent of `Z`. -/
theorem integral_sq_linear_estimator_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] (ν : ι → ℝ) (K₂ : Matrix ι ι ℝ)
    (γSq : ℝ) {X : Ω → ℝ} {Z : ι → Ω → ℝ} (hIndep : IndepFun X (fun ω i ↦ Z i ω) P)
    (hX : MemLp X 2 P) (hXzero : ∫ ω, X ω ∂P = 0) (hXsq : ∫ ω, X ω ^ 2 ∂P = γSq)
    (hZ : ∀ i, MemLp (Z i) 2 P) (hK₂ : ∀ i j, K₂ i j = ∫ ω, Z i ω * Z j ω ∂P) (w : ι → ℝ) :
    ∫ ω, ((∑ i, w i * (ν i * X ω + Z i ω)) - X ω) ^ 2 ∂P =
      (w ⬝ᵥ ν - 1) ^ 2 * γSq + w ⬝ᵥ (K₂ *ᵥ w) :=
  integral_sq_linear_estimator_of_uncorr ν K₂ γSq hX hZ
    (uncorr_of_indepFun hIndep hX hZ hXzero) hXsq hK₂ w

/-- **Lemma 2.1 (`lem:theSNRlemma`, `model.tex:101-122`, `appendix1.tex:37-90`)**. -/
theorem lem_theSNRlemma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : ι → ℝ) (K₂ : Matrix ι ι ℝ) (γSq : ℝ)
    {X : Ω → ℝ} {Z : ι → Ω → ℝ} (hIndep : IndepFun X (fun ω i ↦ Z i ω) P) (hX : MemLp X 2 P)
    (hXzero : ∫ ω, X ω ∂P = 0) (hXsq : ∫ ω, X ω ^ 2 ∂P = γSq) (hγ : 0 ≤ γSq)
    (hZ : ∀ i, MemLp (Z i) 2 P) (hK₂ : ∀ i j, K₂ i j = ∫ ω, Z i ω * Z j ω ∂P)
    (hK₂_pos : K₂.PosDef) :
    let K₁ := K₂ + γSq • Matrix.vecMulVec ν ν
    let snr := K₁.det / K₂.det - 1
    sInf { v : ℝ | ∃ w : ι → ℝ,
        v = ∫ ω, ((∑ i, w i * (ν i * X ω + Z i ω)) - X ω) ^ 2 ∂P } = γSq / (1 + snr) ∧
      ∃ wStar : ι → ℝ,
        (∫ ω, ((∑ i, wStar i * (ν i * X ω + Z i ω)) - X ω) ^ 2 ∂P = γSq / (1 + snr)) ∧
        ∀ X' : Ω → ℝ, MemLp X' 2 P → (∀ i, ∫ ω, X' ω * Z i ω ∂P = 0) →
          ∫ ω, X' ω ^ 2 ∂P ≤ γSq →
          ∫ ω, ((∑ i, wStar i * (ν i * X' ω + Z i ω)) - X' ω) ^ 2 ∂P ≤ γSq / (1 + snr) := by
  intro K₁ snr
  have hset : { v : ℝ | ∃ w : ι → ℝ,
      v = ∫ ω, ((∑ i, w i * (ν i * X ω + Z i ω)) - X ω) ^ 2 ∂P } =
      { v : ℝ | ∃ w : ι → ℝ, v = (w ⬝ᵥ ν - 1) ^ 2 * γSq + w ⬝ᵥ (K₂ *ᵥ w) } := by
    ext v; simp [integral_sq_linear_estimator_of_indep ν K₂ γSq hIndep hX hXzero hXsq hZ hK₂]
  refine ⟨?_, K₁⁻¹ *ᵥ (γSq • ν), ?_, ?_⟩
  · rw [hset, ← mmseQuad_def]; exact mmseQuad_eq_of_posDef ν hK₂_pos hγ
  · rw [integral_sq_linear_estimator_of_indep ν K₂ γSq hIndep hX hXzero hXsq hZ hK₂]
    exact mmseQuad_attained_of_posDef ν hK₂_pos hγ
  · intro X' hX' huncorr' hX'sq
    rw [integral_sq_linear_estimator_of_uncorr ν K₂ (∫ ω, X' ω ^ 2 ∂P) hX' hZ huncorr' rfl hK₂]
    exact mmseQuad_attained_le ν hK₂_pos hγ hX'sq

end SNRLemmaProb

/-! ### 3. LMSE Quadratic Decomposition and Accuracy SNR Bound (Lemma 2.2) -/

section LMSELemma

variable {N : ℕ}

private lemma integral_affine_sq_of_zero_mean {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hMem : MemLp id 2 μ) (hZero : ∫ x, x ∂μ = 0) (α β : ℝ) :
    ∫ x, (α * x + β) ^ 2 ∂μ = α ^ 2 * ∫ x, x ^ 2 ∂μ + β ^ 2 := by
  have hcross : ∫ x, (α * id x) * β ∂μ = 0 := by
    rw [integral_congr_ae (ae_of_all _ fun x ↦ show (α * id x) * β = (α * β) * x by
        dsimp only [id_eq]; ring),
      integral_const_mul, hZero, mul_zero]
  change ∫ x, (α * id x + β) ^ 2 ∂μ = _
  rw [integral_add_sq_of_ortho (hMem.const_mul α) (memLp_const β) hcross]
  simp [mul_pow, integral_const_mul]

private lemma integral_prod_ab_quad {μA μB : Measure ℝ} [IsProbabilityMeasure μA]
    [IsProbabilityMeasure μB] (hA : MemLp id 2 μA) (hB : MemLp id 2 μB)
    (hA0 : ∫ x, x ∂μA = 0) (hB0 : ∫ x, x ∂μB = 0) (c0 u v k : ℝ) :
    ∫ p : ℝ × ℝ, (c0 * p.1 * p.2 - u * p.1 - v * p.2 - k) ^ 2 ∂(μA.prod μB) =
      c0 ^ 2 * ((∫ x, x ^ 2 ∂μA) * (∫ x, x ^ 2 ∂μB)) +
        (∫ x, x ^ 2 ∂μA) * u ^ 2 + (∫ x, x ^ 2 ∂μB) * v ^ 2 + k ^ 2 := by
  have h1A : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 μA := memLp_const (1 : ℝ)
  have h1B : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 μB := memLp_const (1 : ℝ)
  have hint : Integrable (fun p : ℝ × ℝ ↦ (c0 * p.1 * p.2 - u * p.1 - v * p.2 - k) ^ 2)
      (μA.prod μB) :=
    ((((((hA.mul_prod hB).const_mul c0).sub ((hA.mul_prod h1B).const_mul u)).sub
      ((h1A.mul_prod hB).const_mul v)).sub (memLp_const k)).ae_eq
      (ae_of_all _ fun p ↦ by simp only [Pi.sub_apply, id_eq]; ring)).integrable_sq
  rw [integral_prod_symm _ hint]
  have hinner (b : ℝ) : ∫ a : ℝ, (c0 * a * b - u * a - v * b - k) ^ 2 ∂μA =
      (c0 * b - u) ^ 2 * (∫ x, x ^ 2 ∂μA) + (-(v * b + k)) ^ 2 := by
    rw [integral_congr_ae (ae_of_all _ fun a ↦
        show (c0 * a * b - u * a - v * b - k) ^ 2 = ((c0 * b - u) * a + (-(v * b + k))) ^ 2 by
          ring), integral_affine_sq_of_zero_mean hA hA0]
  simp_rw [hinner]
  have hi1 : Integrable (fun b ↦ (c0 * b - u) ^ 2 * ∫ x, x ^ 2 ∂μA) μB :=
    (((hB.const_mul c0).sub (memLp_const u)).ae_eq
      (ae_of_all _ fun b ↦ by simp only [Pi.sub_apply, id_eq])).integrable_sq.mul_const _
  have hi2 : Integrable (fun b ↦ (-(v * b + k)) ^ 2) μB :=
    ((hB.const_mul (-v)).add (memLp_const (-k))).integrable_sq.congr
      (ae_of_all _ fun b ↦ by simp only [Pi.add_apply, id_eq]; ring)
  rw [integral_add hi1 hi2, integral_mul_const,
    integral_congr_ae (ae_of_all μB fun b ↦ show (c0 * b - u) ^ 2 = (c0 * b + (-u)) ^ 2 by ring),
    integral_affine_sq_of_zero_mean hB hB0,
    integral_congr_ae (ae_of_all μB fun b ↦ show (-(v * b + k)) ^ 2 = (v * b + k) ^ 2 by ring),
    integral_affine_sq_of_zero_mean hB hB0]
  ring

private lemma accNoiseCov_dotProduct_eq (C : CodingScheme N) (η : ℝ) (w : Fin N → ℝ) :
    η * (w ⬝ᵥ (Matrix.of (fun i j ↦ C.a i * C.a j * C.noiseCovS i j) *ᵥ w)) +
      η * (w ⬝ᵥ (Matrix.of (fun i j ↦ C.b i * C.b j * C.noiseCovR i j) *ᵥ w)) +
      w ⬝ᵥ (Matrix.of (fun i j ↦ C.noiseCovR i j * C.noiseCovS i j) *ᵥ w) =
    w ⬝ᵥ (C.accNoiseCov η *ᵥ w) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, CodingScheme.accNoiseCov_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Lemma 2.2 (`lem:LMSE_SNR`) quadratic decomposition**: exact second-order formula for
`C.lmse μA μB` in terms of `vA = E[A²]`, `vB = E[B²]`, and the noise covariance matrices. -/
theorem CodingScheme.lmse_eq_quad {C : CodingScheme N} (hZm : C.IsZeroMean)
    (hSm : C.HasFiniteSecondMoment) {μA μB : Measure ℝ} [IsProbabilityMeasure μA]
    [IsProbabilityMeasure μB] (hA : MemLp id 2 μA) (hB : MemLp id 2 μB)
    (hA0 : ∫ x, x ∂μA = 0) (hB0 : ∫ x, x ∂μB = 0) :
    let vA := ∫ x, x ^ 2 ∂μA
    let vB := ∫ x, x ^ 2 ∂μB
    let MS : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ C.a i * C.a j * C.noiseCovS i j
    let MR : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ C.b i * C.b j * C.noiseCovR i j
    let MRS : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ C.noiseCovR i j * C.noiseCovS i j
    C.lmse μA μB =
      (C.w ⬝ᵥ (fun i ↦ C.a i * C.b i) - 1) ^ 2 * (vA * vB) +
        vA * (C.w ⬝ᵥ (MS *ᵥ C.w)) + vB * (C.w ⬝ᵥ (MR *ᵥ C.w)) +
        C.w ⬝ᵥ (MRS *ᵥ C.w) + C.w₀ ^ 2 := by
  intro vA vB MS MR MRS
  rcases (CodingScheme.hasFiniteSecondMoment_iff C).mp hSm with ⟨hSmR, hSmS⟩
  rcases (CodingScheme.isZeroMean_iff C).mp hZm with ⟨hZmR, _⟩
  let c0 : ℝ := 1 - C.w ⬝ᵥ (fun i ↦ C.a i * C.b i)
  let u : (Fin N → ℝ) → ℝ := fun s ↦ ∑ i, C.w i * C.a i * s i
  let v : (Fin N → ℝ) → ℝ := fun r ↦ ∑ i, C.w i * C.b i * r i
  let k : (Fin N → ℝ) → (Fin N → ℝ) → ℝ := fun r s ↦ (∑ i, C.w i * (r i * s i)) + C.w₀
  have h1R : MemLp (fun _ : Fin N → ℝ ↦ (1 : ℝ)) 2 C.μR := memLp_const (1 : ℝ)
  have h1S : MemLp (fun _ : Fin N → ℝ ↦ (1 : ℝ)) 2 C.μS := memLp_const (1 : ℝ)
  have hFub := integral_prod_symm
    (fun ω : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) ↦ (ω.1.1 * ω.1.2 - C.decodedOutput ω) ^ 2)
    (by simpa [CodingScheme.jointMeasure_def] using C.integrable_sq_sub_decodedOutput hSm hA hB)
  have hsplit (p : ℝ × ℝ) (q : (Fin N → ℝ) × (Fin N → ℝ)) :
      p.1 * p.2 - C.decodedOutput (p, q) = c0 * p.1 * p.2 - u q.2 * p.1 - v q.1 * p.2 -
        k q.1 q.2 := by
    simp only [CodingScheme.decodedOutput_apply, c0, u, v, k, dotProduct]
    have hexp : ∑ i, C.w i * ((C.a i * p.1 + q.1 i) * (C.b i * p.2 + q.2 i)) =
        (∑ i, C.w i * (C.a i * C.b i)) * p.1 * p.2 + (∑ i, C.w i * C.a i * q.2 i) * p.1 +
          (∑ i, C.w i * C.b i * q.1 i) * p.2 + ∑ i, C.w i * (q.1 i * q.2 i) := by
      simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hu_lp : MemLp (fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦ u q.2) 2 (C.μR.prod C.μS) :=
    memLp_finsetSum Finset.univ fun i _ ↦
      ((h1R.mul_prod (hSmS i)).const_mul (C.w i * C.a i)).ae_eq (ae_of_all _ fun q ↦ by dsimp; ring)
  have hv_lp : MemLp (fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦ v q.1) 2 (C.μR.prod C.μS) :=
    memLp_finsetSum Finset.univ fun i _ ↦
      (((hSmR i).mul_prod h1S).const_mul (C.w i * C.b i)).ae_eq (ae_of_all _ fun q ↦ by dsimp; ring)
  have hU_lp : MemLp (fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦ ∑ i, C.w i * (q.1 i * q.2 i)) 2
      (C.μR.prod C.μS) :=
    memLp_finsetSum Finset.univ fun i _ ↦ ((hSmR i).mul_prod (hSmS i)).const_mul _
  have hu_sq : ∫ q : (Fin N → ℝ) × (Fin N → ℝ), u q.2 ^ 2 ∂(C.μR.prod C.μS) =
      C.w ⬝ᵥ (MS *ᵥ C.w) := by
    rw [integral_prod_symm (fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦ u q.2 ^ 2) hu_lp.integrable_sq]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [integral_sum_mul_sq (fun i ↦ C.w i * C.a i) hSmS]
    simp only [dotProduct, Matrix.mulVec, MS, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← C.noiseCovS_eq_integral_mul hZm hSm i j]; ring
  have hv_sq : ∫ q : (Fin N → ℝ) × (Fin N → ℝ), v q.1 ^ 2 ∂(C.μR.prod C.μS) =
      C.w ⬝ᵥ (MR *ᵥ C.w) := by
    rw [integral_prod (fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦ v q.1 ^ 2) hv_lp.integrable_sq]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [integral_sum_mul_sq (fun i ↦ C.w i * C.b i) hSmR]
    simp only [dotProduct, Matrix.mulVec, MR, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← C.noiseCovR_eq_integral_mul hZm hSm i j]; ring
  have hk_sq : ∫ q : (Fin N → ℝ) × (Fin N → ℝ), k q.1 q.2 ^ 2 ∂(C.μR.prod C.μS) =
      C.w ⬝ᵥ (MRS *ᵥ C.w) + C.w₀ ^ 2 := by
    have hcross : ∫ q : (Fin N → ℝ) × (Fin N → ℝ),
        (∑ i, C.w i * (q.1 i * q.2 i)) * C.w₀ ∂(C.μR.prod C.μS) = 0 := by
      have hpt : ∀ q : (Fin N → ℝ) × (Fin N → ℝ),
          (∑ i, C.w i * (q.1 i * q.2 i)) * C.w₀ = ∑ i, (C.w i * C.w₀) * (q.1 i * q.2 i) :=
        fun q ↦ by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      simp_rw [hpt]
      rw [integral_finsetSum Finset.univ
        (f := fun i (q : (Fin N → ℝ) × (Fin N → ℝ)) ↦ (C.w i * C.w₀) * (q.1 i * q.2 i))
        fun i _ ↦ (((hSmR i).mul_prod (hSmS i)).integrable one_le_two).const_mul _]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hm := integral_prod_mul (μ := C.μR) (ν := C.μS)
        (fun r : Fin N → ℝ ↦ r i) (fun s : Fin N → ℝ ↦ s i)
      rw [integral_const_mul, hm, hZmR i, zero_mul, mul_zero]
    rw [integral_add_sq_of_ortho hU_lp (memLp_const C.w₀) hcross,
      integral_sum_mul_sq C.w (fun i ↦ (hSmR i).mul_prod (hSmS i))]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, dotProduct, Matrix.mulVec,
      MRS, Matrix.of_apply, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hm := integral_prod_mul (μ := C.μR) (ν := C.μS)
      (fun r : Fin N → ℝ ↦ r i * r j) (fun s : Fin N → ℝ ↦ s i * s j)
    rw [integral_congr_ae (ae_of_all _ fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦
        show (q.1 i * q.2 i) * (q.1 j * q.2 j) = (q.1 i * q.1 j) * (q.2 i * q.2 j) by ring),
      hm, C.noiseCovR_eq_integral_mul hZm hSm i j, C.noiseCovS_eq_integral_mul hZm hSm i j]; ring
  rw [CodingScheme.lmse_def, CodingScheme.jointMeasure_def, hFub]
  have hcongr (q : (Fin N → ℝ) × (Fin N → ℝ)) :
      ∫ p : ℝ × ℝ, ((p, q).1.1 * (p, q).1.2 - C.decodedOutput (p, q)) ^ 2 ∂(μA.prod μB) =
      (c0 ^ 2 * (vA * vB) + vA * u q.2 ^ 2 + vB * v q.1 ^ 2) + k q.1 q.2 ^ 2 := by
    rw [integral_congr_ae (ae_of_all _ fun p : ℝ × ℝ ↦ congrArg (· ^ 2) (hsplit p q)),
      integral_prod_ab_quad hA hB hA0 hB0]
  simp_rw [hcongr]
  have hk_int : Integrable (fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦ k q.1 q.2 ^ 2) (C.μR.prod C.μS) :=
    (hU_lp.add (memLp_const C.w₀)).integrable_sq
  rw [integral_add (f := fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦
        c0 ^ 2 * (vA * vB) + vA * u q.2 ^ 2 + vB * v q.1 ^ 2)
      (g := fun q ↦ k q.1 q.2 ^ 2)
      (((integrable_const _).add (hu_lp.integrable_sq.const_mul _)).add
        (hv_lp.integrable_sq.const_mul _)) hk_int,
    integral_add (f := fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦ c0 ^ 2 * (vA * vB) + vA * u q.2 ^ 2)
      (g := fun q ↦ vB * v q.1 ^ 2)
      ((integrable_const _).add (hu_lp.integrable_sq.const_mul _))
      (hv_lp.integrable_sq.const_mul _),
    integral_add (f := fun _ : (Fin N → ℝ) × (Fin N → ℝ) ↦ c0 ^ 2 * (vA * vB))
      (g := fun q ↦ vA * u q.2 ^ 2) (integrable_const _) (hu_lp.integrable_sq.const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, integral_const_mul,
    hu_sq, hv_sq, hk_sq]
  have hc0 : c0 ^ 2 = (C.w ⬝ᵥ (fun i ↦ C.a i * C.b i) - 1) ^ 2 := by dsimp only [c0]; ring
  rw [hc0]; ring

/-- Simplified LMSE formula when both input distributions have second moment equal to `η`. -/
theorem CodingScheme.lmse_eq_accNoiseCov {C : CodingScheme N} (hZm : C.IsZeroMean)
    (hSm : C.HasFiniteSecondMoment) {η : ℝ} {μA μB : Measure ℝ} [IsProbabilityMeasure μA]
    [IsProbabilityMeasure μB] (hA : MemLp id 2 μA) (hB : MemLp id 2 μB)
    (hA0 : ∫ x, x ∂μA = 0) (hB0 : ∫ x, x ∂μB = 0)
    (hA2 : ∫ x, x ^ 2 ∂μA = η) (hB2 : ∫ x, x ^ 2 ∂μB = η) :
    C.lmse μA μB =
      (C.w ⬝ᵥ (fun i ↦ C.a i * C.b i) - 1) ^ 2 * η ^ 2 +
        C.w ⬝ᵥ (C.accNoiseCov η *ᵥ C.w) + C.w₀ ^ 2 := by
  rw [C.lmse_eq_quad hZm hSm hA hB hA0 hB0, hA2, hB2]
  linarith [accNoiseCov_dotProduct_eq C η C.w]

private lemma withDecoder_noiseCovR (C : CodingScheme N) (w : Fin N → ℝ) (w₀ : ℝ) :
    (C.withDecoder w w₀).noiseCovR = C.noiseCovR := by ext i j; simp

private lemma withDecoder_noiseCovS (C : CodingScheme N) (w : Fin N → ℝ) (w₀ : ℝ) :
    (C.withDecoder w w₀).noiseCovS = C.noiseCovS := by ext i j; simp

/-- **Lemma 2.2 (`lem:LMSE_SNR`, `model.tex:160-165`)**. -/
theorem CodingScheme.lmse_withDecoder_optimal_le_of_posDef {C : CodingScheme N}
    (hZm : C.IsZeroMean) (hSm : C.HasFiniteSecondMoment) {η : ℝ} (hη : 0 < η)
    (hPos : (C.accNoiseCov η).PosDef) :
    let ν : Fin N → ℝ := fun i ↦ C.a i * C.b i
    let wStar : Fin N → ℝ := (C.accFullCov η)⁻¹ *ᵥ (η ^ 2 • ν)
    ∀ {μA μB : Measure ℝ}, IsInputDist η μA → IsInputDist η μB →
      (C.withDecoder wStar 0).lmse μA μB ≤ η ^ 2 / (1 + C.accSNR η) ∧
      ((C.withDecoder wStar 0).lmse μA μB = η ^ 2 / (1 + C.accSNR η) ↔
        ∫ x, x ^ 2 ∂μA = η ∧ ∫ x, x ^ 2 ∂μB = η) ∧
      sInf { v : ℝ | ∃ (w : Fin N → ℝ) (w₀ : ℝ), v = (C.withDecoder w w₀).lmse μA μB } ≤
        η ^ 2 / (1 + C.accSNR η) ∧
      (sInf { v : ℝ | ∃ (w : Fin N → ℝ) (w₀ : ℝ), v = (C.withDecoder w w₀).lmse μA μB } =
        η ^ 2 / (1 + C.accSNR η) ↔ ∫ x, x ^ 2 ∂μA = η ∧ ∫ x, x ^ 2 ∂μB = η) := by
  intro ν wStar μA μB hμA hμB
  rcases (isInputDist_iff η μA).mp hμA with ⟨hPA, hLA, hA0, hA2_le⟩
  rcases (isInputDist_iff η μB).mp hμB with ⟨hPB, hLB, hB0, hB2_le⟩
  set vA := ∫ x, x ^ 2 ∂μA; set vB := ∫ x, x ^ 2 ∂μB
  have hvA0 : 0 ≤ vA := integral_nonneg fun _ ↦ sq_nonneg _
  have hvB0 : 0 ≤ vB := integral_nonneg fun _ ↦ sq_nonneg _
  let MS : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ C.a i * C.a j * C.noiseCovS i j
  let MR : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ C.b i * C.b j * C.noiseCovR i j
  have hMS : MS.PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star C.a).hadamard (C.posSemidef_noiseCovS hSm)
  have hMR : MR.PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star C.b).hadamard (C.posSemidef_noiseCovR hSm)
  have hK1_eq : C.accFullCov η = C.accNoiseCov η + η ^ 2 • Matrix.vecMulVec ν ν := by
    ext i j; simp [ν, Matrix.vecMulVec_apply, add_comm]
  have hsnr_eq : C.accSNR η = (C.accNoiseCov η + η ^ 2 • Matrix.vecMulVec ν ν).det /
      (C.accNoiseCov η).det - 1 := by rw [CodingScheme.accSNR_def, hK1_eq]
  have hwStar_eq : wStar = (C.accNoiseCov η + η ^ 2 • Matrix.vecMulVec ν ν)⁻¹ *ᵥ (η ^ 2 • ν) := by
    dsimp only [wStar]; rw [hK1_eq]
  have hval_at (w : Fin N → ℝ) (w₀ : ℝ) : (C.withDecoder w w₀).lmse μA μB =
      (w ⬝ᵥ ν - 1) ^ 2 * (vA * vB) + vA * (w ⬝ᵥ (MS *ᵥ w)) + vB * (w ⬝ᵥ (MR *ᵥ w)) +
        w ⬝ᵥ ((Matrix.of fun i j ↦ C.noiseCovR i j * C.noiseCovS i j) *ᵥ w) + w₀ ^ 2 := by
    simpa [withDecoder_noiseCovR, withDecoder_noiseCovS, ν, MS, MR] using
      (C.withDecoder w w₀).lmse_eq_quad (by simpa using hZm) (by simpa using hSm) hLA hLB hA0 hB0
  have hval_split (w : Fin N → ℝ) (w₀ : ℝ) : (C.withDecoder w w₀).lmse μA μB ≤
      (w ⬝ᵥ ν - 1) ^ 2 * (vA * vB) + w ⬝ᵥ (C.accNoiseCov η *ᵥ w) + w₀ ^ 2 := by
    have hS_nn : 0 ≤ w ⬝ᵥ (MS *ᵥ w) := by simpa using hMS.dotProduct_mulVec_nonneg w
    have hR_nn : 0 ≤ w ⬝ᵥ (MR *ᵥ w) := by simpa using hMR.dotProduct_mulVec_nonneg w
    have hS_le := mul_le_mul_of_nonneg_right hA2_le hS_nn
    have hR_le := mul_le_mul_of_nonneg_right hB2_le hR_nn
    linarith [hval_at w w₀, accNoiseCov_dotProduct_eq C η w]
  have hle_at_wStar : (C.withDecoder wStar 0).lmse μA μB ≤ η ^ 2 / (1 + C.accSNR η) := by
    have h1 := mmseQuad_attained_le ν hPos (sq_nonneg η) (γ'Sq := vA * vB)
      (by nlinarith [hA2_le, hB2_le, hvA0, hvB0])
    dsimp only at h1; rw [← hwStar_eq, ← hsnr_eq] at h1; linarith [hval_split wStar 0]
  have hlt_at_wStar (hne : ¬ (vA = η ∧ vB = η)) :
      (C.withDecoder wStar 0).lmse μA μB < η ^ 2 / (1 + C.accSNR η) := by
    have hprod_lt : vA * vB < η ^ 2 := by
      rcases lt_or_eq_of_le hA2_le with hAlt | hAeq
      · have h1 := mul_le_mul_of_nonneg_left hB2_le hvA0
        have h2 := mul_lt_mul_of_pos_right hAlt hη
        linarith [show η * η = η ^ 2 by ring]
      · have hBlt : vB < η := lt_of_le_of_ne hB2_le (fun hBeq ↦ hne ⟨hAeq, hBeq⟩)
        rw [hAeq]; nlinarith [hη]
    have h1 := mmseQuad_attained_lt ν hPos (sq_nonneg η) hprod_lt
    dsimp only at h1; rw [← hwStar_eq, ← hsnr_eq] at h1; linarith [hval_split wStar 0]
  have heq_when : vA = η ∧ vB = η →
      (C.withDecoder wStar 0).lmse μA μB = η ^ 2 / (1 + C.accSNR η) := by
    rintro ⟨hAeq, hBeq⟩
    have h1 := mmseQuad_attained_of_posDef ν hPos (sq_nonneg η)
    dsimp only at h1; rw [← hwStar_eq, ← hsnr_eq] at h1
    have hval := hval_at wStar 0
    rw [hAeq, hBeq] at hval; dsimp only [MS, MR] at hval
    linarith [hval, accNoiseCov_dotProduct_eq C η wStar]
  have hS_ne : { v : ℝ | ∃ (w : Fin N → ℝ) (w₀ : ℝ),
      v = (C.withDecoder w w₀).lmse μA μB }.Nonempty := ⟨_, ⟨wStar, 0, rfl⟩⟩
  have hS_bdd : BddBelow { v : ℝ | ∃ (w : Fin N → ℝ) (w₀ : ℝ),
      v = (C.withDecoder w w₀).lmse μA μB } :=
    ⟨0, fun _ ⟨_, _, hv⟩ ↦ hv ▸ CodingScheme.lmse_nonneg _ _ _⟩
  have hinf_le : sInf { v : ℝ | ∃ (w : Fin N → ℝ) (w₀ : ℝ),
      v = (C.withDecoder w w₀).lmse μA μB } ≤ η ^ 2 / (1 + C.accSNR η) :=
    le_trans (csInf_le hS_bdd ⟨wStar, 0, rfl⟩) hle_at_wStar
  refine ⟨hle_at_wStar, ⟨fun heq ↦ by by_contra hne; exact (hlt_at_wStar hne).ne heq, heq_when⟩,
    hinf_le, ⟨fun heq ↦ by
        by_contra hne
        exact (lt_of_le_of_lt (csInf_le hS_bdd ⟨wStar, 0, rfl⟩) (hlt_at_wStar hne)).ne heq,
      fun ⟨hAeq, hBeq⟩ ↦ le_antisymm hinf_le (le_csInf hS_ne ?_)⟩⟩
  rintro v ⟨w, w₀, rfl⟩
  have h1 := mmseQuad_le ν (sq_nonneg η) hPos.posSemidef w
  have h2 := mmseQuad_eq_of_posDef ν hPos (sq_nonneg η)
  dsimp only at h2; rw [← hsnr_eq] at h2
  have hval := hval_at w w₀
  rw [hAeq, hBeq] at hval; dsimp only [MS, MR] at hval
  linarith [hval, accNoiseCov_dotProduct_eq C η w, sq_nonneg w₀]

/-- Extended-nonnegative accuracy SNR equals `ENNReal.ofReal (C.accSNR η)` when `C.accNoiseCov η`
is positive definite and `0 < η`. -/
theorem CodingScheme.accSNRENNReal_eq_ofReal_accSNR {C : CodingScheme N} {η : ℝ} (hη : 0 < η)
    (hPos : (C.accNoiseCov η).PosDef) : C.accSNRENNReal η = ENNReal.ofReal (C.accSNR η) := by
  have hK1 : C.accFullCov η = C.accNoiseCov η +
      η ^ 2 • Matrix.vecMulVec (fun i ↦ C.a i * C.b i) (fun i ↦ C.a i * C.b i) := by
    ext i j; simp [Matrix.vecMulVec_apply, add_comm]
  rw [CodingScheme.accSNRENNReal_def, CodingScheme.accSNR_def,
    snrENNReal_eq_ofReal_det_div_sub_one _ hPos (sq_pos_of_pos hη), hK1]

/-- General PSD identity relating `C.accSNRENNReal η` and `mmseQuad`. -/
theorem CodingScheme.div_one_add_accSNRENNReal {C : CodingScheme N}
    (hSm : C.HasFiniteSecondMoment) {η : ℝ} (hη : 0 < η) :
    ENNReal.ofReal (η ^ 2) / (1 + C.accSNRENNReal η) =
      ENNReal.ofReal (mmseQuad (fun i ↦ C.a i * C.b i) (C.accNoiseCov η) (η ^ 2)) := by
  rw [CodingScheme.accSNRENNReal_def]
  exact div_one_add_snrENNReal _ (sq_pos_of_pos hη) (C.posSemidef_accNoiseCov hSm hη.le)

/-- For any zero-mean finite-second-moment scheme `C`, `mmseQuad` lower-bounds the LMSE on
scaled Rademacher inputs (without requiring `PosDef`). -/
theorem CodingScheme.mmseQuad_accNoiseCov_le_lmse {C : CodingScheme N} (hZm : C.IsZeroMean)
    (hSm : C.HasFiniteSecondMoment) {η : ℝ} (hη : 0 ≤ η) :
    mmseQuad (fun i ↦ C.a i * C.b i) (C.accNoiseCov η) (η ^ 2) ≤
      C.lmse (rademacherScaledMeasure η) (rademacherScaledMeasure η) := by
  have _ := isProbabilityMeasure_rademacherScaledMeasure η
  rw [C.lmse_eq_accNoiseCov hZm hSm (memLp_id_rademacherScaledMeasure η)
      (memLp_id_rademacherScaledMeasure η) (integral_id_rademacherScaledMeasure η)
      (integral_id_rademacherScaledMeasure η) (integral_sq_rademacherScaledMeasure hη)
      (integral_sq_rademacherScaledMeasure hη)]
  linarith [mmseQuad_le (fun i ↦ C.a i * C.b i) (sq_nonneg η)
    (C.posSemidef_accNoiseCov hSm hη) C.w, sq_nonneg C.w₀]

/-- Extended-nonnegative LMSE lower bound for general PSD noise covariances (used in the
converse without `PosDef`). -/
theorem CodingScheme.div_one_add_accSNRENNReal_le_lmse {C : CodingScheme N} (hZm : C.IsZeroMean)
    (hSm : C.HasFiniteSecondMoment) {η : ℝ} (hη : 0 < η) :
    ENNReal.ofReal (η ^ 2) / (1 + C.accSNRENNReal η) ≤
      ENNReal.ofReal (C.lmse (rademacherScaledMeasure η) (rademacherScaledMeasure η)) := by
  rw [C.div_one_add_accSNRENNReal hSm hη]
  exact ENNReal.ofReal_le_ofReal (C.mmseQuad_accNoiseCov_le_lmse hZm hSm hη.le)

end LMSELemma

/-! ### 4. Single-Node DP Variance Bounds and Strict Reduction (`optimalDPVar`) -/

section OptimalDPVar

/-- Shifting a single-node `ε`-DP noise measure preserves `IsSingleNodeDP ε`. -/
theorem isSingleNodeDP_map_add {ε : ℝ} {μ : Measure ℝ} (h : IsSingleNodeDP ε μ) (c : ℝ) :
    IsSingleNodeDP ε (μ.map (fun r ↦ r + c)) := by
  rcases (isSingleNodeDP_iff ε μ).mp h with ⟨hε, hProb, hDP⟩
  rw [isSingleNodeDP_iff]
  refine ⟨hε, (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr hProb, fun x₀ x₁ hx ↦ ?_⟩
  have hmap (x : ℝ) : (μ.map (fun r ↦ r + c)).map (fun r ↦ x + r) =
      μ.map (fun r ↦ (x + c) + r) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]; congr 1; ext r; dsimp; ring
  rw [hmap x₀, hmap x₁]; exact hDP (x₀ + c) (x₁ + c) (by simpa [sub_eq_add_neg, add_assoc] using hx)

/-- Subtracting a constant preserves `IsSingleNodeDP ε`. -/
theorem isSingleNodeDP_map_sub {ε : ℝ} {μ : Measure ℝ} (h : IsSingleNodeDP ε μ) (c : ℝ) :
    IsSingleNodeDP ε (μ.map (fun r ↦ r - c)) := by
  simpa [sub_eq_add_neg] using isSingleNodeDP_map_add h (-c)

/-- Scaling a single-node `ε`-DP noise measure by `c` with `|c| ≥ 1` preserves
`IsSingleNodeDP ε`. -/
theorem isSingleNodeDP_map_mul {ε c : ℝ} (hc : 1 ≤ |c|) {μ : Measure ℝ}
    (h : IsSingleNodeDP ε μ) : IsSingleNodeDP ε (μ.map (fun r ↦ c * r)) := by
  rcases (isSingleNodeDP_iff ε μ).mp h with ⟨hε, hProb, hDP⟩
  have hc0 : c ≠ 0 := fun hc0 ↦ by subst hc0; norm_num at hc
  rw [isSingleNodeDP_iff]
  refine ⟨hε, (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr hProb, fun x₀ x₁ hx ↦ ?_⟩
  have hmap (x : ℝ) : (μ.map (fun r ↦ c * r)).map (fun r ↦ x + r) =
      (μ.map (fun r ↦ x / c + r)).map (fun y ↦ c * y) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; ext r; dsimp; field_simp [hc0]
  rw [hmap x₀, hmap x₁]
  exact (hDP (x₀ / c) (x₁ / c) (by
    rw [← sub_div, abs_div]; exact div_le_one_of_le₀ (le_trans hx hc) (abs_nonneg c))).map
    (by fun_prop)

/-- There is no `0`-differentially private probability measure on `ℝ`. -/
theorem not_isSingleNodeDP_zero (μ : Measure ℝ) : ¬ IsSingleNodeDP 0 μ := by
  intro h; rcases (isSingleNodeDP_iff 0 μ).mp h with ⟨_, hProb, hDP⟩
  have h1 : μ.map (fun r ↦ 1 + r) = μ := by simpa using (hDP 1 0 (by norm_num)).eq_of_zero_zero
  have hm1 : μ.map (fun r ↦ (-1 : ℝ) + r) = μ := by
    simpa using (hDP (-1) 0 (by norm_num)).eq_of_zero_zero
  have hshiftn (n : ℤ) : μ.map (fun r ↦ (n : ℝ) + r) = μ := by
    induction n with
    | zero => simp
    | succ k hk =>
      rw [show (fun r : ℝ ↦ (((k : ℤ) + 1 : ℤ) : ℝ) + r) =
          (fun r ↦ 1 + r) ∘ (fun r ↦ ((k : ℤ) : ℝ) + r) by ext r; dsimp; push_cast; ring,
        ← Measure.map_map (by fun_prop) (by fun_prop), hk, h1]
    | pred k hk =>
      rw [show (fun r : ℝ ↦ ((-(k : ℤ) - 1 : ℤ) : ℝ) + r) =
          (fun r ↦ (-1 : ℝ) + r) ∘ (fun r ↦ ((-(k : ℤ) : ℤ) : ℝ) + r) by
          ext r; dsimp; push_cast; ring,
        ← Measure.map_map (by fun_prop) (by fun_prop), hk, hm1]
  have hIco (n : ℤ) : μ (Set.Ico (n : ℝ) (n + 1)) = μ (Set.Ico 0 1) := by
    have heq := congrArg (fun ν : Measure ℝ ↦ ν (Set.Ico (0 : ℝ) 1)) (hshiftn (-n))
    rw [Measure.map_apply (by fun_prop) measurableSet_Ico] at heq
    rwa [show (fun r : ℝ ↦ ((-n : ℤ) : ℝ) + r) ⁻¹' Set.Ico 0 1 = Set.Ico (n : ℝ) (n + 1) by
      ext r; simp only [Set.mem_preimage, Set.mem_Ico, Int.cast_neg]
      exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩] at heq
  have huniv : (⋃ n : ℤ, Set.Ico (n : ℝ) (n + 1)) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_univ, iff_true]
    exact ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℤ ↦ Set.Ico (n : ℝ) (n + 1)) := by
    intro m n hmn; change Disjoint (Set.Ico (m : ℝ) (m + 1)) (Set.Ico (n : ℝ) (n + 1))
    rw [Set.disjoint_left]; rintro x ⟨_, _⟩ ⟨_, _⟩
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact absurd (by exact_mod_cast Int.add_one_le_iff.mpr hlt : (m : ℝ) + 1 ≤ n) (by linarith)
    · exact absurd (by exact_mod_cast Int.add_one_le_iff.mpr hgt : (n : ℝ) + 1 ≤ m) (by linarith)
  have hsum : (1 : ℝ≥0∞) = ∑' _ : ℤ, μ (Set.Ico (0 : ℝ) 1) := by
    rw [← measure_univ (μ := μ), ← huniv, measure_iUnion hdisj (fun _ ↦ measurableSet_Ico)]
    exact tsum_congr hIco
  rcases eq_or_ne (μ (Set.Ico (0 : ℝ) 1)) 0 with h0 | hne
  · simp [h0] at hsum
  · rw [ENNReal.tsum_const_eq_top_of_ne_zero hne] at hsum; exact ENNReal.one_ne_top hsum

/-- Consequently `optimalDPVar 0 = 0` (`sInf ∅ = 0`). -/
theorem optimalDPVar_zero : optimalDPVar 0 = 0 := by
  rw [optimalDPVar_def, show { v : ℝ | ∃ μ : Measure ℝ, IsSingleNodeDP 0 μ ∧ MemLp id 2 μ ∧
      v = variance id μ } = ∅ by ext v; simp [not_isSingleNodeDP_zero], Real.sInf_empty]

/-- **Chebyshev variance lower bound** for any single-node `ε`-DP noise measure. -/
theorem isSingleNodeDP_variance_ge {ε : ℝ} {μ : Measure ℝ} (h : IsSingleNodeDP ε μ)
    (hMem : MemLp id 2 μ) : 1 / (4 * (1 + Real.exp ε)) ≤ variance id μ := by
  rcases (isSingleNodeDP_iff ε μ).mp h with ⟨_, hProb, hDP⟩
  set m : ℝ := ∫ x : ℝ, x ∂μ
  let μ0 := μ.map (fun r ↦ -m + r); let μ1 := μ.map (fun r ↦ 1 - m + r)
  have _ : IsProbabilityMeasure μ0 := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr hProb
  have _ : IsProbabilityMeasure μ1 := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr hProb
  let E : Set ℝ := Set.Iic (1 / 2 : ℝ); have hE : MeasurableSet E := measurableSet_Iic
  have hcomp := ((hDP (-m) (1 - m) (by rw [show -m - (1 - m) = -1 by ring]; norm_num))
    |>.approxIndistinguishableReal hE).1; rw [add_zero] at hcomp
  have hμ0_add : μ0.real E + μ0.real Eᶜ = 1 := by rw [measureReal_compl hE, probReal_univ]; ring
  let tail : Set ℝ := { r : ℝ | 1 / 2 ≤ |r - m| }
  have hμ0_tail : μ0.real Eᶜ ≤ μ.real tail := by
    rw [map_measureReal_apply (by fun_prop) hE.compl]
    refine measureReal_mono (fun r hr ↦ ?_) (measure_ne_top μ tail)
    simp only [Set.mem_preimage, Set.mem_compl_iff, E, Set.mem_Iic, not_le] at hr
    exact le_trans (by linarith) (le_abs_self (r - m))
  have hμ1_tail : μ1.real E ≤ μ.real tail := by
    rw [map_measureReal_apply (by fun_prop) hE]
    refine measureReal_mono (fun r hr ↦ ?_) (measure_ne_top μ tail)
    simp only [Set.mem_preimage, E, Set.mem_Iic] at hr
    exact le_trans (by linarith) (neg_le_abs (r - m))
  have hcheb : μ tail ≤ ENNReal.ofReal (variance id μ / (1 / 2) ^ 2) :=
    meas_ge_le_variance_div_sq hMem (by norm_num : (0 : ℝ) < 1 / 2)
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (by norm_num))] at htoReal
  have htail_le : μ.real tail ≤ 4 * variance id μ := by
    change μ.real tail ≤ _ at htoReal
    linarith [show variance id μ / (1 / 2 : ℝ) ^ 2 = 4 * variance id μ by ring]
  have h1 : 1 ≤ (1 + Real.exp ε) * μ.real tail := by nlinarith [Real.exp_pos ε]
  have h4 : 1 ≤ 4 * (1 + Real.exp ε) * variance id μ := by nlinarith [Real.exp_pos ε]
  exact (div_le_iff₀ (by positivity : 0 < 4 * (1 + Real.exp ε))).mpr (by linarith)

private lemma withDensity_dp_of_density {ε c : ℝ} {g : ℝ → ℝ} (hε : 0 ≤ ε) (hc : 0 < c)
    (hg_meas : Measurable g)
    (hprob : IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (c * g y)))
    (hg_dp : ∀ y₀ y₁ : ℝ, |y₀ - y₁| ≤ 1 → g y₀ ≤ Real.exp ε * g y₁) :
    IsSingleNodeDP ε (volume.withDensity fun y ↦ ENNReal.ofReal (c * g y)) := by
  let μ := volume.withDensity fun y ↦ ENNReal.ofReal (c * g y)
  have hone (a₀ a₁ : ℝ) (ha : |a₀ - a₁| ≤ 1) (E : Set ℝ) (hE : MeasurableSet E) :
      (μ.map (fun r ↦ a₀ + r)).real E ≤ Real.exp ε * (μ.map (fun r ↦ a₁ + r)).real E := by
    have _ : IsProbabilityMeasure (μ.map (fun r ↦ a₀ + r)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr hprob
    have _ : IsProbabilityMeasure (μ.map (fun r ↦ a₁ + r)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr hprob
    have heq_map (a : ℝ) : μ.map (fun r ↦ a + r) =
        volume.withDensity (fun y ↦ ENNReal.ofReal (c * g (y - a))) := by
      ext F hF
      rw [Measure.map_apply (by fun_prop) hF, withDensity_apply _ (hF.preimage (by fun_prop)),
        ← lintegral_indicator (hF.preimage (by fun_prop)), withDensity_apply _ hF,
        ← lintegral_indicator hF]
      let G : ℝ → ℝ≥0∞ := F.indicator fun y ↦ ENNReal.ofReal (c * g (y - a))
      have heq : (fun r ↦ ((fun r ↦ a + r) ⁻¹' F).indicator
          (fun y ↦ ENNReal.ofReal (c * g y)) r) = fun r ↦ G (a + r) := by
        ext r; by_cases hr : a + r ∈ F <;> simp [G, hr]
      have hG : Measurable G :=
        ((hg_meas.comp (measurable_id.sub measurable_const)).const_mul c).ennreal_ofReal.indicator
          hF
      rw [heq, ← lintegral_map (f := G) (g := fun r ↦ a + r) hG (by fun_prop),
        (measurePreserving_add_left volume a).map_eq]
    have hle : (μ.map (fun r ↦ a₀ + r)) E ≤
        ENNReal.ofReal (Real.exp ε) * (μ.map (fun r ↦ a₁ + r)) E := by
      rw [heq_map a₀, heq_map a₁, withDensity_apply _ hE, withDensity_apply _ hE,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono_ae' hE (ae_of_all _ fun y _ ↦ ?_)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      have hdist : |(y - a₀) - (y - a₁)| ≤ 1 := by
        simpa [sub_sub_sub_cancel_left, abs_sub_comm] using ha
      exact ENNReal.ofReal_le_ofReal (by
        calc c * g (y - a₀) ≤ c * (Real.exp ε * g (y - a₁)) :=
              mul_le_mul_of_nonneg_left (hg_dp _ _ hdist) hc.le
          _ = Real.exp ε * (c * g (y - a₁)) := by ring)
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ E)) hle
    simpa [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
      using hreal
  rw [isSingleNodeDP_iff]; refine ⟨hε, hprob, fun x₀ x₁ hx ↦ ?_⟩
  rw [InformationTheory.isApproxIndistinguishable_iff_forall]
  intro E hE; rw [InformationTheory.approxIndistinguishableReal_iff, add_zero, add_zero]
  exact ⟨hone x₀ x₁ hx E hE, hone x₁ x₀ (by simpa [abs_sub_comm] using hx) E hE⟩

private lemma laplaceMeasure_isSingleNodeDP {ε : ℝ} (hε : 0 < ε) :
    IsSingleNodeDP ε (TauCeti.Probability.laplaceMeasure 0 (1 / ε)) := by
  have hb : 0 < 1 / ε := div_pos zero_lt_one hε
  have hprob := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
  have heq : TauCeti.Probability.laplaceMeasure 0 (1 / ε) = volume.withDensity
      (fun y ↦ ENNReal.ofReal (1 * TauCeti.Probability.laplacePDFReal 0 (1 / ε) y)) := by
    rw [TauCeti.Probability.laplaceMeasure_eq_withDensity]
    congr 1; ext y; rw [one_mul, TauCeti.Probability.laplacePDF_eq_ofReal]
  rw [heq]
  refine withDensity_dp_of_density hε.le zero_lt_one
    (TauCeti.Probability.measurable_laplacePDFReal 0 (1 / ε)) (heq ▸ hprob) fun y₀ y₁ hy ↦ ?_
  rw [TauCeti.Probability.laplacePDFReal_of_pos hb, TauCeti.Probability.laplacePDFReal_of_pos hb,
    sub_zero, sub_zero]
  have htri : |y₁| ≤ |y₀| + |y₀ - y₁| := by
    calc |y₁| = |y₀ + (y₁ - y₀)| := by ring_nf
      _ ≤ |y₀| + |y₁ - y₀| := abs_add_le _ _
      _ = |y₀| + |y₀ - y₁| := by rw [abs_sub_comm]
  have h1 : |y₁| * ε ≤ (|y₀| + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
  have hexp : -|y₀| / (1 / ε) ≤ ε + -|y₁| / (1 / ε) := by
    rw [div_div_eq_mul_div, div_div_eq_mul_div]; linarith
  calc (2 * (1 / ε))⁻¹ * Real.exp (-|y₀| / (1 / ε))
      ≤ (2 * (1 / ε))⁻¹ * Real.exp (ε + -|y₁| / (1 / ε)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
    _ = Real.exp ε * ((2 * (1 / ε))⁻¹ * Real.exp (-|y₁| / (1 / ε))) := by rw [Real.exp_add]; ring

private lemma laplaceMeasure_memLp (ε : ℝ) :
    MemLp id 2 (TauCeti.Probability.laplaceMeasure 0 (1 / ε)) := by
  rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
  simpa [sub_zero, sq_abs] using
    TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := 1 / ε) 0 2

/-- `optimalDPVar ε` is bounded above by the variance of any `ε`-DP noise measure in `L²`. -/
theorem optimalDPVar_le_of_isSingleNodeDP {ε : ℝ} {μ : Measure ℝ} (h : IsSingleNodeDP ε μ)
    (hMem : MemLp id 2 μ) : optimalDPVar ε ≤ variance id μ := by
  rw [optimalDPVar_def]
  exact csInf_le ⟨0, fun _ ⟨_, _, _, hv⟩ ↦ hv ▸ variance_nonneg _ _⟩ ⟨μ, h, hMem, rfl⟩

/-- **Laplace variance upper bound**: for `0 < ε`, `optimalDPVar ε ≤ 2 / ε²`. -/
theorem optimalDPVar_le_laplace {ε : ℝ} (hε : 0 < ε) : optimalDPVar ε ≤ 2 / ε ^ 2 := by
  have hb : 0 < 1 / ε := div_pos zero_lt_one hε
  calc optimalDPVar ε ≤ variance id (TauCeti.Probability.laplaceMeasure 0 (1 / ε)) :=
        optimalDPVar_le_of_isSingleNodeDP (laplaceMeasure_isSingleNodeDP hε)
          (laplaceMeasure_memLp ε)
    _ = 2 / ε ^ 2 := by rw [TauCeti.Probability.variance_id_laplaceMeasure hb 0]; ring

/-- **Optimal DP variance lower bound**: for `0 < ε`, `1 / (4 * (1 + exp ε)) ≤ optimalDPVar ε`. -/
theorem optimalDPVar_ge {ε : ℝ} (hε : 0 < ε) :
    1 / (4 * (1 + Real.exp ε)) ≤ optimalDPVar ε := by
  rw [optimalDPVar_def]
  exact le_csInf ⟨_, ⟨_, laplaceMeasure_isSingleNodeDP hε, laplaceMeasure_memLp ε, rfl⟩⟩
    fun _ ⟨_, hDP, hMem, hv⟩ ↦ hv ▸ isSingleNodeDP_variance_ge hDP hMem

/-- For `0 < ε`, the optimal single-node `ε`-DP noise variance is strictly positive. -/
theorem optimalDPVar_pos {ε : ℝ} (hε : 0 < ε) : 0 < optimalDPVar ε :=
  lt_of_lt_of_le (by positivity) (optimalDPVar_ge hε)

private lemma smooth_dp_pos_everywhere {ε : ℝ} {p : ℝ → ℝ} (hp_nn : ∀ y, 0 ≤ p y)
    (hp_dp : ∀ y₀ y₁ : ℝ, |y₀ - y₁| ≤ 1 → p y₀ ≤ Real.exp ε * p y₁)
    (hp_int : ∫ y, p y = 1) (y : ℝ) : 0 < p y := by
  rcases eq_or_lt_of_le (hp_nn y) with hp0 | hpos
  · exfalso
    have hstep (k : ℕ) : ∀ z : ℝ, |z - y| ≤ k → p z ≤ 0 := by
      induction k with
      | zero =>
        intro z hz
        have hzy : z = y := sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hz))
        rw [hzy, ← hp0]
      | succ k ih =>
        intro z hz
        rcases le_or_gt |z - y| 1 with h1 | hgt1
        · have h := hp_dp z y h1; rwa [← hp0, mul_zero] at h
        · let z' : ℝ := if y < z then z - 1 else z + 1
          have hz_step : |z - z'| ≤ 1 := by dsimp only [z']; split_ifs <;> norm_num
          have hz'_dist : |z' - y| ≤ k := by
            have hk : |z - y| ≤ (k : ℝ) + 1 := by simpa [Nat.cast_succ] using hz
            dsimp only [z']; split_ifs with hlt
            · rw [abs_of_pos (by linarith)] at hgt1 hk; rw [abs_of_pos (by linarith)]; linarith
            · have hle_y : z < y := lt_of_le_of_ne (not_lt.mp hlt)
                (fun heq ↦ by subst heq; simp at hgt1; linarith)
              rw [abs_of_neg (by linarith)] at hgt1 hk; rw [abs_of_neg (by linarith)]; linarith
          exact le_trans (hp_dp z z' hz_step)
            (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos ε).le (ih z' hz'_dist))
    have hp_nonpos : ∀ z : ℝ, p z ≤ 0 := fun z ↦
      let ⟨k, hk⟩ := exists_nat_ge |z - y|; hstep k z hk
    linarith [integral_nonpos (μ := volume) hp_nonpos]
  · exact hpos

private lemma smooth_dp_conv_eq (ν : Measure ℝ) [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0 < δ) :
    let p : ℝ → ℝ := fun y ↦ δ⁻¹ * ν.real (Set.Ioc y (y + δ))
    Measurable p ∧
      volume.withDensity (fun y ↦ ENNReal.ofReal (p y)) =
        (ν.prod (TauCeti.Probability.uniformMeasure 0 δ)).map (fun q : ℝ × ℝ ↦ q.1 - q.2) := by
  intro p
  have hK0 : Measurable (fun q : ℝ × ℝ ↦
      (Set.Ioc 0 δ).indicator (fun _ ↦ (1 : ℝ≥0∞)) (q.2 - q.1)) :=
    (measurable_const.indicator measurableSet_Ioc).comp (measurable_snd.sub measurable_fst)
  have hpre_y (y r : ℝ) : r - y ∈ Set.Ioc 0 δ ↔ r ∈ Set.Ioc y (y + δ) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hind_y (y : ℝ) : (fun r : ℝ ↦ (Set.Ioc 0 δ).indicator (fun _ ↦ (1 : ℝ≥0∞)) (r - y)) =
      (Set.Ioc y (y + δ)).indicator 1 := by
    ext r; by_cases hr : r - y ∈ Set.Ioc 0 δ
    · simp [hr, (hpre_y y r).mp hr]
    · simp [hr, mt (hpre_y y r).mpr hr]
  have hp_meas : Measurable p := by
    have heq : (fun y : ℝ ↦ ν (Set.Ioc y (y + δ))) =
        fun y ↦ ∫⁻ r, (Set.Ioc 0 δ).indicator (fun _ ↦ (1 : ℝ≥0∞)) (r - y) ∂ν := by
      ext y; rw [hind_y y, lintegral_indicator_one measurableSet_Ioc]
    exact measurable_const.mul ((heq ▸ hK0.lintegral_prod_right').ennreal_toReal)
  refine ⟨hp_meas, ?_⟩; ext E hE
  rw [Measure.map_apply (by fun_prop) hE, Measure.prod_apply (by measurability)]
  have hK_meas : Measurable (fun q : ℝ × ℝ ↦
      E.indicator (fun y ↦ (Set.Ioc 0 δ).indicator (fun _ ↦ (1 : ℝ≥0∞)) (q.1 - q.2)) q.2) :=
    ((measurable_const.indicator measurableSet_Ioc).comp
      (measurable_fst.sub measurable_snd)).indicator (hE.preimage measurable_snd)
  have hinner (r : ℝ) :
      TauCeti.Probability.uniformMeasure 0 δ (Prod.mk r ⁻¹' ((fun q : ℝ × ℝ ↦ q.1 - q.2) ⁻¹' E)) =
        (ENNReal.ofReal δ)⁻¹ * ∫⁻ y : ℝ,
          E.indicator (fun y ↦ (Set.Ioc 0 δ).indicator (fun _ ↦ (1 : ℝ≥0∞)) (r - y)) y ∂volume := by
    rw [TauCeti.Probability.uniformMeasure_apply, sub_zero]; congr 1
    have hpre : (fun y : ℝ ↦ r - y) ⁻¹'
        (Prod.mk r ⁻¹' ((fun q : ℝ × ℝ ↦ q.1 - q.2) ⁻¹' E) ∩ Set.Ioc 0 δ) =
        E ∩ (fun y : ℝ ↦ r - y) ⁻¹' Set.Ioc 0 δ := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, sub_sub_cancel]
    have hms : MeasurableSet (Prod.mk r ⁻¹' ((fun q : ℝ × ℝ ↦ q.1 - q.2) ⁻¹' E) ∩ Set.Ioc 0 δ) :=
      (hE.preimage (measurable_const.sub measurable_id)).inter measurableSet_Ioc
    rw [← (Measure.measurePreserving_sub_left volume r).measure_preimage hms.nullMeasurableSet,
      hpre, ← lintegral_indicator_one (hE.inter (measurableSet_Ioc.preimage (by fun_prop)))]
    refine lintegral_congr fun y ↦ ?_
    by_cases hyE : y ∈ E
    · by_cases hyI : r - y ∈ Set.Ioc 0 δ
      · rw [Set.indicator_of_mem (show y ∈ E ∩ (fun y ↦ r - y) ⁻¹' Set.Ioc 0 δ from ⟨hyE, hyI⟩),
          Set.indicator_of_mem hyE, Set.indicator_of_mem hyI, Pi.one_apply]
      · rw [Set.indicator_of_notMem (show y ∉ E ∩ (fun y ↦ r - y) ⁻¹' Set.Ioc 0 δ from
            fun h ↦ hyI h.2), Set.indicator_of_mem hyE, Set.indicator_of_notMem hyI]
    · rw [Set.indicator_of_notMem (show y ∉ E ∩ (fun y ↦ r - y) ⁻¹' Set.Ioc 0 δ from
          fun h ↦ hyE h.1), Set.indicator_of_notMem hyE]
  simp_rw [hinner]
  have hmeas_r : Measurable fun x : ℝ ↦
      ∫⁻ y : ℝ, E.indicator (fun y ↦ (Set.Ioc 0 δ).indicator (fun _ ↦ 1) (x - y)) y :=
    hK_meas.lintegral_prod_right'
  have hmeas_l : Measurable fun y : ℝ ↦
      ∫⁻ x : ℝ, E.indicator (fun y ↦ (Set.Ioc 0 δ).indicator (fun _ ↦ 1) (x - y)) y ∂ν :=
    hK_meas.lintegral_prod_left'
  rw [lintegral_const_mul _ hmeas_r, lintegral_lintegral_swap hK_meas.aemeasurable,
    ← lintegral_const_mul _ hmeas_l, withDensity_apply _ hE, ← lintegral_indicator hE]
  refine lintegral_congr fun y ↦ ?_
  by_cases hyE : y ∈ E
  · simp only [Set.indicator_of_mem hyE, hind_y y, lintegral_indicator_one measurableSet_Ioc]
    dsimp only [p]
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le), ENNReal.ofReal_inv_of_pos hδ, ofReal_measureReal]
  · simp only [Set.indicator_of_notMem hyE, lintegral_zero, mul_zero]

private lemma integrable_abs_mul_of_sq {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ y, 0 ≤ f y) (hf1 : Integrable f volume)
    (hf2 : Integrable (fun y ↦ y ^ 2 * f y) volume) :
    Integrable (fun y ↦ |y| * f y) volume := by
  refine (hf1.add hf2).mono' ((continuous_abs.measurable.comp measurable_id).mul
      hf_meas).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hf_nn y)]
  have h1y : |y| ≤ 1 + y ^ 2 := by
    rcases le_total |y| 1 with _ | _ <;> [linarith [sq_nonneg y]; nlinarith [sq_abs y]]
  calc |y| * f y ≤ (1 + y ^ 2) * f y := mul_le_mul_of_nonneg_right h1y (hf_nn y)
    _ = (f + fun y ↦ y ^ 2 * f y) y := by dsimp only [Pi.add_apply]; ring

private lemma integral_withDensity_ofReal {f g : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ y, 0 ≤ f y) :
    ∫ y, g y ∂(volume.withDensity fun y ↦ ENNReal.ofReal (f y)) = ∫ y, g y * f y := by
  rw [integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) g]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hf_nn y), mul_comm]

/-- **Strict-gap single-node DP perturbation (`achievable.tex:183-188`)**. -/
theorem exists_singleNodeDP_lt_var {ε v₀ : ℝ} (hε : 0 < ε) (hv₀ : optimalDPVar ε < v₀) :
    ∃ ε' : ℝ, 0 < ε' ∧ ε' < ε ∧ ∃ μ : Measure ℝ,
      IsSingleNodeDP ε' μ ∧ MemLp id 2 μ ∧ ∫ x, x ∂μ = 0 ∧
      0 < variance id μ ∧ variance id μ < v₀ := by
  have hS_ne : { v : ℝ | ∃ ν : Measure ℝ, IsSingleNodeDP ε ν ∧ MemLp id 2 ν ∧
      v = variance id ν }.Nonempty :=
    ⟨_, ⟨_, laplaceMeasure_isSingleNodeDP hε, laplaceMeasure_memLp ε, rfl⟩⟩
  have hS_bdd : BddBelow { v : ℝ | ∃ ν : Measure ℝ, IsSingleNodeDP ε ν ∧ MemLp id 2 ν ∧
      v = variance id ν } := ⟨0, fun _ ⟨_, _, _, hv⟩ ↦ hv ▸ variance_nonneg _ _⟩
  obtain ⟨_, ⟨ν, hν_DP, hν_Mem, rfl⟩, hν_lt⟩ :=
    (csInf_lt_iff hS_bdd hS_ne).mp (by rwa [← optimalDPVar_def])
  rcases (isSingleNodeDP_iff ε ν).mp hν_DP with ⟨_, hν_Prob, hν_DP_fn⟩
  let δ : ℝ := min 1 (Real.sqrt (3 * (v₀ - variance id ν)))
  have hδ : 0 < δ := lt_min zero_lt_one (Real.sqrt_pos.mpr (by linarith))
  have hδ_var : variance id ν + δ ^ 2 / 12 < v₀ := by
    have hle : δ ^ 2 ≤ 3 * (v₀ - variance id ν) := by
      calc δ ^ 2 ≤ (Real.sqrt (3 * (v₀ - variance id ν))) ^ 2 :=
            sq_le_sq' (by linarith [min_le_right 1 (Real.sqrt (3 * (v₀ - variance id ν)))])
              (min_le_right _ _)
        _ = 3 * (v₀ - variance id ν) := Real.sq_sqrt (by linarith)
    linarith
  let p : ℝ → ℝ := fun y ↦ δ⁻¹ * ν.real (Set.Ioc y (y + δ))
  obtain ⟨hp_meas, hμp_eq⟩ := smooth_dp_conv_eq ν hδ
  let μ_p : Measure ℝ := volume.withDensity (fun y ↦ ENNReal.ofReal (p y))
  have _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hδ
  have hμp_prob : IsProbabilityMeasure μ_p := by
    rw [show μ_p = _ from hμp_eq]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hp_nn (y : ℝ) : 0 ≤ p y := mul_nonneg (inv_nonneg.mpr hδ.le) measureReal_nonneg
  have hp_int1 : Integrable p volume ∧ ∫ y, p y = 1 := by
    have hl : ∫⁻ y, ENNReal.ofReal (p y) = 1 := by
      simpa [μ_p, withDensity_apply _ MeasurableSet.univ] using measure_univ (μ := μ_p)
    have hfin : Integrable p volume := ⟨hp_meas.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_eNorm, show (fun y ↦ ‖p y‖ₑ) = fun y ↦ ENNReal.ofReal (p y) from
        funext fun y ↦ Real.eNorm_of_nonneg (hp_nn y), hl]; exact ENNReal.one_lt_top⟩
    exact ⟨hfin, ENNReal.ofReal_eq_one.mp
      (by rw [ofReal_integral_eq_lintegral_ofReal hfin (ae_of_all _ hp_nn), hl])⟩
  have hU_mem : MemLp id 2 (TauCeti.Probability.uniformMeasure 0 δ) := by
    refine memLp_of_bounded (a := 0) (b := δ) ?_ aestronglyMeasurable_id 2
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 0) (b := δ)] with u hu
    exact ⟨hu.1.le, hu.2⟩
  have hμp_mem : MemLp id 2 μ_p := by
    rw [show μ_p = _ from hμp_eq]
    exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mpr
      ((hν_Mem.comp_fst _).sub (hU_mem.comp_snd _))
  have hμp_var : variance id μ_p = variance id ν + δ ^ 2 / 12 := by
    rw [show μ_p = _ from hμp_eq, variance_id_map (by fun_prop)]
    have hneg : (fun q : ℝ × ℝ ↦ q.1 - q.2) = fun q ↦ id q.1 + (-id) q.2 := by
      ext q; simp [sub_eq_add_neg]
    rw [hneg, variance_add_prod hν_Mem hU_mem.neg, variance_neg,
      TauCeti.Probability.variance_id_uniformMeasure hδ, sub_zero]
  have hp_dp (y₀ y₁ : ℝ) (hy : |y₀ - y₁| ≤ 1) : p y₀ ≤ Real.exp ε * p y₁ := by
    have hI (y : ℝ) : ν.real (Set.Ioc y (y + δ)) = (ν.map (fun r ↦ -y + r)).real (Set.Ioc 0 δ) := by
      rw [map_measureReal_apply (by fun_prop) measurableSet_Ioc]; congr 1; ext r
      simp only [Set.mem_preimage, Set.mem_Ioc]
      exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
    dsimp only [p]; rw [hI y₀, hI y₁]
    have hdist : |-y₀ - (-y₁)| ≤ 1 := by
      rw [show -y₀ - -y₁ = -(y₀ - y₁) by ring, abs_neg]; exact hy
    have hb := ((hν_DP_fn (-y₀) (-y₁) hdist).approxIndistinguishableReal
      (E := Set.Ioc 0 δ) measurableSet_Ioc).1
    rw [add_zero] at hb; nlinarith [inv_pos.mpr hδ]
  have hp_pos : ∀ y : ℝ, 0 < p y := smooth_dp_pos_everywhere hp_nn hp_dp hp_int1.2
  have hp_sq_int : Integrable (fun y : ℝ ↦ y ^ 2 * p y) volume := by
    have hsq_mem := (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp hμp_mem
    rw [show μ_p = volume.withDensity (fun y ↦ ENNReal.ofReal (p y)) from rfl,
      integrable_withDensity_iff hp_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hsq_mem
    exact hsq_mem.congr (ae_of_all _ fun y ↦ by
      dsimp only [id_eq]; rw [ENNReal.toReal_ofReal (hp_nn y), mul_comm])
  let bq : ℝ := 2 / ε; have hbq : 0 < bq := div_pos zero_lt_two hε
  let q : ℝ → ℝ := TauCeti.Probability.laplacePDFReal 0 bq
  have hq_pos (y : ℝ) : 0 < q y := TauCeti.Probability.laplacePDFReal_pos hbq 0 y
  have hq_meas : Measurable q := TauCeti.Probability.measurable_laplacePDFReal 0 bq
  have hq_int1 : Integrable q volume := TauCeti.Probability.integrable_laplacePDFReal 0
  have hq_sq_int : Integrable (fun y : ℝ ↦ y ^ 2 * q y) volume := by
    have h1 := TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := bq) 0 2
    rw [TauCeti.Probability.integrable_laplaceMeasure_iff] at h1
    exact h1.congr (ae_of_all _ fun y ↦ by dsimp [q]; rw [sub_zero, sq_abs, mul_comm])
  have hq_dp (y₀ y₁ : ℝ) (hy : |y₀ - y₁| ≤ 1) : q y₀ ≤ Real.exp (ε / 2) * q y₁ := by
    dsimp only [q]
    rw [TauCeti.Probability.laplacePDFReal_of_pos hbq,
      TauCeti.Probability.laplacePDFReal_of_pos hbq, sub_zero, sub_zero]
    have htri : |y₁| ≤ |y₀| + |y₀ - y₁| := by
      calc |y₁| = |y₀ + (y₁ - y₀)| := by ring_nf
        _ ≤ |y₀| + |y₁ - y₀| := abs_add_le _ _
        _ = |y₀| + |y₀ - y₁| := by rw [abs_sub_comm]
    have h1 : |y₁| * ε ≤ (|y₀| + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
    have hexp : -|y₀| / bq ≤ ε / 2 + -|y₁| / bq := by
      dsimp only [bq]; rw [div_div_eq_mul_div, div_div_eq_mul_div]; linarith
    calc (2 * bq)⁻¹ * Real.exp (-|y₀| / bq)
        ≤ (2 * bq)⁻¹ * Real.exp (ε / 2 + -|y₁| / bq) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
      _ = Real.exp (ε / 2) * ((2 * bq)⁻¹ * Real.exp (-|y₁| / bq)) := by rw [Real.exp_add]; ring
  let θ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 3)⁻¹
  have hθ_pos (n : ℕ) : 0 < θ n := inv_pos.mpr (by positivity)
  have hθ_half (n : ℕ) : θ n ≤ 1 / 2 := by
    dsimp only [θ]; rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
  let h : ℕ → ℝ → ℝ := fun n y ↦ p y ^ (1 - θ n) * q y ^ θ n
  have hh_pos (n : ℕ) (y : ℝ) : 0 < h n y :=
    mul_pos (Real.rpow_pos_of_pos (hp_pos y) _) (Real.rpow_pos_of_pos (hq_pos y) _)
  have hh_meas (n : ℕ) : Measurable (h n) := (hp_meas.pow_const _).mul (hq_meas.pow_const _)
  have hh_bound (n : ℕ) (y : ℝ) : h n y ≤ p y + q y := by
    have h1 := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - θ n) (w₂ := θ n)
      (p₁ := p y) (p₂ := q y) (by linarith [hθ_half n]) (hθ_pos n).le
      (hp_pos y).le (hq_pos y).le (by ring)
    have hA : (1 - θ n) * p y ≤ 1 * p y :=
      mul_le_mul_of_nonneg_right (by linarith [hθ_pos n]) (hp_pos y).le
    have hB : θ n * q y ≤ 1 * q y :=
      mul_le_mul_of_nonneg_right (by linarith [hθ_half n]) (hq_pos y).le
    linarith
  have hh_int (n : ℕ) : Integrable (h n) volume :=
    (hp_int1.1.add hq_int1).mono' (hh_meas n).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (hh_pos n y)]; exact hh_bound n y)
  have hh_sq_int (n : ℕ) : Integrable (fun y ↦ y ^ 2 * h n y) volume :=
    (hp_sq_int.add hq_sq_int).mono'
      ((measurable_id.pow_const 2).mul (hh_meas n)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg y) (hh_pos n y).le)]
        calc y ^ 2 * h n y ≤ y ^ 2 * (p y + q y) :=
              mul_le_mul_of_nonneg_left (hh_bound n y) (sq_nonneg y)
          _ = ((fun y ↦ y ^ 2 * p y) + (fun y ↦ y ^ 2 * q y)) y := by
              dsimp only [Pi.add_apply]; ring)
  let Z : ℕ → ℝ := fun n ↦ ∫ y, h n y
  have hZ_pos (n : ℕ) : 0 < Z n := by
    rw [integral_pos_iff_support_of_nonneg (fun y ↦ (hh_pos n y).le) (hh_int n)]
    have hsupp : Function.support (h n) = Set.univ := by
      ext y; simp only [Function.mem_support, ne_eq, Set.mem_univ, iff_true]; exact (hh_pos n y).ne'
    simp [hsupp]
  have hθ_tend : Tendsto θ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hh_tend (y : ℝ) : Tendsto (fun n ↦ h n y) atTop (𝓝 (p y)) := by
    have hsub : Tendsto (fun n ↦ 1 - θ n) atTop (𝓝 (1 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hθ_tend
    simpa using ((Real.continuousAt_const_rpow (hp_pos y).ne').tendsto.comp hsub).mul
      ((Real.continuousAt_const_rpow (hq_pos y).ne').tendsto.comp hθ_tend)
  have hZ_tend : Tendsto Z atTop (𝓝 1) := by
    rw [← hp_int1.2]
    exact tendsto_integral_of_dominated_convergence (fun y ↦ p y + q y)
      (fun n ↦ (hh_meas n).aestronglyMeasurable) (hp_int1.1.add hq_int1)
      (fun n ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (hh_pos n y)]; exact hh_bound n y)
      (ae_of_all _ hh_tend)
  have hy_tend : Tendsto (fun n ↦ ∫ y, y * h n y) atTop (𝓝 (∫ y, y * p y)) := by
    have hdom : Integrable (fun y ↦ |y| * (p y + q y)) volume :=
      integrable_abs_mul_of_sq (hp_meas.add hq_meas)
        (fun y ↦ add_nonneg (hp_pos y).le (hq_pos y).le)
        (hp_int1.1.add hq_int1) ((hp_sq_int.add hq_sq_int).congr
          (ae_of_all _ fun y ↦ by dsimp only [Pi.add_apply]; ring))
    refine tendsto_integral_of_dominated_convergence (fun y ↦ |y| * (p y + q y))
      (fun n ↦ (measurable_id.mul (hh_meas n)).aestronglyMeasurable) hdom
      (fun n ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hh_pos n y)]
        exact mul_le_mul_of_nonneg_left (hh_bound n y) (abs_nonneg y))
      (ae_of_all _ fun y ↦ (hh_tend y).const_mul y)
  have hsq_tend : Tendsto (fun n ↦ ∫ y, y ^ 2 * h n y) atTop (𝓝 (∫ y, y ^ 2 * p y)) :=
    tendsto_integral_of_dominated_convergence (fun y ↦ y ^ 2 * (p y + q y))
      (fun n ↦ ((measurable_id.pow_const 2).mul (hh_meas n)).aestronglyMeasurable)
      ((hp_sq_int.add hq_sq_int).congr (ae_of_all _ fun y ↦ by dsimp only [Pi.add_apply]; ring))
      (fun n ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg y) (hh_pos n y).le)]
        exact mul_le_mul_of_nonneg_left (hh_bound n y) (sq_nonneg y))
      (ae_of_all _ fun y ↦ (hh_tend y).const_mul (y ^ 2))
  let μθ : ℕ → Measure ℝ := fun n ↦ volume.withDensity (fun y ↦ ENNReal.ofReal ((Z n)⁻¹ * h n y))
  have hμθ_prob (n : ℕ) : IsProbabilityMeasure (μθ n) := ⟨by
    dsimp only [μθ]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal ((hh_int n).const_mul (Z n)⁻¹)
        (ae_of_all _ fun y ↦ mul_nonneg (inv_nonneg.mpr (hZ_pos n).le) (hh_pos n y).le),
      integral_const_mul, inv_mul_cancel₀ (hZ_pos n).ne', ENNReal.ofReal_one]⟩
  have hμθ_mem (n : ℕ) : MemLp id 2 (μθ n) := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]; dsimp only [μθ]
    rw [integrable_withDensity_iff ((hh_meas n).const_mul (Z n)⁻¹).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact ((hh_sq_int n).const_mul (Z n)⁻¹).congr (ae_of_all _ fun y ↦ by
      dsimp only [id_eq]; rw [ENNReal.toReal_ofReal
        (mul_nonneg (inv_nonneg.mpr (hZ_pos n).le) (hh_pos n y).le)]; ring)
  have hμθ_var (n : ℕ) : variance id (μθ n) =
      (Z n)⁻¹ * (∫ y, y ^ 2 * h n y) - ((Z n)⁻¹ * ∫ y, y * h n y) ^ 2 := by
    have _ := hμθ_prob n; rw [variance_eq_sub (hμθ_mem n)]
    have hm (g : ℝ → ℝ) : ∫ y, g y ∂(μθ n) = (Z n)⁻¹ * ∫ y, g y * h n y := by
      dsimp only [μθ]
      rw [integral_withDensity_ofReal ((hh_meas n).const_mul (Z n)⁻¹)
          (fun y ↦ mul_nonneg (inv_nonneg.mpr (hZ_pos n).le) (hh_pos n y).le), ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
    simp only [id_eq, Pi.pow_apply, hm]
  have hμp_var_eq : variance id μ_p = (∫ y, y ^ 2 * p y) - (∫ y, y * p y) ^ 2 := by
    rw [variance_eq_sub hμp_mem]; dsimp only [μ_p]
    rw [integral_withDensity_ofReal hp_meas hp_nn, integral_withDensity_ofReal hp_meas hp_nn]
    simp only [id_eq, Pi.pow_apply]; rfl
  have hvar_tend : Tendsto (fun n ↦ variance id (μθ n)) atTop (𝓝 (variance id μ_p)) := by
    simp_rw [hμθ_var]; rw [hμp_var_eq]
    have hZinv : Tendsto (fun n ↦ (Z n)⁻¹) atTop (𝓝 1) := by simpa using hZ_tend.inv₀ one_ne_zero
    have ht1 : Tendsto (fun n ↦ (Z n)⁻¹ * ∫ y, y ^ 2 * h n y) atTop (𝓝 (∫ y, y ^ 2 * p y)) := by
      simpa using hZinv.mul hsq_tend
    have ht2 : Tendsto (fun n ↦ ((Z n)⁻¹ * ∫ y, y * h n y) ^ 2) atTop
        (𝓝 ((∫ y, y * p y) ^ 2)) := by simpa using (hZinv.mul hy_tend).pow 2
    exact ht1.sub ht2
  obtain ⟨n, hn⟩ := (hvar_tend.eventually (Iio_mem_nhds (by rw [hμp_var]; exact hδ_var))).exists
  let ε' : ℝ := (1 - θ n / 2) * ε
  have hε'_pos : 0 < ε' := mul_pos (by linarith [hθ_half n]) hε
  have hε'_lt : ε' < ε := mul_lt_of_lt_one_left hε (by linarith [hθ_pos n])
  have hμθ_DP : IsSingleNodeDP ε' (μθ n) := by
    refine withDensity_dp_of_density hε'_pos.le (inv_pos.mpr (hZ_pos n)) (hh_meas n)
      (hμθ_prob n) fun y₀ y₁ hy ↦ ?_
    have hp1 := Real.rpow_le_rpow (z := 1 - θ n) (hp_pos y₀).le (hp_dp y₀ y₁ hy)
      (by linarith [hθ_half n])
    have hq1 := Real.rpow_le_rpow (z := θ n) (hq_pos y₀).le (hq_dp y₀ y₁ hy) (hθ_pos n).le
    rw [Real.mul_rpow (Real.exp_pos _).le (hp_pos y₁).le, ← Real.exp_mul] at hp1
    rw [Real.mul_rpow (Real.exp_pos _).le (hq_pos y₁).le, ← Real.exp_mul] at hq1
    calc h n y₀ = p y₀ ^ (1 - θ n) * q y₀ ^ θ n := rfl
      _ ≤ (Real.exp (ε * (1 - θ n)) * p y₁ ^ (1 - θ n)) *
            (Real.exp (ε / 2 * θ n) * q y₁ ^ θ n) :=
          mul_le_mul hp1 hq1 (Real.rpow_nonneg (hq_pos _).le _)
            (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hp_pos _).le _))
      _ = (Real.exp (ε * (1 - θ n)) * Real.exp (ε / 2 * θ n)) * h n y₁ := by dsimp [h]; ring
      _ = Real.exp ε' * h n y₁ := by rw [← Real.exp_add]; dsimp [ε']; congr 2; ring
  let m0 : ℝ := ∫ x, x ∂(μθ n); let μ := (μθ n).map (fun r ↦ r - m0)
  have _ := hμθ_prob n
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hμ_DP : IsSingleNodeDP ε' μ := isSingleNodeDP_map_sub hμθ_DP m0
  have hμ_Mem : MemLp id 2 μ :=
    (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mpr
      ((hμθ_mem n).sub (memLp_const m0))
  have hμ_mean : ∫ x, x ∂μ = 0 := by
    change ∫ x, id x ∂Measure.map (fun r ↦ r - m0) (μθ n) = 0
    rw [integral_map (Measurable.aemeasurable (by fun_prop)) aestronglyMeasurable_id]
    change ∫ x, (id x - m0) ∂(μθ n) = 0
    rw [integral_sub ((hμθ_mem n).integrable one_le_two) (integrable_const m0),
      integral_const, probReal_univ, smul_eq_mul, one_mul]; exact sub_self m0
  have hμ_var : variance id μ = variance id (μθ n) := by
    dsimp only [μ]; rw [variance_id_map (by fun_prop)]
    exact variance_sub_const aestronglyMeasurable_id m0
  exact ⟨ε', hε'_pos, hε'_lt, μ, hμ_DP, hμ_Mem, hμ_mean,
    lt_of_lt_of_le (by positivity) (isSingleNodeDP_variance_ge hμ_DP hμ_Mem), by rwa [hμ_var]⟩

end OptimalDPVar

end Papers.arxiv_2309_16105
