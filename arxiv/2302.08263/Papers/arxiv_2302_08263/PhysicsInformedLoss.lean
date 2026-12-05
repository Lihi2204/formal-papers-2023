module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanhong Ye, Xiang Huang, Hongsheng Liu,
   Bin Dong, "Meta-Auto-Decoder: A Meta-Learning Based Reduced Order Model for Solving
   Parametric Partial Differential Equations", arXiv:2302.08263,
   https://arxiv.org/abs/2302.08263v1, DOI: https://doi.org/10.1007/s42967-023-00293-7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.NonlinearWidth
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Physics-Informed Losses, Meta-Auto-Decoder Variational Objectives, and Manifold Scenarios

This module formalizes the continuous $L^2$ and $L^p$ physics-informed losses, the Monte Carlo
collocation physics-informed loss and its exact expectation identity, the Tikhonov-regularized
pre-training and `MAD-L` / `MAD-LM` fine-tuning variational problems, Weierstrass global minimizer
existence and latent norm bounds, nearest-parameter initialization, and the exact and approximate
decoder-width manifold learning scenarios (together with the $c$-gap separation between `MAD-L` and
`MAD-LM`) from Section 3 and Section 4.1 of Zhanhong Ye, Xiang Huang, Hongsheng Liu, and Bin Dong,
*Meta-Auto-Decoder: A Meta-Learning Based Reduced Order Model for Solving Parametric Partial
Differential Equations* (`arXiv:2302.08263v1`).

## Main declarations

* `Papers.arxiv_2302_08263.piLoss`, `Papers.arxiv_2302_08263.piLossLp`,
  `Papers.arxiv_2302_08263.piLoss_eq_zero_iff_ae_eq_zero`: continuous $L^2$ and $L^p$
  physics-informed residual functionals and the almost-everywhere vanishing characterization.
* `Papers.arxiv_2302_08263.mcPiLoss`, `Papers.arxiv_2302_08263.mcPiLoss_eq_zero_iff`,
  `Papers.arxiv_2302_08263.integral_mcPiLoss_eq_piLoss`: empirical Monte Carlo physics-informed
  loss, collocation vanishing characterization, and unbiasedness under independent product sampling.
* `Papers.arxiv_2302_08263.tikhonovTaskLoss`, `Papers.arxiv_2302_08263.madPretrainObj`,
  `Papers.arxiv_2302_08263.madFineTuneLObj`, `Papers.arxiv_2302_08263.madFineTuneLMObj`,
  `Papers.arxiv_2302_08263.sInf_madPretrainObj_eq_sInf_sum`,
  `Papers.arxiv_2302_08263.sInf_inv_mul_madPretrainObj_eq_sInf_inv_mul_sum`,
  `Papers.arxiv_2302_08263.exists_isMinOn_closedBall_of_continuous`,
  `Papers.arxiv_2302_08263.exists_isMin_tikhonovTaskLoss`,
  `Papers.arxiv_2302_08263.sInf_madFineTuneLMObj_le_sInf_madFineTuneLObj`,
  `Papers.arxiv_2302_08263.sInf_madFineTuneLObj_le_apply`,
  `Papers.arxiv_2302_08263.exists_nearest_pretrain_param`: Meta-Auto-Decoder variational
  decoupling, minimizer existence, latent norm bound, fine-tuning hierarchy, and nearest-parameter
  selection.
* `Papers.arxiv_2302_08263.IsExactDecoderScenario`,
  `Papers.arxiv_2302_08263.IsApproxDecoderScenario`,
  `Papers.arxiv_2302_08263.IsExactDecoderScenario.decoderWidth_range_eq_zero`,
  `Papers.arxiv_2302_08263.IsExactDecoderScenario.exists_closedBall_zero_loss`,
  `Papers.arxiv_2302_08263.decoderWidth_range_lt_iff_isApproxDecoderScenario`,
  `Papers.arxiv_2302_08263.cGap_madL_lower_bound_and_madLM_zero`,
  `Papers.arxiv_2302_08263.cGap_separation_witness`,
  `Papers.arxiv_2302_08263.isApproxDecoderScenario_nonExact_witness`: manifold learning scenarios
  in terms of `Metric.decoderWidth`, `Metric.worstDecoderError`, and `Metric.thickening`, the
  $c$-gap separation between latent-only and joint decoder-plus-latent fine-tuning, and concrete
  non-degenerate witnesses.

## Source correspondence

* `sn-article.tex` (`arXiv:2302.08263v1`, `sec:methodology`):
  - `eq:PIloss` (and Section 4.1, line 920): `Papers.arxiv_2302_08263.piLoss`,
    `Papers.arxiv_2302_08263.piLossLp`, `Papers.arxiv_2302_08263.piLossLp_two`,
    `Papers.arxiv_2302_08263.piLoss_nonneg`, `Papers.arxiv_2302_08263.piLossLp_nonneg`,
    `Papers.arxiv_2302_08263.piLoss_eq_zero_of_forall_zero`,
    `Papers.arxiv_2302_08263.piLossLp_eq_zero_of_forall_zero`,
    `Papers.arxiv_2302_08263.piLoss_eq_zero_iff_ae_eq_zero`
  - `eq:MCPIloss`: `Papers.arxiv_2302_08263.mcPiLoss`,
    `Papers.arxiv_2302_08263.mcPiLoss_nonneg`,
    `Papers.arxiv_2302_08263.mcPiLoss_eq_zero_of_forall_zero`,
    `Papers.arxiv_2302_08263.mcPiLoss_eq_zero_iff`,
    `Papers.arxiv_2302_08263.integral_mcPiLoss_eq_piLoss`
  - `eq:MADtr`, `alg:pretrain`, `eq:rawMADtr`: `Papers.arxiv_2302_08263.tikhonovTaskLoss`,
    `Papers.arxiv_2302_08263.madPretrainObj`,
    `Papers.arxiv_2302_08263.sInf_madPretrainObj_eq_sInf_sum`,
    `Papers.arxiv_2302_08263.sInf_inv_mul_madPretrainObj_eq_sInf_inv_mul_sum`
  - `eq:MADinf`, `eq:MADinf_LM`, `alg:finetune`: `Papers.arxiv_2302_08263.madFineTuneLObj`,
    `Papers.arxiv_2302_08263.madFineTuneLMObj`,
    `Papers.arxiv_2302_08263.exists_isMin_tikhonovTaskLoss`,
    `Papers.arxiv_2302_08263.sInf_madFineTuneLMObj_le_sInf_madFineTuneLObj`,
    `Papers.arxiv_2302_08263.sInf_madFineTuneLObj_le_apply`,
    `Papers.arxiv_2302_08263.exists_nearest_pretrain_param`
  - `sec:MAD_L`, `as:lowdim`, `eq:trueDecoderSol`:
    `Papers.arxiv_2302_08263.IsExactDecoderScenario`,
    `Papers.arxiv_2302_08263.isExactDecoderScenario_iff_range_subset`,
    `Papers.arxiv_2302_08263.isExactDecoderScenario_iff_exists_worstDecoderError_eq_zero`,
    `Papers.arxiv_2302_08263.IsExactDecoderScenario.decoderWidth_range_eq_zero`,
    `Papers.arxiv_2302_08263.IsExactDecoderScenario.exists_closedBall_zero_loss`,
    `Papers.arxiv_2302_08263.exists_isMinOn_closedBall_of_continuous`
  - `sec:MAD_LM`, `as:lowdimApprox`: `Papers.arxiv_2302_08263.IsApproxDecoderScenario`,
    `Papers.arxiv_2302_08263.isApproxDecoderScenario_iff_range_subset_thickening`,
    `Papers.arxiv_2302_08263.IsExactDecoderScenario.isApproxDecoderScenario`,
    `Papers.arxiv_2302_08263.decoderWidth_range_lt_iff_isApproxDecoderScenario`,
    `Papers.arxiv_2302_08263.cGap_madL_lower_bound_and_madLM_zero`,
    `Papers.arxiv_2302_08263.cGap_separation_witness`,
    `Papers.arxiv_2302_08263.isApproxDecoderScenario_nonExact_witness`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_08263

open MeasureTheory
open scoped NNReal Pointwise

/-! ### Continuous $L^2$ and $L^p$ Physics-Informed Losses -/

section ContinuousPiLossSeminormed

variable {U X Xb Fr Fb : Type*} [MeasurableSpace X] [MeasurableSpace Xb]
  [SeminormedAddCommGroup Fr] [SeminormedAddCommGroup Fb]

/-- Continuous $L^2$ physics-informed loss integrating squared interior PDE residual norm over
`μ_int` plus `w_bc`-weighted squared boundary residual norm over `μ_bc`. -/
noncomputable def piLoss (L_op : U → X → Fr) (B_op : U → Xb → Fb)
    (μ_int : Measure X) (μ_bc : Measure Xb) (w_bc : ℝ) (u : U) : ℝ :=
  (∫ x, ‖L_op u x‖ ^ 2 ∂μ_int) + w_bc * (∫ y, ‖B_op u y‖ ^ 2 ∂μ_bc)

theorem piLoss_def (L_op : U → X → Fr) (B_op : U → Xb → Fb)
    (μ_int : Measure X) (μ_bc : Measure Xb) (w_bc : ℝ) (u : U) :
    piLoss L_op B_op μ_int μ_bc w_bc u =
      (∫ x, ‖L_op u x‖ ^ 2 ∂μ_int) + w_bc * (∫ y, ‖B_op u y‖ ^ 2 ∂μ_bc) := by
  rfl

/-- Continuous $L^p$ physics-informed loss integrating `p`-th power interior and boundary residual
norms with real exponent `p : ℝ`. -/
noncomputable def piLossLp (p : ℝ) (L_op : U → X → Fr) (B_op : U → Xb → Fb)
    (μ_int : Measure X) (μ_bc : Measure Xb) (w_bc : ℝ) (u : U) : ℝ :=
  (∫ x, ‖L_op u x‖ ^ p ∂μ_int) + w_bc * (∫ y, ‖B_op u y‖ ^ p ∂μ_bc)

theorem piLossLp_def (p : ℝ) (L_op : U → X → Fr) (B_op : U → Xb → Fb)
    (μ_int : Measure X) (μ_bc : Measure Xb) (w_bc : ℝ) (u : U) :
    piLossLp p L_op B_op μ_int μ_bc w_bc u =
      (∫ x, ‖L_op u x‖ ^ p ∂μ_int) + w_bc * (∫ y, ‖B_op u y‖ ^ p ∂μ_bc) := by
  rfl

@[simp, grind =]
theorem piLossLp_two (L_op : U → X → Fr) (B_op : U → Xb → Fb)
    (μ_int : Measure X) (μ_bc : Measure Xb) (w_bc : ℝ) (u : U) :
    piLossLp (2 : ℝ) L_op B_op μ_int μ_bc w_bc u = piLoss L_op B_op μ_int μ_bc w_bc u := by
  simp [piLossLp_def, piLoss_def]

/-- For a nonnegative boundary weight `0 ≤ w_bc`, the $L^2$ physics-informed loss is nonnegative. -/
theorem piLoss_nonneg (L_op : U → X → Fr) (B_op : U → Xb → Fb)
    (μ_int : Measure X) (μ_bc : Measure Xb) {w_bc : ℝ} (hw : 0 ≤ w_bc) (u : U) :
    0 ≤ piLoss L_op B_op μ_int μ_bc w_bc u :=
  add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (mul_nonneg hw (integral_nonneg fun _ ↦ sq_nonneg _))

/-- For a nonnegative boundary weight `0 ≤ w_bc` and any exponent `p : ℝ`, the $L^p$
physics-informed loss is nonnegative. -/
theorem piLossLp_nonneg (p : ℝ) (L_op : U → X → Fr) (B_op : U → Xb → Fb)
    (μ_int : Measure X) (μ_bc : Measure Xb) {w_bc : ℝ} (hw : 0 ≤ w_bc) (u : U) :
    0 ≤ piLossLp p L_op B_op μ_int μ_bc w_bc u :=
  add_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    (mul_nonneg hw (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p))

/-- Pointwise vanishing of both interior and boundary residuals implies zero $L^2$ physics-informed
loss. -/
theorem piLoss_eq_zero_of_forall_zero {L_op : U → X → Fr} {B_op : U → Xb → Fb}
    (μ_int : Measure X) (μ_bc : Measure Xb) (w_bc : ℝ) {u : U}
    (hr : ∀ x, L_op u x = 0) (hbc : ∀ y, B_op u y = 0) :
    piLoss L_op B_op μ_int μ_bc w_bc u = 0 := by
  simp [piLoss_def, hr, hbc]

/-- For `0 < p`, pointwise vanishing of both interior and boundary residuals implies zero $L^p$
physics-informed loss. -/
theorem piLossLp_eq_zero_of_forall_zero {p : ℝ} (hp : 0 < p) {L_op : U → X → Fr}
    {B_op : U → Xb → Fb} (μ_int : Measure X) (μ_bc : Measure Xb) (w_bc : ℝ) {u : U}
    (hr : ∀ x, L_op u x = 0) (hbc : ∀ y, B_op u y = 0) :
    piLossLp p L_op B_op μ_int μ_bc w_bc u = 0 := by
  simp [piLossLp_def, hr, hbc, Real.zero_rpow hp.ne']

end ContinuousPiLossSeminormed

section ContinuousPiLossNormed

variable {U X Xb Fr Fb : Type*} [MeasurableSpace X] [MeasurableSpace Xb]
  [NormedAddCommGroup Fr] [NormedAddCommGroup Fb]

/-- Under positive boundary weight `0 < w_bc` and integrability of the squared residual norms in
normed residual spaces, `piLoss` vanishes if and only if both interior and boundary residuals vanish
almost everywhere. -/
theorem piLoss_eq_zero_iff_ae_eq_zero {L_op : U → X → Fr} {B_op : U → Xb → Fb}
    {μ_int : Measure X} {μ_bc : Measure Xb} {w_bc : ℝ} (hw : 0 < w_bc) {u : U}
    (hint : Integrable (fun x ↦ ‖L_op u x‖ ^ 2) μ_int)
    (hbc : Integrable (fun y ↦ ‖B_op u y‖ ^ 2) μ_bc) :
    piLoss L_op B_op μ_int μ_bc w_bc u = 0 ↔
      (∀ᵐ x ∂μ_int, L_op u x = 0) ∧ (∀ᵐ y ∂μ_bc, B_op u y = 0) := by
  have hI₁ : 0 ≤ ∫ x, ‖L_op u x‖ ^ 2 ∂μ_int := integral_nonneg fun _ ↦ sq_nonneg _
  have hI₂ : 0 ≤ ∫ y, ‖B_op u y‖ ^ 2 ∂μ_bc := integral_nonneg fun _ ↦ sq_nonneg _
  have hsum : piLoss L_op B_op μ_int μ_bc w_bc u = 0 ↔
      (∫ x, ‖L_op u x‖ ^ 2 ∂μ_int) = 0 ∧ (∫ y, ‖B_op u y‖ ^ 2 ∂μ_bc) = 0 := by
    rw [piLoss_def, add_eq_zero_iff_of_nonneg hI₁ (mul_nonneg hw.le hI₂), mul_eq_zero]
    exact and_congr_right' ⟨fun h ↦ h.resolve_left hw.ne', fun h ↦ Or.inr h⟩
  rw [hsum, integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint,
    integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hbc]
  simp [Filter.EventuallyEq]

end ContinuousPiLossNormed

/-! ### Monte Carlo Physics-Informed Loss and Exact Expectation Unbiasedness -/

section McPiLossSeminormed

variable {U X Xb Fr Fb : Type*} [SeminormedAddCommGroup Fr] [SeminormedAddCommGroup Fb]

/-- Empirical Monte Carlo physics-informed loss over `M_r` interior collocation points `x_r` and
`M_bc` boundary collocation points `x_bc`. -/
noncomputable def mcPiLoss (L_op : U → X → Fr) (B_op : U → Xb → Fb) (w_bc : ℝ)
    {M_r M_bc : ℕ} (x_r : Fin M_r → X) (x_bc : Fin M_bc → Xb) (u : U) : ℝ :=
  (M_r : ℝ)⁻¹ * (∑ j : Fin M_r, ‖L_op u (x_r j)‖ ^ 2) +
    w_bc * (M_bc : ℝ)⁻¹ * (∑ j : Fin M_bc, ‖B_op u (x_bc j)‖ ^ 2)

theorem mcPiLoss_def (L_op : U → X → Fr) (B_op : U → Xb → Fb) (w_bc : ℝ)
    {M_r M_bc : ℕ} (x_r : Fin M_r → X) (x_bc : Fin M_bc → Xb) (u : U) :
    mcPiLoss L_op B_op w_bc x_r x_bc u =
      (M_r : ℝ)⁻¹ * (∑ j : Fin M_r, ‖L_op u (x_r j)‖ ^ 2) +
        w_bc * (M_bc : ℝ)⁻¹ * (∑ j : Fin M_bc, ‖B_op u (x_bc j)‖ ^ 2) := by
  rfl

/-- For `0 ≤ w_bc`, the Monte Carlo physics-informed loss is nonnegative. -/
theorem mcPiLoss_nonneg (L_op : U → X → Fr) (B_op : U → Xb → Fb) {w_bc : ℝ} (hw : 0 ≤ w_bc)
    {M_r M_bc : ℕ} (x_r : Fin M_r → X) (x_bc : Fin M_bc → Xb) (u : U) :
    0 ≤ mcPiLoss L_op B_op w_bc x_r x_bc u :=
  add_nonneg
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg (mul_nonneg hw (inv_nonneg.mpr (Nat.cast_nonneg _)))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Pointwise vanishing of both interior and boundary residuals implies zero Monte Carlo
physics-informed loss on every collocation sample. -/
theorem mcPiLoss_eq_zero_of_forall_zero {L_op : U → X → Fr} {B_op : U → Xb → Fb} (w_bc : ℝ)
    {M_r M_bc : ℕ} (x_r : Fin M_r → X) (x_bc : Fin M_bc → Xb) {u : U}
    (hr : ∀ x, L_op u x = 0) (hbc : ∀ y, B_op u y = 0) :
    mcPiLoss L_op B_op w_bc x_r x_bc u = 0 := by
  simp [mcPiLoss_def, hr, hbc]

/-- **Monte Carlo Unbiasedness**: when `μ_int` and `μ_bc` are probability measures, `0 < M_r`,
`0 < M_bc`, and the squared interior and boundary residual norms are integrable, the expectation of
`mcPiLoss` under independent product sampling equals `piLoss`. -/
theorem integral_mcPiLoss_eq_piLoss [MeasurableSpace X] [MeasurableSpace Xb]
    {L_op : U → X → Fr} {B_op : U → Xb → Fb}
    {μ_int : Measure X} {μ_bc : Measure Xb}
    [IsProbabilityMeasure μ_int] [IsProbabilityMeasure μ_bc]
    (w_bc : ℝ) {M_r M_bc : ℕ} (hMr : 0 < M_r) (hMbc : 0 < M_bc) {u : U}
    (hint : Integrable (fun x ↦ ‖L_op u x‖ ^ 2) μ_int)
    (hbc : Integrable (fun y ↦ ‖B_op u y‖ ^ 2) μ_bc) :
    (∫ p : (Fin M_r → X) × (Fin M_bc → Xb), mcPiLoss L_op B_op w_bc p.1 p.2 u
      ∂(Measure.pi fun _ : Fin M_r ↦ μ_int).prod (Measure.pi fun _ : Fin M_bc ↦ μ_bc)) =
      piLoss L_op B_op μ_int μ_bc w_bc u := by
  set μR : Measure (Fin M_r → X) := Measure.pi fun _ : Fin M_r ↦ μ_int
  set μB : Measure (Fin M_bc → Xb) := Measure.pi fun _ : Fin M_bc ↦ μ_bc
  let sR : (Fin M_r → X) → ℝ := fun x_r ↦ (M_r : ℝ)⁻¹ * ∑ j : Fin M_r, ‖L_op u (x_r j)‖ ^ 2
  let sB : (Fin M_bc → Xb) → ℝ :=
    fun x_bc ↦ w_bc * (M_bc : ℝ)⁻¹ * ∑ j : Fin M_bc, ‖B_op u (x_bc j)‖ ^ 2
  have hsR_int : Integrable sR μR :=
    (integrable_finsetSum Finset.univ fun j _ ↦
      MeasureTheory.integrable_comp_eval (μ := fun _ : Fin M_r ↦ μ_int) hint).const_mul _
  have hsB_int : Integrable sB μB :=
    (integrable_finsetSum Finset.univ fun j _ ↦
      MeasureTheory.integrable_comp_eval (μ := fun _ : Fin M_bc ↦ μ_bc) hbc).const_mul _
  have hsR_eq : ∫ x_r, sR x_r ∂μR = ∫ x, ‖L_op u x‖ ^ 2 ∂μ_int := by
    simp only [sR, integral_const_mul]
    rw [integral_finsetSum Finset.univ fun j _ ↦
      MeasureTheory.integrable_comp_eval (μ := fun _ : Fin M_r ↦ μ_int) hint]
    have heval : ∀ j : Fin M_r,
        (∫ x_r, ‖L_op u (x_r j)‖ ^ 2 ∂μR) = ∫ x, ‖L_op u x‖ ^ 2 ∂μ_int := fun j ↦
      MeasureTheory.integral_comp_eval (μ := fun _ : Fin M_r ↦ μ_int) hint.aestronglyMeasurable
    rw [Finset.sum_congr rfl fun j _ ↦ heval j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hMr.ne'), one_mul]
  have hsB_eq : ∫ x_bc, sB x_bc ∂μB = w_bc * ∫ y, ‖B_op u y‖ ^ 2 ∂μ_bc := by
    simp only [sB, integral_const_mul]
    rw [integral_finsetSum Finset.univ fun j _ ↦
      MeasureTheory.integrable_comp_eval (μ := fun _ : Fin M_bc ↦ μ_bc) hbc]
    have heval : ∀ j : Fin M_bc,
        (∫ x_bc, ‖B_op u (x_bc j)‖ ^ 2 ∂μB) = ∫ y, ‖B_op u y‖ ^ 2 ∂μ_bc := fun j ↦
      MeasureTheory.integral_comp_eval (μ := fun _ : Fin M_bc ↦ μ_bc) hbc.aestronglyMeasurable
    rw [Finset.sum_congr rfl fun j _ ↦ heval j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_assoc w_bc, ← mul_assoc (M_bc : ℝ)⁻¹,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hMbc.ne'), one_mul]
  have hsplit : (fun p : (Fin M_r → X) × (Fin M_bc → Xb) ↦ mcPiLoss L_op B_op w_bc p.1 p.2 u) =
      fun p ↦ sR p.1 + sB p.2 := rfl
  rw [hsplit, integral_add (hsR_int.comp_fst μB) (hsB_int.comp_snd μR),
    integral_fun_fst sR, integral_fun_snd sB]
  simp [hsR_eq, hsB_eq, piLoss_def]

end McPiLossSeminormed

section McPiLossNormed

variable {U X Xb Fr Fb : Type*} [NormedAddCommGroup Fr] [NormedAddCommGroup Fb]

/-- Under `0 < M_r`, `0 < M_bc`, and `0 < w_bc` in normed residual spaces, `mcPiLoss` vanishes if
and only if both residuals vanish at every collocation sample point. -/
theorem mcPiLoss_eq_zero_iff (L_op : U → X → Fr) (B_op : U → Xb → Fb)
    {M_r M_bc : ℕ} (hMr : 0 < M_r) (hMbc : 0 < M_bc) {w_bc : ℝ} (hw : 0 < w_bc)
    (x_r : Fin M_r → X) (x_bc : Fin M_bc → Xb) (u : U) :
    mcPiLoss L_op B_op w_bc x_r x_bc u = 0 ↔
      (∀ j, L_op u (x_r j) = 0) ∧ (∀ j, B_op u (x_bc j) = 0) := by
  refine ⟨fun h0 ↦ ?_, fun ⟨hr, hbc⟩ ↦ by simp [mcPiLoss_def, hr, hbc]⟩
  have hSr_nn : 0 ≤ ∑ j : Fin M_r, ‖L_op u (x_r j)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSbc_nn : 0 ≤ ∑ j : Fin M_bc, ‖B_op u (x_bc j)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hMr_inv : (0 : ℝ) < (M_r : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hMr)
  have hMbc_wt : (0 : ℝ) < w_bc * (M_bc : ℝ)⁻¹ :=
    mul_pos hw (inv_pos.mpr (Nat.cast_pos.mpr hMbc))
  rw [mcPiLoss_def, add_eq_zero_iff_of_nonneg (mul_nonneg hMr_inv.le hSr_nn)
    (mul_nonneg hMbc_wt.le hSbc_nn)] at h0
  have hr_sum : (∑ j : Fin M_r, ‖L_op u (x_r j)‖ ^ 2) = 0 :=
    (mul_eq_zero.mp h0.1).resolve_left hMr_inv.ne'
  have hbc_sum : (∑ j : Fin M_bc, ‖B_op u (x_bc j)‖ ^ 2) = 0 :=
    (mul_eq_zero.mp h0.2).resolve_left hMbc_wt.ne'
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hr_sum hbc_sum
  exact ⟨fun j ↦ by simpa using hr_sum j (Finset.mem_univ j),
    fun j ↦ by simpa using hbc_sum j (Finset.mem_univ j)⟩

end McPiLossNormed

/-! ### Meta-Auto-Decoder Pre-Training, `MAD-L`, and `MAD-LM` Variational Theory -/

section VariationalObjectives

/-- Tikhonov-regularized single-task latent objective `loss (dec z) + ‖z‖ ^ 2 / σ ^ 2` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def tikhonovTaskLoss {U : Type*} {n : ℕ} (loss : U → ℝ) (σ : ℝ)
    (dec : EuclideanSpace ℝ (Fin n) → U) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  loss (dec z) + ‖z‖ ^ 2 / σ ^ 2

theorem tikhonovTaskLoss_def {U : Type*} {n : ℕ} (loss : U → ℝ) (σ : ℝ)
    (dec : EuclideanSpace ℝ (Fin n) → U) (z : EuclideanSpace ℝ (Fin n)) :
    tikhonovTaskLoss loss σ dec z = loss (dec z) + ‖z‖ ^ 2 / σ ^ 2 := by
  rfl

/-- Nonnegativity of `tikhonovTaskLoss` whenever the underlying task loss `loss` is nonnegative. -/
theorem tikhonovTaskLoss_nonneg {U : Type*} {n : ℕ} {loss : U → ℝ} (hloss : ∀ u, 0 ≤ loss u)
    (σ : ℝ) (dec : EuclideanSpace ℝ (Fin n) → U) (z : EuclideanSpace ℝ (Fin n)) :
    0 ≤ tikhonovTaskLoss loss σ dec z :=
  add_nonneg (hloss (dec z)) (div_nonneg (sq_nonneg ‖z‖) (sq_nonneg σ))

@[simp, grind =]
theorem tikhonovTaskLoss_zero {U : Type*} {n : ℕ} (loss : U → ℝ) (σ : ℝ)
    (dec : EuclideanSpace ℝ (Fin n) → U) :
    tikhonovTaskLoss loss σ dec 0 = loss (dec 0) := by
  simp [tikhonovTaskLoss_def]

/-- Multi-task Meta-Auto-Decoder pre-training objective summing `tikhonovTaskLoss` across `N`
sampled tasks for shared network parameters `θ : Θ` and task-specific latent vectors `z i`. -/
noncomputable def madPretrainObj {Θ U : Type*} {N n : ℕ} (loss : Fin N → U → ℝ) (σ : ℝ)
    (ansatz : Θ → EuclideanSpace ℝ (Fin n) → U) (θ : Θ)
    (z : Fin N → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin N, tikhonovTaskLoss (loss i) σ (ansatz θ) (z i)

theorem madPretrainObj_def {Θ U : Type*} {N n : ℕ} (loss : Fin N → U → ℝ) (σ : ℝ)
    (ansatz : Θ → EuclideanSpace ℝ (Fin n) → U) (θ : Θ)
    (z : Fin N → EuclideanSpace ℝ (Fin n)) :
    madPretrainObj loss σ ansatz θ z =
      ∑ i : Fin N, tikhonovTaskLoss (loss i) σ (ansatz θ) (z i) := by
  rfl

/-- Nonnegativity of `madPretrainObj` when every task loss `loss i` is nonnegative. -/
theorem madPretrainObj_nonneg {Θ U : Type*} {N n : ℕ} {loss : Fin N → U → ℝ}
    (hloss : ∀ i u, 0 ≤ loss i u) (σ : ℝ) (ansatz : Θ → EuclideanSpace ℝ (Fin n) → U)
    (θ : Θ) (z : Fin N → EuclideanSpace ℝ (Fin n)) :
    0 ≤ madPretrainObj loss σ ansatz θ z :=
  Finset.sum_nonneg fun i _ ↦ tikhonovTaskLoss_nonneg (hloss i) σ (ansatz θ) (z i)

/-- `MAD-L` online fine-tuning objective minimizing over latent vectors `z` while holding the
pre-trained network parameter `θ_star : Θ` fixed. -/
noncomputable def madFineTuneLObj {Θ U : Type*} {n : ℕ} (loss : U → ℝ) (σ : ℝ)
    (ansatz : Θ → EuclideanSpace ℝ (Fin n) → U) (θ_star : Θ)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  tikhonovTaskLoss loss σ (ansatz θ_star) z

theorem madFineTuneLObj_def {Θ U : Type*} {n : ℕ} (loss : U → ℝ) (σ : ℝ)
    (ansatz : Θ → EuclideanSpace ℝ (Fin n) → U) (θ_star : Θ)
    (z : EuclideanSpace ℝ (Fin n)) :
    madFineTuneLObj loss σ ansatz θ_star z = tikhonovTaskLoss loss σ (ansatz θ_star) z := by
  rfl

/-- `MAD-LM` online fine-tuning objective jointly optimizing model parameters `θ : Θ` and latent
vector `z : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def madFineTuneLMObj {Θ U : Type*} {n : ℕ} (loss : U → ℝ) (σ : ℝ)
    (ansatz : Θ → EuclideanSpace ℝ (Fin n) → U) (θ : Θ)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  tikhonovTaskLoss loss σ (ansatz θ) z

theorem madFineTuneLMObj_def {Θ U : Type*} {n : ℕ} (loss : U → ℝ) (σ : ℝ)
    (ansatz : Θ → EuclideanSpace ℝ (Fin n) → U) (θ : Θ)
    (z : EuclideanSpace ℝ (Fin n)) :
    madFineTuneLMObj loss σ ansatz θ z = tikhonovTaskLoss loss σ (ansatz θ) z := by
  rfl

private lemma bddBelow_range_tikhonovTaskLoss {U : Type*} {n : ℕ} {loss : U → ℝ}
    (hloss : ∀ u, 0 ≤ loss u) (σ : ℝ) (dec : EuclideanSpace ℝ (Fin n) → U) :
    BddBelow (Set.range (tikhonovTaskLoss loss σ dec)) :=
  ⟨0, by rintro _ ⟨z, rfl⟩; exact tikhonovTaskLoss_nonneg hloss σ dec z⟩

private lemma sInf_madPretrainObj_fixed_theta {Θ U : Type*} {N n : ℕ} {loss : Fin N → U → ℝ}
    (hloss : ∀ i u, 0 ≤ loss i u) (σ : ℝ) (ansatz : Θ → EuclideanSpace ℝ (Fin n) → U) (θ : Θ) :
    sInf (Set.range (madPretrainObj loss σ ansatz θ)) =
      ∑ i : Fin N, sInf (Set.range (tikhonovTaskLoss (loss i) σ (ansatz θ))) := by
  classical
  have hbdd_sum : BddBelow (Set.range (madPretrainObj loss σ ansatz θ)) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; exact madPretrainObj_nonneg hloss σ ansatz θ z⟩
  have hne_sum : (Set.range (madPretrainObj loss σ ansatz θ)).Nonempty := Set.range_nonempty _
  refine le_antisymm ?_ ?_
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · have hzero : Set.range (madPretrainObj loss σ ansatz θ) = {0} := by
        ext r
        simp [madPretrainObj_def, eq_comm]
      simp [hzero]
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hδ : 0 < ε / N := div_pos hε hNpos
      have hex : ∀ i : Fin N, ∃ w : EuclideanSpace ℝ (Fin n),
          tikhonovTaskLoss (loss i) σ (ansatz θ) w <
            sInf (Set.range (tikhonovTaskLoss (loss i) σ (ansatz θ))) + ε / N := fun i ↦ by
        obtain ⟨_, ⟨w, rfl⟩, hw⟩ :=
          (csInf_lt_iff (bddBelow_range_tikhonovTaskLoss (hloss i) σ (ansatz θ))
            (Set.range_nonempty _)).mp (lt_add_of_pos_right _ hδ)
        exact ⟨w, hw⟩
      choose z hz using hex
      calc
        sInf (Set.range (madPretrainObj loss σ ansatz θ))
            ≤ madPretrainObj loss σ ansatz θ z := csInf_le hbdd_sum ⟨z, rfl⟩
        _ ≤ ∑ i : Fin N,
              (sInf (Set.range (tikhonovTaskLoss (loss i) σ (ansatz θ))) + ε / N) :=
          Finset.sum_le_sum fun i _ ↦ (hz i).le
        _ = (∑ i : Fin N, sInf (Set.range (tikhonovTaskLoss (loss i) σ (ansatz θ)))) + ε := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_div_cancel₀ ε hNpos.ne']
  · refine le_csInf hne_sum ?_
    rintro _ ⟨z, rfl⟩
    exact Finset.sum_le_sum fun i _ ↦
      csInf_le (bddBelow_range_tikhonovTaskLoss (hloss i) σ (ansatz θ)) ⟨z i, rfl⟩

/-- **Pre-training taskwise latent decoupling**: for nonnegative task losses on a nonempty parameter
space `Θ`, joint infimization of `madPretrainObj` over `(θ, z)` equals infimization over `θ` of the
sum of independent per-task latent infima. -/
theorem sInf_madPretrainObj_eq_sInf_sum {Θ U : Type*} [Nonempty Θ] {N n : ℕ}
    {loss : Fin N → U → ℝ} (hloss : ∀ i u, 0 ≤ loss i u) (σ : ℝ)
    (ansatz : Θ → EuclideanSpace ℝ (Fin n) → U) :
    sInf (Set.range fun p : Θ × (Fin N → EuclideanSpace ℝ (Fin n)) ↦
        madPretrainObj loss σ ansatz p.1 p.2) =
      sInf (Set.range fun θ : Θ ↦
        ∑ i : Fin N, sInf (Set.range (tikhonovTaskLoss (loss i) σ (ansatz θ)))) := by
  let A := Set.range fun p : Θ × (Fin N → EuclideanSpace ℝ (Fin n)) ↦
    madPretrainObj loss σ ansatz p.1 p.2
  let B := Set.range fun θ : Θ ↦
    ∑ i : Fin N, sInf (Set.range (tikhonovTaskLoss (loss i) σ (ansatz θ)))
  have hA_bdd : BddBelow A :=
    ⟨0, by rintro _ ⟨p, rfl⟩; exact madPretrainObj_nonneg hloss σ ansatz p.1 p.2⟩
  have hB_bdd : BddBelow B := ⟨0, by
    rintro _ ⟨θ, rfl⟩
    exact Finset.sum_nonneg fun i _ ↦
      Real.sInf_nonneg (by rintro _ ⟨w, rfl⟩; exact tikhonovTaskLoss_nonneg (hloss i) σ _ w)⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨θ, rfl⟩
    dsimp only
    rw [← sInf_madPretrainObj_fixed_theta hloss σ ansatz θ]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨z, rfl⟩
    exact csInf_le hA_bdd ⟨(θ, z), rfl⟩
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨⟨θ, z⟩, rfl⟩
    refine (csInf_le hB_bdd ⟨θ, rfl⟩).trans ?_
    exact Finset.sum_le_sum fun i _ ↦
      csInf_le (bddBelow_range_tikhonovTaskLoss (hloss i) σ (ansatz θ)) ⟨z i, rfl⟩

/-- Empirical `(N : ℝ)⁻¹`-normalized pre-training latent decoupling: joint infimization of the
task-averaged pre-training objective equals infimization over `θ` of the task-averaged per-task
latent infima. -/
theorem sInf_inv_mul_madPretrainObj_eq_sInf_inv_mul_sum {Θ U : Type*} [Nonempty Θ] {N n : ℕ}
    {loss : Fin N → U → ℝ} (hloss : ∀ i u, 0 ≤ loss i u) (σ : ℝ)
    (ansatz : Θ → EuclideanSpace ℝ (Fin n) → U) :
    sInf (Set.range fun p : Θ × (Fin N → EuclideanSpace ℝ (Fin n)) ↦
        (N : ℝ)⁻¹ * madPretrainObj loss σ ansatz p.1 p.2) =
      sInf (Set.range fun θ : Θ ↦
        (N : ℝ)⁻¹ * ∑ i : Fin N, sInf (Set.range (tikhonovTaskLoss (loss i) σ (ansatz θ)))) := by
  have hc : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  have hsmul₁ : (N : ℝ)⁻¹ • (Set.range fun p : Θ × (Fin N → EuclideanSpace ℝ (Fin n)) ↦
      madPretrainObj loss σ ansatz p.1 p.2) =
      Set.range fun p : Θ × (Fin N → EuclideanSpace ℝ (Fin n)) ↦
        (N : ℝ)⁻¹ * madPretrainObj loss σ ansatz p.1 p.2 := by
    ext r
    simp [Set.mem_smul_set]
  have hsmul₂ : (N : ℝ)⁻¹ • (Set.range fun θ : Θ ↦
      ∑ i : Fin N, sInf (Set.range (tikhonovTaskLoss (loss i) σ (ansatz θ)))) =
      Set.range fun θ : Θ ↦
        (N : ℝ)⁻¹ * ∑ i : Fin N, sInf (Set.range (tikhonovTaskLoss (loss i) σ (ansatz θ))) := by
    ext r
    simp [Set.mem_smul_set]
  rw [← hsmul₁, ← hsmul₂, Real.sInf_smul_of_nonneg hc, Real.sInf_smul_of_nonneg hc,
    sInf_madPretrainObj_eq_sInf_sum hloss σ ansatz]

/-- **Constrained decoder minimizer existence**: if `loss ∘ D` is continuous on
`EuclideanSpace ℝ (Fin n)`, then `loss ∘ D` attains its minimum over `Metric.closedBall 0 1`. -/
theorem exists_isMinOn_closedBall_of_continuous {U : Type*} {n : ℕ}
    {D : EuclideanSpace ℝ (Fin n) → U} {loss : U → ℝ} (hcont : Continuous (loss ∘ D)) :
    ∃ z_opt ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      IsMinOn (loss ∘ D) (Metric.closedBall 0 1) z_opt :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hcont.continuousOn

/-- **Coercive Tikhonov global minimizer existence and latent norm bound**: if `σ ≠ 0`, `loss` is
nonnegative, and `loss ∘ dec` is continuous, then `tikhonovTaskLoss loss σ dec` attains a global
minimum on `EuclideanSpace ℝ (Fin n)` at some `z_star` satisfying
`‖z_star‖ ^ 2 ≤ σ ^ 2 * loss (dec 0)`. -/
theorem exists_isMin_tikhonovTaskLoss {U : Type*} {n : ℕ} {loss : U → ℝ} {σ : ℝ} (hσ : σ ≠ 0)
    (hloss : ∀ u, 0 ≤ loss u) {dec : EuclideanSpace ℝ (Fin n) → U}
    (hcont : Continuous (loss ∘ dec)) :
    ∃ z_star : EuclideanSpace ℝ (Fin n),
      (∀ z, tikhonovTaskLoss loss σ dec z_star ≤ tikhonovTaskLoss loss σ dec z) ∧
        ‖z_star‖ ^ 2 ≤ σ ^ 2 * loss (dec 0) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  set R : ℝ := Real.sqrt (σ ^ 2 * loss (dec 0))
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hF_cont : Continuous (tikhonovTaskLoss loss σ dec) := by
    have hpen : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2 / σ ^ 2) :=
      (continuous_norm.pow 2).div_const (σ ^ 2)
    exact hcont.add hpen
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.closedBall 0 R :=
    Metric.mem_closedBall_self hR_nn
  obtain ⟨z_star, hz_mem, hmin⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_isMinOn
      ⟨0, h0_mem⟩ hF_cont.continuousOn
  have hz_le_zero : tikhonovTaskLoss loss σ dec z_star ≤ loss (dec 0) := by
    simpa [tikhonovTaskLoss_zero] using isMinOn_iff.mp hmin 0 h0_mem
  refine ⟨z_star, fun z ↦ ?_, ?_⟩
  · by_cases hz : z ∈ Metric.closedBall 0 R
    · exact isMinOn_iff.mp hmin z hz
    · have hnorm_gt : R < ‖z‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hsq_gt : σ ^ 2 * loss (dec 0) < ‖z‖ ^ 2 := by
        have hR2 : R ^ 2 = σ ^ 2 * loss (dec 0) :=
          Real.sq_sqrt (mul_nonneg hσ2.le (hloss (dec 0)))
        nlinarith [mul_self_lt_mul_self hR_nn hnorm_gt]
      have hdiv_gt : loss (dec 0) < ‖z‖ ^ 2 / σ ^ 2 := by
        rw [lt_div_iff₀ hσ2, mul_comm]
        exact hsq_gt
      have hpen_le : ‖z‖ ^ 2 / σ ^ 2 ≤ tikhonovTaskLoss loss σ dec z :=
        le_add_of_nonneg_left (hloss (dec z))
      exact hz_le_zero.trans (hdiv_gt.le.trans hpen_le)
  · have hdiv_le : ‖z_star‖ ^ 2 / σ ^ 2 ≤ loss (dec 0) :=
      (le_add_of_nonneg_left (hloss (dec z_star))).trans hz_le_zero
    rw [div_le_iff₀ hσ2] at hdiv_le
    linarith

/-- **Variational dominance (`MAD-LM ≤ MAD-L`)**: for nonnegative `loss`, joint fine-tuning over
`(θ, z)` achieves an infimum objective at most that of latent-only fine-tuning at any `θ_star`. -/
theorem sInf_madFineTuneLMObj_le_sInf_madFineTuneLObj {Θ U : Type*} {n : ℕ} {loss : U → ℝ}
    (hloss : ∀ u, 0 ≤ loss u) (σ : ℝ) (ansatz : Θ → EuclideanSpace ℝ (Fin n) → U)
    (θ_star : Θ) :
    sInf (Set.range fun p : Θ × EuclideanSpace ℝ (Fin n) ↦
        madFineTuneLMObj loss σ ansatz p.1 p.2) ≤
      sInf (Set.range (madFineTuneLObj loss σ ansatz θ_star)) := by
  have hbdd : BddBelow (Set.range fun p : Θ × EuclideanSpace ℝ (Fin n) ↦
      madFineTuneLMObj loss σ ansatz p.1 p.2) :=
    ⟨0, by rintro _ ⟨p, rfl⟩; exact tikhonovTaskLoss_nonneg hloss σ (ansatz p.1) p.2⟩
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨z, rfl⟩
  exact csInf_le hbdd ⟨(θ_star, z), rfl⟩

/-- **Initialization upper bound (`MAD-L ≤ initial latent state`)**: for nonnegative `loss`, the
`MAD-L` fine-tuning infimum at `θ_star` is bounded above by the objective at any initial latent
vector `z_init`. -/
theorem sInf_madFineTuneLObj_le_apply {Θ U : Type*} {n : ℕ} {loss : U → ℝ}
    (hloss : ∀ u, 0 ≤ loss u) (σ : ℝ) (ansatz : Θ → EuclideanSpace ℝ (Fin n) → U)
    (θ_star : Θ) (z_init : EuclideanSpace ℝ (Fin n)) :
    sInf (Set.range (madFineTuneLObj loss σ ansatz θ_star)) ≤
      madFineTuneLObj loss σ ansatz θ_star z_init :=
  csInf_le (bddBelow_range_tikhonovTaskLoss hloss σ (ansatz θ_star)) ⟨z_init, rfl⟩

/-- **Nearest pre-training parameter existence**: in any pseudometric PDE parameter space `A`, a
nonempty finite sample `η_sample : Fin N → A` (`0 < N`) contains an index `i₀` minimizing distance
to `η_new`. -/
theorem exists_nearest_pretrain_param {A : Type*} [PseudoMetricSpace A] {N : ℕ} (hN : 0 < N)
    (η_sample : Fin N → A) (η_new : A) :
    ∃ i₀ : Fin N, ∀ i : Fin N, dist (η_sample i₀) η_new ≤ dist (η_sample i) η_new := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_min_image Finset.univ (fun i ↦ dist (η_sample i) η_new) Finset.univ_nonempty
  exact ⟨i₀, fun i ↦ hi₀ i (Finset.mem_univ i)⟩

end VariationalObjectives

/-! ### Manifold Learning Scenarios 1 and 2 and the $c$-Gap Separation -/

section ManifoldScenarios

/-- **Exact decoder manifold scenario**: there exists an `l`-Lipschitz decoder
`D : EuclideanSpace ℝ (Fin n) → U` such that every target solution `G η` has zero distance to some
latent vector in `Metric.closedBall 0 1`. -/
def IsExactDecoderScenario {A U : Type*} [PseudoMetricSpace U] (G : A → U) (n : ℕ)
    (l : ℝ≥0) : Prop :=
  ∃ D : EuclideanSpace ℝ (Fin n) → U, LipschitzWith l D ∧
    ∀ η : A, ∃ z ∈ Metric.closedBall 0 1, dist (G η) (D z) = 0

theorem isExactDecoderScenario_def {A U : Type*} [PseudoMetricSpace U] (G : A → U) (n : ℕ)
    (l : ℝ≥0) :
    IsExactDecoderScenario G n l ↔
      ∃ D : EuclideanSpace ℝ (Fin n) → U, LipschitzWith l D ∧
        ∀ η : A, ∃ z ∈ Metric.closedBall 0 1, dist (G η) (D z) = 0 :=
  Iff.rfl

/-- In a metric space `U`, `IsExactDecoderScenario G n l` holds if and only if `Set.range G` is
contained in the unit-ball image `D '' Metric.closedBall 0 1` of an `l`-Lipschitz decoder `D`. -/
theorem isExactDecoderScenario_iff_range_subset {A U : Type*} [MetricSpace U] (G : A → U)
    (n : ℕ) (l : ℝ≥0) :
    IsExactDecoderScenario G n l ↔
      ∃ D : EuclideanSpace ℝ (Fin n) → U, LipschitzWith l D ∧
        Set.range G ⊆ D '' Metric.closedBall 0 1 := by
  rw [isExactDecoderScenario_def]
  refine exists_congr fun D ↦ and_congr_right fun _ ↦ ?_
  rw [Set.range_subset_iff]
  refine forall_congr' fun η ↦ ?_
  simp only [Set.mem_image, dist_eq_zero, eq_comm]

/-- In a metric space `U` when `Set.range G` is bounded, `IsExactDecoderScenario G n l` holds if
and only if an `l`-Lipschitz decoder achieves `Metric.worstDecoderError (Set.range G) D = 0`. -/
theorem isExactDecoderScenario_iff_exists_worstDecoderError_eq_zero {A U : Type*} [MetricSpace U]
    {G : A → U} (hG : Bornology.IsBounded (Set.range G)) (n : ℕ) (l : ℝ≥0) :
    IsExactDecoderScenario G n l ↔
      ∃ D : EuclideanSpace ℝ (Fin n) → U, LipschitzWith l D ∧
        Metric.worstDecoderError (Set.range G) D = 0 := by
  rw [isExactDecoderScenario_iff_range_subset,
    (Metric.exists_lipschitzWith_worstDecoderError_eq_zero_iff hG n l).symm]

/-- Under `IsExactDecoderScenario G n l`, the $(n, l)$-decoder width of the solution set
`Set.range G` vanishes. -/
theorem IsExactDecoderScenario.decoderWidth_range_eq_zero {A U : Type*} [PseudoMetricSpace U]
    {G : A → U} {n : ℕ} {l : ℝ≥0} (h : IsExactDecoderScenario G n l) :
    Metric.decoderWidth (Set.range G) n l = 0 := by
  obtain ⟨D, hD, hcov⟩ := h
  refine le_antisymm (Metric.decoderWidth_le_of_forall_infDist_le hD le_rfl ?_)
    (Metric.decoderWidth_nonneg (Set.range G) n l)
  rintro _ ⟨η, rfl⟩
  obtain ⟨z, hz, hdist⟩ := hcov η
  have hmem : D z ∈ D '' Metric.closedBall 0 1 := ⟨z, hz, rfl⟩
  exact (Metric.infDist_le_dist_of_mem hmem).trans_eq hdist

/-- In a metric space `U`, if `IsExactDecoderScenario G n l` holds and `loss : U → ℝ` is
nonnegative with `loss (G η) = 0`, then an `l`-Lipschitz decoder `D` admits a unit-ball minimizer
`z_opt ∈ Metric.closedBall 0 1` of `loss ∘ D` achieving `loss (D z_opt) = 0`. -/
theorem IsExactDecoderScenario.exists_closedBall_zero_loss {A U : Type*} [MetricSpace U]
    {G : A → U} {n : ℕ} {l : ℝ≥0} (h : IsExactDecoderScenario G n l) {loss : U → ℝ}
    (hloss : ∀ u, 0 ≤ loss u) {η : A} (hη : loss (G η) = 0) :
    ∃ D : EuclideanSpace ℝ (Fin n) → U, LipschitzWith l D ∧
      ∃ z_opt ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        IsMinOn (loss ∘ D) (Metric.closedBall 0 1) z_opt ∧ loss (D z_opt) = 0 := by
  obtain ⟨D, hD, hsub⟩ := (isExactDecoderScenario_iff_range_subset G n l).mp h
  obtain ⟨z_opt, hz_opt, hDz⟩ := hsub ⟨η, rfl⟩
  have hloss_opt : loss (D z_opt) = 0 := by rw [hDz, hη]
  refine ⟨D, hD, z_opt, hz_opt, ?_, hloss_opt⟩
  rw [isMinOn_iff]
  intro z _
  simp only [Function.comp_apply, hloss_opt]
  exact hloss (D z)

/-- **Approximate decoder manifold scenario**: there exists an `l`-Lipschitz decoder
`D : EuclideanSpace ℝ (Fin n) → U` such that every target solution `G η` lies at distance strictly
less than `c` from `D '' Metric.closedBall 0 1`. -/
def IsApproxDecoderScenario {A U : Type*} [PseudoMetricSpace U] (G : A → U) (n : ℕ)
    (l : ℝ≥0) (c : ℝ) : Prop :=
  ∃ D : EuclideanSpace ℝ (Fin n) → U, LipschitzWith l D ∧
    ∀ η : A, Metric.infDist (G η) (D '' Metric.closedBall 0 1) < c

theorem isApproxDecoderScenario_def {A U : Type*} [PseudoMetricSpace U] (G : A → U) (n : ℕ)
    (l : ℝ≥0) (c : ℝ) :
    IsApproxDecoderScenario G n l c ↔
      ∃ D : EuclideanSpace ℝ (Fin n) → U, LipschitzWith l D ∧
        ∀ η : A, Metric.infDist (G η) (D '' Metric.closedBall 0 1) < c :=
  Iff.rfl

/-- `IsApproxDecoderScenario G n l c` holds if and only if `Set.range G` is contained in the open
`c`-thickening `Metric.thickening c (D '' Metric.closedBall 0 1)` of an `l`-Lipschitz decoder `D`.
-/
theorem isApproxDecoderScenario_iff_range_subset_thickening {A U : Type*} [PseudoMetricSpace U]
    (G : A → U) (n : ℕ) (l : ℝ≥0) (c : ℝ) :
    IsApproxDecoderScenario G n l c ↔
      ∃ D : EuclideanSpace ℝ (Fin n) → U, LipschitzWith l D ∧
        Set.range G ⊆ Metric.thickening c (D '' Metric.closedBall 0 1) := by
  rw [isApproxDecoderScenario_def]
  refine exists_congr fun D ↦ and_congr_right fun _ ↦ ?_
  rw [← Metric.forall_infDist_image_closedBall_lt_iff_subset_thickening, Set.forall_mem_range]

/-- Every exact decoder scenario is an approximate decoder scenario for any tolerance `0 < c`. -/
theorem IsExactDecoderScenario.isApproxDecoderScenario {A U : Type*} [PseudoMetricSpace U]
    {G : A → U} {n : ℕ} {l : ℝ≥0} (h : IsExactDecoderScenario G n l) {c : ℝ} (hc : 0 < c) :
    IsApproxDecoderScenario G n l c := by
  obtain ⟨D, hD, hcov⟩ := h
  refine ⟨D, hD, fun η ↦ ?_⟩
  obtain ⟨z, hz, hdist⟩ := hcov η
  have hmem : D z ∈ D '' Metric.closedBall 0 1 := ⟨z, hz, rfl⟩
  exact ((Metric.infDist_le_dist_of_mem hmem).trans_eq hdist).trans_lt hc

/-- **Standing-compactness decoder-width characterization**: when the solution manifold
`Set.range G` is compact in a nonempty pseudometric space `U` and `0 < c`,
`Metric.decoderWidth (Set.range G) n l < c` holds if and only if `IsApproxDecoderScenario G n l c`
holds. -/
theorem decoderWidth_range_lt_iff_isApproxDecoderScenario {A U : Type*} [PseudoMetricSpace U]
    [Nonempty U] {G : A → U} (hK : IsCompact (Set.range G)) (n : ℕ) (l : ℝ≥0) {c : ℝ}
    (hc : 0 < c) :
    Metric.decoderWidth (Set.range G) n l < c ↔ IsApproxDecoderScenario G n l c := by
  rw [Metric.decoderWidth_lt_iff_subset_thickening_of_isCompact hK hc,
    isApproxDecoderScenario_iff_range_subset_thickening]

/-- **Formal $c$-gap separation between `MAD-L` and `MAD-LM`**: if `u_target` lies at distance at
least `γ` from the frozen pre-trained unit-ball trial manifold
`ansatz θ_star '' Metric.closedBall 0 1`, then every unit-ball latent vector `z` incurs residual
error `γ ≤ dist u_target (ansatz θ_star z)` under `MAD-L`, whereas if `u_target` is representable
as `ansatz θ_new z_new` with `loss u_target = 0`, joint parameter-and-latent adaptation (`MAD-LM`)
achieves both zero distance and zero loss. -/
theorem cGap_madL_lower_bound_and_madLM_zero {Θ U : Type*} [PseudoMetricSpace U] {n : ℕ}
    {ansatz : Θ → EuclideanSpace ℝ (Fin n) → U} {θ_star : Θ} {u_target : U} {loss : U → ℝ}
    {γ : ℝ} (hgap : γ ≤ Metric.infDist u_target (ansatz θ_star '' Metric.closedBall 0 1))
    (hexpr : ∃ (θ_new : Θ) (z_new : EuclideanSpace ℝ (Fin n)), ansatz θ_new z_new = u_target)
    (hloss : loss u_target = 0) :
    (∀ z ∈ Metric.closedBall 0 1, γ ≤ dist u_target (ansatz θ_star z)) ∧
      ∃ (θ_new : Θ) (z_new : EuclideanSpace ℝ (Fin n)),
        dist u_target (ansatz θ_new z_new) = 0 ∧ loss (ansatz θ_new z_new) = 0 := by
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · have hmem : ansatz θ_star z ∈ ansatz θ_star '' Metric.closedBall 0 1 := ⟨z, hz, rfl⟩
    exact hgap.trans (Metric.infDist_le_dist_of_mem hmem)
  · obtain ⟨θ_new, z_new, heq⟩ := hexpr
    exact ⟨θ_new, z_new, by simp [heq], by simp [heq, hloss]⟩

/-- Non-degenerate witness for `cGap_madL_lower_bound_and_madLM_zero` on
`EuclideanSpace ℝ (Fin 2)` with `n = 1`, `Θ = ℝ`, `ansatz θ z = WithLp.toLp 2 ![z 0, θ]`,
frozen parameter `θ_star = 0`, target `u_target = WithLp.toLp 2 ![0, 1]`, squared-error loss
`loss u = ‖u - u_target‖ ^ 2`, and gap `γ = 1`. -/
theorem cGap_separation_witness :
    let ansatz : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
      fun θ z ↦ WithLp.toLp 2 ![z 0, θ]
    let u_target : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let loss : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ ‖u - u_target‖ ^ 2
    (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
        (1 : ℝ) ≤ dist u_target (ansatz 0 z)) ∧
      ∃ (θ_new : ℝ) (z_new : EuclideanSpace ℝ (Fin 1)),
        dist u_target (ansatz θ_new z_new) = 0 ∧ loss (ansatz θ_new z_new) = 0 := by
  intro ansatz u_target loss
  have hne : (ansatz 0 '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).Nonempty :=
    ⟨ansatz 0 0, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  have hgap : (1 : ℝ) ≤ Metric.infDist u_target (ansatz 0 '' Metric.closedBall 0 1) := by
    refine (Metric.le_infDist hne).mpr ?_
    rintro _ ⟨z, -, rfl⟩
    rw [dist_eq_norm]
    simpa [u_target, ansatz] using PiLp.norm_apply_le (u_target - ansatz 0 z) (1 : Fin 2)
  have hexpr : ∃ (θ_new : ℝ) (z_new : EuclideanSpace ℝ (Fin 1)), ansatz θ_new z_new = u_target := by
    refine ⟨1, 0, ?_⟩
    ext i
    fin_cases i <;> simp [ansatz, u_target]
  exact cGap_madL_lower_bound_and_madLM_zero hgap hexpr (by simp [loss])

/-- Non-degenerate witness for `IsApproxDecoderScenario` and
`decoderWidth_range_lt_iff_isApproxDecoderScenario` on the parabolic arc
`G t = WithLp.toLp 2 ![t.1, t.1 ^ 2]` (`t ∈ [-1, 1]`) with latent dimension `n = 1`, Lipschitz
constant `l = 1 / 2`, and approximation tolerance `c = 3 / 2`, strictly separating the approximate
scenario from the exact scenario (`0 < Metric.decoderWidth (Set.range G) 1 (1 / 2)`). -/
theorem isApproxDecoderScenario_nonExact_witness :
    let G : Set.Icc (-1 : ℝ) 1 → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ WithLp.toLp 2 ![t.1, t.1 ^ 2]
    0 < Metric.decoderWidth (Set.range G) 1 (1 / 2) ∧
      IsApproxDecoderScenario G 1 (1 / 2) (3 / 2) := by
  intro G
  have hrange : Set.range G = Metric.parabolicArc := by
    rw [Metric.parabolicArc_def]
    ext u
    simp [G]
  have hK : IsCompact (Set.range G) := hrange ▸ Metric.isCompact_parabolicArc
  have hB : Bornology.IsBounded (Set.range G) := hK.isBounded
  have hpos : 0 < Metric.decoderWidth (Set.range G) 1 (1 / 2) := by
    have hhalf : (1 / 2 : ℝ) ≤ Metric.decoderWidth (Set.range G) 1 (1 / 2) := by
      rw [Metric.le_decoderWidth_iff hB]
      intro D hD
      have hbdd := Metric.bddAbove_image_infDist_closedBall_of_isBounded hB D
      let pL : Set.Icc (-1 : ℝ) 1 := ⟨-1, by norm_num⟩
      let pR : Set.Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
      obtain ⟨zL, hzL, hdistL⟩ := Metric.exists_mem_closedBall_dist_eq_infDist hD.continuous (G pL)
      obtain ⟨zR, hzR, hdistR⟩ := Metric.exists_mem_closedBall_dist_eq_infDist hD.continuous (G pR)
      have hL_le := hdistL.le.trans (Metric.infDist_le_worstDecoderError hbdd ⟨pL, rfl⟩)
      have hR_le := hdistR.le.trans (Metric.infDist_le_worstDecoderError hbdd ⟨pR, rfl⟩)
      have hz_dist : dist zL zR ≤ 2 := by
        linarith [dist_triangle_right zL zR 0, Metric.mem_closedBall.mp hzL,
          Metric.mem_closedBall.mp hzR]
      have hDz : dist (D zL) (D zR) ≤ 1 := by
        have hmul : dist (D zL) (D zR) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist zL zR :=
          hD.dist_le_mul zL zR
        norm_num at hmul
        linarith
      have hLR : (2 : ℝ) ≤ dist (G pL) (G pR) := by
        rw [dist_eq_norm]
        have h0 := PiLp.norm_apply_le (G pL - G pR) (0 : Fin 2)
        have hval : ‖(G pL - G pR) (0 : Fin 2)‖ = 2 := by simp [G, pL, pR]; norm_num
        linarith
      linarith [dist_triangle4 (G pL) (D zL) (D zR) (G pR), dist_comm (G pR) (D zR)]
    linarith
  have hlt : Metric.decoderWidth (Set.range G) 1 (1 / 2) < 3 / 2 := by
    let c₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, (1 / 2 : ℝ)]
    have hD₀ : LipschitzWith (1 / 2 : ℝ≥0) (fun _ : EuclideanSpace ℝ (Fin 1) ↦ c₀) :=
      (LipschitzWith.const c₀).weaken (by positivity)
    have hle : Metric.decoderWidth (Set.range G) 1 (1 / 2) ≤ 5 / 4 := by
      refine Metric.decoderWidth_le_of_forall_infDist_le hD₀ (by norm_num) ?_
      rintro _ ⟨t, rfl⟩
      have hmem : c₀ ∈ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ c₀) '' Metric.closedBall 0 1 :=
        ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩
      refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have ht : t.1 ^ 2 ≤ 1 := by nlinarith [t.2.1, t.2.2]
      have hsq : ∑ i : Fin 2, ‖(G t - c₀) i‖ ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
        simp only [Fin.sum_univ_two, G, c₀, PiLp.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg t.1]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num))
    linarith
  exact ⟨hpos,
    (decoderWidth_range_lt_iff_isApproxDecoderScenario hK 1 (1 / 2) (by norm_num)).mp hlt⟩

end ManifoldScenarios

end Papers.arxiv_2302_08263
