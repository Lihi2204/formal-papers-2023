module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dixi Wang, Cheng Yu, "Learning operators
   for identifying weak solutions to the Navier-Stokes equations", arXiv:2306.10685,
   https://arxiv.org/abs/2306.10685. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2306_10685.Defs

import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Variance

/-!
# Empirical Projection Errors and Neural Network Approximation (`arXiv:2306.10685`)

This module formalizes Lemmas 3.4 and 3.5 (`lop83.tex:1050-1190`) of Dixi Wang and Cheng Yu,
*"Learning operators for identifying weak solutions to the Navier-Stokes equations"*
(`arXiv:2306.10685`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Lemma 3.4 (`lemma:empirical proj`, `lop83.tex:1050-1055`)**: since the Stokes and `Y`
   projections `projH` and `projY` use deterministic Hilbert bases independent of the training
   sample, the empirical projection errors `empProjErrH` and `empProjErrY` are unbiased
   estimators of `projErrH` and `projErrY` (`integral_empProjErrH_eq`, `integral_empProjErrY_eq`),
   hence satisfy `empiricalProjError_le_H` and `empiricalProjError_le_Y`, with `L²` concentration
   `integral_sq_empProjErrH_sub_le`.
2. **Lemma 3.5 (`lemma:auxi`, `lop83.tex:1114-1190`, repaired sharp form)**: extending
   `psiReduced` from `closedBall 0 R` to `closedEuclidBox dH R` via `radialBallProj`
   (`psiReducedExt`) and applying `NeuralNetwork.ANN.exists_ann_lipschitz_approx_euclidBox`, we
   prove `exists_fnn_approx_lipschitz` with three compiled-source corrections:
   * input box radius `R` rather than `R / √d_H` (since `‖x‖_H ≤ R` only implies
     `|encoderH x i| ≤ R`);
   * Lipschitz factor `4 * L_Ψ ^ 2` rather than `4 * L_Ψ` when squaring `L_Ψ` in `(II)`;
   * depth `L` and parameter count `r` include `L_Ψ` through
     `R * (√d_H * L_Ψ + 1) * √d_Y / δ + 1`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory Real

namespace Papers.arxiv_2306_10685

/-! ### 1. Support, Measurability, and Continuity Helpers -/

section SupportAndContinuity

/-- Any radius `R` carrying full probability mass on `closedBall 0 R` is non-negative. -/
theorem nonneg_of_probMeasure_closedBall_compl_eq_zero {E : Type*} [PseudoMetricSpace E]
    [Zero E] [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {R : ℝ}
    (hsupp : P (Metric.closedBall (0 : E) R)ᶜ = 0) : 0 ≤ R := by
  by_contra! hR
  have hemp : Metric.closedBall (0 : E) R = ∅ := Metric.closedBall_eq_empty.2 hR
  rw [hemp, compl_empty, measure_univ] at hsupp
  exact one_ne_zero hsupp

/-- `projH d hd dH` is continuous on `H d`. -/
theorem continuous_projH (d : ℕ) (hd : 2 ≤ d) (dH : ℕ) : Continuous (projH d hd dH) := by
  have heq : projH d hd dH = decoderH d hd dH ∘ encoderH d hd dH := by
    funext x; exact projH_def d hd dH x
  rw [heq]
  exact (lipschitzWith_decoderH d hd dH).continuous.comp
    (lipschitzWith_encoderH d hd dH).continuous

/-- `projY d hd T hT dY` is continuous on `Y d T`. -/
theorem continuous_projY (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (dY : ℕ) :
    Continuous (projY d hd T hT dY) := by
  have heq : projY d hd T hT dY = decoderY d hd T hT dY ∘ encoderY d hd T hT dY := by
    funext y; exact projY_def d hd T hT dY y
  rw [heq]
  exact (lipschitzWith_decoderY d hd T hT dY).continuous.comp
    (lipschitzWith_encoderY d hd T hT dY).continuous

/-- `projY d hd T hT dY` is `1`-Lipschitz on `Y d T`. -/
theorem lipschitzWith_projY (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (dY : ℕ) :
    LipschitzWith 1 (projY d hd T hT dY) := by
  have heq : projY d hd T hT dY = decoderY d hd T hT dY ∘ encoderY d hd T hT dY := by
    funext y; exact projY_def d hd T hT dY y
  rw [heq]
  simpa using (lipschitzWith_decoderY d hd T hT dY).comp (lipschitzWith_encoderY d hd T hT dY)

/-- A map `Ψ : H d → Y d T` that is Lipschitz on `closedBall 0 R` is `AEStronglyMeasurable`
with respect to any Borel measure `P` supported on `closedBall 0 R`. -/
theorem aestronglyMeasurable_of_lipschitzOnWith_closedBall {d : ℕ} {T : ℝ}
    [MeasurableSpace (H d)] [BorelSpace (H d)]
    {P : Measure (H d)} {R : ℝ} (hsupp : P (Metric.closedBall (0 : H d) R)ᶜ = 0)
    {Ψ : H d → Y d T} {LΨ : ℝ≥0}
    (hΨ : LipschitzOnWith LΨ Ψ (Metric.closedBall (0 : H d) R)) :
    AEStronglyMeasurable Ψ P := by
  have hres : P.restrict (Metric.closedBall (0 : H d) R) = P :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hsupp)
  rw [← hres]
  exact hΨ.continuousOn.aestronglyMeasurable isClosed_closedBall.measurableSet

/-- A map `Ψ : H d → Y d T` that is `LΨ`-Lipschitz on `closedBall 0 R` is `P`-a.e. bounded by
`‖Ψ 0‖ + LΨ * R` for any probability measure `P` supported on `closedBall 0 R`. -/
theorem ae_norm_le_of_lipschitzOnWith_closedBall {d : ℕ} {T : ℝ}
    [MeasurableSpace (H d)] {P : Measure (H d)} [IsProbabilityMeasure P]
    {R : ℝ} (hsupp : P (Metric.closedBall (0 : H d) R)ᶜ = 0)
    {Ψ : H d → Y d T} {LΨ : ℝ≥0}
    (hΨ : LipschitzOnWith LΨ Ψ (Metric.closedBall (0 : H d) R)) :
    ∀ᵐ x ∂P, ‖Ψ x‖ ≤ ‖Ψ 0‖ + (LΨ : ℝ) * R := by
  have hR : 0 ≤ R := nonneg_of_probMeasure_closedBall_compl_eq_zero hsupp
  have h0 : (0 : H d) ∈ Metric.closedBall (0 : H d) R := by simp [hR]
  filter_upwards [ae_iff.2 hsupp] with x hx
  have hdist : dist (Ψ x) (Ψ 0) ≤ (LΨ : ℝ) * dist x 0 := hΨ.dist_le_mul x hx 0 h0
  rw [dist_eq_norm, dist_zero_right] at hdist
  rw [mem_closedBall, dist_zero_right] at hx
  have htri : ‖Ψ x‖ ≤ ‖Ψ x - Ψ 0‖ + ‖Ψ 0‖ := by
    simpa [sub_add_cancel] using norm_add_le (Ψ x - Ψ 0) (Ψ 0)
  have hmul : (LΨ : ℝ) * ‖x‖ ≤ (LΨ : ℝ) * R :=
    mul_le_mul_of_nonneg_left hx LΨ.coe_nonneg
  calc ‖Ψ x‖ ≤ ‖Ψ x - Ψ 0‖ + ‖Ψ 0‖ := htri
    _ ≤ (LΨ : ℝ) * ‖x‖ + ‖Ψ 0‖ := add_le_add hdist le_rfl
    _ ≤ (LΨ : ℝ) * R + ‖Ψ 0‖ := add_le_add hmul le_rfl
    _ = ‖Ψ 0‖ + (LΨ : ℝ) * R := add_comm _ _

end SupportAndContinuity

/-! ### 2. Lemma 3.4 (`lemma:empirical proj`, `lop83.tex:1050-1055`) -/

section EmpiricalProjectionError

/-- Integrability of the squared input projection residual `x ↦ ‖x - projH d hd dH x‖ ^ 2`
under any Borel probability measure `P` supported on `closedBall 0 R`. -/
theorem integrable_projResidual_H {d : ℕ} (hd : 2 ≤ d) (dH : ℕ)
    [MeasurableSpace (H d)] [BorelSpace (H d)]
    {P : Measure (H d)} [IsProbabilityMeasure P]
    {R : ℝ} (hsupp : P (Metric.closedBall (0 : H d) R)ᶜ = 0) :
    Integrable (fun x : H d ↦ ‖x - projH d hd dH x‖ ^ 2) P := by
  have hcont : Continuous (fun x : H d ↦ ‖x - projH d hd dH x‖ ^ 2) :=
    ((continuous_id.sub (continuous_projH d hd dH)).norm).pow 2
  refine (integrable_const (R ^ 2)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_iff.2 hsupp] with x hx
  rw [mem_closedBall, dist_zero_right] at hx
  have hres : ‖x - projH d hd dH x‖ ≤ R := (norm_sub_projH_le d hd dH x).trans hx
  have hsq : ‖x - projH d hd dH x‖ ^ 2 ≤ R ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (x - projH d hd dH x)]) hres
  simpa [Real.norm_of_nonneg (sq_nonneg _)] using hsq

/-- Integrability of the empirical input projection error `empProjErrH d hd dH N` with respect to
the `N`-fold product measure `Measure.pi (fun _ : Fin N ↦ P)`. -/
theorem integrable_empProjErrH {d : ℕ} (hd : 2 ≤ d) (dH N : ℕ)
    [MeasurableSpace (H d)] [BorelSpace (H d)]
    {P : Measure (H d)} [IsProbabilityMeasure P]
    {R : ℝ} (hsupp : P (Metric.closedBall (0 : H d) R)ᶜ = 0) :
    Integrable (empProjErrH d hd dH N) (Measure.pi fun _ : Fin N ↦ P) := by
  have hf := integrable_projResidual_H hd dH hsupp
  have heq : empProjErrH d hd dH N =
      fun x : Fin N → H d ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, ‖x j - projH d hd dH (x j)‖ ^ 2 := by
    funext x; exact empProjErrH_def d hd dH N x
  rw [heq]
  refine Integrable.const_mul ?_ (N : ℝ)⁻¹
  exact integrable_finsetSum Finset.univ
    (f := fun j (x : Fin N → H d) ↦ ‖x j - projH d hd dH (x j)‖ ^ 2)
    fun j _ ↦ integrable_comp_eval (X := fun _ : Fin N ↦ H d) (μ := fun _ ↦ P) (i := j) hf

/-- Exact unbiasedness of the empirical input projection error:
`𝔼_{x_j ~ P} [empProjErrH] = projErrH`. -/
theorem integral_empProjErrH_eq {d : ℕ} (hd : 2 ≤ d) (dH : ℕ) {N : ℕ} (hN : 0 < N)
    [MeasurableSpace (H d)] [BorelSpace (H d)]
    {P : Measure (H d)} [IsProbabilityMeasure P]
    {R : ℝ} (hsupp : P (Metric.closedBall (0 : H d) R)ᶜ = 0) :
    ∫ x : Fin N → H d, empProjErrH d hd dH N x ∂(Measure.pi fun _ ↦ P) =
      projErrH d hd dH P := by
  have hf := integrable_projResidual_H hd dH hsupp
  have heq : empProjErrH d hd dH N =
      fun x : Fin N → H d ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, ‖x j - projH d hd dH (x j)‖ ^ 2 := by
    funext x; exact empProjErrH_def d hd dH N x
  rw [heq, integral_const_mul, integral_finsetSum Finset.univ
    (f := fun j (x : Fin N → H d) ↦ ‖x j - projH d hd dH (x j)‖ ^ 2)
    fun j _ ↦ integrable_comp_eval (X := fun _ : Fin N ↦ H d) (μ := fun _ ↦ P) (i := j) hf]
  have hterm (j : Fin N) :
      ∫ x : Fin N → H d, ‖x j - projH d hd dH (x j)‖ ^ 2 ∂(Measure.pi fun _ ↦ P) =
        projErrH d hd dH P := by
    rw [integral_comp_eval (X := fun _ : Fin N ↦ H d) (μ := fun _ ↦ P) (i := j)
      hf.aestronglyMeasurable, projErrH_def]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN.ne'), one_mul]

/-- Lemma 3.4, first inequality (`lop83.tex:1052`): empirical input projection error bound with
`(dH, N)`-independent constant `Q_H ≥ 0`. -/
theorem empiricalProjError_le_H {d : ℕ} (hd : 2 ≤ d)
    [MeasurableSpace (H d)] [BorelSpace (H d)]
    {P : Measure (H d)} [IsProbabilityMeasure P]
    {R : ℝ} (hsupp : P (Metric.closedBall (0 : H d) R)ᶜ = 0) :
    ∃ Q_H : ℝ, 0 ≤ Q_H ∧ ∀ (dH : ℕ) {N : ℕ}, 0 < N →
      ∫ x : Fin N → H d, empProjErrH d hd dH N x ∂(Measure.pi fun _ ↦ P) ≤
        Real.sqrt (Q_H * dH / N) + projErrH d hd dH P := by
  refine ⟨0, le_rfl, fun dH {N} hN ↦ ?_⟩
  rw [integral_empProjErrH_eq hd dH hN hsupp]
  simp

/-- Quantitative `L²` concentration of `empProjErrH` around `projErrH`:
`𝔼 [(empProjErrH - projErrH)²] ≤ R⁴ / N`. -/
theorem integral_sq_empProjErrH_sub_le {d : ℕ} (hd : 2 ≤ d) (dH : ℕ) {N : ℕ} (hN : 0 < N)
    [MeasurableSpace (H d)] [BorelSpace (H d)]
    {P : Measure (H d)} [IsProbabilityMeasure P]
    {R : ℝ} (hsupp : P (Metric.closedBall (0 : H d) R)ᶜ = 0) :
    ∫ x : Fin N → H d, (empProjErrH d hd dH N x - projErrH d hd dH P) ^ 2
        ∂(Measure.pi fun _ ↦ P) ≤ R ^ 4 / N := by
  let μ : Measure (Fin N → H d) := Measure.pi fun _ ↦ P
  let f : H d → ℝ := fun x ↦ ‖x - projH d hd dH x‖ ^ 2
  have hf_cont : Continuous f := ((continuous_id.sub (continuous_projH d hd dH)).norm).pow 2
  have hf_icc : ∀ᵐ x ∂P, f x ∈ Set.Icc 0 (R ^ 2) := by
    filter_upwards [ae_iff.2 hsupp] with x hx
    rw [mem_closedBall, dist_zero_right] at hx
    have hres : ‖x - projH d hd dH x‖ ≤ R := (norm_sub_projH_le d hd dH x).trans hx
    exact ⟨sq_nonneg _, sq_le_sq' (by linarith [norm_nonneg (x - projH d hd dH x)]) hres⟩
  have hf_mem : MemLp f 2 P :=
    memLp_of_bounded hf_icc hf_cont.aestronglyMeasurable 2
  have hvar_f : Var[f; P] ≤ R ^ 4 / 4 := by
    have hpop := variance_le_sq_of_bounded hf_icc hf_cont.aestronglyMeasurable.aemeasurable
    calc Var[f; P] ≤ ((R ^ 2 - 0) / 2) ^ 2 := hpop
      _ = R ^ 4 / 4 := by ring
  have hemp_int : Integrable (empProjErrH d hd dH N) μ := integrable_empProjErrH hd dH N hsupp
  have hemp_eq : empProjErrH d hd dH N =
      fun x ↦ (N : ℝ)⁻¹ * (∑ j : Fin N, fun y : Fin N → H d ↦ f (y j)) x := by
    funext x; simp [empProjErrH_def, f]
  have hvar_emp : Var[empProjErrH d hd dH N; μ] = (N : ℝ)⁻¹ * Var[f; P] := by
    rw [hemp_eq, variance_const_mul, variance_sum_pi fun _ : Fin N ↦ hf_mem,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, sq, mul_assoc,
      ← mul_assoc (N : ℝ)⁻¹ (N : ℝ), inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN.ne'), one_mul]
  have hvar_eq : Var[empProjErrH d hd dH N; μ] =
      ∫ x : Fin N → H d, (empProjErrH d hd dH N x - projErrH d hd dH P) ^ 2 ∂μ := by
    rw [variance_eq_integral hemp_int.aestronglyMeasurable.aemeasurable,
      integral_empProjErrH_eq hd dH hN hsupp]
  rw [← hvar_eq, hvar_emp, inv_mul_eq_div]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hle : Var[f; P] ≤ R ^ 4 := hvar_f.trans (by linarith [pow_nonneg (sq_nonneg R) 2])
  calc Var[f; P] / N ≤ R ^ 4 / N := div_le_div_of_nonneg_right hle hNpos.le

/-- Integrability of the squared output projection residual
`x ↦ ‖Ψ x - projY d hd T hT dY (Ψ x)‖ ^ 2` for an a.e. bounded `AEStronglyMeasurable` map
`Ψ : H d → Y d T`. -/
theorem integrable_projResidual_Y {d : ℕ} (hd : 2 ≤ d) {T : ℝ} (hT : 0 < T) (dY : ℕ)
    [MeasurableSpace (H d)] {P : Measure (H d)} [IsProbabilityMeasure P]
    {Ψ : H d → Y d T} (hΨ_meas : AEStronglyMeasurable Ψ P)
    {C_Y : ℝ} (hΨ_bd : ∀ᵐ x ∂P, ‖Ψ x‖ ≤ C_Y) :
    Integrable (fun x : H d ↦ ‖Ψ x - projY d hd T hT dY (Ψ x)‖ ^ 2) P := by
  have hcont : Continuous (fun y : Y d T ↦ ‖y - projY d hd T hT dY y‖ ^ 2) :=
    ((continuous_id.sub (continuous_projY d hd T hT dY)).norm).pow 2
  refine (integrable_const (C_Y ^ 2)).mono' (hcont.comp_aestronglyMeasurable hΨ_meas) ?_
  filter_upwards [hΨ_bd] with x hx
  have hres : ‖Ψ x - projY d hd T hT dY (Ψ x)‖ ≤ C_Y :=
    (norm_sub_projY_le d hd T hT dY (Ψ x)).trans hx
  have hsq : ‖Ψ x - projY d hd T hT dY (Ψ x)‖ ^ 2 ≤ C_Y ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (Ψ x - projY d hd T hT dY (Ψ x))]) hres
  simpa [Real.norm_of_nonneg (sq_nonneg _)] using hsq

/-- Integrability of the empirical output projection error
`s ↦ empProjErrY d hd T hT dY N (fun j ↦ Ψ (s j))` with respect to
`Measure.pi (fun _ : Fin N ↦ P)`. -/
theorem integrable_empProjErrY {d : ℕ} (hd : 2 ≤ d) {T : ℝ} (hT : 0 < T) (dY N : ℕ)
    [MeasurableSpace (H d)] {P : Measure (H d)} [IsProbabilityMeasure P]
    {Ψ : H d → Y d T} (hΨ_meas : AEStronglyMeasurable Ψ P)
    {C_Y : ℝ} (hΨ_bd : ∀ᵐ x ∂P, ‖Ψ x‖ ≤ C_Y) :
    Integrable (fun s : Fin N → H d ↦ empProjErrY d hd T hT dY N (fun j ↦ Ψ (s j)))
      (Measure.pi fun _ : Fin N ↦ P) := by
  have hf := integrable_projResidual_Y hd hT dY hΨ_meas hΨ_bd
  have heq : (fun s : Fin N → H d ↦ empProjErrY d hd T hT dY N (fun j ↦ Ψ (s j))) =
      fun s : Fin N → H d ↦
        (N : ℝ)⁻¹ * ∑ j : Fin N, ‖Ψ (s j) - projY d hd T hT dY (Ψ (s j))‖ ^ 2 := by
    funext s; exact empProjErrY_def d hd T hT dY N (fun j ↦ Ψ (s j))
  rw [heq]
  refine Integrable.const_mul ?_ (N : ℝ)⁻¹
  exact integrable_finsetSum Finset.univ
    (f := fun j (s : Fin N → H d) ↦ ‖Ψ (s j) - projY d hd T hT dY (Ψ (s j))‖ ^ 2)
    fun j _ ↦ integrable_comp_eval (X := fun _ : Fin N ↦ H d) (μ := fun _ ↦ P) (i := j) hf

/-- Exact unbiasedness of the empirical output projection error:
`𝔼_{s_j ~ P} [empProjErrY (Ψ ∘ s)] = projErrY Ψ P`. -/
theorem integral_empProjErrY_eq {d : ℕ} (hd : 2 ≤ d) {T : ℝ} (hT : 0 < T) (dY : ℕ)
    {N : ℕ} (hN : 0 < N) [MeasurableSpace (H d)] {P : Measure (H d)} [IsProbabilityMeasure P]
    {Ψ : H d → Y d T} (hΨ_meas : AEStronglyMeasurable Ψ P)
    {C_Y : ℝ} (hΨ_bd : ∀ᵐ x ∂P, ‖Ψ x‖ ≤ C_Y) :
    ∫ s : Fin N → H d, empProjErrY d hd T hT dY N (fun j ↦ Ψ (s j)) ∂(Measure.pi fun _ ↦ P) =
      projErrY d hd T hT dY Ψ P := by
  have hf := integrable_projResidual_Y hd hT dY hΨ_meas hΨ_bd
  have heq : (fun s : Fin N → H d ↦ empProjErrY d hd T hT dY N (fun j ↦ Ψ (s j))) =
      fun s : Fin N → H d ↦
        (N : ℝ)⁻¹ * ∑ j : Fin N, ‖Ψ (s j) - projY d hd T hT dY (Ψ (s j))‖ ^ 2 := by
    funext s; exact empProjErrY_def d hd T hT dY N (fun j ↦ Ψ (s j))
  rw [heq, integral_const_mul, integral_finsetSum Finset.univ
    (f := fun j (s : Fin N → H d) ↦ ‖Ψ (s j) - projY d hd T hT dY (Ψ (s j))‖ ^ 2)
    fun j _ ↦ integrable_comp_eval (X := fun _ : Fin N ↦ H d) (μ := fun _ ↦ P) (i := j) hf]
  have hterm (j : Fin N) :
      ∫ s : Fin N → H d, ‖Ψ (s j) - projY d hd T hT dY (Ψ (s j))‖ ^ 2 ∂(Measure.pi fun _ ↦ P) =
        projErrY d hd T hT dY Ψ P := by
    rw [integral_comp_eval (X := fun _ : Fin N ↦ H d) (μ := fun _ ↦ P) (i := j)
      hf.aestronglyMeasurable, projErrY_def]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN.ne'), one_mul]

/-- Lemma 3.4, second inequality (`lop83.tex:1053`): empirical output projection error bound with
`(dY, N)`-independent constant `Q_Y ≥ 0`. -/
theorem empiricalProjError_le_Y {d : ℕ} (hd : 2 ≤ d) {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (H d)] {P : Measure (H d)} [IsProbabilityMeasure P]
    {Ψ : H d → Y d T} (hΨ_meas : AEStronglyMeasurable Ψ P)
    {C_Y : ℝ} (hΨ_bd : ∀ᵐ x ∂P, ‖Ψ x‖ ≤ C_Y) :
    ∃ Q_Y : ℝ, 0 ≤ Q_Y ∧ ∀ (dY : ℕ) {N : ℕ}, 0 < N →
      ∫ s : Fin N → H d, empProjErrY d hd T hT dY N (fun j ↦ Ψ (s j)) ∂(Measure.pi fun _ ↦ P) ≤
        Real.sqrt (Q_Y * dY / N) + projErrY d hd T hT dY Ψ P := by
  refine ⟨0, le_rfl, fun dY {N} hN ↦ ?_⟩
  rw [integral_empProjErrY_eq hd hT dY hN hΨ_meas hΨ_bd]
  simp

end EmpiricalProjectionError

/-! ### 3. Radial Extension and Lemma 3.5 (`lemma:auxi`, `lop83.tex:1114-1190`) -/

section NetworkApproximationLemma

/-- Radial extension of `psiReduced` from `closedBall 0 R` to `EuclideanSpace ℝ (Fin dH)` via
`radialBallProj R`, preserving the Lipschitz constant `LΨ` on `closedEuclidBox dH R`. -/
def psiReducedExt (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (dH dY : ℕ) (R : ℝ)
    (Ψ : H d → Y d T) (a : EuclideanSpace ℝ (Fin dH)) : EuclideanSpace ℝ (Fin dY) :=
  psiReduced d hd T hT dH dY Ψ (radialBallProj R a)

/-- Function-level unfolding of `psiReducedExt`. -/
theorem psiReducedExt_def (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (dH dY : ℕ) (R : ℝ)
    (Ψ : H d → Y d T) :
    psiReducedExt d hd T hT dH dY R Ψ =
      fun a ↦ psiReduced d hd T hT dH dY Ψ (radialBallProj R a) := by
  rfl

/-- Pointwise formula for `psiReducedExt`. -/
@[simp]
theorem psiReducedExt_apply (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (dH dY : ℕ) (R : ℝ)
    (Ψ : H d → Y d T) (a : EuclideanSpace ℝ (Fin dH)) :
    psiReducedExt d hd T hT dH dY R Ψ a =
      psiReduced d hd T hT dH dY Ψ (radialBallProj R a) := by
  rfl

/-- `psiReducedExt` is globally `LΨ`-Lipschitz when `0 ≤ R` and `Ψ` is `LΨ`-Lipschitz on
`closedBall 0 R`. -/
theorem lipschitzWith_psiReducedExt (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (dH dY : ℕ)
    {R : ℝ} (hR : 0 ≤ R) {Ψ : H d → Y d T} {LΨ : ℝ≥0}
    (hΨ : LipschitzOnWith LΨ Ψ (Metric.closedBall (0 : H d) R)) :
    LipschitzWith LΨ (psiReducedExt d hd T hT dH dY R Ψ) := by
  have hred := lipschitzOnWith_psiReduced_closedBall d hd T hT dH dY hΨ
  have hrad := lipschitzWith_radialBallProj (E := EuclideanSpace ℝ (Fin dH)) hR
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  calc dist (psiReducedExt d hd T hT dH dY R Ψ a) (psiReducedExt d hd T hT dH dY R Ψ b)
      ≤ (LΨ : ℝ) * dist (radialBallProj R a) (radialBallProj R b) :=
        hred.dist_le_mul _ (radialBallProj_mem_closedBall hR a) _
          (radialBallProj_mem_closedBall hR b)
    _ ≤ (LΨ : ℝ) * dist a b := by
        refine mul_le_mul_of_nonneg_left ?_ LΨ.coe_nonneg
        simpa using hrad.dist_le_mul a b

/-- `psiReducedExt` is `LΨ`-Lipschitz on `NeuralNetwork.closedEuclidBox dH R`. -/
theorem lipschitzOnWith_psiReducedExt_euclidBox (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T)
    (dH dY : ℕ) {R : ℝ} (hR : 0 ≤ R) {Ψ : H d → Y d T} {LΨ : ℝ≥0}
    (hΨ : LipschitzOnWith LΨ Ψ (Metric.closedBall (0 : H d) R)) :
    LipschitzOnWith LΨ (psiReducedExt d hd T hT dH dY R Ψ)
      (NeuralNetwork.closedEuclidBox dH R) :=
  (lipschitzWith_psiReducedExt d hd T hT dH dY hR hΨ).lipschitzOnWith

/-- `psiReducedExt` agrees with `psiReduced` on `encoderH x` whenever `x ∈ closedBall 0 R`. -/
theorem psiReducedExt_encoderH_eq (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (dH dY : ℕ)
    {R : ℝ} (Ψ : H d → Y d T) {x : H d} (hx : x ∈ Metric.closedBall (0 : H d) R) :
    psiReducedExt d hd T hT dH dY R Ψ (encoderH d hd dH x) =
      psiReduced d hd T hT dH dY Ψ (encoderH d hd dH x) := by
  rw [mem_closedBall, dist_zero_right] at hx
  rw [psiReducedExt_apply,
    radialBallProj_of_mem_closedBall (encoderH_mem_closedBall hd dH hx)]

private lemma norm_sub_sq_le_two_mul_add {E : Type*} [NormedAddCommGroup E] (u v w : E) :
    ‖u - w‖ ^ 2 ≤ 2 * ‖u - v‖ ^ 2 + 2 * ‖v - w‖ ^ 2 := by
  have htri : ‖u - w‖ ≤ ‖u - v‖ + ‖v - w‖ := norm_sub_le_norm_sub_add_norm_sub u v w
  nlinarith [sq_nonneg (‖u - v‖ - ‖v - w‖), norm_nonneg (u - w),
    norm_nonneg (u - v), norm_nonneg (v - w)]

private lemma integral_lt_integral_of_ae_lt {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hfg : ∀ᵐ x ∂μ, f x < g x) :
    ∫ x, f x ∂μ < ∫ x, g x ∂μ := by
  have hnn : 0 ≤ᵐ[μ] fun x ↦ g x - f x := by
    filter_upwards [hfg] with x hx
    change 0 ≤ g x - f x
    linarith
  have hint : Integrable (fun x ↦ g x - f x) μ := hg.sub hf
  have hge : 0 ≤ ∫ x, (g x - f x) ∂μ := integral_nonneg_of_ae hnn
  have hne : ∫ x, (g x - f x) ∂μ ≠ 0 := by
    intro h0
    have hae0 : (fun x ↦ g x - f x) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 h0
    have hcontra : ∀ᵐ x ∂μ, False := by
      filter_upwards [hfg, hae0] with x hx1 hx2
      simp only [Pi.zero_apply] at hx2
      linarith
    have h0 : μ Set.univ = 0 := by simpa using ae_iff.1 hcontra
    rw [measure_univ] at h0
    exact one_ne_zero h0
  have hpos : 0 < ∫ x, (g x - f x) ∂μ := lt_of_le_of_ne hge (Ne.symm hne)
  rw [integral_sub hg hf] at hpos
  linarith

/-- Sharp `N`-independent expectation form of Lemma 3.5 (`lemma:auxi`, `lop83.tex:1114-1190`,
repaired): construct `Γ_NN ∈ FNNClass dH dY L r R` with explicit `dH`-only complexity constants
`NeuralNetwork.ANN.lipRateDepthConst dH` and `NeuralNetwork.ANN.lipRateParamConst dH`, and strict
`L²(P)` approximation error `< 2 * δ² + 4 * L_Ψ² * projErrH + 4 * projErrY`. -/
theorem exists_fnn_approx_lipschitz_expectation {d : ℕ} (hd : 2 ≤ d) {T : ℝ} (hT : 0 < T)
    (dH dY : ℕ) (hdH : 1 ≤ dH) [MeasurableSpace (H d)] [BorelSpace (H d)]
    {P : Measure (H d)} [IsProbabilityMeasure P]
    {R : ℝ} (hR : 0 < R) (hsupp : P (Metric.closedBall (0 : H d) R)ᶜ = 0)
    {Ψ : H d → Y d T} {LΨ : ℝ≥0}
    (hΨ : LipschitzOnWith LΨ Ψ (Metric.closedBall (0 : H d) R))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L r : ℕ, ∃ Γ_NN ∈ FNNClass dH dY L r R,
      (L : ℝ) ≤ NeuralNetwork.ANN.lipRateDepthConst dH *
        (Real.log (R * (Real.sqrt dH * LΨ + 1) * Real.sqrt dY / δ + 1) + 1) ∧
      (r : ℝ) ≤ NeuralNetwork.ANN.lipRateParamConst dH *
        (R * (Real.sqrt dH * LΨ + 1) * Real.sqrt dY / δ + 1) ^ dH *
        (Real.log (R * (Real.sqrt dH * LΨ + 1) * Real.sqrt dY / δ + 1) + 1) ∧
      ∫ x : H d, ‖psiNN d hd T hT dH dY Γ_NN x - Ψ x‖ ^ 2 ∂P <
        2 * δ ^ 2 + 4 * (LΨ : ℝ) ^ 2 * projErrH d hd dH P +
          4 * projErrY d hd T hT dY Ψ P := by
  have hext_lip : LipschitzOnWith (LΨ : ℝ).toNNReal (psiReducedExt d hd T hT dH dY R Ψ)
      (NeuralNetwork.closedEuclidBox dH R) := by
    simpa [Real.toNNReal_coe] using
      lipschitzOnWith_psiReducedExt_euclidBox d hd T hT dH dY hR.le hΨ
  rcases NeuralNetwork.ANN.exists_ann_lipschitz_approx_euclidBox hdH hR LΨ.coe_nonneg hδ hext_lip
      with ⟨Φ, hin, hout, hpos, herr, hdepth, hparam⟩
  let A : ℝ := R * (Real.sqrt dH * (LΨ : ℝ) + 1) * Real.sqrt dY / δ + 1
  have hA1 : 1 ≤ A := by
    have hnonneg : 0 ≤ R * (Real.sqrt dH * (LΨ : ℝ) + 1) * Real.sqrt dY / δ := by positivity
    linarith
  have hlog_nonneg : 0 ≤ Real.log A := Real.log_nonneg hA1
  have hL_bound_nonneg : 0 ≤ NeuralNetwork.ANN.lipRateDepthConst dH * (Real.log A + 1) :=
    mul_nonneg (NeuralNetwork.ANN.lipRateDepthConst_pos dH).le (by linarith)
  have hr_bound_nonneg :
      0 ≤ NeuralNetwork.ANN.lipRateParamConst dH * A ^ dH * (Real.log A + 1) :=
    mul_nonneg (mul_nonneg (NeuralNetwork.ANN.lipRateParamConst_pos dH).le (by positivity))
      (by linarith)
  let L : ℕ := ⌊NeuralNetwork.ANN.lipRateDepthConst dH * (Real.log A + 1)⌋₊
  let r : ℕ := ⌊NeuralNetwork.ANN.lipRateParamConst dH * A ^ dH * (Real.log A + 1)⌋₊
  let Γ_NN : EuclideanSpace ℝ (Fin dH) → EuclideanSpace ℝ (Fin dY) := fun x ↦
    WithLp.toLp 2 fun j ↦ (Φ j).realizeAt NeuralNetwork.relu (hin j) (hout j) x.ofLp 0
  have hΦ_len : ∀ j, (Φ j).length ≤ L := fun j ↦
    (Nat.le_floor_iff hL_bound_nonneg).2 (hdepth j)
  have hΦ_param : ∀ j, (Φ j).paramCount ≤ r := fun j ↦
    (Nat.le_floor_iff hr_bound_nonneg).2 (hparam j)
  have hΓ_mem : Γ_NN ∈ FNNClass dH dY L r R := by
    rw [mem_fnnClass_iff]
    exact ⟨Φ, hin, hout, hpos, hΦ_len, hΦ_param, fun _ _ ↦ rfl⟩
  have hL_le : (L : ℝ) ≤ NeuralNetwork.ANN.lipRateDepthConst dH * (Real.log A + 1) :=
    Nat.floor_le hL_bound_nonneg
  have hr_le : (r : ℝ) ≤ NeuralNetwork.ANN.lipRateParamConst dH * A ^ dH * (Real.log A + 1) :=
    Nat.floor_le hr_bound_nonneg
  have hΓ_cont : Continuous Γ_NN := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
    have hreal : Continuous (fun v : Fin dH → ℝ ↦
        (Φ j).realizeAt NeuralNetwork.relu (hin j) (hout j) v 0) :=
      (continuous_apply 0).comp
        ((Φ j).continuous_realizeAt NeuralNetwork.continuous_relu (hin j) (hout j))
    exact hreal.comp (PiLp.continuous_ofLp 2 (fun _ : Fin dH ↦ ℝ))
  have hNN_cont : Continuous (psiNN d hd T hT dH dY Γ_NN) := by
    have heq : psiNN d hd T hT dH dY Γ_NN =
        decoderY d hd T hT dY ∘ Γ_NN ∘ encoderH d hd dH := by
      funext x; exact psiNN_def d hd T hT dH dY Γ_NN x
    rw [heq]
    exact (lipschitzWith_decoderY d hd T hT dY).continuous.comp
      (hΓ_cont.comp (lipschitzWith_encoderH d hd dH).continuous)
  have hΨ_meas : AEStronglyMeasurable Ψ P :=
    aestronglyMeasurable_of_lipschitzOnWith_closedBall hsupp hΨ
  have hΨ_bd : ∀ᵐ x ∂P, ‖Ψ x‖ ≤ ‖Ψ 0‖ + (LΨ : ℝ) * R :=
    ae_norm_le_of_lipschitzOnWith_closedBall hsupp hΨ
  have hNN_bd : ∀ᵐ x ∂P, ‖psiNN d hd T hT dH dY Γ_NN x‖ ≤
      δ + (‖Ψ 0‖ + (LΨ : ℝ) * R) := by
    filter_upwards [ae_iff.2 hsupp] with x hx
    have hx' : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hx
    have hx_box := mem_closedEuclidBox_encoderH hd dH hx'
    have herr_x : ‖Γ_NN (encoderH d hd dH x) -
        psiReduced d hd T hT dH dY Ψ (encoderH d hd dH x)‖ < δ := by
      rw [← psiReducedExt_encoderH_eq d hd T hT dH dY Ψ hx]
      exact herr (encoderH d hd dH x) hx_box hin hout
    have hdec : ‖psiNN d hd T hT dH dY Γ_NN x - psiApprox d hd T hT dH dY Ψ x‖ < δ := by
      rw [psiNN_def, psiApprox_def]
      have h1 := (lipschitzWith_decoderY d hd T hT dY).dist_le_mul
        (Γ_NN (encoderH d hd dH x)) (psiReduced d hd T hT dH dY Ψ (encoderH d hd dH x))
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at h1
      exact h1.trans_lt herr_x
    have hproj_mem : projH d hd dH x ∈ Metric.closedBall (0 : H d) R := by
      rw [mem_closedBall, dist_zero_right]
      exact (norm_projH_le d hd dH x).trans hx'
    have h0_mem : (0 : H d) ∈ Metric.closedBall (0 : H d) R := by simp [hR.le]
    have hΨ_proj : ‖Ψ (projH d hd dH x)‖ ≤ ‖Ψ 0‖ + (LΨ : ℝ) * R := by
      have hdist := hΨ.dist_le_mul (projH d hd dH x) hproj_mem 0 h0_mem
      rw [dist_eq_norm, dist_zero_right] at hdist
      have htri : ‖Ψ (projH d hd dH x)‖ ≤ ‖Ψ (projH d hd dH x) - Ψ 0‖ + ‖Ψ 0‖ := by
        simpa [sub_add_cancel] using norm_add_le (Ψ (projH d hd dH x) - Ψ 0) (Ψ 0)
      have hproj_norm : ‖projH d hd dH x‖ ≤ R := (norm_projH_le d hd dH x).trans hx'
      have hmul : (LΨ : ℝ) * ‖projH d hd dH x‖ ≤ (LΨ : ℝ) * R :=
        mul_le_mul_of_nonneg_left hproj_norm LΨ.coe_nonneg
      calc ‖Ψ (projH d hd dH x)‖ ≤ ‖Ψ (projH d hd dH x) - Ψ 0‖ + ‖Ψ 0‖ := htri
        _ ≤ (LΨ : ℝ) * ‖projH d hd dH x‖ + ‖Ψ 0‖ := add_le_add hdist le_rfl
        _ ≤ (LΨ : ℝ) * R + ‖Ψ 0‖ := add_le_add hmul le_rfl
        _ = ‖Ψ 0‖ + (LΨ : ℝ) * R := add_comm _ _
    have happrox_le : ‖psiApprox d hd T hT dH dY Ψ x‖ ≤ ‖Ψ (projH d hd dH x)‖ := by
      rw [psiApprox_def, psiReduced_def, ← projH_def, ← projY_def]
      calc ‖projY d hd T hT dY (Ψ (projH d hd dH x))‖
          = ‖encoderY d hd T hT dY (Ψ (projH d hd dH x))‖ := by
            rw [projY_def, norm_decoderY]
        _ ≤ ‖Ψ (projH d hd dH x)‖ := norm_encoderY_le d hd T hT dY _
    have htri1 : ‖psiNN d hd T hT dH dY Γ_NN x‖ ≤
        ‖psiNN d hd T hT dH dY Γ_NN x - psiApprox d hd T hT dH dY Ψ x‖ +
          ‖psiApprox d hd T hT dH dY Ψ x‖ := by
      simpa [sub_add_cancel] using
        norm_add_le (psiNN d hd T hT dH dY Γ_NN x - psiApprox d hd T hT dH dY Ψ x)
          (psiApprox d hd T hT dH dY Ψ x)
    calc ‖psiNN d hd T hT dH dY Γ_NN x‖
        ≤ ‖psiNN d hd T hT dH dY Γ_NN x - psiApprox d hd T hT dH dY Ψ x‖ +
            ‖psiApprox d hd T hT dH dY Ψ x‖ := htri1
      _ ≤ δ + ‖Ψ (projH d hd dH x)‖ := add_le_add hdec.le happrox_le
      _ ≤ δ + (‖Ψ 0‖ + (LΨ : ℝ) * R) := add_le_add le_rfl hΨ_proj
  have hLHS_int : Integrable (fun x : H d ↦ ‖psiNN d hd T hT dH dY Γ_NN x - Ψ x‖ ^ 2) P := by
    let B : ℝ := δ + 2 * (‖Ψ 0‖ + (LΨ : ℝ) * R)
    have hmeas : AEStronglyMeasurable (fun x : H d ↦ ‖psiNN d hd T hT dH dY Γ_NN x - Ψ x‖ ^ 2) P :=
      ((hNN_cont.aestronglyMeasurable.sub hΨ_meas).norm).pow 2
    refine (integrable_const (B ^ 2)).mono' hmeas ?_
    filter_upwards [hNN_bd, hΨ_bd] with x hx1 hx2
    have htri : ‖psiNN d hd T hT dH dY Γ_NN x - Ψ x‖ ≤ B :=
      (norm_sub_le _ _).trans (by dsimp [B]; linarith)
    have hsq : ‖psiNN d hd T hT dH dY Γ_NN x - Ψ x‖ ^ 2 ≤ B ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (psiNN d hd T hT dH dY Γ_NN x - Ψ x)]) htri
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using hsq
  have hintH := integrable_projResidual_H hd dH hsupp
  have hintY := integrable_projResidual_Y hd hT dY hΨ_meas hΨ_bd
  let RHS : H d → ℝ := fun x ↦
    2 * δ ^ 2 + 4 * (LΨ : ℝ) ^ 2 * ‖x - projH d hd dH x‖ ^ 2 +
      4 * ‖Ψ x - projY d hd T hT dY (Ψ x)‖ ^ 2
  have hRHS_int : Integrable RHS P :=
    ((integrable_const (2 * δ ^ 2)).add (hintH.const_mul (4 * (LΨ : ℝ) ^ 2))).add
      (hintY.const_mul 4)
  have hae_lt : ∀ᵐ x ∂P, ‖psiNN d hd T hT dH dY Γ_NN x - Ψ x‖ ^ 2 < RHS x := by
    filter_upwards [ae_iff.2 hsupp] with x hx
    have hx' : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hx
    have hx_box := mem_closedEuclidBox_encoderH hd dH hx'
    have herr_x : ‖Γ_NN (encoderH d hd dH x) -
        psiReduced d hd T hT dH dY Ψ (encoderH d hd dH x)‖ < δ := by
      rw [← psiReducedExt_encoderH_eq d hd T hT dH dY Ψ hx]
      exact herr (encoderH d hd dH x) hx_box hin hout
    have hI : ‖psiNN d hd T hT dH dY Γ_NN x - psiApprox d hd T hT dH dY Ψ x‖ ^ 2 < δ ^ 2 := by
      rw [psiNN_def, psiApprox_def]
      have h1 := (lipschitzWith_decoderY d hd T hT dY).dist_le_mul
        (Γ_NN (encoderH d hd dH x)) (psiReduced d hd T hT dH dY Ψ (encoderH d hd dH x))
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at h1
      have hlt : ‖decoderY d hd T hT dY (Γ_NN (encoderH d hd dH x)) -
          decoderY d hd T hT dY (psiReduced d hd T hT dH dY Ψ (encoderH d hd dH x))‖ < δ :=
        h1.trans_lt herr_x
      exact sq_lt_sq' (by linarith [norm_nonneg (decoderY d hd T hT dY (Γ_NN (encoderH d hd dH x)) -
        decoderY d hd T hT dY (psiReduced d hd T hT dH dY Ψ (encoderH d hd dH x)))]) hlt
    have hproj_mem : projH d hd dH x ∈ Metric.closedBall (0 : H d) R := by
      rw [mem_closedBall, dist_zero_right]
      exact (norm_projH_le d hd dH x).trans hx'
    have hlip_x : ‖projY d hd T hT dY (Ψ (projH d hd dH x)) - projY d hd T hT dY (Ψ x)‖ ≤
        (LΨ : ℝ) * ‖x - projH d hd dH x‖ := by
      have h1 := (lipschitzWith_projY d hd T hT dY).dist_le_mul (Ψ (projH d hd dH x)) (Ψ x)
      have h2 := hΨ.dist_le_mul (projH d hd dH x) hproj_mem x hx
      rw [NNReal.coe_one, one_mul] at h1
      have h12 := h1.trans h2
      rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (projH d hd dH x) x] at h12
      exact h12
    have hlip_sq : ‖projY d hd T hT dY (Ψ (projH d hd dH x)) - projY d hd T hT dY (Ψ x)‖ ^ 2 ≤
        (LΨ : ℝ) ^ 2 * ‖x - projH d hd dH x‖ ^ 2 := by
      have hsq : ‖projY d hd T hT dY (Ψ (projH d hd dH x)) - projY d hd T hT dY (Ψ x)‖ ^ 2 ≤
          ((LΨ : ℝ) * ‖x - projH d hd dH x‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (projY d hd T hT dY (Ψ (projH d hd dH x)) -
          projY d hd T hT dY (Ψ x)), mul_nonneg LΨ.coe_nonneg (norm_nonneg (x - projH d hd dH x))])
          hlip_x
      exact hsq.trans_eq (mul_pow (LΨ : ℝ) ‖x - projH d hd dH x‖ 2)
    have hII : ‖psiApprox d hd T hT dH dY Ψ x - Ψ x‖ ^ 2 ≤
        2 * (LΨ : ℝ) ^ 2 * ‖x - projH d hd dH x‖ ^ 2 +
          2 * ‖Ψ x - projY d hd T hT dY (Ψ x)‖ ^ 2 := by
      rw [psiApprox_def, psiReduced_def, ← projH_def, ← projY_def]
      have hsplit := norm_sub_sq_le_two_mul_add
        (projY d hd T hT dY (Ψ (projH d hd dH x))) (projY d hd T hT dY (Ψ x)) (Ψ x)
      rw [norm_sub_rev (projY d hd T hT dY (Ψ x)) (Ψ x)] at hsplit
      calc ‖projY d hd T hT dY (Ψ (projH d hd dH x)) - Ψ x‖ ^ 2
          ≤ 2 * ‖projY d hd T hT dY (Ψ (projH d hd dH x)) - projY d hd T hT dY (Ψ x)‖ ^ 2 +
              2 * ‖Ψ x - projY d hd T hT dY (Ψ x)‖ ^ 2 := hsplit
        _ ≤ 2 * ((LΨ : ℝ) ^ 2 * ‖x - projH d hd dH x‖ ^ 2) +
              2 * ‖Ψ x - projY d hd T hT dY (Ψ x)‖ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hlip_sq (by norm_num)) le_rfl
        _ = 2 * (LΨ : ℝ) ^ 2 * ‖x - projH d hd dH x‖ ^ 2 +
              2 * ‖Ψ x - projY d hd T hT dY (Ψ x)‖ ^ 2 := by ring
    have htot := norm_sub_sq_le_two_mul_add
      (psiNN d hd T hT dH dY Γ_NN x) (psiApprox d hd T hT dH dY Ψ x) (Ψ x)
    calc ‖psiNN d hd T hT dH dY Γ_NN x - Ψ x‖ ^ 2
        ≤ 2 * ‖psiNN d hd T hT dH dY Γ_NN x - psiApprox d hd T hT dH dY Ψ x‖ ^ 2 +
            2 * ‖psiApprox d hd T hT dH dY Ψ x - Ψ x‖ ^ 2 := htot
      _ < 2 * δ ^ 2 + 2 * ‖psiApprox d hd T hT dH dY Ψ x - Ψ x‖ ^ 2 := by linarith
      _ ≤ 2 * δ ^ 2 + 2 * (2 * (LΨ : ℝ) ^ 2 * ‖x - projH d hd dH x‖ ^ 2 +
            2 * ‖Ψ x - projY d hd T hT dY (Ψ x)‖ ^ 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hII (by norm_num : (0 : ℝ) ≤ 2))
      _ = RHS x := by dsimp [RHS]; ring
  have hint_lt := integral_lt_integral_of_ae_lt hLHS_int hRHS_int hae_lt
  have hRHS_eq : ∫ x : H d, RHS x ∂P =
      2 * δ ^ 2 + 4 * (LΨ : ℝ) ^ 2 * projErrH d hd dH P + 4 * projErrY d hd T hT dY Ψ P := by
    have hadd1 := integral_add
      ((integrable_const (2 * δ ^ 2)).add (hintH.const_mul (4 * (LΨ : ℝ) ^ 2)))
      (hintY.const_mul 4)
    have hadd2 := integral_add (integrable_const (2 * δ ^ 2))
      (hintH.const_mul (4 * (LΨ : ℝ) ^ 2))
    have hconst : (∫ _ : H d, 2 * δ ^ 2 ∂P) = 2 * δ ^ 2 := by
      rw [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
    calc ∫ x : H d, RHS x ∂P
        = (∫ x : H d, (2 * δ ^ 2 + 4 * (LΨ : ℝ) ^ 2 * ‖x - projH d hd dH x‖ ^ 2) ∂P) +
            (∫ x : H d, 4 * ‖Ψ x - projY d hd T hT dY (Ψ x)‖ ^ 2 ∂P) := hadd1
      _ = ((∫ _ : H d, 2 * δ ^ 2 ∂P) +
              ∫ x : H d, 4 * (LΨ : ℝ) ^ 2 * ‖x - projH d hd dH x‖ ^ 2 ∂P) +
            ∫ x : H d, 4 * ‖Ψ x - projY d hd T hT dY (Ψ x)‖ ^ 2 ∂P := by rw [hadd2]
      _ = 2 * δ ^ 2 + 4 * (LΨ : ℝ) ^ 2 * projErrH d hd dH P +
            4 * projErrY d hd T hT dY Ψ P := by
          rw [hconst, integral_const_mul, integral_const_mul, projErrH_def, projErrY_def]
  rw [hRHS_eq] at hint_lt
  exact ⟨L, r, Γ_NN, hΓ_mem, hL_le, hr_le, hint_lt⟩

/-- Lemma 3.5 (`lemma:auxi`, `lop83.tex:1114-1190`, repaired sharp form): there exist
`N`-independent constants `Q_H, Q_Y ≥ 0`, dimensions `L, r`, and a neural network
`Γ_NN ∈ FNNClass dH dY L r R` satisfying the explicit `dH`-only `L, r` complexity bounds and the
double-expectation `L²` approximation error bound for every sample size `N > 0`. -/
theorem exists_fnn_approx_lipschitz {d : ℕ} (hd : 2 ≤ d) {T : ℝ} (hT : 0 < T)
    (dH dY : ℕ) (hdH : 1 ≤ dH) [MeasurableSpace (H d)] [BorelSpace (H d)]
    {P : Measure (H d)} [IsProbabilityMeasure P]
    {R : ℝ} (hR : 0 < R) (hsupp : P (Metric.closedBall (0 : H d) R)ᶜ = 0)
    {Ψ : H d → Y d T} {LΨ : ℝ≥0}
    (hΨ : LipschitzOnWith LΨ Ψ (Metric.closedBall (0 : H d) R))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q_H Q_Y : ℝ, 0 ≤ Q_H ∧ 0 ≤ Q_Y ∧
      ∃ L r : ℕ, ∃ Γ_NN ∈ FNNClass dH dY L r R,
        (L : ℝ) ≤ NeuralNetwork.ANN.lipRateDepthConst dH *
          (Real.log (R * (Real.sqrt dH * LΨ + 1) * Real.sqrt dY / δ + 1) + 1) ∧
        (r : ℝ) ≤ NeuralNetwork.ANN.lipRateParamConst dH *
          (R * (Real.sqrt dH * LΨ + 1) * Real.sqrt dY / δ + 1) ^ dH *
          (Real.log (R * (Real.sqrt dH * LΨ + 1) * Real.sqrt dY / δ + 1) + 1) ∧
        ∀ {N : ℕ}, 0 < N →
          ∫ _ : Fin N → H d, ∫ x : H d,
              ‖psiNN d hd T hT dH dY Γ_NN x - Ψ x‖ ^ 2 ∂P ∂(Measure.pi fun _ ↦ P) <
            2 * δ ^ 2 + 4 * (LΨ : ℝ) ^ 2 * (Real.sqrt (Q_H * dH / N) + projErrH d hd dH P) +
              4 * (Real.sqrt (Q_Y * dY / N) + projErrY d hd T hT dY Ψ P) := by
  rcases exists_fnn_approx_lipschitz_expectation hd hT dH dY hdH hR hsupp hΨ hδ with
    ⟨L, r, Γ_NN, hΓ, hL, hr, hint⟩
  rcases empiricalProjError_le_H hd hsupp with ⟨Q_H, hQH, h_empH_all⟩
  have hΨ_meas := aestronglyMeasurable_of_lipschitzOnWith_closedBall hsupp hΨ
  have hΨ_bd := ae_norm_le_of_lipschitzOnWith_closedBall hsupp hΨ
  rcases empiricalProjError_le_Y hd hT hΨ_meas hΨ_bd with ⟨Q_Y, hQY, h_empY_all⟩
  refine ⟨Q_H, Q_Y, hQH, hQY, L, r, Γ_NN, hΓ, hL, hr, fun {N} hN ↦ ?_⟩
  have h_empH := h_empH_all dH hN
  have h_empY := h_empY_all dY hN
  rw [integral_empProjErrH_eq hd dH hN hsupp] at h_empH
  rw [integral_empProjErrY_eq hd hT dY hN hΨ_meas hΨ_bd] at h_empY
  rw [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
  have h1 : 4 * (LΨ : ℝ) ^ 2 * projErrH d hd dH P ≤
      4 * (LΨ : ℝ) ^ 2 * (Real.sqrt (Q_H * dH / N) + projErrH d hd dH P) :=
    mul_le_mul_of_nonneg_left h_empH (by positivity)
  have h2 : 4 * projErrY d hd T hT dY Ψ P ≤
      4 * (Real.sqrt (Q_Y * dY / N) + projErrY d hd T hT dY Ψ P) :=
    mul_le_mul_of_nonneg_left h_empY (by norm_num)
  linarith

end NetworkApproximationLemma

end Papers.arxiv_2306_10685
