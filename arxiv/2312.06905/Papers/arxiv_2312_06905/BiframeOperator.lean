module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hafida Massit, Roumaissae Eljazzar, Mohamed
   Rossafi, "Continuous biframes in Hilbert Spaces", arXiv:2312.06905,
   https://arxiv.org/abs/2312.06905. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06905.OperatorCalculus

/-!
# Biframe Operator Properties, Reconstruction, and Operator Transformations

This module formalizes the core properties of the continuous biframe operator `biframeOperator`
and transformations of continuous biframes in Hilbert spaces: specializations to continuous frames
and controlled continuous frames (`Remark 3.2`), positivity, invertibility, and symmetry of
continuous biframes (`Theorem 3.5` / `t4` and `Corollary 3.7`), weak and Bochner reconstruction
formulas (`Theorem 3.8` / `eq. 3`), the repaired characterization of continuous biframes via
positivity and invertibility (`Theorem 3.10` / `t8`), invariance of Riesz bases under biframe
duality (`Theorem 3.11` / `t3.10`), and operator-action characterizations for continuous biframes
and Parseval continuous biframes (`Remark 3.12`, `Theorem 3.13` / `t3.12`, `Corollary 3.14` /
`c13`, and `Remark 3.15`).

## Main declarations

* `Papers.arxiv_2312_06905.IsContinuousBiframe.isContinuousFrame_self`,
  `Papers.arxiv_2312_06905.IsContinuousBiframe.isControlledContinuousFrame_of_comp`,
  `Papers.arxiv_2312_06905.IsContinuousBiframe.isBiControlledContinuousFrame_of_comp`:
  specializations to continuous frames and controlled continuous frames (`Remark 3.2`).
* `Papers.arxiv_2312_06905.IsContinuousBiframe.biframeOperator_isPositive`,
  `Papers.arxiv_2312_06905.IsContinuousBiframe.biframeOperator_isUnit`,
  `Papers.arxiv_2312_06905.isContinuousBiframe_swap_iff`,
  `Papers.arxiv_2312_06905.IsContinuousBiframe.isPairFrame`:
  positivity, invertibility, swap symmetry, and pair-frame property
  (`Theorem 3.5`, `Corollary 3.7`).
* `Papers.arxiv_2312_06905.biframe_weak_reconstruction_right`,
  `Papers.arxiv_2312_06905.biframe_weak_reconstruction_left`,
  `Papers.arxiv_2312_06905.biframe_reconstruction_right`,
  `Papers.arxiv_2312_06905.biframe_reconstruction_left`:
  weak and Bochner reconstruction formulas (`Theorem 3.8`).
* `Papers.arxiv_2312_06905.isUnit_of_isPositive_of_lower_bound`,
  `Papers.arxiv_2312_06905.isContinuousBiframe_iff_isPositive_and_isUnit`:
  repaired operator characterization of continuous biframes (`Theorem 3.10`).
* `Papers.arxiv_2312_06905.isContinuousBiframe_isRieszBasis_iff`:
  Riesz basis equivalence across a discrete continuous biframe (`Theorem 3.11`).
* `Papers.arxiv_2312_06905.comp_isContinuousBiframe_iff`,
  `Papers.arxiv_2312_06905.comp_isParsevalContinuousBiframe_iff`,
  `Papers.arxiv_2312_06905.comp_isParsevalContinuousBiframe_of_parseval_iff`,
  `Papers.arxiv_2312_06905.comp_isParsevalContinuousBiframe_of_dual_iff`,
  `Papers.arxiv_2312_06905.isDualContinuousFrame_of_isBiorthogonal`,
  `Papers.arxiv_2312_06905.hilbertBasis_comp_isParsevalContinuousBiframe_iff`:
  operator transformations of continuous and Parseval biframes (`Theorem 3.13`, `Corollary 3.14`,
  `Remark 3.15`).

## Source correspondence

* `main.tex` Section 3 (`Remark 3.2`, `t4`, `Corollary 3.7`, `eq. 3`, `t8`, `t3.10`,
  `Remark 3.12`, `t3.12`, `c13`, `Remark 3.15`).

## Formalization Notes

* `Theorem 3.10` (`t8`): the source states that `(Ξ, Φ)` is a continuous biframe iff
  `𝒯_{Ξ,Φ}` is positive and bounded; as shown in the source's own proof (`eq. 5`), bounded
  below (`IsUnit (biframeOperator ℂ μ Ξ Φ)`) is required. Documented in
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2312_06905

open MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace NNReal

section Specializations

variable {𝕜 Ω H : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- If `(Ξ, Ξ)` forms a continuous biframe, then `Ξ` is a continuous frame (`Remark 3.2(i)`). -/
theorem IsContinuousBiframe.isContinuousFrame_self {μ : Measure Ω} {Ξ : Ω → H}
    (h : IsContinuousBiframe 𝕜 μ Ξ Ξ) : IsContinuousFrame 𝕜 μ Ξ := by
  rw [isContinuousBiframe_def] at h
  rcases h with ⟨hmΞ, _, C, D, hC, hD, hbound⟩
  rw [isContinuousFrame_def]
  refine ⟨hmΞ, C, D, hC, hD, fun ξ ↦ ?_⟩
  rcases hbound ξ with ⟨hint, r, hr, hlow, hupp⟩
  have heq : (fun ω ↦ ⟪ξ, Ξ ω⟫_𝕜 * ⟪Ξ ω, ξ⟫_𝕜) =
      fun ω ↦ ((‖⟪ξ, Ξ ω⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    ext ω
    rw [← inner_conj_symm (Ξ ω) ξ, RCLike.mul_conj, ← RCLike.ofReal_pow]
  rw [heq] at hint hr
  have hint_real : Integrable (fun ω ↦ ‖⟪ξ, Ξ ω⟫_𝕜‖ ^ 2) μ := by
    have hre := (RCLike.reCLM (K := 𝕜)).integrable_comp hint
    simpa [RCLike.ofReal_re] using hre
  have hr_eq : r = ∫ ω, ‖⟪ξ, Ξ ω⟫_𝕜‖ ^ 2 ∂μ := by
    have hre := congrArg (RCLike.re : 𝕜 → ℝ) hr
    have hcomm := (RCLike.reCLM (K := 𝕜)).integral_comp_comm hint
    simp only [RCLike.reCLM_apply, RCLike.ofReal_re] at hre hcomm
    exact hre.trans hcomm.symm
  refine ⟨hint_real, ?_, ?_⟩
  · rw [← hr_eq]; exact hlow
  · rw [← hr_eq]; exact hupp

/-- If `(Ξ, U ∘ Ξ)` forms a continuous biframe for an invertible `U : H →L[𝕜] H`, then `Ξ` is a
`U`-controlled continuous frame (`Remark 3.2(ii)`). -/
theorem IsContinuousBiframe.isControlledContinuousFrame_of_comp {μ : Measure Ω}
    {U : H →L[𝕜] H} {Ξ : Ω → H}
    (hU : IsUnit U) (h : IsContinuousBiframe 𝕜 μ Ξ (fun ω ↦ U (Ξ ω))) :
    IsControlledContinuousFrame 𝕜 μ U Ξ := by
  rw [isContinuousBiframe_def] at h
  rw [isControlledContinuousFrame_def]
  rcases h with ⟨hmΞ, _, C, D, hC, hD, hbound⟩
  refine ⟨hU, hmΞ, C, max C D, hC, le_max_left _ _, fun ξ ↦ ?_⟩
  rcases hbound ξ with ⟨hint, r, hr, hlow, hupp⟩
  refine ⟨hint, r, hr, hlow, ?_⟩
  by_cases hH : Subsingleton H
  · have hξ0 : ξ = 0 := Subsingleton.elim ξ 0
    simp only [hξ0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at hupp ⊢
    exact hupp
  · rw [not_subsingleton_iff_nontrivial] at hH
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    rcases hbound x with ⟨_, rx, _, hlowx, huppx⟩
    have hxpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have hCD : C ≤ D := by nlinarith
    exact le_trans hupp (mul_le_mul_of_nonneg_right (le_max_right C D) (sq_nonneg _))

/-- If `(T ∘ Ξ, U ∘ Ξ)` forms a continuous biframe for invertible `T, U : H →L[𝕜] H`, then `Ξ` is
a `(T, U)`-controlled continuous frame (`Remark 3.2(iii)`). -/
theorem IsContinuousBiframe.isBiControlledContinuousFrame_of_comp [CompleteSpace H]
    {μ : Measure Ω} {T U : H →L[𝕜] H} {Ξ : Ω → H}
    (hT : IsUnit T) (hU : IsUnit U)
    (h : IsContinuousBiframe 𝕜 μ (fun ω ↦ T (Ξ ω)) (fun ω ↦ U (Ξ ω))) :
    IsBiControlledContinuousFrame 𝕜 μ T U Ξ := by
  rw [isContinuousBiframe_def] at h
  rw [isBiControlledContinuousFrame_def]
  rcases h with ⟨hmT, _, C, D, hC, hD, hbound⟩
  obtain ⟨uT, huT⟩ := hT
  have hmΞ : IsWeaklyMeasurable 𝕜 Ξ := by
    rw [isWeaklyMeasurable_def] at hmT ⊢
    intro ξ
    have heq : (fun ω ↦ ⟪ξ, Ξ ω⟫_𝕜) = fun ω ↦ ⟪uT.inv.adjoint ξ, T (Ξ ω)⟫_𝕜 := by
      ext ω
      rw [adjoint_inner_left, ← huT]
      exact congrArg (inner 𝕜 ξ) (DFunLike.congr_fun uT.inv_mul (Ξ ω)).symm
    rw [heq]
    exact hmT (uT.inv.adjoint ξ)
  refine ⟨⟨uT, huT⟩, hU, hmΞ, C, max C D, hC, le_max_left _ _, fun ξ ↦ ?_⟩
  rcases hbound ξ with ⟨hint, r, hr, hlow, hupp⟩
  refine ⟨hint, r, hr, hlow, ?_⟩
  by_cases hH : Subsingleton H
  · have hξ0 : ξ = 0 := Subsingleton.elim ξ 0
    simp only [hξ0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at hupp ⊢
    exact hupp
  · rw [not_subsingleton_iff_nontrivial] at hH
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    rcases hbound x with ⟨_, rx, _, hlowx, huppx⟩
    have hxpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have hCD : C ≤ D := by nlinarith
    exact le_trans hupp (mul_le_mul_of_nonneg_right (le_max_right C D) (sq_nonneg _))

/-- Swapping the two families in a continuous biframe yields a continuous biframe
(`Theorem 3.5(ii)`). -/
theorem IsContinuousBiframe.swap {μ : Measure Ω} {Ξ Φ : Ω → H}
    (h : IsContinuousBiframe 𝕜 μ Ξ Φ) : IsContinuousBiframe 𝕜 μ Φ Ξ := by
  rw [isContinuousBiframe_def] at h ⊢
  rcases h with ⟨hmΞ, hmΦ, C, D, hC, hD, hbound⟩
  refine ⟨hmΦ, hmΞ, C, D, hC, hD, fun ξ ↦ ?_⟩
  rcases hbound ξ with ⟨hint, r, hr, hlow, hupp⟩
  have heq : (fun ω ↦ ⟪ξ, Φ ω⟫_𝕜 * ⟪Ξ ω, ξ⟫_𝕜) =
      fun ω ↦ starRingEnd 𝕜 (⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, ξ⟫_𝕜) := by
    ext ω
    simp only [map_mul, inner_conj_symm]
    exact mul_comm (⟪ξ, Φ ω⟫_𝕜) (⟪Ξ ω, ξ⟫_𝕜)
  have hconj := (RCLike.conjCLE (K := 𝕜)).integral_comp_comm (μ := μ)
    (fun ω ↦ ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, ξ⟫_𝕜)
  simp only [RCLike.conjCLE_apply] at hconj
  refine ⟨?_, r, ?_, hlow, hupp⟩
  · rw [heq]
    exact (RCLike.conjCLE (K := 𝕜)).toContinuousLinearMap.integrable_comp hint
  · rw [heq, hconj, ← hr, RCLike.conj_ofReal]

/-- Symmetry of continuous biframes (`Theorem 3.5(ii)` / `t4`): `(Ξ, Φ)` is a continuous
biframe if and only if `(Φ, Ξ)` is a continuous biframe. -/
theorem isContinuousBiframe_swap_iff {μ : Measure Ω} {Ξ Φ : Ω → H} :
    IsContinuousBiframe 𝕜 μ Ξ Φ ↔ IsContinuousBiframe 𝕜 μ Φ Ξ :=
  ⟨IsContinuousBiframe.swap, IsContinuousBiframe.swap⟩

end Specializations

section OperatorProperties

variable {Ω H : Type*} [MeasurableSpace Ω]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The biframe operator of any continuous biframe over `ℂ` is positive (`Theorem 3.5(i)`). -/
theorem IsContinuousBiframe.biframeOperator_isPositive {μ : Measure Ω} {Ξ Φ : Ω → H}
    (h : IsContinuousBiframe ℂ μ Ξ Φ) :
    (biframeOperator ℂ μ Ξ Φ).IsPositive :=
  nonneg_iff_isPositive.mp h.isStrictlyPositive_biframeOperator.nonneg

/-- The biframe operator of any continuous biframe over `ℂ` is invertible (`Theorem 3.5(i)`). -/
theorem IsContinuousBiframe.biframeOperator_isUnit {μ : Measure Ω} {Ξ Φ : Ω → H}
    (h : IsContinuousBiframe ℂ μ Ξ Φ) :
    IsUnit (biframeOperator ℂ μ Ξ Φ) :=
  h.isStrictlyPositive_biframeOperator.isUnit

/-- Every continuous biframe over `ℂ` forms a pair frame (`Corollary 3.7`). -/
theorem IsContinuousBiframe.isPairFrame {μ : Measure Ω} {Ξ Φ : Ω → H}
    (h : IsContinuousBiframe ℂ μ Ξ Φ) :
    IsPairFrame ℂ μ Ξ Φ := by
  have ⟨hmΞ, hmΦ, _⟩ := isContinuousBiframe_def.mp h
  rw [isPairFrame_def]
  exact ⟨hmΞ, hmΦ, h.hasBoundedBiframeForm, h.biframeOperator_isUnit⟩

private lemma eq_integral_smul_of_weak {μ : Measure Ω} {A B : Ω → H} {ξ : H}
    (hint : Integrable (fun ω ↦ ⟪A ω, ξ⟫_ℂ • B ω) μ)
    (hweak : ∀ η : H, ⟪ξ, η⟫_ℂ = ∫ ω, ⟪ξ, A ω⟫_ℂ * ⟪B ω, η⟫_ℂ ∂μ) :
    ξ = ∫ ω, ⟪A ω, ξ⟫_ℂ • B ω ∂μ := by
  refine ext_inner_right ℂ fun η ↦ ?_
  have hcomm := ((innerSL ℂ) η).integral_comp_comm hint
  simp only [innerSL_apply_apply] at hcomm
  have hconj1 : (∫ ω, starRingEnd ℂ (⟪ξ, A ω⟫_ℂ * ⟪B ω, η⟫_ℂ) ∂μ) =
      starRingEnd ℂ (∫ ω, ⟪ξ, A ω⟫_ℂ * ⟪B ω, η⟫_ℂ ∂μ) :=
    (RCLike.conjCLE (K := ℂ)).integral_comp_comm (fun ω ↦ ⟪ξ, A ω⟫_ℂ * ⟪B ω, η⟫_ℂ)
  have hconj2 : (fun ω ↦ starRingEnd ℂ (⟪ξ, A ω⟫_ℂ * ⟪B ω, η⟫_ℂ)) =
      fun ω ↦ ⟪η, ⟪A ω, ξ⟫_ℂ • B ω⟫_ℂ := by
    ext ω
    simp only [map_mul, inner_conj_symm, inner_smul_right]
  rw [hconj2, hcomm] at hconj1
  have h1 := congrArg (starRingEnd ℂ) (hweak η)
  rw [← hconj1] at h1
  have h2 := congrArg (starRingEnd ℂ) h1
  simpa [inner_conj_symm] using h2

/-- Right weak reconstruction formula for a continuous biframe (`Theorem 3.8` / `eq. 3`):
`⟪ξ, η⟫_ℂ = ∫ ω, ⟪ξ, Ξ ω⟫_ℂ * ⟪𝒯_{Ξ,Φ}⁻¹ (Φ ω), η⟫_ℂ ∂μ`. -/
theorem biframe_weak_reconstruction_right {μ : Measure Ω} {Ξ Φ : Ω → H}
    (h : IsContinuousBiframe ℂ μ Ξ Φ) (ξ η : H) :
    ⟪ξ, η⟫_ℂ =
      ∫ ω, ⟪ξ, Ξ ω⟫_ℂ * ⟪h.isStrictlyPositive_biframeOperator.isUnit.unit.inv (Φ ω), η⟫_ℂ ∂μ := by
  let u := h.isStrictlyPositive_biframeOperator.isUnit.unit
  have hu : (u : H →L[ℂ] H) = biframeOperator ℂ μ Ξ Φ :=
    h.isStrictlyPositive_biframeOperator.isUnit.unit_spec
  have heq : (fun ω ↦ ⟪ξ, Ξ ω⟫_ℂ * ⟪u.inv (Φ ω), η⟫_ℂ) =
      fun ω ↦ ⟪ξ, Ξ ω⟫_ℂ * ⟪Φ ω, u.inv.adjoint η⟫_ℂ := by
    ext ω; rw [adjoint_inner_right]
  rw [heq, ← h.inner_biframeOperator_apply ξ (u.inv.adjoint η), adjoint_inner_right, ← hu]
  exact congrArg (fun z ↦ ⟪z, η⟫_ℂ) (DFunLike.congr_fun u.inv_mul ξ).symm

/-- Left weak reconstruction formula for a continuous biframe (`Theorem 3.8` / `eq. 3`):
`⟪ξ, η⟫_ℂ = ∫ ω, ⟪ξ, 𝒯_{Φ,Ξ}⁻¹ (Ξ ω)⟫_ℂ * ⟪Φ ω, η⟫_ℂ ∂μ`. -/
theorem biframe_weak_reconstruction_left {μ : Measure Ω} {Ξ Φ : Ω → H}
    (h : IsContinuousBiframe ℂ μ Ξ Φ) (ξ η : H) :
    ⟪ξ, η⟫_ℂ =
      ∫ ω, ⟪ξ, h.swap.isStrictlyPositive_biframeOperator.isUnit.unit.inv (Ξ ω)⟫_ℂ *
        ⟪Φ ω, η⟫_ℂ ∂μ := by
  let v := h.swap.isStrictlyPositive_biframeOperator.isUnit.unit
  have hv : (v : H →L[ℂ] H) = biframeOperator ℂ μ Φ Ξ :=
    h.swap.isStrictlyPositive_biframeOperator.isUnit.unit_spec
  have heq : (fun ω ↦ ⟪ξ, v.inv (Ξ ω)⟫_ℂ * ⟪Φ ω, η⟫_ℂ) =
      fun ω ↦ ⟪v.inv.adjoint ξ, Ξ ω⟫_ℂ * ⟪Φ ω, η⟫_ℂ := by
    ext ω; rw [adjoint_inner_left]
  rw [heq, ← h.inner_biframeOperator_apply (v.inv.adjoint ξ) η]
  have hadj : (biframeOperator ℂ μ Ξ Φ) (v.inv.adjoint ξ) = ξ := by
    have hvadj : (v : H →L[ℂ] H).adjoint = biframeOperator ℂ μ Ξ Φ := by
      rw [hv]; exact adjoint_biframeOperator h.swap.hasBoundedBiframeForm
    rw [← hvadj]
    have hmul : (v.inv : H →L[ℂ] H) ∘L (v : H →L[ℂ] H) = 1 := v.inv_mul
    have hcomp : (v : H →L[ℂ] H).adjoint ∘L v.inv.adjoint = 1 := by
      rw [← adjoint_comp, hmul, adjoint_one]
    exact DFunLike.congr_fun hcomp ξ
  rw [hadj]

/-- Right Bochner reconstruction formula for a continuous biframe (`Theorem 3.8` / `eq. 3`):
when `ω ↦ ⟪Ξ ω, ξ⟫_ℂ • 𝒯_{Ξ,Φ}⁻¹ (Φ ω)` is Bochner integrable,
`ξ = ∫ ω, ⟪Ξ ω, ξ⟫_ℂ • 𝒯_{Ξ,Φ}⁻¹ (Φ ω) ∂μ`. -/
theorem biframe_reconstruction_right {μ : Measure Ω} {Ξ Φ : Ω → H}
    (h : IsContinuousBiframe ℂ μ Ξ Φ) {ξ : H}
    (hint : Integrable
      (fun ω ↦ ⟪Ξ ω, ξ⟫_ℂ • h.isStrictlyPositive_biframeOperator.isUnit.unit.inv (Φ ω)) μ) :
    ξ = ∫ ω, ⟪Ξ ω, ξ⟫_ℂ • h.isStrictlyPositive_biframeOperator.isUnit.unit.inv (Φ ω) ∂μ :=
  eq_integral_smul_of_weak hint (biframe_weak_reconstruction_right h ξ)

/-- Left Bochner reconstruction formula for a continuous biframe (`Theorem 3.8` / `eq. 3`):
when `ω ↦ ⟪𝒯_{Φ,Ξ}⁻¹ (Ξ ω), ξ⟫_ℂ • Φ ω` is Bochner integrable,
`ξ = ∫ ω, ⟪𝒯_{Φ,Ξ}⁻¹ (Ξ ω), ξ⟫_ℂ • Φ ω ∂μ`. -/
theorem biframe_reconstruction_left {μ : Measure Ω} {Ξ Φ : Ω → H}
    (h : IsContinuousBiframe ℂ μ Ξ Φ) {ξ : H}
    (hint : Integrable
      (fun ω ↦ ⟪h.swap.isStrictlyPositive_biframeOperator.isUnit.unit.inv (Ξ ω), ξ⟫_ℂ • Φ ω) μ) :
    ξ = ∫ ω, ⟪h.swap.isStrictlyPositive_biframeOperator.isUnit.unit.inv (Ξ ω), ξ⟫_ℂ • Φ ω ∂μ :=
  eq_integral_smul_of_weak hint (biframe_weak_reconstruction_left h ξ)

/-- A positive bounded operator `T : H →L[ℂ] H` on a complex Hilbert space is invertible if and
only if it is bounded below (`eq. 5` in `Theorem 3.10`). -/
theorem isUnit_of_isPositive_of_lower_bound {T : H →L[ℂ] H} (hT : T.IsPositive) :
    IsUnit T ↔ ∃ a : ℝ, 0 < a ∧ ∀ ξ : H, a * ‖ξ‖ ≤ ‖T ξ‖ := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨(‖(u.inv : H →L[ℂ] H)‖ + 1)⁻¹, inv_pos.mpr (by positivity), fun ξ ↦ ?_⟩
    rw [inv_mul_le_iff₀ (by positivity)]
    have h1 : u.inv (T ξ) = ξ := by
      rw [← hu]; exact DFunLike.congr_fun u.inv_mul ξ
    calc ‖ξ‖ = ‖u.inv (T ξ)‖ := by rw [h1]
      _ ≤ ‖(u.inv : H →L[ℂ] H)‖ * ‖T ξ‖ := le_opNorm _ _
      _ ≤ (‖(u.inv : H →L[ℂ] H)‖ + 1) * ‖T ξ‖ := by gcongr; linarith
  · rintro ⟨a, ha, hlow⟩
    by_cases hH : Subsingleton H
    · exact isUnit_of_subsingleton T
    rw [not_subsingleton_iff_nontrivial] at hH
    let D : ℝ := ‖T‖ + 1
    have hD : 0 < D := by positivity
    let C : ℝ := a ^ 2 / D
    have hC : 0 < C := div_pos (sq_pos_of_pos ha) hD
    have hre_bound : ∀ ξ : H, C * ‖ξ‖ ^ 2 ≤ RCLike.re ⟪T ξ, ξ⟫_ℂ ∧
        RCLike.re ⟪T ξ, ξ⟫_ℂ ≤ D * ‖ξ‖ ^ 2 := by
      intro ξ
      have hre_nonneg : 0 ≤ RCLike.re ⟪T ξ, ξ⟫_ℂ := hT.2 ξ
      refine ⟨?_, ?_⟩
      · have hsq1 : a ^ 2 * ‖ξ‖ ^ 2 ≤ ‖T ξ‖ ^ 2 := by
          have h := pow_le_pow_left₀ (by positivity) (hlow ξ) 2
          simpa [mul_pow] using h
        have hsq2 : ‖T ξ‖ ^ 2 ≤ D * RCLike.re ⟪T ξ, ξ⟫_ℂ := by
          calc ‖T ξ‖ ^ 2 ≤ ‖T‖ * RCLike.re ⟪T ξ, ξ⟫_ℂ :=
                norm_apply_sq_le_opNorm_mul_re_inner hT ξ
            _ ≤ (‖T‖ + 1) * RCLike.re ⟪T ξ, ξ⟫_ℂ := by gcongr; linarith
        dsimp only [C]
        rw [div_mul_eq_mul_div, div_le_iff₀ hD]
        linarith
      · calc RCLike.re ⟪T ξ, ξ⟫_ℂ ≤ ‖⟪T ξ, ξ⟫_ℂ‖ := RCLike.re_le_norm _
          _ ≤ ‖T ξ‖ * ‖ξ‖ := norm_inner_le_norm _ _
          _ ≤ (‖T‖ * ‖ξ‖) * ‖ξ‖ := mul_le_mul_of_nonneg_right (le_opNorm _ _) (norm_nonneg _)
          _ = ‖T‖ * ‖ξ‖ ^ 2 := by ring
          _ ≤ D * ‖ξ‖ ^ 2 := by dsimp only [D]; gcongr; linarith
    have hCD : C ≤ D := by
      obtain ⟨x, hx⟩ := exists_ne (0 : H)
      have hxpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      rcases hre_bound x with ⟨h1, h2⟩
      nlinarith
    let A : H →L[ℂ] H := 1 - ((D⁻¹ : ℝ) : ℂ) • T
    have hA_re : ∀ ξ : H, RCLike.re ⟪A ξ, ξ⟫_ℂ = ‖ξ‖ ^ 2 - D⁻¹ * RCLike.re ⟪T ξ, ξ⟫_ℂ := by
      intro ξ
      have h1 : ⟪A ξ, ξ⟫_ℂ = ⟪ξ, ξ⟫_ℂ - ((D⁻¹ : ℝ) : ℂ) * ⟪T ξ, ξ⟫_ℂ := by
        simp [A, inner_sub_left, inner_smul_left]
      rw [h1, inner_self_eq_norm_sq_to_K]
      simp [sq]
    have hApos : A.IsPositive := by
      rw [ContinuousLinearMap.isPositive_def]
      refine ⟨fun x y ↦ ?_, fun ξ ↦ ?_⟩
      · have hadjA : A.adjoint = A := by
          rw [← star_eq_adjoint]
          simp only [A, star_sub, star_one, star_smul, Complex.star_def, Complex.conj_ofReal,
            star_eq_adjoint, hT.isSelfAdjoint.adjoint_eq]
        change ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ
        rw [← adjoint_inner_left, hadjA]
      · rw [ContinuousLinearMap.reApplyInnerSelf_apply, hA_re]
        have h1 : D⁻¹ * RCLike.re ⟪T ξ, ξ⟫_ℂ ≤ D⁻¹ * (D * ‖ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hre_bound ξ).2 (inv_nonneg.mpr hD.le)
        have h2 : D⁻¹ * (D * ‖ξ‖ ^ 2) = ‖ξ‖ ^ 2 := by
          rw [← mul_assoc, inv_mul_cancel₀ hD.ne', one_mul]
        linarith
    have hA_bound : ∀ ξ : H, RCLike.re ⟪A ξ, ξ⟫_ℂ ≤ ((D - C) / D) * ‖ξ‖ ^ 2 := by
      intro ξ
      rw [hA_re]
      have h1 : D⁻¹ * (C * ‖ξ‖ ^ 2) ≤ D⁻¹ * RCLike.re ⟪T ξ, ξ⟫_ℂ :=
        mul_le_mul_of_nonneg_left (hre_bound ξ).1 (inv_nonneg.mpr hD.le)
      have h2 : ‖ξ‖ ^ 2 - D⁻¹ * (C * ‖ξ‖ ^ 2) = ((D - C) / D) * ‖ξ‖ ^ 2 := by
        field_simp
      linarith
    have hA_opNorm : ‖A‖ ≤ (D - C) / D := by
      have hratio_nonneg : 0 ≤ (D - C) / D := div_nonneg (sub_nonneg.mpr hCD) hD.le
      have hsqrt : ‖A‖ ≤ Real.sqrt (‖A‖ * ((D - C) / D)) := by
        refine ContinuousLinearMap.opNorm_le_bound A (Real.sqrt_nonneg _) fun y ↦ ?_
        have hy1 := norm_apply_sq_le_opNorm_mul_re_inner hApos y
        have hy2 := mul_le_mul_of_nonneg_left (hA_bound y) (norm_nonneg A)
        have hsq : ‖A y‖ ^ 2 ≤ (Real.sqrt (‖A‖ * ((D - C) / D)) * ‖y‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg (norm_nonneg A) hratio_nonneg)]
          nlinarith
        nlinarith [norm_nonneg (A y),
          mul_nonneg (Real.sqrt_nonneg (‖A‖ * ((D - C) / D))) (norm_nonneg y)]
      have hsq_norm : ‖A‖ ^ 2 ≤ ‖A‖ * ((D - C) / D) := by
        have h := pow_le_pow_left₀ (norm_nonneg A) hsqrt 2
        rwa [Real.sq_sqrt (mul_nonneg (norm_nonneg A) hratio_nonneg)] at h
      by_cases hA0 : ‖A‖ = 0
      · rw [hA0]; exact hratio_nonneg
      · have hApos_norm : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg A) (Ne.symm hA0)
        nlinarith
    have hAnorm : ‖(1 : H →L[ℂ] H) - ((D⁻¹ : ℝ) : ℂ) • T‖ < 1 := by
      refine lt_of_le_of_lt hA_opNorm ?_
      rw [div_lt_one hD]
      linarith
    obtain ⟨u, hu⟩ := isUnit_of_norm_one_sub_lt_one hAnorm
    have hDu : ((D : ℝ) : ℂ) • (u : H →L[ℂ] H) = T := by
      rw [hu, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hD.ne', Complex.ofReal_one, one_smul]
    refine ⟨⟨T, ((D⁻¹ : ℝ) : ℂ) • (u.inv : H →L[ℂ] H), ?_, ?_⟩, rfl⟩
    · rw [← hDu, smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hD.ne', Complex.ofReal_one, one_smul]
      exact u.mul_inv
    · rw [← hDu, mul_smul_comm, smul_mul_assoc, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hD.ne', Complex.ofReal_one, one_smul]
      exact u.inv_mul

/-- Repaired characterization of continuous biframes (`Theorem 3.10` / `t8`):
weakly measurable families `(Ξ, Φ)` form a continuous biframe over `ℂ` if and only if they have a
bounded biframe sesquilinear form and `biframeOperator ℂ μ Ξ Φ` is positive and invertible. -/
theorem isContinuousBiframe_iff_isPositive_and_isUnit {μ : Measure Ω} {Ξ Φ : Ω → H}
    (hmΞ : IsWeaklyMeasurable ℂ Ξ) (hmΦ : IsWeaklyMeasurable ℂ Φ) :
    IsContinuousBiframe ℂ μ Ξ Φ ↔
      HasBoundedBiframeForm ℂ μ Ξ Φ ∧
        (biframeOperator ℂ μ Ξ Φ).IsPositive ∧ IsUnit (biframeOperator ℂ μ Ξ Φ) := by
  constructor
  · intro h
    exact ⟨h.hasBoundedBiframeForm, h.biframeOperator_isPositive, h.biframeOperator_isUnit⟩
  · rintro ⟨hb, hpos, hu⟩
    have hsp : IsStrictlyPositive (biframeOperator ℂ μ Ξ Φ) :=
      IsStrictlyPositive.iff_of_unital.mpr ⟨nonneg_iff_isPositive.mpr hpos, hu⟩
    exact isContinuousBiframe_of_isStrictlyPositive_biframeOperator hmΞ hmΦ hb hsp

end OperatorProperties

section RieszAndTransformations

variable {Ω H : Type*} [MeasurableSpace Ω]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isContinuousBiframe_isRieszBasis_imp [Countable Ω] [MeasurableSingletonClass Ω]
    {Ξ Φ : Ω → H} (h : IsContinuousBiframe ℂ (Measure.count : Measure Ω) Ξ Φ)
    (hΞ : IsRieszBasis ℂ Ξ) : IsRieszBasis ℂ Φ := by
  rcases Papers.arxiv_2312_06905.isRieszBasis_def.mp hΞ with ⟨U, e, hU, hΞ_eq⟩
  obtain ⟨uU, huU⟩ := hU
  let S : H →L[ℂ] H :=
    biframeOperator ℂ (Measure.count : Measure Ω) Ξ Φ ∘L (uU.inv.adjoint : H →L[ℂ] H)
  have hS : IsUnit S := by
    refine h.biframeOperator_isUnit.mul ?_
    refine ⟨⟨uU.inv.adjoint, (uU : H →L[ℂ] H).adjoint, ?_, ?_⟩, rfl⟩
    · have hmul : (uU : H →L[ℂ] H) ∘L (uU.inv : H →L[ℂ] H) = 1 := uU.mul_inv
      change uU.inv.adjoint ∘L (uU : H →L[ℂ] H).adjoint = 1
      rw [← adjoint_comp, hmul, adjoint_one]
    · have hmul : (uU.inv : H →L[ℂ] H) ∘L (uU : H →L[ℂ] H) = 1 := uU.inv_mul
      change (uU : H →L[ℂ] H).adjoint ∘L uU.inv.adjoint = 1
      rw [← adjoint_comp, hmul, adjoint_one]
  rw [Papers.arxiv_2312_06905.isRieszBasis_def]
  refine ⟨S, e, hS, fun k ↦ ext_inner_right ℂ fun η ↦ ?_⟩
  simp only [S, comp_apply]
  rw [h.inner_biframeOperator_apply (uU.inv.adjoint (e k)) η]
  have ⟨_, _, hM⟩ := hasBoundedBiframeForm_def.mp h.hasBoundedBiframeForm
  have hint := (hM (uU.inv.adjoint (e k)) η).1
  rw [integral_countable hint]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  classical
  have hterm : ∀ ω : Ω, ⟪uU.inv.adjoint (e k), Ξ ω⟫_ℂ * ⟪Φ ω, η⟫_ℂ =
      if ω = k then ⟪Φ k, η⟫_ℂ else 0 := by
    intro ω
    rw [adjoint_inner_left, hΞ_eq ω, ← huU]
    have hinv : uU.inv ((uU : H →L[ℂ] H) (e ω)) = e ω := DFunLike.congr_fun uU.inv_mul (e ω)
    rw [hinv]
    by_cases hωk : ω = k
    · subst hωk
      simp [inner_self_eq_norm_sq_to_K, e.orthonormal.1 ω]
    · have horth : ⟪e k, e ω⟫_ℂ = 0 := e.orthonormal.2 (Ne.symm hωk)
      simp [hωk, horth]
  simp_rw [hterm]
  rw [tsum_eq_single k (fun ω hωk ↦ ite_eq_right_iff.mpr fun h' ↦ False.elim (hωk h')),
    ite_eq_left_iff.mpr fun h' ↦ False.elim (h' rfl)]

/-- If `(Ξ, Φ)` forms a discrete continuous biframe, then `Ξ` is a Riesz basis if and only if `Φ`
is a Riesz basis (`Theorem 3.11` / `t3.10`). -/
theorem isContinuousBiframe_isRieszBasis_iff [Countable Ω] [MeasurableSingletonClass Ω]
    {Ξ Φ : Ω → H} (h : IsContinuousBiframe ℂ (Measure.count : Measure Ω) Ξ Φ) :
    IsRieszBasis ℂ Ξ ↔ IsRieszBasis ℂ Φ :=
  ⟨isContinuousBiframe_isRieszBasis_imp h, isContinuousBiframe_isRieszBasis_imp h.swap⟩

private lemma isWeaklyMeasurable_comp {Ξ : Ω → H}
    (hm : IsWeaklyMeasurable ℂ Ξ) (S : H →L[ℂ] H) :
    IsWeaklyMeasurable ℂ (fun ω ↦ S (Ξ ω)) := by
  rw [isWeaklyMeasurable_def] at hm ⊢
  intro ξ
  have heq : (fun ω ↦ ⟪ξ, S (Ξ ω)⟫_ℂ) = fun ω ↦ ⟪S.adjoint ξ, Ξ ω⟫_ℂ := by
    ext ω; rw [← adjoint_inner_left]
  rw [heq]
  exact hm (S.adjoint ξ)

omit [CompleteSpace H] in
private lemma eq_of_inner_self_eq_complex {A B : H →L[ℂ] H}
    (h : ∀ ξ : H, ⟪A ξ, ξ⟫_ℂ = ⟪B ξ, ξ⟫_ℂ) : A = B := by
  have hzero : ∀ ξ : H, ⟪(A - B) ξ, ξ⟫_ℂ = 0 := fun ξ ↦ by
    simp only [sub_apply, inner_sub_left, h ξ, sub_self]
  refine ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
  have hpol : (4 : ℂ) * ⟪(A - B) u, v⟫_ℂ =
      ⟪(A - B) (u + v), u + v⟫_ℂ - ⟪(A - B) (u - v), u - v⟫_ℂ -
      Complex.I * ⟪(A - B) (u + Complex.I • v), u + Complex.I • v⟫_ℂ +
      Complex.I * ⟪(A - B) (u - Complex.I • v), u - Complex.I • v⟫_ℂ := by
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [hzero (u + v), hzero (u - v), hzero (u + Complex.I • v),
    hzero (u - Complex.I • v)] at hpol
  simp only [sub_self, mul_zero, add_zero] at hpol
  have h4 : (4 : ℂ) * ⟪(A - B) u, v⟫_ℂ = 0 := hpol
  have h0 : ⟪(A - B) u, v⟫_ℂ = 0 := mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) (by simpa using h4)
  have hdiff : ⟪A u, v⟫_ℂ - ⟪B u, v⟫_ℂ = 0 := by simpa [sub_apply, inner_sub_left] using h0
  exact sub_eq_zero.mp hdiff

/-- Characterization of bounded operator pairs `(S, U)` mapping a continuous biframe `(Ξ, Φ)` to a
continuous biframe `(S ∘ Ξ, U ∘ Φ)` (`Theorem 3.13(i)` / `t3.12`). -/
theorem comp_isContinuousBiframe_iff {μ : Measure Ω} {Ξ Φ : Ω → H}
    (h : IsContinuousBiframe ℂ μ Ξ Φ) (S U : H →L[ℂ] H)
    {a b c d : ℝ} (hab : a + b = 1) (hcd : c + d = 1) :
    IsContinuousBiframe ℂ μ (fun ω ↦ S (Ξ ω)) (fun ω ↦ U (Φ ω)) ↔
      ∃ (Q : H →L[ℂ] H) (V W : H →L[ℂ] H),
        IsStrictlyPositive Q ∧
        V ∘L W.adjoint = 1 ∧
        S = CFC.rpow Q c ∘L W ∘L CFC.rpow (biframeOperator ℂ μ Ξ Φ) (-a) ∧
        U = CFC.rpow Q d ∘L V ∘L CFC.rpow (biframeOperator ℂ μ Ξ Φ) (-b) := by
  have hb := h.hasBoundedBiframeForm
  have hT := h.isStrictlyPositive_biframeOperator
  have hop := biframeOperator_comp_left_right hb S U
  have ⟨hmΞ, hmΦ, _⟩ := isContinuousBiframe_def.mp h
  constructor
  · intro hSU
    have hQ := hSU.isStrictlyPositive_biframeOperator
    obtain ⟨V, W, hVW, hS_eq, hU_eq⟩ := (musazadeh_factorization_iff hT hQ hcd hab).mp hop
    exact ⟨biframeOperator ℂ μ (fun ω ↦ S (Ξ ω)) (fun ω ↦ U (Φ ω)), V, W, hQ, hVW, hS_eq, hU_eq⟩
  · rintro ⟨Q, V, W, hQ, hVW, hS_eq, hU_eq⟩
    have hQ_eq := (musazadeh_factorization_iff hT hQ hcd hab).mpr ⟨V, W, hVW, hS_eq, hU_eq⟩
    rw [← hop] at hQ_eq
    have hsp : IsStrictlyPositive (biframeOperator ℂ μ (fun ω ↦ S (Ξ ω)) (fun ω ↦ U (Φ ω))) := by
      rw [← hQ_eq]
      exact hQ
    exact isContinuousBiframe_of_isStrictlyPositive_biframeOperator
      (isWeaklyMeasurable_comp hmΞ S) (isWeaklyMeasurable_comp hmΦ U)
      (hb.comp_left_right S U) hsp

/-- A pair `(Ξ, Φ)` over `ℂ` is a Parseval continuous biframe if and only if both families are
weakly measurable, induce a bounded biframe form, and satisfy `biframeOperator ℂ μ Ξ Φ = 1`. -/
theorem isParsevalContinuousBiframe_iff_biframeOperator_eq_one {μ : Measure Ω} {Ξ Φ : Ω → H} :
    IsParsevalContinuousBiframe ℂ μ Ξ Φ ↔
      IsWeaklyMeasurable ℂ Ξ ∧ IsWeaklyMeasurable ℂ Φ ∧
        HasBoundedBiframeForm ℂ μ Ξ Φ ∧ biframeOperator ℂ μ Ξ Φ = 1 := by
  constructor
  · intro hp
    have hb := hp.isContinuousBiframe.hasBoundedBiframeForm
    rw [isParsevalContinuousBiframe_def] at hp
    rcases hp with ⟨hmΞ, hmΦ, hp⟩
    refine ⟨hmΞ, hmΦ, hb, eq_of_inner_self_eq_complex fun ξ ↦ ?_⟩
    rw [inner_biframeOperator_apply hb ξ ξ, ← (hp ξ).2, one_apply_eq_self,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  · rintro ⟨hmΞ, hmΦ, hb, hop⟩
    have ⟨_, _, hM⟩ := hasBoundedBiframeForm_def.mp hb
    rw [isParsevalContinuousBiframe_def]
    refine ⟨hmΞ, hmΦ, fun ξ ↦ ⟨(hM ξ ξ).1, ?_⟩⟩
    rw [← inner_biframeOperator_apply hb ξ ξ, hop, one_apply_eq_self,
      inner_self_eq_norm_sq_to_K]
    norm_cast

/-- Characterization of bounded operator pairs `(S, U)` mapping a continuous biframe `(Ξ, Φ)` to a
Parseval continuous biframe `(S ∘ Ξ, U ∘ Φ)` (`Theorem 3.13(ii)` / `t3.12`). -/
theorem comp_isParsevalContinuousBiframe_iff {μ : Measure Ω} {Ξ Φ : Ω → H}
    (h : IsContinuousBiframe ℂ μ Ξ Φ) (S U : H →L[ℂ] H) {a b : ℝ} (hab : a + b = 1) :
    IsParsevalContinuousBiframe ℂ μ (fun ω ↦ S (Ξ ω)) (fun ω ↦ U (Φ ω)) ↔
      ∃ V W : H →L[ℂ] H,
        V ∘L W.adjoint = 1 ∧
        S = W ∘L CFC.rpow (biframeOperator ℂ μ Ξ Φ) (-a) ∧
        U = V ∘L CFC.rpow (biframeOperator ℂ μ Ξ Φ) (-b) := by
  have hb := h.hasBoundedBiframeForm
  have hT := h.isStrictlyPositive_biframeOperator
  have h1 : IsStrictlyPositive (1 : H →L[ℂ] H) := isStrictlyPositive_one
  have ⟨hmΞ, hmΦ, _⟩ := isContinuousBiframe_def.mp h
  rw [isParsevalContinuousBiframe_iff_biframeOperator_eq_one]
  have hpre : IsWeaklyMeasurable ℂ (fun ω ↦ S (Ξ ω)) ∧
      IsWeaklyMeasurable ℂ (fun ω ↦ U (Φ ω)) ∧
      HasBoundedBiframeForm ℂ μ (fun ω ↦ S (Ξ ω)) (fun ω ↦ U (Φ ω)) :=
    ⟨isWeaklyMeasurable_comp hmΞ S, isWeaklyMeasurable_comp hmΦ U, hb.comp_left_right S U⟩
  have hiff_op : (IsWeaklyMeasurable ℂ (fun ω ↦ S (Ξ ω)) ∧
        IsWeaklyMeasurable ℂ (fun ω ↦ U (Φ ω)) ∧
        HasBoundedBiframeForm ℂ μ (fun ω ↦ S (Ξ ω)) (fun ω ↦ U (Φ ω)) ∧
        biframeOperator ℂ μ (fun ω ↦ S (Ξ ω)) (fun ω ↦ U (Φ ω)) = 1) ↔
      (1 : H →L[ℂ] H) = U ∘L biframeOperator ℂ μ Ξ Φ ∘L S.adjoint := by
    rw [biframeOperator_comp_left_right hb S U]
    exact ⟨fun h' ↦ h'.2.2.2.symm, fun h' ↦ ⟨hpre.1, hpre.2.1, hpre.2.2, h'.symm⟩⟩
  rw [hiff_op, musazadeh_factorization_iff hT h1 (c := 0) (d := 1) (by norm_num) hab]
  have hr0 : CFC.rpow (1 : H →L[ℂ] H) 0 = 1 := CFC.rpow_zero _ zero_le_one
  have hr1 : CFC.rpow (1 : H →L[ℂ] H) 1 = 1 := CFC.rpow_one _ zero_le_one
  have h1W : ∀ W : H →L[ℂ] H, (1 : H →L[ℂ] H) ∘L W = W := fun W ↦ ext fun _ ↦ rfl
  simp only [hr0, hr1, h1W]

/-- When `(Ξ, Φ)` is already a Parseval continuous biframe, `(S ∘ Ξ, U ∘ Φ)` is a Parseval
continuous biframe if and only if `U ∘L S.adjoint = 1` (`Theorem 3.13`, final sentence). -/
theorem comp_isParsevalContinuousBiframe_of_parseval_iff {μ : Measure Ω} {Ξ Φ : Ω → H}
    (h : IsParsevalContinuousBiframe ℂ μ Ξ Φ) (S U : H →L[ℂ] H) :
    IsParsevalContinuousBiframe ℂ μ (fun ω ↦ S (Ξ ω)) (fun ω ↦ U (Φ ω)) ↔
      U ∘L S.adjoint = 1 := by
  obtain ⟨hmΞ, hmΦ, hb, hop⟩ := isParsevalContinuousBiframe_iff_biframeOperator_eq_one.mp h
  rw [isParsevalContinuousBiframe_iff_biframeOperator_eq_one,
    biframeOperator_comp_left_right hb S U, hop]
  have h1 : U ∘L (1 : H →L[ℂ] H) ∘L S.adjoint = U ∘L S.adjoint := by
    ext ξ; simp
  rw [h1]
  exact ⟨fun h' ↦ h'.2.2.2, fun h' ↦
    ⟨isWeaklyMeasurable_comp hmΞ S, isWeaklyMeasurable_comp hmΦ U, hb.comp_left_right S U, h'⟩⟩

/-- When `(Ξ, Φ)` is a pair of dual continuous frames, `(S ∘ Ξ, U ∘ Φ)` is a Parseval continuous
biframe if and only if `U ∘L S.adjoint = 1` (`Corollary 3.14(i)` / `c13`). -/
theorem comp_isParsevalContinuousBiframe_of_dual_iff {μ : Measure Ω} {Ξ Φ : Ω → H}
    (h : IsDualContinuousFrame ℂ μ Ξ Φ) (S U : H →L[ℂ] H) :
    IsParsevalContinuousBiframe ℂ μ (fun ω ↦ S (Ξ ω)) (fun ω ↦ U (Φ ω)) ↔
      U ∘L S.adjoint = 1 := by
  obtain ⟨hΞ, hΦ, hop⟩ := isDualContinuousFrame_iff_biframeOperator_eq_one.mp h
  have ⟨hmΞ, _⟩ := isContinuousBessel_def.mp hΞ
  have ⟨hmΦ, _⟩ := isContinuousBessel_def.mp hΦ
  have hp : IsParsevalContinuousBiframe ℂ μ Ξ Φ :=
    isParsevalContinuousBiframe_iff_biframeOperator_eq_one.mpr
      ⟨hmΞ, hmΦ, hasBoundedBiframeForm_of_isContinuousBessel hΞ hΦ, hop⟩
  exact comp_isParsevalContinuousBiframe_of_parseval_iff hp S U

/-- A discrete continuous frame `Ξ` and a biorthogonal continuous Bessel sequence `Φ` form dual
continuous frames (`Corollary 3.14(ii)` / `c13`). -/
theorem isDualContinuousFrame_of_isBiorthogonal [Countable Ω] [MeasurableSingletonClass Ω]
    [DecidableEq Ω] {Ξ Φ : Ω → H}
    (hΞ : IsContinuousFrame ℂ (Measure.count : Measure Ω) Ξ)
    (hΦ : IsContinuousBessel ℂ (Measure.count : Measure Ω) Φ)
    (hbio : IsBiorthogonal ℂ Ξ Φ) :
    IsDualContinuousFrame ℂ (Measure.count : Measure Ω) Ξ Φ := by
  have hbio' := isBiorthogonal_def.mp hbio
  have hΞ_self : IsContinuousBiframe ℂ (Measure.count : Measure Ω) Ξ Ξ := by
    rw [isContinuousFrame_def] at hΞ
    rw [isContinuousBiframe_def]
    rcases hΞ with ⟨hmΞ, C, D, hC, hD, hbound⟩
    refine ⟨hmΞ, hmΞ, C, D, hC, hD, fun ξ ↦ ?_⟩
    rcases hbound ξ with ⟨hint, hlow, hupp⟩
    have heq : (fun ω ↦ ⟪ξ, Ξ ω⟫_ℂ * ⟪Ξ ω, ξ⟫_ℂ) =
        fun ω ↦ ((‖⟪ξ, Ξ ω⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      ext ω
      rw [← inner_conj_symm (Ξ ω) ξ, RCLike.mul_conj]
      norm_cast
    rw [heq]
    exact ⟨hint.ofReal, ∫ ω, ‖⟪ξ, Ξ ω⟫_ℂ‖ ^ 2 ∂Measure.count,
      (integral_ofReal (f := fun ω ↦ ‖⟪ξ, Ξ ω⟫_ℂ‖ ^ 2)).symm, hlow, hupp⟩
  set T := biframeOperator ℂ (Measure.count : Measure Ω) Ξ Ξ with hT_def
  obtain ⟨u, hu⟩ := hΞ_self.biframeOperator_isUnit
  have hTadj : T.adjoint = T := adjoint_biframeOperator hΞ_self.hasBoundedBiframeForm
  have ⟨_, _, hM⟩ := hasBoundedBiframeForm_def.mp hΞ_self.hasBoundedBiframeForm
  have hinner_phi : ∀ (x : H) (j : Ω), ⟪x, Φ j⟫_ℂ = ⟪u.inv x, Ξ j⟫_ℂ := by
    intro x j
    have hx : T (u.inv x) = x := by
      rw [hT_def, ← hu]; exact DFunLike.congr_fun u.mul_inv x
    have hweak := hΞ_self.inner_biframeOperator_apply (u.inv x) (Φ j)
    rw [← hT_def, hx] at hweak
    rw [hweak]
    have hint := (hM (u.inv x) (Φ j)).1
    rw [integral_countable hint]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    have hterm : ∀ ω : Ω, ⟪u.inv x, Ξ ω⟫_ℂ * ⟪Ξ ω, Φ j⟫_ℂ =
        if ω = j then ⟪u.inv x, Ξ j⟫_ℂ else 0 := by
      intro ω
      rw [hbio' ω j]
      by_cases hωj : ω = j
      · subst hωj; simp
      · simp [hωj]
    simp_rw [hterm]
    rw [tsum_eq_single j (fun ω hωj ↦ ite_eq_right_iff.mpr fun h' ↦ False.elim (hωj h')),
      ite_eq_left_iff.mpr fun h' ↦ False.elim (h' rfl)]
  rw [isDualContinuousFrame_iff_biframeOperator_eq_one]
  refine ⟨hΞ.isContinuousBessel, hΦ, eq_of_inner_self_eq_complex fun ξ ↦ ?_⟩
  have hb := hasBoundedBiframeForm_of_isContinuousBessel hΞ.isContinuousBessel hΦ
  rw [inner_biframeOperator_apply hb ξ ξ, one_apply_eq_self]
  have heq : (fun ω ↦ ⟪ξ, Ξ ω⟫_ℂ * ⟪Φ ω, ξ⟫_ℂ) =
      fun ω ↦ ⟪ξ, Ξ ω⟫_ℂ * ⟪Ξ ω, u.inv ξ⟫_ℂ := by
    ext ω
    have h1 : ⟪Φ ω, ξ⟫_ℂ = ⟪Ξ ω, u.inv ξ⟫_ℂ := by
      rw [← inner_conj_symm (Φ ω) ξ, hinner_phi ξ ω, inner_conj_symm]
    rw [h1]
  rw [heq, ← hΞ_self.inner_biframeOperator_apply ξ (u.inv ξ), ← hT_def,
    ← hTadj, adjoint_inner_left]
  have hξ : T (u.inv ξ) = ξ := by
    rw [hT_def, ← hu]; exact DFunLike.congr_fun u.mul_inv ξ
  rw [hξ, inner_self_eq_norm_sq_to_K]

/-- For an orthonormal basis `e : HilbertBasis Ω ℂ H`, `(S ∘ e, U ∘ e)` forms a Parseval
continuous biframe with respect to counting measure if and only if `U ∘L S.adjoint = 1`
(`Remark 3.15`). -/
theorem hilbertBasis_comp_isParsevalContinuousBiframe_iff [Countable Ω] [MeasurableSingletonClass Ω]
    (e : HilbertBasis Ω ℂ H) (S U : H →L[ℂ] H) :
    IsParsevalContinuousBiframe ℂ (Measure.count : Measure Ω)
      (fun ω ↦ S (e ω)) (fun ω ↦ U (e ω)) ↔
      U ∘L S.adjoint = 1 := by
  have hdual : IsDualContinuousFrame ℂ (Measure.count : Measure Ω) e e :=
    isDualContinuousFrame_iff_biframeOperator_eq_one.mpr
      ⟨HilbertBasis.isContinuousBessel_count e, HilbertBasis.isContinuousBessel_count e,
        biframeOperator_hilbertBasis_eq_one e⟩
  exact comp_isParsevalContinuousBiframe_of_dual_iff hdual S U

end RieszAndTransformations

end Papers.arxiv_2312_06905
