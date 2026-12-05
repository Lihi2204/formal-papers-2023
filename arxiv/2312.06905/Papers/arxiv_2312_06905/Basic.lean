module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hafida Massit, Roumaissae Eljazzar, Mohamed
   Rossafi, "Continuous biframes in Hilbert Spaces", arXiv:2312.06905v1,
   https://arxiv.org/abs/2312.06905. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ContinuousFrame.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Foundations of Continuous Biframes in Hilbert Spaces

This module defines continuous frames, controlled continuous frames, continuous biframes,
Parseval continuous biframes, pair frames, dual and generalized dual continuous frames,
Riesz bases, and continuous biframe-Riesz (`b`-Riesz) bases on Hilbert spaces, together with
the weak (Pettis) biframe operator `biframeOperator`, bridges to
`InnerProductSpace.IsContinuousFrame`, and Neumann-series invertibility.

## Main declarations

* `Papers.arxiv_2312_06905.IsWeaklyMeasurable`: weak measurability of a family `Ω → H`.
* `Papers.arxiv_2312_06905.IsContinuousBessel`: continuous Bessel sequence predicate.
* `IsContinuousFrame`: continuous frame predicate (`Definition 2.1`, eq. `(2.1)`).
* `Papers.arxiv_2312_06905.IsControlledContinuousFrame`,
  `Papers.arxiv_2312_06905.IsBiControlledContinuousFrame`: one- and two-operator controlled
  continuous frames.
* `IsContinuousBiframe`: continuous biframe predicate (`Definition 3.1`, eq. `(3.1)`).
* `Papers.arxiv_2312_06905.IsParsevalContinuousBiframe`: Parseval continuous biframe predicate
  (`C = D = 1`).
* `Papers.arxiv_2312_06905.biframeOperator`: the weak biframe operator `𝒯_{Ξ,Φ} : H →L[𝕜] H`.
* `Papers.arxiv_2312_06905.IsPairFrame`, `Papers.arxiv_2312_06905.IsDualContinuousFrame`,
  `Papers.arxiv_2312_06905.IsGDualContinuousFrame`, `Papers.arxiv_2312_06905.IsBiorthogonal`:
  pair frames, duals, `g`-duals, and biorthogonal families.
* `Papers.arxiv_2312_06905.IsRieszBasis`, `Papers.arxiv_2312_06905.biframeOrthonormalOrbit`,
  `Papers.arxiv_2312_06905.IsContinuousBiframeRieszBasis`: Riesz bases, orthonormal biframe
  orbits `[e]`, and continuous biframe-Riesz (`b`-Riesz) bases.
* `isUnit_of_norm_one_sub_lt_one`: Neumann-series invertibility (`Theorem 2.4`).

## Source correspondence

* Section 2 (Definitions 2.1–2.3, Theorem 2.4): preliminary definitions, dual frame equivalences,
  and Neumann invertibility.
* Section 3 (Definitions 3.1, 3.4, 3.18, 3.21, 3.24): continuous biframes,
  biframe operator, `g`-duals, orthonormal orbit `[e]`, and `b`-Riesz bases.
-/

public section

namespace Papers.arxiv_2312_06905

open MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace NNReal

section Definitions

variable {𝕜 Ω H : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- A family `Ξ : Ω → H` is *weakly measurable* if `ω ↦ ⟪ξ, Ξ ω⟫_𝕜` is measurable for every
`ξ ∈ H`. -/
def IsWeaklyMeasurable (Ξ : Ω → H) : Prop :=
  ∀ ξ : H, Measurable fun ω ↦ ⟪ξ, Ξ ω⟫_𝕜

theorem isWeaklyMeasurable_def {Ξ : Ω → H} :
    IsWeaklyMeasurable 𝕜 Ξ ↔ ∀ ξ : H, Measurable fun ω ↦ ⟪ξ, Ξ ω⟫_𝕜 :=
  Iff.rfl

variable (𝕜) in
/-- A family `Ξ : Ω → H` is a *continuous Bessel sequence* with respect to `(Ω, μ)` if it is
weakly measurable and there exists `D > 0` such that `∫ ω, ‖⟪ξ, Ξ ω⟫_𝕜‖ ^ 2 ∂μ ≤ D * ‖ξ‖ ^ 2`
for every `ξ ∈ H`. -/
def IsContinuousBessel (μ : Measure Ω) (Ξ : Ω → H) : Prop :=
  IsWeaklyMeasurable 𝕜 Ξ ∧
    ∃ D : ℝ, 0 < D ∧ ∀ ξ : H,
      Integrable (fun ω ↦ ‖⟪ξ, Ξ ω⟫_𝕜‖ ^ 2) μ ∧
      ∫ ω, ‖⟪ξ, Ξ ω⟫_𝕜‖ ^ 2 ∂μ ≤ D * ‖ξ‖ ^ 2

theorem isContinuousBessel_def {μ : Measure Ω} {Ξ : Ω → H} :
    IsContinuousBessel 𝕜 μ Ξ ↔
      IsWeaklyMeasurable 𝕜 Ξ ∧
        ∃ D : ℝ, 0 < D ∧ ∀ ξ : H,
          Integrable (fun ω ↦ ‖⟪ξ, Ξ ω⟫_𝕜‖ ^ 2) μ ∧
          ∫ ω, ‖⟪ξ, Ξ ω⟫_𝕜‖ ^ 2 ∂μ ≤ D * ‖ξ‖ ^ 2 :=
  Iff.rfl

/-- Bridge from `IsContinuousBessel` to `InnerProductSpace.IsContinuousBessel`. -/
theorem IsContinuousBessel.toPaperLib {μ : Measure Ω} {Ξ : Ω → H}
    (hΞ : IsContinuousBessel 𝕜 μ Ξ) : InnerProductSpace.IsContinuousBessel 𝕜 μ Ξ := by
  rcases hΞ with ⟨_, D, hD, h⟩
  refine ⟨D, hD.le, fun ξ ↦ ?_⟩
  simpa only [norm_inner_symm] using h ξ

variable (𝕜) in
/-- A family `Ξ : Ω → H` is a *continuous frame* with respect to `(Ω, μ)` (`d1eq1`) if it is
weakly measurable and admits positive constants `C, D > 0` such that
`C * ‖ξ‖ ^ 2 ≤ ∫ ω, ‖⟪ξ, Ξ ω⟫_𝕜‖ ^ 2 ∂μ ≤ D * ‖ξ‖ ^ 2` for every `ξ ∈ H`. -/
def IsContinuousFrame (μ : Measure Ω) (Ξ : Ω → H) : Prop :=
  IsWeaklyMeasurable 𝕜 Ξ ∧
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ ξ : H,
      Integrable (fun ω ↦ ‖⟪ξ, Ξ ω⟫_𝕜‖ ^ 2) μ ∧
      C * ‖ξ‖ ^ 2 ≤ ∫ ω, ‖⟪ξ, Ξ ω⟫_𝕜‖ ^ 2 ∂μ ∧
      ∫ ω, ‖⟪ξ, Ξ ω⟫_𝕜‖ ^ 2 ∂μ ≤ D * ‖ξ‖ ^ 2

theorem isContinuousFrame_def {μ : Measure Ω} {Ξ : Ω → H} :
    IsContinuousFrame 𝕜 μ Ξ ↔
      IsWeaklyMeasurable 𝕜 Ξ ∧
        ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ ξ : H,
          Integrable (fun ω ↦ ‖⟪ξ, Ξ ω⟫_𝕜‖ ^ 2) μ ∧
          C * ‖ξ‖ ^ 2 ≤ ∫ ω, ‖⟪ξ, Ξ ω⟫_𝕜‖ ^ 2 ∂μ ∧
          ∫ ω, ‖⟪ξ, Ξ ω⟫_𝕜‖ ^ 2 ∂μ ≤ D * ‖ξ‖ ^ 2 :=
  Iff.rfl

/-- Bridge from `IsContinuousFrame` to `InnerProductSpace.IsContinuousFrame`. -/
theorem IsContinuousFrame.toPaperLib {μ : Measure Ω} {Ξ : Ω → H}
    (hΞ : IsContinuousFrame 𝕜 μ Ξ) : InnerProductSpace.IsContinuousFrame 𝕜 μ Ξ := by
  rcases hΞ with ⟨_, C, D, hC, hD, h⟩
  refine ⟨C, max C D, hC, le_max_left _ _, fun ξ ↦ ?_⟩
  rcases h ξ with ⟨hint, hlow, hupp⟩
  have hint' : Integrable (fun ω ↦ ‖⟪Ξ ω, ξ⟫_𝕜‖ ^ 2) μ := by
    simpa only [norm_inner_symm] using hint
  refine ⟨hint', ?_, ?_⟩
  · simpa only [norm_inner_symm] using hlow
  · calc ∫ ω, ‖⟪Ξ ω, ξ⟫_𝕜‖ ^ 2 ∂μ
        = ∫ ω, ‖⟪ξ, Ξ ω⟫_𝕜‖ ^ 2 ∂μ := by simp only [norm_inner_symm]
      _ ≤ D * ‖ξ‖ ^ 2 := hupp
      _ ≤ max C D * ‖ξ‖ ^ 2 := by gcongr; exact le_max_right _ _

/-- Every continuous frame is a continuous Bessel sequence. -/
theorem IsContinuousFrame.isContinuousBessel {μ : Measure Ω} {Ξ : Ω → H}
    (hΞ : IsContinuousFrame 𝕜 μ Ξ) : IsContinuousBessel 𝕜 μ Ξ := by
  rcases hΞ with ⟨hm, _, D, _, hD, h⟩
  exact ⟨hm, D, hD, fun ξ ↦ ⟨(h ξ).1, (h ξ).2.2⟩⟩

variable (𝕜) in
/-- Given an invertible bounded operator `P : H →L[𝕜] H`, a weakly measurable family `Ξ : Ω → H`
is a *`P`-controlled continuous frame* with respect to `(Ω, μ)` if there exist `0 < C ≤ D`
such that `∫ ω, ⟪ξ, Ξ ω⟫_𝕜 * ⟪P (Ξ ω), ξ⟫_𝕜 ∂μ` is real and lies in `[C * ‖ξ‖ ^ 2, D * ‖ξ‖ ^ 2]`
for all `ξ ∈ H`. -/
def IsControlledContinuousFrame (μ : Measure Ω) (P : H →L[𝕜] H) (Ξ : Ω → H) : Prop :=
  IsUnit P ∧ IsWeaklyMeasurable 𝕜 Ξ ∧
    ∃ C D : ℝ, 0 < C ∧ C ≤ D ∧ ∀ ξ : H,
      Integrable (fun ω ↦ ⟪ξ, Ξ ω⟫_𝕜 * ⟪P (Ξ ω), ξ⟫_𝕜) μ ∧
      ∃ r : ℝ, (r : 𝕜) = ∫ ω, ⟪ξ, Ξ ω⟫_𝕜 * ⟪P (Ξ ω), ξ⟫_𝕜 ∂μ ∧
        C * ‖ξ‖ ^ 2 ≤ r ∧ r ≤ D * ‖ξ‖ ^ 2

theorem isControlledContinuousFrame_def {μ : Measure Ω} {P : H →L[𝕜] H} {Ξ : Ω → H} :
    IsControlledContinuousFrame 𝕜 μ P Ξ ↔
      IsUnit P ∧ IsWeaklyMeasurable 𝕜 Ξ ∧
        ∃ C D : ℝ, 0 < C ∧ C ≤ D ∧ ∀ ξ : H,
          Integrable (fun ω ↦ ⟪ξ, Ξ ω⟫_𝕜 * ⟪P (Ξ ω), ξ⟫_𝕜) μ ∧
          ∃ r : ℝ, (r : 𝕜) = ∫ ω, ⟪ξ, Ξ ω⟫_𝕜 * ⟪P (Ξ ω), ξ⟫_𝕜 ∂μ ∧
            C * ‖ξ‖ ^ 2 ≤ r ∧ r ≤ D * ‖ξ‖ ^ 2 :=
  Iff.rfl

variable (𝕜) in
/-- Given invertible bounded operators `P, Q : H →L[𝕜] H`, a weakly measurable family `Ξ : Ω → H`
is a *`(P, Q)`-controlled continuous frame* with respect to `(Ω, μ)` if there exist `0 < C ≤ D`
such that `∫ ω, ⟪ξ, P (Ξ ω)⟫_𝕜 * ⟪Q (Ξ ω), ξ⟫_𝕜 ∂μ` is real and lies in
`[C * ‖ξ‖ ^ 2, D * ‖ξ‖ ^ 2]` for all `ξ ∈ H`. -/
def IsBiControlledContinuousFrame (μ : Measure Ω) (P Q : H →L[𝕜] H) (Ξ : Ω → H) : Prop :=
  IsUnit P ∧ IsUnit Q ∧ IsWeaklyMeasurable 𝕜 Ξ ∧
    ∃ C D : ℝ, 0 < C ∧ C ≤ D ∧ ∀ ξ : H,
      Integrable (fun ω ↦ ⟪ξ, P (Ξ ω)⟫_𝕜 * ⟪Q (Ξ ω), ξ⟫_𝕜) μ ∧
      ∃ r : ℝ, (r : 𝕜) = ∫ ω, ⟪ξ, P (Ξ ω)⟫_𝕜 * ⟪Q (Ξ ω), ξ⟫_𝕜 ∂μ ∧
        C * ‖ξ‖ ^ 2 ≤ r ∧ r ≤ D * ‖ξ‖ ^ 2

theorem isBiControlledContinuousFrame_def {μ : Measure Ω} {P Q : H →L[𝕜] H} {Ξ : Ω → H} :
    IsBiControlledContinuousFrame 𝕜 μ P Q Ξ ↔
      IsUnit P ∧ IsUnit Q ∧ IsWeaklyMeasurable 𝕜 Ξ ∧
        ∃ C D : ℝ, 0 < C ∧ C ≤ D ∧ ∀ ξ : H,
          Integrable (fun ω ↦ ⟪ξ, P (Ξ ω)⟫_𝕜 * ⟪Q (Ξ ω), ξ⟫_𝕜) μ ∧
          ∃ r : ℝ, (r : 𝕜) = ∫ ω, ⟪ξ, P (Ξ ω)⟫_𝕜 * ⟪Q (Ξ ω), ξ⟫_𝕜 ∂μ ∧
            C * ‖ξ‖ ^ 2 ≤ r ∧ r ≤ D * ‖ξ‖ ^ 2 :=
  Iff.rfl

variable (𝕜) in
/-- A pair `(Ξ, Φ)` of weakly measurable families `Ω → H` is a *continuous biframe* with respect
to `(Ω, μ)` (`d1`, eq. `1`) if there exist positive bounds `C, D > 0` such that for every
`ξ ∈ H`, the integral `∫ ω, ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, ξ⟫_𝕜 ∂μ` is real and satisfies
`C * ‖ξ‖ ^ 2 ≤ r ≤ D * ‖ξ‖ ^ 2`. -/
def IsContinuousBiframe (μ : Measure Ω) (Ξ Φ : Ω → H) : Prop :=
  IsWeaklyMeasurable 𝕜 Ξ ∧ IsWeaklyMeasurable 𝕜 Φ ∧
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ ξ : H,
      Integrable (fun ω ↦ ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, ξ⟫_𝕜) μ ∧
      ∃ r : ℝ, (r : 𝕜) = ∫ ω, ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, ξ⟫_𝕜 ∂μ ∧
        C * ‖ξ‖ ^ 2 ≤ r ∧ r ≤ D * ‖ξ‖ ^ 2

theorem isContinuousBiframe_def {μ : Measure Ω} {Ξ Φ : Ω → H} :
    IsContinuousBiframe 𝕜 μ Ξ Φ ↔
      IsWeaklyMeasurable 𝕜 Ξ ∧ IsWeaklyMeasurable 𝕜 Φ ∧
        ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ ξ : H,
          Integrable (fun ω ↦ ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, ξ⟫_𝕜) μ ∧
          ∃ r : ℝ, (r : 𝕜) = ∫ ω, ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, ξ⟫_𝕜 ∂μ ∧
            C * ‖ξ‖ ^ 2 ≤ r ∧ r ≤ D * ‖ξ‖ ^ 2 :=
  Iff.rfl

variable (𝕜) in
/-- A pair `(Ξ, Φ)` is a *Parseval continuous biframe* (`C = D = 1`) if both families are
weakly measurable and `∫ ω, ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, ξ⟫_𝕜 ∂μ = ‖ξ‖ ^ 2` for every `ξ ∈ H`. -/
def IsParsevalContinuousBiframe (μ : Measure Ω) (Ξ Φ : Ω → H) : Prop :=
  IsWeaklyMeasurable 𝕜 Ξ ∧ IsWeaklyMeasurable 𝕜 Φ ∧
    ∀ ξ : H,
      Integrable (fun ω ↦ ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, ξ⟫_𝕜) μ ∧
      ((‖ξ‖ ^ 2 : ℝ) : 𝕜) = ∫ ω, ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, ξ⟫_𝕜 ∂μ

theorem isParsevalContinuousBiframe_def {μ : Measure Ω} {Ξ Φ : Ω → H} :
    IsParsevalContinuousBiframe 𝕜 μ Ξ Φ ↔
      IsWeaklyMeasurable 𝕜 Ξ ∧ IsWeaklyMeasurable 𝕜 Φ ∧
        ∀ ξ : H,
          Integrable (fun ω ↦ ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, ξ⟫_𝕜) μ ∧
          ((‖ξ‖ ^ 2 : ℝ) : 𝕜) = ∫ ω, ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, ξ⟫_𝕜 ∂μ :=
  Iff.rfl

/-- Every Parseval continuous biframe is a continuous biframe with bounds `C = D = 1`. -/
theorem IsParsevalContinuousBiframe.isContinuousBiframe {μ : Measure Ω} {Ξ Φ : Ω → H}
    (h : IsParsevalContinuousBiframe 𝕜 μ Ξ Φ) : IsContinuousBiframe 𝕜 μ Ξ Φ := by
  rcases h with ⟨hΞ, hΦ, h⟩
  exact ⟨hΞ, hΦ, 1, 1, zero_lt_one, zero_lt_one, fun ξ ↦
    ⟨(h ξ).1, ‖ξ‖ ^ 2, (h ξ).2, by simp, by simp⟩⟩

variable (𝕜) in
/-- A pair `(Ξ, Φ)` has a *bounded biframe sesquilinear form* on `(Ω, μ)` when
`ω ↦ ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, η⟫_𝕜` is integrable for all `ξ, η ∈ H` and bounded by `M * ‖ξ‖ * ‖η‖`. -/
def HasBoundedBiframeForm (μ : Measure Ω) (Ξ Φ : Ω → H) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ η : H,
    Integrable (fun ω ↦ ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, η⟫_𝕜) μ ∧
    ‖∫ ω, ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, η⟫_𝕜 ∂μ‖ ≤ M * ‖ξ‖ * ‖η‖

theorem hasBoundedBiframeForm_def {μ : Measure Ω} {Ξ Φ : Ω → H} :
    HasBoundedBiframeForm 𝕜 μ Ξ Φ ↔
      ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ η : H,
        Integrable (fun ω ↦ ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, η⟫_𝕜) μ ∧
        ‖∫ ω, ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, η⟫_𝕜 ∂μ‖ ≤ M * ‖ξ‖ * ‖η‖ :=
  Iff.rfl

end Definitions

section BiframeOperator

variable {𝕜 Ω H : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private noncomputable def biframeSesquilinear (μ : Measure Ω) (Ξ Φ : Ω → H)
    (h : HasBoundedBiframeForm 𝕜 μ Ξ Φ) : H →L⋆[𝕜] H →L[𝕜] 𝕜 := by
  classical
  have hM := Classical.choose_spec h
  let B : H →ₛₗ[starRingEnd 𝕜] H →ₛₗ[RingHom.id 𝕜] 𝕜 :=
    { toFun := fun ξ ↦
        { toFun := fun η ↦ ∫ ω, ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, η⟫_𝕜 ∂μ
          map_add' := fun η₁ η₂ ↦ by
            have h₁ := (hM.2 ξ η₁).1
            have h₂ := (hM.2 ξ η₂).1
            have heq : (fun ω ↦ ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, η₁ + η₂⟫_𝕜) =
                fun ω ↦ ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, η₁⟫_𝕜 + ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, η₂⟫_𝕜 := by
              ext ω; simp [inner_add_right, mul_add]
            rw [heq, integral_add h₁ h₂]
          map_smul' := fun c η ↦ by
            have h₁ := (hM.2 ξ η).1
            have heq : (fun ω ↦ ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, c • η⟫_𝕜) =
                fun ω ↦ c • (⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, η⟫_𝕜) := by
              ext ω; simp [inner_smul_right]; ring
            rw [heq, integral_smul, RingHom.id_apply, smul_eq_mul] }
      map_add' := fun ξ₁ ξ₂ ↦ by
        ext η
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        have h₁ := (hM.2 ξ₁ η).1
        have h₂ := (hM.2 ξ₂ η).1
        have heq : (fun ω ↦ ⟪ξ₁ + ξ₂, Ξ ω⟫_𝕜 * ⟪Φ ω, η⟫_𝕜) =
            fun ω ↦ ⟪ξ₁, Ξ ω⟫_𝕜 * ⟪Φ ω, η⟫_𝕜 + ⟪ξ₂, Ξ ω⟫_𝕜 * ⟪Φ ω, η⟫_𝕜 := by
          ext ω; simp [inner_add_left, add_mul]
        rw [heq, integral_add h₁ h₂]
      map_smul' := fun c ξ ↦ by
        ext η
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]
        have h₁ := (hM.2 ξ η).1
        have heq : (fun ω ↦ ⟪c • ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, η⟫_𝕜) =
            fun ω ↦ starRingEnd 𝕜 c • (⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, η⟫_𝕜) := by
          ext ω; simp [inner_smul_left, mul_assoc]
        rw [heq, integral_smul, smul_eq_mul] }
  exact B.mkContinuous₂ (Classical.choose h) fun ξ η ↦ (hM.2 ξ η).2

variable (𝕜) in
/-- The *continuous biframe operator* `𝒯_{Ξ,Φ} : H →L[𝕜] H` of `(Ξ, Φ)` with respect to `(Ω, μ)`,
defined weakly via Riesz representation by
`⟪𝒯_{Ξ,Φ} ξ, η⟫_𝕜 = ∫ ω, ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, η⟫_𝕜 ∂μ` whenever `HasBoundedBiframeForm 𝕜 μ Ξ Φ`,
and `0` otherwise. -/
noncomputable def biframeOperator (μ : Measure Ω) (Ξ Φ : Ω → H) : H →L[𝕜] H := by
  classical
  exact if h : HasBoundedBiframeForm 𝕜 μ Ξ Φ then
    continuousLinearMapOfBilin (biframeSesquilinear μ Ξ Φ h)
  else 0

/-- Weak defining identity of the biframe operator:
`⟪biframeOperator 𝕜 μ Ξ Φ ξ, η⟫_𝕜 = ∫ ω, ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, η⟫_𝕜 ∂μ`. -/
theorem inner_biframeOperator_apply {μ : Measure Ω} {Ξ Φ : Ω → H}
    (h : HasBoundedBiframeForm 𝕜 μ Ξ Φ) (ξ η : H) :
    ⟪biframeOperator 𝕜 μ Ξ Φ ξ, η⟫_𝕜 = ∫ ω, ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, η⟫_𝕜 ∂μ := by
  classical
  simp only [biframeOperator]
  split_ifs
  simp only [continuousLinearMapOfBilin_apply, biframeSesquilinear,
    LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk]

private theorem integral_starRingEnd_apply {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → 𝕜) :
    (∫ ω, starRingEnd 𝕜 (f ω) ∂μ) = starRingEnd 𝕜 (∫ ω, f ω ∂μ) :=
  (RCLike.conjCLE (K := 𝕜)).integral_comp_comm f

/-- If a bounded operator `T : H →L[𝕜] H` represents the biframe sesquilinear form on `(Ω, μ)`,
then `(Ξ, Φ)` has a bounded biframe form and `biframeOperator 𝕜 μ Ξ Φ = T`. -/
theorem biframeOperator_eq_of_inner_eq {μ : Measure Ω} {Ξ Φ : Ω → H} (T : H →L[𝕜] H)
    (hint : ∀ ξ η : H, Integrable (fun ω ↦ ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, η⟫_𝕜) μ)
    (heq : ∀ ξ η : H, ⟪T ξ, η⟫_𝕜 = ∫ ω, ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, η⟫_𝕜 ∂μ) :
    HasBoundedBiframeForm 𝕜 μ Ξ Φ ∧ biframeOperator 𝕜 μ Ξ Φ = T := by
  have hb : HasBoundedBiframeForm 𝕜 μ Ξ Φ := by
    refine ⟨‖T‖, norm_nonneg T, fun ξ η ↦ ⟨hint ξ η, ?_⟩⟩
    rw [← heq ξ η]
    calc ‖⟪T ξ, η⟫_𝕜‖ ≤ ‖T ξ‖ * ‖η‖ := norm_inner_le_norm _ _
      _ ≤ (‖T‖ * ‖ξ‖) * ‖η‖ := mul_le_mul_of_nonneg_right (le_opNorm T ξ) (norm_nonneg η)
      _ = ‖T‖ * ‖ξ‖ * ‖η‖ := by ring
  refine ⟨hb, ext fun ξ ↦ ext_inner_right 𝕜 fun η ↦ ?_⟩
  rw [inner_biframeOperator_apply hb, heq]

/-- When `ω ↦ ⟪Ξ ω, ξ⟫_𝕜 • Φ ω` is Bochner integrable, `biframeOperator 𝕜 μ Ξ Φ ξ` equals the
Bochner integral `∫ ω, ⟪Ξ ω, ξ⟫_𝕜 • Φ ω ∂μ`. -/
theorem biframeOperator_apply_eq_integral [NormedSpace ℝ H] {μ : Measure Ω} {Ξ Φ : Ω → H}
    (h : HasBoundedBiframeForm 𝕜 μ Ξ Φ) {ξ : H}
    (hint : Integrable (fun ω ↦ ⟪Ξ ω, ξ⟫_𝕜 • Φ ω) μ) :
    biframeOperator 𝕜 μ Ξ Φ ξ = ∫ ω, ⟪Ξ ω, ξ⟫_𝕜 • Φ ω ∂μ := by
  refine ext_inner_right 𝕜 fun η ↦ ?_
  rw [inner_biframeOperator_apply h]
  have hcomm := ((innerSL 𝕜) η).integral_comp_comm hint
  simp only [innerSL_apply_apply] at hcomm
  have hconj : starRingEnd 𝕜 (∫ ω, ⟪η, ⟪Ξ ω, ξ⟫_𝕜 • Φ ω⟫_𝕜 ∂μ) =
      starRingEnd 𝕜 ⟪η, ∫ ω, ⟪Ξ ω, ξ⟫_𝕜 • Φ ω ∂μ⟫_𝕜 :=
    congrArg (starRingEnd 𝕜) hcomm
  rw [← integral_starRingEnd_apply, inner_conj_symm] at hconj
  rw [← hconj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [inner_conj_symm, inner_smul_left, inner_conj_symm]

omit [CompleteSpace H] in
/-- Two continuous Bessel sequences automatically induce a bounded biframe sesquilinear form. -/
theorem hasBoundedBiframeForm_of_isContinuousBessel {μ : Measure Ω} {Ξ Φ : Ω → H}
    (hΞ : IsContinuousBessel 𝕜 μ Ξ) (hΦ : IsContinuousBessel 𝕜 μ Φ) :
    HasBoundedBiframeForm 𝕜 μ Ξ Φ := by
  rcases hΞ with ⟨hmΞ, D₁, hD₁, hΞb⟩
  rcases hΦ with ⟨hmΦ, D₂, hD₂, hΦb⟩
  refine ⟨Real.sqrt (D₁ * D₂), Real.sqrt_nonneg _, fun ξ η ↦ ?_⟩
  have hint₁ := (hΞb ξ).1
  have hint₂ : Integrable (fun ω ↦ ‖⟪Φ ω, η⟫_𝕜‖ ^ 2) μ := by
    simpa only [norm_inner_symm] using (hΦb η).1
  have hbound₂ : ∫ ω, ‖⟪Φ ω, η⟫_𝕜‖ ^ 2 ∂μ ≤ D₂ * ‖η‖ ^ 2 := by
    simpa only [norm_inner_symm] using (hΦb η).2
  have hint : Integrable (fun ω ↦ ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, η⟫_𝕜) μ := by
    have haes : AEStronglyMeasurable (fun ω ↦ ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, η⟫_𝕜) μ := by
      have h1 : AEStronglyMeasurable (fun ω ↦ ⟪ξ, Ξ ω⟫_𝕜) μ := (hmΞ ξ).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun ω ↦ ⟪η, Φ ω⟫_𝕜) μ := (hmΦ η).aestronglyMeasurable
      have h2' : ∀ ω, ⟪Φ ω, η⟫_𝕜 = starRingEnd 𝕜 ⟪η, Φ ω⟫_𝕜 := fun ω ↦ (inner_conj_symm _ _).symm
      simp_rw [h2']
      exact h1.mul h2.star
    refine Integrable.mono' (hint₁.add hint₂) haes ?_
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    simp only [Pi.add_apply, norm_mul]
    have hsq : 0 ≤ (‖⟪ξ, Ξ ω⟫_𝕜‖ - ‖⟪Φ ω, η⟫_𝕜‖) ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg ‖⟪ξ, Ξ ω⟫_𝕜‖, sq_nonneg ‖⟪Φ ω, η⟫_𝕜‖]
  refine ⟨hint, ?_⟩
  by_cases hξ : ξ = 0
  · simp [hξ]
  by_cases hη : η = 0
  · simp [hη]
  have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hηpos : 0 < ‖η‖ := norm_pos_iff.mpr hη
  let a : ℝ := Real.sqrt (D₁ * ‖ξ‖ ^ 2)
  let b : ℝ := Real.sqrt (D₂ * ‖η‖ ^ 2)
  have ha_nonneg : 0 ≤ a := Real.sqrt_nonneg _
  have hb_nonneg : 0 ≤ b := Real.sqrt_nonneg _
  have hab_prod : a * b = Real.sqrt (D₁ * D₂) * ‖ξ‖ * ‖η‖ := by
    have h1 : a = Real.sqrt D₁ * ‖ξ‖ := by
      rw [show a = Real.sqrt (D₁ * ‖ξ‖ ^ 2) from rfl,
        Real.sqrt_mul hD₁.le, Real.sqrt_sq hξpos.le]
    have h2 : b = Real.sqrt D₂ * ‖η‖ := by
      rw [show b = Real.sqrt (D₂ * ‖η‖ ^ 2) from rfl,
        Real.sqrt_mul hD₂.le, Real.sqrt_sq hηpos.le]
    rw [h1, h2, Real.sqrt_mul hD₁.le]
    ring
  rw [← hab_prod]
  by_cases ha0 : a = 0
  · have hI1 : ∫ ω, ‖⟪ξ, Ξ ω⟫_𝕜‖ ^ 2 ∂μ = 0 := by
      have hle : ∫ ω, ‖⟪ξ, Ξ ω⟫_𝕜‖ ^ 2 ∂μ ≤ a ^ 2 := by
        rw [Real.sq_sqrt (mul_nonneg hD₁.le (sq_nonneg _))]; exact (hΞb ξ).2
      have hge : 0 ≤ ∫ ω, ‖⟪ξ, Ξ ω⟫_𝕜‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      rw [ha0] at hle; linarith
    have hae : ∀ᵐ ω ∂μ, ⟪ξ, Ξ ω⟫_𝕜 = 0 := by
      have h0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint₁).mp hI1
      filter_upwards [h0] with ω hω
      simpa using hω
    have hzero : ∫ ω, ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, η⟫_𝕜 ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with ω hω
      simp [hω]
    simp [hzero, ha0]
  by_cases hb0 : b = 0
  · have hI2 : ∫ ω, ‖⟪Φ ω, η⟫_𝕜‖ ^ 2 ∂μ = 0 := by
      have hle : ∫ ω, ‖⟪Φ ω, η⟫_𝕜‖ ^ 2 ∂μ ≤ b ^ 2 := by
        rw [Real.sq_sqrt (mul_nonneg hD₂.le (sq_nonneg _))]; exact hbound₂
      have hge : 0 ≤ ∫ ω, ‖⟪Φ ω, η⟫_𝕜‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      rw [hb0] at hle; linarith
    have hae : ∀ᵐ ω ∂μ, ⟪Φ ω, η⟫_𝕜 = 0 := by
      have h0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint₂).mp hI2
      filter_upwards [h0] with ω hω
      simpa using hω
    have hzero : ∫ ω, ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, η⟫_𝕜 ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with ω hω
      simp [hω]
    simp [hzero, hb0]
  have hapos : 0 < a := lt_of_le_of_ne ha_nonneg (Ne.symm ha0)
  have hbpos : 0 < b := lt_of_le_of_ne hb_nonneg (Ne.symm hb0)
  have hpoint : ∀ ω, ‖⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, η⟫_𝕜‖ ≤
      (b / (2 * a)) * ‖⟪ξ, Ξ ω⟫_𝕜‖ ^ 2 + (a / (2 * b)) * ‖⟪Φ ω, η⟫_𝕜‖ ^ 2 := by
    intro ω
    rw [norm_mul]
    have hsq : 0 ≤ (b * ‖⟪ξ, Ξ ω⟫_𝕜‖ - a * ‖⟪Φ ω, η⟫_𝕜‖) ^ 2 := sq_nonneg _
    have hlin : 2 * a * b * (‖⟪ξ, Ξ ω⟫_𝕜‖ * ‖⟪Φ ω, η⟫_𝕜‖) ≤
        b ^ 2 * ‖⟪ξ, Ξ ω⟫_𝕜‖ ^ 2 + a ^ 2 * ‖⟪Φ ω, η⟫_𝕜‖ ^ 2 := by nlinarith
    have hdiv := div_le_div_of_nonneg_right hlin (by positivity : 0 ≤ 2 * a * b)
    have h1 : 2 * a * b * (‖⟪ξ, Ξ ω⟫_𝕜‖ * ‖⟪Φ ω, η⟫_𝕜‖) / (2 * a * b) =
        ‖⟪ξ, Ξ ω⟫_𝕜‖ * ‖⟪Φ ω, η⟫_𝕜‖ := mul_div_cancel_left₀ _ (by positivity)
    have h2 : (b ^ 2 * ‖⟪ξ, Ξ ω⟫_𝕜‖ ^ 2 + a ^ 2 * ‖⟪Φ ω, η⟫_𝕜‖ ^ 2) / (2 * a * b) =
        (b / (2 * a)) * ‖⟪ξ, Ξ ω⟫_𝕜‖ ^ 2 + (a / (2 * b)) * ‖⟪Φ ω, η⟫_𝕜‖ ^ 2 := by
      field_simp
    linarith
  have hint_rhs : Integrable (fun ω ↦
      (b / (2 * a)) * ‖⟪ξ, Ξ ω⟫_𝕜‖ ^ 2 + (a / (2 * b)) * ‖⟪Φ ω, η⟫_𝕜‖ ^ 2) μ :=
    (hint₁.const_mul _).add (hint₂.const_mul _)
  calc ‖∫ ω, ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, η⟫_𝕜 ∂μ‖
      ≤ ∫ ω, ‖⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, η⟫_𝕜‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ((b / (2 * a)) * ‖⟪ξ, Ξ ω⟫_𝕜‖ ^ 2 + (a / (2 * b)) * ‖⟪Φ ω, η⟫_𝕜‖ ^ 2) ∂μ :=
        integral_mono hint.norm hint_rhs hpoint
    _ = (b / (2 * a)) * (∫ ω, ‖⟪ξ, Ξ ω⟫_𝕜‖ ^ 2 ∂μ) +
          (a / (2 * b)) * (∫ ω, ‖⟪Φ ω, η⟫_𝕜‖ ^ 2 ∂μ) := by
        rw [integral_add (hint₁.const_mul _) (hint₂.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ (b / (2 * a)) * a ^ 2 + (a / (2 * b)) * b ^ 2 := by
        have hI1 : ∫ ω, ‖⟪ξ, Ξ ω⟫_𝕜‖ ^ 2 ∂μ ≤ a ^ 2 := by
          rw [Real.sq_sqrt (mul_nonneg hD₁.le (sq_nonneg _))]; exact (hΞb ξ).2
        have hI2 : ∫ ω, ‖⟪Φ ω, η⟫_𝕜‖ ^ 2 ∂μ ≤ b ^ 2 := by
          rw [Real.sq_sqrt (mul_nonneg hD₂.le (sq_nonneg _))]; exact hbound₂
        gcongr
    _ = a * b := by field_simp; norm_num

omit [CompleteSpace H] in
/-- Swapping the two families in `HasBoundedBiframeForm` preserves boundedness. -/
theorem HasBoundedBiframeForm.swap {μ : Measure Ω} {Ξ Φ : Ω → H}
    (h : HasBoundedBiframeForm 𝕜 μ Ξ Φ) : HasBoundedBiframeForm 𝕜 μ Φ Ξ := by
  rcases h with ⟨M, hM, hB⟩
  refine ⟨M, hM, fun ξ η ↦ ?_⟩
  have h1 := hB η ξ
  have heq : (fun ω ↦ ⟪ξ, Φ ω⟫_𝕜 * ⟪Ξ ω, η⟫_𝕜) =
      fun ω ↦ starRingEnd 𝕜 (⟪η, Ξ ω⟫_𝕜 * ⟪Φ ω, ξ⟫_𝕜) := by
    ext ω
    simp only [map_mul, inner_conj_symm, mul_comm]
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact (RCLike.conjCLE (K := 𝕜)).toContinuousLinearMap.integrable_comp h1.1
  · rw [heq, integral_starRingEnd_apply, RCLike.norm_conj]
    simpa [mul_comm, mul_left_comm, mul_assoc] using h1.2

/-- The adjoint of `biframeOperator 𝕜 μ Ξ Φ` is `biframeOperator 𝕜 μ Φ Ξ`. -/
theorem adjoint_biframeOperator {μ : Measure Ω} {Ξ Φ : Ω → H}
    (h : HasBoundedBiframeForm 𝕜 μ Ξ Φ) :
    (biframeOperator 𝕜 μ Ξ Φ).adjoint = biframeOperator 𝕜 μ Φ Ξ := by
  refine ext fun ξ ↦ ext_inner_right 𝕜 fun η ↦ ?_
  rw [adjoint_inner_left, inner_biframeOperator_apply h.swap, ← inner_conj_symm,
    inner_biframeOperator_apply h]
  have heq : (fun ω ↦ ⟪ξ, Φ ω⟫_𝕜 * ⟪Ξ ω, η⟫_𝕜) =
      fun ω ↦ starRingEnd 𝕜 (⟪η, Ξ ω⟫_𝕜 * ⟪Φ ω, ξ⟫_𝕜) := by
    ext ω
    simp only [map_mul, inner_conj_symm, mul_comm]
  rw [heq, integral_starRingEnd_apply]

/-- Transforming `(Ξ, Φ)` by bounded operators `(S, U)` preserves `HasBoundedBiframeForm`. -/
theorem HasBoundedBiframeForm.comp_left_right {μ : Measure Ω} {Ξ Φ : Ω → H}
    (h : HasBoundedBiframeForm 𝕜 μ Ξ Φ) (S U : H →L[𝕜] H) :
    HasBoundedBiframeForm 𝕜 μ (fun ω ↦ S (Ξ ω)) (fun ω ↦ U (Φ ω)) := by
  rcases h with ⟨M, hM, hB⟩
  refine ⟨M * ‖S.adjoint‖ * ‖U.adjoint‖, by positivity, fun ξ η ↦ ?_⟩
  have h1 := hB (S.adjoint ξ) (U.adjoint η)
  have heq : (fun ω ↦ ⟪ξ, S (Ξ ω)⟫_𝕜 * ⟪U (Φ ω), η⟫_𝕜) =
      fun ω ↦ ⟪S.adjoint ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, U.adjoint η⟫_𝕜 := by
    ext ω; simp only [adjoint_inner_left, adjoint_inner_right]
  refine ⟨heq ▸ h1.1, ?_⟩
  rw [heq]
  have hstep1 : M * ‖S.adjoint ξ‖ * ‖U.adjoint η‖ ≤ M * (‖S.adjoint‖ * ‖ξ‖) * (‖U.adjoint‖ * ‖η‖) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (le_opNorm _ _) hM) (le_opNorm _ _)
      (norm_nonneg _) (by positivity)
  calc ‖∫ ω, ⟪S.adjoint ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, U.adjoint η⟫_𝕜 ∂μ‖
      ≤ M * ‖S.adjoint ξ‖ * ‖U.adjoint η‖ := h1.2
    _ ≤ M * (‖S.adjoint‖ * ‖ξ‖) * (‖U.adjoint‖ * ‖η‖) := hstep1
    _ = M * ‖S.adjoint‖ * ‖U.adjoint‖ * ‖ξ‖ * ‖η‖ := by ring

/-- Operator transformation formula (`eq. 6`):
`𝒯_{S Ξ, U Φ} = U ∘L 𝒯_{Ξ, Φ} ∘L S.adjoint`. -/
theorem biframeOperator_comp_left_right {μ : Measure Ω} {Ξ Φ : Ω → H}
    (h : HasBoundedBiframeForm 𝕜 μ Ξ Φ) (S U : H →L[𝕜] H) :
    biframeOperator 𝕜 μ (fun ω ↦ S (Ξ ω)) (fun ω ↦ U (Φ ω)) =
      U ∘L biframeOperator 𝕜 μ Ξ Φ ∘L S.adjoint := by
  refine ext fun ξ ↦ ext_inner_right 𝕜 fun η ↦ ?_
  rw [inner_biframeOperator_apply (h.comp_left_right S U), comp_apply, comp_apply,
    ← adjoint_inner_right U, inner_biframeOperator_apply h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [adjoint_inner_left, adjoint_inner_right]

end BiframeOperator

section DiscreteAndRiesz

variable {𝕜 Ω H : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

variable (𝕜) in
/-- Two families `Ξ, Φ : Ω → H` are *pair frames* with respect to `(Ω, μ)` (`Corollary 3.7`)
when they are weakly measurable and their biframe operator is well-defined and invertible. -/
def IsPairFrame [MeasurableSpace Ω] (μ : Measure Ω) (Ξ Φ : Ω → H) : Prop :=
  IsWeaklyMeasurable 𝕜 Ξ ∧ IsWeaklyMeasurable 𝕜 Φ ∧
    HasBoundedBiframeForm 𝕜 μ Ξ Φ ∧ IsUnit (biframeOperator 𝕜 μ Ξ Φ)

theorem isPairFrame_def [MeasurableSpace Ω] {μ : Measure Ω} {Ξ Φ : Ω → H} :
    IsPairFrame 𝕜 μ Ξ Φ ↔
      IsWeaklyMeasurable 𝕜 Ξ ∧ IsWeaklyMeasurable 𝕜 Φ ∧
        HasBoundedBiframeForm 𝕜 μ Ξ Φ ∧ IsUnit (biframeOperator 𝕜 μ Ξ Φ) :=
  Iff.rfl

variable (𝕜) in
/-- Two continuous Bessel sequences `(Ξ, Φ)` are *dual continuous frames* if
`⟪ξ, η⟫_𝕜 = ∫ ω, ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, η⟫_𝕜 ∂μ` for all `ξ, η ∈ H`. -/
def IsDualContinuousFrame [MeasurableSpace Ω] (μ : Measure Ω) (Ξ Φ : Ω → H) : Prop :=
  IsContinuousBessel 𝕜 μ Ξ ∧ IsContinuousBessel 𝕜 μ Φ ∧
    ∀ ξ η : H, ⟪ξ, η⟫_𝕜 = ∫ ω, ⟪ξ, Ξ ω⟫_𝕜 * ⟪Φ ω, η⟫_𝕜 ∂μ

/-- Equivalence between dual continuous frames (`main.tex` Section 2, `(i)`–`(iii)`) and the
identity biframe operator `biframeOperator 𝕜 μ Ξ Φ = 1`. -/
theorem isDualContinuousFrame_iff_biframeOperator_eq_one [MeasurableSpace Ω] {μ : Measure Ω}
    {Ξ Φ : Ω → H} :
    IsDualContinuousFrame 𝕜 μ Ξ Φ ↔
      IsContinuousBessel 𝕜 μ Ξ ∧ IsContinuousBessel 𝕜 μ Φ ∧ biframeOperator 𝕜 μ Ξ Φ = 1 := by
  constructor
  · rintro ⟨hΞ, hΦ, hdual⟩
    have hb := hasBoundedBiframeForm_of_isContinuousBessel hΞ hΦ
    refine ⟨hΞ, hΦ, ext fun ξ ↦ ext_inner_right 𝕜 fun η ↦ ?_⟩
    rw [inner_biframeOperator_apply hb, one_apply_eq_self, ← hdual ξ η]
  · rintro ⟨hΞ, hΦ, hop⟩
    have hb := hasBoundedBiframeForm_of_isContinuousBessel hΞ hΦ
    refine ⟨hΞ, hΦ, fun ξ η ↦ ?_⟩
    rw [← inner_biframeOperator_apply hb, hop, one_apply_eq_self]

/-- Duality of continuous Bessel sequences is symmetric: `(Ξ, Φ)` are dual continuous frames if
and only if `(Φ, Ξ)` are dual continuous frames (`main.tex` Section 2, `(i) ↔ (ii)`). -/
theorem isDualContinuousFrame_symm [MeasurableSpace Ω] {μ : Measure Ω} {Ξ Φ : Ω → H} :
    IsDualContinuousFrame 𝕜 μ Ξ Φ ↔ IsDualContinuousFrame 𝕜 μ Φ Ξ := by
  rw [isDualContinuousFrame_iff_biframeOperator_eq_one,
    isDualContinuousFrame_iff_biframeOperator_eq_one]
  constructor
  · rintro ⟨hΞ, hΦ, hop⟩
    have hb := hasBoundedBiframeForm_of_isContinuousBessel hΞ hΦ
    refine ⟨hΦ, hΞ, ?_⟩
    rw [← adjoint_biframeOperator hb, hop]; exact star_one _
  · rintro ⟨hΦ, hΞ, hop⟩
    have hb := hasBoundedBiframeForm_of_isContinuousBessel hΦ hΞ
    refine ⟨hΞ, hΦ, ?_⟩
    rw [← adjoint_biframeOperator hb, hop]; exact star_one _

variable (𝕜) in
/-- A continuous Bessel sequence `Φ` is a *`g`-dual frame* of `Ξ` (`Definition 3.18`) if there
exists an invertible operator `A : H →L[𝕜] H` such that
`⟪ξ, η⟫_𝕜 = ∫ ω, ⟪A ξ, Φ ω⟫_𝕜 * ⟪Ξ ω, η⟫_𝕜 ∂μ` for all `ξ, η ∈ H`. -/
def IsGDualContinuousFrame [MeasurableSpace Ω] (μ : Measure Ω) (Ξ Φ : Ω → H) : Prop :=
  IsContinuousBessel 𝕜 μ Ξ ∧ IsContinuousBessel 𝕜 μ Φ ∧
    ∃ A : H →L[𝕜] H, IsUnit A ∧
      ∀ ξ η : H, ⟪ξ, η⟫_𝕜 = ∫ ω, ⟪A ξ, Φ ω⟫_𝕜 * ⟪Ξ ω, η⟫_𝕜 ∂μ

omit [CompleteSpace H] in
theorem isGDualContinuousFrame_def [MeasurableSpace Ω] {μ : Measure Ω} {Ξ Φ : Ω → H} :
    IsGDualContinuousFrame 𝕜 μ Ξ Φ ↔
      IsContinuousBessel 𝕜 μ Ξ ∧ IsContinuousBessel 𝕜 μ Φ ∧
        ∃ A : H →L[𝕜] H, IsUnit A ∧
          ∀ ξ η : H, ⟪ξ, η⟫_𝕜 = ∫ ω, ⟪A ξ, Φ ω⟫_𝕜 * ⟪Ξ ω, η⟫_𝕜 ∂μ :=
  Iff.rfl

variable (𝕜) in
/-- Two families `Ξ, Φ : Ω → H` are *biorthogonal* if `⟪Ξ i, Φ j⟫_𝕜 = δ_{i,j}`. -/
def IsBiorthogonal [DecidableEq Ω] (Ξ Φ : Ω → H) : Prop :=
  ∀ i j : Ω, ⟪Ξ i, Φ j⟫_𝕜 = if i = j then 1 else 0

omit [CompleteSpace H] in
theorem isBiorthogonal_def [DecidableEq Ω] {Ξ Φ : Ω → H} :
    IsBiorthogonal 𝕜 Ξ Φ ↔ ∀ i j : Ω, ⟪Ξ i, Φ j⟫_𝕜 = if i = j then 1 else 0 :=
  Iff.rfl

variable (𝕜) in
/-- A family `Ξ : Ω → H` is a *Riesz basis* for `H` if there exist an invertible bounded
operator `U : H →L[𝕜] H` and an orthonormal basis `e : HilbertBasis Ω 𝕜 H` such that
`Ξ ω = U (e ω)` for all `ω ∈ Ω`. -/
def IsRieszBasis (Ξ : Ω → H) : Prop :=
  ∃ (U : H →L[𝕜] H) (e : HilbertBasis Ω 𝕜 H), IsUnit U ∧ ∀ ω : Ω, Ξ ω = U (e ω)

omit [CompleteSpace H] in
theorem isRieszBasis_def {Ξ : Ω → H} :
    IsRieszBasis 𝕜 Ξ ↔
      ∃ (U : H →L[𝕜] H) (e : HilbertBasis Ω 𝕜 H), IsUnit U ∧ ∀ ω : Ω, Ξ ω = U (e ω) :=
  Iff.rfl

variable (𝕜) in
/-- Given an orthonormal basis `e : HilbertBasis Ω 𝕜 H`, `[e]` (`biframeOrthonormalOrbit 𝕜 e`)
is the set of families `Ξ : Ω → H` such that `(e, Ξ)` is a continuous biframe with respect to
counting measure (`Definition 3.21`). -/
def biframeOrthonormalOrbit [MeasurableSpace Ω] (e : HilbertBasis Ω 𝕜 H) : Set (Ω → H) :=
  { Ξ : Ω → H | IsContinuousBiframe 𝕜 (Measure.count : Measure Ω) e Ξ }

omit [CompleteSpace H] in
theorem mem_biframeOrthonormalOrbit_def [MeasurableSpace Ω] {e : HilbertBasis Ω 𝕜 H}
    {Ξ : Ω → H} :
    Ξ ∈ biframeOrthonormalOrbit 𝕜 e ↔ IsContinuousBiframe 𝕜 (Measure.count : Measure Ω) e Ξ :=
  Iff.rfl

variable (𝕜) in
/-- A family `Ξ : Ω → H` is a *continuous biframe-Riesz basis* (`b`-Riesz basis, `Definition 3.24`)
if there exists an orthonormal basis `e : HilbertBasis Ω 𝕜 H` such that `(e, Ξ)` forms a
continuous biframe with respect to counting measure. -/
def IsContinuousBiframeRieszBasis [MeasurableSpace Ω] (Ξ : Ω → H) : Prop :=
  ∃ e : HilbertBasis Ω 𝕜 H, Ξ ∈ biframeOrthonormalOrbit 𝕜 e

omit [CompleteSpace H] in
theorem isContinuousBiframeRieszBasis_def [MeasurableSpace Ω] {Ξ : Ω → H} :
    IsContinuousBiframeRieszBasis 𝕜 Ξ ↔
      ∃ e : HilbertBasis Ω 𝕜 H, Ξ ∈ biframeOrthonormalOrbit 𝕜 e :=
  Iff.rfl

omit [CompleteSpace H] in
/-- Every orthonormal basis `e : HilbertBasis Ω 𝕜 H` is a continuous Bessel sequence with bound `1`
with respect to counting measure. -/
theorem HilbertBasis.isContinuousBessel_count [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSingletonClass Ω] (e : HilbertBasis Ω 𝕜 H) :
    IsContinuousBessel 𝕜 (Measure.count : Measure Ω) e := by
  refine ⟨fun ξ ↦ Measurable.of_discrete, 1, zero_lt_one, fun ξ ↦ ?_⟩
  have hsum : Summable fun ω ↦ ‖⟪ξ, e ω⟫_𝕜‖ ^ 2 := by
    have hs := e.summable_inner_mul_inner ξ ξ
    have heq : (fun ω ↦ ⟪ξ, e ω⟫_𝕜 * ⟪e ω, ξ⟫_𝕜) =
        fun ω ↦ ((‖⟪ξ, e ω⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
      ext ω
      rw [← inner_conj_symm (e ω) ξ, RCLike.mul_conj, ← RCLike.ofReal_pow]
    rw [heq, RCLike.summable_ofReal] at hs
    exact hs
  have hint : Integrable (fun ω ↦ ‖⟪ξ, e ω⟫_𝕜‖ ^ 2) Measure.count := by
    rw [integrable_count_iff]
    simpa [Real.norm_eq_abs, abs_sq] using hsum
  refine ⟨hint, ?_⟩
  rw [integral_countable hint]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  have htsum : ∑' ω, ‖⟪ξ, e ω⟫_𝕜‖ ^ 2 = ‖ξ‖ ^ 2 := by
    have ht := e.tsum_inner_mul_inner ξ ξ
    have heq : (fun ω ↦ ⟪ξ, e ω⟫_𝕜 * ⟪e ω, ξ⟫_𝕜) =
        fun ω ↦ ((‖⟪ξ, e ω⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
      ext ω
      rw [← inner_conj_symm (e ω) ξ, RCLike.mul_conj, ← RCLike.ofReal_pow]
    rw [heq, ← RCLike.ofReal_tsum, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at ht
    exact RCLike.ofReal_injective ht
  rw [htsum, one_mul]

/-- The biframe operator of an orthonormal basis `e : HilbertBasis Ω 𝕜 H` with respect to
counting measure is the identity `1 : H →L[𝕜] H`. -/
theorem biframeOperator_hilbertBasis_eq_one [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSingletonClass Ω] (e : HilbertBasis Ω 𝕜 H) :
    biframeOperator 𝕜 (Measure.count : Measure Ω) e e = 1 := by
  have hb := hasBoundedBiframeForm_of_isContinuousBessel
    (HilbertBasis.isContinuousBessel_count e) (HilbertBasis.isContinuousBessel_count e)
  refine ext fun ξ ↦ ext_inner_right 𝕜 fun η ↦ ?_
  rw [inner_biframeOperator_apply hb, one_apply_eq_self]
  have hint := (hb.choose_spec.2 ξ η).1
  rw [integral_countable hint]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  exact e.tsum_inner_mul_inner ξ η

end DiscreteAndRiesz

section BanachNeumann

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
variable [NormedSpace 𝕜 X] [CompleteSpace X]

/-- **Neumann series invertibility** (`Theorem 2.4` / `ta`): on a Banach space `X`, if
`T : X →L[𝕜] X` satisfies `‖1 - T‖ < 1`, then `T` is invertible (`IsUnit T`). -/
theorem isUnit_of_norm_one_sub_lt_one {T : X →L[𝕜] X} (h : ‖(1 : X →L[𝕜] X) - T‖ < 1) :
    IsUnit T := by
  have hu : IsUnit ((1 : X →L[𝕜] X) - ((1 : X →L[𝕜] X) - T)) :=
    (Units.oneSub ((1 : X →L[𝕜] X) - T) h).isUnit
  simpa using hu

end BanachNeumann

end Papers.arxiv_2312_06905
