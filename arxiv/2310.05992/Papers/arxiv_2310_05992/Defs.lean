module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hafida Massit, Mohamed Rossafi, Choonkil
   Park, "Controlled finite continuous frames", arXiv:2310.05992 (v1),
   https://arxiv.org/abs/2310.05992. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ContinuousFrame.Operators
public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Definitions for Controlled Finite Continuous Frames

Core definitions and basic operator-theoretic properties for controlled continuous frames in
inner product and Hilbert spaces over an `RCLike` scalar field `𝕜`, corresponding to Sections 1–2
of Massit, Rossafi, and Park (*Controlled finite continuous frames*, `arXiv:2310.05992v1`).

## Main declarations

- `Papers.«arxiv-2310.05992».IsWeaklyMeasurableFamily`: weak measurability `ς ↦ ⟪F ς, f⟫_𝕜`.
- `Papers.«arxiv-2310.05992».contFrameOp`: the continuous frame operator `S_F`.
- `Papers.«arxiv-2310.05992».controlledFrameOp`: the `V`-controlled continuous frame operator
  `S_{VF} = V ∘ S_F`.
- `Papers.«arxiv-2310.05992».IsControlledFrameWithBounds`,
  `Papers.«arxiv-2310.05992».IsControlledFrame`,
  `Papers.«arxiv-2310.05992».IsTightControlledFrameWithBound`,
  `Papers.«arxiv-2310.05992».IsTightControlledFrame`,
  `Papers.«arxiv-2310.05992».IsParsevalControlledFrame`: `V`-controlled continuous frames, tight
  `V`-controlled frames, and Parseval `V`-controlled frames.
- `Papers.«arxiv-2310.05992».IsDualContinuousFrame`: dual continuous frame pair `(F, G)`.
- `Papers.«arxiv-2310.05992».AreEquivalentFamilies`: operator-equivalence of vector families.

## Source correspondence

From `main.tex` (`arXiv:2310.05992v1`):

- Section 1 (`\label{1}`, lines 84–116): `InnerProductSpace.IsContinuousFrameWithBounds`,
  `InnerProductSpace.IsContinuousBesselWithBound`, `contFrameOp`, `IsDualContinuousFrame`.
- Section 2 (`\label{d1eq1}`, lines 125–141): `controlledFrameOp`,
  `IsControlledFrameWithBounds`, `IsControlledFrame`, `IsTightControlledFrameWithBound`,
  `IsTightControlledFrame`, `IsParsevalControlledFrame`.
- Section 2 (line 612): `AreEquivalentFamilies`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2310_05992

section MeasurabilityAndOperators

variable {𝕜 H A : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace A]

variable (𝕜) in
/-- A family `F : A → H` is **weakly measurable** with respect to `μ` if `ς ↦ ⟪F ς, f⟫_𝕜` is
`AEStronglyMeasurable` for every `f : H`. -/
def IsWeaklyMeasurableFamily (μ : Measure A) (F : A → H) : Prop :=
  ∀ f : H, AEStronglyMeasurable (fun ς : A ↦ ⟪F ς, f⟫_𝕜) μ

variable (𝕜) in
/-- Definitional equation for `IsWeaklyMeasurableFamily`. -/
theorem isWeaklyMeasurableFamily_def (μ : Measure A) (F : A → H) :
    IsWeaklyMeasurableFamily 𝕜 μ F = ∀ f : H, AEStronglyMeasurable (fun ς : A ↦ ⟪F ς, f⟫_𝕜) μ :=
  rfl

/-- Characterization of `IsWeaklyMeasurableFamily`. -/
@[simp, grind =]
theorem isWeaklyMeasurableFamily_iff {μ : Measure A} {F : A → H} :
    IsWeaklyMeasurableFamily 𝕜 μ F ↔ ∀ f : H, AEStronglyMeasurable (fun ς : A ↦ ⟪F ς, f⟫_𝕜) μ :=
  Iff.rfl

/-- Bridge between `IsWeaklyMeasurableFamily` and `InnerProductSpace.IsMeasurableGFamily` for the
canonical scalar family `scalarGFamily 𝕜 F`. -/
theorem isWeaklyMeasurableFamily_iff_isMeasurableGFamily {μ : Measure A} {F : A → H} :
    IsWeaklyMeasurableFamily 𝕜 μ F ↔
      IsMeasurableGFamily (fun (_ : ℕ) (_ : A) ↦ (1 : 𝕜)) μ (scalarGFamily 𝕜 F) := by
  refine ⟨fun h f _ ↦ ?_, fun h f ↦ ?_⟩
  · convert h f using 1; ext ς; simp [scalarGFamily_apply]
  · convert h f 0 using 1; ext ς; simp [scalarGFamily_apply]

/-- Postcomposing a weakly measurable family with a bounded linear operator `T : H →L[𝕜] H'`
preserves weak measurability. -/
theorem IsWeaklyMeasurableFamily.comp_op [CompleteSpace H] {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] [CompleteSpace H'] {μ : Measure A} {F : A → H}
    (hF : IsWeaklyMeasurableFamily 𝕜 μ F) (T : H →L[𝕜] H') :
    IsWeaklyMeasurableFamily 𝕜 μ (fun ς ↦ T (F ς)) := fun g ↦ by
  simpa only [← ContinuousLinearMap.adjoint_inner_right] using hF (T.adjoint g)

/-- Restricting the measure preserves weak measurability. -/
theorem IsWeaklyMeasurableFamily.restrict {μ : Measure A} {F : A → H}
    (hF : IsWeaklyMeasurableFamily 𝕜 μ F) (J : Set A) :
    IsWeaklyMeasurableFamily 𝕜 (μ.restrict J) F := fun f ↦
  (hF f).mono_measure Measure.restrict_le_self

section CompleteOperators

variable [CompleteSpace H]

variable (𝕜) in
/-- The **continuous frame operator** `S_F : H →L[𝕜] H` of a family `F : A → H`, defined via
`InnerProductSpace.contGFrameCLM` on the scalar family `scalarGFamily 𝕜 F`. When `F` is weakly
measurable and Bessel, `⟪S_F f, g⟫_𝕜 = ∫ ς, ⟪f, F ς⟫_𝕜 * ⟪F ς, g⟫_𝕜 ∂μ`. -/
noncomputable def contFrameOp (μ : Measure A) (F : A → H) : H →L[𝕜] H :=
  contGFrameCLM isMeasurableFiberSeq_const_field μ (scalarGFamily 𝕜 F)

variable (𝕜) in
/-- Definitional equation for `contFrameOp`. -/
theorem contFrameOp_def (μ : Measure A) (F : A → H) :
    contFrameOp 𝕜 μ F = contGFrameCLM isMeasurableFiberSeq_const_field μ (scalarGFamily 𝕜 F) := rfl

variable (𝕜) in
/-- The **`V`-controlled continuous frame operator** `S_{VF} := V ∘ S_F : H →L[𝕜] H`. -/
noncomputable def controlledFrameOp (μ : Measure A) (V : H →L[𝕜] H) (F : A → H) : H →L[𝕜] H :=
  V.comp (contFrameOp 𝕜 μ F)

variable (𝕜) in
/-- Definitional equation for `controlledFrameOp`. -/
theorem controlledFrameOp_def (μ : Measure A) (V : H →L[𝕜] H) (F : A → H) :
    controlledFrameOp 𝕜 μ V F = V.comp (contFrameOp 𝕜 μ F) := rfl

/-- Pointwise evaluation `controlledFrameOp 𝕜 μ V F f = V (contFrameOp 𝕜 μ F f)`. -/
@[simp, grind =]
theorem controlledFrameOp_apply (μ : Measure A) (V : H →L[𝕜] H) (F : A → H) (f : H) :
    controlledFrameOp 𝕜 μ V F f = V (contFrameOp 𝕜 μ F f) := rfl

/-- `contFrameOp 𝕜 μ F` is always self-adjoint. -/
theorem isSelfAdjoint_contFrameOp (μ : Measure A) (F : A → H) :
    IsSelfAdjoint (contFrameOp 𝕜 μ F) :=
  isSelfAdjoint_contGFrameCLM isMeasurableFiberSeq_const_field μ (scalarGFamily 𝕜 F)

/-- `(contFrameOp 𝕜 μ F).adjoint = contFrameOp 𝕜 μ F`. -/
@[simp]
theorem adjoint_contFrameOp (μ : Measure A) (F : A → H) :
    (contFrameOp 𝕜 μ F).adjoint = contFrameOp 𝕜 μ F :=
  (isSelfAdjoint_contFrameOp μ F).adjoint_eq

/-- `contFrameOp 𝕜 μ F` is positive in the Loewner order. -/
theorem isPositive_contFrameOp (μ : Measure A) (F : A → H) :
    ContinuousLinearMap.IsPositive (contFrameOp 𝕜 μ F) :=
  isPositive_contGFrameCLM isMeasurableFiberSeq_const_field μ (scalarGFamily 𝕜 F)

/-- `0 ≤ contFrameOp 𝕜 μ F` in the Loewner order. -/
@[simp]
theorem contFrameOp_nonneg (μ : Measure A) (F : A → H) : 0 ≤ contFrameOp 𝕜 μ F :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_contFrameOp μ F)

/-- Sesquilinear weak-integral identity for `contFrameOp`:
`⟪S_F f, g⟫_𝕜 = ∫ ς, ⟪f, F ς⟫_𝕜 * ⟪F ς, g⟫_𝕜 ∂μ`. -/
theorem inner_contFrameOp_left {μ : Measure A} {F : A → H}
    (hmeas : IsWeaklyMeasurableFamily 𝕜 μ F) (hbess : IsContinuousBessel 𝕜 μ F) (f g : H) :
    ⟪contFrameOp 𝕜 μ F f, g⟫_𝕜 = ∫ ς, ⟪f, F ς⟫_𝕜 * ⟪F ς, g⟫_𝕜 ∂μ := by
  obtain ⟨B, hB⟩ := hbess
  have hgb : IsContinuousGBessel μ (scalarGFamily 𝕜 F) :=
    (isContinuousGBesselWithBound_scalarGFamily_iff.mpr hB).isContinuousGBessel
  have hm := isWeaklyMeasurableFamily_iff_isMeasurableGFamily.mp hmeas
  rw [contFrameOp_def, ← contGMixedFrameCLM_self,
    inner_contGMixedFrameCLM_left isMeasurableFiberSeq_const_field hm hgb hm hgb f g]
  refine integral_congr_ae (Eventually.of_forall fun ς ↦ ?_)
  simp [scalarGFamily_apply, inner_conj_symm, mul_comm]

/-- Real quadratic form `RCLike.re ⟪S_F f, f⟫_𝕜 = ∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ`. -/
theorem re_inner_contFrameOp_self {μ : Measure A} {F : A → H}
    (hmeas : IsWeaklyMeasurableFamily 𝕜 μ F) (hbess : IsContinuousBessel 𝕜 μ F) (f : H) :
    RCLike.re ⟪contFrameOp 𝕜 μ F f, f⟫_𝕜 = ∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ := by
  obtain ⟨B, hB⟩ := hbess
  have hgb : IsContinuousGBessel μ (scalarGFamily 𝕜 F) :=
    (isContinuousGBesselWithBound_scalarGFamily_iff.mpr hB).isContinuousGBessel
  have hm := isWeaklyMeasurableFamily_iff_isMeasurableGFamily.mp hmeas
  simp_rw [← scalarGFamily_apply (𝕜 := 𝕜) F]
  exact re_inner_contGFrameCLM_self isMeasurableFiberSeq_const_field hm hgb f

/-- Sesquilinear weak-integral identity for `controlledFrameOp`:
`⟪S_{VF} f, g⟫_𝕜 = ∫ ς, ⟪f, F ς⟫_𝕜 * ⟪V (F ς), g⟫_𝕜 ∂μ`. -/
theorem inner_controlledFrameOp_left {μ : Measure A} (V : H →L[𝕜] H) {F : A → H}
    (hmeas : IsWeaklyMeasurableFamily 𝕜 μ F) (hbess : IsContinuousBessel 𝕜 μ F) (f g : H) :
    ⟪controlledFrameOp 𝕜 μ V F f, g⟫_𝕜 = ∫ ς, ⟪f, F ς⟫_𝕜 * ⟪V (F ς), g⟫_𝕜 ∂μ := by
  rw [controlledFrameOp_apply, ← ContinuousLinearMap.adjoint_inner_right,
    inner_contFrameOp_left hmeas hbess f (V.adjoint g)]
  refine integral_congr_ae (Eventually.of_forall fun ς ↦ ?_)
  simp only [ContinuousLinearMap.adjoint_inner_right]

/-- Bochner integral representation `contFrameOp 𝕜 μ F f = ∫ ς, ⟪F ς, f⟫_𝕜 • F ς ∂μ` whenever the
integrand is Bochner `μ`-integrable. -/
theorem contFrameOp_eq_integral [NormedSpace ℝ H] {μ : Measure A} {F : A → H}
    (hmeas : IsWeaklyMeasurableFamily 𝕜 μ F) (hbess : IsContinuousBessel 𝕜 μ F) (f : H)
    (hint : Integrable (fun ς : A ↦ ⟪F ς, f⟫_𝕜 • F ς) μ) :
    contFrameOp 𝕜 μ F f = ∫ ς : A, ⟪F ς, f⟫_𝕜 • F ς ∂μ := by
  refine ext_inner_right 𝕜 fun g ↦ ?_
  rw [inner_contFrameOp_left hmeas hbess f g, ← inner_conj_symm (∫ ς : A, ⟪F ς, f⟫_𝕜 • F ς ∂μ) g]
  have hcomm := ((innerSL 𝕜 g).restrictScalars ℝ).integral_comp_comm hint
  change ∫ ς, ⟪g, ⟪F ς, f⟫_𝕜 • F ς⟫_𝕜 ∂μ = ⟪g, ∫ ς, ⟪F ς, f⟫_𝕜 • F ς ∂μ⟫_𝕜 at hcomm
  rw [← hcomm, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun ς ↦ ?_)
  dsimp only
  rw [inner_smul_right, map_mul, inner_conj_symm, inner_conj_symm (F ς) g]

/-- Bochner integral representation `controlledFrameOp 𝕜 μ V F f = ∫ ς, ⟪F ς, f⟫_𝕜 • V (F ς) ∂μ`
whenever `ς ↦ ⟪F ς, f⟫_𝕜 • F ς` is Bochner `μ`-integrable. -/
theorem controlledFrameOp_eq_integral [NormedSpace ℝ H] {μ : Measure A} (V : H →L[𝕜] H) {F : A → H}
    (hmeas : IsWeaklyMeasurableFamily 𝕜 μ F) (hbess : IsContinuousBessel 𝕜 μ F) (f : H)
    (hint : Integrable (fun ς : A ↦ ⟪F ς, f⟫_𝕜 • F ς) μ) :
    controlledFrameOp 𝕜 μ V F f = ∫ ς : A, ⟪F ς, f⟫_𝕜 • V (F ς) ∂μ := by
  rw [controlledFrameOp_apply, contFrameOp_eq_integral hmeas hbess f hint]
  have hcomm := (V.restrictScalars ℝ).integral_comp_comm hint
  change ∫ ς, V (⟪F ς, f⟫_𝕜 • F ς) ∂μ = V (∫ ς, ⟪F ς, f⟫_𝕜 • F ς ∂μ) at hcomm
  rw [← hcomm]
  refine integral_congr_ae (Eventually.of_forall fun ς ↦ ?_)
  simp only [map_smul]

/-- Postcomposing `contFrameOp 𝕜 μ F` with `L : H →L[𝕜] H`:
`contFrameOp 𝕜 μ (fun ς ↦ L (F ς)) = L ∘L contFrameOp 𝕜 μ F ∘L L.adjoint`. -/
theorem contFrameOp_comp_op {μ : Measure A} {F : A → H}
    (hmeas : IsWeaklyMeasurableFamily 𝕜 μ F) (hbess : IsContinuousBessel 𝕜 μ F) (L : H →L[𝕜] H) :
    contFrameOp 𝕜 μ (fun ς ↦ L (F ς)) = L.comp ((contFrameOp 𝕜 μ F).comp L.adjoint) := by
  ext f
  refine ext_inner_right 𝕜 fun g ↦ ?_
  obtain ⟨B, hB⟩ := hbess
  have hbessL : IsContinuousBessel 𝕜 μ (fun ς ↦ L (F ς)) := by
    refine ⟨B * ‖L‖ ^ 2, mul_nonneg hB.1 (sq_nonneg _), fun h ↦ ?_⟩
    have h1 := (hB.2 (L.adjoint h)).1
    have h2 := (hB.2 (L.adjoint h)).2
    have heq : (fun ς ↦ ‖⟪L (F ς), h⟫_𝕜‖ ^ 2) = fun ς ↦ ‖⟪F ς, L.adjoint h⟫_𝕜‖ ^ 2 := by
      ext ς; rw [← ContinuousLinearMap.adjoint_inner_right]
    rw [heq]
    refine ⟨h1, h2.trans ?_⟩
    have hnorm : ‖L.adjoint h‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖h‖ ^ 2 := by
      calc ‖L.adjoint h‖ ^ 2 ≤ (‖L.adjoint‖ * ‖h‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (L.adjoint.le_opNorm h) 2
        _ = ‖L‖ ^ 2 * ‖h‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map, mul_pow]
    calc B * ‖L.adjoint h‖ ^ 2 ≤ B * (‖L‖ ^ 2 * ‖h‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm hB.1
      _ = B * ‖L‖ ^ 2 * ‖h‖ ^ 2 := by ring
  rw [inner_contFrameOp_left (hmeas.comp_op L) hbessL f g,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_right,
    inner_contFrameOp_left hmeas ⟨B, hB⟩ (L.adjoint f) (L.adjoint g)]
  refine integral_congr_ae (Eventually.of_forall fun ς ↦ ?_)
  simp only [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]

/-- A weakly measurable family `F` is a continuous frame if and only if `contFrameOp 𝕜 μ F` is
invertible (`IsUnit`). -/
theorem isContinuousFrame_iff_isUnit_contFrameOp {μ : Measure A} {F : A → H}
    (hmeas : IsWeaklyMeasurableFamily 𝕜 μ F) :
    IsContinuousFrame 𝕜 μ F ↔ IsUnit (contFrameOp 𝕜 μ F) := by
  have hiff : IsContinuousFrame 𝕜 μ F ↔ IsContinuousGFrame μ (scalarGFamily 𝕜 F) :=
    ⟨fun ⟨a, b, hab⟩ ↦ ⟨a, b, isContinuousGFrameWithBounds_scalarGFamily_iff.mpr hab⟩,
     fun ⟨a, b, hab⟩ ↦ ⟨a, b, isContinuousGFrameWithBounds_scalarGFamily_iff.mp hab⟩⟩
  rw [hiff, contFrameOp_def]
  exact isContinuousGFrame_iff_isUnit_contGFrameCLM isMeasurableFiberSeq_const_field
    (isWeaklyMeasurableFamily_iff_isMeasurableGFamily.mp hmeas)

/-- A weakly measurable family `F` is a continuous frame if and only if `contFrameOp 𝕜 μ F` is
strictly positive. -/
theorem isContinuousFrame_iff_isStrictlyPositive_contFrameOp {μ : Measure A} {F : A → H}
    (hmeas : IsWeaklyMeasurableFamily 𝕜 μ F) :
    IsContinuousFrame 𝕜 μ F ↔ IsStrictlyPositive (contFrameOp 𝕜 μ F) := by
  rw [isContinuousFrame_iff_isUnit_contFrameOp hmeas]
  exact ⟨fun hu ↦ IsStrictlyPositive.iff_of_unital.mpr ⟨contFrameOp_nonneg μ F, hu⟩,
    fun hsp ↦ hsp.isUnit⟩

end CompleteOperators

end MeasurabilityAndOperators

/-! ### Controlled Continuous Frames, Duals, and Equivalence -/

section ControlledFrames

variable {𝕜 H A : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace A]

variable (𝕜) in
/-- **Definition 2.1 (`arXiv:2310.05992v1`)**: `F : A → H` is a **`V`-controlled continuous
`(A₀, B₀)`-frame** over `(A, μ)` if `V` is invertible (`IsUnit V`), `0 < A₀ ≤ B₀`, and for every
`f : H`, `ς ↦ ⟪f, F ς⟫_𝕜 * ⟪V (F ς), f⟫_𝕜` is `μ`-integrable with real integral lying in
`[A₀ * ‖f‖ ^ 2, B₀ * ‖f‖ ^ 2]`. -/
def IsControlledFrameWithBounds (μ : Measure A) (V : H →L[𝕜] H) (F : A → H)
    (A₀ B₀ : ℝ) : Prop :=
  IsUnit V ∧ 0 < A₀ ∧ A₀ ≤ B₀ ∧ ∀ f : H,
    Integrable (fun ς : A ↦ ⟪f, F ς⟫_𝕜 * ⟪V (F ς), f⟫_𝕜) μ ∧
      RCLike.im (∫ ς : A, ⟪f, F ς⟫_𝕜 * ⟪V (F ς), f⟫_𝕜 ∂μ) = 0 ∧
      A₀ * ‖f‖ ^ 2 ≤ RCLike.re (∫ ς : A, ⟪f, F ς⟫_𝕜 * ⟪V (F ς), f⟫_𝕜 ∂μ) ∧
      RCLike.re (∫ ς : A, ⟪f, F ς⟫_𝕜 * ⟪V (F ς), f⟫_𝕜 ∂μ) ≤ B₀ * ‖f‖ ^ 2

variable (𝕜) in
/-- Definitional equation for `IsControlledFrameWithBounds`. -/
theorem isControlledFrameWithBounds_def (μ : Measure A) (V : H →L[𝕜] H) (F : A → H)
    (A₀ B₀ : ℝ) :
    IsControlledFrameWithBounds 𝕜 μ V F A₀ B₀ =
      (IsUnit V ∧ 0 < A₀ ∧ A₀ ≤ B₀ ∧ ∀ f : H,
        Integrable (fun ς : A ↦ ⟪f, F ς⟫_𝕜 * ⟪V (F ς), f⟫_𝕜) μ ∧
          RCLike.im (∫ ς : A, ⟪f, F ς⟫_𝕜 * ⟪V (F ς), f⟫_𝕜 ∂μ) = 0 ∧
          A₀ * ‖f‖ ^ 2 ≤ RCLike.re (∫ ς : A, ⟪f, F ς⟫_𝕜 * ⟪V (F ς), f⟫_𝕜 ∂μ) ∧
          RCLike.re (∫ ς : A, ⟪f, F ς⟫_𝕜 * ⟪V (F ς), f⟫_𝕜 ∂μ) ≤ B₀ * ‖f‖ ^ 2) := rfl

/-- Characterization of `IsControlledFrameWithBounds`. -/
@[simp, grind =]
theorem isControlledFrameWithBounds_iff {μ : Measure A} {V : H →L[𝕜] H} {F : A → H}
    {A₀ B₀ : ℝ} :
    IsControlledFrameWithBounds 𝕜 μ V F A₀ B₀ ↔
      IsUnit V ∧ 0 < A₀ ∧ A₀ ≤ B₀ ∧ ∀ f : H,
        Integrable (fun ς : A ↦ ⟪f, F ς⟫_𝕜 * ⟪V (F ς), f⟫_𝕜) μ ∧
          RCLike.im (∫ ς : A, ⟪f, F ς⟫_𝕜 * ⟪V (F ς), f⟫_𝕜 ∂μ) = 0 ∧
          A₀ * ‖f‖ ^ 2 ≤ RCLike.re (∫ ς : A, ⟪f, F ς⟫_𝕜 * ⟪V (F ς), f⟫_𝕜 ∂μ) ∧
          RCLike.re (∫ ς : A, ⟪f, F ς⟫_𝕜 * ⟪V (F ς), f⟫_𝕜 ∂μ) ≤ B₀ * ‖f‖ ^ 2 := Iff.rfl

theorem IsControlledFrameWithBounds.isUnit {μ : Measure A} {V : H →L[𝕜] H} {F : A → H}
    {A₀ B₀ : ℝ} (h : IsControlledFrameWithBounds 𝕜 μ V F A₀ B₀) : IsUnit V := h.1

theorem IsControlledFrameWithBounds.lower_pos {μ : Measure A} {V : H →L[𝕜] H} {F : A → H}
    {A₀ B₀ : ℝ} (h : IsControlledFrameWithBounds 𝕜 μ V F A₀ B₀) : 0 < A₀ := h.2.1

theorem IsControlledFrameWithBounds.le {μ : Measure A} {V : H →L[𝕜] H} {F : A → H}
    {A₀ B₀ : ℝ} (h : IsControlledFrameWithBounds 𝕜 μ V F A₀ B₀) : A₀ ≤ B₀ := h.2.2.1

theorem IsControlledFrameWithBounds.upper_pos {μ : Measure A} {V : H →L[𝕜] H} {F : A → H}
    {A₀ B₀ : ℝ} (h : IsControlledFrameWithBounds 𝕜 μ V F A₀ B₀) : 0 < B₀ :=
  h.lower_pos.trans_le h.le

theorem IsControlledFrameWithBounds.integrable {μ : Measure A} {V : H →L[𝕜] H} {F : A → H}
    {A₀ B₀ : ℝ} (h : IsControlledFrameWithBounds 𝕜 μ V F A₀ B₀) (f : H) :
    Integrable (fun ς : A ↦ ⟪f, F ς⟫_𝕜 * ⟪V (F ς), f⟫_𝕜) μ := (h.2.2.2 f).1

theorem IsControlledFrameWithBounds.im_eq_zero {μ : Measure A} {V : H →L[𝕜] H} {F : A → H}
    {A₀ B₀ : ℝ} (h : IsControlledFrameWithBounds 𝕜 μ V F A₀ B₀) (f : H) :
    RCLike.im (∫ ς : A, ⟪f, F ς⟫_𝕜 * ⟪V (F ς), f⟫_𝕜 ∂μ) = 0 := (h.2.2.2 f).2.1

theorem IsControlledFrameWithBounds.lower_le {μ : Measure A} {V : H →L[𝕜] H} {F : A → H}
    {A₀ B₀ : ℝ} (h : IsControlledFrameWithBounds 𝕜 μ V F A₀ B₀) (f : H) :
    A₀ * ‖f‖ ^ 2 ≤ RCLike.re (∫ ς : A, ⟪f, F ς⟫_𝕜 * ⟪V (F ς), f⟫_𝕜 ∂μ) := (h.2.2.2 f).2.2.1

theorem IsControlledFrameWithBounds.le_upper {μ : Measure A} {V : H →L[𝕜] H} {F : A → H}
    {A₀ B₀ : ℝ} (h : IsControlledFrameWithBounds 𝕜 μ V F A₀ B₀) (f : H) :
    RCLike.re (∫ ς : A, ⟪f, F ς⟫_𝕜 * ⟪V (F ς), f⟫_𝕜 ∂μ) ≤ B₀ * ‖f‖ ^ 2 := (h.2.2.2 f).2.2.2

/-- Widening controlled frame bounds to `0 < A' ≤ A₀` and `B₀ ≤ B'`. -/
theorem IsControlledFrameWithBounds.mono {μ : Measure A} {V : H →L[𝕜] H} {F : A → H}
    {A₀ B₀ A' B' : ℝ} (h : IsControlledFrameWithBounds 𝕜 μ V F A₀ B₀)
    (hA' : 0 < A') (hAA' : A' ≤ A₀) (hBB' : B₀ ≤ B') :
    IsControlledFrameWithBounds 𝕜 μ V F A' B' :=
  ⟨h.isUnit, hA', hAA'.trans (h.le.trans hBB'), fun f ↦
    ⟨h.integrable f, h.im_eq_zero f,
      (mul_le_mul_of_nonneg_right hAA' (sq_nonneg ‖f‖)).trans (h.lower_le f),
      (h.le_upper f).trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg ‖f‖))⟩⟩

variable (𝕜) in
/-- `F : A → H` is a **`V`-controlled continuous frame** over `(A, μ)` if it admits some
controlled frame bounds `0 < A₀ ≤ B₀`. -/
def IsControlledFrame (μ : Measure A) (V : H →L[𝕜] H) (F : A → H) : Prop :=
  ∃ A₀ B₀, IsControlledFrameWithBounds 𝕜 μ V F A₀ B₀

variable (𝕜) in
/-- Definitional equation for `IsControlledFrame`. -/
theorem isControlledFrame_def (μ : Measure A) (V : H →L[𝕜] H) (F : A → H) :
    IsControlledFrame 𝕜 μ V F = ∃ A₀ B₀, IsControlledFrameWithBounds 𝕜 μ V F A₀ B₀ := rfl

/-- Characterization of `IsControlledFrame`. -/
@[simp, grind =]
theorem isControlledFrame_iff {μ : Measure A} {V : H →L[𝕜] H} {F : A → H} :
    IsControlledFrame 𝕜 μ V F ↔ ∃ A₀ B₀, IsControlledFrameWithBounds 𝕜 μ V F A₀ B₀ := Iff.rfl

theorem IsControlledFrameWithBounds.isControlledFrame {μ : Measure A} {V : H →L[𝕜] H}
    {F : A → H} {A₀ B₀ : ℝ} (h : IsControlledFrameWithBounds 𝕜 μ V F A₀ B₀) :
    IsControlledFrame 𝕜 μ V F := ⟨A₀, B₀, h⟩

theorem IsControlledFrame.isUnit {μ : Measure A} {V : H →L[𝕜] H} {F : A → H}
    (h : IsControlledFrame 𝕜 μ V F) : IsUnit V :=
  let ⟨_, _, hab⟩ := h; hab.isUnit

variable (𝕜) in
/-- An **`A₀`-tight `V`-controlled continuous frame** is a `V`-controlled `(A₀, A₀)`-frame. -/
def IsTightControlledFrameWithBound (μ : Measure A) (V : H →L[𝕜] H) (F : A → H)
    (A₀ : ℝ) : Prop :=
  IsControlledFrameWithBounds 𝕜 μ V F A₀ A₀

variable (𝕜) in
/-- Definitional equation for `IsTightControlledFrameWithBound`. -/
theorem isTightControlledFrameWithBound_def (μ : Measure A) (V : H →L[𝕜] H) (F : A → H)
    (A₀ : ℝ) :
    IsTightControlledFrameWithBound 𝕜 μ V F A₀ =
      IsControlledFrameWithBounds 𝕜 μ V F A₀ A₀ := rfl

/-- Characterization of `IsTightControlledFrameWithBound`. -/
@[simp, grind =]
theorem isTightControlledFrameWithBound_iff {μ : Measure A} {V : H →L[𝕜] H} {F : A → H}
    {A₀ : ℝ} :
    IsTightControlledFrameWithBound 𝕜 μ V F A₀ ↔
      IsControlledFrameWithBounds 𝕜 μ V F A₀ A₀ := Iff.rfl

/-- Exact quadratic identity for an `A₀`-tight `V`-controlled frame:
`∫ ς, ⟪f, F ς⟫_𝕜 * ⟪V (F ς), f⟫_𝕜 ∂μ = A₀ * ‖f‖ ^ 2`. -/
theorem IsTightControlledFrameWithBound.integral_eq {μ : Measure A} {V : H →L[𝕜] H}
    {F : A → H} {A₀ : ℝ} (h : IsTightControlledFrameWithBound 𝕜 μ V F A₀) (f : H) :
    (∫ ς : A, ⟪f, F ς⟫_𝕜 * ⟪V (F ς), f⟫_𝕜 ∂μ) = (A₀ * ‖f‖ ^ 2 : ℝ) := by
  apply RCLike.ext
  · rw [RCLike.ofReal_re]
    exact le_antisymm (h.le_upper f) (h.lower_le f)
  · rw [RCLike.ofReal_im]
    exact h.im_eq_zero f

variable (𝕜) in
/-- A **tight `V`-controlled continuous frame** is `A₀`-tight for some `A₀ > 0`. -/
def IsTightControlledFrame (μ : Measure A) (V : H →L[𝕜] H) (F : A → H) : Prop :=
  ∃ A₀, IsTightControlledFrameWithBound 𝕜 μ V F A₀

variable (𝕜) in
/-- Definitional equation for `IsTightControlledFrame`. -/
theorem isTightControlledFrame_def (μ : Measure A) (V : H →L[𝕜] H) (F : A → H) :
    IsTightControlledFrame 𝕜 μ V F = ∃ A₀, IsTightControlledFrameWithBound 𝕜 μ V F A₀ := rfl

/-- Characterization of `IsTightControlledFrame`. -/
@[simp, grind =]
theorem isTightControlledFrame_iff {μ : Measure A} {V : H →L[𝕜] H} {F : A → H} :
    IsTightControlledFrame 𝕜 μ V F ↔ ∃ A₀, IsTightControlledFrameWithBound 𝕜 μ V F A₀ := Iff.rfl

variable (𝕜) in
/-- A **Parseval `V`-controlled continuous frame** is a `V`-controlled `(1, 1)`-frame. -/
def IsParsevalControlledFrame (μ : Measure A) (V : H →L[𝕜] H) (F : A → H) : Prop :=
  IsControlledFrameWithBounds 𝕜 μ V F 1 1

variable (𝕜) in
/-- Definitional equation for `IsParsevalControlledFrame`. -/
theorem isParsevalControlledFrame_def (μ : Measure A) (V : H →L[𝕜] H) (F : A → H) :
    IsParsevalControlledFrame 𝕜 μ V F = IsControlledFrameWithBounds 𝕜 μ V F 1 1 := rfl

/-- Characterization of `IsParsevalControlledFrame`. -/
@[simp, grind =]
theorem isParsevalControlledFrame_iff {μ : Measure A} {V : H →L[𝕜] H} {F : A → H} :
    IsParsevalControlledFrame 𝕜 μ V F ↔ IsControlledFrameWithBounds 𝕜 μ V F 1 1 := Iff.rfl

/-- Exact Parseval identity `∫ ς, ⟪f, F ς⟫_𝕜 * ⟪V (F ς), f⟫_𝕜 ∂μ = ‖f‖ ^ 2`. -/
theorem IsParsevalControlledFrame.integral_eq {μ : Measure A} {V : H →L[𝕜] H} {F : A → H}
    (h : IsParsevalControlledFrame 𝕜 μ V F) (f : H) :
    (∫ ς : A, ⟪f, F ς⟫_𝕜 * ⟪V (F ς), f⟫_𝕜 ∂μ) = (‖f‖ ^ 2 : ℝ) := by
  simpa using IsTightControlledFrameWithBound.integral_eq h f

/-- When `V = 1`, `IsControlledFrameWithBounds` coincides with `IsContinuousFrameWithBounds`. -/
theorem isControlledFrameWithBounds_one_iff {μ : Measure A} {F : A → H} {A₀ B₀ : ℝ} :
    IsControlledFrameWithBounds 𝕜 μ (1 : H →L[𝕜] H) F A₀ B₀ ↔
      IsContinuousFrameWithBounds 𝕜 μ F A₀ B₀ := by
  rw [isControlledFrameWithBounds_iff, isContinuousFrameWithBounds_iff]
  simp only [isUnit_one, true_and, one_apply_eq_self]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun f ↦ ?_
  have heq : (fun ς : A ↦ ⟪f, F ς⟫_𝕜 * ⟪F ς, f⟫_𝕜) =
      fun ς : A ↦ ((‖⟪F ς, f⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    ext ς
    rw [mul_comm, ← inner_conj_symm (F ς) f, RCLike.conj_mul, RCLike.ofReal_pow, RCLike.norm_conj]
  have hint_iff : Integrable (fun ς : A ↦ ((‖⟪F ς, f⟫_𝕜‖ ^ 2 : ℝ) : 𝕜)) μ ↔
      Integrable (fun ς : A ↦ ‖⟪F ς, f⟫_𝕜‖ ^ 2) μ := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := RCLike.reCLM.integrable_comp h
      simpa using h1
    · exact (RCLike.ofRealCLM (K := 𝕜)).integrable_comp h
  rw [heq, hint_iff, integral_ofReal, RCLike.ofReal_im, RCLike.ofReal_re]
  simp

variable (𝕜) in
/-- **Dual continuous frame** (Section 1 of `arXiv:2310.05992v1`): `G` is a dual continuous frame
for `F` over `(A, μ)` if both `F` and `G` are weakly measurable continuous Bessel families and
`⟪f, g⟫_𝕜 = ∫ ς, ⟪f, F ς⟫_𝕜 * ⟪G ς, g⟫_𝕜 ∂μ` for all `f, g : H`. -/
def IsDualContinuousFrame (μ : Measure A) (F G : A → H) : Prop :=
  IsWeaklyMeasurableFamily 𝕜 μ F ∧ IsContinuousBessel 𝕜 μ F ∧
  IsWeaklyMeasurableFamily 𝕜 μ G ∧ IsContinuousBessel 𝕜 μ G ∧
  ∀ f g : H, ⟪f, g⟫_𝕜 = ∫ ς : A, ⟪f, F ς⟫_𝕜 * ⟪G ς, g⟫_𝕜 ∂μ

variable (𝕜) in
/-- Definitional equation for `IsDualContinuousFrame`. -/
theorem isDualContinuousFrame_def (μ : Measure A) (F G : A → H) :
    IsDualContinuousFrame 𝕜 μ F G =
      (IsWeaklyMeasurableFamily 𝕜 μ F ∧ IsContinuousBessel 𝕜 μ F ∧
       IsWeaklyMeasurableFamily 𝕜 μ G ∧ IsContinuousBessel 𝕜 μ G ∧
       ∀ f g : H, ⟪f, g⟫_𝕜 = ∫ ς : A, ⟪f, F ς⟫_𝕜 * ⟪G ς, g⟫_𝕜 ∂μ) := rfl

omit [MeasurableSpace A] in
variable (𝕜) in
/-- **Equivalent families** (Remark 2.23 of `arXiv:2310.05992v1`): `G` is equivalent to `F` if
there exists an invertible bounded linear operator `P : H →L[𝕜] H` (`IsUnit P`) such that
`G ς = P (F ς)` for all `ς : A`. -/
def AreEquivalentFamilies (F G : A → H) : Prop :=
  ∃ P : H →L[𝕜] H, IsUnit P ∧ ∀ ς : A, G ς = P (F ς)

omit [MeasurableSpace A] in
variable (𝕜) in
/-- Definitional equation for `AreEquivalentFamilies`. -/
theorem areEquivalentFamilies_def (F G : A → H) :
    AreEquivalentFamilies 𝕜 F G = ∃ P : H →L[𝕜] H, IsUnit P ∧ ∀ ς : A, G ς = P (F ς) := rfl

end ControlledFrames

end Papers.arxiv_2310_05992
