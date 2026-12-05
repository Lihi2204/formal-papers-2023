/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hatim Labrigui, Mohamed Rossafi, Abdeslam Touri, and Nadia Assila, "Integral Operator Frames on
Hilbert C*-modules", arXiv:2301.07217 (v1), https://arxiv.org/abs/2301.07217v1. Original paper
copyright (c) 2023 Hatim Labrigui, Mohamed Rossafi, Abdeslam Touri, and Nadia Assila, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by or affiliation with
the original authors or copyright holders is implied. See README.md. -/

public import PaperLib.Analysis.HilbertCStarModule.AdjointableRange
public import PaperLib.Analysis.HilbertCStarModule.L2Space
public import Papers.arxiv_2301_07217.Preliminaries

/-!
# Section 2: Integral Operator Frames, Frame Operators, Duals, and Independence

This module formalizes Section 2 (`\section{Integral Operator Frames for End_A^*(H)}`) of
Labrigui, Rossafi, Touri, and Assila, *Integral Operator Frames on Hilbert C*-modules*
(`arXiv:2301.07217v1`, `main.tex`), lines 142–493 (with Examples
2.2 and 2.6 placed in `Papers.arxiv_2301_07217.Examples`).

## Main declarations

* `Papers.arxiv_2301_07217.IsIntegralOperatorBesselWithBound`,
  `Papers.arxiv_2301_07217.IsIntegralOperatorBessel`,
  `Papers.arxiv_2301_07217.IsIntegralOperatorFrameWithBounds`,
  `Papers.arxiv_2301_07217.IsIntegralOperatorFrame`,
  `Papers.arxiv_2301_07217.IsTightIntegralOperatorFrameWithBound`,
  `Papers.arxiv_2301_07217.IsTightIntegralOperatorFrame`,
  `Papers.arxiv_2301_07217.IsParsevalIntegralOperatorFrame`: integral operator Bessel families,
  frames, tight frames, and Parseval frames (Definition 2.1, ).
* `Papers.arxiv_2301_07217.analysisOp`, `Papers.arxiv_2301_07217.synthesisOp`,
  `Papers.arxiv_2301_07217.frameOp`: the analysis operator `R_T`, synthesis operator `R_T^*`, and
  frame operator `S_T = R_T^* R_T` (`main.tex` L239–258).
* `Papers.arxiv_2301_07217.frameOp_isSelfAdjoint`, `Papers.arxiv_2301_07217.frameOp_nonneg`,
  `Papers.arxiv_2301_07217.frameOp_isUnit`,
  `Papers.arxiv_2301_07217.frameOp_reconstruction_weak`,
  `Papers.arxiv_2301_07217.frameOp_reconstruction`: properties of `S_T` and reconstruction
  formula (Theorem 2.3, ).
* `Papers.arxiv_2301_07217.isIntegralOperatorFrame_iff_norm_bounds`: norm-only frame criterion for
  Bessel families (Theorem 2.4, ).
* `Papers.arxiv_2301_07217.IsDualIntegralOperatorFrame`,
  `Papers.arxiv_2301_07217.canonicalDualFamily`,
  `Papers.arxiv_2301_07217.canonicalDualFamily_isIntegralOperatorFrameWithBounds`,
  `Papers.arxiv_2301_07217.canonicalDualFamily_isDual`,
  `Papers.arxiv_2301_07217.exists_dual_integralOperatorFrame`: dual integral operator frames
  (Definition 2.5 & Theorem 2.7), plus `Papers.arxiv_2301_07217.erratum_thm_dual_upper_bound`.
* `Papers.arxiv_2301_07217.IsIndependent`,
  `Papers.arxiv_2301_07217.isIntegralOperatorFrame_iff_boundedBelow`,
  `Papers.arxiv_2301_07217.isIntegralOperatorFrame_and_isIndependent_iff_bijective`,
  `Papers.arxiv_2301_07217.exists_adjointable_inverse_of_bijective`, and
  `isIntegralOperatorFrame_and_isIndependent_iff_exists_adjointable_inverse`:
  independent operator families and invertibility of `R_T` (Definition 2.8,  &
  Theorem 2.9, ).

## Source correspondence

* Definition 2.1 (, L145–161): `IsIntegralOperatorFrameWithBounds`,
  `IsIntegralOperatorBesselWithBound`, `IsTightIntegralOperatorFrameWithBound`,
  `IsParsevalIntegralOperatorFrame`.
* Examples 2.2 and 2.6: formalized in `Papers.arxiv_2301_07217.Examples`.
* `R_T`, `R_T^*`, `S_T` (L239–258): `analysisOp`, `synthesisOp`, `frameOp`.
* Theorem 2.3 (, L259–286): `frameOp_isSelfAdjoint`, `frameOp_nonneg`, `frameOp_isUnit`,
  `frameOp_reconstruction_weak`, `frameOp_reconstruction`.
* Theorem 2.4 (, L287–322): `isIntegralOperatorFrame_iff_norm_bounds`.
* Definition 2.5 (L323–328): `IsDualIntegralOperatorFrame`.
* Theorem 2.7 (L414–433): `canonicalDualFamily_isIntegralOperatorFrameWithBounds`,
  `canonicalDualFamily_isDual`, `exists_dual_integralOperatorFrame`;
  proof exponent typo at L430 disproved in `erratum_thm_dual_upper_bound`.
* Definition 2.8 (, L435–440): `IsIndependent`.
* Theorem 2.9 (, L441–492): `isIntegralOperatorFrame_iff_boundedBelow`,
  `isIntegralOperatorFrame_and_isIndependent_iff_bijective`,
  `exists_adjointable_inverse_of_bijective`,
  `isIntegralOperatorFrame_and_isIndependent_iff_exists_adjointable_inverse`.

## Formalization Notes

* In the proof of Theorem 2.7 (`main.tex` L430), the upper bound for the canonical dual frame is
  written as `B ‖S_T⁻¹‖⁻²` rather than `B ‖S_T⁻¹‖²`. This fails whenever `‖S_T⁻¹‖ > 1`; see
  `erratum_thm_dual_upper_bound` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2301_07217

open scoped InnerProductSpace ComplexOrder CStarAlgebra
open CStarModule Filter MeasureTheory Topology

/-! ### Integral Operator Bessel Families, Frames, Tight and Parseval Frames -/

section Definitions

variable {A H Ω : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H]

/-- A measurable family `T : Ω → AdjointableEnd A H` is an integral operator Bessel family with
Bessel bound `B > 0` if `ω ↦ T ω x` and `ω ↦ (T ω).adjoint y` are a.e. strongly measurable,
`ω ↦ ⟪T ω x, T ω x⟫_A` is Bochner integrable, and `∫ ω, ⟪T ω x, T ω x⟫_A ∂μ ≤ B • ⟪x, x⟫_A`
for all `x, y : H`. -/
def IsIntegralOperatorBesselWithBound (T : Ω → AdjointableEnd A H) (B : ℝ) : Prop :=
  0 < B ∧
    (∀ x : H, AEStronglyMeasurable (fun ω ↦ T ω x) μ) ∧
    (∀ y : H, AEStronglyMeasurable (fun ω ↦ (T ω).adjoint y) μ) ∧
    (∀ x : H, Integrable (fun ω ↦ ⟪T ω x, T ω x⟫_A) μ) ∧
    (∀ x : H, ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ ≤ B • ⟪x, x⟫_A)

/-- `T : Ω → AdjointableEnd A H` is an integral operator Bessel family for `H`. -/
def IsIntegralOperatorBessel (T : Ω → AdjointableEnd A H) : Prop :=
  ∃ B : ℝ, IsIntegralOperatorBesselWithBound μ T B

/-- `T : Ω → AdjointableEnd A H` is an integral operator frame for `AdjointableEnd A H` with
frame bounds `A₀, B > 0`. -/
def IsIntegralOperatorFrameWithBounds (T : Ω → AdjointableEnd A H) (A₀ B : ℝ) : Prop :=
  0 < A₀ ∧ 0 < B ∧
    (∀ x : H, AEStronglyMeasurable (fun ω ↦ T ω x) μ) ∧
    (∀ y : H, AEStronglyMeasurable (fun ω ↦ (T ω).adjoint y) μ) ∧
    (∀ x : H, Integrable (fun ω ↦ ⟪T ω x, T ω x⟫_A) μ) ∧
    (∀ x : H, A₀ • ⟪x, x⟫_A ≤ ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ ∧
      ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ ≤ B • ⟪x, x⟫_A)

/-- `T : Ω → AdjointableEnd A H` is an integral operator frame for `AdjointableEnd A H`. -/
def IsIntegralOperatorFrame (T : Ω → AdjointableEnd A H) : Prop :=
  ∃ A₀ B : ℝ, IsIntegralOperatorFrameWithBounds μ T A₀ B

/-- `T : Ω → AdjointableEnd A H` is an `A₀`-tight integral operator frame (`A₀ > 0`). -/
def IsTightIntegralOperatorFrameWithBound (T : Ω → AdjointableEnd A H) (A₀ : ℝ) : Prop :=
  0 < A₀ ∧
    (∀ x : H, AEStronglyMeasurable (fun ω ↦ T ω x) μ) ∧
    (∀ y : H, AEStronglyMeasurable (fun ω ↦ (T ω).adjoint y) μ) ∧
    (∀ x : H, Integrable (fun ω ↦ ⟪T ω x, T ω x⟫_A) μ) ∧
    (∀ x : H, ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ = A₀ • ⟪x, x⟫_A)

/-- `T : Ω → AdjointableEnd A H` is a tight integral operator frame. -/
def IsTightIntegralOperatorFrame (T : Ω → AdjointableEnd A H) : Prop :=
  ∃ A₀ : ℝ, IsTightIntegralOperatorFrameWithBound μ T A₀

/-- `T : Ω → AdjointableEnd A H` is a normalized tight (Parseval) integral operator frame. -/
def IsParsevalIntegralOperatorFrame (T : Ω → AdjointableEnd A H) : Prop :=
  IsTightIntegralOperatorFrameWithBound μ T 1

lemma isIntegralOperatorBesselWithBound_def (T : Ω → AdjointableEnd A H) (B : ℝ) :
    IsIntegralOperatorBesselWithBound μ T B = (0 < B ∧
      (∀ x : H, AEStronglyMeasurable (fun ω ↦ T ω x) μ) ∧
      (∀ y : H, AEStronglyMeasurable (fun ω ↦ (T ω).adjoint y) μ) ∧
      (∀ x : H, Integrable (fun ω ↦ ⟪T ω x, T ω x⟫_A) μ) ∧
      (∀ x : H, ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ ≤ B • ⟪x, x⟫_A)) := rfl

lemma isIntegralOperatorBessel_def (T : Ω → AdjointableEnd A H) :
    IsIntegralOperatorBessel μ T = (∃ B : ℝ, IsIntegralOperatorBesselWithBound μ T B) := rfl

lemma isIntegralOperatorFrameWithBounds_def (T : Ω → AdjointableEnd A H) (A₀ B : ℝ) :
    IsIntegralOperatorFrameWithBounds μ T A₀ B = (0 < A₀ ∧ 0 < B ∧
      (∀ x : H, AEStronglyMeasurable (fun ω ↦ T ω x) μ) ∧
      (∀ y : H, AEStronglyMeasurable (fun ω ↦ (T ω).adjoint y) μ) ∧
      (∀ x : H, Integrable (fun ω ↦ ⟪T ω x, T ω x⟫_A) μ) ∧
      (∀ x : H, A₀ • ⟪x, x⟫_A ≤ ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ ∧
        ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ ≤ B • ⟪x, x⟫_A)) := rfl

lemma isIntegralOperatorFrame_def (T : Ω → AdjointableEnd A H) :
    IsIntegralOperatorFrame μ T =
      (∃ A₀ B : ℝ, IsIntegralOperatorFrameWithBounds μ T A₀ B) := rfl

lemma isTightIntegralOperatorFrameWithBound_def (T : Ω → AdjointableEnd A H) (A₀ : ℝ) :
    IsTightIntegralOperatorFrameWithBound μ T A₀ = (0 < A₀ ∧
      (∀ x : H, AEStronglyMeasurable (fun ω ↦ T ω x) μ) ∧
      (∀ y : H, AEStronglyMeasurable (fun ω ↦ (T ω).adjoint y) μ) ∧
      (∀ x : H, Integrable (fun ω ↦ ⟪T ω x, T ω x⟫_A) μ) ∧
      (∀ x : H, ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ = A₀ • ⟪x, x⟫_A)) := rfl

lemma isTightIntegralOperatorFrame_def (T : Ω → AdjointableEnd A H) :
    IsTightIntegralOperatorFrame μ T =
      (∃ A₀ : ℝ, IsTightIntegralOperatorFrameWithBound μ T A₀) := rfl

lemma isParsevalIntegralOperatorFrame_def (T : Ω → AdjointableEnd A H) :
    IsParsevalIntegralOperatorFrame μ T = IsTightIntegralOperatorFrameWithBound μ T 1 := rfl

@[simp, grind =] lemma isIntegralOperatorBesselWithBound_iff {T : Ω → AdjointableEnd A H}
    {B : ℝ} :
    IsIntegralOperatorBesselWithBound μ T B ↔ 0 < B ∧
      (∀ x : H, AEStronglyMeasurable (fun ω ↦ T ω x) μ) ∧
      (∀ y : H, AEStronglyMeasurable (fun ω ↦ (T ω).adjoint y) μ) ∧
      (∀ x : H, Integrable (fun ω ↦ ⟪T ω x, T ω x⟫_A) μ) ∧
      (∀ x : H, ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ ≤ B • ⟪x, x⟫_A) := Iff.rfl

@[simp, grind =] lemma isIntegralOperatorBessel_iff {T : Ω → AdjointableEnd A H} :
    IsIntegralOperatorBessel μ T ↔ ∃ B : ℝ, IsIntegralOperatorBesselWithBound μ T B := Iff.rfl

@[simp, grind =] lemma isIntegralOperatorFrameWithBounds_iff {T : Ω → AdjointableEnd A H}
    {A₀ B : ℝ} :
    IsIntegralOperatorFrameWithBounds μ T A₀ B ↔ 0 < A₀ ∧ 0 < B ∧
      (∀ x : H, AEStronglyMeasurable (fun ω ↦ T ω x) μ) ∧
      (∀ y : H, AEStronglyMeasurable (fun ω ↦ (T ω).adjoint y) μ) ∧
      (∀ x : H, Integrable (fun ω ↦ ⟪T ω x, T ω x⟫_A) μ) ∧
      (∀ x : H, A₀ • ⟪x, x⟫_A ≤ ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ ∧
        ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ ≤ B • ⟪x, x⟫_A) := Iff.rfl

@[simp, grind =] lemma isIntegralOperatorFrame_iff {T : Ω → AdjointableEnd A H} :
    IsIntegralOperatorFrame μ T ↔ ∃ A₀ B : ℝ, IsIntegralOperatorFrameWithBounds μ T A₀ B :=
  Iff.rfl

@[simp, grind =] lemma isTightIntegralOperatorFrameWithBound_iff {T : Ω → AdjointableEnd A H}
    {A₀ : ℝ} :
    IsTightIntegralOperatorFrameWithBound μ T A₀ ↔ 0 < A₀ ∧
      (∀ x : H, AEStronglyMeasurable (fun ω ↦ T ω x) μ) ∧
      (∀ y : H, AEStronglyMeasurable (fun ω ↦ (T ω).adjoint y) μ) ∧
      (∀ x : H, Integrable (fun ω ↦ ⟪T ω x, T ω x⟫_A) μ) ∧
      (∀ x : H, ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ = A₀ • ⟪x, x⟫_A) := Iff.rfl

@[simp, grind =] lemma isTightIntegralOperatorFrame_iff {T : Ω → AdjointableEnd A H} :
    IsTightIntegralOperatorFrame μ T ↔
      ∃ A₀ : ℝ, IsTightIntegralOperatorFrameWithBound μ T A₀ := Iff.rfl

@[simp, grind =] lemma isParsevalIntegralOperatorFrame_iff {T : Ω → AdjointableEnd A H} :
    IsParsevalIntegralOperatorFrame μ T ↔ IsTightIntegralOperatorFrameWithBound μ T 1 := Iff.rfl

variable {μ}

/-- Every integral operator frame with bounds `A₀, B` is an integral operator Bessel family with
bound `B`. -/
theorem IsIntegralOperatorFrameWithBounds.isIntegralOperatorBesselWithBound
    {T : Ω → AdjointableEnd A H} {A₀ B : ℝ}
    (hT : IsIntegralOperatorFrameWithBounds μ T A₀ B) :
    IsIntegralOperatorBesselWithBound μ T B :=
  ⟨hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, fun x ↦ (hT.2.2.2.2.2 x).2⟩

/-- Every integral operator frame is an integral operator Bessel family. -/
theorem IsIntegralOperatorFrame.isIntegralOperatorBessel {T : Ω → AdjointableEnd A H}
    (hT : IsIntegralOperatorFrame μ T) : IsIntegralOperatorBessel μ T :=
  let ⟨_, B, h⟩ := hT
  ⟨B, h.isIntegralOperatorBesselWithBound⟩

/-- Every `A₀`-tight integral operator frame is an integral operator frame with bounds `A₀, A₀`. -/
theorem IsTightIntegralOperatorFrameWithBound.isIntegralOperatorFrameWithBounds
    {T : Ω → AdjointableEnd A H} {A₀ : ℝ}
    (hT : IsTightIntegralOperatorFrameWithBound μ T A₀) :
    IsIntegralOperatorFrameWithBounds μ T A₀ A₀ :=
  ⟨hT.1, hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, fun x ↦ ⟨(hT.2.2.2.2 x).symm.le, (hT.2.2.2.2 x).le⟩⟩

end Definitions

/-! ### Analysis, Synthesis, and Frame Operators (`R_T`, `R_T^*`, `S_T`) -/

section Operators

variable {A H Ω : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H] [CompleteSpace H]

/-- The bundled adjointable analysis operator `R_T : H → L2CStarModule A H μ` associated with an
integral operator Bessel family `T`. -/
noncomputable def analysisOp {T : Ω → AdjointableEnd A H} {B : ℝ}
    (hT : IsIntegralOperatorBesselWithBound μ T B) :
    AdjointableMap A H (L2CStarModule A H μ) :=
  analysisAdjointable μ T B hT.1.le hT.2.1 hT.2.2.2.1 hT.2.2.2.2 hT.2.2.1

/-- The bundled adjointable synthesis operator `R_T^* : L2CStarModule A H μ → H` associated with an
integral operator Bessel family `T`. -/
noncomputable def synthesisOp {T : Ω → AdjointableEnd A H} {B : ℝ}
    (hT : IsIntegralOperatorBesselWithBound μ T B) :
    AdjointableMap A (L2CStarModule A H μ) H :=
  (analysisOp hT).symm

/-- The bundled adjointable frame operator `S_T = R_T^* R_T : AdjointableEnd A H` associated with
an integral operator Bessel family `T`. -/
noncomputable def frameOp {T : Ω → AdjointableEnd A H} {B : ℝ}
    (hT : IsIntegralOperatorBesselWithBound μ T B) : AdjointableEnd A H :=
  (synthesisOp hT).comp (analysisOp hT)

lemma analysisOp_def {T : Ω → AdjointableEnd A H} {B : ℝ}
    (hT : IsIntegralOperatorBesselWithBound μ T B) :
    analysisOp hT = analysisAdjointable μ T B hT.1.le hT.2.1 hT.2.2.2.1 hT.2.2.2.2 hT.2.2.1 := rfl

lemma synthesisOp_def {T : Ω → AdjointableEnd A H} {B : ℝ}
    (hT : IsIntegralOperatorBesselWithBound μ T B) :
    synthesisOp hT = (analysisOp hT).symm := rfl

lemma frameOp_def {T : Ω → AdjointableEnd A H} {B : ℝ}
    (hT : IsIntegralOperatorBesselWithBound μ T B) :
    frameOp hT = (synthesisOp hT).comp (analysisOp hT) := rfl

@[simp, grind =] lemma analysisOp_apply_coeFn {T : Ω → AdjointableEnd A H} {B : ℝ}
    (hT : IsIntegralOperatorBesselWithBound μ T B) (x : H) :
    analysisOp hT x =
      ofLpCLM A H μ ((memLp_apply_of_bessel μ T hT.2.1 hT.2.2.2.1 x).toLp (fun ω ↦ T ω x)) :=
  analysisAdjointable_apply_coeFn μ T B hT.1.le hT.2.1 hT.2.2.2.1 hT.2.2.2.2 hT.2.2.1 x

@[simp, grind =] lemma synthesisOp_apply {T : Ω → AdjointableEnd A H} {B : ℝ}
    (hT : IsIntegralOperatorBesselWithBound μ T B) (z : L2CStarModule A H μ) :
    synthesisOp hT z = (analysisOp hT).adjoint z := rfl

@[simp, grind =] lemma frameOp_apply {T : Ω → AdjointableEnd A H} {B : ℝ}
    (hT : IsIntegralOperatorBesselWithBound μ T B) (x : H) :
    frameOp hT x = synthesisOp hT (analysisOp hT x) := rfl

/-- `analysisOp` is independent of the choice of Bessel bound `B`. -/
lemma analysisOp_eq_of_bessel {T : Ω → AdjointableEnd A H} {B₁ B₂ : ℝ}
    (hT₁ : IsIntegralOperatorBesselWithBound μ T B₁)
    (hT₂ : IsIntegralOperatorBesselWithBound μ T B₂) :
    analysisOp hT₁ = analysisOp hT₂ := by
  ext x
  rw [analysisOp_apply_coeFn, analysisOp_apply_coeFn]

/-- `frameOp` is independent of the choice of Bessel bound `B`. -/
lemma frameOp_eq_of_bessel {T : Ω → AdjointableEnd A H} {B₁ B₂ : ℝ}
    (hT₁ : IsIntegralOperatorBesselWithBound μ T B₁)
    (hT₂ : IsIntegralOperatorBesselWithBound μ T B₂) :
    frameOp hT₁ = frameOp hT₂ := by
  rw [frameOp_def, synthesisOp_def, frameOp_def, synthesisOp_def,
    analysisOp_eq_of_bessel hT₁ hT₂]

/-- Exact `A`-valued inner product of `analysisOp hT` on `x, y : H`. -/
theorem inner_analysisOp {T : Ω → AdjointableEnd A H} {B : ℝ}
    (hT : IsIntegralOperatorBesselWithBound μ T B) (x y : H) :
    ⟪analysisOp hT x, analysisOp hT y⟫_A = ∫ ω, ⟪T ω x, T ω y⟫_A ∂μ :=
  inner_analysisAdjointable μ T B hT.1.le hT.2.1 hT.2.2.2.1 hT.2.2.2.2 hT.2.2.1 x y

/-- Norm bound `‖analysisOp hT‖ ≤ √B`. -/
theorem norm_analysisOp_le {T : Ω → AdjointableEnd A H} {B : ℝ}
    (hT : IsIntegralOperatorBesselWithBound μ T B) :
    ‖analysisOp hT‖ ≤ √B :=
  norm_analysisAdjointable_le μ T B hT.1.le hT.2.1 hT.2.2.2.1 hT.2.2.2.2 hT.2.2.1

/-- On the Bochner-integrable domain, `synthesisOp hT` acts as `∫ ω, (T ω).adjoint (g ω) ∂μ`. -/
theorem synthesisOp_ofLpCLM_eq_integral {T : Ω → AdjointableEnd A H} {B : ℝ}
    (hT : IsIntegralOperatorBesselWithBound μ T B) {g : Lp H 2 μ}
    (hg : Integrable (fun ω ↦ (T ω).adjoint (g ω)) μ) :
    synthesisOp hT (ofLpCLM A H μ g) = ∫ ω, (T ω).adjoint (g ω) ∂μ :=
  adjoint_analysisAdjointable_ofLpCLM_eq_integral μ T B hT.1.le hT.2.1 hT.2.2.2.1 hT.2.2.2.2
    hT.2.2.1 hg

/-- Exact `A`-valued inner-product identity
`⟪x, frameOp hT y⟫_A = ∫ ω, ⟪T ω x, T ω y⟫_A ∂μ`. -/
theorem frameOp_inner_eq_integral {T : Ω → AdjointableEnd A H} {B : ℝ}
    (hT : IsIntegralOperatorBesselWithBound μ T B) (x y : H) :
    ⟪x, frameOp hT y⟫_A = ∫ ω, ⟪T ω x, T ω y⟫_A ∂μ :=
  CStarModule.frameOp_inner_eq_integral μ T B hT.1.le hT.2.1 hT.2.2.2.1 hT.2.2.2.2 hT.2.2.1 x y

/-- Strong Bochner-integral formula for `frameOp hT x` whenever `ω ↦ (T ω).adjoint (T ω x)` is
Bochner integrable. -/
theorem frameOp_apply_eq_integral {T : Ω → AdjointableEnd A H} {B : ℝ}
    (hT : IsIntegralOperatorBesselWithBound μ T B) {x : H}
    (hx : Integrable (fun ω ↦ (T ω).adjoint (T ω x)) μ) :
    frameOp hT x = ∫ ω, (T ω).adjoint (T ω x) ∂μ :=
  CStarModule.frameOp_apply_eq_integral μ T B hT.1.le hT.2.1 hT.2.2.2.1 hT.2.2.2.2 hT.2.2.1 hx

end Operators

/-! ### Theorem `t2`: Frame Operator Properties and Reconstruction Formula -/

section FrameOperatorProperties

variable {A H Ω : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H] [CompleteSpace H]

open scoped AdjointableEnd

/-- The frame operator `frameOp hT` is self-adjoint in `AdjointableEnd A H`. -/
theorem frameOp_isSelfAdjoint {T : Ω → AdjointableEnd A H} {B : ℝ}
    (hT : IsIntegralOperatorBesselWithBound μ T B) :
    IsSelfAdjoint (frameOp hT) := by
  ext x
  rfl

/-- The frame operator `frameOp hT` is positive in the `C*`-spectral order on
`AdjointableEnd A H`. -/
theorem frameOp_nonneg {T : Ω → AdjointableEnd A H} {B : ℝ}
    (hT : IsIntegralOperatorBesselWithBound μ T B) :
    0 ≤ frameOp hT :=
  (AdjointableEnd.nonneg_iff_inner_nonneg _).mpr fun x ↦ by
    rw [frameOp_inner_eq_integral hT x x]
    exact CStarAlgebra.integral_nonneg fun _ ↦ inner_self_nonneg

/-- Spectral-order bounds `A₀ • 1 ≤ frameOp hT.isIntegralOperatorBesselWithBound ≤ B • 1` for an
integral operator frame with bounds `A₀, B`. -/
theorem frameOp_spectral_bounds {T : Ω → AdjointableEnd A H} {A₀ B : ℝ}
    (hT : IsIntegralOperatorFrameWithBounds μ T A₀ B) :
    algebraMap ℝ (AdjointableEnd A H) A₀ ≤ frameOp hT.isIntegralOperatorBesselWithBound ∧
      frameOp hT.isIntegralOperatorBesselWithBound ≤ algebraMap ℝ (AdjointableEnd A H) B := by
  refine ⟨(AdjointableEnd.algebraMap_le_iff_inner _ A₀).mpr fun x ↦ ?_,
    (AdjointableEnd.le_algebraMap_iff_inner _ B).mpr fun x ↦ ?_⟩
  · rw [frameOp_inner_eq_integral]
    exact (hT.2.2.2.2.2 x).1
  · rw [frameOp_inner_eq_integral]
    exact (hT.2.2.2.2.2 x).2

/-- For any integral operator frame `T` with bounds `A₀, B`, the frame operator `frameOp` is
invertible (`IsUnit`) in `AdjointableEnd A H`, proved via the Neumann-series criterion on
`1 - B⁻¹ • S_T`. -/
theorem frameOp_isUnit {T : Ω → AdjointableEnd A H} {A₀ B : ℝ}
    (hT : IsIntegralOperatorFrameWithBounds μ T A₀ B) :
    IsUnit (frameOp hT.isIntegralOperatorBesselWithBound) := by
  by_cases hsub : Subsingleton H
  · have h1 : frameOp hT.isIntegralOperatorBesselWithBound = 1 :=
      AdjointableMap.ext fun _ ↦ Subsingleton.elim _ _
    rw [h1]
    exact isUnit_one
  have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  have hx₀_pos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
  have hAB : A₀ ≤ B := by
    have hlo_hi := (hT.2.2.2.2.2 x₀).1.trans (hT.2.2.2.2.2 x₀).2
    have hnorm := CStarAlgebra.norm_le_norm_of_le_of_nonneg hlo_hi
      (smul_nonneg hT.1.le inner_self_nonneg)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hT.1.le, Real.norm_of_nonneg hT.2.1.le,
      ← CStarModule.norm_sq_eq A] at hnorm
    exact le_of_mul_le_mul_right hnorm hx₀_pos
  let S := frameOp hT.isIntegralOperatorBesselWithBound
  let U : AdjointableEnd A H :=
    (1 : AdjointableEnd A H) - algebraMap ℝ (AdjointableEnd A H) B⁻¹ * S
  have hU_nn : 0 ≤ U := by
    rw [AdjointableEnd.nonneg_iff_inner_nonneg]
    intro x
    have halg : (algebraMap ℝ (AdjointableEnd A H) B⁻¹ * S) x = B⁻¹ • S x := by
      rw [AdjointableMap.mul_apply, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul,
        AdjointableMap.smul_apply', AdjointableMap.one_apply, Complex.coe_smul]
    change 0 ≤ ⟪x, x - (algebraMap ℝ (AdjointableEnd A H) B⁻¹ * S) x⟫_A
    rw [halg, CStarModule.inner_sub_right, inner_smul_right_real, sub_nonneg,
      frameOp_inner_eq_integral]
    have hle := smul_le_smul_of_nonneg_left (hT.2.2.2.2.2 x).2 (inv_nonneg.mpr hT.2.1.le)
    simpa [smul_smul, inv_mul_cancel₀ hT.2.1.ne'] using hle
  have hU_le : U ≤ algebraMap ℝ (AdjointableEnd A H) ((B - A₀) / B) := by
    rw [AdjointableEnd.le_algebraMap_iff_inner]
    intro x
    have halg : (algebraMap ℝ (AdjointableEnd A H) B⁻¹ * S) x = B⁻¹ • S x := by
      rw [AdjointableMap.mul_apply, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul,
        AdjointableMap.smul_apply', AdjointableMap.one_apply, Complex.coe_smul]
    change ⟪x, x - (algebraMap ℝ (AdjointableEnd A H) B⁻¹ * S) x⟫_A ≤ ((B - A₀) / B) • ⟪x, x⟫_A
    rw [halg, CStarModule.inner_sub_right, inner_smul_right_real, frameOp_inner_eq_integral]
    have hlo := smul_le_smul_of_nonneg_left (hT.2.2.2.2.2 x).1 (inv_nonneg.mpr hT.2.1.le)
    rw [smul_smul] at hlo
    have hsub_le : ⟪x, x⟫_A - B⁻¹ • ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ ≤
        ⟪x, x⟫_A - (B⁻¹ * A₀) • ⟪x, x⟫_A := sub_le_sub_left hlo _
    have hid : ⟪x, x⟫_A - (B⁻¹ * A₀) • ⟪x, x⟫_A = ((B - A₀) / B) • ⟪x, x⟫_A := by
      have hcoef : (1 : ℝ) - B⁻¹ * A₀ = (B - A₀) / B := by
        field_simp [hT.2.1.ne']
      rw [← hcoef, sub_smul, one_smul]
    exact hsub_le.trans_eq hid
  have hU_norm : ‖U‖ < 1 := by
    have hnorm_le := CStarAlgebra.norm_le_norm_of_le_of_nonneg hU_le hU_nn
    have halg_norm : ‖algebraMap ℝ (AdjointableEnd A H) ((B - A₀) / B)‖ ≤ (B - A₀) / B := by
      refine AdjointableMap.opNorm_le_bound _ (div_nonneg (sub_nonneg.mpr hAB) hT.2.1.le) fun x ↦ ?_
      have hx : (algebraMap ℝ (AdjointableEnd A H) ((B - A₀) / B)) x = ((B - A₀) / B) • x := by
        rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, AdjointableMap.smul_apply',
          AdjointableMap.one_apply, Complex.coe_smul]
      rw [hx, norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hAB) hT.2.1.le)]
    have hlt : (B - A₀) / B < 1 := by
      rw [div_lt_one hT.2.1]
      linarith [hT.1]
    exact (hnorm_le.trans halg_norm).trans_lt hlt
  have hBS_norm : ‖(1 : H →L[ℂ] H) - (B⁻¹ : ℝ) • S.toContinuousLinearMap‖ < 1 := by
    have heq : (1 : H →L[ℂ] H) - (B⁻¹ : ℝ) • S.toContinuousLinearMap =
        ((1 : AdjointableEnd A H) -
          algebraMap ℝ (AdjointableEnd A H) B⁻¹ * S).toContinuousLinearMap := by
      ext x
      have halg' : (algebraMap ℝ (AdjointableEnd A H) B⁻¹) (S x) = B⁻¹ • S x := by
        rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, AdjointableMap.smul_apply',
          AdjointableMap.one_apply, Complex.coe_smul]
      simp [halg']
    rw [heq, AdjointableMap.norm_toContinuousLinearMap]
    exact hU_norm
  obtain ⟨W, hBW, hWB⟩ := isUnit_iff_exists.mp (isUnit_of_norm_one_sub_lt_one hBS_norm)
  let VCLM : H →L[ℂ] H := (B⁻¹ : ℝ) • W
  have hSV : S.toContinuousLinearMap * VCLM = 1 := by
    ext x
    have h1 : ((B⁻¹ : ℝ) • S.toContinuousLinearMap) (W x) = x :=
      congrArg (fun f : H →L[ℂ] H ↦ f x) hBW
    simpa [VCLM, mul_apply, smul_apply, map_smul] using h1
  have hVS : VCLM * S.toContinuousLinearMap = 1 := by
    ext x
    have h1 : W (((B⁻¹ : ℝ) • S.toContinuousLinearMap) x) = x :=
      congrArg (fun f : H →L[ℂ] H ↦ f x) hWB
    simpa [VCLM, mul_apply, smul_apply, map_smul] using h1
  let V : AdjointableEnd A H :=
    { toContinuousLinearMap := VCLM
      adjoint := VCLM
      inner_map_left' := fun x y ↦ by
        have hx : x = S (VCLM x) := (congrArg (fun f : H →L[ℂ] H ↦ f x) hSV).symm
        have hy : y = S (VCLM y) := (congrArg (fun f : H →L[ℂ] H ↦ f y) hSV).symm
        calc ⟪VCLM x, y⟫_A = ⟪VCLM x, S (VCLM y)⟫_A := by nth_rw 1 [hy]
          _ = ⟪S.adjoint (VCLM x), VCLM y⟫_A := S.inner_map_right (VCLM x) (VCLM y)
          _ = ⟪S (VCLM x), VCLM y⟫_A := by
              rw [← AdjointableMap.toContinuousLinearMap_star,
                (frameOp_isSelfAdjoint _).star_eq, AdjointableMap.toContinuousLinearMap_apply]
          _ = ⟪x, VCLM y⟫_A := by rw [← hx] }
  refine isUnit_iff_exists.mpr ⟨V, ?_, ?_⟩
  · exact AdjointableMap.toContinuousLinearMap_injective hSV
  · exact AdjointableMap.toContinuousLinearMap_injective hVS

/-- Weak frame reconstruction formula: for any `x, y : H`,
`⟪y, x⟫_A = ∫ ω, ⟪T ω (S_T⁻¹ y), T ω x⟫_A ∂μ`. -/
theorem frameOp_reconstruction_weak {T : Ω → AdjointableEnd A H} {A₀ B : ℝ}
    (hT : IsIntegralOperatorFrameWithBounds μ T A₀ B) (x y : H) :
    let hu := frameOp_isUnit hT
    let Sinv : AdjointableEnd A H := ↑hu.unit⁻¹
    ⟪y, x⟫_A = ∫ ω, ⟪T ω (Sinv y), T ω x⟫_A ∂μ := by
  dsimp only
  let hu := frameOp_isUnit hT
  let Sinv : AdjointableEnd A H := ↑hu.unit⁻¹
  have h1 : ⟪y, x⟫_A = ⟪Sinv y, frameOp hT.isIntegralOperatorBesselWithBound x⟫_A := by
    calc ⟪y, x⟫_A = ⟪(frameOp hT.isIntegralOperatorBesselWithBound * Sinv) y, x⟫_A := by
          rw [hu.mul_val_inv, AdjointableMap.one_apply]
      _ = ⟪Sinv y, (frameOp hT.isIntegralOperatorBesselWithBound).adjoint x⟫_A := by
          rw [AdjointableMap.mul_apply, (frameOp _).inner_map_left]
      _ = ⟪Sinv y, frameOp hT.isIntegralOperatorBesselWithBound x⟫_A := by
          rw [← AdjointableMap.toContinuousLinearMap_star, (frameOp_isSelfAdjoint _).star_eq,
            AdjointableMap.toContinuousLinearMap_apply]
  rw [h1, frameOp_inner_eq_integral]

/-- Bochner frame reconstruction formula: whenever `ω ↦ (T ω).adjoint (T ω x)` is Bochner
integrable, `x = ∫ ω, S_T⁻¹ ((T ω).adjoint (T ω x)) ∂μ`. -/
theorem frameOp_reconstruction {T : Ω → AdjointableEnd A H} {A₀ B : ℝ}
    (hT : IsIntegralOperatorFrameWithBounds μ T A₀ B) {x : H}
    (hx : Integrable (fun ω ↦ (T ω).adjoint (T ω x)) μ) :
    let hu := frameOp_isUnit hT
    let Sinv : AdjointableEnd A H := ↑hu.unit⁻¹
    x = ∫ ω, Sinv ((T ω).adjoint (T ω x)) ∂μ := by
  dsimp only
  have h1 : x = (↑(frameOp_isUnit hT).unit⁻¹ : AdjointableEnd A H)
      (frameOp hT.isIntegralOperatorBesselWithBound x) := by
    change x = ((↑(frameOp_isUnit hT).unit⁻¹ : AdjointableEnd A H) *
      frameOp hT.isIntegralOperatorBesselWithBound) x
    rw [(frameOp_isUnit hT).val_inv_mul, AdjointableMap.one_apply]
  nth_rw 1 [h1]
  rw [frameOp_apply_eq_integral hT.isIntegralOperatorBesselWithBound hx]
  exact ((↑(frameOp_isUnit hT).unit⁻¹ : AdjointableEnd A H).toContinuousLinearMap.integral_comp_comm
    hx).symm

end FrameOperatorProperties

/-! ### Theorem `spp`: Norm-Only Frame Criterion for Bessel Families -/

section NormCriterion

variable {A H Ω : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H] [CompleteSpace H]

/-- An integral operator Bessel family `T` is an integral operator frame if and only if there
exist constants `A₀, B > 0` such that
`A₀ * ‖x‖ ^ 2 ≤ ‖∫ ω, ⟪T ω x, T ω x⟫_A ∂μ‖ ≤ B * ‖x‖ ^ 2` for all `x : H`. -/
theorem isIntegralOperatorFrame_iff_norm_bounds {T : Ω → AdjointableEnd A H}
    (hT : IsIntegralOperatorBessel μ T) :
    IsIntegralOperatorFrame μ T ↔
      ∃ A₀ B : ℝ, 0 < A₀ ∧ 0 < B ∧ ∀ x : H,
        A₀ * ‖x‖ ^ 2 ≤ ‖∫ ω, ⟪T ω x, T ω x⟫_A ∂μ‖ ∧
          ‖∫ ω, ⟪T ω x, T ω x⟫_A ∂μ‖ ≤ B * ‖x‖ ^ 2 := by
  constructor
  · rintro ⟨A₀, B, hframe⟩
    refine ⟨A₀, B, hframe.1, hframe.2.1, fun x ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hframe.2.2.2.2.2 x
    have hnn : 0 ≤ ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ :=
      CStarAlgebra.integral_nonneg fun _ ↦ inner_self_nonneg
    refine ⟨?_, ?_⟩
    · have h := CStarAlgebra.norm_le_norm_of_le_of_nonneg hlo
        (smul_nonneg hframe.1.le inner_self_nonneg)
      simpa [norm_smul, Real.norm_of_nonneg hframe.1.le, CStarModule.norm_sq_eq A] using h
    · have h := CStarAlgebra.norm_le_norm_of_le_of_nonneg hhi hnn
      simpa [norm_smul, Real.norm_of_nonneg hframe.2.1.le, CStarModule.norm_sq_eq A] using h
  · rintro ⟨A₀, B, hA₀, hB, hnorm⟩
    obtain ⟨B₀, hBessel⟩ := hT
    let R := analysisOp hBessel
    have hRnorm : ∀ x : H, √A₀ * ‖x‖ ≤ ‖R x‖ ∧ ‖R x‖ ≤ √B * ‖x‖ := fun x ↦ by
      have hsq : ‖R x‖ ^ 2 = ‖∫ ω, ⟪T ω x, T ω x⟫_A ∂μ‖ := by
        rw [CStarModule.norm_sq_eq A, inner_analysisOp]
      obtain ⟨hlo, hhi⟩ := hnorm x
      constructor
      · refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp ?_
        rw [mul_pow, Real.sq_sqrt hA₀.le, hsq]
        exact hlo
      · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
        rw [mul_pow, Real.sq_sqrt hB.le, hsq]
        exact hhi
    have htfae :
        (∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ x : H, m * ‖x‖ ≤ ‖R x‖ ∧ ‖R x‖ ≤ M * ‖x‖) ↔
          (∃ m' M' : ℝ, 0 < m' ∧ 0 < M' ∧
            ∀ x : H, m' • ⟪x, x⟫_A ≤ ⟪R x, R x⟫_A ∧ ⟪R x, R x⟫_A ≤ M' • ⟪x, x⟫_A) :=
      (AdjointableMap.surjective_adjoint_tfae R).out 2 3
    obtain ⟨m', M', hm', hM', hinner⟩ := htfae.mp
      ⟨√A₀, √B, Real.sqrt_pos.mpr hA₀, Real.sqrt_pos.mpr hB, hRnorm⟩
    refine ⟨m', M', hm', hM', hBessel.2.1, hBessel.2.2.1, hBessel.2.2.2.1, fun x ↦ ?_⟩
    have hx := hinner x
    rwa [inner_analysisOp] at hx

end NormCriterion

/-! ### Dual Integral Operator Frames and Canonical Dual Theorem -/

section DualFrameDefs

variable {A H Ω : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H]

/-- Two integral operator frames `T, Lam` form a dual pair (`IsDualIntegralOperatorFrame μ T Lam`)
if `∫ ω, ⟪T ω y, Lam ω x⟫_A ∂μ = ⟪y, x⟫_A` for all `x, y : H` (equivalently `R_T^* R_Lam = 1`,
and `∫ ω, (T ω).adjoint (Lam ω x) ∂μ = x` whenever the integrand is Bochner integrable). -/
def IsDualIntegralOperatorFrame (T Lam : Ω → AdjointableEnd A H) : Prop :=
  IsIntegralOperatorFrame μ T ∧ IsIntegralOperatorFrame μ Lam ∧
    ∀ x y : H, ∫ ω, ⟪T ω y, Lam ω x⟫_A ∂μ = ⟪y, x⟫_A

lemma isDualIntegralOperatorFrame_def (T Lam : Ω → AdjointableEnd A H) :
    IsDualIntegralOperatorFrame μ T Lam =
      (IsIntegralOperatorFrame μ T ∧ IsIntegralOperatorFrame μ Lam ∧
        ∀ x y : H, ∫ ω, ⟪T ω y, Lam ω x⟫_A ∂μ = ⟪y, x⟫_A) := rfl

@[simp, grind =] lemma isDualIntegralOperatorFrame_iff {T Lam : Ω → AdjointableEnd A H} :
    IsDualIntegralOperatorFrame μ T Lam ↔
      IsIntegralOperatorFrame μ T ∧ IsIntegralOperatorFrame μ Lam ∧
        ∀ x y : H, ∫ ω, ⟪T ω y, Lam ω x⟫_A ∂μ = ⟪y, x⟫_A := Iff.rfl

end DualFrameDefs

section DualFrames

variable {A H Ω : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H] [CompleteSpace H]

/-- Weak/operator characterization of duality: `R_T^* (R_Lam x) = x` for all `x : H`. -/
theorem IsDualIntegralOperatorFrame.synthesis_analysis_eq_id {T Lam : Ω → AdjointableEnd A H}
    (hdual : IsDualIntegralOperatorFrame μ T Lam) {B₁ B₂ : ℝ}
    (hT : IsIntegralOperatorBesselWithBound μ T B₁)
    (hLam : IsIntegralOperatorBesselWithBound μ Lam B₂) :
    (synthesisOp hT).comp (analysisOp hLam) = 1 := by
  ext x
  refine ext_inner_left A fun y ↦ ?_
  change ⟪y, (analysisOp hT).adjoint (analysisOp hLam x)⟫_A = ⟪y, x⟫_A
  rw [← (analysisOp hT).inner_map_left, analysisOp_apply_coeFn hT, analysisOp_apply_coeFn hLam,
    inner_ofLpCLM]
  have hcon : (fun ω ↦ ⟪(memLp_apply_of_bessel μ T hT.2.1 hT.2.2.2.1 y).toLp
        (fun ω ↦ T ω y) ω,
      (memLp_apply_of_bessel μ Lam hLam.2.1 hLam.2.2.2.1 x).toLp
        (fun ω ↦ Lam ω x) ω⟫_A) =ᵐ[μ] fun ω ↦ ⟪T ω y, Lam ω x⟫_A := by
    filter_upwards [(memLp_apply_of_bessel μ T hT.2.1 hT.2.2.2.1 y).coeFn_toLp,
      (memLp_apply_of_bessel μ Lam hLam.2.1 hLam.2.2.2.1 x).coeFn_toLp] with ω hω₁ hω₂
    rw [hω₁, hω₂]
  rw [integral_congr_ae hcon, hdual.2.2 x y]

/-- Strong Bochner-integral identity `x = ∫ ω, (T ω).adjoint (Lam ω x) ∂μ` for a dual pair
whenever `ω ↦ (T ω).adjoint (Lam ω x)` is Bochner integrable. -/
theorem IsDualIntegralOperatorFrame.eq_integral_of_integrable {T Lam : Ω → AdjointableEnd A H}
    (hdual : IsDualIntegralOperatorFrame μ T Lam) {x : H}
    (hx : Integrable (fun ω ↦ (T ω).adjoint (Lam ω x)) μ) :
    x = ∫ ω, (T ω).adjoint (Lam ω x) ∂μ := by
  refine ext_inner_left A fun y ↦ ?_
  rw [← integral_inner_left hx y, ← hdual.2.2 x y]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  exact (T ω).inner_map_left y (Lam ω x)

/-- Canonical dual integral operator family `{T_ω S_T⁻¹}_{ω ∈ Ω}` associated with an integral
operator frame `T` with frame bounds `A₀, B`. -/
noncomputable def canonicalDualFamily {T : Ω → AdjointableEnd A H} {A₀ B : ℝ}
    (hT : IsIntegralOperatorFrameWithBounds μ T A₀ B) : Ω → AdjointableEnd A H :=
  fun ω ↦ T ω * (↑(frameOp_isUnit hT).unit⁻¹ : AdjointableEnd A H)

lemma canonicalDualFamily_def {T : Ω → AdjointableEnd A H} {A₀ B : ℝ}
    (hT : IsIntegralOperatorFrameWithBounds μ T A₀ B) :
    canonicalDualFamily hT = fun ω ↦ T ω * (↑(frameOp_isUnit hT).unit⁻¹ : AdjointableEnd A H) :=
  rfl

@[simp, grind =] lemma canonicalDualFamily_apply {T : Ω → AdjointableEnd A H} {A₀ B : ℝ}
    (hT : IsIntegralOperatorFrameWithBounds μ T A₀ B) (ω : Ω) :
    canonicalDualFamily hT ω = T ω * (↑(frameOp_isUnit hT).unit⁻¹ : AdjointableEnd A H) :=
  rfl

/-- Quantitative frame bounds for the canonical dual family `{T_ω S_T⁻¹}` on a nontrivial Hilbert
`C*`-module `H`: lower bound `A₀ / ‖S_T‖ ^ 2` and sharp upper bound `B * ‖S_T⁻¹‖ ^ 2`. -/
theorem canonicalDualFamily_isIntegralOperatorFrameWithBounds [hH : Nontrivial H]
    {T : Ω → AdjointableEnd A H} {A₀ B : ℝ}
    (hT : IsIntegralOperatorFrameWithBounds μ T A₀ B) :
    let S := frameOp hT.isIntegralOperatorBesselWithBound
    let Sinv : AdjointableEnd A H := ↑(frameOp_isUnit hT).unit⁻¹
    IsIntegralOperatorFrameWithBounds μ (canonicalDualFamily hT)
      (A₀ / ‖S‖ ^ 2) (B * ‖Sinv‖ ^ 2) := by
  let S := frameOp hT.isIntegralOperatorBesselWithBound
  let hu := frameOp_isUnit hT
  let Sinv : AdjointableEnd A H := ↑hu.unit⁻¹
  have hnt : Nontrivial (AdjointableEnd A H) := ⟨1, 0, fun h ↦ by
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    exact hx (by simpa using congrArg (fun f : AdjointableEnd A H ↦ f x) h)⟩
  have hS_ne : S ≠ 0 := fun h ↦ by
    have h1 := hu.mul_val_inv
    change S * Sinv = 1 at h1
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  have hSinv_ne : Sinv ≠ 0 := hu.unit⁻¹.ne_zero
  have hS_pos : 0 < ‖S‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hS_ne)
  have hSinv_pos : 0 < ‖Sinv‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hSinv_ne)
  have hSinv_sa : IsSelfAdjoint Sinv := by
    have h0 := congrArg star hu.mul_val_inv
    rw [star_mul, star_one, (frameOp_isSelfAdjoint _).star_eq] at h0
    change star Sinv = Sinv
    rw [← mul_one (star Sinv), ← hu.mul_val_inv, ← mul_assoc, h0, one_mul]
  refine ⟨div_pos hT.1 hS_pos, mul_pos hT.2.1 hSinv_pos,
    fun x ↦ hT.2.2.1 (Sinv x), fun y ↦ ?_, fun x ↦ hT.2.2.2.2.1 (Sinv x), fun x ↦ ?_⟩
  · have hadj : (fun ω ↦ (canonicalDualFamily hT ω).adjoint y) =
        fun ω ↦ Sinv ((T ω).adjoint y) := by
      funext ω
      change Sinv.adjoint ((T ω).adjoint y) = Sinv ((T ω).adjoint y)
      rw [← AdjointableMap.toContinuousLinearMap_star, hSinv_sa.star_eq,
        AdjointableMap.toContinuousLinearMap_apply]
    rw [hadj]
    exact Sinv.toContinuousLinearMap.continuous.comp_aestronglyMeasurable (hT.2.2.2.1 y)
  · obtain ⟨hlo, hhi⟩ := hT.2.2.2.2.2 (Sinv x)
    refine ⟨?_, ?_⟩
    · have hx_eq : x = S (Sinv x) := by
        change x = (S * Sinv) x
        rw [hu.mul_val_inv, AdjointableMap.one_apply]
      have hx_le : ⟪x, x⟫_A ≤ ‖S‖ ^ 2 • ⟪Sinv x, Sinv x⟫_A := by
        nth_rw 1 2 [hx_eq]
        exact S.inner_map_self_le (Sinv x)
      have hx_scaled := smul_le_smul_of_nonneg_left hx_le (div_nonneg hT.1.le hS_pos.le)
      rw [smul_smul, div_mul_cancel₀ A₀ hS_pos.ne'] at hx_scaled
      exact hx_scaled.trans hlo
    · exact hhi.trans ((smul_le_smul_of_nonneg_left (Sinv.inner_map_self_le x) hT.2.1.le).trans_eq
        (mul_smul B (‖Sinv‖ ^ 2) ⟪x, x⟫_A).symm)

/-- The canonical dual family `{T_ω S_T⁻¹}` is an integral operator frame and a dual integral
operator frame for `T`. -/
theorem canonicalDualFamily_isDual {T : Ω → AdjointableEnd A H} {A₀ B : ℝ}
    (hT : IsIntegralOperatorFrameWithBounds μ T A₀ B) :
    IsDualIntegralOperatorFrame μ T (canonicalDualFamily hT) := by
  let hu := frameOp_isUnit hT
  let Sinv : AdjointableEnd A H := ↑hu.unit⁻¹
  let Lam : Ω → AdjointableEnd A H := canonicalDualFamily hT
  have hSinv_sa : IsSelfAdjoint Sinv := by
    have h0 := congrArg star hu.mul_val_inv
    rw [star_mul, star_one, (frameOp_isSelfAdjoint _).star_eq] at h0
    change star Sinv = Sinv
    rw [← mul_one (star Sinv), ← hu.mul_val_inv, ← mul_assoc, h0, one_mul]
  have hLam_frame : IsIntegralOperatorFrame μ Lam := by
    by_cases hsub : Subsingleton H
    · refine ⟨1, 1, one_pos, one_pos,
        fun x ↦ hT.2.2.1 (Sinv x),
        fun y ↦ ?_,
        fun x ↦ hT.2.2.2.2.1 (Sinv x), fun x ↦ ?_⟩
      · have hadj : (fun ω ↦ (Lam ω).adjoint y) = fun ω ↦ Sinv ((T ω).adjoint y) := by
          funext ω
          change Sinv.adjoint ((T ω).adjoint y) = Sinv ((T ω).adjoint y)
          rw [← AdjointableMap.toContinuousLinearMap_star, hSinv_sa.star_eq,
            AdjointableMap.toContinuousLinearMap_apply]
        rw [hadj]
        exact Sinv.toContinuousLinearMap.continuous.comp_aestronglyMeasurable (hT.2.2.2.1 y)
      · have hx0 : x = 0 := Subsingleton.elim x 0
        subst hx0
        simp
    · exact ⟨_, _, canonicalDualFamily_isIntegralOperatorFrameWithBounds
        (hH := not_subsingleton_iff_nontrivial.mp hsub) hT⟩
  refine ⟨⟨A₀, B, hT⟩, hLam_frame, fun x y ↦ ?_⟩
  change ∫ ω, ⟪T ω y, T ω (Sinv x)⟫_A ∂μ = ⟪y, x⟫_A
  rw [← frameOp_inner_eq_integral hT.isIntegralOperatorBesselWithBound y (Sinv x)]
  change ⟪y, (frameOp hT.isIntegralOperatorBesselWithBound * Sinv) x⟫_A = ⟪y, x⟫_A
  rw [hu.mul_val_inv, AdjointableMap.one_apply]

/-- Every integral operator frame admits a dual integral operator frame. -/
theorem exists_dual_integralOperatorFrame {T : Ω → AdjointableEnd A H}
    (hT : IsIntegralOperatorFrame μ T) :
    ∃ Lam : Ω → AdjointableEnd A H, IsDualIntegralOperatorFrame μ T Lam :=
  let ⟨_, _, hframe⟩ := hT
  ⟨canonicalDualFamily hframe, canonicalDualFamily_isDual hframe⟩

/-- Counterexample showing the inverse-square upper-bound exponent `-2` on `‖S_T⁻¹‖` fails:
on `A = H = ℂ` and `Bool` with counting measure, the constant frame `T_ω = (1 / 2 : ℂ) • 1` has
frame bounds `1 / 2, 1 / 2`, `S_T⁻¹ = 2 • 1`, `‖S_T⁻¹‖ = 2`, and canonical dual
`Lam_ω = 1`, giving `∫ ⟪Lam_ω 1, Lam_ω 1⟫_ℂ dμ = 2 > 1 / 8 = B * ‖S_T⁻¹‖ ^ (-2 : ℤ)`. -/
theorem erratum_thm_dual_upper_bound :
    let μ : Measure Bool := Measure.count
    let T : Bool → AdjointableEnd ℂ ℂ := fun _ ↦ (1 / 2 : ℂ) • (1 : AdjointableEnd ℂ ℂ)
    ∃ hT : IsIntegralOperatorFrameWithBounds μ T (1 / 2) (1 / 2),
      let Sinv : AdjointableEnd ℂ ℂ := ↑(frameOp_isUnit hT).unit⁻¹
      ∃ x : ℂ, ¬ (∫ ω, ⟪canonicalDualFamily hT ω x, canonicalDualFamily hT ω x⟫_ℂ ∂μ ≤
        ((1 / 2 : ℝ) * ‖Sinv‖ ^ (-2 : ℤ)) • ⟪x, x⟫_ℂ) := by
  let μ : Measure Bool := Measure.count
  let T : Bool → AdjointableEnd ℂ ℂ := fun _ ↦ (1 / 2 : ℂ) • (1 : AdjointableEnd ℂ ℂ)
  have hμ : μ.real Set.univ = 2 := by rw [Measure.real, Measure.count_univ]; simp
  have hhalf : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  have hint : ∀ x : ℂ, ∫ ω : Bool, ⟪T ω x, T ω x⟫_ℂ ∂μ = (1 / 2 : ℝ) • ⟪x, x⟫_ℂ := fun x ↦ by
    have hpt : (fun ω : Bool ↦ ⟪T ω x, T ω x⟫_ℂ) = fun _ ↦ ((1 / 4 : ℝ) • ⟪x, x⟫_ℂ) := by
      funext ω
      simp only [T, AdjointableMap.smul_apply', AdjointableMap.one_apply, smul_eq_mul,
        Complex.real_smul, RCLike.inner_apply, map_mul, hhalf]
      norm_num
      ring
    rw [hpt, integral_const, hμ, smul_smul]
    norm_num
  have hT : IsIntegralOperatorFrameWithBounds μ T (1 / 2) (1 / 2) :=
    ⟨by norm_num, by norm_num, fun _ ↦ aestronglyMeasurable_const,
      fun _ ↦ aestronglyMeasurable_const, fun _ ↦ Integrable.of_finite,
      fun x ↦ ⟨(hint x).symm.le, (hint x).le⟩⟩
  let hu := frameOp_isUnit hT
  let Sinv : AdjointableEnd ℂ ℂ := ↑hu.unit⁻¹
  have hS :
      frameOp hT.isIntegralOperatorBesselWithBound = (1 / 2 : ℂ) • (1 : AdjointableEnd ℂ ℂ) := by
    ext x
    have h1 : frameOp hT.isIntegralOperatorBesselWithBound 1 = (1 / 2 : ℂ) := by
      have h1' :=
        (frameOp_inner_eq_integral hT.isIntegralOperatorBesselWithBound 1 1).trans (hint 1)
      simpa [RCLike.inner_apply, Complex.real_smul] using h1'
    have hx : x = x • (1 : ℂ) := by simp
    change frameOp hT.isIntegralOperatorBesselWithBound x = (1 / 2 : ℂ) * x
    nth_rw 1 [hx]
    rw [map_smul, h1, smul_eq_mul, mul_comm]
  have hSinv : Sinv = (2 : ℂ) • (1 : AdjointableEnd ℂ ℂ) := by
    have hmul' : frameOp hT.isIntegralOperatorBesselWithBound * Sinv = 1 := hu.mul_val_inv
    have h3 : (2 : ℂ) • (1 : AdjointableEnd ℂ ℂ) *
        frameOp hT.isIntegralOperatorBesselWithBound = 1 := by
      ext x
      rw [AdjointableMap.mul_apply, hS]
      simp [smul_eq_mul]
    calc Sinv = ((2 : ℂ) • (1 : AdjointableEnd ℂ ℂ) *
            frameOp hT.isIntegralOperatorBesselWithBound) * Sinv := by rw [h3, one_mul]
      _ = (2 : ℂ) • (1 : AdjointableEnd ℂ ℂ) *
            (frameOp hT.isIntegralOperatorBesselWithBound * Sinv) := mul_assoc _ _ _
      _ = (2 : ℂ) • (1 : AdjointableEnd ℂ ℂ) := by rw [hmul', mul_one]
  refine ⟨hT, 1, fun hle ↦ ?_⟩
  have hSinv_norm : ‖Sinv‖ = 2 := by
    rw [hSinv]
    change ‖((2 : ℂ) • (1 : AdjointableEnd ℂ ℂ)).toContinuousLinearMap‖ = 2
    rw [AdjointableMap.toContinuousLinearMap_smul, AdjointableMap.toContinuousLinearMap_one,
      norm_smul, norm_one]
    norm_num
  have hlhs : ∫ ω : Bool, ⟪canonicalDualFamily hT ω 1, canonicalDualFamily hT ω 1⟫_ℂ ∂μ = 2 := by
    have hcon : (fun ω : Bool ↦ ⟪canonicalDualFamily hT ω 1, canonicalDualFamily hT ω 1⟫_ℂ) =
        fun _ ↦ 1 := by
      funext ω
      change ⟪T ω (Sinv 1), T ω (Sinv 1)⟫_ℂ = 1
      rw [hSinv]
      simp [T]
    rw [hcon, integral_const, hμ]
    simp [Complex.real_smul]
  rw [hlhs, hSinv_norm] at hle
  simp only [_root_.inner_self_eq_norm_sq_to_K, norm_one, Complex.real_smul,
    Complex.le_def] at hle
  norm_num at hle

end DualFrames

/-! ### Independent Families and Invertibility of `R_T` (Definition `d3`, Theorem `t3`) -/

section Independence

variable {A H Ω : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H] [CompleteSpace H]

/-- An integral operator Bessel family `T` with witness `hT` is independent if the synthesis
operator `R_T^* = (analysisOp hT).adjoint` is injective on `L2CStarModule A H μ` (agreeing with
`∫ ω, (T ω).adjoint (g ω) ∂μ = 0 → g = 0` on the dense Bochner-integrable adjoint domain). -/
def IsIndependent {T : Ω → AdjointableEnd A H} {B : ℝ}
    (hT : IsIntegralOperatorBesselWithBound μ T B) : Prop :=
  Function.Injective (analysisOp hT).adjoint

lemma isIndependent_def {T : Ω → AdjointableEnd A H} {B : ℝ}
    (hT : IsIntegralOperatorBesselWithBound μ T B) :
    IsIndependent hT = Function.Injective (analysisOp hT).adjoint := rfl

@[simp, grind =] lemma isIndependent_iff {T : Ω → AdjointableEnd A H} {B : ℝ}
    {hT : IsIntegralOperatorBesselWithBound μ T B} :
    IsIndependent hT ↔ Function.Injective (analysisOp hT).adjoint := Iff.rfl

/-- Independence means `ker(R_T^*) = {0}` on `L2CStarModule A H μ`. -/
theorem isIndependent_iff_ker_eq_zero {T : Ω → AdjointableEnd A H} {B : ℝ}
    (hT : IsIntegralOperatorBesselWithBound μ T B) :
    IsIndependent hT ↔ ∀ z : L2CStarModule A H μ, (analysisOp hT).adjoint z = 0 → z = 0 :=
  injective_iff_map_eq_zero _

/-- On the Bochner-integrable adjoint domain, independence implies `g =ᵐ[μ] 0` whenever
`∫ ω, (T ω).adjoint (g ω) ∂μ = 0`. -/
theorem IsIndependent.ae_eq_zero_of_integral_eq_zero {T : Ω → AdjointableEnd A H} {B : ℝ}
    {hT : IsIntegralOperatorBesselWithBound μ T B} (hind : IsIndependent hT)
    {g : Lp H 2 μ} (hg : Integrable (fun ω ↦ (T ω).adjoint (g ω)) μ)
    (h0 : ∫ ω, (T ω).adjoint (g ω) ∂μ = 0) :
    (g : Ω → H) =ᵐ[μ] 0 := by
  have hadj : (analysisOp hT).adjoint (ofLpCLM A H μ g) = 0 := by
    change synthesisOp hT (ofLpCLM A H μ g) = 0
    rw [synthesisOp_ofLpCLM_eq_integral hT hg, h0]
  have hofLp : ofLpCLM A H μ g = 0 := (isIndependent_iff_ker_eq_zero hT).mp hind _ hadj
  have hg0 : g = 0 := ofLpCLM_injective A H μ (hofLp.trans (map_zero _).symm)
  rw [hg0]
  exact Lp.coeFn_zero H 2 μ

/-- An integral operator Bessel family `T` is an integral operator frame if and only if
`analysisOp hT` is bounded below. -/
theorem isIntegralOperatorFrame_iff_boundedBelow {T : Ω → AdjointableEnd A H} {B : ℝ}
    (hT : IsIntegralOperatorBesselWithBound μ T B) :
    IsIntegralOperatorFrame μ T ↔
      ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ≤ ‖analysisOp hT x‖ := by
  rw [isIntegralOperatorFrame_iff_norm_bounds ⟨B, hT⟩]
  constructor
  · rintro ⟨A₀, _, hA₀, _, hnorm⟩
    refine ⟨√A₀, Real.sqrt_pos.mpr hA₀, fun x ↦ ?_⟩
    have hsq : ‖analysisOp hT x‖ ^ 2 = ‖∫ ω, ⟪T ω x, T ω x⟫_A ∂μ‖ := by
      rw [CStarModule.norm_sq_eq A, inner_analysisOp]
    refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp ?_
    rw [mul_pow, Real.sq_sqrt hA₀.le, hsq]
    exact (hnorm x).1
  · rintro ⟨c, hc, hbound⟩
    refine ⟨c ^ 2, max B 1, sq_pos_of_pos hc, by positivity, fun x ↦ ?_⟩
    have hsq : ‖analysisOp hT x‖ ^ 2 = ‖∫ ω, ⟪T ω x, T ω x⟫_A ∂μ‖ := by
      rw [CStarModule.norm_sq_eq A, inner_analysisOp]
    refine ⟨?_, ?_⟩
    · rw [← hsq, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hbound x) 2
    · have hnn : 0 ≤ ∫ ω, ⟪T ω x, T ω x⟫_A ∂μ :=
        CStarAlgebra.integral_nonneg fun _ ↦ inner_self_nonneg
      have hnorm := CStarAlgebra.norm_le_norm_of_le_of_nonneg (hT.2.2.2.2 x) hnn
      rw [norm_smul, Real.norm_of_nonneg hT.1.le, ← CStarModule.norm_sq_eq A] at hnorm
      exact hnorm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

private lemma isClosed_range_of_boundedBelow {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (R : E →L[ℂ] F) {c : ℝ} (hc : 0 < c) (hbound : ∀ x : E, c * ‖x‖ ≤ ‖R x‖) :
    IsClosed (Set.range R) := by
  have hseq : IsSeqClosed (Set.range R) := by
    intro u y hu hy
    choose x hx using hu
    have hca : CauchySeq x := by
      have hcu := hy.cauchySeq
      rw [Metric.cauchySeq_iff] at hcu ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hcu (c * ε) (mul_pos hc hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hdiff := hbound (x m - x n)
      rw [map_sub, hx m, hx n] at hdiff
      have hdist : dist (u m) (u n) < c * ε := hN m hm n hn
      rw [dist_eq_norm] at hdist ⊢
      exact lt_of_mul_lt_mul_left (hdiff.trans_lt hdist) hc.le
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hca
    have hRx : Tendsto u atTop (𝓝 (R x₀)) := by
      have hlim := (R.continuous.tendsto x₀).comp hx₀
      simpa [Function.comp_def, hx] using hlim
    exact ⟨x₀, (tendsto_nhds_unique hy hRx).symm⟩
  exact hseq.isClosed

/-- An integral operator Bessel family `T` is an independent integral operator frame if and only if
`analysisOp hT` is bijective. -/
theorem isIntegralOperatorFrame_and_isIndependent_iff_bijective {T : Ω → AdjointableEnd A H}
    {B : ℝ} (hT : IsIntegralOperatorBesselWithBound μ T B) :
    (IsIntegralOperatorFrame μ T ∧ IsIndependent hT) ↔
      Function.Bijective (analysisOp hT) := by
  let R := analysisOp hT
  constructor
  · rintro ⟨hframe, hind⟩
    obtain ⟨c, hc, hbound⟩ := (isIntegralOperatorFrame_iff_boundedBelow hT).mp hframe
    have hinj : Function.Injective R := fun x₁ x₂ h ↦ by
      have h0 : R (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
      have hle := hbound (x₁ - x₂)
      rw [h0, norm_zero] at hle
      have hnorm0 : ‖x₁ - x₂‖ = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hle hc) (norm_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    have hclosed : IsClosed (Set.range R) :=
      isClosed_range_of_boundedBelow R.toContinuousLinearMap hc hbound
    obtain ⟨P, hPidem, hPsa, hPrange⟩ :=
      R.exists_isStarProjection_range_eq_of_isClosed_range hclosed
    have hsurj : Function.Surjective R := fun z ↦ by
      have hadj0 : R.adjoint ((1 - P) z) = 0 := by
        refine ext_inner_left A fun x ↦ ?_
        rw [← R.inner_map_left, CStarModule.inner_zero_right]
        have h1Psa : ((1 : AdjointableEnd A (L2CStarModule A H μ)) - P).adjoint =
            ((1 : AdjointableEnd A (L2CStarModule A H μ)) - P).toContinuousLinearMap := by
          rw [← AdjointableMap.toContinuousLinearMap_star,
            star_sub, star_one, hPsa]
        change ⟪R x, ((1 : AdjointableEnd A (L2CStarModule A H μ)) - P) z⟫_A = 0
        rw [((1 : AdjointableEnd A (L2CStarModule A H μ)) - P).inner_map_right, h1Psa]
        have hRx_mem : R x ∈ Set.range P := hPrange ▸ ⟨x, rfl⟩
        obtain ⟨w, hw⟩ := hRx_mem
        have hfix : P (R x) = R x := by
          rw [← hw]
          change (P * P) w = P w
          rw [hPidem]
        simp [hfix]
      have h1Pz0 : (1 - P) z = 0 := (isIndependent_iff_ker_eq_zero hT).mp hind _ hadj0
      have hPz : P z = z := (sub_eq_zero.mp h1Pz0).symm
      have hz_mem : z ∈ Set.range P := ⟨z, hPz⟩
      rwa [hPrange] at hz_mem
    exact ⟨hinj, hsurj⟩
  · rintro ⟨hinj, hsurj⟩
    have hframe : IsIntegralOperatorFrame μ T := by
      rw [isIntegralOperatorFrame_iff_boundedBelow hT]
      obtain ⟨C, hC, hpre⟩ := R.toContinuousLinearMap.exists_preimage_norm_le hsurj
      refine ⟨C⁻¹, inv_pos.mpr hC, fun x ↦ ?_⟩
      obtain ⟨x', hx', hx'_le⟩ := hpre (R x)
      have hx_eq : x' = x := hinj hx'
      rw [hx_eq] at hx'_le
      rwa [inv_mul_le_iff₀ hC]
    have hind : IsIndependent hT := by
      rw [isIndependent_iff_ker_eq_zero]
      intro z hz
      refine eq_zero_of_forall_inner_left A fun w ↦ ?_
      obtain ⟨x, rfl⟩ := hsurj w
      rw [R.inner_map_left, hz, CStarModule.inner_zero_right]
    exact ⟨hframe, hind⟩

/-- When `analysisOp hT` is bijective (equivalently `T` is an independent integral operator frame),
it admits a two-sided adjointable inverse `S : AdjointableMap A (L2CStarModule A H μ) H`. -/
theorem exists_adjointable_inverse_of_bijective {T : Ω → AdjointableEnd A H} {B : ℝ}
    (hT : IsIntegralOperatorBesselWithBound μ T B) (hbij : Function.Bijective (analysisOp hT)) :
    ∃ S : AdjointableMap A (L2CStarModule A H μ) H,
      S.comp (analysisOp hT) = AdjointableMap.id ∧
        (analysisOp hT).comp S = AdjointableMap.id := by
  let R := analysisOp hT
  have hframe := ((isIntegralOperatorFrame_and_isIndependent_iff_bijective hT).mpr hbij).1
  obtain ⟨c, hc, hbound⟩ := (isIntegralOperatorFrame_iff_boundedBelow hT).mp hframe
  have hu := R.isUnit_symm_comp_self_of_boundedBelow hc hbound
  let S : AdjointableMap A (L2CStarModule A H μ) H :=
    (↑hu.unit⁻¹ : AdjointableEnd A H).comp R.symm
  refine ⟨S, ?_, ?_⟩
  · refine AdjointableMap.ext fun x ↦ ?_
    change ((↑hu.unit⁻¹ : AdjointableEnd A H) * (R.symm.comp R)) x = x
    rw [hu.val_inv_mul, AdjointableMap.one_apply]
  · refine AdjointableMap.ext fun z ↦ ?_
    obtain ⟨x, rfl⟩ := hbij.2 z
    rw [AdjointableMap.comp_apply, AdjointableMap.id_apply]
    change R (((↑hu.unit⁻¹ : AdjointableEnd A H) * (R.symm.comp R)) x) = R x
    rw [hu.val_inv_mul, AdjointableMap.one_apply]

/-- An integral operator Bessel family `T` is an independent integral operator frame if and only
if `analysisOp hT` admits a two-sided adjointable inverse
`S : AdjointableMap A (L2CStarModule A H μ) H`. -/
theorem isIntegralOperatorFrame_and_isIndependent_iff_exists_adjointable_inverse
    {T : Ω → AdjointableEnd A H} {B : ℝ} (hT : IsIntegralOperatorBesselWithBound μ T B) :
    (IsIntegralOperatorFrame μ T ∧ IsIndependent hT) ↔
      ∃ S : AdjointableMap A (L2CStarModule A H μ) H,
        S.comp (analysisOp hT) = AdjointableMap.id ∧
          (analysisOp hT).comp S = AdjointableMap.id := by
  rw [isIntegralOperatorFrame_and_isIndependent_iff_bijective hT]
  refine ⟨exists_adjointable_inverse_of_bijective hT, ?_⟩
  rintro ⟨S, hleft, hright⟩
  refine ⟨Function.LeftInverse.injective (g := S) fun x ↦ ?_,
    Function.RightInverse.surjective (g := S) fun z ↦ ?_⟩
  · simpa [AdjointableMap.comp_apply, AdjointableMap.id_apply] using
      congrArg (fun f : AdjointableMap A H H ↦ f x) hleft
  · simpa [AdjointableMap.comp_apply, AdjointableMap.id_apply] using
      congrArg (fun f : AdjointableMap A (L2CStarModule A H μ) (L2CStarModule A H μ) ↦ f z) hright

end Independence

end Papers.arxiv_2301_07217
