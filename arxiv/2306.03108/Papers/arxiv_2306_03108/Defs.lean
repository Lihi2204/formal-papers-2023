module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Rossafi, Fakhr-dine Nhari, Abdeslam
   Touri, "Continuous generalized atomic subspaces for operators in Hilbert spaces",
   arXiv:2306.03108, https://arxiv.org/abs/2306.03108v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03108.Preliminaries

/-!
# Continuous $g$-Fusion and $K$-$g$-Fusion Frames and Operators

This module formalizes Definitions 1–3 and Theorem 4 of Mohamed Rossafi, Fakhr-dine Nhari, and
Abdeslam Touri, *"Continuous generalized atomic subspaces for operators in Hilbert spaces"*
(`arXiv:2306.03108v2`) under standard Lean axioms.

## Main declarations

- Continuous $g$-fusion and $K$-$g$-fusion predicates (`Papers.arxiv_2306_03108`):
  `IsMeasurableGFusionFamily`, `IsContinuousGFusionBesselWithBound`, `IsContinuousGFusionBessel`,
  `IsContinuousGFusionFrameWithBounds`, `IsContinuousGFusionFrame`,
  `IsTightContinuousGFusionFrameWithBound`, `IsTightContinuousGFusionFrame`,
  `IsParsevalContinuousGFusionFrame`, `IsContinuousKGFusionFrameWithBounds`,
  `IsContinuousKGFusionFrame`, `IsTightContinuousKGFusionFrameWithBound`,
  `IsTightContinuousKGFusionFrame`, `IsParsevalContinuousKGFusionFrame`.
- Analysis, synthesis, and frame operators (`Papers.arxiv_2306_03108`):
  `gFusionAnalysisCLM`, `gFusionSynthesisCLM`, `gFusionFrameCLM`,
  `isContinuousGFusionFrame_iff_isUnit_gFusionFrameCLM`,
  `isContinuousKGFusionFrame_iff_exists_smul_comp_adjoint_le`.

## Source correspondence

From `RMOH.tex` (Section 1, lines 176–231):

- Definition 1 (lines 176–192): `IsMeasurableGFusionFamily`,
  `IsContinuousGFusionBesselWithBound`, `IsContinuousGFusionBessel`,
  `IsContinuousGFusionFrameWithBounds`, `IsContinuousGFusionFrame`,
  `IsTightContinuousGFusionFrameWithBound`, `IsTightContinuousGFusionFrame`,
  `IsParsevalContinuousGFusionFrame`.
- Definition 2 & synthesis/analysis equations (lines 194–220):
  `IsContinuousKGFusionFrameWithBounds`, `IsContinuousKGFusionFrame`,
  `IsTightContinuousKGFusionFrameWithBound`, `IsTightContinuousKGFusionFrame`,
  `IsParsevalContinuousKGFusionFrame`, `gFusionAnalysisCLM`, `gFusionSynthesisCLM`,
  `inner_gFusionSynthesisCLM_mk_left`.
- Definition 3 (lines 221–227): `gFusionFrameCLM`, `inner_gFusionFrameCLM_eq_integral`.
- Theorem 4 (lines 228–230):
  `isContinuousKGFusionFrame_iff_exists_smul_comp_adjoint_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2306_03108

/-! ### Section 1E: Continuous $g$-fusion and $K$-$g$-fusion Bessel and frame predicates -/

section GFusionPredicates

variable {𝕜 U Θ : Type*} [RCLike 𝕜] [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
  [CompleteSpace U] [MeasurableSpace Θ] {U_w : Θ → Type*} [∀ w, NormedAddCommGroup (U_w w)]
  [∀ w, InnerProductSpace 𝕜 (U_w w)]
  {e : ℕ → ∀ w : Θ, U_w w} {μ : Measure Θ} {F : Θ → ClosedSubmodule 𝕜 U}
  {χ : ∀ w : Θ, U →L[𝕜] U_w w} {v : Θ → ℝ}

/-- A triple `(F, χ, v)` is an **`(e, μ)`-measurable $g$-fusion family** if every projection map
`w ↦ π_{F(w)} f` is `μ`-a.e. strongly measurable and `weightedProjFamily F χ v` is `(e, μ)`-weakly
measurable (`IsMeasurableGFamily`). -/
@[expose] def IsMeasurableGFusionFamily (e : ℕ → ∀ w : Θ, U_w w) (μ : Measure Θ)
    (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) : Prop :=
  (∀ f : U, AEStronglyMeasurable (fun w ↦ (F w : Submodule 𝕜 U).starProjection f) μ) ∧
    InnerProductSpace.IsMeasurableGFamily e μ (weightedProjFamily F χ v)

theorem isMeasurableGFusionFamily_def (e : ℕ → ∀ w : Θ, U_w w) (μ : Measure Θ)
    (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) :
    IsMeasurableGFusionFamily e μ F χ v =
      ((∀ f : U, AEStronglyMeasurable (fun w ↦ (F w : Submodule 𝕜 U).starProjection f) μ) ∧
        InnerProductSpace.IsMeasurableGFamily e μ (weightedProjFamily F χ v)) := by
  rfl

@[grind =]
theorem isMeasurableGFusionFamily_iff :
    IsMeasurableGFusionFamily e μ F χ v ↔
      (∀ f : U, AEStronglyMeasurable (fun w ↦ (F w : Submodule 𝕜 U).starProjection f) μ) ∧
        InnerProductSpace.IsMeasurableGFamily e μ (weightedProjFamily F χ v) := Iff.rfl

/-- Adding two measurable $g$-fusion operator families sharing `(F, v)` preserves measurability. -/
theorem IsMeasurableGFusionFamily.add_op {ξ : ∀ w : Θ, U →L[𝕜] U_w w}
    (hχ : IsMeasurableGFusionFamily e μ F χ v) (hξ : IsMeasurableGFusionFamily e μ F ξ v) :
    IsMeasurableGFusionFamily e μ F (fun w ↦ χ w + ξ w) v := by
  refine ⟨hχ.1, ?_⟩
  have heq : weightedProjFamily F (fun w ↦ χ w + ξ w) v =
      fun w ↦ weightedProjFamily F χ v w + weightedProjFamily F ξ v w := by
    ext w f; simp only [weightedProjFamily_apply, add_apply, smul_add]
  rw [heq]; exact hχ.2.add hξ.2

/-- Pushing a measurable $g$-fusion family forward along an invertible operator `T : U →L[𝕜] U`
preserves `IsMeasurableGFusionFamily`. -/
theorem IsMeasurableGFusionFamily.closureMap_of_isUnit {T : U →L[𝕜] U} (hT : IsUnit T)
    (h : IsMeasurableGFusionFamily e μ F χ v) :
    IsMeasurableGFusionFamily e μ (fun w ↦ closureMapClosedSubmodule T (F w))
      (fun w ↦ (χ w) ∘L (F w : Submodule 𝕜 U).starProjection ∘L T.adjoint) v := by
  refine ⟨aestronglyMeasurable_starProjection_closureMap_of_isUnit hT h.1, ?_⟩
  rw [weightedProjFamily_closureMap_comp_adjoint]; exact h.2.comp_right T.adjoint

/-- `(F, χ, v)` is a **continuous $g$-fusion Bessel family with bound `B`** if it is `(e, μ)`-
measurable and `weightedProjFamily F χ v` is a continuous `B`-$g$-Bessel family. -/
@[expose] def IsContinuousGFusionBesselWithBound (e : ℕ → ∀ w : Θ, U_w w) (μ : Measure Θ)
    (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) (B : ℝ) : Prop :=
  IsMeasurableGFusionFamily e μ F χ v ∧
    InnerProductSpace.IsContinuousGBesselWithBound μ (weightedProjFamily F χ v) B

theorem isContinuousGFusionBesselWithBound_def (e : ℕ → ∀ w : Θ, U_w w) (μ : Measure Θ)
    (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) (B : ℝ) :
    IsContinuousGFusionBesselWithBound e μ F χ v B =
      (IsMeasurableGFusionFamily e μ F χ v ∧
        InnerProductSpace.IsContinuousGBesselWithBound μ (weightedProjFamily F χ v) B) := by
  rfl

@[grind =]
theorem isContinuousGFusionBesselWithBound_iff {B : ℝ} :
    IsContinuousGFusionBesselWithBound e μ F χ v B ↔
      IsMeasurableGFusionFamily e μ F χ v ∧
        InnerProductSpace.IsContinuousGBesselWithBound μ (weightedProjFamily F χ v) B := Iff.rfl

/-- Explicit integral characterization of `IsContinuousGFusionBesselWithBound`. -/
theorem isContinuousGFusionBesselWithBound_iff_integral {B : ℝ} :
    IsContinuousGFusionBesselWithBound e μ F χ v B ↔
      IsMeasurableGFusionFamily e μ F χ v ∧ 0 ≤ B ∧
        ∀ f : U,
          Integrable (fun w ↦ (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2) μ ∧
          (∫ w, (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2 ∂μ) ≤
            B * ‖f‖ ^ 2 := by
  simp only [isContinuousGFusionBesselWithBound_iff,
    InnerProductSpace.isContinuousGBesselWithBound_iff, norm_weightedProjFamily_apply_sq]

theorem IsContinuousGFusionBesselWithBound.nonneg {B : ℝ}
    (h : IsContinuousGFusionBesselWithBound e μ F χ v B) : 0 ≤ B := h.2.nonneg

theorem IsContinuousGFusionBesselWithBound.integrable {B : ℝ}
    (h : IsContinuousGFusionBesselWithBound e μ F χ v B) (f : U) :
    Integrable (fun w ↦ (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2) μ := by
  simpa only [norm_weightedProjFamily_apply_sq] using h.2.integrable f

theorem IsContinuousGFusionBesselWithBound.integral_le {B : ℝ}
    (h : IsContinuousGFusionBesselWithBound e μ F χ v B) (f : U) :
    (∫ w, (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2 ∂μ) ≤ B * ‖f‖ ^ 2 := by
  simpa only [norm_weightedProjFamily_apply_sq] using h.2.integral_le f

theorem IsContinuousGFusionBesselWithBound.mono {B B' : ℝ}
    (h : IsContinuousGFusionBesselWithBound e μ F χ v B) (hBB' : B ≤ B') :
    IsContinuousGFusionBesselWithBound e μ F χ v B' := ⟨h.1, h.2.mono hBB'⟩

/-- `(F, χ, v)` is a **continuous $g$-fusion Bessel family** if it admits some bound `B ≥ 0`. -/
@[expose] def IsContinuousGFusionBessel (e : ℕ → ∀ w : Θ, U_w w) (μ : Measure Θ)
    (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) : Prop :=
  ∃ B, IsContinuousGFusionBesselWithBound e μ F χ v B

theorem isContinuousGFusionBessel_def (e : ℕ → ∀ w : Θ, U_w w) (μ : Measure Θ)
    (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) :
    IsContinuousGFusionBessel e μ F χ v =
      ∃ B, IsContinuousGFusionBesselWithBound e μ F χ v B := by
  rfl

@[simp, grind =]
theorem isContinuousGFusionBessel_iff :
    IsContinuousGFusionBessel e μ F χ v ↔
      ∃ B, IsContinuousGFusionBesselWithBound e μ F χ v B := Iff.rfl

theorem IsContinuousGFusionBesselWithBound.isContinuousGFusionBessel {B : ℝ}
    (h : IsContinuousGFusionBesselWithBound e μ F χ v B) :
    IsContinuousGFusionBessel e μ F χ v := ⟨B, h⟩

theorem IsContinuousGFusionBessel.isMeasurableGFusionFamily
    (h : IsContinuousGFusionBessel e μ F χ v) :
    IsMeasurableGFusionFamily e μ F χ v := let ⟨_, hB⟩ := h; hB.1

theorem IsContinuousGFusionBessel.isContinuousGBessel
    (h : IsContinuousGFusionBessel e μ F χ v) :
    InnerProductSpace.IsContinuousGBessel μ (weightedProjFamily F χ v) :=
  let ⟨B, hB⟩ := h; ⟨B, hB.2⟩

theorem IsContinuousGFusionBessel.integrable
    (h : IsContinuousGFusionBessel e μ F χ v) (f : U) :
    Integrable (fun w ↦ (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2) μ :=
  let ⟨_, hB⟩ := h; hB.integrable f

/-- `(F, χ, v)` is a **continuous $g$-fusion frame with bounds `(A, B)`** if it is `(e, μ)`-
measurable, `0 < A ≤ B`, and
`A * ‖f‖ ^ 2 ≤ ∫ w, (v w) ^ 2 * ‖χ w (π_{F(w)} f)‖ ^ 2 ∂μ ≤ B * ‖f‖ ^ 2` for every `f : U`. -/
@[expose] def IsContinuousGFusionFrameWithBounds (e : ℕ → ∀ w : Θ, U_w w) (μ : Measure Θ)
    (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) (A B : ℝ) : Prop :=
  IsMeasurableGFusionFamily e μ F χ v ∧
    InnerProductSpace.IsContinuousGFrameWithBounds μ (weightedProjFamily F χ v) A B

theorem isContinuousGFusionFrameWithBounds_def (e : ℕ → ∀ w : Θ, U_w w) (μ : Measure Θ)
    (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) (A B : ℝ) :
    IsContinuousGFusionFrameWithBounds e μ F χ v A B =
      (IsMeasurableGFusionFamily e μ F χ v ∧
        InnerProductSpace.IsContinuousGFrameWithBounds μ (weightedProjFamily F χ v) A B) := by
  rfl

@[grind =]
theorem isContinuousGFusionFrameWithBounds_iff {A B : ℝ} :
    IsContinuousGFusionFrameWithBounds e μ F χ v A B ↔
      IsMeasurableGFusionFamily e μ F χ v ∧
        InnerProductSpace.IsContinuousGFrameWithBounds μ (weightedProjFamily F χ v) A B := Iff.rfl

/-- Explicit integral characterization of `IsContinuousGFusionFrameWithBounds`. -/
theorem isContinuousGFusionFrameWithBounds_iff_integral {A B : ℝ} :
    IsContinuousGFusionFrameWithBounds e μ F χ v A B ↔
      IsMeasurableGFusionFamily e μ F χ v ∧ 0 < A ∧ A ≤ B ∧
        ∀ f : U,
          Integrable (fun w ↦ (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2) μ ∧
          A * ‖f‖ ^ 2 ≤
            (∫ w, (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2 ∂μ) ∧
          (∫ w, (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2 ∂μ) ≤
            B * ‖f‖ ^ 2 := by
  simp only [isContinuousGFusionFrameWithBounds_iff,
    InnerProductSpace.isContinuousGFrameWithBounds_iff, norm_weightedProjFamily_apply_sq]

theorem IsContinuousGFusionFrameWithBounds.lower_pos {A B : ℝ}
    (h : IsContinuousGFusionFrameWithBounds e μ F χ v A B) : 0 < A := h.2.lower_pos

theorem IsContinuousGFusionFrameWithBounds.le {A B : ℝ}
    (h : IsContinuousGFusionFrameWithBounds e μ F χ v A B) : A ≤ B := h.2.le

theorem IsContinuousGFusionFrameWithBounds.upper_pos {A B : ℝ}
    (h : IsContinuousGFusionFrameWithBounds e μ F χ v A B) : 0 < B := h.2.upper_pos

theorem IsContinuousGFusionFrameWithBounds.integrable {A B : ℝ}
    (h : IsContinuousGFusionFrameWithBounds e μ F χ v A B) (f : U) :
    Integrable (fun w ↦ (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2) μ := by
  simpa only [norm_weightedProjFamily_apply_sq] using h.2.integrable f

theorem IsContinuousGFusionFrameWithBounds.lower_le {A B : ℝ}
    (h : IsContinuousGFusionFrameWithBounds e μ F χ v A B) (f : U) :
    A * ‖f‖ ^ 2 ≤ ∫ w, (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2 ∂μ := by
  simpa only [norm_weightedProjFamily_apply_sq] using h.2.lower_le f

theorem IsContinuousGFusionFrameWithBounds.le_upper {A B : ℝ}
    (h : IsContinuousGFusionFrameWithBounds e μ F χ v A B) (f : U) :
    (∫ w, (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2 ∂μ) ≤ B * ‖f‖ ^ 2 := by
  simpa only [norm_weightedProjFamily_apply_sq] using h.2.le_upper f

theorem IsContinuousGFusionFrameWithBounds.isContinuousGFusionBesselWithBound {A B : ℝ}
    (h : IsContinuousGFusionFrameWithBounds e μ F χ v A B) :
    IsContinuousGFusionBesselWithBound e μ F χ v B := ⟨h.1, h.2.isContinuousGBesselWithBound⟩

theorem IsContinuousGFusionFrameWithBounds.mono {A B A' B' : ℝ}
    (h : IsContinuousGFusionFrameWithBounds e μ F χ v A B) (hA' : 0 < A') (hAA' : A' ≤ A)
    (hBB' : B ≤ B') :
    IsContinuousGFusionFrameWithBounds e μ F χ v A' B' := ⟨h.1, h.2.mono hA' hAA' hBB'⟩

/-- `(F, χ, v)` is a **continuous $g$-fusion frame** if it admits frame bounds `0 < A ≤ B`. -/
@[expose] def IsContinuousGFusionFrame (e : ℕ → ∀ w : Θ, U_w w) (μ : Measure Θ)
    (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) : Prop :=
  ∃ A B, IsContinuousGFusionFrameWithBounds e μ F χ v A B

theorem isContinuousGFusionFrame_def (e : ℕ → ∀ w : Θ, U_w w) (μ : Measure Θ)
    (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) :
    IsContinuousGFusionFrame e μ F χ v =
      ∃ A B, IsContinuousGFusionFrameWithBounds e μ F χ v A B := by
  rfl

@[simp, grind =]
theorem isContinuousGFusionFrame_iff :
    IsContinuousGFusionFrame e μ F χ v ↔
      ∃ A B, IsContinuousGFusionFrameWithBounds e μ F χ v A B := Iff.rfl

theorem IsContinuousGFusionFrameWithBounds.isContinuousGFusionFrame {A B : ℝ}
    (h : IsContinuousGFusionFrameWithBounds e μ F χ v A B) :
    IsContinuousGFusionFrame e μ F χ v := ⟨A, B, h⟩

theorem IsContinuousGFusionFrame.isMeasurableGFusionFamily
    (h : IsContinuousGFusionFrame e μ F χ v) :
    IsMeasurableGFusionFamily e μ F χ v := let ⟨_, _, hab⟩ := h; hab.1

theorem IsContinuousGFusionFrame.isContinuousGFrame
    (h : IsContinuousGFusionFrame e μ F χ v) :
    InnerProductSpace.IsContinuousGFrame μ (weightedProjFamily F χ v) :=
  let ⟨A, B, hab⟩ := h; ⟨A, B, hab.2⟩

theorem IsContinuousGFusionFrame.isContinuousGFusionBessel
    (h : IsContinuousGFusionFrame e μ F χ v) :
    IsContinuousGFusionBessel e μ F χ v :=
  let ⟨_, _, hab⟩ := h; hab.isContinuousGFusionBesselWithBound.isContinuousGFusionBessel

/-- An `A`-tight continuous $g$-fusion frame is a continuous $g$-fusion frame with bounds
`(A, A)`. -/
def IsTightContinuousGFusionFrameWithBound (e : ℕ → ∀ w : Θ, U_w w) (μ : Measure Θ)
    (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) (A : ℝ) : Prop :=
  IsContinuousGFusionFrameWithBounds e μ F χ v A A

theorem isTightContinuousGFusionFrameWithBound_def (e : ℕ → ∀ w : Θ, U_w w) (μ : Measure Θ)
    (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) (A : ℝ) :
    IsTightContinuousGFusionFrameWithBound e μ F χ v A =
      IsContinuousGFusionFrameWithBounds e μ F χ v A A := by
  rfl

@[simp, grind =]
theorem isTightContinuousGFusionFrameWithBound_iff {A : ℝ} :
    IsTightContinuousGFusionFrameWithBound e μ F χ v A ↔
      IsContinuousGFusionFrameWithBounds e μ F χ v A A := Iff.rfl

theorem IsTightContinuousGFusionFrameWithBound.integral_eq {A : ℝ}
    (h : IsTightContinuousGFusionFrameWithBound e μ F χ v A) (f : U) :
    (∫ w, (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2 ∂μ) = A * ‖f‖ ^ 2 :=
  le_antisymm (h.le_upper f) (h.lower_le f)

/-- `(F, χ, v)` is a **tight continuous $g$-fusion frame** if it is `A`-tight for some `A > 0`. -/
def IsTightContinuousGFusionFrame (e : ℕ → ∀ w : Θ, U_w w) (μ : Measure Θ)
    (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) : Prop :=
  ∃ A, IsTightContinuousGFusionFrameWithBound e μ F χ v A

theorem isTightContinuousGFusionFrame_def (e : ℕ → ∀ w : Θ, U_w w) (μ : Measure Θ)
    (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) :
    IsTightContinuousGFusionFrame e μ F χ v =
      ∃ A, IsTightContinuousGFusionFrameWithBound e μ F χ v A := by
  rfl

@[simp, grind =]
theorem isTightContinuousGFusionFrame_iff :
    IsTightContinuousGFusionFrame e μ F χ v ↔
      ∃ A, IsTightContinuousGFusionFrameWithBound e μ F χ v A := Iff.rfl

theorem IsTightContinuousGFusionFrame.isContinuousGFusionFrame
    (h : IsTightContinuousGFusionFrame e μ F χ v) :
    IsContinuousGFusionFrame e μ F χ v := let ⟨A, hA⟩ := h; ⟨A, A, hA⟩

/-- A **Parseval continuous $g$-fusion frame** is a continuous $g$-fusion frame with bounds
`(1, 1)`. -/
@[expose] def IsParsevalContinuousGFusionFrame (e : ℕ → ∀ w : Θ, U_w w) (μ : Measure Θ)
    (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) : Prop :=
  IsContinuousGFusionFrameWithBounds e μ F χ v 1 1

theorem isParsevalContinuousGFusionFrame_def (e : ℕ → ∀ w : Θ, U_w w) (μ : Measure Θ)
    (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) :
    IsParsevalContinuousGFusionFrame e μ F χ v =
      IsContinuousGFusionFrameWithBounds e μ F χ v 1 1 := by
  rfl

@[simp, grind =]
theorem isParsevalContinuousGFusionFrame_iff :
    IsParsevalContinuousGFusionFrame e μ F χ v ↔
      IsContinuousGFusionFrameWithBounds e μ F χ v 1 1 := Iff.rfl

/-- Explicit integral characterization of `IsParsevalContinuousGFusionFrame`. -/
theorem isParsevalContinuousGFusionFrame_iff_integral :
    IsParsevalContinuousGFusionFrame e μ F χ v ↔
      IsMeasurableGFusionFamily e μ F χ v ∧
        ∀ f : U,
          Integrable (fun w ↦ (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2) μ ∧
          (∫ w, (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  rw [isParsevalContinuousGFusionFrame_iff, isContinuousGFusionFrameWithBounds_iff_integral]
  refine and_congr_right fun _ ↦ ?_
  simp only [zero_lt_one, le_refl, one_mul, true_and]
  exact forall_congr' fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨hlo, hhi⟩ ↦ le_antisymm hhi hlo, fun heq ↦ ⟨heq.ge, heq.le⟩⟩

theorem IsParsevalContinuousGFusionFrame.integral_eq
    (h : IsParsevalContinuousGFusionFrame e μ F χ v) (f : U) :
    (∫ w, (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  simpa only [one_mul] using IsTightContinuousGFusionFrameWithBound.integral_eq h f

theorem IsParsevalContinuousGFusionFrame.isContinuousGFusionFrame
    (h : IsParsevalContinuousGFusionFrame e μ F χ v) :
    IsContinuousGFusionFrame e μ F χ v := ⟨1, 1, h⟩

/-- Given `K : U →L[𝕜] U`, `(F, χ, v)` is a **continuous $K$-$g$-fusion frame with bounds `(A, B)`**
if it is `(e, μ)`-measurable, `0 < A ≤ B`, and
`A * ‖K.adjoint f‖ ^ 2 ≤ ∫ w, (v w) ^ 2 * ‖χ w (π_{F(w)} f)‖ ^ 2 ∂μ ≤ B * ‖f‖ ^ 2` for all `f`. -/
@[expose] def IsContinuousKGFusionFrameWithBounds (e : ℕ → ∀ w : Θ, U_w w) (μ : Measure Θ)
    (K : U →L[𝕜] U) (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w)
    (v : Θ → ℝ) (A B : ℝ) : Prop :=
  IsMeasurableGFusionFamily e μ F χ v ∧
    InnerProductSpace.IsContinuousLGFrameWithBounds μ K (weightedProjFamily F χ v) A B

theorem isContinuousKGFusionFrameWithBounds_def (e : ℕ → ∀ w : Θ, U_w w) (μ : Measure Θ)
    (K : U →L[𝕜] U) (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w)
    (v : Θ → ℝ) (A B : ℝ) :
    IsContinuousKGFusionFrameWithBounds e μ K F χ v A B =
      (IsMeasurableGFusionFamily e μ F χ v ∧
        InnerProductSpace.IsContinuousLGFrameWithBounds μ K (weightedProjFamily F χ v) A B) := by
  rfl

@[grind =]
theorem isContinuousKGFusionFrameWithBounds_iff {K : U →L[𝕜] U} {A B : ℝ} :
    IsContinuousKGFusionFrameWithBounds e μ K F χ v A B ↔
      IsMeasurableGFusionFamily e μ F χ v ∧
        InnerProductSpace.IsContinuousLGFrameWithBounds μ K (weightedProjFamily F χ v) A B :=
  Iff.rfl

/-- Explicit integral characterization of `IsContinuousKGFusionFrameWithBounds`. -/
theorem isContinuousKGFusionFrameWithBounds_iff_integral {K : U →L[𝕜] U} {A B : ℝ} :
    IsContinuousKGFusionFrameWithBounds e μ K F χ v A B ↔
      IsMeasurableGFusionFamily e μ F χ v ∧ 0 < A ∧ A ≤ B ∧
        ∀ f : U,
          Integrable (fun w ↦ (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2) μ ∧
          A * ‖K.adjoint f‖ ^ 2 ≤
            (∫ w, (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2 ∂μ) ∧
          (∫ w, (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2 ∂μ) ≤
            B * ‖f‖ ^ 2 := by
  simp only [isContinuousKGFusionFrameWithBounds_iff,
    InnerProductSpace.isContinuousLGFrameWithBounds_iff, norm_weightedProjFamily_apply_sq]

theorem IsContinuousKGFusionFrameWithBounds.lower_pos {K : U →L[𝕜] U} {A B : ℝ}
    (h : IsContinuousKGFusionFrameWithBounds e μ K F χ v A B) : 0 < A := h.2.lower_pos

theorem IsContinuousKGFusionFrameWithBounds.le {K : U →L[𝕜] U} {A B : ℝ}
    (h : IsContinuousKGFusionFrameWithBounds e μ K F χ v A B) : A ≤ B := h.2.le

theorem IsContinuousKGFusionFrameWithBounds.integrable {K : U →L[𝕜] U} {A B : ℝ}
    (h : IsContinuousKGFusionFrameWithBounds e μ K F χ v A B) (f : U) :
    Integrable (fun w ↦ (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2) μ := by
  simpa only [norm_weightedProjFamily_apply_sq] using h.2.integrable f

theorem IsContinuousKGFusionFrameWithBounds.lower_le {K : U →L[𝕜] U} {A B : ℝ}
    (h : IsContinuousKGFusionFrameWithBounds e μ K F χ v A B) (f : U) :
    A * ‖K.adjoint f‖ ^ 2 ≤
      ∫ w, (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2 ∂μ := by
  simpa only [norm_weightedProjFamily_apply_sq] using h.2.lower_le f

theorem IsContinuousKGFusionFrameWithBounds.le_upper {K : U →L[𝕜] U} {A B : ℝ}
    (h : IsContinuousKGFusionFrameWithBounds e μ K F χ v A B) (f : U) :
    (∫ w, (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2 ∂μ) ≤ B * ‖f‖ ^ 2 := by
  simpa only [norm_weightedProjFamily_apply_sq] using h.2.le_upper f

theorem IsContinuousKGFusionFrameWithBounds.isContinuousGFusionBesselWithBound {K : U →L[𝕜] U}
    {A B : ℝ} (h : IsContinuousKGFusionFrameWithBounds e μ K F χ v A B) :
    IsContinuousGFusionBesselWithBound e μ F χ v B := ⟨h.1, h.2.isContinuousGBesselWithBound⟩

/-- `(F, χ, v)` is a **continuous $K$-$g$-fusion frame** if it admits bounds `0 < A ≤ B`. -/
@[expose] def IsContinuousKGFusionFrame (e : ℕ → ∀ w : Θ, U_w w) (μ : Measure Θ)
    (K : U →L[𝕜] U) (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w)
    (v : Θ → ℝ) : Prop :=
  ∃ A B, IsContinuousKGFusionFrameWithBounds e μ K F χ v A B

theorem isContinuousKGFusionFrame_def (e : ℕ → ∀ w : Θ, U_w w) (μ : Measure Θ)
    (K : U →L[𝕜] U) (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) :
    IsContinuousKGFusionFrame e μ K F χ v =
      ∃ A B, IsContinuousKGFusionFrameWithBounds e μ K F χ v A B := by
  rfl

@[simp, grind =]
theorem isContinuousKGFusionFrame_iff {K : U →L[𝕜] U} :
    IsContinuousKGFusionFrame e μ K F χ v ↔
      ∃ A B, IsContinuousKGFusionFrameWithBounds e μ K F χ v A B := Iff.rfl

theorem IsContinuousKGFusionFrameWithBounds.isContinuousKGFusionFrame {K : U →L[𝕜] U} {A B : ℝ}
    (h : IsContinuousKGFusionFrameWithBounds e μ K F χ v A B) :
    IsContinuousKGFusionFrame e μ K F χ v := ⟨A, B, h⟩

theorem IsContinuousKGFusionFrame.isMeasurableGFusionFamily {K : U →L[𝕜] U}
    (h : IsContinuousKGFusionFrame e μ K F χ v) :
    IsMeasurableGFusionFamily e μ F χ v := let ⟨_, _, hab⟩ := h; hab.1

theorem IsContinuousKGFusionFrame.isContinuousLGFrame {K : U →L[𝕜] U}
    (h : IsContinuousKGFusionFrame e μ K F χ v) :
    InnerProductSpace.IsContinuousLGFrame μ K (weightedProjFamily F χ v) :=
  let ⟨A, B, hab⟩ := h; ⟨A, B, hab.2⟩

theorem IsContinuousKGFusionFrame.isContinuousGFusionBessel {K : U →L[𝕜] U}
    (h : IsContinuousKGFusionFrame e μ K F χ v) :
    IsContinuousGFusionBessel e μ F χ v :=
  let ⟨_, _, hab⟩ := h; hab.isContinuousGFusionBesselWithBound.isContinuousGFusionBessel

/-- An `A`-tight continuous $K$-$g$-fusion frame is a continuous $K$-$g$-fusion frame with bounds
`(A, A)`. -/
def IsTightContinuousKGFusionFrameWithBound (e : ℕ → ∀ w : Θ, U_w w) (μ : Measure Θ)
    (K : U →L[𝕜] U) (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w)
    (v : Θ → ℝ) (A : ℝ) : Prop :=
  IsContinuousKGFusionFrameWithBounds e μ K F χ v A A

theorem isTightContinuousKGFusionFrameWithBound_def (e : ℕ → ∀ w : Θ, U_w w) (μ : Measure Θ)
    (K : U →L[𝕜] U) (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w)
    (v : Θ → ℝ) (A : ℝ) :
    IsTightContinuousKGFusionFrameWithBound e μ K F χ v A =
      IsContinuousKGFusionFrameWithBounds e μ K F χ v A A := by
  rfl

@[simp, grind =]
theorem isTightContinuousKGFusionFrameWithBound_iff {K : U →L[𝕜] U} {A : ℝ} :
    IsTightContinuousKGFusionFrameWithBound e μ K F χ v A ↔
      IsContinuousKGFusionFrameWithBounds e μ K F χ v A A := Iff.rfl

/-- `(F, χ, v)` is a **tight continuous $K$-$g$-fusion frame** if it is `A`-tight for some
`A > 0`. -/
def IsTightContinuousKGFusionFrame (e : ℕ → ∀ w : Θ, U_w w) (μ : Measure Θ)
    (K : U →L[𝕜] U) (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w)
    (v : Θ → ℝ) : Prop :=
  ∃ A, IsTightContinuousKGFusionFrameWithBound e μ K F χ v A

theorem isTightContinuousKGFusionFrame_def (e : ℕ → ∀ w : Θ, U_w w) (μ : Measure Θ)
    (K : U →L[𝕜] U) (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) :
    IsTightContinuousKGFusionFrame e μ K F χ v =
      ∃ A, IsTightContinuousKGFusionFrameWithBound e μ K F χ v A := by
  rfl

@[simp, grind =]
theorem isTightContinuousKGFusionFrame_iff {K : U →L[𝕜] U} :
    IsTightContinuousKGFusionFrame e μ K F χ v ↔
      ∃ A, IsTightContinuousKGFusionFrameWithBound e μ K F χ v A := Iff.rfl

/-- A **Parseval continuous $K$-$g$-fusion frame** is a continuous $K$-$g$-fusion frame with bounds
`(1, 1)`. -/
def IsParsevalContinuousKGFusionFrame (e : ℕ → ∀ w : Θ, U_w w) (μ : Measure Θ)
    (K : U →L[𝕜] U) (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w)
    (v : Θ → ℝ) : Prop :=
  IsContinuousKGFusionFrameWithBounds e μ K F χ v 1 1

theorem isParsevalContinuousKGFusionFrame_def (e : ℕ → ∀ w : Θ, U_w w) (μ : Measure Θ)
    (K : U →L[𝕜] U) (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) :
    IsParsevalContinuousKGFusionFrame e μ K F χ v =
      IsContinuousKGFusionFrameWithBounds e μ K F χ v 1 1 := by
  rfl

@[simp, grind =]
theorem isParsevalContinuousKGFusionFrame_iff {K : U →L[𝕜] U} :
    IsParsevalContinuousKGFusionFrame e μ K F χ v ↔
      IsContinuousKGFusionFrameWithBounds e μ K F χ v 1 1 := Iff.rfl

theorem isContinuousKGFusionFrameWithBounds_id_iff {A B : ℝ} :
    IsContinuousKGFusionFrameWithBounds e μ (.id 𝕜 U) F χ v A B ↔
      IsContinuousGFusionFrameWithBounds e μ F χ v A B := by
  rw [isContinuousKGFusionFrameWithBounds_iff, isContinuousGFusionFrameWithBounds_iff,
    InnerProductSpace.isContinuousLGFrameWithBounds_id_iff]

theorem isContinuousKGFusionFrame_id_iff :
    IsContinuousKGFusionFrame e μ (.id 𝕜 U) F χ v ↔
      IsContinuousGFusionFrame e μ F χ v := by
  simp only [isContinuousKGFusionFrame_iff, isContinuousGFusionFrame_iff,
    isContinuousKGFusionFrameWithBounds_id_iff]

end GFusionPredicates

/-! ### Section 1F: Continuous $g$-fusion analysis, synthesis, and frame operators -/

section GFusionOperators

variable {𝕜 U Θ : Type*} [RCLike 𝕜] [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
  [CompleteSpace U] [MeasurableSpace Θ] {U_w : Θ → Type*} [∀ w, NormedAddCommGroup (U_w w)]
  [∀ w, InnerProductSpace 𝕜 (U_w w)] {e : ℕ → ∀ w : Θ, U_w w}

section AnalysisOnly

/-- **Continuous $g$-fusion analysis operator**
`T_χ^* : U →L[𝕜] InnerProductSpace.FiberDirectIntegralL2 he μ`. -/
@[expose] noncomputable def gFusionAnalysisCLM (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (μ : Measure Θ) (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w)
    (v : Θ → ℝ) : U →L[𝕜] InnerProductSpace.FiberDirectIntegralL2 he μ :=
  InnerProductSpace.contGAnalysisCLM he μ (weightedProjFamily F χ v)

theorem gFusionAnalysisCLM_def (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (μ : Measure Θ) (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) :
    gFusionAnalysisCLM he μ F χ v =
      InnerProductSpace.contGAnalysisCLM he μ (weightedProjFamily F χ v) := by
  rfl

variable {μ : Measure Θ} {F : Θ → ClosedSubmodule 𝕜 U} {χ : ∀ w : Θ, U →L[𝕜] U_w w} {v : Θ → ℝ}

/-- Direct-integral evaluation of `gFusionAnalysisCLM` for a continuous $g$-fusion Bessel family. -/
theorem gFusionAnalysisCLM_apply (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (hbess : IsContinuousGFusionBessel e μ F χ v) (f : U) :
    gFusionAnalysisCLM he μ F χ v f =
      InnerProductSpace.FiberDirectIntegralL2.mk he μ
        (fun w ↦ (v w : 𝕜) • χ w ((F w : Submodule 𝕜 U).starProjection f))
        (hbess.isMeasurableGFusionFamily.2.isSquareIntegrableFiberSection_apply
          hbess.isContinuousGBessel f) := by
  exact InnerProductSpace.contGAnalysisCLM_apply he
    hbess.isMeasurableGFusionFamily.2 hbess.isContinuousGBessel f

/-- Squared direct-integral norm of `gFusionAnalysisCLM`. -/
theorem norm_gFusionAnalysisCLM_apply_sq (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (hbess : IsContinuousGFusionBessel e μ F χ v) (f : U) :
    ‖gFusionAnalysisCLM he μ F χ v f‖ ^ 2 =
      ∫ w, (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2 ∂μ := by
  rw [gFusionAnalysisCLM_def, InnerProductSpace.norm_contGAnalysisCLM_apply_sq he
    hbess.isMeasurableGFusionFamily.2 hbess.isContinuousGBessel f]
  simp_rw [norm_weightedProjFamily_apply_sq]

/-- Inner product of two `gFusionAnalysisCLM` images. -/
theorem inner_gFusionAnalysisCLM_apply (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    {G : Θ → ClosedSubmodule 𝕜 U} {ξ : ∀ w : Θ, U →L[𝕜] U_w w} {s : Θ → ℝ}
    (hχ : IsContinuousGFusionBessel e μ F χ v) (hξ : IsContinuousGFusionBessel e μ G ξ s)
    (f g : U) :
    ⟪gFusionAnalysisCLM he μ F χ v f, gFusionAnalysisCLM he μ G ξ s g⟫_𝕜 =
      ∫ w, ⟪(v w : 𝕜) • χ w ((F w : Submodule 𝕜 U).starProjection f),
        (s w : 𝕜) • ξ w ((G w : Submodule 𝕜 U).starProjection g)⟫_𝕜 ∂μ := by
  exact InnerProductSpace.inner_contGAnalysisCLM_apply he
    hχ.isMeasurableGFusionFamily.2 hχ.isContinuousGBessel
    hξ.isMeasurableGFusionFamily.2 hξ.isContinuousGBessel f g

/-- Operator-norm bound `‖gFusionAnalysisCLM he μ F χ v‖ ≤ √B` for a `B`-Bessel family. -/
theorem opNorm_gFusionAnalysisCLM_le (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    {B : ℝ} (hB : IsContinuousGFusionBesselWithBound e μ F χ v B) :
    ‖gFusionAnalysisCLM he μ F χ v‖ ≤ Real.sqrt B := hB.2.opNorm_contGAnalysisCLM_le he

end AnalysisOnly

section SynthesisAndFrame

variable [∀ w, CompleteSpace (U_w w)]

/-- **Continuous $g$-fusion synthesis operator**
`T_χ : InnerProductSpace.FiberDirectIntegralL2 he μ →L[𝕜] U`, defined as `(T_χ^*).adjoint`. -/
@[expose] noncomputable def gFusionSynthesisCLM (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (μ : Measure Θ) (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w)
    (v : Θ → ℝ) : InnerProductSpace.FiberDirectIntegralL2 he μ →L[𝕜] U :=
  InnerProductSpace.contGSynthesisCLM he μ (weightedProjFamily F χ v)

theorem gFusionSynthesisCLM_def (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (μ : Measure Θ) (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) :
    gFusionSynthesisCLM he μ F χ v =
      InnerProductSpace.contGSynthesisCLM he μ (weightedProjFamily F χ v) := by
  rfl

@[simp]
theorem adjoint_gFusionSynthesisCLM (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (μ : Measure Θ) (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) :
    (gFusionSynthesisCLM he μ F χ v).adjoint = gFusionAnalysisCLM he μ F χ v :=
  InnerProductSpace.adjoint_contGSynthesisCLM he μ (weightedProjFamily F χ v)

@[simp]
theorem adjoint_gFusionAnalysisCLM (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (μ : Measure Θ) (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) :
    (gFusionAnalysisCLM he μ F χ v).adjoint = gFusionSynthesisCLM he μ F χ v := by
  rfl

/-- **Continuous $g$-fusion (and $K$-$g$-fusion) frame operator**
`S_χ := T_χ ∘L T_χ^* : U →L[𝕜] U`. -/
@[expose] noncomputable def gFusionFrameCLM (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (μ : Measure Θ) (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w)
    (v : Θ → ℝ) : U →L[𝕜] U :=
  InnerProductSpace.contGFrameCLM he μ (weightedProjFamily F χ v)

theorem gFusionFrameCLM_def (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (μ : Measure Θ) (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) :
    gFusionFrameCLM he μ F χ v =
      InnerProductSpace.contGFrameCLM he μ (weightedProjFamily F χ v) := by
  rfl

theorem gFusionFrameCLM_eq_comp (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (μ : Measure Θ) (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) :
    gFusionFrameCLM he μ F χ v =
      gFusionSynthesisCLM he μ F χ v ∘L gFusionAnalysisCLM he μ F χ v := by
  rfl

theorem gFusionFrameCLM_apply (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (μ : Measure Θ) (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ)
    (f : U) :
    gFusionFrameCLM he μ F χ v f =
      gFusionSynthesisCLM he μ F χ v (gFusionAnalysisCLM he μ F χ v f) := by
  rfl

theorem inner_gFusionFrameCLM_left (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (μ : Measure Θ) (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ)
    (f g : U) :
    ⟪gFusionFrameCLM he μ F χ v f, g⟫_𝕜 =
      ⟪gFusionAnalysisCLM he μ F χ v f, gFusionAnalysisCLM he μ F χ v g⟫_𝕜 :=
  InnerProductSpace.inner_contGFrameCLM_left he μ (weightedProjFamily F χ v) f g

/-- `gFusionFrameCLM` is self-adjoint. -/
theorem isSelfAdjoint_gFusionFrameCLM (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (μ : Measure Θ) (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) :
    IsSelfAdjoint (gFusionFrameCLM he μ F χ v) :=
  InnerProductSpace.isSelfAdjoint_contGFrameCLM he μ (weightedProjFamily F χ v)

/-- `gFusionFrameCLM` is positive in the Loewner order. -/
theorem isPositive_gFusionFrameCLM (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (μ : Measure Θ) (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) :
    ContinuousLinearMap.IsPositive (gFusionFrameCLM he μ F χ v) :=
  InnerProductSpace.isPositive_contGFrameCLM he μ (weightedProjFamily F χ v)

/-- Self-adjointness of `Ring.inverse (gFusionFrameCLM he μ F χ v)`. -/
theorem isSelfAdjoint_ringInverse_gFusionFrameCLM
    (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e) (μ : Measure Θ)
    (F : Θ → ClosedSubmodule 𝕜 U) (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) :
    IsSelfAdjoint (Ring.inverse (gFusionFrameCLM he μ F χ v)) :=
  InnerProductSpace.isSelfAdjoint_ringInverse_contGFrameCLM he μ (weightedProjFamily F χ v)

variable {μ : Measure Θ} {F : Θ → ClosedSubmodule 𝕜 U} {χ : ∀ w : Θ, U →L[𝕜] U_w w} {v : Θ → ℝ}

/-- Weak integral representation of `gFusionSynthesisCLM`:
`⟪T_χ [ϕ], f⟫_𝕜 = ∫ w, (v w : 𝕜) * ⟪π_{F(w)} (χ_w^* (ϕ w)), f⟫_𝕜 ∂μ`. -/
theorem inner_gFusionSynthesisCLM_mk_left (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (hbess : IsContinuousGFusionBessel e μ F χ v) (ϕ : ∀ w : Θ, U_w w)
    (hϕ : InnerProductSpace.IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ ϕ) (f : U) :
    ⟪gFusionSynthesisCLM he μ F χ v (InnerProductSpace.FiberDirectIntegralL2.mk he μ ϕ hϕ), f⟫_𝕜 =
      ∫ w, (v w : 𝕜) * ⟪(F w : Submodule 𝕜 U).starProjection ((χ w).adjoint (ϕ w)), f⟫_𝕜 ∂μ := by
  rw [gFusionSynthesisCLM_def, InnerProductSpace.inner_contGSynthesisCLM_mk_left he
    hbess.isMeasurableGFusionFamily.2 hbess.isContinuousGBessel ϕ hϕ f]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [weightedProjFamily_apply, inner_smul_right, ← (χ w).adjoint_inner_left,
    ← Submodule.inner_starProjection_left_eq_right]

/-- Operator-norm bound `‖gFusionSynthesisCLM he μ F χ v‖ ≤ √B` for a `B`-Bessel family. -/
theorem opNorm_gFusionSynthesisCLM_le (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    {B : ℝ} (hB : IsContinuousGFusionBesselWithBound e μ F χ v B) :
    ‖gFusionSynthesisCLM he μ F χ v‖ ≤ Real.sqrt B := hB.2.opNorm_contGSynthesisCLM_le he

/-- Sesquilinear integral representation of `gFusionFrameCLM`:
`⟪S_χ f, g⟫_𝕜 = ∫ w, ((v w) ^ 2 : 𝕜) * ⟪π_{F(w)} (χ_w^* (χ_w (π_{F(w)} f))), g⟫_𝕜 ∂μ`. -/
theorem inner_gFusionFrameCLM_eq_integral (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (hbess : IsContinuousGFusionBessel e μ F χ v) (f g : U) :
    ⟪gFusionFrameCLM he μ F χ v f, g⟫_𝕜 =
      ∫ w, ((v w) ^ 2 : 𝕜) *
        ⟪(F w : Submodule 𝕜 U).starProjection
          ((χ w).adjoint (χ w ((F w : Submodule 𝕜 U).starProjection f))), g⟫_𝕜 ∂μ := by
  rw [inner_gFusionFrameCLM_left, inner_gFusionAnalysisCLM_apply he hbess hbess f g]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← mul_assoc, ← sq,
    ← (χ w).adjoint_inner_left, ← Submodule.inner_starProjection_left_eq_right]

/-- Real quadratic form `RCLike.re ⟪S_χ f, f⟫_𝕜 = ∫ w, (v w) ^ 2 * ‖χ w (π_{F(w)} f)‖ ^ 2 ∂μ`. -/
theorem re_inner_gFusionFrameCLM_self (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (hbess : IsContinuousGFusionBessel e μ F χ v) (f : U) :
    RCLike.re ⟪gFusionFrameCLM he μ F χ v f, f⟫_𝕜 =
      ∫ w, (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection f)‖ ^ 2 ∂μ := by
  rw [gFusionFrameCLM_def, InnerProductSpace.re_inner_contGFrameCLM_self he
    hbess.isMeasurableGFusionFamily.2 hbess.isContinuousGBessel f]
  simp_rw [norm_weightedProjFamily_apply_sq]

/-- Operator-norm bound `‖gFusionFrameCLM he μ F χ v‖ ≤ B` for a `B`-Bessel $g$-fusion family. -/
theorem opNorm_gFusionFrameCLM_le (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    {B : ℝ} (hB : IsContinuousGFusionBesselWithBound e μ F χ v B) :
    ‖gFusionFrameCLM he μ F χ v‖ ≤ B := hB.2.opNorm_contGFrameCLM_le he

/-- Loewner lower bound `(A : 𝕜) • id ≤ gFusionFrameCLM` for an `(A, B)`-$g$-fusion frame. -/
theorem smul_id_le_gFusionFrameCLM (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    {A B : ℝ} (h : IsContinuousGFusionFrameWithBounds e μ F χ v A B) :
    (A : 𝕜) • ContinuousLinearMap.id 𝕜 U ≤ gFusionFrameCLM he μ F χ v :=
  h.2.smul_id_le_contGFrameCLM he h.1.2

/-- Loewner upper bound `gFusionFrameCLM ≤ (B : 𝕜) • id` for an `(A, B)`-$g$-fusion frame. -/
theorem gFusionFrameCLM_le_smul_id (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    {A B : ℝ} (h : IsContinuousGFusionFrameWithBounds e μ F χ v A B) :
    gFusionFrameCLM he μ F χ v ≤ (B : 𝕜) • ContinuousLinearMap.id 𝕜 U :=
  h.2.contGFrameCLM_le_smul_id he h.1.2

/-- Coercive norm lower bound `A * ‖f‖ ≤ ‖gFusionFrameCLM he μ F χ v f‖`. -/
theorem mul_norm_le_norm_gFusionFrameCLM (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    {A B : ℝ} (h : IsContinuousGFusionFrameWithBounds e μ F χ v A B) (f : U) :
    A * ‖f‖ ≤ ‖gFusionFrameCLM he μ F χ v f‖ :=
  h.2.mul_norm_le_norm_contGFrameCLM he h.1.2 f

/-- Under `IsMeasurableGFusionFamily`, `(F, χ, v)` is a continuous $g$-fusion frame if and only if
its frame operator `gFusionFrameCLM he μ F χ v` is invertible (`IsUnit`). -/
theorem isContinuousGFusionFrame_iff_isUnit_gFusionFrameCLM
    (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (hmeas : IsMeasurableGFusionFamily e μ F χ v) :
    IsContinuousGFusionFrame e μ F χ v ↔ IsUnit (gFusionFrameCLM he μ F χ v) := by
  rw [gFusionFrameCLM_def,
    ← InnerProductSpace.isContinuousGFrame_iff_isUnit_contGFrameCLM he hmeas.2,
    isContinuousGFusionFrame_iff, InnerProductSpace.isContinuousGFrame_iff]
  exact ⟨fun ⟨A, B, _, hab⟩ ↦ ⟨A, B, hab⟩, fun ⟨A, B, hab⟩ ↦ ⟨A, B, hmeas, hab⟩⟩

/-- Right-inverse identity `S_χ ∘L Ring.inverse S_χ = 1` for a continuous $g$-fusion frame. -/
theorem gFusionFrameCLM_comp_ringInverse (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (h : IsContinuousGFusionFrame e μ F χ v) :
    (gFusionFrameCLM he μ F χ v).comp (Ring.inverse (gFusionFrameCLM he μ F χ v)) = 1 :=
  InnerProductSpace.contGFrameCLM_comp_ringInverse he
    h.isMeasurableGFusionFamily.2 h.isContinuousGFrame

/-- Left-inverse identity `Ring.inverse S_χ ∘L S_χ = 1` for a continuous $g$-fusion frame. -/
theorem ringInverse_comp_gFusionFrameCLM (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (h : IsContinuousGFusionFrame e μ F χ v) :
    (Ring.inverse (gFusionFrameCLM he μ F χ v)).comp (gFusionFrameCLM he μ F χ v) = 1 :=
  InnerProductSpace.ringInverse_comp_contGFrameCLM he
    h.isMeasurableGFusionFamily.2 h.isContinuousGFrame

theorem gFusionFrameCLM_ringInverse_apply (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (h : IsContinuousGFusionFrame e μ F χ v) (f : U) :
    gFusionFrameCLM he μ F χ v (Ring.inverse (gFusionFrameCLM he μ F χ v) f) = f :=
  DFunLike.congr_fun (gFusionFrameCLM_comp_ringInverse he h) f

theorem ringInverse_gFusionFrameCLM_apply (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (h : IsContinuousGFusionFrame e μ F χ v) (f : U) :
    Ring.inverse (gFusionFrameCLM he μ F χ v) (gFusionFrameCLM he μ F χ v f) = f :=
  DFunLike.congr_fun (ringInverse_comp_gFusionFrameCLM he h) f

/-- Operator-norm bound `‖Ring.inverse (gFusionFrameCLM he μ F χ v)‖ ≤ A⁻¹`. -/
theorem opNorm_ringInverse_gFusionFrameCLM_le (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    {A B : ℝ} (h : IsContinuousGFusionFrameWithBounds e μ F χ v A B) :
    ‖Ring.inverse (gFusionFrameCLM he μ F χ v)‖ ≤ A⁻¹ :=
  h.2.opNorm_ringInverse_contGFrameCLM_le he h.1.2

/-- **Loewner Characterization of Continuous $K$-$g$-Fusion Frames**: a continuous $g$-fusion
Bessel family `(F, χ, v)` is a continuous $K$-$g$-fusion frame if and only if there exists `A > 0`
such that `(A : 𝕜) • (K ∘L K.adjoint) ≤ gFusionFrameCLM he μ F χ v`. -/
theorem isContinuousKGFusionFrame_iff_exists_smul_comp_adjoint_le
    (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (hbess : IsContinuousGFusionBessel e μ F χ v) (K : U →L[𝕜] U) :
    IsContinuousKGFusionFrame e μ K F χ v ↔
      ∃ A > (0 : ℝ), (A : 𝕜) • (K ∘L K.adjoint) ≤ gFusionFrameCLM he μ F χ v := by
  have hsa_K (A : ℝ) : IsSelfAdjoint ((A : 𝕜) • (K ∘L K.adjoint)) := by
    have hpos : (K ∘L K.adjoint).IsPositive := by
      simpa only [adjoint_adjoint] using ContinuousLinearMap.isPositive_adjoint_comp_self K.adjoint
    rw [IsSelfAdjoint, star_smul, hpos.isSelfAdjoint.star_eq, RCLike.star_def, RCLike.conj_ofReal]
  have hre_K (A : ℝ) (f : U) :
      RCLike.re ⟪((A : 𝕜) • (K ∘L K.adjoint)) f, f⟫_𝕜 = A * ‖K.adjoint f‖ ^ 2 := by
    rw [smul_apply, comp_apply, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul,
      ← K.adjoint_inner_right, inner_self_eq_norm_sq]
  refine ⟨?_, ?_⟩
  · rintro ⟨A, B, hab⟩
    refine ⟨A, hab.lower_pos,
      (selfAdjoint_le_iff_re_inner (hsa_K A) (isSelfAdjoint_gFusionFrameCLM he μ F χ v)).mpr
        fun f ↦ ?_⟩
    rw [hre_K A f, re_inner_gFusionFrameCLM_self he hbess f]; exact hab.lower_le f
  · rintro ⟨A, hA, hle⟩
    obtain ⟨B₀, hmeas, hB₀⟩ := hbess
    let B : ℝ := max B₀ A
    have hB := hB₀.mono (le_max_left B₀ A)
    refine ⟨A, B, hmeas, hA, le_max_right B₀ A, fun f ↦ ⟨hB.integrable f, ?_, hB.integral_le f⟩⟩
    have hqf := (selfAdjoint_le_iff_re_inner (hsa_K A)
      (isSelfAdjoint_gFusionFrameCLM he μ F χ v)).mp hle f
    rw [hre_K A f, re_inner_gFusionFrameCLM_self he ⟨B₀, hmeas, hB₀⟩ f] at hqf
    simpa only [norm_weightedProjFamily_apply_sq] using hqf

end SynthesisAndFrame

end GFusionOperators

end Papers.arxiv_2306_03108
