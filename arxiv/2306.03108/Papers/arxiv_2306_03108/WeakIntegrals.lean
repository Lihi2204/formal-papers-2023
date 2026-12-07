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

public import Papers.arxiv_2306_03108.Defs

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Weak (Pettis) Integrals and Continuous Resolutions of the Identity

This module defines Hilbert-space weak (Pettis) integrals `HasWeakIntegral` and `weakIntegral`,
continuous resolutions of the identity `IsContinuousResolutionOfIdentity`, and weak-integral
representations of continuous $g$-fusion synthesis and frame operators for
`arXiv:2306.03108v2`.

## Main declarations

- Weak integrals (`Papers.arxiv_2306_03108`):
  `HasWeakIntegral`, `weakIntegral`, `hasWeakIntegral_zero`, `hasWeakIntegral_weakIntegral`,
  `weakIntegral_of_not_exists`, `hasWeakIntegral_of_integrable`, `weakIntegral_eq_integral`.
- Continuous resolution of the identity (`Papers.arxiv_2306_03108`):
  `IsContinuousResolutionOfIdentity`, `hasWeakIntegral_gFusionSynthesisCLM_mk`,
  `hasWeakIntegral_gFusionFrameCLM`.

## Source correspondence

From `RMOH.tex` (Section 1, lines 207–227):

- Weak synthesis equation (lines 208–214): `HasWeakIntegral`, `weakIntegral`,
  `hasWeakIntegral_gFusionSynthesisCLM_mk`, `weakIntegral_gFusionSynthesisCLM_mk`.
- Weak frame operator equation (lines 222–226): `hasWeakIntegral_gFusionFrameCLM`,
  `weakIntegral_gFusionFrameCLM`.
- Continuous resolution of the identity (used throughout Sections 2 and 4):
  `IsContinuousResolutionOfIdentity`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2306_03108

/-! ### Section 1G: Weak integrals and continuous resolution of the identity -/

section WeakIntegrals

section General

variable (𝕜 : Type*) [RCLike 𝕜]
variable {U Θ : Type*} [NormedAddCommGroup U] [InnerProductSpace 𝕜 U] [MeasurableSpace Θ]

/-- A vector `y : U` is the **weak (Pettis) integral** of `Φ : Θ → U` over `𝕜` with respect to `μ`
if for every `g : U`, `w ↦ ⟪Φ w, g⟫_𝕜` is `μ`-integrable and `⟪y, g⟫_𝕜 = ∫ w, ⟪Φ w, g⟫_𝕜 ∂μ`. -/
def HasWeakIntegral (μ : Measure Θ) (Φ : Θ → U) (y : U) : Prop :=
  ∀ g : U, Integrable (fun w ↦ ⟪Φ w, g⟫_𝕜) μ ∧ ⟪y, g⟫_𝕜 = ∫ w, ⟪Φ w, g⟫_𝕜 ∂μ

theorem hasWeakIntegral_def (μ : Measure Θ) (Φ : Θ → U) (y : U) :
    HasWeakIntegral 𝕜 μ Φ y =
      ∀ g : U, Integrable (fun w ↦ ⟪Φ w, g⟫_𝕜) μ ∧ ⟪y, g⟫_𝕜 = ∫ w, ⟪Φ w, g⟫_𝕜 ∂μ := by
  rfl

/-- Value of the **weak (Pettis) integral** of `Φ : Θ → U` over `𝕜`, equal to the unique vector `y`
satisfying `HasWeakIntegral 𝕜 μ Φ y` when such a `y` exists, and `0` otherwise. -/
noncomputable def weakIntegral (μ : Measure Θ) (Φ : Θ → U) : U := by
  classical
  exact if h : ∃ y : U, HasWeakIntegral 𝕜 μ Φ y then h.choose else 0

theorem weakIntegral_def (μ : Measure Θ) (Φ : Θ → U) :
    weakIntegral 𝕜 μ Φ =
      @dite U (∃ y : U, HasWeakIntegral 𝕜 μ Φ y) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := by
  rfl

variable {𝕜} {μ : Measure Θ} {Φ : Θ → U} {y : U}

@[simp, grind =]
theorem hasWeakIntegral_iff :
    HasWeakIntegral 𝕜 μ Φ y ↔
      ∀ g : U, Integrable (fun w ↦ ⟪Φ w, g⟫_𝕜) μ ∧ ⟪y, g⟫_𝕜 = ∫ w, ⟪Φ w, g⟫_𝕜 ∂μ := Iff.rfl

theorem HasWeakIntegral.integrable_inner (h : HasWeakIntegral 𝕜 μ Φ y) (g : U) :
    Integrable (fun w ↦ ⟪Φ w, g⟫_𝕜) μ := (h g).1

theorem HasWeakIntegral.inner_eq_integral (h : HasWeakIntegral 𝕜 μ Φ y) (g : U) :
    ⟪y, g⟫_𝕜 = ∫ w, ⟪Φ w, g⟫_𝕜 ∂μ := (h g).2

theorem HasWeakIntegral.integrable_inner_right (h : HasWeakIntegral 𝕜 μ Φ y) (g : U) :
    Integrable (fun w ↦ ⟪g, Φ w⟫_𝕜) μ := by
  have heq : (fun w ↦ ⟪g, Φ w⟫_𝕜) = fun w ↦ starRingEnd 𝕜 ⟪Φ w, g⟫_𝕜 :=
    funext fun w ↦ (inner_conj_symm g (Φ w)).symm
  rw [heq]; exact (@RCLike.conjCLE 𝕜 _).toContinuousLinearMap.integrable_comp (h.integrable_inner g)

theorem HasWeakIntegral.inner_right_eq_integral (h : HasWeakIntegral 𝕜 μ Φ y) (g : U) :
    ⟪g, y⟫_𝕜 = ∫ w, ⟪g, Φ w⟫_𝕜 ∂μ := by
  calc ⟪g, y⟫_𝕜 = starRingEnd 𝕜 ⟪y, g⟫_𝕜 := (inner_conj_symm g y).symm
    _ = starRingEnd 𝕜 (∫ w, ⟪Φ w, g⟫_𝕜 ∂μ) := by rw [h.inner_eq_integral g]
    _ = ∫ w, starRingEnd 𝕜 ⟪Φ w, g⟫_𝕜 ∂μ := integral_conj.symm
    _ = ∫ w, ⟪g, Φ w⟫_𝕜 ∂μ :=
          integral_congr_ae (Eventually.of_forall fun w ↦ inner_conj_symm g (Φ w))

/-- Uniqueness of weak integrals in an inner product space. -/
theorem HasWeakIntegral.unique {y₁ y₂ : U}
    (h₁ : HasWeakIntegral 𝕜 μ Φ y₁) (h₂ : HasWeakIntegral 𝕜 μ Φ y₂) : y₁ = y₂ :=
  ext_inner_right 𝕜 fun g ↦ (h₁.inner_eq_integral g).trans (h₂.inner_eq_integral g).symm

variable (𝕜) in
/-- The zero function has weak integral `0`. -/
theorem hasWeakIntegral_zero (μ : Measure Θ) : HasWeakIntegral 𝕜 μ (fun _ : Θ ↦ (0 : U)) 0 :=
  fun _ ↦ ⟨by simp, by simp⟩

/-- Linearity of `HasWeakIntegral` under addition. -/
theorem HasWeakIntegral.add {Φ₁ Φ₂ : Θ → U} {y₁ y₂ : U}
    (h₁ : HasWeakIntegral 𝕜 μ Φ₁ y₁) (h₂ : HasWeakIntegral 𝕜 μ Φ₂ y₂) :
    HasWeakIntegral 𝕜 μ (fun w ↦ Φ₁ w + Φ₂ w) (y₁ + y₂) := fun g ↦ by
  have heq : (fun w ↦ ⟪Φ₁ w + Φ₂ w, g⟫_𝕜) = (fun w ↦ ⟪Φ₁ w, g⟫_𝕜) + fun w ↦ ⟪Φ₂ w, g⟫_𝕜 :=
    funext fun w ↦ inner_add_left (Φ₁ w) (Φ₂ w) g
  rw [heq, inner_add_left, h₁.inner_eq_integral g, h₂.inner_eq_integral g]
  exact ⟨(h₁.integrable_inner g).add (h₂.integrable_inner g),
    (integral_add (h₁.integrable_inner g) (h₂.integrable_inner g)).symm⟩

/-- Linearity of `HasWeakIntegral` under negation. -/
theorem HasWeakIntegral.neg (h : HasWeakIntegral 𝕜 μ Φ y) :
    HasWeakIntegral 𝕜 μ (fun w ↦ -Φ w) (-y) := fun g ↦ by
  have heq : (fun w ↦ ⟪-Φ w, g⟫_𝕜) = -fun w ↦ ⟪Φ w, g⟫_𝕜 :=
    funext fun w ↦ inner_neg_left (Φ w) g
  rw [heq, inner_neg_left, h.inner_eq_integral g]
  exact ⟨(h.integrable_inner g).neg, (integral_neg _).symm⟩

/-- Linearity of `HasWeakIntegral` under subtraction. -/
theorem HasWeakIntegral.sub {Φ₁ Φ₂ : Θ → U} {y₁ y₂ : U}
    (h₁ : HasWeakIntegral 𝕜 μ Φ₁ y₁) (h₂ : HasWeakIntegral 𝕜 μ Φ₂ y₂) :
    HasWeakIntegral 𝕜 μ (fun w ↦ Φ₁ w - Φ₂ w) (y₁ - y₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Linearity of `HasWeakIntegral` under scalar multiplication. -/
theorem HasWeakIntegral.smul (c : 𝕜) (h : HasWeakIntegral 𝕜 μ Φ y) :
    HasWeakIntegral 𝕜 μ (fun w ↦ c • Φ w) (c • y) := fun g ↦ by
  have heq : (fun w ↦ ⟪c • Φ w, g⟫_𝕜) = fun w ↦ starRingEnd 𝕜 c * ⟪Φ w, g⟫_𝕜 :=
    funext fun w ↦ inner_smul_left (𝕜 := 𝕜) (Φ w) g c
  rw [heq, inner_smul_left, h.inner_eq_integral g]
  exact ⟨(h.integrable_inner g).const_mul _, (integral_const_mul _ _).symm⟩

/-- Congruence of `HasWeakIntegral` under `μ`-almost-everywhere equality. -/
theorem HasWeakIntegral.congr_ae {Φ₁ Φ₂ : Θ → U}
    (h : HasWeakIntegral 𝕜 μ Φ₁ y) (hae : Φ₁ =ᵐ[μ] Φ₂) :
    HasWeakIntegral 𝕜 μ Φ₂ y := fun g ↦ by
  have hinner : (fun w ↦ ⟪Φ₁ w, g⟫_𝕜) =ᵐ[μ] fun w ↦ ⟪Φ₂ w, g⟫_𝕜 :=
    hae.mono fun _ hw ↦ congrArg (fun u ↦ ⟪u, g⟫_𝕜) hw
  exact ⟨(h.integrable_inner g).congr hinner,
    (h.inner_eq_integral g).trans (integral_congr_ae hinner)⟩

/-- **Continuous Linear Operator Interchange**: every continuous linear map `L : U →L[𝕜] Z` between
complete Hilbert spaces commutes with `HasWeakIntegral`. -/
theorem HasWeakIntegral.map_clm [CompleteSpace U] {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace 𝕜 Z] [CompleteSpace Z]
    (h : HasWeakIntegral 𝕜 μ Φ y) (L : U →L[𝕜] Z) :
    HasWeakIntegral 𝕜 μ (fun w ↦ L (Φ w)) (L y) := fun z ↦ by
  have heq : (fun w ↦ ⟪L (Φ w), z⟫_𝕜) = fun w ↦ ⟪Φ w, L.adjoint z⟫_𝕜 :=
    funext fun w ↦ (L.adjoint_inner_right (Φ w) z).symm
  rw [heq, ← L.adjoint_inner_right y z]; exact h (L.adjoint z)

/-- Componentwise pairing of weak integrals in `WithLp 2 (U × X)`. -/
theorem HasWeakIntegral.prodMk {X : Type*} [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    {Φ₁ : Θ → U} {Φ₂ : Θ → X} {y₁ : U} {y₂ : X}
    (h₁ : HasWeakIntegral 𝕜 μ Φ₁ y₁) (h₂ : HasWeakIntegral 𝕜 μ Φ₂ y₂) :
    HasWeakIntegral 𝕜 μ (fun w ↦ WithLp.toLp 2 (Φ₁ w, Φ₂ w)) (WithLp.toLp 2 (y₁, y₂)) :=
  fun z ↦ by
    have heq : (fun w ↦ ⟪WithLp.toLp 2 (Φ₁ w, Φ₂ w), z⟫_𝕜) =
        (fun w ↦ ⟪Φ₁ w, z.ofLp.1⟫_𝕜) + fun w ↦ ⟪Φ₂ w, z.ofLp.2⟫_𝕜 :=
      funext fun w ↦ WithLp.prod_inner_apply (WithLp.toLp 2 (Φ₁ w, Φ₂ w)) z
    rw [heq, WithLp.prod_inner_apply (WithLp.toLp 2 (y₁, y₂)) z]
    change Integrable _ μ ∧ ⟪y₁, z.ofLp.1⟫_𝕜 + ⟪y₂, z.ofLp.2⟫_𝕜 = _
    rw [h₁.inner_eq_integral z.ofLp.1, h₂.inner_eq_integral z.ofLp.2]
    exact ⟨(h₁.integrable_inner z.ofLp.1).add (h₂.integrable_inner z.ofLp.2),
      (integral_add (h₁.integrable_inner z.ofLp.1) (h₂.integrable_inner z.ofLp.2)).symm⟩

/-- When `HasWeakIntegral 𝕜 μ Φ y` holds, `weakIntegral 𝕜 μ Φ = y`. -/
theorem HasWeakIntegral.weakIntegral_eq (h : HasWeakIntegral 𝕜 μ Φ y) :
    weakIntegral 𝕜 μ Φ = y := by
  classical
  have hex : ∃ z : U, HasWeakIntegral 𝕜 μ Φ z := ⟨y, h⟩
  rw [weakIntegral, dite_eq_left_of_eq_true (eq_true hex)]; exact hex.choose_spec.unique h

/-- If `Φ` admits a weak integral, `weakIntegral 𝕜 μ Φ` satisfies `HasWeakIntegral`. -/
theorem hasWeakIntegral_weakIntegral (h : ∃ z : U, HasWeakIntegral 𝕜 μ Φ z) :
    HasWeakIntegral 𝕜 μ Φ (weakIntegral 𝕜 μ Φ) := by
  rw [h.choose_spec.weakIntegral_eq]; exact h.choose_spec

/-- Outside the weakly integrable regime, `weakIntegral 𝕜 μ Φ = 0`. -/
theorem weakIntegral_of_not_exists (h : ¬ ∃ z : U, HasWeakIntegral 𝕜 μ Φ z) :
    weakIntegral 𝕜 μ Φ = 0 := by
  classical
  rw [weakIntegral, dite_eq_right_of_eq_false (eq_false h)]

/-- Bochner integrability implies weak integrability with the same integral value. -/
theorem hasWeakIntegral_of_integrable [CompleteSpace U] [NormedSpace ℝ U]
    (hΦ : Integrable Φ μ) : HasWeakIntegral 𝕜 μ Φ (∫ w, Φ w ∂μ) := fun g ↦ by
  have h1 : Integrable (fun w ↦ ⟪g, Φ w⟫_𝕜) μ :=
    ((innerSL 𝕜 g).restrictScalars ℝ).integrable_comp hΦ
  have h2 : Integrable (fun w ↦ ⟪Φ w, g⟫_𝕜) μ := by
    have heq : (fun w ↦ ⟪Φ w, g⟫_𝕜) = fun w ↦ starRingEnd 𝕜 ⟪g, Φ w⟫_𝕜 :=
      funext fun w ↦ (inner_conj_symm (Φ w) g).symm
    rw [heq]; exact (@RCLike.conjCLE 𝕜 _).toContinuousLinearMap.integrable_comp h1
  refine ⟨h2, ?_⟩
  calc ⟪∫ w, Φ w ∂μ, g⟫_𝕜 = starRingEnd 𝕜 ⟪g, ∫ w, Φ w ∂μ⟫_𝕜 := (inner_conj_symm _ g).symm
    _ = starRingEnd 𝕜 (∫ w, ⟪g, Φ w⟫_𝕜 ∂μ) :=
          congrArg (starRingEnd 𝕜) (((innerSL 𝕜 g).restrictScalars ℝ).integral_comp_comm hΦ).symm
    _ = ∫ w, starRingEnd 𝕜 ⟪g, Φ w⟫_𝕜 ∂μ := integral_conj.symm
    _ = ∫ w, ⟪Φ w, g⟫_𝕜 ∂μ :=
          integral_congr_ae (Eventually.of_forall fun w ↦ inner_conj_symm (Φ w) g)

/-- For a Bochner-integrable `Φ : Θ → U`, `weakIntegral 𝕜 μ Φ` equals the Bochner integral
`∫ w, Φ w ∂μ`. -/
theorem weakIntegral_eq_integral [CompleteSpace U] [NormedSpace ℝ U]
    (hΦ : Integrable Φ μ) : weakIntegral 𝕜 μ Φ = ∫ w, Φ w ∂μ :=
  (hasWeakIntegral_of_integrable hΦ).weakIntegral_eq

/-- An operator family `R : Θ → U →L[𝕜] U` is a **continuous resolution of the identity**
on `U` over `(Θ, μ)` if for every `f : U`, `w ↦ R w f` has weak integral `f`. -/
@[expose] def IsContinuousResolutionOfIdentity (μ : Measure Θ) (R : Θ → U →L[𝕜] U) : Prop :=
  ∀ f : U, HasWeakIntegral 𝕜 μ (fun w ↦ R w f) f

theorem isContinuousResolutionOfIdentity_def (μ : Measure Θ) (R : Θ → U →L[𝕜] U) :
    IsContinuousResolutionOfIdentity μ R =
      ∀ f : U, HasWeakIntegral 𝕜 μ (fun w ↦ R w f) f := by
  rfl

@[simp, grind =]
theorem isContinuousResolutionOfIdentity_iff {R : Θ → U →L[𝕜] U} :
    IsContinuousResolutionOfIdentity μ R ↔
      ∀ f : U, HasWeakIntegral 𝕜 μ (fun w ↦ R w f) f := Iff.rfl

theorem IsContinuousResolutionOfIdentity.hasWeakIntegral {R : Θ → U →L[𝕜] U}
    (h : IsContinuousResolutionOfIdentity μ R) (f : U) :
    HasWeakIntegral 𝕜 μ (fun w ↦ R w f) f := h f

theorem IsContinuousResolutionOfIdentity.integrable_inner {R : Θ → U →L[𝕜] U}
    (h : IsContinuousResolutionOfIdentity μ R) (f g : U) :
    Integrable (fun w ↦ ⟪R w f, g⟫_𝕜) μ := (h f).integrable_inner g

theorem IsContinuousResolutionOfIdentity.inner_eq_integral {R : Θ → U →L[𝕜] U}
    (h : IsContinuousResolutionOfIdentity μ R) (f g : U) :
    ⟪f, g⟫_𝕜 = ∫ w, ⟪R w f, g⟫_𝕜 ∂μ := (h f).inner_eq_integral g

theorem IsContinuousResolutionOfIdentity.weakIntegral_eq {R : Θ → U →L[𝕜] U}
    (h : IsContinuousResolutionOfIdentity μ R) (f : U) :
    weakIntegral 𝕜 μ (fun w ↦ R w f) = f := (h f).weakIntegral_eq

end General

section SynthesisAndFrameWeakIntegrals

variable {𝕜 U Θ : Type*} [RCLike 𝕜] [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
  [CompleteSpace U] [MeasurableSpace Θ] {U_w : Θ → Type*} [∀ w, NormedAddCommGroup (U_w w)]
  [∀ w, InnerProductSpace 𝕜 (U_w w)] [∀ w, CompleteSpace (U_w w)]
  {e : ℕ → ∀ w : Θ, U_w w} {μ : Measure Θ} {F : Θ → ClosedSubmodule 𝕜 U}
  {χ : ∀ w : Θ, U →L[𝕜] U_w w} {v : Θ → ℝ}

/-- Weak-integral representation of `gFusionSynthesisCLM`. -/
theorem hasWeakIntegral_gFusionSynthesisCLM_mk
    (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (hbess : IsContinuousGFusionBessel e μ F χ v) (ϕ : ∀ w : Θ, U_w w)
    (hϕ : InnerProductSpace.IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ ϕ) :
    HasWeakIntegral 𝕜 μ
      (fun w ↦ (v w : 𝕜) • (F w : Submodule 𝕜 U).starProjection ((χ w).adjoint (ϕ w)))
      (gFusionSynthesisCLM he μ F χ v (InnerProductSpace.FiberDirectIntegralL2.mk he μ ϕ hϕ)) := by
  intro g
  have hinner_eq :
      (fun w ↦ ⟪(v w : 𝕜) • (F w : Submodule 𝕜 U).starProjection ((χ w).adjoint (ϕ w)), g⟫_𝕜) =
        fun w ↦ ⟪ϕ w, weightedProjFamily F χ v w g⟫_𝕜 := by
    ext w
    rw [inner_smul_left, RCLike.conj_ofReal, Submodule.inner_starProjection_left_eq_right,
      (χ w).adjoint_inner_left, weightedProjFamily_apply, inner_smul_right]
  refine ⟨?_, ?_⟩
  · rw [hinner_eq]
    exact he.integrable_inner hϕ
      (hbess.isMeasurableGFusionFamily.2.isSquareIntegrableFiberSection_apply
        hbess.isContinuousGBessel g)
  · rw [inner_gFusionSynthesisCLM_mk_left he hbess ϕ hϕ g]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only; rw [inner_smul_left, RCLike.conj_ofReal]

/-- `weakIntegral` evaluation of `gFusionSynthesisCLM`. -/
theorem weakIntegral_gFusionSynthesisCLM_mk
    (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (hbess : IsContinuousGFusionBessel e μ F χ v) (ϕ : ∀ w : Θ, U_w w)
    (hϕ : InnerProductSpace.IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ ϕ) :
    weakIntegral 𝕜 μ
        (fun w ↦ (v w : 𝕜) • (F w : Submodule 𝕜 U).starProjection ((χ w).adjoint (ϕ w))) =
      gFusionSynthesisCLM he μ F χ v (InnerProductSpace.FiberDirectIntegralL2.mk he μ ϕ hϕ) :=
  (hasWeakIntegral_gFusionSynthesisCLM_mk he hbess ϕ hϕ).weakIntegral_eq

/-- Weak-integral representation of `gFusionFrameCLM`. -/
theorem hasWeakIntegral_gFusionFrameCLM
    (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (hbess : IsContinuousGFusionBessel e μ F χ v) (f : U) :
    HasWeakIntegral 𝕜 μ
      (fun w ↦ ((v w) ^ 2 : 𝕜) •
        (F w : Submodule 𝕜 U).starProjection
          ((χ w).adjoint (χ w ((F w : Submodule 𝕜 U).starProjection f))))
      (gFusionFrameCLM he μ F χ v f) := by
  have h := hasWeakIntegral_gFusionSynthesisCLM_mk he hbess
    (fun w ↦ (v w : 𝕜) • χ w ((F w : Submodule 𝕜 U).starProjection f))
    (hbess.isMeasurableGFusionFamily.2.isSquareIntegrableFiberSection_apply
      hbess.isContinuousGBessel f)
  rw [← gFusionAnalysisCLM_apply he hbess f, ← gFusionFrameCLM_apply] at h
  refine h.congr_ae (Eventually.of_forall fun w ↦ ?_)
  simp only [map_smul, smul_smul, sq]

/-- `weakIntegral` evaluation of `gFusionFrameCLM`. -/
theorem weakIntegral_gFusionFrameCLM
    (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (hbess : IsContinuousGFusionBessel e μ F χ v) (f : U) :
    weakIntegral 𝕜 μ
        (fun w ↦ ((v w) ^ 2 : 𝕜) •
          (F w : Submodule 𝕜 U).starProjection
            ((χ w).adjoint (χ w ((F w : Submodule 𝕜 U).starProjection f)))) =
      gFusionFrameCLM he μ F χ v f :=
  (hasWeakIntegral_gFusionFrameCLM he hbess f).weakIntegral_eq

end SynthesisAndFrameWeakIntegrals

end WeakIntegrals

end Papers.arxiv_2306_03108
