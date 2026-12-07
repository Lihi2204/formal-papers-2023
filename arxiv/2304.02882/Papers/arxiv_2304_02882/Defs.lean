module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin B. Bruce, Malabika Pramanik,
   "Two-point patterns determined by curves", arXiv:2304.02882v1 (2025-08-20),
   https://arxiv.org/abs/2304.02882, DOI: https://doi.org/10.1007/s00208-025-03254-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.Calculus.ContDiff.IntervalExtension

/-!
# Foundational Curve-Type and Unavoidability Definitions

Foundational vocabulary, basic structural equivalences, reparametrization and linear-action
invariances, and concrete positive/negative witnesses for two-point difference-set patterns
determined by smooth curves in `EuclideanSpace ℝ (Fin d)`.

## Main declarations

- **Smooth curves**:
  - `IsSmoothCurveOn`, `IsSmoothCurve`,
    `IsSmoothCurveOn.isCompact_image`,
    `IsSmoothCurveOn.isClosed_image`,
    `IsSmoothCurveOn.image_nonempty`.
- **Unavoidability, avoidability, and origin necessity**:
  - `HasUnavoidabilityThreshold`,
    `HasUnavoidabilityThreshold.mono_eps`,
    `HasUnavoidabilityThreshold.mono_set`,
    `HasUnavoidabilityThreshold.le_dim`,
    `hasUnavoidabilityThreshold_iff_ofReal`.
  - `IsUnavoidableSet`, `IsAvoidableSet`,
    `isAvoidableSet_iff`, `isAvoidableSet_iff_lt`.
  - `IsUnavoidableSet.zero_mem_of_isClosed`,
    `IsUnavoidableSet.zero_mem_image_of_isSmoothCurveOn`,
    `IsSmoothCurve.zero_mem_of_isUnavoidableSet`.
- **Scalar function type and compactness equivalence**:
  - `HasFuncTypeAt`, `HasExactFuncTypeAt`,
    `IsFiniteTypeFuncOn`, `HasUniformFuncTypeOn`,
    `hasExactFuncTypeAt_iff_least`,
    `isFiniteTypeFuncOn_iff_exists_hasUniformFuncTypeOn`.
- **Vector curve type, span characterization, and invariances**:
  - `HasCurveTypeAt`, `HasExactCurveTypeAt`,
    `IsFiniteTypeCurveAt`, `IsFiniteTypeCurveOn`,
    `HasUniformCurveTypeOn`.
  - `IsFiniteTypeSetAtOrigin`, `HasSetCurveTypeAtOrigin`,
    `HasExactSetCurveTypeAtOrigin`.
  - `hasCurveTypeAt_iff_inner_iteratedDerivWithin`,
    `hasCurveTypeAt_iff_span_eq_top`,
    `HasCurveTypeAt.dim_le`,
    `isFiniteTypeCurveOn_iff_exists_hasUniformCurveTypeOn`.
  - `hasCurveTypeAt_comp_continuousLinearEquiv`,
    `hasExactCurveTypeAt_comp_continuousLinearEquiv`,
    `hasCurveTypeAt_comp_affine`,
    `hasExactCurveTypeAt_comp_affine`,
    `hasCurveTypeAt_subset_Icc`,
    `hasExactCurveTypeAt_subset_Icc`.
- **Concrete witnesses**:
  - `momentCurve`, `isSmoothCurveOn_momentCurve`,
    `hasExactCurveTypeAt_momentCurve_zero`,
    `hasUniformCurveTypeOn_momentCurve`.
  - `flatCurve`, `isSmoothCurveOn_flatCurve`,
    `flatCurve_zero_ne_one`,
    `not_isFiniteTypeCurveAt_flatCurve_zero`,
    `not_isFiniteTypeCurveAt_const`,
    `hasUnavoidabilityThreshold_univ`,
    `isAvoidableSet_singleton`.

## Source correspondence

All anchors refer to `main.tex` (Section 1.1):

- Smooth curves, unavoidability with dimensional threshold `ε`, avoidability, and origin necessity
  (Section 1.1, lines 168–175): `IsSmoothCurveOn`, `IsSmoothCurve`,
  `HasUnavoidabilityThreshold`, `IsUnavoidableSet`,
  `IsAvoidableSet`, `isAvoidableSet_iff`,
  `IsUnavoidableSet.zero_mem_of_isClosed`.
- Finite type, type `N`, vanishing of type `N`, curve type at the origin,
  compactness uniformity, span characterization, `d ≤ N`, linear/affine invariances, and moment /
  flat / constant witnesses (Section 1.1, lines 176–215): `HasFuncTypeAt`,
  `HasExactFuncTypeAt`, `IsFiniteTypeFuncOn`,
  `HasUniformFuncTypeOn`, `HasCurveTypeAt`,
  `HasExactCurveTypeAt`, `IsFiniteTypeCurveAt`,
  `IsFiniteTypeCurveOn`, `HasUniformCurveTypeOn`,
  `HasSetCurveTypeAtOrigin`, `HasExactSetCurveTypeAtOrigin`,
  `hasCurveTypeAt_iff_span_eq_top`, `HasCurveTypeAt.dim_le`,
  `momentCurve`, `flatCurve`.

## Formalization Notes

None.
-/

public section

open scoped Pointwise ContDiff Topology ENNReal

open MeasureTheory

namespace Papers.arxiv_2304_02882

/-! ### Internal calculus helpers on compact intervals -/

private lemma iteratedDerivWithin_Icc_eq_of_extension {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b t₀ : ℝ}
    {f G : ℝ → E} (hab : a < b) (hG : ContDiff ℝ ∞ G)
    (hGf : Set.EqOn G f (Set.Icc a b)) (ht₀ : t₀ ∈ Set.Icc a b) (k : ℕ) :
    iteratedDerivWithin k f (Set.Icc a b) t₀ = iteratedDeriv k G t₀ := by
  rw [← iteratedDerivWithin_congr hGf ht₀]
  exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
    (hG.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) ht₀

private lemma iteratedDerivWithin_clm_comp_Icc {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b t₀ : ℝ} (hab : a < b) {f : ℝ → E}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Icc a b))
    (ht₀ : t₀ ∈ Set.Icc a b) (L : E →L[ℝ] F) (k : ℕ) :
    iteratedDerivWithin k (fun t ↦ L (f t)) (Set.Icc a b) t₀ =
      L (iteratedDerivWithin k f (Set.Icc a b) t₀) := by
  have hfk : ContDiffWithinAt ℝ k f (Set.Icc a b) t₀ :=
    (hf t₀ ht₀).of_le (WithTop.coe_le_coe.mpr le_top)
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
  change (iteratedFDerivWithin ℝ k (L ∘ f) (Set.Icc a b) t₀) (fun _ ↦ 1) = _
  rw [L.iteratedFDerivWithin_comp_left hfk (uniqueDiffOn_Icc hab) ht₀ le_rfl]
  rfl

private lemma iteratedDerivWithin_comp_affine_Icc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b c e α β s₀ : ℝ} (hab : a < b) (hce : c < e) {f : ℝ → E}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Icc a b))
    (hsub : ∀ s ∈ Set.Icc c e, α * s + β ∈ Set.Icc a b)
    (hs₀ : s₀ ∈ Set.Icc c e) (k : ℕ) :
    iteratedDerivWithin k (fun s ↦ f (α * s + β)) (Set.Icc c e) s₀ =
      α ^ k • iteratedDerivWithin k f (Set.Icc a b) (α * s₀ + β) := by
  obtain ⟨G, hG, hGf⟩ := TauCeti.exists_smooth_extension_Icc f hf
  have hcomp_eq : Set.EqOn (fun s ↦ G (α * s + β)) (fun s ↦ f (α * s + β)) (Set.Icc c e) :=
    fun s hs ↦ hGf (hsub s hs)
  have hGk : ContDiff ℝ k (fun u ↦ G (u + β)) :=
    (hG.comp (contDiff_id.add contDiff_const)).of_le (WithTop.coe_le_coe.mpr le_top)
  rw [iteratedDerivWithin_Icc_eq_of_extension hce
    (hG.comp ((contDiff_const.mul contDiff_id).add contDiff_const)) hcomp_eq hs₀ k,
    iteratedDerivWithin_Icc_eq_of_extension hab hG hGf (hsub s₀ hs₀) k]
  change iteratedDeriv k (fun s : ℝ ↦ (fun u ↦ G (u + β)) (α * s)) s₀ = _
  rw [iteratedDeriv_comp_const_smul hGk α, iteratedDeriv_comp_add_const]

/-! ### Smooth curves -/

section SmoothCurves

variable {d : ℕ}

/-- `IsSmoothCurveOn Φ a b` states that `[a, b]` is a nondegenerate compact interval (`a < b`) and
`Φ : ℝ → EuclideanSpace ℝ (Fin d)` is smooth (`C^∞`) on `Set.Icc a b`. -/
@[expose] def IsSmoothCurveOn (Φ : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) : Prop :=
  a < b ∧ ContDiffOn ℝ (⊤ : ℕ∞) Φ (Set.Icc a b)

theorem isSmoothCurveOn_def (Φ : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    IsSmoothCurveOn Φ a b = (a < b ∧ ContDiffOn ℝ (⊤ : ℕ∞) Φ (Set.Icc a b)) := rfl

@[simp, grind =]
theorem isSmoothCurveOn_iff {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ} :
    IsSmoothCurveOn Φ a b ↔ a < b ∧ ContDiffOn ℝ (⊤ : ℕ∞) Φ (Set.Icc a b) := Iff.rfl

/-- Strict endpoint inequality `a < b` for a smooth curve on `[a, b]`. -/
theorem IsSmoothCurveOn.lt {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (h : IsSmoothCurveOn Φ a b) : a < b := h.1

/-- Non-strict endpoint inequality `a ≤ b` for a smooth curve on `[a, b]`. -/
theorem IsSmoothCurveOn.le {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (h : IsSmoothCurveOn Φ a b) : a ≤ b := h.1.le

/-- `C^∞` regularity of `Φ` on `Set.Icc a b`. -/
theorem IsSmoothCurveOn.contDiffOn {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (h : IsSmoothCurveOn Φ a b) : ContDiffOn ℝ (⊤ : ℕ∞) Φ (Set.Icc a b) := h.2

/-- Continuity of `Φ` on `Set.Icc a b`. -/
theorem IsSmoothCurveOn.continuousOn {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (h : IsSmoothCurveOn Φ a b) : ContinuousOn Φ (Set.Icc a b) := h.2.continuousOn

/-- Unique differentiability of the domain `Set.Icc a b` of a smooth curve. -/
theorem IsSmoothCurveOn.uniqueDiffOn {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (h : IsSmoothCurveOn Φ a b) : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc h.1

/-- Nonemptiness of the compact interval `Set.Icc a b` for a smooth curve. -/
theorem IsSmoothCurveOn.nonempty_Icc {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (h : IsSmoothCurveOn Φ a b) : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr h.1.le

/-- The image `Φ '' Set.Icc a b` of a smooth curve on `[a, b]` is compact. -/
theorem IsSmoothCurveOn.isCompact_image {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (h : IsSmoothCurveOn Φ a b) : IsCompact (Φ '' Set.Icc a b) :=
  isCompact_Icc.image_of_continuousOn h.continuousOn

/-- The image `Φ '' Set.Icc a b` of a smooth curve on `[a, b]` is closed. -/
theorem IsSmoothCurveOn.isClosed_image {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (h : IsSmoothCurveOn Φ a b) : IsClosed (Φ '' Set.Icc a b) :=
  h.isCompact_image.isClosed

/-- The image `Φ '' Set.Icc a b` of a smooth curve on `[a, b]` is nonempty. -/
theorem IsSmoothCurveOn.image_nonempty {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (h : IsSmoothCurveOn Φ a b) : (Φ '' Set.Icc a b).Nonempty :=
  h.nonempty_Icc.image Φ

/-- A subset `Γ ⊆ EuclideanSpace ℝ (Fin d)` is a smooth curve if it is the image of some
nondegenerate compact interval `[a, b]` under a `C^∞` map. -/
@[expose] def IsSmoothCurve (Γ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (Φ : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ), IsSmoothCurveOn Φ a b ∧ Γ = Φ '' Set.Icc a b

theorem isSmoothCurve_def (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    IsSmoothCurve Γ =
      ∃ (Φ : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ),
        IsSmoothCurveOn Φ a b ∧ Γ = Φ '' Set.Icc a b := rfl

@[simp, grind =]
theorem isSmoothCurve_iff {Γ : Set (EuclideanSpace ℝ (Fin d))} :
    IsSmoothCurve Γ ↔
      ∃ (Φ : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ),
        IsSmoothCurveOn Φ a b ∧ Γ = Φ '' Set.Icc a b := Iff.rfl

/-- Every smooth curve in `EuclideanSpace ℝ (Fin d)` is compact. -/
theorem IsSmoothCurve.isCompact {Γ : Set (EuclideanSpace ℝ (Fin d))} (h : IsSmoothCurve Γ) :
    IsCompact Γ := by
  rcases h with ⟨Φ, a, b, hΦ, rfl⟩
  exact hΦ.isCompact_image

/-- Every smooth curve in `EuclideanSpace ℝ (Fin d)` is closed. -/
theorem IsSmoothCurve.isClosed {Γ : Set (EuclideanSpace ℝ (Fin d))} (h : IsSmoothCurve Γ) :
    IsClosed Γ :=
  h.isCompact.isClosed

/-- Every smooth curve in `EuclideanSpace ℝ (Fin d)` is nonempty. -/
theorem IsSmoothCurve.nonempty {Γ : Set (EuclideanSpace ℝ (Fin d))} (h : IsSmoothCurve Γ) :
    Γ.Nonempty := by
  rcases h with ⟨Φ, a, b, hΦ, rfl⟩
  exact hΦ.image_nonempty

end SmoothCurves

/-! ### Unavoidability, avoidability, and origin necessity -/

section Unavoidability

variable {d : ℕ}

/-- `HasUnavoidabilityThreshold Γ ε` states that `ε > 0` and every measurable subset
`K ⊆ EuclideanSpace ℝ (Fin d)` of Hausdorff dimension strictly exceeding `d - ε` has difference
set `K - K` meeting `Γ \ {0}`. -/
@[expose] def HasUnavoidabilityThreshold (Γ : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ K : Set (EuclideanSpace ℝ (Fin d)),
    MeasurableSet K → (d : ℝ) - ε < (dimH K).toReal → ((Γ \ {0}) ∩ (K - K)).Nonempty

theorem hasUnavoidabilityThreshold_def (Γ : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    HasUnavoidabilityThreshold Γ ε =
      (0 < ε ∧ ∀ K : Set (EuclideanSpace ℝ (Fin d)),
        MeasurableSet K → (d : ℝ) - ε < (dimH K).toReal → ((Γ \ {0}) ∩ (K - K)).Nonempty) := rfl

@[simp, grind =]
theorem hasUnavoidabilityThreshold_iff {Γ : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ} :
    HasUnavoidabilityThreshold Γ ε ↔
      0 < ε ∧ ∀ K : Set (EuclideanSpace ℝ (Fin d)),
        MeasurableSet K → (d : ℝ) - ε < (dimH K).toReal → ((Γ \ {0}) ∩ (K - K)).Nonempty :=
  Iff.rfl

/-- Decreasing a positive unavoidability threshold `ε` to `0 < ε' ≤ ε` preserves unavoidability. -/
theorem HasUnavoidabilityThreshold.mono_eps {Γ : Set (EuclideanSpace ℝ (Fin d))} {ε ε' : ℝ}
    (h : HasUnavoidabilityThreshold Γ ε) (hε'0 : 0 < ε') (hε' : ε' ≤ ε) :
    HasUnavoidabilityThreshold Γ ε' :=
  ⟨hε'0, fun K hK hdim ↦ h.2 K hK (by linarith)⟩

/-- Enlarging the target set `Γ₁ ⊆ Γ₂` preserves any unavoidability threshold. -/
theorem HasUnavoidabilityThreshold.mono_set {Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    (h : HasUnavoidabilityThreshold Γ₁ ε) (hΓ : Γ₁ ⊆ Γ₂) :
    HasUnavoidabilityThreshold Γ₂ ε :=
  ⟨h.1, fun K hK hdim ↦ (h.2 K hK hdim).mono
    (Set.inter_subset_inter_left _ (Set.sdiff_subset_sdiff_left hΓ))⟩

/-- Any unavoidability threshold `ε` for a subset of `EuclideanSpace ℝ (Fin d)` satisfies
`ε ≤ d`, as witnessed by testing the singleton `K = {0}`. -/
theorem HasUnavoidabilityThreshold.le_dim {Γ : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    (h : HasUnavoidabilityThreshold Γ ε) : ε ≤ (d : ℝ) := by
  by_contra hlt
  have hdim : (d : ℝ) - ε < (dimH ({(0 : EuclideanSpace ℝ (Fin d))} : Set _)).toReal := by
    simp only [dimH_singleton, ENNReal.toReal_zero]
    linarith
  obtain ⟨x, hxΓ, hxK⟩ := h.2 {0} (measurableSet_singleton 0) hdim
  rw [Set.singleton_sub_singleton, sub_self, Set.mem_singleton_iff] at hxK
  exact hxΓ.2 (Set.mem_singleton_iff.mpr hxK)

/-- Characterization of `HasUnavoidabilityThreshold` directly in `ℝ≥0∞` via
`ENNReal.ofReal (d - ε) < dimH K` together with `0 < ε ≤ d`. -/
theorem hasUnavoidabilityThreshold_iff_ofReal {Γ : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ} :
    HasUnavoidabilityThreshold Γ ε ↔
      0 < ε ∧ ε ≤ (d : ℝ) ∧ ∀ K : Set (EuclideanSpace ℝ (Fin d)),
        MeasurableSet K → ENNReal.ofReal ((d : ℝ) - ε) < dimH K →
          ((Γ \ {0}) ∩ (K - K)).Nonempty := by
  constructor
  · intro h
    refine ⟨h.1, h.le_dim, fun K hK hdim ↦ h.2 K hK ?_⟩
    exact (ENNReal.ofReal_lt_iff_lt_toReal (sub_nonneg.mpr h.le_dim)
      (Real.dimH_ne_top K)).mp hdim
  · rintro ⟨hε0, hεd, h⟩
    refine ⟨hε0, fun K hK hdim ↦ h K hK ?_⟩
    exact (ENNReal.ofReal_lt_iff_lt_toReal (sub_nonneg.mpr hεd)
      (Real.dimH_ne_top K)).mpr hdim

/-- A set `Γ ⊆ EuclideanSpace ℝ (Fin d)` is unavoidable if it admits some positive dimensional
threshold `ε` satisfying `HasUnavoidabilityThreshold Γ ε`. -/
@[expose] def IsUnavoidableSet (Γ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ ε : ℝ, HasUnavoidabilityThreshold Γ ε

theorem isUnavoidableSet_def (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    IsUnavoidableSet Γ = ∃ ε : ℝ, HasUnavoidabilityThreshold Γ ε := rfl

@[simp, grind =]
theorem isUnavoidableSet_iff {Γ : Set (EuclideanSpace ℝ (Fin d))} :
    IsUnavoidableSet Γ ↔ ∃ ε : ℝ, HasUnavoidabilityThreshold Γ ε := Iff.rfl

/-- A set `Γ ⊆ EuclideanSpace ℝ (Fin d)` is avoidable if it is not unavoidable. -/
@[expose] def IsAvoidableSet (Γ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ¬ IsUnavoidableSet Γ

theorem isAvoidableSet_def (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    IsAvoidableSet Γ = ¬ IsUnavoidableSet Γ := rfl

@[simp, grind =]
theorem isAvoidableSet_iff_not_isUnavoidableSet {Γ : Set (EuclideanSpace ℝ (Fin d))} :
    IsAvoidableSet Γ ↔ ¬ IsUnavoidableSet Γ := Iff.rfl

/-- Strict Hausdorff-dimension characterization of avoidability: `Γ` is avoidable iff for every
`s < d` there exists a measurable set `K` with `(dimH K).toReal > s` such that `K - K` avoids
`Γ \ {0}`. -/
theorem isAvoidableSet_iff_lt {Γ : Set (EuclideanSpace ℝ (Fin d))} :
    IsAvoidableSet Γ ↔
      ∀ s < (d : ℝ), ∃ K : Set (EuclideanSpace ℝ (Fin d)),
        MeasurableSet K ∧ s < (dimH K).toReal ∧ Disjoint (Γ \ {0}) (K - K) := by
  simp only [isAvoidableSet_iff_not_isUnavoidableSet, isUnavoidableSet_iff,
    hasUnavoidabilityThreshold_iff, not_exists, not_and, not_forall, Set.not_nonempty_iff_eq_empty,
    ← Set.disjoint_iff_inter_eq_empty]
  constructor
  · intro h s hs
    obtain ⟨K, hKm, hKdim, hKdisj⟩ := h (((d : ℝ) - s) / 2) (by linarith)
    exact ⟨K, hKm, by linarith, hKdisj⟩
  · intro h ε hε
    obtain ⟨K, hKm, hKdim, hKdisj⟩ := h ((d : ℝ) - ε) (by linarith)
    exact ⟨K, hKm, hKdim, hKdisj⟩

/-- Non-strict Hausdorff-dimension characterization of avoidability: `Γ` is avoidable iff for
every `s < d` there exists a measurable set `K` with `(dimH K).toReal ≥ s` such that `K - K`
avoids `Γ \ {0}`. -/
theorem isAvoidableSet_iff {Γ : Set (EuclideanSpace ℝ (Fin d))} :
    IsAvoidableSet Γ ↔
      ∀ s < (d : ℝ), ∃ K : Set (EuclideanSpace ℝ (Fin d)),
        MeasurableSet K ∧ s ≤ (dimH K).toReal ∧ Disjoint (Γ \ {0}) (K - K) := by
  rw [isAvoidableSet_iff_lt]
  constructor
  · intro h s hs
    obtain ⟨K, hKm, hKdim, hKdisj⟩ := h s hs
    exact ⟨K, hKm, hKdim.le, hKdisj⟩
  · intro h s hs
    obtain ⟨K, hKm, hKdim, hKdisj⟩ := h ((s + (d : ℝ)) / 2) (by linarith)
    exact ⟨K, hKm, by linarith, hKdisj⟩

/-- Every closed unavoidable subset of `EuclideanSpace ℝ (Fin d)` must contain the origin. -/
theorem IsUnavoidableSet.zero_mem_of_isClosed {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsUnavoidableSet Γ) (hclosed : IsClosed Γ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ Γ := by
  by_contra h0
  rcases hΓ with ⟨ε, hε0, hε⟩
  obtain ⟨δ, hδ0, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl 0 h0
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (δ / 3)
  have hKopen : (interior K).Nonempty := by
    rw [Metric.isOpen_ball.interior_eq]
    exact Metric.nonempty_ball.mpr (by positivity)
  have hKdim : (d : ℝ) - ε < (dimH K).toReal := by
    rw [Real.dimH_of_nonempty_interior hKopen, finrank_euclideanSpace_fin, ENNReal.toReal_natCast]
    linarith
  obtain ⟨γ, hγΓ, hγK⟩ := hε K measurableSet_ball hKdim
  rcases Set.mem_sub.mp hγK with ⟨x, hx, y, hy, rfl⟩
  have hxy : x - y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ := by
    rw [Metric.mem_ball, dist_zero_right]
    have hx' : ‖x‖ < δ / 3 := by simpa [K, Metric.mem_ball, dist_zero_right] using hx
    have hy' : ‖y‖ < δ / 3 := by simpa [K, Metric.mem_ball, dist_zero_right] using hy
    linarith [norm_sub_le x y]
  exact hball hxy hγΓ.1

/-- If the image of a smooth curve `Φ` on `[a, b]` is unavoidable, then `0 ∈ Φ '' Set.Icc a b`. -/
theorem IsUnavoidableSet.zero_mem_image_of_isSmoothCurveOn
    {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (hΦ : IsSmoothCurveOn Φ a b) (hunav : IsUnavoidableSet (Φ '' Set.Icc a b)) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ Φ '' Set.Icc a b :=
  hunav.zero_mem_of_isClosed hΦ.isClosed_image

/-- Every unavoidable smooth curve contains the origin. -/
theorem IsSmoothCurve.zero_mem_of_isUnavoidableSet {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsSmoothCurve Γ) (hunav : IsUnavoidableSet Γ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ Γ :=
  hunav.zero_mem_of_isClosed hΓ.isClosed

end Unavoidability

/-! ### Scalar function type and compactness equivalence -/

section FuncType

/-- `HasFuncTypeAt f a b t₀ N` states that at least one iterated derivative of `f` within
`Set.Icc a b` of order `k ∈ {1, ..., N}` is nonzero at `t₀`. -/
@[expose] def HasFuncTypeAt (f : ℝ → ℝ) (a b t₀ : ℝ) (N : ℕ) : Prop :=
  ∃ k ∈ Finset.Icc 1 N, iteratedDerivWithin k f (Set.Icc a b) t₀ ≠ 0

theorem hasFuncTypeAt_def (f : ℝ → ℝ) (a b t₀ : ℝ) (N : ℕ) :
    HasFuncTypeAt f a b t₀ N =
      ∃ k ∈ Finset.Icc 1 N, iteratedDerivWithin k f (Set.Icc a b) t₀ ≠ 0 := rfl

@[simp, grind =]
theorem hasFuncTypeAt_iff {f : ℝ → ℝ} {a b t₀ : ℝ} {N : ℕ} :
    HasFuncTypeAt f a b t₀ N ↔
      ∃ k ∈ Finset.Icc 1 N, iteratedDerivWithin k f (Set.Icc a b) t₀ ≠ 0 := Iff.rfl

/-- Any function type bound `N` at a point satisfies `1 ≤ N`. -/
theorem HasFuncTypeAt.one_le {f : ℝ → ℝ} {a b t₀ : ℝ} {N : ℕ}
    (h : HasFuncTypeAt f a b t₀ N) : 1 ≤ N := by
  rcases h with ⟨k, hk, _⟩
  exact (Finset.mem_Icc.mp hk).1.trans (Finset.mem_Icc.mp hk).2

/-- Monotonicity of `HasFuncTypeAt` in the derivative order bound `N`. -/
theorem HasFuncTypeAt.mono {f : ℝ → ℝ} {a b t₀ : ℝ} {M N : ℕ}
    (h : HasFuncTypeAt f a b t₀ M) (hMN : M ≤ N) : HasFuncTypeAt f a b t₀ N := by
  rcases h with ⟨k, hk, hne⟩
  exact ⟨k, Finset.Icc_subset_Icc_right hMN hk, hne⟩

/-- `HasExactFuncTypeAt f a b t₀ N` states that `N ≥ 1` is the exact order of the first
nonvanishing derivative of `f` within `Set.Icc a b` at `t₀`. -/
@[expose] def HasExactFuncTypeAt (f : ℝ → ℝ) (a b t₀ : ℝ) (N : ℕ) : Prop :=
  1 ≤ N ∧ iteratedDerivWithin N f (Set.Icc a b) t₀ ≠ 0 ∧
    ∀ k ∈ Finset.Ico 1 N, iteratedDerivWithin k f (Set.Icc a b) t₀ = 0

theorem hasExactFuncTypeAt_def (f : ℝ → ℝ) (a b t₀ : ℝ) (N : ℕ) :
    HasExactFuncTypeAt f a b t₀ N =
      (1 ≤ N ∧ iteratedDerivWithin N f (Set.Icc a b) t₀ ≠ 0 ∧
        ∀ k ∈ Finset.Ico 1 N, iteratedDerivWithin k f (Set.Icc a b) t₀ = 0) := rfl

@[simp, grind =]
theorem hasExactFuncTypeAt_iff {f : ℝ → ℝ} {a b t₀ : ℝ} {N : ℕ} :
    HasExactFuncTypeAt f a b t₀ N ↔
      1 ≤ N ∧ iteratedDerivWithin N f (Set.Icc a b) t₀ ≠ 0 ∧
        ∀ k ∈ Finset.Ico 1 N, iteratedDerivWithin k f (Set.Icc a b) t₀ = 0 := Iff.rfl

/-- Exact function type `N` implies `HasFuncTypeAt` of order `N`. -/
theorem HasExactFuncTypeAt.hasFuncTypeAt {f : ℝ → ℝ} {a b t₀ : ℝ} {N : ℕ}
    (h : HasExactFuncTypeAt f a b t₀ N) : HasFuncTypeAt f a b t₀ N :=
  ⟨N, Finset.mem_Icc.mpr ⟨h.1, le_rfl⟩, h.2.1⟩

/-- `HasExactFuncTypeAt f a b t₀ N` holds iff `N` is the smallest integer satisfying
`HasFuncTypeAt f a b t₀ N`. -/
theorem hasExactFuncTypeAt_iff_least {f : ℝ → ℝ} {a b t₀ : ℝ} {N : ℕ} :
    HasExactFuncTypeAt f a b t₀ N ↔
      HasFuncTypeAt f a b t₀ N ∧ ∀ M < N, ¬ HasFuncTypeAt f a b t₀ M := by
  constructor
  · intro h
    refine ⟨h.hasFuncTypeAt, fun M hMN ⟨k, hk, hne⟩ ↦ ?_⟩
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkM⟩
    exact hne (h.2.2 k (Finset.mem_Ico.mpr ⟨hk1, hkM.trans_lt hMN⟩))
  · rintro ⟨⟨k, hk, hne⟩, hmin⟩
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    have hk_eq : k = N := by
      by_contra hne_k
      exact hmin k (lt_of_le_of_ne hkN hne_k) ⟨k, Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩, hne⟩
    subst hk_eq
    refine ⟨hk1, hne, fun j hj ↦ ?_⟩
    rcases Finset.mem_Ico.mp hj with ⟨hj1, hjN⟩
    by_contra hj_ne
    exact hmin j hjN ⟨j, Finset.mem_Icc.mpr ⟨hj1, le_rfl⟩, hj_ne⟩

/-- Uniqueness of the exact function type `N` at `t₀`. -/
theorem HasExactFuncTypeAt.unique {f : ℝ → ℝ} {a b t₀ : ℝ} {M N : ℕ}
    (hM : HasExactFuncTypeAt f a b t₀ M) (hN : HasExactFuncTypeAt f a b t₀ N) : M = N := by
  rw [hasExactFuncTypeAt_iff_least] at hM hN
  rcases lt_trichotomy M N with hlt | rfl | hgt
  · exact absurd hM.1 (hN.2 M hlt)
  · rfl
  · exact absurd hN.1 (hM.2 N hgt)

/-- Existence of some function type bound at `t₀` implies existence of an exact function type
`N ≤ M`. -/
theorem HasFuncTypeAt.exists_hasExactFuncTypeAt {f : ℝ → ℝ} {a b t₀ : ℝ} {M : ℕ}
    (h : HasFuncTypeAt f a b t₀ M) :
    ∃ N ≤ M, HasExactFuncTypeAt f a b t₀ N := by
  classical
  have hex : ∃ N, HasFuncTypeAt f a b t₀ N := ⟨M, h⟩
  refine ⟨Nat.find hex, Nat.find_min' hex h, ?_⟩
  rw [hasExactFuncTypeAt_iff_least]
  exact ⟨Nat.find_spec hex, fun K hK ↦ Nat.find_min hex hK⟩

/-- `IsFiniteTypeFuncOn f a b` states that `f` is of finite type at every point of `Set.Icc a b`. -/
@[expose] def IsFiniteTypeFuncOn (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ t₀ ∈ Set.Icc a b, ∃ N : ℕ, HasFuncTypeAt f a b t₀ N

theorem isFiniteTypeFuncOn_def (f : ℝ → ℝ) (a b : ℝ) :
    IsFiniteTypeFuncOn f a b = ∀ t₀ ∈ Set.Icc a b, ∃ N : ℕ, HasFuncTypeAt f a b t₀ N := rfl

@[simp, grind =]
theorem isFiniteTypeFuncOn_iff {f : ℝ → ℝ} {a b : ℝ} :
    IsFiniteTypeFuncOn f a b ↔ ∀ t₀ ∈ Set.Icc a b, ∃ N : ℕ, HasFuncTypeAt f a b t₀ N := Iff.rfl

/-- `HasUniformFuncTypeOn f a b N` states that `1 ≤ N` and `f` has type at most `N` at every point
of `Set.Icc a b`. -/
@[expose] def HasUniformFuncTypeOn (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) : Prop :=
  1 ≤ N ∧ ∀ t₀ ∈ Set.Icc a b, HasFuncTypeAt f a b t₀ N

theorem hasUniformFuncTypeOn_def (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    HasUniformFuncTypeOn f a b N =
      (1 ≤ N ∧ ∀ t₀ ∈ Set.Icc a b, HasFuncTypeAt f a b t₀ N) := rfl

@[simp, grind =]
theorem hasUniformFuncTypeOn_iff {f : ℝ → ℝ} {a b : ℝ} {N : ℕ} :
    HasUniformFuncTypeOn f a b N ↔
      1 ≤ N ∧ ∀ t₀ ∈ Set.Icc a b, HasFuncTypeAt f a b t₀ N := Iff.rfl

/-- On a nondegenerate compact interval `[a, b]`, a `C^∞` scalar function is pointwise of finite
type iff it has a uniform finite type `N` across `[a, b]`. -/
theorem isFiniteTypeFuncOn_iff_exists_hasUniformFuncTypeOn {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Icc a b)) :
    IsFiniteTypeFuncOn f a b ↔ ∃ N : ℕ, HasUniformFuncTypeOn f a b N := by
  constructor
  · intro h
    have hlocal : ∀ t₀ : Set.Icc a b, ∃ (k : ℕ) (δ : ℝ),
        1 ≤ k ∧ 0 < δ ∧ ∀ t ∈ Set.Icc a b, t ∈ Metric.ball (t₀ : ℝ) δ →
          iteratedDerivWithin k f (Set.Icc a b) t ≠ 0 := by
      rintro ⟨t₀, ht₀⟩
      obtain ⟨N, k, hk, hne⟩ := h t₀ ht₀
      have hcont : ContinuousOn (iteratedDerivWithin k f (Set.Icc a b)) (Set.Icc a b) :=
        hf.continuousOn_iteratedDerivWithin (WithTop.coe_le_coe.mpr le_top) (uniqueDiffOn_Icc hab)
      obtain ⟨δ, hδ0, hδ⟩ :=
        Metric.continuousWithinAt_iff.mp (hcont t₀ ht₀) _ (abs_pos.mpr hne)
      refine ⟨k, δ, (Finset.mem_Icc.mp hk).1, hδ0, fun t ht htb hzero ↦ ?_⟩
      have hlt := hδ ht htb
      rw [Real.dist_eq, hzero, zero_sub, abs_neg] at hlt
      exact lt_irrefl _ hlt
    choose k δ hk1 hδ0 hδ using hlocal
    obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover
      (fun x : Set.Icc a b ↦ Metric.ball (x : ℝ) (δ x))
      (fun _ ↦ Metric.isOpen_ball)
      (fun t ht ↦ Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hδ0 ⟨t, ht⟩)⟩)
    refine ⟨max 1 (s.sup k), le_max_left _ _, fun t ht ↦ ?_⟩
    obtain ⟨x, hxs, htx⟩ := Set.mem_iUnion₂.mp (hs ht)
    exact ⟨k x, Finset.mem_Icc.mpr ⟨hk1 x, (Finset.le_sup hxs).trans (le_max_right _ _)⟩,
      hδ x t ht htx⟩
  · rintro ⟨N, _, hN⟩ t₀ ht₀
    exact ⟨N, hN t₀ ht₀⟩

end FuncType

/-! ### Vector curve type, span characterization, and invariances -/

section CurveType

variable {d : ℕ}

/-- `HasCurveTypeAt Φ a b t₀ N` states that `1 ≤ N` and for every nonzero vector
`u : EuclideanSpace ℝ (Fin d)`, the scalar projection `t ↦ inner ℝ (Φ t - Φ t₀) u` has function
type at most `N` on `[a, b]` at `t₀`. -/
@[expose] def HasCurveTypeAt (Φ : ℝ → EuclideanSpace ℝ (Fin d)) (a b t₀ : ℝ) (N : ℕ) : Prop :=
  1 ≤ N ∧ ∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 →
    HasFuncTypeAt (fun t ↦ inner ℝ (Φ t - Φ t₀) u) a b t₀ N

theorem hasCurveTypeAt_def (Φ : ℝ → EuclideanSpace ℝ (Fin d)) (a b t₀ : ℝ) (N : ℕ) :
    HasCurveTypeAt Φ a b t₀ N =
      (1 ≤ N ∧ ∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 →
        HasFuncTypeAt (fun t ↦ inner ℝ (Φ t - Φ t₀) u) a b t₀ N) := rfl

@[simp, grind =]
theorem hasCurveTypeAt_iff {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b t₀ : ℝ} {N : ℕ} :
    HasCurveTypeAt Φ a b t₀ N ↔
      1 ≤ N ∧ ∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 →
        HasFuncTypeAt (fun t ↦ inner ℝ (Φ t - Φ t₀) u) a b t₀ N := Iff.rfl

/-- Monotonicity of `HasCurveTypeAt` in the derivative order bound `N`. -/
theorem HasCurveTypeAt.mono {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b t₀ : ℝ} {M N : ℕ}
    (h : HasCurveTypeAt Φ a b t₀ M) (hMN : M ≤ N) : HasCurveTypeAt Φ a b t₀ N :=
  ⟨h.1.trans hMN, fun u hu ↦ (h.2 u hu).mono hMN⟩

/-- `HasExactCurveTypeAt Φ a b t₀ N` states that `N` is the smallest positive integer satisfying
`HasCurveTypeAt Φ a b t₀ N`. -/
@[expose] def HasExactCurveTypeAt (Φ : ℝ → EuclideanSpace ℝ (Fin d)) (a b t₀ : ℝ) (N : ℕ) : Prop :=
  HasCurveTypeAt Φ a b t₀ N ∧ ∀ M < N, ¬ HasCurveTypeAt Φ a b t₀ M

theorem hasExactCurveTypeAt_def (Φ : ℝ → EuclideanSpace ℝ (Fin d)) (a b t₀ : ℝ) (N : ℕ) :
    HasExactCurveTypeAt Φ a b t₀ N =
      (HasCurveTypeAt Φ a b t₀ N ∧ ∀ M < N, ¬ HasCurveTypeAt Φ a b t₀ M) := rfl

@[simp, grind =]
theorem hasExactCurveTypeAt_iff {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b t₀ : ℝ} {N : ℕ} :
    HasExactCurveTypeAt Φ a b t₀ N ↔
      HasCurveTypeAt Φ a b t₀ N ∧ ∀ M < N, ¬ HasCurveTypeAt Φ a b t₀ M := Iff.rfl

/-- Uniqueness of the exact curve type `N` at `t₀`. -/
theorem HasExactCurveTypeAt.unique {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b t₀ : ℝ} {M N : ℕ}
    (hM : HasExactCurveTypeAt Φ a b t₀ M) (hN : HasExactCurveTypeAt Φ a b t₀ N) : M = N := by
  rcases lt_trichotomy M N with hlt | rfl | hgt
  · exact absurd hM.1 (hN.2 M hlt)
  · rfl
  · exact absurd hN.1 (hM.2 N hgt)

/-- Existence of a curve type bound `M` implies existence of an exact curve type `N ≤ M`. -/
theorem HasCurveTypeAt.exists_hasExactCurveTypeAt {Φ : ℝ → EuclideanSpace ℝ (Fin d)}
    {a b t₀ : ℝ} {M : ℕ} (h : HasCurveTypeAt Φ a b t₀ M) :
    ∃ N ≤ M, HasExactCurveTypeAt Φ a b t₀ N := by
  classical
  have hex : ∃ N, HasCurveTypeAt Φ a b t₀ N := ⟨M, h⟩
  exact ⟨Nat.find hex, Nat.find_min' hex h, Nat.find_spec hex, fun K hK ↦ Nat.find_min hex hK⟩

/-- `IsFiniteTypeCurveAt Φ a b t₀` states that `Φ` has some finite curve type `N` at `t₀`. -/
@[expose] def IsFiniteTypeCurveAt (Φ : ℝ → EuclideanSpace ℝ (Fin d)) (a b t₀ : ℝ) : Prop :=
  ∃ N : ℕ, HasCurveTypeAt Φ a b t₀ N

theorem isFiniteTypeCurveAt_def (Φ : ℝ → EuclideanSpace ℝ (Fin d)) (a b t₀ : ℝ) :
    IsFiniteTypeCurveAt Φ a b t₀ = ∃ N : ℕ, HasCurveTypeAt Φ a b t₀ N := rfl

@[simp, grind =]
theorem isFiniteTypeCurveAt_iff {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b t₀ : ℝ} :
    IsFiniteTypeCurveAt Φ a b t₀ ↔ ∃ N : ℕ, HasCurveTypeAt Φ a b t₀ N := Iff.rfl

/-- `IsFiniteTypeCurveOn Φ a b` states that `Φ` is of finite curve type at every point of
`Set.Icc a b`. -/
@[expose] def IsFiniteTypeCurveOn (Φ : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) : Prop :=
  ∀ t₀ ∈ Set.Icc a b, IsFiniteTypeCurveAt Φ a b t₀

theorem isFiniteTypeCurveOn_def (Φ : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    IsFiniteTypeCurveOn Φ a b = ∀ t₀ ∈ Set.Icc a b, IsFiniteTypeCurveAt Φ a b t₀ := rfl

@[simp, grind =]
theorem isFiniteTypeCurveOn_iff {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ} :
    IsFiniteTypeCurveOn Φ a b ↔ ∀ t₀ ∈ Set.Icc a b, IsFiniteTypeCurveAt Φ a b t₀ := Iff.rfl

/-- `HasUniformCurveTypeOn Φ a b N` states that `1 ≤ N` and `Φ` has curve type at most `N` at
every point of `Set.Icc a b`. -/
@[expose] def HasUniformCurveTypeOn (Φ : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) (N : ℕ) : Prop :=
  1 ≤ N ∧ ∀ t₀ ∈ Set.Icc a b, HasCurveTypeAt Φ a b t₀ N

theorem hasUniformCurveTypeOn_def (Φ : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) (N : ℕ) :
    HasUniformCurveTypeOn Φ a b N =
      (1 ≤ N ∧ ∀ t₀ ∈ Set.Icc a b, HasCurveTypeAt Φ a b t₀ N) := rfl

@[simp, grind =]
theorem hasUniformCurveTypeOn_iff {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ} {N : ℕ} :
    HasUniformCurveTypeOn Φ a b N ↔
      1 ≤ N ∧ ∀ t₀ ∈ Set.Icc a b, HasCurveTypeAt Φ a b t₀ N := Iff.rfl

/-- A set `Γ ⊆ EuclideanSpace ℝ (Fin d)` has curve type at most `N` at the origin if `Γ` contains
the image of a smooth curve `Φ` on `[a, b]` vanishing at some `t₀ ∈ [a, b]` with curve type at
most `N` at `t₀`. -/
@[expose] def HasSetCurveTypeAtOrigin (Γ : Set (EuclideanSpace ℝ (Fin d))) (N : ℕ) : Prop :=
  ∃ (Φ : ℝ → EuclideanSpace ℝ (Fin d)) (a b t₀ : ℝ),
    IsSmoothCurveOn Φ a b ∧ t₀ ∈ Set.Icc a b ∧ Φ t₀ = 0 ∧
      HasCurveTypeAt Φ a b t₀ N ∧ Φ '' Set.Icc a b ⊆ Γ

theorem hasSetCurveTypeAtOrigin_def (Γ : Set (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    HasSetCurveTypeAtOrigin Γ N =
      ∃ (Φ : ℝ → EuclideanSpace ℝ (Fin d)) (a b t₀ : ℝ),
        IsSmoothCurveOn Φ a b ∧ t₀ ∈ Set.Icc a b ∧ Φ t₀ = 0 ∧
          HasCurveTypeAt Φ a b t₀ N ∧ Φ '' Set.Icc a b ⊆ Γ := rfl

@[simp, grind =]
theorem hasSetCurveTypeAtOrigin_iff {Γ : Set (EuclideanSpace ℝ (Fin d))} {N : ℕ} :
    HasSetCurveTypeAtOrigin Γ N ↔
      ∃ (Φ : ℝ → EuclideanSpace ℝ (Fin d)) (a b t₀ : ℝ),
        IsSmoothCurveOn Φ a b ∧ t₀ ∈ Set.Icc a b ∧ Φ t₀ = 0 ∧
          HasCurveTypeAt Φ a b t₀ N ∧ Φ '' Set.Icc a b ⊆ Γ := Iff.rfl

/-- `HasExactSetCurveTypeAtOrigin Γ N` states that `N` is the smallest integer for which `Γ`
contains a smooth arc through the origin of type at most `N` (equivalently, exact type `N`). -/
@[expose] def HasExactSetCurveTypeAtOrigin (Γ : Set (EuclideanSpace ℝ (Fin d))) (N : ℕ) : Prop :=
  HasSetCurveTypeAtOrigin Γ N ∧ ∀ M < N, ¬ HasSetCurveTypeAtOrigin Γ M

theorem hasExactSetCurveTypeAtOrigin_def (Γ : Set (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    HasExactSetCurveTypeAtOrigin Γ N =
      (HasSetCurveTypeAtOrigin Γ N ∧ ∀ M < N, ¬ HasSetCurveTypeAtOrigin Γ M) := rfl

@[simp, grind =]
theorem hasExactSetCurveTypeAtOrigin_iff {Γ : Set (EuclideanSpace ℝ (Fin d))} {N : ℕ} :
    HasExactSetCurveTypeAtOrigin Γ N ↔
      HasSetCurveTypeAtOrigin Γ N ∧ ∀ M < N, ¬ HasSetCurveTypeAtOrigin Γ M := Iff.rfl

/-- `IsFiniteTypeSetAtOrigin Γ` states that `Γ` contains a smooth curve arc vanishing of finite
type at the origin. -/
@[expose] def IsFiniteTypeSetAtOrigin (Γ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ N : ℕ, HasSetCurveTypeAtOrigin Γ N

theorem isFiniteTypeSetAtOrigin_def (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    IsFiniteTypeSetAtOrigin Γ = ∃ N : ℕ, HasSetCurveTypeAtOrigin Γ N := rfl

@[simp, grind =]
theorem isFiniteTypeSetAtOrigin_iff {Γ : Set (EuclideanSpace ℝ (Fin d))} :
    IsFiniteTypeSetAtOrigin Γ ↔ ∃ N : ℕ, HasSetCurveTypeAtOrigin Γ N := Iff.rfl

/-- Coordinate projection commutes with `iteratedDerivWithin` on `Set.Icc a b` for smooth curves. -/
theorem IsSmoothCurveOn.iteratedDerivWithin_proj {Φ : ℝ → EuclideanSpace ℝ (Fin d)}
    {a b t₀ : ℝ} (hΦ : IsSmoothCurveOn Φ a b) (ht₀ : t₀ ∈ Set.Icc a b) (k : ℕ) (i : Fin d) :
    iteratedDerivWithin k (fun t ↦ Φ t i) (Set.Icc a b) t₀ =
      iteratedDerivWithin k Φ (Set.Icc a b) t₀ i :=
  iteratedDerivWithin_clm_comp_Icc hΦ.lt hΦ.contDiffOn ht₀ (EuclideanSpace.proj i) k

/-- For `1 ≤ k`, differentiating `t ↦ inner ℝ (Φ t - Φ t₀) u` `k` times within `Set.Icc a b` gives
`inner ℝ (iteratedDerivWithin k Φ (Set.Icc a b) t₀) u`. -/
theorem IsSmoothCurveOn.iteratedDerivWithin_inner_sub {Φ : ℝ → EuclideanSpace ℝ (Fin d)}
    {a b t₀ : ℝ} (hΦ : IsSmoothCurveOn Φ a b) (ht₀ : t₀ ∈ Set.Icc a b)
    (u : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 1 ≤ k) :
    iteratedDerivWithin k (fun t ↦ inner ℝ (Φ t - Φ t₀) u) (Set.Icc a b) t₀ =
      inner ℝ (iteratedDerivWithin k Φ (Set.Icc a b) t₀) u := by
  have hsub : ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ Φ t - Φ t₀) (Set.Icc a b) :=
    hΦ.contDiffOn.sub contDiffOn_const
  have hL := iteratedDerivWithin_clm_comp_Icc hΦ.lt hsub ht₀ (innerSL ℝ u) k
  have hfun : (fun t ↦ innerSL ℝ u (Φ t - Φ t₀)) = fun t ↦ inner ℝ (Φ t - Φ t₀) u :=
    funext fun t ↦ real_inner_comm (Φ t - Φ t₀) u
  have heq : (fun t ↦ Φ t - Φ t₀) = fun t ↦ -Φ t₀ + Φ t :=
    funext fun t ↦ sub_eq_neg_add (Φ t) (Φ t₀)
  rw [← hfun, hL, heq, iteratedDerivWithin_const_add hk (-Φ t₀)]
  exact real_inner_comm _ u

/-- Derivative-vector inner-product characterization of `HasCurveTypeAt` for smooth curves. -/
theorem hasCurveTypeAt_iff_inner_iteratedDerivWithin {Φ : ℝ → EuclideanSpace ℝ (Fin d)}
    {a b t₀ : ℝ} {N : ℕ} (hΦ : IsSmoothCurveOn Φ a b) (ht₀ : t₀ ∈ Set.Icc a b) :
    HasCurveTypeAt Φ a b t₀ N ↔
      1 ≤ N ∧ ∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 →
        ∃ k ∈ Finset.Icc 1 N, inner ℝ (iteratedDerivWithin k Φ (Set.Icc a b) t₀) u ≠ 0 := by
  rw [hasCurveTypeAt_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun u _ ↦ ?_
  rw [hasFuncTypeAt_iff]
  refine exists_congr fun k ↦ and_congr_right fun hk ↦ ?_
  rw [hΦ.iteratedDerivWithin_inner_sub ht₀ u (Finset.mem_Icc.mp hk).1]

/-- Span characterization of `HasCurveTypeAt`: for a smooth curve `Φ` on `[a, b]` and
`t₀ ∈ Set.Icc a b`, `Φ` has curve type at most `N` at `t₀` iff `1 ≤ N` and the derivatives of
orders `1, ..., N` at `t₀` span `EuclideanSpace ℝ (Fin d)`. -/
theorem hasCurveTypeAt_iff_span_eq_top {Φ : ℝ → EuclideanSpace ℝ (Fin d)}
    {a b t₀ : ℝ} {N : ℕ} (hΦ : IsSmoothCurveOn Φ a b) (ht₀ : t₀ ∈ Set.Icc a b) :
    HasCurveTypeAt Φ a b t₀ N ↔
      1 ≤ N ∧ Submodule.span ℝ
        ((fun k ↦ iteratedDerivWithin k Φ (Set.Icc a b) t₀) '' (Finset.Icc 1 N : Set ℕ)) = ⊤ := by
  rw [hasCurveTypeAt_iff_inner_iteratedDerivWithin hΦ ht₀]
  refine and_congr_right fun _ ↦ ?_
  set S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ
      ((fun k ↦ iteratedDerivWithin k Φ (Set.Icc a b) t₀) '' (Finset.Icc 1 N : Set ℕ))
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  constructor
  · intro h u huS
    by_contra hu0
    obtain ⟨k, hk, hne⟩ := h u hu0
    have hmem : iteratedDerivWithin k Φ (Set.Icc a b) t₀ ∈ S :=
      Submodule.subset_span ⟨k, Finset.mem_coe.mpr hk, rfl⟩
    exact hne (Submodule.inner_right_of_mem_orthogonal hmem huS)
  · intro h u hu0
    by_contra hall
    push Not at hall
    apply hu0 (h u _)
    rw [Submodule.mem_orthogonal]
    intro v hv
    refine Submodule.span_induction ?_ (inner_zero_left u) ?_ ?_ hv
    · rintro _ ⟨k, hk, rfl⟩
      exact hall k hk
    · intro x y _ _ hx hy
      rw [inner_add_left, hx, hy, add_zero]
    · intro c x _ hx
      rw [real_inner_smul_left, hx, mul_zero]

/-- Any curve type `N` of a smooth curve in `EuclideanSpace ℝ (Fin d)` at `t₀ ∈ Set.Icc a b`
satisfies the dimension lower bound `d ≤ N`. -/
theorem HasCurveTypeAt.dim_le {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b t₀ : ℝ} {N : ℕ}
    (h : HasCurveTypeAt Φ a b t₀ N) (hΦ : IsSmoothCurveOn Φ a b) (ht₀ : t₀ ∈ Set.Icc a b) :
    d ≤ N := by
  classical
  obtain ⟨h1, hspan⟩ := (hasCurveTypeAt_iff_span_eq_top hΦ ht₀).mp h
  let s : Finset (EuclideanSpace ℝ (Fin d)) :=
    (Finset.Icc 1 N).image (fun k ↦ iteratedDerivWithin k Φ (Set.Icc a b) t₀)
  have hs_coe : (s : Set (EuclideanSpace ℝ (Fin d))) =
      (fun k ↦ iteratedDerivWithin k Φ (Set.Icc a b) t₀) '' (Finset.Icc 1 N : Set ℕ) :=
    Finset.coe_image
  have hs_span : Submodule.span ℝ (s : Set (EuclideanSpace ℝ (Fin d))) = ⊤ := by
    rwa [hs_coe]
  calc
    d = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := finrank_euclideanSpace_fin.symm
    _ = Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :=
        (finrank_top ℝ (EuclideanSpace ℝ (Fin d))).symm
    _ = Module.finrank ℝ (Submodule.span ℝ (s : Set (EuclideanSpace ℝ (Fin d)))) := by
        rw [hs_span]
    _ ≤ s.card := finrank_span_finset_le_card s
    _ ≤ (Finset.Icc 1 N).card := Finset.card_image_le
    _ = N := by
        rw [Nat.card_Icc]
        omega

/-- Compactness equivalence for smooth curves: a smooth curve on `[a, b]` is of finite type at
every point of `[a, b]` iff it has a uniform finite type `N` across `[a, b]`. -/
theorem isFiniteTypeCurveOn_iff_exists_hasUniformCurveTypeOn
    {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ} (hΦ : IsSmoothCurveOn Φ a b) :
    IsFiniteTypeCurveOn Φ a b ↔ ∃ N : ℕ, HasUniformCurveTypeOn Φ a b N := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨1, le_rfl, fun _ _ ↦ ⟨le_rfl, fun u hu ↦ absurd (Subsingleton.elim u 0) hu⟩⟩
    have hsphere_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty :=
      ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp⟩
    have hlocal : ∀ x : Set.Icc a b, ∃ (N : ℕ) (δ : ℝ),
        1 ≤ N ∧ 0 < δ ∧ ∀ t ∈ Set.Icc a b, t ∈ Metric.ball (x : ℝ) δ →
          HasCurveTypeAt Φ a b t N := by
      rintro ⟨t₀, ht₀⟩
      obtain ⟨N, hN⟩ := h t₀ ht₀
      obtain ⟨hN1, hNu⟩ := (hasCurveTypeAt_iff_inner_iteratedDerivWithin hΦ ht₀).mp hN
      let g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t u ↦
        ∑ k ∈ Finset.Icc 1 N, |inner ℝ (iteratedDerivWithin k Φ (Set.Icc a b) t) u|
      have hg_cont : Continuous fun u ↦ g t₀ u := by fun_prop
      obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
        (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn hsphere_ne
          hg_cont.continuousOn
      have hu₀_ne : u₀ ≠ 0 := by
        intro h0
        have hn : ‖u₀‖ = 1 := by simpa using hu₀_mem
        simp [h0] at hn
      obtain ⟨k₀, hk₀, hk₀_ne⟩ := hNu u₀ hu₀_ne
      have hm_pos : 0 < g t₀ u₀ :=
        Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨k₀, hk₀, abs_pos.mpr hk₀_ne⟩
      have hcont_k : ∀ k : Finset.Icc 1 N, ∃ δk > 0, ∀ t ∈ Set.Icc a b,
          t ∈ Metric.ball t₀ δk →
            ‖iteratedDerivWithin k.1 Φ (Set.Icc a b) t -
              iteratedDerivWithin k.1 Φ (Set.Icc a b) t₀‖ < g t₀ u₀ / (2 * N) := by
        intro k
        have hc : ContinuousOn (iteratedDerivWithin k.1 Φ (Set.Icc a b)) (Set.Icc a b) :=
          hΦ.contDiffOn.continuousOn_iteratedDerivWithin (WithTop.coe_le_coe.mpr le_top)
            hΦ.uniqueDiffOn
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
        obtain ⟨δk, hδk0, hδk⟩ := Metric.continuousWithinAt_iff.mp (hc t₀ ht₀)
          (g t₀ u₀ / (2 * N)) (div_pos hm_pos (mul_pos zero_lt_two hNpos))
        exact ⟨δk, hδk0, fun t ht htb ↦ by simpa [dist_eq_norm] using hδk ht htb⟩
      choose δk hδk0 hδk using hcont_k
      have hIcc_ne : (Finset.Icc 1 N).Nonempty := Finset.nonempty_Icc.mpr hN1
      have hatt_ne : (Finset.Icc 1 N).attach.Nonempty := Finset.attach_nonempty_iff.mpr hIcc_ne
      let δ : ℝ := (Finset.Icc 1 N).attach.inf' hatt_ne δk
      have hδ0 : 0 < δ := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hδk0 k
      refine ⟨N, δ, hN1, hδ0, fun t ht htb ↦ ?_⟩
      rw [hasCurveTypeAt_iff_inner_iteratedDerivWithin hΦ ht]
      refine ⟨hN1, fun u hu ↦ ?_⟩
      let v : EuclideanSpace ℝ (Fin d) := ‖u‖⁻¹ • u
      have hv_norm : ‖v‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
      have hgt_pos : 0 < g t v := by
        have hdiff : g t₀ v - g t v ≤ ∑ k ∈ Finset.Icc 1 N,
            ‖iteratedDerivWithin k Φ (Set.Icc a b) t -
              iteratedDerivWithin k Φ (Set.Icc a b) t₀‖ := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hcs := norm_inner_le_norm (𝕜 := ℝ)
            (iteratedDerivWithin k Φ (Set.Icc a b) t₀ -
              iteratedDerivWithin k Φ (Set.Icc a b) t) v
          rw [hv_norm, mul_one, inner_sub_left, Real.norm_eq_abs, norm_sub_rev] at hcs
          linarith [abs_sub_abs_le_abs_sub
            (inner ℝ (iteratedDerivWithin k Φ (Set.Icc a b) t₀) v)
            (inner ℝ (iteratedDerivWithin k Φ (Set.Icc a b) t) v)]
        have hsum_lt : (∑ k ∈ Finset.Icc 1 N,
            ‖iteratedDerivWithin k Φ (Set.Icc a b) t -
              iteratedDerivWithin k Φ (Set.Icc a b) t₀‖) < g t₀ u₀ / 2 := by
          calc
            (∑ k ∈ Finset.Icc 1 N,
                ‖iteratedDerivWithin k Φ (Set.Icc a b) t -
                  iteratedDerivWithin k Φ (Set.Icc a b) t₀‖)
              < ∑ _k ∈ Finset.Icc 1 N, (g t₀ u₀ / (2 * N)) := by
                refine Finset.sum_lt_sum_of_nonempty hIcc_ne fun k hk ↦ ?_
                have hδle : δ ≤ δk ⟨k, hk⟩ :=
                  Finset.inf'_le δk (Finset.mem_attach _ ⟨k, hk⟩)
                exact hδk ⟨k, hk⟩ t ht (Metric.ball_subset_ball hδle htb)
            _ = N * (g t₀ u₀ / (2 * N)) := by
                rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
                have hcard : N + 1 - 1 = N := by omega
                rw [hcard]
            _ = g t₀ u₀ / 2 := by
                have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                field_simp
        have hmin_v : g t₀ u₀ ≤ g t₀ v := hu₀_min (by simpa using hv_norm)
        linarith
      obtain ⟨k, hk, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hgt_pos.ne'
      refine ⟨k, hk, fun hzero ↦ hkne ?_⟩
      simp [v, real_inner_smul_right, hzero]
    choose N δ hN1 hδ0 hδ using hlocal
    obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover
      (fun x : Set.Icc a b ↦ Metric.ball (x : ℝ) (δ x))
      (fun _ ↦ Metric.isOpen_ball)
      (fun t ht ↦ Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hδ0 ⟨t, ht⟩)⟩)
    refine ⟨max 1 (s.sup N), le_max_left _ _, fun t ht ↦ ?_⟩
    obtain ⟨x, hxs, htx⟩ := Set.mem_iUnion₂.mp (hs ht)
    exact (hδ x t ht htx).mono ((Finset.le_sup hxs).trans (le_max_right _ _))
  · rintro ⟨N, _, hN⟩ t₀ ht₀
    exact ⟨N, hN t₀ ht₀⟩

/-- Composing a curve with an invertible continuous linear map preserves `IsSmoothCurveOn`. -/
@[grind =]
theorem isSmoothCurveOn_comp_continuousLinearEquiv
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ} :
    IsSmoothCurveOn (L ∘ Φ) a b ↔ IsSmoothCurveOn Φ a b := by
  constructor
  · intro h
    exact ⟨h.lt, (L.symm.contDiff.comp_contDiffOn h.contDiffOn).congr fun t _ ↦
      (L.symm_apply_apply (Φ t)).symm⟩
  · intro h
    exact ⟨h.lt, L.contDiff.comp_contDiffOn h.contDiffOn⟩

private lemma hasCurveTypeAt_comp_cle_aux
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b t₀ : ℝ} {N : ℕ}
    (h : HasCurveTypeAt Φ a b t₀ N) : HasCurveTypeAt (L ∘ Φ) a b t₀ N := by
  refine ⟨h.1, fun u hu ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin d) := L.toContinuousLinearMap.adjoint u
  have hv : v ≠ 0 := by
    intro hv0
    apply hu ((inner_self_eq_zero (𝕜 := ℝ)).mp _)
    calc
      inner ℝ u u = inner ℝ (L (L.symm u)) u := by rw [L.apply_symm_apply]
      _ = inner ℝ (L.symm u) v :=
        (ContinuousLinearMap.adjoint_inner_right L.toContinuousLinearMap (L.symm u) u).symm
      _ = 0 := by rw [hv0, inner_zero_right]
  have hfun : (fun t ↦ inner ℝ ((L ∘ Φ) t - (L ∘ Φ) t₀) u) =
      fun t ↦ inner ℝ (Φ t - Φ t₀) v :=
    funext fun t ↦ by
      simp only [Function.comp_apply, ← map_sub]
      exact (ContinuousLinearMap.adjoint_inner_right L.toContinuousLinearMap (Φ t - Φ t₀) u).symm
  rw [hfun]
  exact h.2 v hv

/-- Invariance of `HasCurveTypeAt` under invertible continuous linear transformations. -/
@[grind =]
theorem hasCurveTypeAt_comp_continuousLinearEquiv
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b t₀ : ℝ} {N : ℕ} :
    HasCurveTypeAt (L ∘ Φ) a b t₀ N ↔ HasCurveTypeAt Φ a b t₀ N := by
  constructor
  · intro h
    have h' := hasCurveTypeAt_comp_cle_aux L.symm h
    have heq : (L.symm ∘ (L ∘ Φ)) = Φ := funext fun t ↦ L.symm_apply_apply (Φ t)
    rwa [heq] at h'
  · exact hasCurveTypeAt_comp_cle_aux L

/-- Invariance of `HasExactCurveTypeAt` under invertible continuous linear transformations. -/
@[grind =]
theorem hasExactCurveTypeAt_comp_continuousLinearEquiv
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b t₀ : ℝ} {N : ℕ} :
    HasExactCurveTypeAt (L ∘ Φ) a b t₀ N ↔ HasExactCurveTypeAt Φ a b t₀ N := by
  simp only [hasExactCurveTypeAt_iff, hasCurveTypeAt_comp_continuousLinearEquiv]

/-- Invariance of `IsFiniteTypeCurveAt` under invertible continuous linear transformations. -/
@[grind =]
theorem isFiniteTypeCurveAt_comp_continuousLinearEquiv
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b t₀ : ℝ} :
    IsFiniteTypeCurveAt (L ∘ Φ) a b t₀ ↔ IsFiniteTypeCurveAt Φ a b t₀ := by
  simp only [isFiniteTypeCurveAt_iff, hasCurveTypeAt_comp_continuousLinearEquiv]

/-- Invariance of `IsFiniteTypeCurveOn` under invertible continuous linear transformations. -/
@[grind =]
theorem isFiniteTypeCurveOn_comp_continuousLinearEquiv
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ} :
    IsFiniteTypeCurveOn (L ∘ Φ) a b ↔ IsFiniteTypeCurveOn Φ a b := by
  simp only [isFiniteTypeCurveOn_iff, isFiniteTypeCurveAt_comp_continuousLinearEquiv]

/-- Invariance of `HasUniformCurveTypeOn` under invertible continuous linear transformations. -/
@[grind =]
theorem hasUniformCurveTypeOn_comp_continuousLinearEquiv
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ} {N : ℕ} :
    HasUniformCurveTypeOn (L ∘ Φ) a b N ↔ HasUniformCurveTypeOn Φ a b N := by
  simp only [hasUniformCurveTypeOn_iff, hasCurveTypeAt_comp_continuousLinearEquiv]

/-- Composing a smooth curve `Φ` on `[a, b]` with an affine map `s ↦ α * s + β` mapping `[c, e]`
(`c < e`) into `[a, b]` yields a smooth curve on `[c, e]`. -/
theorem IsSmoothCurveOn.comp_affine {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b c e α β : ℝ}
    (hΦ : IsSmoothCurveOn Φ a b) (hce : c < e)
    (hsub : ∀ s ∈ Set.Icc c e, α * s + β ∈ Set.Icc a b) :
    IsSmoothCurveOn (fun s ↦ Φ (α * s + β)) c e :=
  ⟨hce, hΦ.contDiffOn.comp
    (((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn) hsub⟩

/-- Affine reparametrization `s ↦ α * s + β` with `α ≠ 0` mapping `[c, e]` into `[a, b]`
preserves `HasFuncTypeAt` at `s₀ ∈ Set.Icc c e` for `C^∞` functions on `[a, b]`. -/
theorem hasFuncTypeAt_comp_affine {f : ℝ → ℝ} {a b c e α β s₀ : ℝ} {N : ℕ}
    (hab : a < b) (hce : c < e) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Icc a b))
    (hα : α ≠ 0) (hsub : ∀ s ∈ Set.Icc c e, α * s + β ∈ Set.Icc a b)
    (hs₀ : s₀ ∈ Set.Icc c e) :
    HasFuncTypeAt (fun s ↦ f (α * s + β)) c e s₀ N ↔
      HasFuncTypeAt f a b (α * s₀ + β) N := by
  simp only [hasFuncTypeAt_iff]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  rw [iteratedDerivWithin_comp_affine_Icc hab hce hf hsub hs₀ k, smul_eq_mul,
    mul_ne_zero_iff, and_iff_right (pow_ne_zero k hα)]

/-- Affine reparametrization `s ↦ α * s + β` with `α ≠ 0` mapping `[c, e]` into `[a, b]`
preserves `HasCurveTypeAt` at `s₀ ∈ Set.Icc c e` for smooth curves on `[a, b]`. -/
theorem hasCurveTypeAt_comp_affine {Φ : ℝ → EuclideanSpace ℝ (Fin d)}
    {a b c e α β s₀ : ℝ} {N : ℕ} (hΦ : IsSmoothCurveOn Φ a b) (hce : c < e)
    (hα : α ≠ 0) (hsub : ∀ s ∈ Set.Icc c e, α * s + β ∈ Set.Icc a b)
    (hs₀ : s₀ ∈ Set.Icc c e) :
    HasCurveTypeAt (fun s ↦ Φ (α * s + β)) c e s₀ N ↔
      HasCurveTypeAt Φ a b (α * s₀ + β) N := by
  simp only [hasCurveTypeAt_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun u _ ↦ ?_
  have hcont : ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ inner ℝ (Φ t - Φ (α * s₀ + β)) u) (Set.Icc a b) := by
    have hinner : (fun t ↦ inner ℝ (Φ t - Φ (α * s₀ + β)) u) =
        fun t ↦ innerSL ℝ u (Φ t - Φ (α * s₀ + β)) :=
      funext fun t ↦ real_inner_comm u _
    rw [hinner]
    exact (innerSL ℝ u).contDiff.comp_contDiffOn (hΦ.contDiffOn.sub contDiffOn_const)
  exact hasFuncTypeAt_comp_affine hΦ.lt hce hcont hα hsub hs₀

/-- Affine reparametrization `s ↦ α * s + β` with `α ≠ 0` mapping `[c, e]` into `[a, b]`
preserves `HasExactCurveTypeAt` at `s₀ ∈ Set.Icc c e` for smooth curves on `[a, b]`. -/
theorem hasExactCurveTypeAt_comp_affine {Φ : ℝ → EuclideanSpace ℝ (Fin d)}
    {a b c e α β s₀ : ℝ} {N : ℕ} (hΦ : IsSmoothCurveOn Φ a b) (hce : c < e)
    (hα : α ≠ 0) (hsub : ∀ s ∈ Set.Icc c e, α * s + β ∈ Set.Icc a b)
    (hs₀ : s₀ ∈ Set.Icc c e) :
    HasExactCurveTypeAt (fun s ↦ Φ (α * s + β)) c e s₀ N ↔
      HasExactCurveTypeAt Φ a b (α * s₀ + β) N := by
  simp only [hasExactCurveTypeAt_iff, hasCurveTypeAt_comp_affine hΦ hce hα hsub hs₀]

/-- Restricting a smooth curve `Φ` on `[a, b]` to a nondegenerate subinterval `[c, e] ⊆ [a, b]`
containing `t₀` preserves `HasCurveTypeAt` at `t₀`. -/
theorem hasCurveTypeAt_subset_Icc {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b c e t₀ : ℝ} {N : ℕ}
    (hΦ : IsSmoothCurveOn Φ a b) (hce : c < e) (hsub : Set.Icc c e ⊆ Set.Icc a b)
    (ht₀ : t₀ ∈ Set.Icc c e) :
    HasCurveTypeAt Φ c e t₀ N ↔ HasCurveTypeAt Φ a b t₀ N := by
  have h := hasCurveTypeAt_comp_affine (α := 1) (β := 0) (N := N) hΦ hce one_ne_zero
    (fun s hs ↦ by simpa only [one_mul, add_zero] using hsub hs) ht₀
  have hfun : (fun s ↦ Φ (1 * s + 0)) = Φ := funext fun s ↦ by rw [one_mul, add_zero]
  rw [hfun, one_mul, add_zero] at h
  exact h

/-- Restricting a smooth curve `Φ` on `[a, b]` to a nondegenerate subinterval `[c, e] ⊆ [a, b]`
containing `t₀` preserves `HasExactCurveTypeAt` at `t₀`. -/
theorem hasExactCurveTypeAt_subset_Icc {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b c e t₀ : ℝ} {N : ℕ}
    (hΦ : IsSmoothCurveOn Φ a b) (hce : c < e) (hsub : Set.Icc c e ⊆ Set.Icc a b)
    (ht₀ : t₀ ∈ Set.Icc c e) :
    HasExactCurveTypeAt Φ c e t₀ N ↔ HasExactCurveTypeAt Φ a b t₀ N := by
  simp only [hasExactCurveTypeAt_iff, hasCurveTypeAt_subset_Icc hΦ hce hsub ht₀]

end CurveType

/-! ### Concrete positive and negative witnesses -/

section Witnesses

/-- The `d`-dimensional moment curve `t ↦ (t, t^2, ..., t^d)` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def momentCurve (d : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ t ^ ((i : ℕ) + 1)

theorem momentCurve_def (d : ℕ) (t : ℝ) :
    momentCurve d t = WithLp.toLp 2 fun i : Fin d ↦ t ^ ((i : ℕ) + 1) := rfl

@[simp, grind =]
theorem momentCurve_apply (d : ℕ) (t : ℝ) (i : Fin d) :
    momentCurve d t i = t ^ ((i : ℕ) + 1) := rfl

@[simp, grind =]
theorem momentCurve_zero (d : ℕ) : momentCurve d 0 = 0 := by
  ext i
  simp

/-- The moment curve `momentCurve d` is smooth on `[0, 1]`. -/
theorem isSmoothCurveOn_momentCurve (d : ℕ) : IsSmoothCurveOn (momentCurve d) 0 1 := by
  refine ⟨zero_lt_one, ?_⟩
  have hpi : ContDiff ℝ ∞ (fun t : ℝ ↦ fun i : Fin d ↦ t ^ ((i : ℕ) + 1)) :=
    contDiff_pi.mpr fun i ↦ contDiff_id.pow ((i : ℕ) + 1)
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.contDiff.comp hpi).contDiffOn

private lemma iteratedDerivWithin_momentCurve_apply (d k : ℕ) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 1)
    (i : Fin d) :
    iteratedDerivWithin k (momentCurve d) (Set.Icc 0 1) t₀ i =
      (((i : ℕ) + 1).descFactorial k : ℝ) * t₀ ^ ((i : ℕ) + 1 - k) := by
  rw [← (isSmoothCurveOn_momentCurve d).iteratedDerivWithin_proj ht₀ k i]
  have hp : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ ((i : ℕ) + 1)) := contDiff_id.pow _
  change iteratedDerivWithin k (fun t : ℝ ↦ t ^ ((i : ℕ) + 1)) (Set.Icc 0 1) t₀ = _
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    (hp.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) ht₀]
  exact iteratedDeriv_pow ((i : ℕ) + 1) k

/-- For `1 ≤ d`, the moment curve `momentCurve d` has uniform curve type `d` across `[0, 1]`. -/
theorem hasUniformCurveTypeOn_momentCurve {d : ℕ} (hd : 1 ≤ d) :
    HasUniformCurveTypeOn (momentCurve d) 0 1 d := by
  refine ⟨hd, fun t₀ ht₀ ↦ ?_⟩
  rw [hasCurveTypeAt_iff_inner_iteratedDerivWithin (isSmoothCurveOn_momentCurve d) ht₀]
  refine ⟨hd, fun u hu ↦ ?_⟩
  classical
  have hsupp_ne : (Finset.univ.filter fun i : Fin d ↦ u i ≠ 0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    apply hu
    ext i
    simpa using hemp (Finset.mem_univ i)
  let imax : Fin d := (Finset.univ.filter fun i : Fin d ↦ u i ≠ 0).max' hsupp_ne
  have himax_ne : u imax ≠ 0 :=
    (Finset.mem_filter.mp (Finset.max'_mem _ hsupp_ne)).2
  refine ⟨(imax : ℕ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hsum : (∑ i : Fin d, u i *
      iteratedDerivWithin ((imax : ℕ) + 1) (momentCurve d) (Set.Icc 0 1) t₀ i) =
      u imax * (((imax : ℕ) + 1).factorial : ℝ) := by
    rw [Finset.sum_eq_single imax]
    · rw [iteratedDerivWithin_momentCurve_apply d _ ht₀ imax,
        Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
    · intro i _ hi_ne
      rcases lt_or_gt_of_ne hi_ne with hlt | hgt
      · rw [iteratedDerivWithin_momentCurve_apply d _ ht₀ i,
          Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.add_lt_add_right hlt 1),
          Nat.cast_zero, zero_mul, mul_zero]
      · have hui : u i = 0 := by
          by_contra hui_ne
          exact not_lt_of_ge (Finset.le_max' (Finset.univ.filter fun j : Fin d ↦ u j ≠ 0) i
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hui_ne⟩)) hgt
        rw [hui, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ imax) hmem
  rw [hsum]
  exact mul_ne_zero himax_ne (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- For `1 ≤ d`, the moment curve `momentCurve d` has exact curve type `d` at the origin on
`[0, 1]`. -/
theorem hasExactCurveTypeAt_momentCurve_zero {d : ℕ} (hd : 1 ≤ d) :
    HasExactCurveTypeAt (momentCurve d) 0 1 0 d := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨(hasUniformCurveTypeOn_momentCurve hd).2 0 h0, fun M hMd hM ↦ ?_⟩
  exact not_le_of_gt hMd (hM.dim_le (isSmoothCurveOn_momentCurve d) h0)

/-- A constant curve in `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) is smooth on `[0, 1]` and fails to be
of finite type at any `t₀ ∈ [0, 1]`. -/
theorem not_isFiniteTypeCurveAt_const {d : ℕ} (hd : 1 ≤ d)
    (c : EuclideanSpace ℝ (Fin d)) (t₀ : ℝ) :
    ¬ IsFiniteTypeCurveAt (fun _ ↦ c) 0 1 t₀ := by
  rintro ⟨N, hN⟩
  rcases hN with ⟨_, hN⟩
  let i₀ : Fin d := ⟨0, hd⟩
  have hu : EuclideanSpace.single i₀ (1 : ℝ) ≠ 0 := by
    intro h0
    have h1 : (EuclideanSpace.single i₀ (1 : ℝ)) i₀ = 0 := by simp [h0]
    simp at h1
  obtain ⟨k, _, hkne⟩ := hN (EuclideanSpace.single i₀ 1) hu
  simp only [sub_self, inner_zero_left] at hkne
  have hzero : iteratedDerivWithin k (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 1) t₀ = 0 := by
    rw [iteratedDerivWithin_const]
    split_ifs <;> rfl
  exact hkne hzero

/-- The smooth flat curve `t ↦ (t, expNegInvGlue t)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def flatCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![t, expNegInvGlue t]

theorem flatCurve_def (t : ℝ) :
    flatCurve t = WithLp.toLp 2 ![t, expNegInvGlue t] := rfl

@[simp, grind =]
theorem flatCurve_apply_zero (t : ℝ) : flatCurve t 0 = t := rfl

@[simp, grind =]
theorem flatCurve_apply_one (t : ℝ) : flatCurve t 1 = expNegInvGlue t := rfl

/-- `flatCurve` is smooth (`C^∞`) on `[0, 1]`. -/
theorem isSmoothCurveOn_flatCurve : IsSmoothCurveOn flatCurve 0 1 := by
  refine ⟨zero_lt_one, ?_⟩
  have hpi : ContDiff ℝ ∞ (fun t : ℝ ↦ (![t, expNegInvGlue t] : Fin 2 → ℝ)) := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact contDiff_id
    · exact expNegInvGlue.contDiff
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp hpi).contDiffOn

/-- `flatCurve` is non-constant on `[0, 1]`: `flatCurve 0 ≠ flatCurve 1`. -/
theorem flatCurve_zero_ne_one : flatCurve 0 ≠ flatCurve 1 := by
  intro h
  have h01 : flatCurve 0 0 = flatCurve 1 0 := congrArg (fun v ↦ v 0) h
  norm_num at h01

private lemma iteratedDeriv_expNegInvGlue_zero (k : ℕ) :
    iteratedDeriv k expNegInvGlue 0 = 0 := by
  have heq_neg : ∀ x < (0 : ℝ), iteratedDeriv k expNegInvGlue x = 0 := by
    intro x hx
    have hev : expNegInvGlue =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact expNegInvGlue.zero_of_nonpos hy.le
    rw [hev.iteratedDeriv_eq k, iteratedDeriv_const]
    split_ifs <;> rfl
  have hcont : Continuous (iteratedDeriv k expNegInvGlue) :=
    expNegInvGlue.contDiff.continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr le_top)
  have hclos : Set.EqOn (iteratedDeriv k expNegInvGlue) (fun _ ↦ (0 : ℝ))
      (closure (Set.Iio (0 : ℝ))) :=
    Set.EqOn.closure (fun x hx ↦ heq_neg x hx) hcont continuous_const
  have h0_mem : (0 : ℝ) ∈ closure (Set.Iio (0 : ℝ)) := by
    rw [closure_Iio]
    exact le_rfl
  exact hclos h0_mem

/-- Although `flatCurve` is smooth and non-constant on `[0, 1]`, it is of infinite type at `0`. -/
theorem not_isFiniteTypeCurveAt_flatCurve_zero :
    ¬ IsFiniteTypeCurveAt flatCurve 0 1 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rintro ⟨N, hN⟩
  obtain ⟨_, hNu⟩ :=
    (hasCurveTypeAt_iff_inner_iteratedDerivWithin isSmoothCurveOn_flatCurve h0).mp hN
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hu : u ≠ 0 := by
    intro hu0
    have h1 : u 1 = 0 := by simp [hu0]
    simp [u] at h1
  obtain ⟨k, _, hkne⟩ := hNu u hu
  apply hkne
  rw [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul,
    ← isSmoothCurveOn_flatCurve.iteratedDerivWithin_proj h0 k 1]
  change iteratedDerivWithin k expNegInvGlue (Set.Icc 0 1) 0 = 0
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    (expNegInvGlue.contDiff.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) h0]
  exact iteratedDeriv_expNegInvGlue_zero k

/-- Positive witness for `HasUnavoidabilityThreshold`: for `0 < ε < d`, the ambient space
`Set.univ : Set (EuclideanSpace ℝ (Fin d))` has unavoidability threshold `ε`. -/
theorem hasUnavoidabilityThreshold_univ {d : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hεd : ε < (d : ℝ)) :
    HasUnavoidabilityThreshold (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ε := by
  refine ⟨hε0, fun K _ hdim ↦ ?_⟩
  have hpos : 0 < (dimH K).toReal := by linarith
  have hdim_ne : dimH K ≠ 0 := by
    intro h0
    simp [h0] at hpos
  have hnot_sub : ¬ K.Subsingleton := fun hsub ↦ hdim_ne (dimH_subsingleton hsub)
  rw [Set.not_subsingleton_iff] at hnot_sub
  rcases hnot_sub with ⟨x, hx, y, hy, hxy⟩
  exact ⟨x - y, ⟨Set.mem_univ _, Set.mem_singleton_iff.not.mpr (sub_ne_zero.mpr hxy)⟩,
    Set.sub_mem_sub hx hy⟩

/-- Negative witness for `IsUnavoidableSet`: every singleton `{c}` in `EuclideanSpace ℝ (Fin d)`
is avoidable. -/
theorem isAvoidableSet_singleton {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) :
    IsAvoidableSet ({c} : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [isAvoidableSet_iff_not_isUnavoidableSet]
  intro hunav
  have hc0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ ({c} : Set _) :=
    hunav.zero_mem_of_isClosed isClosed_singleton
  rw [Set.mem_singleton_iff] at hc0
  subst hc0
  rcases hunav with ⟨ε, hε0, hε⟩
  have hdim : (d : ℝ) - ε < (dimH (Set.univ : Set (EuclideanSpace ℝ (Fin d)))).toReal := by
    rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin, ENNReal.toReal_natCast]
    linarith
  obtain ⟨γ, hγ0, _⟩ := hε Set.univ MeasurableSet.univ hdim
  rw [sdiff_self] at hγ0
  exact hγ0

end Witnesses

end Papers.arxiv_2304_02882
