module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Syamantak Das, Tanmoy Paul, "A study on various generalizations of Generalized centers $(GC)$ in
   Banach spaces", arXiv:2311.15818 (v2), https://arxiv.org/abs/2311.15818, DOI:
   https://doi.org/10.1080/02331934.2024.2410253#d1e328. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Normed.LEmbedded
public import PaperLib.Analysis.Normed.LindenstraussSpace
public import PaperLib.Analysis.Normed.MStructure
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Module.Dual.Submodule

/-!
# Subset Families, Radius Functionals, and Generalized / Weighted Chebyshev Centers

This module formalizes Subsection 1.2 (Definitions 1.2 and 1.3, `\label{D1}`) of Das and Paul
(`arXiv:2311.15818v2`): the standard families of subsets $\mathcal{F}(X)$, $\mathcal{C}(X)$,
$\mathcal{K}(X)$, $\mathcal{WC}(X)$, and $\mathcal{B}(X)$, monotone/strictly-monotone/coercive
radius functionals on $\ell_\infty(B)$, generalized $f$-radii and restricted $f$-centers,
weighted and unweighted Chebyshev radii and centers, and the restricted $\mathscr{F}$-center
and weighted Chebyshev center properties (`rcp` and `wrcp`).

## Main declarations

* Subset families: `nonemptyFiniteSubsets`, `nonemptyClosedConvexSubsets`,
  `nonemptyCompactSubsets`, `nonemptyWeaklyCompactSubsets`, `nonemptyClosedBoundedSubsets`.
* Radius-function classes on `lp (fun _ : B ↦ ℝ) ⊤`: `IsNonnegRadiusFun`, `IsMonotoneRadiusFun`,
  `IsStrictlyMonotoneRadiusFun`, `IsWeaklyStrictlyMonotoneRadiusFun`, `IsCoerciveRadiusFun`.
* Distance profiles and centers: `distProfile`, `radiusFun`, `restrictedRadius`,
  `restrictedCenters`, `weightedSupFun`, `weightedRadius`, `restrictedWeightedRadius`,
  `restrictedWeightedCenters`, `chebyshevRadius`, `restrictedChebyshevRadius`,
  `restrictedChebyshevCenters`, `HasRestrictedFCenterProp`,
  `HasRestrictedWeightedChebyshevProp`.

## Source correspondence

* `main.tex` (`arXiv:2311.15818v2`), Subsection 1.2:
  - Line 115: `nonemptyFiniteSubsets`, `nonemptyClosedConvexSubsets`, `nonemptyCompactSubsets`,
    `nonemptyWeaklyCompactSubsets`, `nonemptyClosedBoundedSubsets`.
  - Definition 1.2 (lines 119–126) and line 512: `IsMonotoneRadiusFun`,
    `IsStrictlyMonotoneRadiusFun`, `IsWeaklyStrictlyMonotoneRadiusFun`, `IsCoerciveRadiusFun`.
  - Definition 1.3 (`\label{D1}`, lines 128–138): `distProfile`, `radiusFun`, `restrictedRadius`,
    `restrictedCenters`, `weightedSupFun`, `weightedRadius`, `restrictedWeightedRadius`,
    `restrictedWeightedCenters`, `chebyshevRadius`, `restrictedChebyshevRadius`,
    `restrictedChebyshevCenters`, `HasRestrictedFCenterProp`,
    `HasRestrictedWeightedChebyshevProp`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology WeakDual
open scoped ENNReal NNReal

namespace Papers.arxiv_2311_15818

/-! ### Subset Families on Normed Spaces -/

section SubsetFamilies

variable (X : Type*)

/-- The family $\mathcal{F}(X)$ of all nonempty finite subsets of `X`. -/
def nonemptyFiniteSubsets : Set (Set X) :=
  {F : Set X | F.Nonempty ∧ F.Finite}

/-- The family $\mathcal{C}(X)$ of all nonempty closed convex subsets of a real topological
vector space `X`. -/
def nonemptyClosedConvexSubsets [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X] :
    Set (Set X) :=
  {F : Set X | F.Nonempty ∧ IsClosed F ∧ Convex ℝ F}

/-- The family $\mathcal{K}(X)$ of all nonempty compact subsets of a topological space `X`. -/
def nonemptyCompactSubsets [TopologicalSpace X] : Set (Set X) :=
  {F : Set X | F.Nonempty ∧ IsCompact F}

/-- The family $\mathcal{WC}(X)$ of all nonempty weakly compact subsets of a real topological
vector space `X`. -/
def nonemptyWeaklyCompactSubsets [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] :
    Set (Set X) :=
  {F : Set X | F.Nonempty ∧ IsCompact (toWeakSpace ℝ X '' F)}

/-- The family $\mathcal{B}(X)$ of all nonempty closed bounded subsets of a pseudometric
space `X`. -/
def nonemptyClosedBoundedSubsets [PseudoMetricSpace X] : Set (Set X) :=
  {F : Set X | F.Nonempty ∧ IsClosed F ∧ Bornology.IsBounded F}

variable {X}

@[simp, grind =]
theorem mem_nonemptyFiniteSubsets_iff {F : Set X} :
    F ∈ nonemptyFiniteSubsets X ↔ F.Nonempty ∧ F.Finite := Iff.rfl

@[simp, grind =]
theorem mem_nonemptyClosedConvexSubsets_iff [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
    {F : Set X} :
    F ∈ nonemptyClosedConvexSubsets X ↔ F.Nonempty ∧ IsClosed F ∧ Convex ℝ F := Iff.rfl

@[simp, grind =]
theorem mem_nonemptyCompactSubsets_iff [TopologicalSpace X] {F : Set X} :
    F ∈ nonemptyCompactSubsets X ↔ F.Nonempty ∧ IsCompact F := Iff.rfl

@[simp, grind =]
theorem mem_nonemptyWeaklyCompactSubsets_iff [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    {F : Set X} :
    F ∈ nonemptyWeaklyCompactSubsets X ↔ F.Nonempty ∧ IsCompact (toWeakSpace ℝ X '' F) := Iff.rfl

@[simp, grind =]
theorem mem_nonemptyClosedBoundedSubsets_iff [PseudoMetricSpace X] {F : Set X} :
    F ∈ nonemptyClosedBoundedSubsets X ↔ F.Nonempty ∧ IsClosed F ∧ Bornology.IsBounded F := Iff.rfl

/-- Every nonempty finite subset of a topological space is nonempty and compact. -/
theorem nonemptyFiniteSubsets_subset_nonemptyCompactSubsets [TopologicalSpace X] :
    nonemptyFiniteSubsets X ⊆ nonemptyCompactSubsets X :=
  fun _ ⟨hne, hfin⟩ ↦ ⟨hne, hfin.isCompact⟩

/-- Every nonempty compact subset of a normed space is nonempty and weakly compact. -/
theorem nonemptyCompactSubsets_subset_nonemptyWeaklyCompactSubsets [NormedAddCommGroup X]
    [NormedSpace ℝ X] :
    nonemptyCompactSubsets X ⊆ nonemptyWeaklyCompactSubsets X :=
  fun _ ⟨hne, hc⟩ ↦ ⟨hne, hc.image (toWeakSpaceCLM ℝ X).continuous⟩

/-- Every nonempty compact subset of a metric space is nonempty, closed, and bounded. -/
theorem nonemptyCompactSubsets_subset_nonemptyClosedBoundedSubsets [MetricSpace X] :
    nonemptyCompactSubsets X ⊆ nonemptyClosedBoundedSubsets X :=
  fun _ ⟨hne, hc⟩ ↦ ⟨hne, hc.isClosed, hc.isBounded⟩

/-- Every nonempty weakly compact subset of a real normed space is nonempty, closed, and
bounded. -/
theorem nonemptyWeaklyCompactSubsets_subset_nonemptyClosedBoundedSubsets [NormedAddCommGroup X]
    [NormedSpace ℝ X] :
    nonemptyWeaklyCompactSubsets X ⊆ nonemptyClosedBoundedSubsets X := by
  rintro F ⟨hne, hwc⟩
  refine ⟨hne, ?_, ?_⟩
  · have hpre : (toWeakSpace ℝ X) ⁻¹' (toWeakSpace ℝ X '' F) = F :=
      Set.preimage_image_eq F (toWeakSpace ℝ X).injective
    rw [← hpre]
    have : T2Space (WeakSpace ℝ X) :=
      (NormedSpace.isEmbedding_inclusionInDoubleDualWeak ℝ X).t2Space
    exact hwc.isClosed.preimage (toWeakSpaceCLM ℝ X).continuous
  · have hpt : ∀ f : StrongDual ℝ X, ∃ C : ℝ, ∀ x : F,
        ‖NormedSpace.inclusionInDoubleDual ℝ X x.1 f‖ ≤ C := fun f ↦ by
      have hf_cont : Continuous (fun z : WeakSpace ℝ X ↦ f ((toWeakSpace ℝ X).symm z)) :=
        WeakBilin.eval_continuous (topDualPairing ℝ X).flip f
      obtain ⟨C, hC⟩ :=
        (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp (hwc.image hf_cont).isBounded
      refine ⟨C, fun x ↦ ?_⟩
      have hx_mem := hC ⟨toWeakSpace ℝ X x.1, ⟨x.1, x.2, rfl⟩, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hx_mem
    obtain ⟨C, hC⟩ := banach_steinhaus
      (g := fun x : F ↦ NormedSpace.inclusionInDoubleDual ℝ X x.1) hpt
    refine (Metric.isBounded_iff_subset_closedBall (0 : X)).mpr ⟨C, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right,
      ← (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).norm_map x]
    exact hC ⟨x, hx⟩

end SubsetFamilies

/-! ### Radius-Function Properties on $\ell_\infty(B)$ -/

section RadiusFunctionProperties

variable {X : Type*} {B : Set X}

/-- A functional `f : lp (fun _ : B ↦ ℝ) ⊤ → ℝ` is *nonnegative* on $\ell_\infty(B)_+$ if
`0 ≤ f φ` whenever `∀ t : B, 0 ≤ φ t`. -/
@[expose] def IsNonnegRadiusFun (f : lp (fun _ : B ↦ ℝ) ⊤ → ℝ) : Prop :=
  ∀ ⦃φ : lp (fun _ : B ↦ ℝ) ⊤⦄, (∀ t : B, 0 ≤ φ t) → 0 ≤ f φ

/-- A functional `f : lp (fun _ : B ↦ ℝ) ⊤ → ℝ` is *monotone* on $\ell_\infty(B)_+$ if
`f φ₁ ≤ f φ₂` whenever `∀ t : B, 0 ≤ φ₁ t` and `∀ t : B, φ₁ t ≤ φ₂ t`. -/
@[expose] def IsMonotoneRadiusFun (f : lp (fun _ : B ↦ ℝ) ⊤ → ℝ) : Prop :=
  ∀ ⦃φ₁ φ₂ : lp (fun _ : B ↦ ℝ) ⊤⦄,
    (∀ t : B, 0 ≤ φ₁ t) → (∀ t : B, φ₁ t ≤ φ₂ t) → f φ₁ ≤ f φ₂

/-- A functional `f : lp (fun _ : B ↦ ℝ) ⊤ → ℝ` is *strictly monotone* on $\ell_\infty(B)_+$ if
`f φ₁ < f φ₂` whenever `∀ t : B, 0 ≤ φ₁ t`, `∀ t : B, φ₁ t ≤ φ₂ t`, and `φ₁ ≠ φ₂`. -/
@[expose] def IsStrictlyMonotoneRadiusFun (f : lp (fun _ : B ↦ ℝ) ⊤ → ℝ) : Prop :=
  ∀ ⦃φ₁ φ₂ : lp (fun _ : B ↦ ℝ) ⊤⦄,
    (∀ t : B, 0 ≤ φ₁ t) → (∀ t : B, φ₁ t ≤ φ₂ t) → φ₁ ≠ φ₂ → f φ₁ < f φ₂

/-- A functional `f : lp (fun _ : B ↦ ℝ) ⊤ → ℝ` is *weakly strictly monotone* on
$\ell_\infty(B)_+$ if `f φ₁ < f φ₂` whenever `∀ t : B, 0 ≤ φ₁ t` and `∀ t : B, φ₁ t < φ₂ t`. -/
@[expose] def IsWeaklyStrictlyMonotoneRadiusFun (f : lp (fun _ : B ↦ ℝ) ⊤ → ℝ) : Prop :=
  ∀ ⦃φ₁ φ₂ : lp (fun _ : B ↦ ℝ) ⊤⦄, (∀ t : B, 0 ≤ φ₁ t) → (∀ t : B, φ₁ t < φ₂ t) → f φ₁ < f φ₂

/-- A functional `f : lp (fun _ : B ↦ ℝ) ⊤ → ℝ` is *coercive* on $\ell_\infty(B)_+$ if
`f φ → ∞` as `‖φ‖ → ∞` among `∀ t : B, 0 ≤ φ t`. -/
@[expose] def IsCoerciveRadiusFun (f : lp (fun _ : B ↦ ℝ) ⊤ → ℝ) : Prop :=
  ∀ R : ℝ, ∃ M : ℝ, ∀ φ : lp (fun _ : B ↦ ℝ) ⊤, (∀ t : B, 0 ≤ φ t) → M ≤ ‖φ‖ → R ≤ f φ

/-- Definitional unfolding of `IsNonnegRadiusFun`. -/
theorem isNonnegRadiusFun_def {f : lp (fun _ : B ↦ ℝ) ⊤ → ℝ} :
    IsNonnegRadiusFun f ↔
      ∀ ⦃φ : lp (fun _ : B ↦ ℝ) ⊤⦄, (∀ t : B, 0 ≤ φ t) → 0 ≤ f φ := Iff.rfl

/-- Definitional unfolding of `IsMonotoneRadiusFun`. -/
theorem isMonotoneRadiusFun_def {f : lp (fun _ : B ↦ ℝ) ⊤ → ℝ} :
    IsMonotoneRadiusFun f ↔
      ∀ ⦃φ₁ φ₂ : lp (fun _ : B ↦ ℝ) ⊤⦄,
        (∀ t : B, 0 ≤ φ₁ t) → (∀ t : B, φ₁ t ≤ φ₂ t) → f φ₁ ≤ f φ₂ := Iff.rfl

/-- Definitional unfolding of `IsStrictlyMonotoneRadiusFun`. -/
theorem isStrictlyMonotoneRadiusFun_def {f : lp (fun _ : B ↦ ℝ) ⊤ → ℝ} :
    IsStrictlyMonotoneRadiusFun f ↔
      ∀ ⦃φ₁ φ₂ : lp (fun _ : B ↦ ℝ) ⊤⦄,
        (∀ t : B, 0 ≤ φ₁ t) → (∀ t : B, φ₁ t ≤ φ₂ t) → φ₁ ≠ φ₂ → f φ₁ < f φ₂ := Iff.rfl

/-- Definitional unfolding of `IsWeaklyStrictlyMonotoneRadiusFun`. -/
theorem isWeaklyStrictlyMonotoneRadiusFun_def {f : lp (fun _ : B ↦ ℝ) ⊤ → ℝ} :
    IsWeaklyStrictlyMonotoneRadiusFun f ↔
      ∀ ⦃φ₁ φ₂ : lp (fun _ : B ↦ ℝ) ⊤⦄,
        (∀ t : B, 0 ≤ φ₁ t) → (∀ t : B, φ₁ t < φ₂ t) → f φ₁ < f φ₂ := Iff.rfl

/-- Definitional unfolding of `IsCoerciveRadiusFun`. -/
theorem isCoerciveRadiusFun_def {f : lp (fun _ : B ↦ ℝ) ⊤ → ℝ} :
    IsCoerciveRadiusFun f ↔
      ∀ R : ℝ, ∃ M : ℝ, ∀ φ : lp (fun _ : B ↦ ℝ) ⊤, (∀ t : B, 0 ≤ φ t) → M ≤ ‖φ‖ → R ≤ f φ :=
  Iff.rfl

/-- Every strictly monotone radius functional is monotone. -/
theorem IsStrictlyMonotoneRadiusFun.isMonotoneRadiusFun {f : lp (fun _ : B ↦ ℝ) ⊤ → ℝ}
    (hf : IsStrictlyMonotoneRadiusFun f) : IsMonotoneRadiusFun f := by
  intro φ₁ φ₂ h0 hle
  rcases eq_or_ne φ₁ φ₂ with rfl | hne
  · exact le_rfl
  · exact (hf h0 hle hne).le

/-- On a nonempty domain `B`, every strictly monotone radius functional is weakly strictly
monotone. -/
theorem IsStrictlyMonotoneRadiusFun.isWeaklyStrictlyMonotoneRadiusFun [Nonempty B]
    {f : lp (fun _ : B ↦ ℝ) ⊤ → ℝ} (hf : IsStrictlyMonotoneRadiusFun f) :
    IsWeaklyStrictlyMonotoneRadiusFun f := by
  intro φ₁ φ₂ h0 hlt
  have hle : ∀ t : B, φ₁ t ≤ φ₂ t := fun t ↦ (hlt t).le
  have hne : φ₁ ≠ φ₂ := by
    intro heq
    obtain ⟨t₀⟩ := ‹Nonempty B›
    exact (hlt t₀).ne (congrFun (lp.ext_iff.mp heq) t₀)
  exact hf h0 hle hne

end RadiusFunctionProperties

/-! ### Distance Profiles, Generalized Radii, Restricted Centers, and Weighted Chebyshev Centers -/

section GeneralizedCenters

variable {X : Type*}

/-- The bounded distance profile `(‖x - a‖)_{a ∈ F}` in `lp (fun _ : F ↦ ℝ) ⊤` for a bounded
subset `F : Set X` (totalized to `0` when `F` is unbounded). -/
@[expose] noncomputable def distProfile [NormedAddCommGroup X] (x : X) (F : Set X) :
    lp (fun _ : F ↦ ℝ) ⊤ := by
  classical
  exact if hF : Bornology.IsBounded F then
    ⟨fun a : F ↦ ‖x - (a : X)‖, by
      rcases F.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
      · exact memℓp_infty ⟨0, by rintro _ ⟨a, _⟩; exact a.2.elim⟩
      · obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp hF
        refine memℓp_infty ⟨‖x - a₀‖ + D, ?_⟩
        rintro _ ⟨a, rfl⟩
        dsimp only
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        calc ‖x - (a : X)‖ ≤ ‖x - a₀‖ + ‖a₀ - (a : X)‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (x - a₀) (a₀ - (a : X))
          _ ≤ ‖x - a₀‖ + D := add_le_add_right (by simpa [dist_eq_norm] using hD ha₀ a.2) _⟩
  else 0

/-- Evaluation of `distProfile x F` at `a : F` when `F` is bounded. -/
@[simp, grind =]
theorem distProfile_apply [NormedAddCommGroup X] {x : X} {F : Set X} (hF : Bornology.IsBounded F)
    (a : F) :
    distProfile x F a = ‖x - (a : X)‖ := by
  classical
  unfold distProfile
  rw [dite_eq_left hF]

/-- Every distance profile is nonnegative. -/
theorem distProfile_nonneg [NormedAddCommGroup X] (x : X) (F : Set X) (a : F) :
    0 ≤ distProfile x F a := by
  classical
  by_cases hF : Bornology.IsBounded F
  · simp [hF, norm_nonneg]
  · unfold distProfile; rw [dite_eq_right hF]; rfl

/-- The map `x ↦ distProfile x F` is `1`-Lipschitz when `F` is bounded. -/
theorem lipschitzWith_distProfile [NormedAddCommGroup X] {F : Set X} (hF : Bornology.IsBounded F) :
    LipschitzWith 1 (fun x : X ↦ distProfile x F) := by
  refine LipschitzWith.mk_one fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine lp.norm_le_of_forall_le (norm_nonneg _) fun a ↦ ?_
  rw [lp.coeFn_sub, Pi.sub_apply, distProfile_apply hF, distProfile_apply hF, Real.norm_eq_abs]
  calc |‖x - (a : X)‖ - ‖y - (a : X)‖|
      ≤ ‖(x - (a : X)) - (y - (a : X))‖ := abs_norm_sub_norm_le _ _
    _ = ‖x - y‖ := by rw [sub_sub_sub_cancel_right]

/-- Distance bound between `distProfile x F` and `distProfile y F` for bounded `F`. -/
theorem dist_distProfile_le [NormedAddCommGroup X] {x y : X} {F : Set X}
    (hF : Bornology.IsBounded F) :
    dist (distProfile x F) (distProfile y F) ≤ ‖x - y‖ := by
  simpa [dist_eq_norm] using (lipschitzWith_distProfile hF).dist_le_mul x y

/-- The distance profile map `x ↦ distProfile x F` is continuous when `F` is bounded. -/
theorem continuous_distProfile [NormedAddCommGroup X] {F : Set X} (hF : Bornology.IsBounded F) :
    Continuous (fun x : X ↦ distProfile x F) :=
  (lipschitzWith_distProfile hF).continuous

/-- The generalized $f$-radius $r_f(x, F) = f((\|x - a\|)_{a \in F})$ of a bounded set `F`
from `x : X`. -/
@[expose] noncomputable def radiusFun [NormedAddCommGroup X] (F : Set X)
    (f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ) (x : X) : ℝ :=
  f (distProfile x F)

/-- Definitional unfolding of `radiusFun`. -/
theorem radiusFun_def [NormedAddCommGroup X] (F : Set X) (f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ)
    (x : X) :
    radiusFun F f x = f (distProfile x F) := by
  unfold radiusFun; rfl

/-- Continuity of `x ↦ radiusFun F f x` when `f` is continuous and `F` is bounded. -/
theorem continuous_radiusFun [NormedAddCommGroup X] {F : Set X} {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ}
    (hf : Continuous f) (hF : Bornology.IsBounded F) :
    Continuous (fun x : X ↦ radiusFun F f x) :=
  hf.comp (continuous_distProfile hF)

/-- The restricted $f$-radius $\mathrm{rad}_Y^f(F) = \inf_{y \in Y} r_f(y, F)$. -/
@[expose] noncomputable def restrictedRadius [NormedAddCommGroup X] (Y F : Set X)
    (f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ) : ℝ :=
  sInf ((fun y : X ↦ radiusFun F f y) '' Y)

/-- Definitional unfolding of `restrictedRadius`. -/
theorem restrictedRadius_def [NormedAddCommGroup X] (Y F : Set X)
    (f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ) :
    restrictedRadius Y F f = sInf ((fun y : X ↦ radiusFun F f y) '' Y) := by
  unfold restrictedRadius; rfl

/-- Monotonicity of `restrictedRadius` in `Y`: enlarging `Y` decreases `restrictedRadius`. -/
theorem restrictedRadius_anti [NormedAddCommGroup X] {Y₁ Y₂ : Set X} (hsub : Y₁ ⊆ Y₂) {F : Set X}
    (f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ) (hbdd : BddBelow ((fun y : X ↦ radiusFun F f y) '' Y₂))
    (hne : Y₁.Nonempty) :
    restrictedRadius Y₂ F f ≤ restrictedRadius Y₁ F f :=
  csInf_le_csInf hbdd (hne.image _) (Set.image_mono hsub)

/-- Upper bound `restrictedRadius Y F f ≤ radiusFun F f y` for `y ∈ Y` when bounded below. -/
theorem restrictedRadius_le_radiusFun [NormedAddCommGroup X] {Y F : Set X}
    {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ} (hbdd : BddBelow ((fun z : X ↦ radiusFun F f z) '' Y))
    {y : X} (hy : y ∈ Y) :
    restrictedRadius Y F f ≤ radiusFun F f y :=
  csInf_le hbdd ⟨y, hy, rfl⟩

/-- Lower bound `c ≤ restrictedRadius Y F f` when `Y` is nonempty and `c ≤ radiusFun F f y` for
all `y ∈ Y`. -/
theorem le_restrictedRadius [NormedAddCommGroup X] {Y : Set X} (hne : Y.Nonempty) {F : Set X}
    {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ} {c : ℝ} (hc : ∀ y ∈ Y, c ≤ radiusFun F f y) :
    c ≤ restrictedRadius Y F f :=
  le_csInf (hne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hc y hy)

/-- When `f` is monotone on $\ell_\infty(F)_+$, `radiusFun F f` is bounded below by `f 0`. -/
theorem bddBelow_radiusFun_image_of_isMonotoneRadiusFun [NormedAddCommGroup X] (Y : Set X)
    {F : Set X} {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ} (hf : IsMonotoneRadiusFun f) :
    BddBelow ((fun y : X ↦ radiusFun F f y) '' Y) :=
  ⟨f 0, by rintro _ ⟨y, _, rfl⟩; exact hf (fun _ ↦ le_rfl) (fun a ↦ distProfile_nonneg y F a)⟩

/-- The set $\mathrm{Cent}_Y^f(F) = \{y \in Y : r_f(y, F) = \mathrm{rad}_Y^f(F)\}$ of
restricted $f$-centers of `F` in `Y`. -/
@[expose] noncomputable def restrictedCenters [NormedAddCommGroup X] (Y F : Set X)
    (f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ) : Set X :=
  {y ∈ Y | radiusFun F f y = restrictedRadius Y F f}

/-- Definitional unfolding of `restrictedCenters`. -/
theorem restrictedCenters_def [NormedAddCommGroup X] (Y F : Set X)
    (f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ) :
    restrictedCenters Y F f = {y ∈ Y | radiusFun F f y = restrictedRadius Y F f} := by
  unfold restrictedCenters; rfl

/-- Every restricted $f$-center in `Y` belongs to `Y`. -/
theorem restrictedCenters_subset [NormedAddCommGroup X] (Y F : Set X)
    (f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ) :
    restrictedCenters Y F f ⊆ Y :=
  fun _ hy ↦ hy.1

/-- Characterization of restricted $f$-centers as minimizers over `Y` (when bounded below). -/
theorem mem_restrictedCenters_iff [NormedAddCommGroup X] {Y F : Set X}
    {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ} (hbdd : BddBelow ((fun z : X ↦ radiusFun F f z) '' Y))
    {y : X} :
    y ∈ restrictedCenters Y F f ↔ y ∈ Y ∧ ∀ z ∈ Y, radiusFun F f y ≤ radiusFun F f z := by
  refine ⟨fun ⟨hy, heq⟩ ↦ ⟨hy, fun z hz ↦ heq ▸ restrictedRadius_le_radiusFun hbdd hz⟩,
    fun ⟨hy, hmin⟩ ↦ ⟨hy, le_antisymm ?_ (restrictedRadius_le_radiusFun hbdd hy)⟩⟩
  exact le_restrictedRadius ⟨y, hy⟩ hmin

/-- Characterization of restricted $f$-centers as minimizers over `Y` for monotone `f`. -/
theorem mem_restrictedCenters_iff_of_monotone [NormedAddCommGroup X] {Y F : Set X}
    {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ} (hf : IsMonotoneRadiusFun f) {y : X} :
    y ∈ restrictedCenters Y F f ↔ y ∈ Y ∧ ∀ z ∈ Y, radiusFun F f y ≤ radiusFun F f z :=
  mem_restrictedCenters_iff (bddBelow_radiusFun_image_of_isMonotoneRadiusFun Y hf)

/-- The weighted supremum functional $\varphi \mapsto \sup_{t \in F} \rho(t) \varphi(t)$ on
`lp (fun _ : F ↦ ℝ) ⊤` associated to a weight $\rho \in \ell_\infty(F)$. -/
@[expose] noncomputable def weightedSupFun (F : Set X) (ρ φ : lp (fun _ : F ↦ ℝ) ⊤) : ℝ :=
  sSup (Set.range fun t : F ↦ ρ t * φ t)

/-- Definitional unfolding of `weightedSupFun`. -/
theorem weightedSupFun_apply (F : Set X) (ρ φ : lp (fun _ : F ↦ ℝ) ⊤) :
    weightedSupFun F ρ φ = sSup (Set.range fun t : F ↦ ρ t * φ t) := by
  unfold weightedSupFun; rfl

private lemma weightedSupFun_empty (ρ φ : lp (fun _ : (∅ : Set X) ↦ ℝ) ⊤) :
    weightedSupFun (∅ : Set X) ρ φ = 0 := by
  have h : Set.range (fun t : (∅ : Set X) ↦ ρ t * φ t) = ∅ :=
    Set.range_eq_empty_iff.mpr ⟨fun t ↦ t.2.elim⟩
  rw [weightedSupFun_apply, h, Real.sSup_empty]

private lemma bddAbove_weighted_range {F : Set X} (ρ φ : lp (fun _ : F ↦ ℝ) ⊤) :
    BddAbove (Set.range fun t : F ↦ ρ t * φ t) := by
  refine ⟨‖ρ‖ * ‖φ‖, ?_⟩
  rintro _ ⟨t, rfl⟩
  calc ρ t * φ t ≤ |ρ t * φ t| := le_abs_self _
    _ = |ρ t| * |φ t| := abs_mul _ _
    _ ≤ ‖ρ‖ * ‖φ‖ :=
        mul_le_mul (lp.norm_apply_le_norm (p := ⊤) ENNReal.top_ne_zero ρ t)
          (lp.norm_apply_le_norm (p := ⊤) ENNReal.top_ne_zero φ t)
          (abs_nonneg _) (norm_nonneg _)

/-- Pointwise bound `ρ t * φ t ≤ weightedSupFun F ρ φ`. -/
theorem mul_apply_le_weightedSupFun {F : Set X} (ρ φ : lp (fun _ : F ↦ ℝ) ⊤) (t : F) :
    ρ t * φ t ≤ weightedSupFun F ρ φ :=
  le_csSup (bddAbove_weighted_range ρ φ) ⟨t, rfl⟩

/-- Upper-bound characterization of `weightedSupFun F ρ φ ≤ c` when `F` is nonempty. -/
theorem weightedSupFun_le_iff {F : Set X} (hF : F.Nonempty) (ρ φ : lp (fun _ : F ↦ ℝ) ⊤) {c : ℝ} :
    weightedSupFun F ρ φ ≤ c ↔ ∀ t : F, ρ t * φ t ≤ c := by
  have : Nonempty F := hF.to_subtype
  exact ⟨fun h t ↦ (mul_apply_le_weightedSupFun ρ φ t).trans h,
    fun h ↦ csSup_le (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact h t)⟩

/-- Nonnegativity of `weightedSupFun F ρ φ` when `∀ t : F, 0 ≤ ρ t` and `∀ t : F, 0 ≤ φ t`. -/
theorem weightedSupFun_nonneg {F : Set X} {ρ φ : lp (fun _ : F ↦ ℝ) ⊤} (hρ : ∀ t : F, 0 ≤ ρ t)
    (hφ : ∀ t : F, 0 ≤ φ t) :
    0 ≤ weightedSupFun F ρ φ := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · rw [weightedSupFun_empty]
  · obtain ⟨x₀, hx₀⟩ := hF
    let t₀ : F := ⟨x₀, hx₀⟩
    exact (mul_nonneg (hρ t₀) (hφ t₀)).trans (mul_apply_le_weightedSupFun ρ φ t₀)

/-- `weightedSupFun F ρ` is monotone on $\ell_\infty(F)_+$ whenever `∀ t : F, 0 ≤ ρ t`. -/
theorem isMonotoneRadiusFun_weightedSupFun {F : Set X} {ρ : lp (fun _ : F ↦ ℝ) ⊤}
    (hρ : ∀ t : F, 0 ≤ ρ t) :
    IsMonotoneRadiusFun (weightedSupFun F ρ) := by
  intro φ₁ φ₂ _ hle
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp [weightedSupFun_empty]
  · rw [weightedSupFun_le_iff hF]
    intro t
    exact (mul_le_mul_of_nonneg_left (hle t) (hρ t)).trans (mul_apply_le_weightedSupFun ρ φ₂ t)

/-- `weightedSupFun F ρ` is `‖ρ‖₊`-Lipschitz on `lp (fun _ : F ↦ ℝ) ⊤`. -/
theorem lipschitzWith_weightedSupFun {F : Set X} (ρ : lp (fun _ : F ↦ ℝ) ⊤) :
    LipschitzWith ‖ρ‖₊ (weightedSupFun F ρ) := by
  refine LipschitzWith.of_dist_le_mul fun φ₁ φ₂ ↦ ?_
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp only [weightedSupFun_empty]; rw [dist_self]; positivity
  · have hhalf (ψ₁ ψ₂ : lp (fun _ : F ↦ ℝ) ⊤) :
        weightedSupFun F ρ ψ₁ - weightedSupFun F ρ ψ₂ ≤ ‖ρ‖ * dist ψ₁ ψ₂ := by
      rw [sub_le_iff_le_add', weightedSupFun_le_iff hF]
      intro t
      have hdiff : ρ t * ψ₁ t - ρ t * ψ₂ t ≤ ‖ρ‖ * dist ψ₁ ψ₂ := by
        calc ρ t * ψ₁ t - ρ t * ψ₂ t
            = ρ t * (ψ₁ t - ψ₂ t) := by ring
          _ ≤ |ρ t * (ψ₁ t - ψ₂ t)| := le_abs_self _
          _ = ‖ρ t‖ * ‖(ψ₁ - ψ₂) t‖ := by
              rw [abs_mul, Real.norm_eq_abs, Real.norm_eq_abs, lp.coeFn_sub, Pi.sub_apply]
          _ ≤ ‖ρ‖ * dist ψ₁ ψ₂ := by
              rw [dist_eq_norm]
              exact mul_le_mul (lp.norm_apply_le_norm (p := ⊤) ENNReal.top_ne_zero ρ t)
                (lp.norm_apply_le_norm (p := ⊤) ENNReal.top_ne_zero (ψ₁ - ψ₂) t)
                (norm_nonneg _) (norm_nonneg _)
      linarith [mul_apply_le_weightedSupFun ρ ψ₂ t]
    rw [Real.dist_eq, abs_sub_le_iff, coe_nnNorm]
    exact ⟨hhalf φ₁ φ₂, (hhalf φ₂ φ₁).trans_eq (by rw [dist_comm])⟩

/-- Continuity of `weightedSupFun F ρ` on `lp (fun _ : F ↦ ℝ) ⊤`. -/
theorem continuous_weightedSupFun {F : Set X} (ρ : lp (fun _ : F ↦ ℝ) ⊤) :
    Continuous (weightedSupFun F ρ) :=
  (lipschitzWith_weightedSupFun ρ).continuous

/-- Coercivity of `weightedSupFun F ρ` when `ρ` is uniformly bounded below by a positive constant
`c > 0`. -/
theorem isCoerciveRadiusFun_weightedSupFun {F : Set X} {ρ : lp (fun _ : F ↦ ℝ) ⊤} {c : ℝ}
    (hc : 0 < c) (hρ : ∀ t : F, c ≤ ρ t) :
    IsCoerciveRadiusFun (weightedSupFun F ρ) := by
  intro R
  refine ⟨max 0 (R / c), fun φ hφ hnorm ↦ ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | hF
  · have h0 : ‖φ‖ ≤ 0 := lp.norm_le_of_forall_le le_rfl fun t ↦ t.2.elim
    have hR : R / c ≤ 0 := (le_max_right 0 (R / c)).trans (hnorm.trans h0)
    have hR0 : R ≤ 0 := ((div_le_iff₀ hc).mp hR).trans_eq (zero_mul c)
    simpa [weightedSupFun_empty] using hR0
  · have hbound : c * ‖φ‖ ≤ weightedSupFun F ρ φ := by
      have hle_div : ‖φ‖ ≤ weightedSupFun F ρ φ / c := by
        refine lp.norm_le_of_forall_le (div_nonneg (weightedSupFun_nonneg
          (fun t ↦ hc.le.trans (hρ t)) hφ) hc.le) fun t ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (hφ t), le_div_iff₀ hc, mul_comm]
        exact (mul_le_mul_of_nonneg_right (hρ t) (hφ t)).trans
          (mul_apply_le_weightedSupFun ρ φ t)
      exact (mul_le_mul_of_nonneg_left hle_div hc.le).trans_eq (mul_div_cancel₀ _ hc.ne')
    calc R = c * (R / c) := (mul_div_cancel₀ R hc.ne').symm
      _ ≤ c * max 0 (R / c) := mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le
      _ ≤ c * ‖φ‖ := mul_le_mul_of_nonneg_left hnorm hc.le
      _ ≤ weightedSupFun F ρ φ := hbound

/-- The weighted Chebyshev radius $r_\rho(x, F) = \sup_{t \in F} \rho(t) \|x - t\|$. -/
@[expose] noncomputable def weightedRadius [NormedAddCommGroup X] {F : Set X}
    (ρ : lp (fun _ : F ↦ ℝ) ⊤) (x : X) : ℝ :=
  radiusFun F (weightedSupFun F ρ) x

/-- Definitional unfolding of `weightedRadius`. -/
theorem weightedRadius_def [NormedAddCommGroup X] {F : Set X} (ρ : lp (fun _ : F ↦ ℝ) ⊤) (x : X) :
    weightedRadius ρ x = radiusFun F (weightedSupFun F ρ) x := rfl

/-- The restricted weighted Chebyshev radius
$\mathrm{rad}_Y^\rho(F) = \inf_{y \in Y} r_\rho(y, F)$. -/
@[expose] noncomputable def restrictedWeightedRadius [NormedAddCommGroup X] (Y : Set X) {F : Set X}
    (ρ : lp (fun _ : F ↦ ℝ) ⊤) : ℝ :=
  restrictedRadius Y F (weightedSupFun F ρ)

/-- Definitional unfolding of `restrictedWeightedRadius`. -/
theorem restrictedWeightedRadius_def [NormedAddCommGroup X] (Y : Set X) {F : Set X}
    (ρ : lp (fun _ : F ↦ ℝ) ⊤) :
    restrictedWeightedRadius Y ρ = restrictedRadius Y F (weightedSupFun F ρ) := rfl

/-- The set $\mathrm{Cent}_Y^\rho(F)$ of restricted weighted Chebyshev centers of `F` in `Y`. -/
@[expose] noncomputable def restrictedWeightedCenters [NormedAddCommGroup X] (Y : Set X) {F : Set X}
    (ρ : lp (fun _ : F ↦ ℝ) ⊤) : Set X :=
  restrictedCenters Y F (weightedSupFun F ρ)

/-- Definitional unfolding of `restrictedWeightedCenters`. -/
theorem restrictedWeightedCenters_def [NormedAddCommGroup X] (Y : Set X) {F : Set X}
    (ρ : lp (fun _ : F ↦ ℝ) ⊤) :
    restrictedWeightedCenters Y ρ = restrictedCenters Y F (weightedSupFun F ρ) := rfl

/-- Characterization of `weightedRadius ρ x ≤ r` for nonempty bounded `F`. -/
theorem weightedRadius_le_iff [NormedAddCommGroup X] {F : Set X} (hne : F.Nonempty)
    (hbdd : Bornology.IsBounded F) (ρ : lp (fun _ : F ↦ ℝ) ⊤) {x : X} {r : ℝ} :
    weightedRadius ρ x ≤ r ↔ ∀ t : F, ρ t * ‖x - (t : X)‖ ≤ r := by
  rw [weightedRadius, radiusFun_def, weightedSupFun_le_iff hne]
  simp_rw [distProfile_apply hbdd]

/-- Ball-intersection characterization
`weightedRadius ρ x ≤ 1 ↔ x ∈ ⋂ t : F, closedBall t (ρ t)⁻¹` for positive weights. -/
theorem weightedRadius_le_one_iff [NormedAddCommGroup X] {F : Set X} (hne : F.Nonempty)
    (hbdd : Bornology.IsBounded F) {ρ : lp (fun _ : F ↦ ℝ) ⊤} (hρ : ∀ t : F, 0 < ρ t) {x : X} :
    weightedRadius ρ x ≤ 1 ↔ x ∈ ⋂ t : F, Metric.closedBall (t : X) (ρ t)⁻¹ := by
  rw [weightedRadius_le_iff hne hbdd ρ, Set.mem_iInter]
  refine forall_congr' fun t ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc ‖x - (t : X)‖ = (ρ t)⁻¹ * (ρ t * ‖x - (t : X)‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ (hρ t).ne', one_mul]
      _ ≤ (ρ t)⁻¹ * 1 := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (hρ t).le)
      _ = (ρ t)⁻¹ := mul_one _
  · calc ρ t * ‖x - (t : X)‖ ≤ ρ t * (ρ t)⁻¹ := mul_le_mul_of_nonneg_left h (hρ t).le
      _ = 1 := mul_inv_cancel₀ (hρ t).ne'

/-- The constant unit weight `1 ∈ ℓ∞(F)` used to define unweighted Chebyshev radii. -/
@[expose] noncomputable def unitWeight (F : Set X) : lp (fun _ : F ↦ ℝ) ⊤ :=
  ⟨1, one_memℓp_infty⟩

@[simp]
theorem unitWeight_apply (F : Set X) (t : F) : unitWeight F t = 1 := rfl

/-- The unweighted Chebyshev radius $r(x, F) = \sup_{t \in F} \|x - t\|$. -/
@[expose] noncomputable def chebyshevRadius [NormedAddCommGroup X] (x : X) (F : Set X) : ℝ :=
  weightedRadius (unitWeight F) x

/-- Definitional unfolding of `chebyshevRadius`. -/
theorem chebyshevRadius_def [NormedAddCommGroup X] (x : X) (F : Set X) :
    chebyshevRadius x F = weightedRadius (unitWeight F) x := rfl

/-- The restricted Chebyshev radius $\mathrm{rad}_Y(F) = \inf_{y \in Y} r(y, F)$. -/
@[expose] noncomputable def restrictedChebyshevRadius [NormedAddCommGroup X]
    (Y : Set X) (F : Set X) : ℝ :=
  restrictedWeightedRadius Y (unitWeight F)

/-- Definitional unfolding of `restrictedChebyshevRadius`. -/
theorem restrictedChebyshevRadius_def [NormedAddCommGroup X] (Y : Set X) (F : Set X) :
    restrictedChebyshevRadius Y F = restrictedRadius Y F (weightedSupFun F (unitWeight F)) := by
  unfold restrictedChebyshevRadius restrictedWeightedRadius; rfl

/-- The set $\mathrm{Cent}_Y(F)$ of restricted Chebyshev centers of `F` in `Y`. -/
@[expose] noncomputable def restrictedChebyshevCenters [NormedAddCommGroup X]
    (Y : Set X) (F : Set X) : Set X :=
  restrictedWeightedCenters Y (unitWeight F)

/-- Definitional unfolding of `restrictedChebyshevCenters`. -/
theorem restrictedChebyshevCenters_def [NormedAddCommGroup X] (Y : Set X) (F : Set X) :
    restrictedChebyshevCenters Y F = restrictedWeightedCenters Y (unitWeight F) := rfl

/-- Formula `chebyshevRadius x F = sSup (Set.range fun t : F ↦ ‖x - t‖)` for bounded `F`. -/
theorem chebyshevRadius_eq_sSup [NormedAddCommGroup X] (x : X) {F : Set X}
    (hbdd : Bornology.IsBounded F) :
    chebyshevRadius x F = sSup (Set.range fun t : F ↦ ‖x - (t : X)‖) := by
  simp [chebyshevRadius, weightedRadius, radiusFun, weightedSupFun, distProfile_apply hbdd]

/-- Nonnegativity of `chebyshevRadius x F`. -/
theorem chebyshevRadius_nonneg [NormedAddCommGroup X] (x : X) (F : Set X) :
    0 ≤ chebyshevRadius x F :=
  weightedSupFun_nonneg (fun _ ↦ zero_le_one) (distProfile_nonneg x F)

/-- Nonnegativity of `restrictedChebyshevRadius Y F`. -/
theorem restrictedChebyshevRadius_nonneg [NormedAddCommGroup X] (Y : Set X) (F : Set X) :
    0 ≤ restrictedChebyshevRadius Y F :=
  Real.sInf_nonneg (by rintro _ ⟨y, _, rfl⟩; exact chebyshevRadius_nonneg y F)

/-- Ball-containment characterization `chebyshevRadius x F ≤ r ↔ ∀ t : F, ‖x - t‖ ≤ r` for
nonempty bounded `F`. -/
theorem chebyshevRadius_le_iff [NormedAddCommGroup X] {F : Set X} (hne : F.Nonempty)
    (hbdd : Bornology.IsBounded F) {x : X} {r : ℝ} :
    chebyshevRadius x F ≤ r ↔ ∀ t : F, ‖x - (t : X)‖ ≤ r := by
  simpa [chebyshevRadius] using weightedRadius_le_iff hne hbdd (unitWeight F)

/-- The triplet $(X, Y, \mathfrak{F})$ has the *restricted $\mathscr{F}$-center property*
($\mathscr{F}$-`rcp`) if $\mathrm{Cent}_Y^f(F) \neq \emptyset$ for all $F \in \mathfrak{F}$ and
$f \in \mathscr{F}(F)$. -/
@[expose] def HasRestrictedFCenterProp [NormedAddCommGroup X] (Y : Set X) (𝔉 : Set (Set X))
    (ℱ : ∀ F : Set X, Set (lp (fun _ : F ↦ ℝ) ⊤ → ℝ)) : Prop :=
  ∀ F ∈ 𝔉, ∀ f ∈ ℱ F, (restrictedCenters Y F f).Nonempty

/-- Definitional unfolding of `HasRestrictedFCenterProp`. -/
theorem hasRestrictedFCenterProp_def [NormedAddCommGroup X] (Y : Set X) (𝔉 : Set (Set X))
    (ℱ : ∀ F : Set X, Set (lp (fun _ : F ↦ ℝ) ⊤ → ℝ)) :
    HasRestrictedFCenterProp Y 𝔉 ℱ ↔
      ∀ F ∈ 𝔉, ∀ f ∈ ℱ F, (restrictedCenters Y F f).Nonempty := Iff.rfl

/-- The triplet $(X, Y, \mathfrak{F})$ has the *restricted weighted Chebyshev center property*
(`wrcp`) if $\mathrm{Cent}_Y^\rho(F) \neq \emptyset$ for all $F \in \mathfrak{F}$ and
nonnegative weights $\rho \in \ell_\infty(F)$. -/
@[expose] def HasRestrictedWeightedChebyshevProp [NormedAddCommGroup X] (Y : Set X)
    (𝔉 : Set (Set X)) : Prop :=
  ∀ F ∈ 𝔉, ∀ ρ : lp (fun _ : F ↦ ℝ) ⊤, (∀ t : F, 0 ≤ ρ t) →
    (restrictedWeightedCenters Y ρ).Nonempty

/-- Definitional unfolding of `HasRestrictedWeightedChebyshevProp`. -/
theorem hasRestrictedWeightedChebyshevProp_def [NormedAddCommGroup X] (Y : Set X)
    (𝔉 : Set (Set X)) :
    HasRestrictedWeightedChebyshevProp Y 𝔉 ↔
      ∀ F ∈ 𝔉, ∀ ρ : lp (fun _ : F ↦ ℝ) ⊤, (∀ t : F, 0 ≤ ρ t) →
        (restrictedWeightedCenters Y ρ).Nonempty := Iff.rfl

/-- `HasRestrictedWeightedChebyshevProp` is the specialization of `HasRestrictedFCenterProp`
to the family of nonnegative weighted supremum functionals. -/
theorem hasRestrictedWeightedChebyshevProp_iff_hasRestrictedFCenterProp [NormedAddCommGroup X]
    (Y : Set X) (𝔉 : Set (Set X)) :
    HasRestrictedWeightedChebyshevProp Y 𝔉 ↔
      HasRestrictedFCenterProp Y 𝔉
        (fun F ↦ Set.range fun ρ : {ρ : lp (fun _ : F ↦ ℝ) ⊤ // ∀ t : F, 0 ≤ ρ t} ↦
          weightedSupFun F ρ.1) := by
  refine ⟨fun h F hF _ ⟨⟨ρ, hρ⟩, h_eq⟩ ↦ h_eq ▸ h F hF ρ hρ, fun h F hF ρ hρ ↦ ?_⟩
  have hmem : weightedSupFun F ρ ∈
      Set.range fun ρ' : {ρ' : lp (fun _ : F ↦ ℝ) ⊤ // ∀ t : F, 0 ≤ ρ' t} ↦
        weightedSupFun F ρ'.1 := ⟨⟨ρ, hρ⟩, rfl⟩
  exact h F hF _ hmem

end GeneralizedCenters

end Papers.arxiv_2311_15818
