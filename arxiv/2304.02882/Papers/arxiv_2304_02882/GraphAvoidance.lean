module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin B. Bruce, Malabika Pramanik,
   "Two-point patterns determined by curves", arXiv:2304.02882 (2025-08-20),
   https://arxiv.org/abs/2304.02882, DOI: https://doi.org/10.1007/s00208-025-03254-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02882.HighDimGraph
public import Papers.arxiv_2304_02882.Standardization

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.Analysis.Calculus.ContDiff.IntervalExtension
import TauCeti.Analysis.Calculus.Hadamard
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz

/-!
# Avoidability and Quantitative Partial-Avoidance of Graph-Like Curves

This module formalizes graph-like curves, ordinary smooth graphs, subtype, the orthogonal-frame
and Taylor bounds on compact intervals, the hyperplane avoidance lemma, the unified avoidance
theorem for graph-like parametrizations with vanishing normal derivatives up to order `n - 1`,
avoidability of infinite-type graph-like curves, quantitative partial-avoidance for graph-like
curves of exact type `N` and subtype `m`, the sharpness upper bound `ε ≤ (d - 1) / N` on uniform
unavoidability thresholds, and concrete `[Nontrivial]` witnesses.

## Main declarations

* **Graph-like curves, ordinary smooth graphs, and subtype**:
  * `IsGraphLikeParam`, `isGraphLikeParam_def`,
    `isGraphLikeParam_iff`,
    `IsGraphLikeParam.zero_mem_Icc_and_apply_zero`.
  * `IsGraphLikeCurveWith`, `isGraphLikeCurveWith_def`,
    `isGraphLikeCurveWith_iff`,
    `isGraphLikeCurveWith_image_continuousLinearEquiv`.
  * `IsGraphLikeCurve`, `isGraphLikeCurve_def`,
    `isGraphLikeCurve_iff`, `IsGraphLikeCurve.isSmoothCurve`,
    `isGraphLikeCurve_image_continuousLinearEquiv`.
  * `HasGraphLikeSubtype`, `hasGraphLikeSubtype_def`,
    `hasGraphLikeSubtype_iff`,
    `hasGraphLikeSubtype_image_continuousLinearEquiv`.
  * `IsSmoothGraphCurve`, `isSmoothGraphCurve_def`,
    `isSmoothGraphCurve_iff`, `IsSmoothGraphCurve.zero_mem`,
    `IsSmoothGraphCurve.isGraphLikeCurveWith_one`,
    `IsSmoothGraphCurve.hasGraphLikeSubtype_one`,
    `IsSmoothGraphCurve.isGraphLikeCurve`.
* **Orthogonal basis helper and smooth Taylor bounds on `[a, b]`**:
  * `exists_linearIsometryEquiv_single_zero`.
  * `exists_abs_le_mul_abs_pow_of_iteratedDerivWithin_eq_zero`.
  * `exists_mul_abs_pow_le_norm_of_iteratedDerivWithin_ne_zero`.
* **Hyperplane avoidance, unified avoidance, avoidability, partial-avoidance, and optimality**:
  * `exists_compact_hyperplane_avoiding_of_isGraphLikeCurve`.
  * `exists_compact_avoiding_of_isGraphLikeParam_orthog`.
  * `isAvoidableSet_of_isGraphLikeCurve_not_isFiniteType`.
  * `exists_avoiding_set_of_isGraphLikeCurve_type_subtype`.
  * `unavoidabilityThreshold_le_of_exactType`.
* **Concrete `[Nontrivial]` witnesses**:
  * `isSmoothGraphCurve_parabola`,
    `hasGraphLikeSubtype_parabola_one`,
    `isSmoothGraphCurve_flatCurve`,
    `isAvoidableSet_flatCurve_image`.

## Source correspondence

All anchors refer to `main.tex`:

* Smooth graph curves (`\label{graph result}`, Section 1.1, lines 275–283):
  `IsSmoothGraphCurve`, `IsSmoothGraphCurve.isGraphLikeCurve`.
* Graph-like curves and subtype (Section 4, lines 599–610 and 678–679):
  `IsGraphLikeParam`, `IsGraphLikeCurveWith`,
  `IsGraphLikeCurve`, `HasGraphLikeSubtype`.
* Avoidability of infinite-type graph-like curves (`\label{generalized-graph-lemma}`,
  Section 4, lines 612–676):
  `exists_compact_avoiding_of_isGraphLikeParam_orthog`,
  `isAvoidableSet_of_isGraphLikeCurve_not_isFiniteType`.
* Quantitative partial-avoidance for graph-like curves of type `N` and subtype `m`
  (`\label{partial-avoidance graphs}`, Section 4.2, lines 678–684, and Appendix 10.2,
  lines 1378–1393): `exists_avoiding_set_of_isGraphLikeCurve_type_subtype`.
* Threshold upper bound `ε ≤ (d - 1) / N` (Section 4.2, line 685):
  `unavoidabilityThreshold_le_of_exactType`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise ContDiff Topology ENNReal NNReal

open MeasureTheory

namespace Papers.arxiv_2304_02882

/-! ### 1. Graph-Like Curves, Ordinary Smooth Graphs, and Subtype -/

section GraphLikeDefs

variable {d : ℕ}

/-- `IsGraphLikeParam hd Φ a b m` states that `Φ : ℝ → EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) is a
smooth curve on `[a, b]` whose `0`-th coordinate factors as `Φ t ⟨0, hd⟩ = t ^ m * φ t` for some
`m ≥ 1` and a smooth function `φ` on `[a, b]` bounded away from `0` in absolute value. -/
def IsGraphLikeParam (hd : 1 ≤ d) (Φ : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) (m : ℕ) : Prop :=
  IsSmoothCurveOn Φ a b ∧ 1 ≤ m ∧
    ∃ φ : ℝ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) φ (Set.Icc a b) ∧
      (∃ c₁ > 0, ∀ t ∈ Set.Icc a b, c₁ ≤ |φ t|) ∧
      ∀ t ∈ Set.Icc a b, Φ t ⟨0, hd⟩ = t ^ m * φ t

/-- Definitional unfolding of `IsGraphLikeParam`. -/
theorem isGraphLikeParam_def (hd : 1 ≤ d) (Φ : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) (m : ℕ) :
    IsGraphLikeParam hd Φ a b m =
      (IsSmoothCurveOn Φ a b ∧ 1 ≤ m ∧
        ∃ φ : ℝ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) φ (Set.Icc a b) ∧
          (∃ c₁ > 0, ∀ t ∈ Set.Icc a b, c₁ ≤ |φ t|) ∧
          ∀ t ∈ Set.Icc a b, Φ t ⟨0, hd⟩ = t ^ m * φ t) := rfl

@[simp, grind =]
theorem isGraphLikeParam_iff {hd : 1 ≤ d} {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ} {m : ℕ} :
    IsGraphLikeParam hd Φ a b m ↔
      IsSmoothCurveOn Φ a b ∧ 1 ≤ m ∧
        ∃ φ : ℝ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) φ (Set.Icc a b) ∧
          (∃ c₁ > 0, ∀ t ∈ Set.Icc a b, c₁ ≤ |φ t|) ∧
          ∀ t ∈ Set.Icc a b, Φ t ⟨0, hd⟩ = t ^ m * φ t := Iff.rfl

/-- If `Φ` is a graph-like parametrization on `[a, b]` whose image contains `0`, then `0 ∈ [a, b]`
and `Φ 0 = 0`. -/
theorem IsGraphLikeParam.zero_mem_Icc_and_apply_zero {hd : 1 ≤ d}
    {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ} {m : ℕ}
    (hΦ : IsGraphLikeParam hd Φ a b m) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Φ '' Set.Icc a b) :
    (0 : ℝ) ∈ Set.Icc a b ∧ Φ 0 = 0 := by
  rcases hΦ with ⟨_, _, φ, _, ⟨c₁, hc₁, hφ_lb⟩, hΦ0⟩
  rcases h0 with ⟨t₀, ht₀, hΦt₀⟩
  have h0coord : t₀ ^ m * φ t₀ = 0 := by
    rw [← hΦ0 t₀ ht₀, hΦt₀]
    rfl
  have hφ_ne : φ t₀ ≠ 0 := fun hzero ↦ by
    have := hφ_lb t₀ ht₀
    rw [hzero, abs_zero] at this
    linarith
  have ht₀_zero : t₀ = 0 :=
    (pow_eq_zero_iff'.mp ((mul_eq_zero.mp h0coord).resolve_right hφ_ne)).1
  subst ht₀_zero
  exact ⟨ht₀, hΦt₀⟩

/-- `IsGraphLikeCurveWith hd Γ m` states that `Γ ⊆ EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) can be
mapped by an invertible continuous linear transformation `L` onto the image of a graph-like
parametrization of order `m`. -/
def IsGraphLikeCurveWith (hd : 1 ≤ d) (Γ : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ) : Prop :=
  ∃ (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (Φ : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ),
    IsGraphLikeParam hd Φ a b m ∧ L '' Γ = Φ '' Set.Icc a b

/-- Definitional unfolding of `IsGraphLikeCurveWith`. -/
theorem isGraphLikeCurveWith_def (hd : 1 ≤ d) (Γ : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ) :
    IsGraphLikeCurveWith hd Γ m =
      ∃ (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
        (Φ : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ),
        IsGraphLikeParam hd Φ a b m ∧ L '' Γ = Φ '' Set.Icc a b := rfl

@[simp, grind =]
theorem isGraphLikeCurveWith_iff {hd : 1 ≤ d} {Γ : Set (EuclideanSpace ℝ (Fin d))} {m : ℕ} :
    IsGraphLikeCurveWith hd Γ m ↔
      ∃ (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
        (Φ : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ),
        IsGraphLikeParam hd Φ a b m ∧ L '' Γ = Φ '' Set.Icc a b := Iff.rfl

/-- `IsGraphLikeCurveWith` implies `1 ≤ m`. -/
theorem IsGraphLikeCurveWith.one_le {hd : 1 ≤ d} {Γ : Set (EuclideanSpace ℝ (Fin d))} {m : ℕ}
    (h : IsGraphLikeCurveWith hd Γ m) : 1 ≤ m := by
  rcases h with ⟨_, _, _, _, hΦ, _⟩
  exact hΦ.2.1

/-- `IsGraphLikeCurveWith` is invariant under invertible continuous linear maps. -/
@[grind =]
theorem isGraphLikeCurveWith_image_continuousLinearEquiv {hd : 1 ≤ d}
    (T : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} {m : ℕ} :
    IsGraphLikeCurveWith hd (T '' Γ) m ↔ IsGraphLikeCurveWith hd Γ m := by
  constructor
  · rintro ⟨L, Φ, a, b, hΦ, hEq⟩
    refine ⟨T.trans L, Φ, a, b, hΦ, ?_⟩
    rw [← hEq, ← Set.image_comp]
    rfl
  · rintro ⟨L, Φ, a, b, hΦ, hEq⟩
    refine ⟨T.symm.trans L, Φ, a, b, hΦ, ?_⟩
    have himg : (T.symm.trans L) '' (T '' Γ) = L '' Γ := by
      ext x
      simp only [Set.mem_image, ContinuousLinearEquiv.trans_apply]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨y, hy, by simp⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨T y, ⟨y, hy, rfl⟩, by simp⟩
    exact himg.trans hEq

/-- `IsGraphLikeCurve hd Γ` states that `Γ ⊆ EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) is a graph-like
curve of some order `m ≥ 1`. -/
def IsGraphLikeCurve (hd : 1 ≤ d) (Γ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ m : ℕ, IsGraphLikeCurveWith hd Γ m

/-- Definitional unfolding of `IsGraphLikeCurve`. -/
theorem isGraphLikeCurve_def (hd : 1 ≤ d) (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    IsGraphLikeCurve hd Γ = ∃ m : ℕ, IsGraphLikeCurveWith hd Γ m := rfl

@[simp, grind =]
theorem isGraphLikeCurve_iff {hd : 1 ≤ d} {Γ : Set (EuclideanSpace ℝ (Fin d))} :
    IsGraphLikeCurve hd Γ ↔ ∃ m : ℕ, IsGraphLikeCurveWith hd Γ m := Iff.rfl

/-- Every graph-like curve is a smooth curve. -/
theorem IsGraphLikeCurve.isSmoothCurve {hd : 1 ≤ d} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsGraphLikeCurve hd Γ) : IsSmoothCurve Γ := by
  rcases h with ⟨m, L, Φ, a, b, hΦ, hEq⟩
  refine ⟨L.symm ∘ Φ, a, b, (isSmoothCurveOn_comp_continuousLinearEquiv L.symm).mpr hΦ.1, ?_⟩
  rw [Set.image_comp, ← hEq]
  ext x
  simp

/-- `IsGraphLikeCurve` is invariant under invertible continuous linear maps. -/
@[grind =]
theorem isGraphLikeCurve_image_continuousLinearEquiv {hd : 1 ≤ d}
    (T : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} :
    IsGraphLikeCurve hd (T '' Γ) ↔ IsGraphLikeCurve hd Γ := by
  simp only [isGraphLikeCurve_iff, isGraphLikeCurveWith_image_continuousLinearEquiv]

/-- `HasGraphLikeSubtype hd Γ m` states that `m` is the smallest integer such that
`IsGraphLikeCurveWith hd Γ m`. -/
def HasGraphLikeSubtype (hd : 1 ≤ d) (Γ : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ) : Prop :=
  IsGraphLikeCurveWith hd Γ m ∧ ∀ k < m, ¬ IsGraphLikeCurveWith hd Γ k

/-- Definitional unfolding of `HasGraphLikeSubtype`. -/
theorem hasGraphLikeSubtype_def (hd : 1 ≤ d) (Γ : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ) :
    HasGraphLikeSubtype hd Γ m =
      (IsGraphLikeCurveWith hd Γ m ∧ ∀ k < m, ¬ IsGraphLikeCurveWith hd Γ k) := rfl

@[simp, grind =]
theorem hasGraphLikeSubtype_iff {hd : 1 ≤ d} {Γ : Set (EuclideanSpace ℝ (Fin d))} {m : ℕ} :
    HasGraphLikeSubtype hd Γ m ↔
      IsGraphLikeCurveWith hd Γ m ∧ ∀ k < m, ¬ IsGraphLikeCurveWith hd Γ k := Iff.rfl

/-- `HasGraphLikeSubtype` implies `1 ≤ m`. -/
theorem HasGraphLikeSubtype.one_le {hd : 1 ≤ d} {Γ : Set (EuclideanSpace ℝ (Fin d))} {m : ℕ}
    (h : HasGraphLikeSubtype hd Γ m) : 1 ≤ m := h.1.one_le

/-- `HasGraphLikeSubtype` implies `IsGraphLikeCurve`. -/
theorem HasGraphLikeSubtype.isGraphLikeCurve {hd : 1 ≤ d} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    {m : ℕ} (h : HasGraphLikeSubtype hd Γ m) : IsGraphLikeCurve hd Γ := ⟨m, h.1⟩

/-- `HasGraphLikeSubtype` is invariant under invertible continuous linear maps. -/
@[grind =]
theorem hasGraphLikeSubtype_image_continuousLinearEquiv {hd : 1 ≤ d}
    (T : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} {m : ℕ} :
    HasGraphLikeSubtype hd (T '' Γ) m ↔ HasGraphLikeSubtype hd Γ m := by
  simp only [hasGraphLikeSubtype_iff, isGraphLikeCurveWith_image_continuousLinearEquiv]

/-- `IsSmoothGraphCurve hd Γ` states that `Γ ⊆ EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) is the graph
`{(t, Ψ t) : t ∈ [a, b]}` of a `C^∞` map `Ψ : ℝ → EuclideanSpace ℝ (Fin (d - 1))` on a
nondegenerate compact interval `[a, b]` containing `0` with `Ψ 0 = 0`. -/
def IsSmoothGraphCurve (hd : 1 ≤ d) (Γ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (Ψ : ℝ → EuclideanSpace ℝ (Fin (d - 1))) (a b : ℝ),
    a < b ∧ (0 : ℝ) ∈ Set.Icc a b ∧ ContDiffOn ℝ (⊤ : ℕ∞) Ψ (Set.Icc a b) ∧
      Ψ 0 = 0 ∧ Γ = euclideanGraphFinSet hd Ψ (Set.Icc a b)

/-- Definitional unfolding of `IsSmoothGraphCurve`. -/
theorem isSmoothGraphCurve_def (hd : 1 ≤ d) (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    IsSmoothGraphCurve hd Γ =
      ∃ (Ψ : ℝ → EuclideanSpace ℝ (Fin (d - 1))) (a b : ℝ),
        a < b ∧ (0 : ℝ) ∈ Set.Icc a b ∧ ContDiffOn ℝ (⊤ : ℕ∞) Ψ (Set.Icc a b) ∧
          Ψ 0 = 0 ∧ Γ = euclideanGraphFinSet hd Ψ (Set.Icc a b) := rfl

@[simp, grind =]
theorem isSmoothGraphCurve_iff {hd : 1 ≤ d} {Γ : Set (EuclideanSpace ℝ (Fin d))} :
    IsSmoothGraphCurve hd Γ ↔
      ∃ (Ψ : ℝ → EuclideanSpace ℝ (Fin (d - 1))) (a b : ℝ),
        a < b ∧ (0 : ℝ) ∈ Set.Icc a b ∧ ContDiffOn ℝ (⊤ : ℕ∞) Ψ (Set.Icc a b) ∧
          Ψ 0 = 0 ∧ Γ = euclideanGraphFinSet hd Ψ (Set.Icc a b) := Iff.rfl

/-- Every smooth graph curve contains the origin. -/
theorem IsSmoothGraphCurve.zero_mem {hd : 1 ≤ d} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsSmoothGraphCurve hd Γ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ Γ := by
  rcases h with ⟨Ψ, a, b, _, h0, _, hΨ0, rfl⟩
  refine ⟨0, h0, ?_⟩
  ext j
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
  · have hjeq : j = ⟨0, hd⟩ := Fin.ext hj0
    rw [hjeq, euclideanGraphFinPt_zero]
    rfl
  · let i : Fin (d - 1) := ⟨j.1 - 1, by omega⟩
    have hjeq : j = ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
    rw [hjeq, euclideanGraphFinPt_succ, hΨ0]
    rfl

/-- Every ordinary smooth graph curve is a graph-like curve of order `1`. -/
theorem IsSmoothGraphCurve.isGraphLikeCurveWith_one {hd : 1 ≤ d}
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (h : IsSmoothGraphCurve hd Γ) :
    IsGraphLikeCurveWith hd Γ 1 := by
  rcases h with ⟨Ψ, a, b, hab, _, hΨs, _, rfl⟩
  let Φ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ euclideanGraphFinPt hd Ψ t
  have hΦ_smooth : IsSmoothCurveOn Φ a b := by
    refine ⟨hab, ?_⟩
    have hpi : ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ fun j : Fin d ↦ Φ t j) (Set.Icc a b) := by
      refine contDiffOn_pi.mpr fun j ↦ ?_
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · have hjeq : j = ⟨0, hd⟩ := Fin.ext hj0
        have hfun : (fun t : ℝ ↦ Φ t j) = id :=
          funext fun t ↦ by rw [hjeq]; exact euclideanGraphFinPt_zero hd Ψ t
        rw [hfun]
        exact contDiffOn_id
      · let i : Fin (d - 1) := ⟨j.1 - 1, by omega⟩
        have hjeq : j = ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        have hfun : (fun t : ℝ ↦ Φ t j) = fun t ↦ Ψ t i :=
          funext fun t ↦ by rw [hjeq]; exact euclideanGraphFinPt_succ hd Ψ t i
        rw [hfun]
        exact ((EuclideanSpace.proj i).contDiff.comp_contDiffOn hΨs).congr fun _ _ ↦ rfl
    have hlp :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.contDiff.comp_contDiffOn hpi
    exact hlp.congr fun t _ ↦ by ext j; rfl
  refine ⟨ContinuousLinearEquiv.refl ℝ _, Φ, a, b,
    ⟨hΦ_smooth, le_rfl, fun _ ↦ 1, contDiffOn_const, ⟨1, zero_lt_one, fun _ _ ↦ by simp⟩,
      fun t _ ↦ by simp [Φ]⟩, ?_⟩
  simp [Φ, euclideanGraphFinSet_def]

/-- Every ordinary smooth graph curve has graph-like subtype `1`. -/
theorem IsSmoothGraphCurve.hasGraphLikeSubtype_one {hd : 1 ≤ d}
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (h : IsSmoothGraphCurve hd Γ) :
    HasGraphLikeSubtype hd Γ 1 := by
  refine ⟨h.isGraphLikeCurveWith_one, fun k hk hgk ↦ ?_⟩
  have h1 := hgk.one_le
  omega

/-- Every ordinary smooth graph curve is a graph-like curve. -/
theorem IsSmoothGraphCurve.isGraphLikeCurve {hd : 1 ≤ d} {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsSmoothGraphCurve hd Γ) : IsGraphLikeCurve hd Γ :=
  ⟨1, h.isGraphLikeCurveWith_one⟩

end GraphLikeDefs

/-! ### 2. Orthogonal Basis Helper and Smooth Taylor Bounds on `[a, b]` -/

section OrthogonalAndTaylor

/-- For any `1 ≤ d` and unit vector `u : EuclideanSpace ℝ (Fin d)` (`‖u‖ = 1`), there exists an
orthogonal transformation `U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)` mapping
the first standard basis vector `e_0` to `u`. -/
theorem exists_linearIsometryEquiv_single_zero {d : ℕ} (hd : 1 ≤ d)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ∃ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      U (EuclideanSpace.single ⟨0, hd⟩ 1) = u := by
  let i₀ : Fin d := ⟨0, hd⟩
  let v : Fin d → EuclideanSpace ℝ (Fin d) := fun _ ↦ u
  have hv : Orthonormal ℝ (({i₀} : Set (Fin d)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hij : (⟨i, hi⟩ : ({i₀} : Set (Fin d))) = ⟨j, hj⟩ :=
      Subtype.ext ((Set.mem_singleton_iff.mp hi).trans (Set.mem_singleton_iff.mp hj).symm)
    simp only [hij, ↓reduceIte, Set.domRestrict_apply, v, real_inner_self_eq_norm_sq, hu, one_pow]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin d) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
  refine ⟨b.repr.symm, ?_⟩
  have hsingle : b.repr (b i₀) = EuclideanSpace.single i₀ 1 := b.repr_self i₀
  calc
    b.repr.symm (EuclideanSpace.single i₀ 1) = b.repr.symm (b.repr (b i₀)) := by rw [hsingle]
    _ = b i₀ := b.repr.symm_apply_apply (b i₀)
    _ = u := hb i₀ (Set.mem_singleton i₀)

private lemma continuousMultilinearMap_const_vec {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ ℝ) E) (t : ℝ) :
    M (fun _ ↦ t) = t ^ r • M (fun _ ↦ 1) := by
  have hfun : (fun _ : Fin r ↦ t) = fun _ : Fin r ↦ t • (1 : ℝ) :=
    funext fun _ ↦ (mul_one t).symm
  rw [hfun, M.map_smul_univ (fun _ : Fin r ↦ t) (fun _ : Fin r ↦ (1 : ℝ)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma iteratedDerivWithin_Icc_eq_of_ext {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b t₀ : ℝ}
    {f G : ℝ → E} (hab : a < b) (hG : ContDiff ℝ ∞ G)
    (hGf : Set.EqOn G f (Set.Icc a b)) (ht₀ : t₀ ∈ Set.Icc a b) (k : ℕ) :
    iteratedDerivWithin k f (Set.Icc a b) t₀ = iteratedDeriv k G t₀ := by
  rw [← iteratedDerivWithin_congr hGf ht₀]
  exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
    (hG.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) ht₀

private lemma exists_eq_pow_smul_of_iteratedDerivWithin_eq_zero_Icc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a b : ℝ} (hab : a < b) (h0 : (0 : ℝ) ∈ Set.Icc a b) {g : ℝ → E} {n : ℕ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Icc a b))
    (hvan : ∀ k < n, iteratedDerivWithin k g (Set.Icc a b) 0 = 0) :
    ∃ θ : ℝ → E, ContDiffOn ℝ (⊤ : ℕ∞) θ (Set.Icc a b) ∧
      (∀ t ∈ Set.Icc a b, g t = t ^ n • θ t) ∧
      θ 0 = ((n.factorial : ℝ)⁻¹) • iteratedDerivWithin n g (Set.Icc a b) 0 := by
  rcases n with _ | m
  · refine ⟨g, hg, fun t _ ↦ by simp, by simp⟩
  · obtain ⟨G, hG, hGg⟩ := TauCeti.exists_smooth_extension_Icc g hg
    have hG_deriv : ∀ k : ℕ, iteratedDeriv k G 0 = iteratedDerivWithin k g (Set.Icc a b) 0 :=
      fun k ↦ (iteratedDerivWithin_Icc_eq_of_ext hab hG hGg h0 k).symm
    let evalOne : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) ↦ ℝ) E →L[ℝ] E :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) ↦ ℝ) E (fun _ ↦ 1)
    let θ : ℝ → E := fun t ↦ evalOne (TauCeti.taylorRemainderFactor m G 0 t)
    have htr : ContDiff ℝ (⊤ : ℕ∞) (TauCeti.taylorRemainderFactor m G 0) :=
      ContDiff.contDiff_taylorRemainderFactor (k := (⊤ : ℕ∞))
        (by simpa only [top_add] using hG) 0
    have hθ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) θ (Set.Icc a b) :=
      (evalOne.contDiff.comp htr).contDiffOn
    refine ⟨θ, hθ_smooth, ?_, ?_⟩
    · intro t ht
      rw [← hGg ht]
      have hexp := (hG.of_le (m := ((m + 1 : ℕ) : WithTop ℕ∞))
        (WithTop.coe_le_coe.mpr le_top)).eq_sum_add_taylorRemainderFactor_apply (n := m) 0 t
      have hsum_zero : (∑ k ∈ Finset.range (m + 1),
          ((k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k G 0 (fun _ ↦ t - 0))) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkm : k < m + 1 := Finset.mem_range.mp hk
        simp only [sub_zero]
        rw [continuousMultilinearMap_const_vec]
        have hk0 : iteratedFDeriv ℝ k G 0 (fun _ ↦ 1) = 0 := by
          rw [← iteratedDeriv_eq_iteratedFDeriv, hG_deriv k, hvan k hkm]
        rw [hk0, smul_zero, smul_zero]
      rw [hsum_zero, zero_add] at hexp
      simp only [sub_zero] at hexp
      rw [continuousMultilinearMap_const_vec] at hexp
      exact hexp
    · change TauCeti.taylorRemainderFactor m G 0 0 (fun _ ↦ 1) = _
      rw [TauCeti.taylorRemainderFactor_self, smul_apply,
        ← iteratedDeriv_eq_iteratedFDeriv, hG_deriv (m + 1)]

/-- Smooth Taylor upper bound on `[a, b]` (`a < b`, `0 ∈ [a, b]`): if `g : ℝ → ℝ` is `C^∞` on
`[a, b]` and `iteratedDerivWithin k g (Set.Icc a b) 0 = 0` for all `k < n`, then there exists
`C > 0` such that `|g t| ≤ C * |t| ^ n` for all `t ∈ Set.Icc a b`. -/
theorem exists_abs_le_mul_abs_pow_of_iteratedDerivWithin_eq_zero {a b : ℝ}
    (hab : a < b) (h0 : (0 : ℝ) ∈ Set.Icc a b) {g : ℝ → ℝ} {n : ℕ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Icc a b))
    (hvan : ∀ k < n, iteratedDerivWithin k g (Set.Icc a b) 0 = 0) :
    ∃ C > 0, ∀ t ∈ Set.Icc a b, |g t| ≤ C * |t| ^ n := by
  obtain ⟨θ, hθ_smooth, hθ_eq, _⟩ :=
    exists_eq_pow_smul_of_iteratedDerivWithin_eq_zero_Icc hab h0 hg hvan
  obtain ⟨t_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0⟩
    (continuous_abs.comp_continuousOn hθ_smooth.continuousOn)
  refine ⟨|θ t_max| + 1, by positivity, fun t ht ↦ ?_⟩
  rw [hθ_eq t ht, smul_eq_mul, abs_mul, abs_pow, mul_comm]
  have hmax_t : |θ t| ≤ |θ t_max| := hmax ht
  have hle : |θ t| ≤ |θ t_max| + 1 := by linarith
  exact mul_le_mul_of_nonneg_right hle (pow_nonneg (abs_nonneg t) n)

/-- Smooth local lower bound on `[a, b]` (`a < b`, `0 ∈ [a, b]`): if `z : ℝ → E` (for a
finite-dimensional real normed space `E`) is `C^∞` on `[a, b]` and
`iteratedDerivWithin m z (Set.Icc a b) 0 ≠ 0`, then there exist `c₀ > 0` and `δ > 0` such that
`c₀ * |t| ^ m ≤ ‖z t‖` for all `t ∈ Set.Icc a b` with `|t| ≤ δ`. -/
theorem exists_mul_abs_pow_le_norm_of_iteratedDerivWithin_ne_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a b : ℝ} (hab : a < b) (h0 : (0 : ℝ) ∈ Set.Icc a b) {z : ℝ → E} {m : ℕ}
    (hz : ContDiffOn ℝ (⊤ : ℕ∞) z (Set.Icc a b))
    (hzm : iteratedDerivWithin m z (Set.Icc a b) 0 ≠ 0) :
    ∃ c₀ > 0, ∃ δ > 0, ∀ t ∈ Set.Icc a b, |t| ≤ δ → c₀ * |t| ^ m ≤ ‖z t‖ := by
  classical
  have hex : ∃ k : ℕ, iteratedDerivWithin k z (Set.Icc a b) 0 ≠ 0 := ⟨m, hzm⟩
  let k₀ : ℕ := Nat.find hex
  have hk₀_ne : iteratedDerivWithin k₀ z (Set.Icc a b) 0 ≠ 0 := Nat.find_spec hex
  have hk₀_le : k₀ ≤ m := Nat.find_min' hex hzm
  have hk₀_van : ∀ k < k₀, iteratedDerivWithin k z (Set.Icc a b) 0 = 0 := by
    intro k hk
    by_contra hne
    exact Nat.find_min hex hk hne
  obtain ⟨θ, hθ_smooth, hθ_eq, hθ_zero⟩ :=
    exists_eq_pow_smul_of_iteratedDerivWithin_eq_zero_Icc hab h0 hz hk₀_van
  have hθ0_ne : θ 0 ≠ 0 := by
    rw [hθ_zero]
    exact smul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k₀))) hk₀_ne
  let c₀ : ℝ := ‖θ 0‖ / 2
  have hc₀_pos : 0 < c₀ := half_pos (norm_pos_iff.mpr hθ0_ne)
  obtain ⟨η, hη_pos, hη⟩ :=
    Metric.continuousWithinAt_iff.mp (hθ_smooth.continuousOn 0 h0) c₀ hc₀_pos
  let δ : ℝ := min 1 (η / 2)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (half_pos hη_pos)
  refine ⟨c₀, hc₀_pos, δ, hδ_pos, fun t ht htd ↦ ?_⟩
  have ht1 : |t| ≤ 1 := htd.trans (min_le_left _ _)
  have htη : t ∈ Metric.ball (0 : ℝ) η := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    have : |t| ≤ η / 2 := htd.trans (min_le_right _ _)
    linarith
  have hdist : ‖θ t - θ 0‖ < c₀ := by
    simpa [dist_eq_norm] using hη ht htη
  have hθ_lb : c₀ ≤ ‖θ t‖ := by
    have htri : ‖θ 0‖ ≤ ‖θ t‖ + ‖θ t - θ 0‖ := by
      have h1 := norm_le_norm_add_norm_sub' (θ 0) (θ t)
      rwa [norm_sub_rev] at h1
    dsimp [c₀] at hdist ⊢
    linarith
  have hpow_le : |t| ^ m ≤ |t| ^ k₀ :=
    pow_le_pow_of_le_one (abs_nonneg t) ht1 hk₀_le
  calc
    c₀ * |t| ^ m ≤ c₀ * |t| ^ k₀ := mul_le_mul_of_nonneg_left hpow_le hc₀_pos.le
    _ ≤ ‖θ t‖ * |t| ^ k₀ := mul_le_mul_of_nonneg_right hθ_lb (pow_nonneg (abs_nonneg t) k₀)
    _ = ‖t ^ k₀ • θ t‖ := by rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_comm]
    _ = ‖z t‖ := by rw [hθ_eq t ht]

private lemma iteratedDerivWithin_pow_mul_zero_self_Icc {a b : ℝ} (hab : a < b)
    (h0 : (0 : ℝ) ∈ Set.Icc a b) {g φ : ℝ → ℝ} {m : ℕ}
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ (Set.Icc a b))
    (hg : ∀ t ∈ Set.Icc a b, g t = t ^ m * φ t) :
    iteratedDerivWithin m g (Set.Icc a b) 0 = (m.factorial : ℝ) * φ 0 := by
  obtain ⟨Φext, hΦext, hΦext_eq⟩ := TauCeti.exists_smooth_extension_Icc φ hφ
  have heq : Set.EqOn (fun t ↦ (t - 0) ^ m • Φext t) g (Set.Icc a b) := by
    intro t ht
    simp only [sub_zero, smul_eq_mul, hΦext_eq ht, hg t ht]
  have hprod : ContDiff ℝ ∞ (fun t ↦ (t - 0) ^ m • Φext t) :=
    ((contDiff_id.sub contDiff_const).pow m).smul hΦext
  rw [← iteratedDerivWithin_congr heq h0,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (hprod.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) h0,
    TauCeti.iteratedDeriv_pow_sub_smul_self (n := m) (a := (0 : ℝ))
      (hΦext.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
    hΦext_eq h0, nsmul_eq_mul]

private lemma iteratedDerivWithin_clm_Icc {E F : Type*}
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

end OrthogonalAndTaylor

/-! ### 3. Hyperplane Avoidance, Unified Avoidance, Partial-Avoidance, and Optimality -/

section Avoidance

/-- Hyperplane avoidance lemma: for any `2 ≤ d` and any graph-like curve `Γ` in
`EuclideanSpace ℝ (Fin d)` containing the origin, there exists a compact (hence measurable)
subset `K` of a hyperplane with `dimH K = d - 1` such that `Disjoint (Γ \ {0}) (K - K)`. -/
theorem exists_compact_hyperplane_avoiding_of_isGraphLikeCurve {d : ℕ} (hd : 2 ≤ d)
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsGraphLikeCurve (by omega) Γ)
    (h0Γ : (0 : EuclideanSpace ℝ (Fin d)) ∈ Γ) :
    ∃ K : Set (EuclideanSpace ℝ (Fin d)),
      IsCompact K ∧ MeasurableSet K ∧ dimH K = ((d - 1 : ℕ) : ℝ≥0∞) ∧
        Disjoint (Γ \ {0}) (K - K) := by
  have hd1 : 1 ≤ d := by omega
  rcases hΓ with ⟨m, L, Φ, a, b, hΦ, hEq⟩
  have h0im : (0 : EuclideanSpace ℝ (Fin d)) ∈ Φ '' Set.Icc a b := by
    rw [← hEq]
    exact ⟨0, h0Γ, map_zero L⟩
  obtain ⟨_, hΦ_zero⟩ := hΦ.zero_mem_Icc_and_apply_zero h0im
  rcases hΦ with ⟨_, hm1, φ, _, ⟨c₁, hc₁, hφ_lb⟩, hΦ0⟩
  let embed : EuclideanSpace ℝ (Fin (d - 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun v ↦ euclideanGraphFinPt hd1 (fun _ ↦ v) 0
      map_add' := fun u v ↦ by
        ext j
        rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
        · have hjeq : j = ⟨0, hd1⟩ := Fin.ext hj0
          rw [hjeq]; simp
        · let i : Fin (d - 1) := ⟨j.1 - 1, by omega⟩
          have hjeq : j = ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
          rw [hjeq, euclideanGraphFinPt_succ, PiLp.add_apply, PiLp.add_apply,
            euclideanGraphFinPt_succ, euclideanGraphFinPt_succ]
      map_smul' := fun r v ↦ by
        ext j
        rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
        · have hjeq : j = ⟨0, hd1⟩ := Fin.ext hj0
          rw [hjeq]; simp
        · let i : Fin (d - 1) := ⟨j.1 - 1, by omega⟩
          have hjeq : j = ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
          rw [hjeq, euclideanGraphFinPt_succ, RingHom.id_apply, PiLp.smul_apply, PiLp.smul_apply,
            euclideanGraphFinPt_succ]
      norm_map' := fun v ↦ by
        change ‖euclideanGraphFinPt hd1 (fun _ ↦ v) 0‖ = ‖v‖
        have hsq := norm_sq_eq_sq_add_norm_sq_euclideanTailProj hd1
          (euclideanGraphFinPt hd1 (fun _ ↦ v) 0)
        rw [euclideanGraphFinPt_zero, euclideanTailProj_euclideanGraphFinPt] at hsq
        nlinarith [norm_nonneg (euclideanGraphFinPt hd1 (fun _ ↦ v) 0), norm_nonneg v] }
  let B : Set (EuclideanSpace ℝ (Fin (d - 1))) := Metric.closedBall 0 1
  have hB_comp : IsCompact B := isCompact_closedBall 0 1
  have hB_dim : dimH B = ((d - 1 : ℕ) : ℝ≥0∞) := by
    have hint : (interior B).Nonempty :=
      ⟨0, (Metric.isOpen_ball.subset_interior_iff.mpr Metric.ball_subset_closedBall)
        (Metric.mem_ball_self zero_lt_one)⟩
    rw [Real.dimH_of_nonempty_interior hint, finrank_euclideanSpace_fin]
  let K₀ : Set (EuclideanSpace ℝ (Fin d)) := embed '' B
  have hK₀_comp : IsCompact K₀ := hB_comp.image embed.continuous
  have hK₀_dim : dimH K₀ = ((d - 1 : ℕ) : ℝ≥0∞) := by
    rw [embed.isometry.dimH_image, hB_dim]
  let K : Set (EuclideanSpace ℝ (Fin d)) := L.symm '' K₀
  have hK_comp : IsCompact K := hK₀_comp.image L.symm.continuous
  have hK_dim : dimH K = ((d - 1 : ℕ) : ℝ≥0∞) := by
    rw [L.symm.dimH_image, hK₀_dim]
  refine ⟨K, hK_comp, hK_comp.measurableSet, hK_dim, ?_⟩
  rw [Set.disjoint_left]
  intro γ hγΓ hγK
  rcases Set.mem_sub.mp hγK with ⟨x, hx, y, hy, rfl⟩
  rcases hx with ⟨_, ⟨u, _, rfl⟩, rfl⟩
  rcases hy with ⟨_, ⟨v, _, rfl⟩, rfl⟩
  have hLmem : L (L.symm (embed u) - L.symm (embed v)) ∈ L '' Γ :=
    ⟨L.symm (embed u) - L.symm (embed v), hγΓ.1, rfl⟩
  rw [hEq] at hLmem
  rcases hLmem with ⟨t, ht, hΦt⟩
  have hcoord : Φ t ⟨0, hd1⟩ = 0 := by
    rw [hΦt, map_sub, L.apply_symm_apply, L.apply_symm_apply]
    simp [embed]
  have ht0 : t = 0 := by
    have hmul : t ^ m * φ t = 0 := by rwa [← hΦ0 t ht]
    have hφne : φ t ≠ 0 := fun h0 ↦ by
      have := hφ_lb t ht
      rw [h0, abs_zero] at this
      linarith
    exact (pow_eq_zero_iff'.mp ((mul_eq_zero.mp hmul).resolve_right hφne)).1
  subst ht0
  have hLzero : L (L.symm (embed u) - L.symm (embed v)) = 0 := hΦt.symm.trans hΦ_zero
  exact hγΓ.2 (Set.mem_singleton_iff.mpr (L.injective (hLzero.trans (map_zero L).symm)))

/-- Unified avoidance theorem for graph-like parametrizations with vanishing normal derivatives:
for `2 ≤ d`, `IsGraphLikeParam hd Φ a b m`, `0 ∈ [a, b]`, `Φ 0 = 0`, `m < n`, and a unit vector
`u` satisfying `inner ℝ (iteratedDerivWithin k Φ (Set.Icc a b) 0) u = 0` for all `k < n`, for
every `s ∈ [1, min (n / m) (d - (d - 1) * m / n))`, there exists a compact (hence Borel
measurable) set `K ⊆ EuclideanSpace ℝ (Fin d)` with `dimH K = ENNReal.ofReal s` such that
`K - K` is disjoint from `(Φ '' Set.Icc a b) \ {0}`. -/
theorem exists_compact_avoiding_of_isGraphLikeParam_orthog {d : ℕ} (hd : 2 ≤ d)
    {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ} {m n : ℕ}
    (hΦ : IsGraphLikeParam (by omega) Φ a b m) (h0 : (0 : ℝ) ∈ Set.Icc a b) (hΦ0 : Φ 0 = 0)
    (hmn : m < n) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (horth : ∀ k < n, inner ℝ (iteratedDerivWithin k Φ (Set.Icc a b) 0) u = 0)
    {s : ℝ} (hs1 : 1 ≤ s)
    (hslt : s < min ((n : ℝ) / (m : ℝ)) ((d : ℝ) - ((d - 1 : ℕ) : ℝ) * (m : ℝ) / (n : ℝ))) :
    ∃ K : Set (EuclideanSpace ℝ (Fin d)),
      IsCompact K ∧ MeasurableSet K ∧ dimH K = ENNReal.ofReal s ∧
        Disjoint ((Φ '' Set.Icc a b) \ {0}) (K - K) := by
  have hd1 : 1 ≤ d := by omega
  rcases hΦ with ⟨hΦs, hm1, φ, hφs, ⟨c₁, hc₁, hφ_lb⟩, hΦ_coord0⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsd : s < (d : ℝ) := by
    have hlt2 : s < (d : ℝ) - ((d - 1 : ℕ) : ℝ) * (m : ℝ) / (n : ℝ) :=
      lt_of_lt_of_le hslt (min_le_right _ _)
    have hnonneg : (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) * (m : ℝ) / (n : ℝ) := by positivity
    linarith
  obtain ⟨U, hUe0⟩ := exists_linearIsometryEquiv_single_zero hd1 hu
  let z : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ U.symm (Φ t)
  have hz_smooth : ContDiffOn ℝ (⊤ : ℕ∞) z (Set.Icc a b) :=
    U.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn hΦs.contDiffOn
  let z₁ : ℝ → ℝ := fun t ↦ z t ⟨0, hd1⟩
  let zbar : ℝ → EuclideanSpace ℝ (Fin (d - 1)) := fun t ↦ euclideanTailProj hd1 (z t)
  have hz₁_smooth : ContDiffOn ℝ (⊤ : ℕ∞) z₁ (Set.Icc a b) :=
    ((EuclideanSpace.proj ⟨0, hd1⟩).contDiff.comp_contDiffOn hz_smooth).congr fun _ _ ↦ rfl
  have hzbar_smooth : ContDiffOn ℝ (⊤ : ℕ∞) zbar (Set.Icc a b) :=
    ((euclideanTailProj hd1).contDiff.comp_contDiffOn hz_smooth).congr fun _ _ ↦ rfl
  have hz₁_inner : ∀ t : ℝ, z₁ t = inner ℝ (Φ t) u := by
    intro t
    have h1 : z₁ t = inner ℝ (U.symm (Φ t)) (EuclideanSpace.single ⟨0, hd1⟩ 1) := by
      simp [z₁, z, EuclideanSpace.inner_single_right]
    rw [h1, ← U.inner_map_map (U.symm (Φ t)) (EuclideanSpace.single ⟨0, hd1⟩ 1),
      U.apply_symm_apply, hUe0]
  have hz₁_van : ∀ k < n, iteratedDerivWithin k z₁ (Set.Icc a b) 0 = 0 := by
    intro k hk
    have hfun : z₁ = fun t ↦ innerSL ℝ u (Φ t) :=
      funext fun t ↦ (hz₁_inner t).trans (real_inner_comm u (Φ t))
    rw [hfun, iteratedDerivWithin_clm_Icc hΦs.lt hΦs.contDiffOn h0 (innerSL ℝ u) k]
    change inner ℝ u (iteratedDerivWithin k Φ (Set.Icc a b) 0) = 0
    rw [real_inner_comm]
    exact horth k hk
  obtain ⟨Cn, hCn_pos, hz₁_ub⟩ :=
    exists_abs_le_mul_abs_pow_of_iteratedDerivWithin_eq_zero hΦs.lt h0 hz₁_smooth hz₁_van
  have hΦ_dm_ne : iteratedDerivWithin m Φ (Set.Icc a b) 0 ≠ 0 := by
    intro hzero
    have hcoord0 : iteratedDerivWithin m (fun t ↦ Φ t ⟨0, hd1⟩) (Set.Icc a b) 0 = 0 := by
      rw [hΦs.iteratedDerivWithin_proj h0 m ⟨0, hd1⟩, hzero]
      rfl
    rw [iteratedDerivWithin_pow_mul_zero_self_Icc hΦs.lt h0 hφs hΦ_coord0] at hcoord0
    have hφ0_ne : φ 0 ≠ 0 := fun hφ0 ↦ by
      have := hφ_lb 0 h0
      rw [hφ0, abs_zero] at this
      linarith
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) hφ0_ne hcoord0
  have hz_dm_ne : iteratedDerivWithin m z (Set.Icc a b) 0 ≠ 0 := by
    have hzeq : z = fun t ↦ U.symm.toContinuousLinearEquiv.toContinuousLinearMap (Φ t) := rfl
    rw [hzeq, iteratedDerivWithin_clm_Icc hΦs.lt hΦs.contDiffOn h0
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap m]
    intro hzero
    exact hΦ_dm_ne (U.symm.injective (hzero.trans (map_zero U.symm).symm))
  have hzbar_dm_ne : iteratedDerivWithin m zbar (Set.Icc a b) 0 ≠ 0 := by
    intro hzero
    apply hz_dm_ne
    ext j
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · have hjeq : j = ⟨0, hd1⟩ := Fin.ext hj0
      rw [hjeq]
      have hproj := iteratedDerivWithin_clm_Icc hΦs.lt hz_smooth h0 (EuclideanSpace.proj ⟨0, hd1⟩) m
      change iteratedDerivWithin m z₁ (Set.Icc a b) 0 =
        iteratedDerivWithin m z (Set.Icc a b) 0 ⟨0, hd1⟩ at hproj
      rw [← hproj, hz₁_van m hmn]
      rfl
    · let i : Fin (d - 1) := ⟨j.1 - 1, by omega⟩
      have hjeq : j = ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      rw [hjeq]
      have htail := iteratedDerivWithin_clm_Icc hΦs.lt hz_smooth h0 (euclideanTailProj hd1) m
      change iteratedDerivWithin m zbar (Set.Icc a b) 0 =
        euclideanTailProj hd1 (iteratedDerivWithin m z (Set.Icc a b) 0) at htail
      have hcoord : euclideanTailProj hd1 (iteratedDerivWithin m z (Set.Icc a b) 0) i = 0 := by
        rw [← htail, hzero]
        rfl
      simpa using hcoord
  obtain ⟨c₀, hc₀_pos, δ, hδ_pos, hzbar_lb⟩ :=
    exists_mul_abs_pow_le_norm_of_iteratedDerivWithin_ne_zero hΦs.lt h0 hzbar_smooth hzbar_dm_ne
  set H : ℝ := min (1 / s) (((d : ℝ) - s) / ((d : ℝ) - 1))
  have hmn_lt_H : (m : ℝ) / (n : ℝ) < H := by
    have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub hd1, Nat.cast_one]
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hs_pos : 0 < s := by linarith
    have hlt1 : s < (n : ℝ) / (m : ℝ) := lt_of_lt_of_le hslt (min_le_left _ _)
    have hlt2 : s < (d : ℝ) - ((d - 1 : ℕ) : ℝ) * (m : ℝ) / (n : ℝ) :=
      lt_of_lt_of_le hslt (min_le_right _ _)
    rw [hd_sub] at hlt2
    refine lt_min ?_ ?_
    · rw [div_lt_div_iff₀ hn_pos hs_pos, one_mul]
      have h1 := (lt_div_iff₀ hm_pos).mp hlt1
      linarith
    · rw [div_lt_div_iff₀ hn_pos hd1_pos]
      have h1 : ((d : ℝ) - 1) * (m : ℝ) / (n : ℝ) < (d : ℝ) - s := by linarith
      have h2 := (div_lt_iff₀ hn_pos).mp h1
      linarith
  let α : ℝ := ((m : ℝ) / (n : ℝ) + H) / 2
  have hα_gt : (m : ℝ) / (n : ℝ) < α := by dsimp [α]; linarith
  have hα_pos : 0 < α := lt_trans (div_pos hm_pos hn_pos) hα_gt
  have hα_lt_H : α < H := by dsimp [α]; linarith
  have hna_gt_m : (m : ℝ) < (n : ℝ) * α := by
    have := (div_lt_iff₀ hn_pos).mp hα_gt
    linarith
  obtain ⟨F, _, hF_hold, hF_slice⟩ :=
    exists_holder_graph_cle_slice hd hs1 hsd U.toContinuousLinearEquiv
  have hF_fin : holderNormIcc α F < ⊤ := hF_hold α hα_pos hα_lt_H
  let M : ℝ := (holderNormIcc α F).toReal + 1
  have hM_pos : 0 < M := by positivity
  let A : ℝ := M * Cn ^ α
  have hA_pos : 0 < A := mul_pos hM_pos (Real.rpow_pos_of_pos hCn_pos α)
  let tMax : ℝ := min δ ((c₀ / A) ^ ((1 : ℝ) / ((n : ℝ) * α - (m : ℝ))))
  have htMax_pos : 0 < tMax :=
    lt_min hδ_pos (Real.rpow_pos_of_pos (div_pos hc₀_pos hA_pos) _)
  let r : ℝ := (c₁ * tMax ^ m) / 2
  have hr_pos : 0 < r := half_pos (mul_pos hc₁ (pow_pos htMax_pos m))
  obtain ⟨K, hK_comp, hK_meas, hK_sub, hK_diam, hK_dim⟩ := hF_slice r hr_pos
  refine ⟨K, hK_comp, hK_meas, hK_dim, ?_⟩
  rw [Set.disjoint_left]
  intro γ hγ_im hγ_sub
  rcases hγ_im with ⟨⟨t, ht, rfl⟩, hγ_ne⟩
  have ht_ne : t ≠ 0 := fun ht0 ↦ by
    apply hγ_ne
    rw [Set.mem_singleton_iff, ht0, hΦ0]
  have habs_t_pos : 0 < |t| := abs_pos.mpr ht_ne
  rcases Set.mem_sub.mp hγ_sub with ⟨x, hxK, y, hyK, hxy_eq⟩
  have hΦt_norm : ‖Φ t‖ ≤ r := by
    rw [← hxy_eq, ← dist_eq_norm]
    exact (Metric.dist_le_diam_of_mem hK_comp.isBounded hxK hyK).trans hK_diam
  have hc₁_bound : c₁ * |t| ^ m ≤ r := by
    have h1 : c₁ * |t| ^ m ≤ |Φ t ⟨0, hd1⟩| := by
      rw [hΦ_coord0 t ht, abs_mul, abs_pow, mul_comm (|t| ^ m)]
      exact mul_le_mul_of_nonneg_right (hφ_lb t ht) (pow_nonneg (abs_nonneg t) m)
    have h2 : |Φ t ⟨0, hd1⟩| ≤ ‖Φ t‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Φ t) ⟨0, hd1⟩
    exact h1.trans (h2.trans hΦt_norm)
  have ht_lt_tMax : |t| < tMax := by
    have hpow_lt : |t| ^ m < tMax ^ m := by
      have hstrict : c₁ * |t| ^ m < c₁ * tMax ^ m := by
        dsimp [r] at hc₁_bound
        have hpos2 : 0 < c₁ * tMax ^ m := mul_pos hc₁ (pow_pos htMax_pos m)
        linarith
      exact lt_of_mul_lt_mul_left hstrict hc₁.le
    by_contra hge
    push Not at hge
    exact not_le_of_gt hpow_lt (pow_le_pow_left₀ htMax_pos.le hge m)
  have ht_le_δ : |t| ≤ δ := ht_lt_tMax.le.trans (min_le_left _ _)
  have ht_lt_ratio : |t| < (c₀ / A) ^ ((1 : ℝ) / ((n : ℝ) * α - (m : ℝ))) :=
    lt_of_lt_of_le ht_lt_tMax (min_le_right _ _)
  rcases hK_sub hxK with ⟨_, ⟨tx, htx, rfl⟩, rfl⟩
  rcases hK_sub hyK with ⟨_, ⟨ty, hty, rfl⟩, rfl⟩
  have hzt_eq : z t = euclideanGraphFinPt hd1 F tx - euclideanGraphFinPt hd1 F ty := by
    dsimp [z]
    rw [← hxy_eq, ← map_sub]
    exact U.symm_apply_apply _
  have hz₁_eq : z₁ t = tx - ty := by
    dsimp [z₁]
    rw [hzt_eq]
    simp
  have hzbar_eq : zbar t = F tx - F ty := by
    dsimp [zbar]
    rw [hzt_eq, map_sub, euclideanTailProj_euclideanGraphFinPt,
      euclideanTailProj_euclideanGraphFinPt]
  have hlb_z : c₀ * |t| ^ m ≤ ‖zbar t‖ := hzbar_lb t ht ht_le_δ
  have hhold_z : ‖zbar t‖ ≤ M * |z₁ t| ^ α := by
    rw [hzbar_eq, hz₁_eq]
    have h1 := norm_sub_le_toReal_holderNormIcc_mul hF_fin htx hty
    have h2 : (holderNormIcc α F).toReal ≤ M := by dsimp [M]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (abs_nonneg _) α))
  have hub_z₁ : |z₁ t| ^ α ≤ Cn ^ α * |t| ^ ((n : ℝ) * α) := by
    have h1 : |z₁ t| ≤ Cn * |t| ^ n := hz₁_ub t ht
    calc
      |z₁ t| ^ α ≤ (Cn * |t| ^ n) ^ α := Real.rpow_le_rpow (abs_nonneg _) h1 hα_pos.le
      _ = Cn ^ α * (|t| ^ n) ^ α := Real.mul_rpow hCn_pos.le (pow_nonneg (abs_nonneg t) n)
      _ = Cn ^ α * |t| ^ ((n : ℝ) * α) := by
          rw [← Real.rpow_natCast |t| n, ← Real.rpow_mul (abs_nonneg t)]
  have hchain : c₀ * |t| ^ (m : ℝ) ≤ A * |t| ^ ((n : ℝ) * α) := by
    rw [Real.rpow_natCast]
    calc
      c₀ * |t| ^ m ≤ ‖zbar t‖ := hlb_z
      _ ≤ M * |z₁ t| ^ α := hhold_z
      _ ≤ M * (Cn ^ α * |t| ^ ((n : ℝ) * α)) := mul_le_mul_of_nonneg_left hub_z₁ hM_pos.le
      _ = A * |t| ^ ((n : ℝ) * α) := by dsimp [A]; ring
  have hexp_pos : 0 < (n : ℝ) * α - (m : ℝ) := sub_pos.mpr hna_gt_m
  have hpow_ge : c₀ / A ≤ |t| ^ ((n : ℝ) * α - (m : ℝ)) := by
    rw [Real.rpow_sub habs_t_pos, div_le_div_iff₀ hA_pos (Real.rpow_pos_of_pos habs_t_pos (m : ℝ))]
    linarith
  have hpow_lt2 : |t| ^ ((n : ℝ) * α - (m : ℝ)) < c₀ / A := by
    have h1 := Real.rpow_lt_rpow habs_t_pos.le ht_lt_ratio hexp_pos
    rwa [← Real.rpow_mul (div_pos hc₀_pos hA_pos).le, one_div_mul_cancel hexp_pos.ne',
      Real.rpow_one] at h1
  linarith

private lemma exists_unit_orthog_of_not_isFiniteTypeCurveAt {d : ℕ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (hΦ : IsSmoothCurveOn Φ a b) (h0Icc : (0 : ℝ) ∈ Set.Icc a b) (hΦ0 : Φ 0 = 0)
    (hnot : ¬ IsFiniteTypeCurveAt Φ a b 0) :
    ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧
      ∀ k : ℕ, inner ℝ (iteratedDerivWithin k Φ (Set.Icc a b) 0) u = 0 := by
  set S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ (Set.range fun k : ℕ ↦ iteratedDerivWithin (k + 1) Φ (Set.Icc a b) 0)
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    let B := EuclideanSpace.basisFun (Fin d) ℝ
    have hfin : ∀ i : Fin d, ∃ N_i : ℕ, B i ∈ Submodule.span ℝ
        ((fun k ↦ iteratedDerivWithin k Φ (Set.Icc a b) 0) '' (Finset.Icc 1 N_i : Set ℕ)) := by
      intro i
      have hmem_i : B i ∈ S := by rw [htop]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem_i
      · rintro _ ⟨k, rfl⟩
        exact ⟨k + 1, Submodule.subset_span ⟨k + 1, Finset.mem_coe.mpr
          (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, le_rfl⟩), rfl⟩⟩
      · exact ⟨1, Submodule.zero_mem _⟩
      · rintro x y _ _ ⟨Nx, hx⟩ ⟨Ny, hy⟩
        refine ⟨max Nx Ny, Submodule.add_mem _ ?_ ?_⟩
        · exact Submodule.span_mono (Set.image_mono
            (Finset.coe_subset.mpr (Finset.Icc_subset_Icc_right (le_max_left Nx Ny)))) hx
        · exact Submodule.span_mono (Set.image_mono
            (Finset.coe_subset.mpr (Finset.Icc_subset_Icc_right (le_max_right Nx Ny)))) hy
      · rintro c x _ ⟨Nx, hx⟩
        exact ⟨Nx, Submodule.smul_mem _ c hx⟩
    choose N_i hN_i using hfin
    let N : ℕ := max 1 (Finset.univ.sup N_i)
    have hspan_top : Submodule.span ℝ
        ((fun k ↦ iteratedDerivWithin k Φ (Set.Icc a b) 0) '' (Finset.Icc 1 N : Set ℕ)) = ⊤ := by
      rw [eq_top_iff]
      have hspan_B : Submodule.span ℝ (Set.range B.toBasis) ≤ Submodule.span ℝ
          ((fun k ↦ iteratedDerivWithin k Φ (Set.Icc a b) 0) '' (Finset.Icc 1 N : Set ℕ)) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        have hle : N_i i ≤ N := (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)
        exact Submodule.span_mono (Set.image_mono
          (Finset.coe_subset.mpr (Finset.Icc_subset_Icc_right hle))) (hN_i i)
      rwa [B.toBasis.span_eq] at hspan_B
    exact hnot ⟨N, (hasCurveTypeAt_iff_span_eq_top hΦ h0Icc).mpr ⟨le_max_left _ _, hspan_top⟩⟩
  obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun hbot ↦
    hS_ne_top (Submodule.orthogonal_eq_bot_iff.mp hbot)
  refine ⟨‖v‖⁻¹ • v, by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)], fun k ↦ ?_⟩
  rcases k with _ | k
  · rw [iteratedDerivWithin_zero, hΦ0, inner_zero_left]
  · have hmem : iteratedDerivWithin (k + 1) Φ (Set.Icc a b) 0 ∈ S :=
      Submodule.subset_span ⟨k, rfl⟩
    rw [real_inner_smul_right, Submodule.inner_right_of_mem_orthogonal hmem hvS, mul_zero]

/-- If `2 ≤ d` and `Γ` is a graph-like curve in `EuclideanSpace ℝ (Fin d)` containing the origin
that is not of finite type at the origin, then `Γ` is avoidable. -/
theorem isAvoidableSet_of_isGraphLikeCurve_not_isFiniteType {d : ℕ} (hd : 2 ≤ d)
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsGraphLikeCurve (by omega) Γ)
    (h0Γ : (0 : EuclideanSpace ℝ (Fin d)) ∈ Γ) (hinf : ¬ IsFiniteTypeSetAtOrigin Γ) :
    IsAvoidableSet Γ := by
  rcases hΓ with ⟨m, L, Φ, a, b, hΦ, hEq⟩
  rw [← isAvoidableSet_image_continuousLinearEquiv L, hEq, isAvoidableSet_iff]
  have h0im : (0 : EuclideanSpace ℝ (Fin d)) ∈ Φ '' Set.Icc a b := by
    rw [← hEq]; exact ⟨0, h0Γ, map_zero L⟩
  obtain ⟨h0Icc, hΦ0⟩ := hΦ.zero_mem_Icc_and_apply_zero h0im
  have hΦ_not_ft : ¬ IsFiniteTypeCurveAt Φ a b 0 := by
    rintro ⟨N, hN⟩
    refine hinf ⟨N, L.symm ∘ Φ, a, b, 0,
      (isSmoothCurveOn_comp_continuousLinearEquiv L.symm).mpr hΦ.1, h0Icc,
      by simp [hΦ0], (hasCurveTypeAt_comp_continuousLinearEquiv L.symm).mpr hN, ?_⟩
    rw [Set.image_comp, ← hEq]
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    simpa using hz
  obtain ⟨u, hu_norm, horth⟩ := exists_unit_orthog_of_not_isFiniteTypeCurveAt hΦ.1 h0Icc hΦ0
    hΦ_not_ft
  intro s hs
  by_cases hs1 : s ≤ 1
  · obtain ⟨K, _, hK_meas, hK_dim, hK_disj⟩ :=
      exists_compact_hyperplane_avoiding_of_isGraphLikeCurve hd
        ⟨m, ContinuousLinearEquiv.refl ℝ _, Φ, a, b, hΦ, by simp⟩ h0im
    refine ⟨K, hK_meas, ?_, hK_disj⟩
    rw [hK_dim, ENNReal.toReal_natCast]
    have hd_sub : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
    linarith
  · push Not at hs1
    have hdm_pos : (0 : ℝ) < (d : ℝ) - s := sub_pos.mpr hs
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt (s * (m : ℝ))
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt (((d - 1 : ℕ) : ℝ) * (m : ℝ) / ((d : ℝ) - s))
    let n : ℕ := max (m + 1) (max n₁ n₂)
    have hmn : m < n := Nat.lt_of_succ_le (le_max_left _ _)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hΦ.2.1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := hΦ.2.1; omega)
    have hlt1 : s < (n : ℝ) / (m : ℝ) := by
      rw [lt_div_iff₀ hm_pos]
      have hle : (n₁ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_max_left n₁ n₂).trans (le_max_right (m + 1) _)
      linarith
    have hlt2 : s < (d : ℝ) - ((d - 1 : ℕ) : ℝ) * (m : ℝ) / (n : ℝ) := by
      have hle : (n₂ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_max_right n₁ n₂).trans (le_max_right (m + 1) _)
      have hgt : ((d - 1 : ℕ) : ℝ) * (m : ℝ) / ((d : ℝ) - s) < (n : ℝ) := lt_of_lt_of_le hn₂ hle
      have hmul := (div_lt_iff₀ hdm_pos).mp hgt
      have hdiv : ((d - 1 : ℕ) : ℝ) * (m : ℝ) / (n : ℝ) < (d : ℝ) - s :=
        (div_lt_iff₀ hn_pos).mpr (by linarith)
      linarith
    obtain ⟨K, _, hK_meas, hK_dim, hK_disj⟩ :=
      exists_compact_avoiding_of_isGraphLikeParam_orthog hd hΦ h0Icc hΦ0 hmn hu_norm
        (fun k _ ↦ horth k) hs1.le (lt_min hlt1 hlt2)
    refine ⟨K, hK_meas, ?_, hK_disj⟩
    rw [hK_dim, ENNReal.toReal_ofReal (by linarith)]

/-- Quantitative partial-avoidance for graph-like curves: if `2 ≤ d`, `Γ` has exact curve type `N`
at the origin, and `Γ` has graph-like subtype `m`, then for every
`s < min (N / m) (d - (d - 1) * m / N)` there exists a compact (hence measurable) set
`K ⊆ EuclideanSpace ℝ (Fin d)` with `s ≤ (dimH K).toReal` and `Disjoint (Γ \ {0}) (K - K)`. -/
theorem exists_avoiding_set_of_isGraphLikeCurve_type_subtype {d : ℕ} (hd : 2 ≤ d)
    {Γ : Set (EuclideanSpace ℝ (Fin d))} {N m : ℕ} (hN : HasExactSetCurveTypeAtOrigin Γ N)
    (hm : HasGraphLikeSubtype (by omega) Γ m) {s : ℝ}
    (hs : s < min ((N : ℝ) / (m : ℝ)) ((d : ℝ) - ((d - 1 : ℕ) : ℝ) * (m : ℝ) / (N : ℝ))) :
    ∃ K : Set (EuclideanSpace ℝ (Fin d)),
      IsCompact K ∧ MeasurableSet K ∧ s ≤ (dimH K).toReal ∧ Disjoint (Γ \ {0}) (K - K) := by
  have h0Γ : (0 : EuclideanSpace ℝ (Fin d)) ∈ Γ := by
    rcases hN.1 with ⟨Φ, a, b, t₀, _, ht₀, hΦ0, _, hsub⟩
    exact hsub ⟨t₀, ht₀, hΦ0⟩
  by_cases hs1 : s ≤ 1
  · obtain ⟨K, hK_comp, hK_meas, hK_dim, hK_disj⟩ :=
      exists_compact_hyperplane_avoiding_of_isGraphLikeCurve hd hm.isGraphLikeCurve h0Γ
    refine ⟨K, hK_comp, hK_meas, ?_, hK_disj⟩
    rw [hK_dim, ENNReal.toReal_natCast]
    have hd_sub : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
    linarith
  · push Not at hs1
    rcases hm.1 with ⟨L, Φ, a, b, hΦ, hEq⟩
    have hm1 : 1 ≤ m := hΦ.2.1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hs_lt_Nm : s < (N : ℝ) / (m : ℝ) := lt_of_lt_of_le hs (min_le_left _ _)
    have hmn_real : (m : ℝ) < (N : ℝ) := by
      have h1 : 1 < (N : ℝ) / (m : ℝ) := lt_trans hs1 hs_lt_Nm
      have h2 := (lt_div_iff₀ hm_pos).mp h1
      linarith
    have hmn : m < N := by exact_mod_cast hmn_real
    have h0im : (0 : EuclideanSpace ℝ (Fin d)) ∈ Φ '' Set.Icc a b := by
      rw [← hEq]
      exact ⟨0, h0Γ, map_zero L⟩
    obtain ⟨h0Icc, hΦ0⟩ := hΦ.zero_mem_Icc_and_apply_zero h0im
    have hΦ_not_lt : ¬ HasCurveTypeAt Φ a b 0 (N - 1) := by
      intro hlt
      apply hN.2 (N - 1) (by omega)
      refine ⟨L.symm ∘ Φ, a, b, 0,
        (isSmoothCurveOn_comp_continuousLinearEquiv L.symm).mpr hΦ.1, h0Icc,
        by simp [hΦ0], (hasCurveTypeAt_comp_continuousLinearEquiv L.symm).mpr hlt, ?_⟩
      rw [Set.image_comp, ← hEq]
      intro x hx
      rcases hx with ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    rw [hasCurveTypeAt_iff_inner_iteratedDerivWithin hΦ.1 h0Icc] at hΦ_not_lt
    push Not at hΦ_not_lt
    obtain ⟨v, hv0, hv_orth⟩ := hΦ_not_lt (by omega)
    let u : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    have horth : ∀ k < N, inner ℝ (iteratedDerivWithin k Φ (Set.Icc a b) 0) u = 0 := by
      intro k hk
      rcases k with _ | k
      · rw [iteratedDerivWithin_zero, hΦ0, inner_zero_left]
      · have hmem : k + 1 ∈ Finset.Icc 1 (N - 1) := Finset.mem_Icc.mpr ⟨Nat.succ_pos k, by omega⟩
        rw [show u = ‖v‖⁻¹ • v from rfl, real_inner_smul_right, hv_orth (k + 1) hmem, mul_zero]
    obtain ⟨K₀, hK₀_comp, _, hK₀_dim, hK₀_disj⟩ :=
      exists_compact_avoiding_of_isGraphLikeParam_orthog hd hΦ h0Icc hΦ0 hmn hu_norm horth hs1.le hs
    let K : Set (EuclideanSpace ℝ (Fin d)) := L.symm '' K₀
    have hK_comp : IsCompact K := hK₀_comp.image L.symm.continuous
    refine ⟨K, hK_comp, hK_comp.measurableSet, ?_, ?_⟩
    · rw [L.symm.dimH_image, hK₀_dim, ENNReal.toReal_ofReal (by linarith)]
    · rw [Set.disjoint_left]
      intro γ hγΓ hγK
      rcases Set.mem_sub.mp hγK with ⟨x, ⟨x₀, hx₀, rfl⟩, y, ⟨y₀, hy₀, rfl⟩, rfl⟩
      have hLmem : L (L.symm x₀ - L.symm y₀) ∈ (Φ '' Set.Icc a b) \ {0} := by
        refine ⟨?_, ?_⟩
        · rw [← hEq]
          exact ⟨L.symm x₀ - L.symm y₀, hγΓ.1, rfl⟩
        · intro h0
          rw [Set.mem_singleton_iff] at h0
          exact hγΓ.2 (Set.mem_singleton_iff.mpr (L.injective (h0.trans (map_zero L).symm)))
      have hLsub : L (L.symm x₀ - L.symm y₀) ∈ K₀ - K₀ := by
        rw [map_sub, L.apply_symm_apply, L.apply_symm_apply]
        exact Set.sub_mem_sub hx₀ hy₀
      exact Set.disjoint_left.mp hK₀_disj hLmem hLsub

private noncomputable def extremalGraphCurve (d N : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ t ^ (if (i : ℕ) + 1 = d then N else (i : ℕ) + 1)

private lemma extremalGraphCurve_isStandardized {d N : ℕ} (hd : 2 ≤ d) (hN : d ≤ N) :
    IsStandardizedCurve (extremalGraphCurve d N) N
      (fun i : Fin d ↦ if (i : ℕ) + 1 = d then N else (i : ℕ) + 1) (fun _ _ ↦ 1) := by
  refine ⟨by omega, ?_, ?_, ?_, fun _ ↦ contDiffOn_const, fun _ ↦ rfl, ?_⟩
  · intro i
    dsimp only
    split_ifs <;> omega
  · intro i j hij
    have hi : (i : ℕ) < (j : ℕ) := hij
    have hlt_i : (i : ℕ) + 1 ≠ d := by omega
    dsimp only
    simp only [hlt_i, ↓reduceIte]
    split_ifs <;> omega
  · intro i hi
    simp [hi]
  · intro t _ i
    simp [extremalGraphCurve]

private lemma extremalGraphCurve_isSmoothGraphCurve {d N : ℕ} (hd : 2 ≤ d) (hN : d ≤ N) :
    IsSmoothGraphCurve (by omega : 1 ≤ d) (extremalGraphCurve d N '' Set.Icc 0 1) := by
  let Ψ : ℝ → EuclideanSpace ℝ (Fin (d - 1)) := fun t ↦
    WithLp.toLp 2 fun i : Fin (d - 1) ↦ t ^ (if (i : ℕ) + 2 = d then N else (i : ℕ) + 2)
  refine ⟨Ψ, 0, 1, zero_lt_one, ⟨le_rfl, zero_le_one⟩, ?_, ?_, ?_⟩
  · have hpi : ContDiff ℝ ∞ (fun t : ℝ ↦ fun i : Fin (d - 1) ↦
        t ^ (if (i : ℕ) + 2 = d then N else (i : ℕ) + 2)) :=
      contDiff_pi.mpr fun i ↦ contDiff_id.pow _
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d - 1) ↦ ℝ)).symm.contDiff.comp
      hpi).contDiffOn
  · ext i
    have hpos : 1 ≤ if (i : ℕ) + 2 = d then N else (i : ℕ) + 2 := by
      split_ifs <;> omega
    simp [Ψ, zero_pow (Nat.pos_iff_ne_zero.mp hpos)]
  · rw [euclideanGraphFinSet_def]
    refine Set.image_congr fun t _ ↦ ?_
    ext j
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hjeq, euclideanGraphFinPt_zero]
      have hne : (0 : ℕ) + 1 ≠ d := by omega
      simp [extremalGraphCurve, hne]
    · let i : Fin (d - 1) := ⟨j.1 - 1, by omega⟩
      have hjeq : j = ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      rw [hjeq, euclideanGraphFinPt_succ]
      have heq_if : ((i : ℕ) + 1 + 1 = d) ↔ ((i : ℕ) + 2 = d) := by omega
      simp [extremalGraphCurve, Ψ, heq_if]

private lemma exists_hadamard_factor_one {T : ℝ → ℝ} {s₀ : ℝ}
    (hT : ContDiff ℝ ∞ T) (hT0 : T s₀ = 0) :
    ∃ Q : ℝ → ℝ, ContDiff ℝ ∞ Q ∧ ∀ s : ℝ, T s = (s - s₀) * Q s := by
  let eval1 : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ ℝ) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ℝ) ℝ (fun _ ↦ 1)
  let Q : ℝ → ℝ := fun s ↦ eval1 (TauCeti.taylorRemainderFactor 0 T s₀ s)
  refine ⟨Q, eval1.contDiff.comp (ContDiff.contDiff_taylorRemainderFactor (k := (⊤ : ℕ∞))
    (by simpa only [top_add] using hT) s₀), fun s ↦ ?_⟩
  have hexp := (hT.of_le (m := ((1 : ℕ) : WithTop ℕ∞))
    (WithTop.coe_le_coe.mpr le_top)).eq_sum_add_taylorRemainderFactor_apply (n := 0) s₀ s
  simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_smul, iteratedFDeriv_zero_apply, hT0, zero_add] at hexp
  rw [continuousMultilinearMap_const_vec, pow_one, smul_eq_mul] at hexp
  exact hexp

private lemma extremalGraphCurve_hasExactSetCurveTypeAtOrigin {d N : ℕ} (hd : 2 ≤ d) (hN : d ≤ N) :
    HasExactSetCurveTypeAtOrigin (extremalGraphCurve d N '' Set.Icc 0 1) N := by
  have hstd := extremalGraphCurve_isStandardized hd hN
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨⟨extremalGraphCurve d N, 0, 1, 0, hstd.isSmoothCurveOn, h0, hstd.apply_zero,
    hstd.hasExactCurveTypeAt.1, subset_rfl⟩, ?_⟩
  intro M hMN ⟨Θ, c, e, s₀, hΘs, hs₀, hΘ0, hΘM, hΘsub⟩
  have hΘ_coord0 : ∀ s ∈ Set.Icc c e, Θ s ⟨0, by omega⟩ ∈ Set.Icc (0 : ℝ) 1 ∧
      Θ s = extremalGraphCurve d N (Θ s ⟨0, by omega⟩) := by
    intro s hs
    rcases hΘsub ⟨s, hs, rfl⟩ with ⟨t, ht, hEq⟩
    have ht_eq : Θ s ⟨0, by omega⟩ = t := by
      rw [← hEq]
      have hne : (0 : ℕ) + 1 ≠ d := by omega
      simp [extremalGraphCurve, hne]
    rw [ht_eq]
    exact ⟨ht, hEq.symm⟩
  let τ : ℝ → ℝ := fun s ↦ Θ s ⟨0, by omega⟩
  have hτ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) τ (Set.Icc c e) :=
    ((EuclideanSpace.proj ⟨0, by omega⟩).contDiff.comp_contDiffOn hΘs.contDiffOn).congr
      fun _ _ ↦ rfl
  have hτ0 : τ s₀ = 0 := by dsimp [τ]; rw [hΘ0]; rfl
  let ilast : Fin d := ⟨d - 1, by omega⟩
  have hΘ_last : ∀ s ∈ Set.Icc c e, Θ s ilast = (τ s) ^ N := by
    intro s hs
    rw [(hΘ_coord0 s hs).2]
    have hlast : (ilast : ℕ) + 1 = d := by dsimp [ilast]; omega
    simp [extremalGraphCurve, hlast, τ]
  have hlast_van : ∀ k < N, iteratedDerivWithin k (fun s ↦ Θ s ilast) (Set.Icc c e) s₀ = 0 := by
    intro k hk
    obtain ⟨T, hT, hTτ⟩ := TauCeti.exists_smooth_extension_Icc τ hτ_smooth
    have hT0 : T s₀ = 0 := (hTτ hs₀).trans hτ0
    have hEqOn : Set.EqOn (fun s ↦ (T s) ^ N) (fun s ↦ Θ s ilast) (Set.Icc c e) := fun s hs ↦ by
      change (T s) ^ N = Θ s ilast
      rw [hTτ hs, hΘ_last s hs]
    rw [iteratedDerivWithin_Icc_eq_of_ext hΘs.lt (hT.pow N) hEqOn hs₀ k]
    obtain ⟨Q, hQ, hTQ⟩ := exists_hadamard_factor_one hT hT0
    have hTN : (fun s ↦ (T s) ^ N) = fun s ↦ (s - s₀) ^ k • ((s - s₀) ^ (N - k) * (Q s) ^ N) := by
      funext s
      rw [hTQ s, mul_pow, smul_eq_mul, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk.le]
    rw [hTN]
    let R : ℝ → ℝ := fun s ↦ (s - s₀) ^ (N - k) * (Q s) ^ N
    have hR : ContDiff ℝ ∞ R := ((contDiff_id.sub contDiff_const).pow (N - k)).mul (hQ.pow N)
    rw [TauCeti.iteratedDeriv_pow_sub_smul_self (n := k) (a := s₀)
      (hR.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
    simp [R, zero_pow (Nat.sub_ne_zero_of_lt hk)]
  obtain ⟨_, hMu⟩ := (hasCurveTypeAt_iff_inner_iteratedDerivWithin hΘs hs₀).mp hΘM
  have hu : EuclideanSpace.single ilast (1 : ℝ) ≠ 0 := by
    intro h0u
    have h1 : (EuclideanSpace.single ilast (1 : ℝ)) ilast = 0 := by simp [h0u]
    simp at h1
  obtain ⟨k, hk, hkne⟩ := hMu (EuclideanSpace.single ilast 1) hu
  apply hkne
  rw [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul,
    ← hΘs.iteratedDerivWithin_proj hs₀ k ilast]
  exact hlast_van k ((Finset.mem_Icc.mp hk).2.trans_lt hMN)

/-- For `2 ≤ d` and `d ≤ N`, any uniform unavoidability threshold `ε` valid for all smooth curves
in `EuclideanSpace ℝ (Fin d)` of exact curve type `N` at the origin satisfies
`ε ≤ (d - 1) / N`. -/
theorem unavoidabilityThreshold_le_of_exactType {d N : ℕ} (hd : 2 ≤ d) (hN : d ≤ N) {ε : ℝ}
    (hε : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)),
      IsSmoothCurve Γ → HasExactSetCurveTypeAtOrigin Γ N → HasUnavoidabilityThreshold Γ ε) :
    ε ≤ ((d - 1 : ℕ) : ℝ) / (N : ℝ) := by
  let Γ : Set (EuclideanSpace ℝ (Fin d)) := extremalGraphCurve d N '' Set.Icc 0 1
  have hgraph : IsSmoothGraphCurve (by omega) Γ := extremalGraphCurve_isSmoothGraphCurve hd hN
  have hsmooth : IsSmoothCurve Γ := hgraph.isGraphLikeCurve.isSmoothCurve
  have hexact : HasExactSetCurveTypeAtOrigin Γ N :=
    extremalGraphCurve_hasExactSetCurveTypeAtOrigin hd hN
  have hsub1 : HasGraphLikeSubtype (by omega) Γ 1 := hgraph.hasGraphLikeSubtype_one
  have hthresh : HasUnavoidabilityThreshold Γ ε := hε Γ hsmooth hexact
  by_contra hgt
  push Not at hgt
  set bound : ℝ := (d : ℝ) - ((d - 1 : ℕ) : ℝ) / (N : ℝ)
  have hlt_bound : (d : ℝ) - ε < bound := by dsimp [bound]; linarith
  let s : ℝ := ((d : ℝ) - ε + bound) / 2
  have hs_gt : (d : ℝ) - ε < s := by dsimp [s]; linarith
  have hs_lt_bound : s < bound := by dsimp [s]; linarith
  have hmin_eq : min ((N : ℝ) / (1 : ℕ))
      ((d : ℝ) - ((d - 1 : ℕ) : ℝ) * (1 : ℕ) / (N : ℝ)) = bound := by
    simp only [Nat.cast_one, div_one, mul_one]
    refine min_eq_right ?_
    have hN_cast : (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hnonneg : (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) / (N : ℝ) := by positivity
    linarith
  have hs_lt : s < min ((N : ℝ) / ((1 : ℕ) : ℝ))
      ((d : ℝ) - ((d - 1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / (N : ℝ)) := by
    rwa [hmin_eq]
  obtain ⟨K, _, hK_meas, hK_dim, hK_disj⟩ :=
    exists_avoiding_set_of_isGraphLikeCurve_type_subtype hd hexact hsub1 hs_lt
  obtain ⟨γ, hγΓ, hγK⟩ := hthresh.2 K hK_meas (lt_of_lt_of_le hs_gt hK_dim)
  exact Set.disjoint_left.mp hK_disj hγΓ hγK

end Avoidance

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete positive witness: the parabola `{(t, t^2) : t ∈ [0, 1]}` in
`EuclideanSpace ℝ (Fin 2)` is an ordinary smooth graph curve. -/
theorem isSmoothGraphCurve_parabola :
    IsSmoothGraphCurve (by omega : 1 ≤ 2)
      ((fun t : ℝ ↦ (WithLp.toLp 2 ![t, t ^ 2] : EuclideanSpace ℝ (Fin 2))) '' Set.Icc 0 1) := by
  let Ψ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 ![t ^ 2]
  refine ⟨Ψ, 0, 1, zero_lt_one, ⟨le_rfl, zero_le_one⟩, ?_, ?_, ?_⟩
  · have hpi : ContDiff ℝ ∞ (fun t : ℝ ↦ (![t ^ 2] : Fin 1 → ℝ)) :=
      contDiff_pi.mpr fun i ↦ by fin_cases i; exact contDiff_id.pow 2
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.contDiff.comp hpi).contDiffOn
  · ext i; fin_cases i; simp [Ψ]
  · rw [euclideanGraphFinSet_def]
    refine Set.image_congr fun t _ ↦ ?_
    ext j
    fin_cases j
    · exact (euclideanGraphFinPt_zero (by omega : 1 ≤ 2) Ψ t).symm
    · exact (euclideanGraphFinPt_succ (by omega : 1 ≤ 2) Ψ t 0).symm

/-- The parabola `{(t, t^2) : t ∈ [0, 1]}` in `EuclideanSpace ℝ (Fin 2)` has graph-like
subtype `1`. -/
theorem hasGraphLikeSubtype_parabola_one :
    HasGraphLikeSubtype (by omega : 1 ≤ 2)
      ((fun t : ℝ ↦ (WithLp.toLp 2 ![t, t ^ 2] : EuclideanSpace ℝ (Fin 2))) '' Set.Icc 0 1) 1 :=
  isSmoothGraphCurve_parabola.hasGraphLikeSubtype_one

/-- Concrete infinite-type smooth graph witness: the image of `flatCurve` on `[0, 1]` is an
ordinary smooth graph curve in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isSmoothGraphCurve_flatCurve :
    IsSmoothGraphCurve (by omega : 1 ≤ 2) (flatCurve '' Set.Icc 0 1) := by
  let Ψ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 ![expNegInvGlue t]
  refine ⟨Ψ, 0, 1, zero_lt_one, ⟨le_rfl, zero_le_one⟩, ?_, ?_, ?_⟩
  · have hpi : ContDiff ℝ ∞ (fun t : ℝ ↦ (![expNegInvGlue t] : Fin 1 → ℝ)) :=
      contDiff_pi.mpr fun i ↦ by fin_cases i; exact expNegInvGlue.contDiff
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.contDiff.comp hpi).contDiffOn
  · ext i; fin_cases i; simp [Ψ, expNegInvGlue.zero_of_nonpos le_rfl]
  · rw [euclideanGraphFinSet_def]
    refine Set.image_congr fun t _ ↦ ?_
    ext j
    fin_cases j
    · exact (euclideanGraphFinPt_zero (by omega : 1 ≤ 2) Ψ t).symm
    · exact (euclideanGraphFinPt_succ (by omega : 1 ≤ 2) Ψ t 0).symm

private lemma tendsto_abs_div_pow_expNegInvGlue (m : ℕ) :
    Filter.Tendsto (fun x : ℝ ↦ |expNegInvGlue x| / |x| ^ m) (𝓝 0) (𝓝 0) := by
  have hpol := expNegInvGlue.tendsto_polynomial_inv_mul_zero (Polynomial.X ^ m)
  have hnorm := hpol.norm
  rw [norm_zero] at hnorm
  refine hnorm.congr fun x ↦ ?_
  simp only [Polynomial.eval_pow, Polynomial.eval_X, inv_pow, inv_mul_eq_div, Real.norm_eq_abs,
    abs_div, abs_pow]

private lemma iteratedDeriv_expNegInvGlue_comp_zero {T : ℝ → ℝ} {s₀ : ℝ}
    (hT : ContDiff ℝ ∞ T) (hT0 : T s₀ = 0) (k : ℕ) :
    iteratedDeriv k (fun s ↦ expNegInvGlue (T s)) s₀ = 0 := by
  obtain ⟨Q, hQ, hTQ⟩ := exists_hadamard_factor_one hT hT0
  induction k using Nat.strong_induction_on with
  | _ m ih =>
    let F : ℝ → ℝ := fun s ↦ expNegInvGlue (T s)
    have hF : ContDiff ℝ ∞ F := expNegInvGlue.contDiff.comp hT
    let evalR : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) ↦ ℝ) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) ↦ ℝ) ℝ (fun _ ↦ 1)
    let R : ℝ → ℝ := fun s ↦ evalR (TauCeti.taylorRemainderFactor m F s₀ s)
    have hR_cont : Continuous R :=
      (evalR.contDiff.comp (ContDiff.contDiff_taylorRemainderFactor (k := (⊤ : ℕ∞))
        (by simpa only [top_add] using hF) s₀)).continuous
    have hF_exp : ∀ s : ℝ, F s = ((m.factorial : ℝ)⁻¹ * iteratedDeriv m F s₀) * (s - s₀) ^ m +
        (s - s₀) ^ (m + 1) * R s := by
      intro s
      have hexp := (hF.of_le (m := ((m + 1 : ℕ) : WithTop ℕ∞))
        (WithTop.coe_le_coe.mpr le_top)).eq_sum_add_taylorRemainderFactor_apply (n := m) s₀ s
      rw [Finset.sum_range_succ] at hexp
      have hsum_zero : (∑ j ∈ Finset.range m,
          ((j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j F s₀ (fun _ ↦ s - s₀))) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [continuousMultilinearMap_const_vec, ← iteratedDeriv_eq_iteratedFDeriv,
          ih j (Finset.mem_range.mp hj), smul_zero, smul_zero]
      rw [hsum_zero, zero_add, continuousMultilinearMap_const_vec,
        ← iteratedDeriv_eq_iteratedFDeriv, continuousMultilinearMap_const_vec] at hexp
      simpa [R, evalR, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hexp
    by_contra hne
    let coeff : ℝ := |(m.factorial : ℝ)⁻¹ * iteratedDeriv m F s₀|
    have hcoeff_pos : 0 < coeff :=
      abs_pos.mpr (mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))) hne)
    obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhds_nhds.mp
      (tendsto_abs_div_pow_expNegInvGlue (m + 1)) 1 zero_lt_one
    have hI : (s₀ : ℝ) ∈ Set.Icc (s₀ - 1) (s₀ + 1) := ⟨by linarith, by linarith⟩
    obtain ⟨sQ, _, hQmax⟩ := isCompact_Icc.exists_isMaxOn ⟨s₀, hI⟩
      (continuous_abs.comp hQ.continuous).continuousOn
    obtain ⟨sR, _, hRmax⟩ := isCompact_Icc.exists_isMaxOn ⟨s₀, hI⟩
      (continuous_abs.comp hR_cont).continuousOn
    let MQ : ℝ := |Q sQ| + 1
    let MR : ℝ := |R sR| + 1
    have hMQ_pos : 0 < MQ := by positivity
    let Ctot : ℝ := MQ ^ (m + 1) + MR
    have hCtot_pos : 0 < Ctot := by positivity
    let ε : ℝ := min 1 (min (η / (2 * MQ)) (coeff / (2 * Ctot)))
    have hε_pos : 0 < ε := lt_min zero_lt_one
      (lt_min (div_pos hη_pos (mul_pos zero_lt_two hMQ_pos))
        (div_pos hcoeff_pos (mul_pos zero_lt_two hCtot_pos)))
    let s : ℝ := s₀ + ε
    have hs_mem : s ∈ Set.Icc (s₀ - 1) (s₀ + 1) := by
      have hε1 : ε ≤ 1 := min_le_left _ _
      exact ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
    have hs_sub : s - s₀ = ε := by dsimp [s]; ring
    have hQle : |Q s| ≤ MQ := by
      have h1 : |Q s| ≤ |Q sQ| := hQmax hs_mem
      dsimp [MQ]; linarith
    have hTs : |T s| ≤ MQ * ε := by
      rw [hTQ s, hs_sub, abs_mul, abs_of_pos hε_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right hQle hε_pos.le
    have hFs_ub : |F s| ≤ MQ ^ (m + 1) * ε ^ (m + 1) := by
      by_cases hT0s : T s = 0
      · dsimp [F]; rw [hT0s, expNegInvGlue.zero, abs_zero]; positivity
      · have hε_η : ε ≤ η / (2 * MQ) := (min_le_right _ _).trans (min_le_left _ _)
        have hTs_lt_η : dist (T s) 0 < η := by
          rw [Real.dist_eq, sub_zero]
          have h1 := mul_le_mul_of_nonneg_left hε_η hMQ_pos.le
          have h2 : MQ * (η / (2 * MQ)) = η / 2 := by field_simp [hMQ_pos.ne']
          linarith
        have hdiv_lt := hη hTs_lt_η
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdiv_lt
        have hTpow_pos : 0 < |T s| ^ (m + 1) := pow_pos (abs_pos.mpr hT0s) (m + 1)
        have h1 : |F s| ≤ |T s| ^ (m + 1) := by
          dsimp [F]
          exact ((div_lt_one hTpow_pos).mp hdiv_lt).le
        exact h1.trans ((pow_le_pow_left₀ (abs_nonneg _) hTs (m + 1)).trans_eq (mul_pow MQ ε _))
    have hRs_ub : |R s| ≤ MR := by
      have h1 : |R s| ≤ |R sR| := hRmax hs_mem
      dsimp [MR]; linarith
    have hlead : coeff * ε ^ m ≤ |F s| + |R s| * ε ^ (m + 1) := by
      have hexp_s := hF_exp s
      rw [hs_sub] at hexp_s
      have hrew : ((m.factorial : ℝ)⁻¹ * iteratedDeriv m F s₀) * ε ^ m =
          F s - ε ^ (m + 1) * R s := by linarith
      have h1 : coeff * ε ^ m = |F s - ε ^ (m + 1) * R s| := by
        rw [← hrew, abs_mul, abs_pow, abs_of_pos hε_pos]
      rw [h1]
      calc
        |F s - ε ^ (m + 1) * R s| ≤ |F s| + |ε ^ (m + 1) * R s| := abs_sub _ _
        _ = |F s| + |R s| * ε ^ (m + 1) := by
            rw [abs_mul, abs_pow, abs_of_pos hε_pos, mul_comm]
    have hcomb : coeff * ε ^ m ≤ Ctot * ε ^ (m + 1) := by
      have h2 := mul_le_mul_of_nonneg_right hRs_ub (pow_nonneg hε_pos.le (m + 1))
      dsimp [Ctot]
      linarith
    have hdiv : coeff ≤ Ctot * ε := by
      rw [pow_succ, ← mul_assoc, mul_comm Ctot (ε ^ m), mul_assoc] at hcomb
      have hpow_pos : 0 < ε ^ m := pow_pos hε_pos m
      nlinarith
    have hε_le : ε ≤ coeff / (2 * Ctot) := (min_le_right _ _).trans (min_le_right _ _)
    have hmul : Ctot * ε ≤ coeff / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hε_le hCtot_pos.le
      have h2 : Ctot * (coeff / (2 * Ctot)) = coeff / 2 := by field_simp [hCtot_pos.ne']
      linarith
    linarith

/-- Negative / avoidance witness: the smooth flat graph curve `flatCurve '' Set.Icc 0 1` in
`EuclideanSpace ℝ (Fin 2)` is of infinite type at the origin and hence avoidable. -/
theorem isAvoidableSet_flatCurve_image :
    IsAvoidableSet (flatCurve '' Set.Icc 0 1) := by
  have hgraph : IsSmoothGraphCurve (by omega : 1 ≤ 2) (flatCurve '' Set.Icc 0 1) :=
    isSmoothGraphCurve_flatCurve
  refine isAvoidableSet_of_isGraphLikeCurve_not_isFiniteType (by omega) hgraph.isGraphLikeCurve
    hgraph.zero_mem ?_
  rintro ⟨N, Θ, c, e, s₀, hΘs, hs₀, hΘ0, hΘN, hΘsub⟩
  have hΘ_coord : ∀ s ∈ Set.Icc c e, Θ s 0 ∈ Set.Icc (0 : ℝ) 1 ∧
      Θ s = flatCurve (Θ s 0) := by
    intro s hs
    rcases hΘsub ⟨s, hs, rfl⟩ with ⟨t, ht, hEq⟩
    have ht_eq : Θ s 0 = t := by rw [← hEq, flatCurve_apply_zero]
    rw [ht_eq]
    exact ⟨ht, hEq.symm⟩
  let τ : ℝ → ℝ := fun s ↦ Θ s 0
  have hτ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) τ (Set.Icc c e) :=
    ((EuclideanSpace.proj (0 : Fin 2)).contDiff.comp_contDiffOn hΘs.contDiffOn).congr
      fun _ _ ↦ rfl
  have hτ0 : τ s₀ = 0 := by dsimp [τ]; rw [hΘ0]; rfl
  have hΘ1 : ∀ s ∈ Set.Icc c e, Θ s 1 = expNegInvGlue (τ s) := fun s hs ↦ by
    rw [(hΘ_coord s hs).2, flatCurve_apply_one]
  have hvan : ∀ k : ℕ, iteratedDerivWithin k (fun s ↦ Θ s 1) (Set.Icc c e) s₀ = 0 := by
    intro k
    obtain ⟨T, hT, hTτ⟩ := TauCeti.exists_smooth_extension_Icc τ hτ_smooth
    have hT0 : T s₀ = 0 := (hTτ hs₀).trans hτ0
    have hEqOn : Set.EqOn (fun s ↦ expNegInvGlue (T s)) (fun s ↦ Θ s 1) (Set.Icc c e) :=
      fun s hs ↦ by
        change expNegInvGlue (T s) = Θ s 1
        rw [hTτ hs, hΘ1 s hs]
    rw [iteratedDerivWithin_Icc_eq_of_ext hΘs.lt (expNegInvGlue.contDiff.comp hT) hEqOn hs₀ k]
    exact iteratedDeriv_expNegInvGlue_comp_zero hT hT0 k
  obtain ⟨_, hNu⟩ := (hasCurveTypeAt_iff_inner_iteratedDerivWithin hΘs hs₀).mp hΘN
  have hu : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ≠ 0 := by
    intro h0u
    have h1 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 0 := by simp [h0u]
    simp at h1
  obtain ⟨k, _, hkne⟩ := hNu (EuclideanSpace.single 1 1) hu
  apply hkne
  rw [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul,
    ← hΘs.iteratedDerivWithin_proj hs₀ k 1]
  exact hvan k

end Witnesses

end Papers.arxiv_2304_02882
