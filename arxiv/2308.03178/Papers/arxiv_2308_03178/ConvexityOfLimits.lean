module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denys Slobodianiuk, "The set of limits of
   Riemann integral sums of a multifunction and Banach space geometry", arXiv:2308.03178,
   https://arxiv.org/abs/2308.03178. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03178.Defs
public import Papers.arxiv_2308_03178.ConvexHullInvariance
public import Papers.arxiv_2308_03178.LpOneCounterexample
public import PaperLib.Analysis.Infratype.Basic
public import PaperLib.Geometry.Convex.BoundedConvexSupport

import PaperLib.Analysis.Infratype.RiemannSumConvexity
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Convexity of Limit Sets `I(F)` in `MULTICONV`

This module formalizes Section 3 of Slobodianiuk (`arXiv:2308.03178`) on Minkowski convexity of
multifunction Riemann sum limit sets `multiLimitSet F`:

- Minkowski convexity `IsMinkowskiConvex`, the convex class `InConvClass` (`CONV`), the
  multiconvex class `InMulticonvClass` (`MULTICONV`), the inclusion `MULTICONV ⊆ CONV`, and
  failure of both classes in `ℓ¹` (`not_inConvClass_lpOne`, `not_inMulticonvClass_lpOne`).
- Convexity of `RiemannSum.limitSet f` for functions `f : ℝ → E` with totally bounded image on
  `[0, 1]` (`convex_limitSet_of_totallyBounded`).
- Rådström support embedding properties (`NormedSpace.radstromSupport`) for Minkowski addition,
  nonnegative scaling, and Hausdorff distance, together with the multifunction `embedding lemma`.
- Convexity of `multiLimitSet F` for multifunctions with totally bounded image in nontrivial
  infratype spaces, both in Hausdorff-distance form (up to closure, or exact when the Minkowski
  combination is closed) and in union-totally-bounded form in Banach spaces.
- Membership of every finite-dimensional real normed space in `MULTICONV`.

## Main declarations

- `Papers.arxiv_2308_03178.IsMinkowskiConvex`,
  `Papers.arxiv_2308_03178.InConvClass`,
  `Papers.arxiv_2308_03178.InMulticonvClass`,
  `Papers.arxiv_2308_03178.InMulticonvClass.inConvClass`,
  `Papers.arxiv_2308_03178.not_inConvClass_lpOne`,
  `Papers.arxiv_2308_03178.not_inMulticonvClass_lpOne`.
- `Papers.arxiv_2308_03178.convex_limitSet_of_totallyBounded`.
- `Papers.arxiv_2308_03178.radstromSupport_add_eq`,
  `Papers.arxiv_2308_03178.radstromSupport_smul_eq`,
  `Papers.arxiv_2308_03178.dist_radstromSupport_eq_hausdorffDist_of_convex`,
  `Papers.arxiv_2308_03178.dist_radstromSupport_eq_hausdorffDist_conv`,
  `Papers.arxiv_2308_03178.radstromSupport_multiSum`,
  `Papers.arxiv_2308_03178.tendsto_multiSum_iff_tendsto_radstromSupport_of_convex`,
  `Papers.arxiv_2308_03178.tendsto_radstromSupport_of_tendsto_multiSum`.
- `Papers.arxiv_2308_03178.HasHausdorffTotallyBoundedImage`,
  `closure_convexCombination_mem_multiLimitSet_of_hasHausdorffTotallyBoundedImage`,
  `convexCombination_mem_multiLimitSet_of_hasHausdorffTotallyBoundedImage_of_isClosed`,
  `Papers.arxiv_2308_03178.isMinkowskiConvex_multiLimitSet_of_totallyBounded`,
  `Papers.arxiv_2308_03178.inMulticonvClass_of_finiteDimensional`.

## Source correspondence

Corresponds to `main.tex` Section 3 (`CONV`, `MULTICONV`, and `\label{theorem 7}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset PaperLib
open scoped BigOperators Pointwise Topology ENNReal

namespace Papers.arxiv_2308_03178

section ConvexityClasses

/-- A family `S : Set (Set E)` of subsets of a real normed space is Minkowski-convex if for all
`A, B ∈ S` and `a, b ≥ 0` with `a + b = 1`, the Minkowski combination `a • A + b • B` belongs to
`S`. -/
def IsMinkowskiConvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set (Set E)) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → a • A + b • B ∈ S

/-- Definitional expansion of `IsMinkowskiConvex`. -/
theorem isMinkowskiConvex_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set (Set E)) :
    IsMinkowskiConvex S =
      ∀ A ∈ S, ∀ B ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → a • A + b • B ∈ S := by
  rw [IsMinkowskiConvex]

/-- Characterization of `IsMinkowskiConvex`. -/
@[simp]
theorem isMinkowskiConvex_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Set E)} :
    IsMinkowskiConvex S ↔
      ∀ A ∈ S, ∀ B ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → a • A + b • B ∈ S := by
  rw [isMinkowskiConvex_def]

/-- Closure of a Minkowski-convex family under Minkowski convex combinations. -/
theorem IsMinkowskiConvex.smul_add_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Set E)} (hS : IsMinkowskiConvex S) {A B : Set E} (hA : A ∈ S) (hB : B ∈ S)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • A + b • B ∈ S :=
  hS A hA B hB a b ha hb hab

/-- A real normed space `E` belongs to the convex class (`CONV`) if for every function
`f : ℝ → E` bounded on `[0, 1]`, its Riemann sum limit set `RiemannSum.limitSet f` is convex. -/
def InConvClass (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ f : ℝ → E, (∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) →
    Convex ℝ (RiemannSum.limitSet f)

/-- Definitional expansion of `InConvClass`. -/
theorem inConvClass_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    InConvClass E =
      ∀ f : ℝ → E, (∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) →
        Convex ℝ (RiemannSum.limitSet f) := by
  rw [InConvClass]

/-- Characterization of `InConvClass`. -/
@[simp]
theorem inConvClass_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    InConvClass E ↔
      ∀ f : ℝ → E, (∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) →
        Convex ℝ (RiemannSum.limitSet f) := by
  rw [inConvClass_def]

/-- A real normed space `E` belongs to the multiconvex class (`MULTICONV`) if for every
nonempty-valued bounded multifunction `F : ℝ → Set E` on `[0, 1]`, its limit set
`multiLimitSet F` is Minkowski-convex. -/
def InMulticonvClass (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ F : ℝ → Set E, IsNonemptyValued F → IsBoundedMultifunction F →
    IsMinkowskiConvex (multiLimitSet F)

/-- Definitional expansion of `InMulticonvClass`. -/
theorem inMulticonvClass_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    InMulticonvClass E =
      ∀ F : ℝ → Set E, IsNonemptyValued F → IsBoundedMultifunction F →
        IsMinkowskiConvex (multiLimitSet F) := by
  rw [InMulticonvClass]

/-- Characterization of `InMulticonvClass`. -/
@[simp]
theorem inMulticonvClass_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    InMulticonvClass E ↔
      ∀ F : ℝ → Set E, IsNonemptyValued F → IsBoundedMultifunction F →
        IsMinkowskiConvex (multiLimitSet F) := by
  rw [inMulticonvClass_def]

/-- Every space in `MULTICONV` belongs to `CONV`, via singleton-valued multifunctions. -/
theorem InMulticonvClass.inConvClass {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : InMulticonvClass E) : InConvClass E := by
  intro f ⟨M, hM⟩ x₁ hx₁ x₂ hx₂ a b ha hb hab
  let F : ℝ → Set E := fun t ↦ {f t}
  have hmc : IsMinkowskiConvex (multiLimitSet F) :=
    h F (isNonemptyValued_singleton f) (isBoundedMultifunction_singleton hM)
  have hx₁_mem : ({x₁} : Set E) ∈ multiLimitSet F := by
    rw [multiLimitSet_singleton]
    exact ⟨x₁, hx₁, rfl⟩
  have hx₂_mem : ({x₂} : Set E) ∈ multiLimitSet F := by
    rw [multiLimitSet_singleton]
    exact ⟨x₂, hx₂, rfl⟩
  have hcomb : a • ({x₁} : Set E) + b • ({x₂} : Set E) ∈ multiLimitSet F :=
    hmc.smul_add_mem hx₁_mem hx₂_mem ha hb hab
  have hset_eq : a • ({x₁} : Set E) + b • ({x₂} : Set E) = {a • x₁ + b • x₂} := by
    ext z
    simp
  rw [hset_eq, multiLimitSet_singleton] at hcomb
  obtain ⟨y, hy, hy_eq⟩ := hcomb
  have hxy : a • x₁ + b • x₂ = y := Set.singleton_eq_singleton_iff.1 hy_eq.symm
  exact hxy ▸ hy

/-- The sequence space `ℓ¹` does not belong to `CONV`. -/
theorem not_inConvClass_lpOne : ¬ InConvClass (lp (fun _ : ℕ ↦ ℝ) 1) := by
  intro h
  obtain ⟨f, hf_bdd, hf_nconv⟩ := exists_bounded_not_convex_limitSet_lpOne
  exact hf_nconv (h f hf_bdd)

/-- The sequence space `ℓ¹` does not belong to `MULTICONV`. -/
theorem not_inMulticonvClass_lpOne : ¬ InMulticonvClass (lp (fun _ : ℕ ↦ ℝ) 1) :=
  fun h ↦ not_inConvClass_lpOne h.inConvClass

end ConvexityClasses

section TotallyBoundedSingleValued

/-- If `f : ℝ → E` has totally bounded image on `[0, 1]`, then `RiemannSum.limitSet f` is
convex. -/
theorem convex_limitSet_of_totallyBounded
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (htb : TotallyBounded (f '' Set.Icc (0 : ℝ) 1)) :
    Convex ℝ (RiemannSum.limitSet f) :=
  RiemannSum.convex_limitSet_of_totallyBounded htb

end TotallyBoundedSingleValued

section RadstromSupportAndEmbedding

/-- The Rådström support embedding is additive with respect to Minkowski addition of nonempty
bounded sets. -/
theorem radstromSupport_add_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set E} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAbdd : Bornology.IsBounded A) (hBbdd : Bornology.IsBounded B) :
    NormedSpace.radstromSupport (A + B) =
      NormedSpace.radstromSupport A + NormedSpace.radstromSupport B :=
  NormedSpace.radstromSupport_add hAne hBne hAbdd hBbdd

/-- The Rådström support embedding is positively homogeneous on nonempty bounded sets. -/
theorem radstromSupport_smul_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A)
    {c : ℝ} (hc : 0 ≤ c) :
    NormedSpace.radstromSupport (c • A) = c • NormedSpace.radstromSupport A :=
  NormedSpace.radstromSupport_smul_of_nonneg hAne hAbdd hc

/-- On nonempty bounded convex sets, the norm difference of Rådström support functions equals
Hausdorff distance. -/
theorem dist_radstromSupport_eq_hausdorffDist_of_convex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set E} (hAconv : Convex ℝ A) (hBconv : Convex ℝ B)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAbdd : Bornology.IsBounded A) (hBbdd : Bornology.IsBounded B) :
    ‖NormedSpace.radstromSupport A - NormedSpace.radstromSupport B‖ =
      Metric.hausdorffDist A B := by
  rw [← dist_eq_norm]
  exact NormedSpace.dist_radstromSupport_eq_hausdorffDist hAconv hBconv hAne hBne hAbdd hBbdd

/-- On arbitrary nonempty bounded sets, the norm difference of Rådström support functions equals
the Hausdorff distance between their convex hulls. -/
theorem dist_radstromSupport_eq_hausdorffDist_conv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set E} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAbdd : Bornology.IsBounded A) (hBbdd : Bornology.IsBounded B) :
    ‖NormedSpace.radstromSupport A - NormedSpace.radstromSupport B‖ =
      Metric.hausdorffDist (convexHull ℝ A) (convexHull ℝ B) := by
  rw [← dist_eq_norm]
  exact NormedSpace.dist_radstromSupport_eq_hausdorffDist_convexHull hAne hBne hAbdd hBbdd

private lemma isBounded_add_sets {E : Type*} [NormedAddCommGroup E]
    {A B : Set E} (hAbdd : Bornology.IsBounded A) (hBbdd : Bornology.IsBounded B) :
    Bornology.IsBounded (A + B) := by
  obtain ⟨R₁, hR₁⟩ := hAbdd.subset_closedBall (0 : E)
  obtain ⟨R₂, hR₂⟩ := hBbdd.subset_closedBall (0 : E)
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := R₁ + R₂)).subset ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have hx' := hR₁ hx
  have hy' := hR₂ hy
  rw [Metric.mem_closedBall, dist_zero_right] at hx' hy' ⊢
  exact (norm_add_le x y).trans (add_le_add hx' hy')

private lemma isBounded_smul_set {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} (hAbdd : Bornology.IsBounded A) (c : ℝ) :
    Bornology.IsBounded (c • A) := by
  obtain ⟨R, _, hR⟩ := hAbdd.exists_pos_norm_le
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := |c| * R)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hR x hx) (abs_nonneg c)

private lemma radstromSupport_singleton_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    NormedSpace.radstromSupport ({(0 : E)} : Set E) = 0 := by
  ext f
  rw [NormedSpace.radstromSupport_apply (Set.singleton_nonempty 0) Bornology.isBounded_singleton]
  simp

/-- Applying `NormedSpace.radstromSupport` to a multifunction Riemann sum `multiSum F P` equals
the vector-valued Riemann sum `RiemannSum.eval` of `t ↦ NormedSpace.radstromSupport (F t)`. -/
theorem radstromSupport_multiSum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Set E} (hne : IsNonemptyValued F) (hbdd : IsBoundedMultifunction F)
    (P : RiemannSum.TaggedPartition) :
    NormedSpace.radstromSupport (multiSum F P) =
      RiemannSum.eval (fun t ↦ NormedSpace.radstromSupport (F t)) P := by
  classical
  let term : Fin P.size → Set E :=
    fun i ↦ (P.pts i.succ - P.pts i.castSucc) • F (P.tag i)
  have hsum : ∀ s : Finset (Fin P.size),
      (∑ i ∈ s, term i).Nonempty ∧ Bornology.IsBounded (∑ i ∈ s, term i) ∧
        NormedSpace.radstromSupport (∑ i ∈ s, term i) =
          ∑ i ∈ s, (P.pts i.succ - P.pts i.castSucc) •
            NormedSpace.radstromSupport (F (P.tag i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      change ({(0 : E)} : Set E).Nonempty ∧ Bornology.IsBounded ({(0 : E)} : Set E) ∧
        NormedSpace.radstromSupport ({(0 : E)} : Set E) = 0
      exact ⟨Set.singleton_nonempty 0, Bornology.isBounded_singleton,
        radstromSupport_singleton_zero⟩
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hTa_ne : (term a).Nonempty :=
        (hne.nonempty (P.tag_mem_Icc a)).smul_set
      have hTa_bdd : Bornology.IsBounded (term a) :=
        isBounded_smul_set (hbdd.isBounded_at (P.tag_mem_Icc a)) _
      refine ⟨hTa_ne.add ih.1, isBounded_add_sets hTa_bdd ih.2.1, ?_⟩
      rw [radstromSupport_add_eq hTa_ne ih.1 hTa_bdd ih.2.1, ih.2.2]
      congr 1
      exact radstromSupport_smul_eq (hne.nonempty (P.tag_mem_Icc a))
        (hbdd.isBounded_at (P.tag_mem_Icc a)) (P.sub_pos a).le
  rw [multiSum_def, RiemannSum.eval_def]
  exact (hsum Finset.univ).2.2

/-- **Embedding lemma (a)**: for a convex-valued bounded nonempty-valued multifunction `F` and any
convex nonempty bounded set `L`, `multiSum F (P k)` converges to `L` in Hausdorff distance if and
only if the Riemann sums of `t ↦ NormedSpace.radstromSupport (F t)` converge to
`NormedSpace.radstromSupport L`. -/
theorem tendsto_multiSum_iff_tendsto_radstromSupport_of_convex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Set E} (hne : IsNonemptyValued F) (hbdd : IsBoundedMultifunction F)
    (hconv : IsConvexValued F)
    {P : ℕ → RiemannSum.TaggedPartition}
    {L : Set E} (hLconv : Convex ℝ L) (hLne : L.Nonempty) (hLbdd : Bornology.IsBounded L) :
    Tendsto (fun k ↦ Metric.hausdorffDist (multiSum F (P k)) L) atTop (𝓝 0) ↔
      Tendsto (fun k ↦ RiemannSum.eval (fun t ↦ NormedSpace.radstromSupport (F t)) (P k))
        atTop (𝓝 (NormedSpace.radstromSupport L)) := by
  have hcongr : ∀ k : ℕ,
      Metric.hausdorffDist (multiSum F (P k)) L =
        dist (RiemannSum.eval (fun t ↦ NormedSpace.radstromSupport (F t)) (P k))
          (NormedSpace.radstromSupport L) := fun k ↦ by
    rw [dist_eq_norm, ← radstromSupport_multiSum hne hbdd (P k)]
    exact (dist_radstromSupport_eq_hausdorffDist_of_convex
      (multiSum_convex hconv (P k)) hLconv (multiSum_nonempty hne (P k)) hLne
      (multiSum_isBounded hbdd (P k)) hLbdd).symm
  simp_rw [hcongr]
  exact tendsto_iff_dist_tendsto_zero.symm

/-- **Embedding lemma (b)**: for a convex-valued bounded nonempty-valued multifunction `F` and any
closed nonempty bounded set `L`, convergence of `multiSum F (P k)` to `L` in Hausdorff distance
implies convergence of the Riemann sums of `t ↦ NormedSpace.radstromSupport (F t)` to
`NormedSpace.radstromSupport L`. -/
theorem tendsto_radstromSupport_of_tendsto_multiSum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Set E} (hne : IsNonemptyValued F) (hbdd : IsBoundedMultifunction F)
    (hconv : IsConvexValued F)
    {P : ℕ → RiemannSum.TaggedPartition}
    {L : Set E} (hLcl : IsClosed L) (hLne : L.Nonempty) (hLbdd : Bornology.IsBounded L)
    (htend : Tendsto (fun k ↦ Metric.hausdorffDist (multiSum F (P k)) L) atTop (𝓝 0)) :
    Tendsto (fun k ↦ RiemannSum.eval (fun t ↦ NormedSpace.radstromSupport (F t)) (P k))
      atTop (𝓝 (NormedSpace.radstromSupport L)) := by
  have hLconv : Convex ℝ L :=
    convex_of_tendsto_hausdorffDist (fun k ↦ multiSum_nonempty hne (P k))
      (fun k ↦ multiSum_isBounded hbdd (P k)) (fun k ↦ multiSum_convex hconv (P k))
      hLcl hLne hLbdd htend
  exact (tendsto_multiSum_iff_tendsto_radstromSupport_of_convex hne hbdd hconv hLconv hLne
    hLbdd).1 htend

end RadstromSupportAndEmbedding

section TotallyBoundedMultifunction

/-- A multifunction `F : ℝ → Set E` has totally bounded image on `[0, 1]` with respect to
Hausdorff distance if for every `ε > 0`, finitely many values `{F s : s ∈ S}` (`S ⊆ [0, 1]`)
form a Hausdorff `ε`-net of `{F t : t ∈ [0, 1]}`. -/
def HasHausdorffTotallyBoundedImage {E : Type*} [NormedAddCommGroup E]
    (F : ℝ → Set E) : Prop :=
  ∀ ε > 0, ∃ S : Finset ℝ, S.Nonempty ∧ (∀ s ∈ S, s ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ s ∈ S, Metric.hausdorffDist (F t) (F s) < ε

/-- Definitional expansion of `HasHausdorffTotallyBoundedImage`. -/
theorem hasHausdorffTotallyBoundedImage_def {E : Type*} [NormedAddCommGroup E]
    (F : ℝ → Set E) :
    HasHausdorffTotallyBoundedImage F =
      ∀ ε > 0, ∃ S : Finset ℝ, S.Nonempty ∧ (∀ s ∈ S, s ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ s ∈ S, Metric.hausdorffDist (F t) (F s) < ε := by
  rw [HasHausdorffTotallyBoundedImage]

/-- Characterization of `HasHausdorffTotallyBoundedImage`. -/
@[simp]
theorem hasHausdorffTotallyBoundedImage_iff {E : Type*} [NormedAddCommGroup E]
    {F : ℝ → Set E} :
    HasHausdorffTotallyBoundedImage F ↔
      ∀ ε > 0, ∃ S : Finset ℝ, S.Nonempty ∧ (∀ s ∈ S, s ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ s ∈ S, Metric.hausdorffDist (F t) (F s) < ε := by
  rw [hasHausdorffTotallyBoundedImage_def]

private lemma totallyBounded_radstromSupport_conv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Set E} (hne : IsNonemptyValued F) (hbdd : IsBoundedMultifunction F)
    (htb : HasHausdorffTotallyBoundedImage F) :
    TotallyBounded
      ((fun t ↦ NormedSpace.radstromSupport (convMultifunction F t)) '' Set.Icc (0 : ℝ) 1) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨S, -, hS_Icc, hS_cov⟩ := htb ε hε
  let f : ℝ → BoundedContinuousFunction (Metric.closedBall (0 : StrongDual ℝ E) 1) ℝ :=
    fun t ↦ NormedSpace.radstromSupport (convMultifunction F t)
  refine ⟨f '' (S : Set ℝ), (S.finite_toSet.image f), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨s, hsS, hts⟩ := hS_cov t ht
  refine Set.mem_iUnion₂.2 ⟨f s, ⟨s, hsS, rfl⟩, Metric.mem_ball.2 ?_⟩
  have hdist : dist (f t) (f s) =
      Metric.hausdorffDist (convexHull ℝ (F t)) (convexHull ℝ (F s)) := by
    dsimp [f]
    rw [convMultifunction_apply, convMultifunction_apply,
      NormedSpace.radstromSupport_convexHull (hne.nonempty ht) (hbdd.isBounded_at ht),
      NormedSpace.radstromSupport_convexHull (hne.nonempty (hS_Icc s hsS))
        (hbdd.isBounded_at (hS_Icc s hsS))]
    exact NormedSpace.dist_radstromSupport_eq_hausdorffDist_convexHull (hne.nonempty ht)
      (hne.nonempty (hS_Icc s hsS)) (hbdd.isBounded_at ht) (hbdd.isBounded_at (hS_Icc s hsS))
  have hle : Metric.hausdorffDist (convexHull ℝ (F t)) (convexHull ℝ (F s)) ≤
      Metric.hausdorffDist (F t) (F s) :=
    Metric.hausdorffDist_convexHull_le (hne.nonempty ht) (hne.nonempty (hS_Icc s hsS))
      (hbdd.isBounded_at ht) (hbdd.isBounded_at (hS_Icc s hsS))
  exact hdist.trans_lt (hle.trans_lt hts)

/-- **Hausdorff-totally-bounded convexity (`totally bounded F`)**: in a real normed space with
nontrivial Pisier infratype, if `F` is nonempty-valued, bounded, and has Hausdorff-totally-bounded
image on `[0, 1]`, then for any `A₁, A₂ ∈ multiLimitSet F` and `a, b ≥ 0` with `a + b = 1`, the
closure `closure (a • A₁ + b • A₂)` belongs to `multiLimitSet F`. -/
theorem closure_convexCombination_mem_multiLimitSet_of_hasHausdorffTotallyBoundedImage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinfra : PaperLib.Infratype.HasNontrivialInfratype E)
    {F : ℝ → Set E} (hne : IsNonemptyValued F) (hbdd : IsBoundedMultifunction F)
    (htb : HasHausdorffTotallyBoundedImage F)
    {A₁ A₂ : Set E} (hA₁ : A₁ ∈ multiLimitSet F) (hA₂ : A₂ ∈ multiLimitSet F)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    closure (a • A₁ + b • A₂) ∈ multiLimitSet F := by
  have heq_conv : multiLimitSet F = multiLimitSet (convMultifunction F) :=
    multiLimitSet_convMultifunction_eq_of_hasNontrivialInfratype hinfra hne hbdd
  have hA₁_conv_mem : A₁ ∈ multiLimitSet (convMultifunction F) := heq_conv ▸ hA₁
  have hA₂_conv_mem : A₂ ∈ multiLimitSet (convMultifunction F) := heq_conv ▸ hA₂
  obtain ⟨hA₁_cl, hA₁_ne, hA₁_bdd, P₁, hmesh₁, hD₁⟩ :=
    (mem_multiLimitSet_iff_hausdorffDist hne.conv hbdd.conv).1 hA₁_conv_mem
  obtain ⟨hA₂_cl, hA₂_ne, hA₂_bdd, P₂, hmesh₂, hD₂⟩ :=
    (mem_multiLimitSet_iff_hausdorffDist hne.conv hbdd.conv).1 hA₂_conv_mem
  have hA₁_conv : Convex ℝ A₁ :=
    convex_of_mem_multiLimitSet_of_isConvexValued (isConvexValued_convMultifunction F)
      hA₁_conv_mem
  have hA₂_conv : Convex ℝ A₂ :=
    convex_of_mem_multiLimitSet_of_isConvexValued (isConvexValued_convMultifunction F)
      hA₂_conv_mem
  let f : ℝ → BoundedContinuousFunction (Metric.closedBall (0 : StrongDual ℝ E) 1) ℝ :=
    fun t ↦ NormedSpace.radstromSupport (convMultifunction F t)
  have hf_tb : TotallyBounded (f '' Set.Icc (0 : ℝ) 1) :=
    totallyBounded_radstromSupport_conv hne hbdd htb
  have hrad₁ : NormedSpace.radstromSupport A₁ ∈ RiemannSum.limitSet f :=
    RiemannSum.mem_limitSet_iff.2 ⟨P₁, hmesh₁,
      tendsto_radstromSupport_of_tendsto_multiSum hne.conv hbdd.conv
        (isConvexValued_convMultifunction F) hA₁_cl hA₁_ne hA₁_bdd hD₁⟩
  have hrad₂ : NormedSpace.radstromSupport A₂ ∈ RiemannSum.limitSet f :=
    RiemannSum.mem_limitSet_iff.2 ⟨P₂, hmesh₂,
      tendsto_radstromSupport_of_tendsto_multiSum hne.conv hbdd.conv
        (isConvexValued_convMultifunction F) hA₂_cl hA₂_ne hA₂_bdd hD₂⟩
  have hrad_comb :
      a • NormedSpace.radstromSupport A₁ + b • NormedSpace.radstromSupport A₂ ∈
        RiemannSum.limitSet f :=
    convex_limitSet_of_totallyBounded hf_tb hrad₁ hrad₂ ha hb hab
  let C : Set E := a • A₁ + b • A₂
  let K : Set E := closure C
  have hC_ne : C.Nonempty := (hA₁_ne.smul_set).add (hA₂_ne.smul_set)
  have hC_bdd : Bornology.IsBounded C :=
    isBounded_add_sets (isBounded_smul_set hA₁_bdd a) (isBounded_smul_set hA₂_bdd b)
  have hC_conv : Convex ℝ C := (hA₁_conv.smul a).add (hA₂_conv.smul b)
  have hK_cl : IsClosed K := isClosed_closure
  have hK_ne : K.Nonempty := hC_ne.closure
  have hK_bdd : Bornology.IsBounded K := hC_bdd.closure
  have hK_conv : Convex ℝ K := hC_conv.closure
  have hrad_K : NormedSpace.radstromSupport K =
      a • NormedSpace.radstromSupport A₁ + b • NormedSpace.radstromSupport A₂ := by
    rw [NormedSpace.radstromSupport_closure hC_ne hC_bdd,
      radstromSupport_add_eq hA₁_ne.smul_set hA₂_ne.smul_set
        (isBounded_smul_set hA₁_bdd a) (isBounded_smul_set hA₂_bdd b),
      radstromSupport_smul_eq hA₁_ne hA₁_bdd ha,
      radstromSupport_smul_eq hA₂_ne hA₂_bdd hb]
  rw [← hrad_K] at hrad_comb
  obtain ⟨P, hP_mesh, hP_eval⟩ := RiemannSum.mem_limitSet_iff.1 hrad_comb
  have hP_dist :
      Tendsto (fun k ↦ Metric.hausdorffDist (multiSum (convMultifunction F) (P k)) K)
        atTop (𝓝 0) :=
    (tendsto_multiSum_iff_tendsto_radstromSupport_of_convex hne.conv hbdd.conv
      (isConvexValued_convMultifunction F) hK_conv hK_ne hK_bdd).2 hP_eval
  rw [heq_conv]
  exact (mem_multiLimitSet_iff_hausdorffDist hne.conv hbdd.conv).2
    ⟨hK_cl, hK_ne, hK_bdd, P, hP_mesh, hP_dist⟩

/-- Under the hypotheses of
`closure_convexCombination_mem_multiLimitSet_of_hasHausdorffTotallyBoundedImage`, if the Minkowski
combination `a • A₁ + b • A₂` is closed, then it belongs directly to `multiLimitSet F`. -/
theorem convexCombination_mem_multiLimitSet_of_hasHausdorffTotallyBoundedImage_of_isClosed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinfra : PaperLib.Infratype.HasNontrivialInfratype E)
    {F : ℝ → Set E} (hne : IsNonemptyValued F) (hbdd : IsBoundedMultifunction F)
    (htb : HasHausdorffTotallyBoundedImage F)
    {A₁ A₂ : Set E} (hA₁ : A₁ ∈ multiLimitSet F) (hA₂ : A₂ ∈ multiLimitSet F)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hclosed : IsClosed (a • A₁ + b • A₂)) :
    a • A₁ + b • A₂ ∈ multiLimitSet F := by
  rw [← hclosed.closure_eq]
  exact closure_convexCombination_mem_multiLimitSet_of_hasHausdorffTotallyBoundedImage
    hinfra hne hbdd htb hA₁ hA₂ ha hb hab

private lemma hasHausdorffTotallyBoundedImage_of_totallyBounded_iUnion
    {E : Type*} [NormedAddCommGroup E]
    {F : ℝ → Set E}
    (htb : TotallyBounded (⋃ t ∈ Set.Icc (0 : ℝ) 1, F t)) :
    HasHausdorffTotallyBoundedImage F := by
  classical
  rw [hasHausdorffTotallyBoundedImage_iff]
  intro ε hε
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨Nset, hN_fin, hN_cov⟩ := Metric.totallyBounded_iff.1 htb (ε / 3) hδ
  let N : Finset E := hN_fin.toFinset
  let sig : ℝ → Finset E := fun t ↦ N.filter fun y ↦ (F t ∩ Metric.ball y (ε / 3)).Nonempty
  let sigs : Finset (Finset E) :=
    N.powerset.filter fun U ↦ ∃ t ∈ Set.Icc (0 : ℝ) 1, sig t = U
  have hsig_mem : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → sig t ∈ sigs := by
    intro t ht
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), t, ht, rfl⟩
  let S : Finset ℝ :=
    sigs.attach.image fun U ↦ ((Finset.mem_filter.1 U.2).2).choose
  refine ⟨S, ?_, ?_, ?_⟩
  · have h0 : sig 0 ∈ sigs := hsig_mem ⟨le_rfl, zero_le_one⟩
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach sigs ⟨sig 0, h0⟩)⟩
  · intro s hs
    obtain ⟨U, -, rfl⟩ := Finset.mem_image.1 hs
    exact ((Finset.mem_filter.1 U.2).2).choose_spec.1
  · intro t ht
    have hU : sig t ∈ sigs := hsig_mem ht
    let s : ℝ := ((Finset.mem_filter.1 hU).2).choose
    have hs_spec : s ∈ Set.Icc (0 : ℝ) 1 ∧ sig s = sig t :=
      ((Finset.mem_filter.1 hU).2).choose_spec
    refine ⟨s, Finset.mem_image_of_mem _ (Finset.mem_attach sigs ⟨sig t, hU⟩), ?_⟩
    have hhalf : ∀ (u v : ℝ), u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 →
        sig u = sig v → ∀ x ∈ F u, ∃ z ∈ F v, dist x z ≤ 2 * (ε / 3) := by
      intro u v hu _ huv x hx
      have hx_cov : x ∈ ⋃ y ∈ Nset, Metric.ball y (ε / 3) :=
        hN_cov (Set.mem_iUnion₂.2 ⟨u, hu, hx⟩)
      obtain ⟨y, hy_Nset, hy_ball⟩ := Set.mem_iUnion₂.1 hx_cov
      have hy_N : y ∈ N := hN_fin.mem_toFinset.2 hy_Nset
      have hy_sig_u : y ∈ sig u :=
        Finset.mem_filter.2 ⟨hy_N, ⟨x, hx, hy_ball⟩⟩
      have hy_sig_v : y ∈ sig v := huv ▸ hy_sig_u
      obtain ⟨z, hz_Fv, hz_ball⟩ := (Finset.mem_filter.1 hy_sig_v).2
      refine ⟨z, hz_Fv, ?_⟩
      have d1 : dist x y < ε / 3 := Metric.mem_ball.1 hy_ball
      have d2 : dist y z < ε / 3 := Metric.mem_ball'.1 hz_ball
      exact le_trans (dist_triangle x y z) (by linarith)
    have hdist_le : Metric.hausdorffDist (F t) (F s) ≤ 2 * (ε / 3) :=
      Metric.hausdorffDist_le_of_mem_dist (by positivity)
        (hhalf t s ht hs_spec.1 hs_spec.2.symm) (hhalf s t hs_spec.1 ht hs_spec.2)
    exact hdist_le.trans_lt (by linarith)

/-- **Union-totally-bounded convexity (`totally bounded F`)**: in a real Banach space with
nontrivial Pisier infratype, if `F` is nonempty-valued, bounded, and `⋃ t ∈ [0, 1], F t` is
totally bounded in `E`, then `multiLimitSet F` is Minkowski-convex. -/
theorem isMinkowskiConvex_multiLimitSet_of_totallyBounded
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hinfra : PaperLib.Infratype.HasNontrivialInfratype E)
    {F : ℝ → Set E} (hne : IsNonemptyValued F) (hbdd : IsBoundedMultifunction F)
    (htb : TotallyBounded (⋃ t ∈ Set.Icc (0 : ℝ) 1, F t)) :
    IsMinkowskiConvex (multiLimitSet F) := by
  have hH_tb : HasHausdorffTotallyBoundedImage F :=
    hasHausdorffTotallyBoundedImage_of_totallyBounded_iUnion htb
  have hsum_tb : ∀ P : RiemannSum.TaggedPartition, TotallyBounded (multiSum F P) :=
    multiSum_totallyBounded fun t ht ↦
      htb.subset (Set.subset_iUnion₂_of_subset t ht fun _ hx ↦ hx)
  have hmem_cpt : ∀ {A : Set E}, A ∈ multiLimitSet F → IsCompact A := by
    intro A hA
    obtain ⟨hAcl, _, _, P, -, hED⟩ := mem_multiLimitSet_iff.1 hA
    have hAtb : TotallyBounded A :=
      totallyBounded_of_tendsto_hausdorffEDist (fun k ↦ hsum_tb (P k)) hED
    exact isCompact_iff_totallyBounded_isComplete.2 ⟨hAtb, hAcl.isComplete⟩
  intro A₁ hA₁ A₂ hA₂ a b ha hb hab
  have hclosed : IsClosed (a • A₁ + b • A₂) :=
    (((hmem_cpt hA₁).smul a).add ((hmem_cpt hA₂).smul b)).isClosed
  exact convexCombination_mem_multiLimitSet_of_hasHausdorffTotallyBoundedImage_of_isClosed
    hinfra hne hbdd hH_tb hA₁ hA₂ ha hb hab hclosed

end TotallyBoundedMultifunction

section FiniteDimensionalMulticonv

/-- Every finite-dimensional real normed space belongs to the multiconvex class (`MULTICONV`). -/
theorem inMulticonvClass_of_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    InMulticonvClass E := by
  intro F hne hbdd
  obtain ⟨M, hM⟩ := isBoundedMultifunction_iff.1 hbdd
  have hU_sub : (⋃ t ∈ Set.Icc (0 : ℝ) 1, F t) ⊆ Metric.closedBall (0 : E) M := by
    rintro x hx
    obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.1 hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hM t ht x hxt
  have hU_tb : TotallyBounded (⋃ t ∈ Set.Icc (0 : ℝ) 1, F t) :=
    (isCompact_closedBall (0 : E) M).totallyBounded.subset hU_sub
  exact isMinkowskiConvex_multiLimitSet_of_totallyBounded
    finiteDimensional_hasNontrivialInfratype hne hbdd hU_tb

end FiniteDimensionalMulticonv

end Papers.arxiv_2308_03178

end
