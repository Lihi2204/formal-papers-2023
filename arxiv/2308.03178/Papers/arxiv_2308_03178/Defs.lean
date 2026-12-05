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

public import PaperLib.Analysis.Infratype.RiemannSumLimit
public import PaperLib.Geometry.Convex.BoundedConvexSupport
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Multifunction Riemann Integral Sums, Limit Sets, and Section 1 Lemmas

This module formalizes the foundational definitions and Section 1 lemmas of Slobodianiuk
(`arXiv:2308.03178`) on Riemann integral sums of bounded multifunctions `F : [0, 1] → 2^E \ {∅}`:

- `Papers.arxiv_2308_03178.IsNonemptyValued`,
  `Papers.arxiv_2308_03178.IsBoundedMultifunction`,
  `Papers.arxiv_2308_03178.multiNormBound`,
  `Papers.arxiv_2308_03178.IsCompactValued`,
  `Papers.arxiv_2308_03178.IsConvexValued`,
  `Papers.arxiv_2308_03178.convMultifunction`.
- `Papers.arxiv_2308_03178.multiSum`, `Papers.arxiv_2308_03178.convexHull_multiSum`,
  `Papers.arxiv_2308_03178.multiLimitSet`, `Papers.arxiv_2308_03178.multiLimitSet_singleton`,
  `Papers.arxiv_2308_03178.hausdorffDist_closure_zero`,
  `Papers.arxiv_2308_03178.eq_of_tendsto_hausdorffEDist`.
- Section 1 Hausdorff limit lemmas (`convex_of_tendsto_hausdorffEDist`,
  `convex_of_tendsto_hausdorffDist`, `hausdorffDist_convexHull_le_nonempty`,
  `tendsto_convexHull_of_convex`, `totallyBounded_of_tendsto_hausdorffEDist`,
  `isCompact_of_mem_multiLimitSet_of_isCompactValued`) and linear-isometry invariance.
-/

public section

noncomputable section

open Filter Finset PaperLib
open scoped BigOperators Pointwise Topology ENNReal

namespace Papers.arxiv_2308_03178

section BasicDefs

/-- A multifunction `F : ℝ → Set E` has nonempty values on `[0, 1]`. -/
def IsNonemptyValued {E : Type*} (F : ℝ → Set E) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, (F t).Nonempty

/-- Definitional expansion of `IsNonemptyValued`. -/
theorem isNonemptyValued_def {E : Type*} (F : ℝ → Set E) :
    IsNonemptyValued F = ∀ t ∈ Set.Icc (0 : ℝ) 1, (F t).Nonempty := by
  rw [IsNonemptyValued]

/-- Characterization of `IsNonemptyValued`. -/
@[simp]
theorem isNonemptyValued_iff {E : Type*} {F : ℝ → Set E} :
    IsNonemptyValued F ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, (F t).Nonempty := by
  rw [isNonemptyValued_def]

/-- Extract nonemptiness of `F t` for `t ∈ [0, 1]`. -/
theorem IsNonemptyValued.nonempty {E : Type*} {F : ℝ → Set E} (hF : IsNonemptyValued F)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : (F t).Nonempty :=
  hF t ht

/-- Singleton-valued multifunctions are nonempty-valued. -/
theorem isNonemptyValued_singleton {E : Type*} (f : ℝ → E) :
    IsNonemptyValued (fun t ↦ ({f t} : Set E)) :=
  fun _ _ ↦ Set.singleton_nonempty _

/-- Pushing a nonempty-valued multifunction forward along any map preserves nonemptiness. -/
theorem IsNonemptyValued.image {E Z : Type*} {F : ℝ → Set E}
    (hne : IsNonemptyValued F) (T : E → Z) :
    IsNonemptyValued (fun t ↦ T '' F t) :=
  fun t ht ↦ (hne t ht).image T

section NormedBasic

variable {E : Type*} [NormedAddCommGroup E]

/-- A multifunction `F : ℝ → Set E` is bounded on `[0, 1]` if there is a uniform norm bound
on `⋃ t ∈ [0, 1], F t`. -/
def IsBoundedMultifunction (F : ℝ → Set E) : Prop :=
  ∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ F t, ‖x‖ ≤ M

/-- Definitional expansion of `IsBoundedMultifunction`. -/
theorem isBoundedMultifunction_def (F : ℝ → Set E) :
    IsBoundedMultifunction F =
      ∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ F t, ‖x‖ ≤ M := by
  rw [IsBoundedMultifunction]

/-- Characterization of `IsBoundedMultifunction`. -/
theorem isBoundedMultifunction_iff {F : ℝ → Set E} :
    IsBoundedMultifunction F ↔
      ∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ F t, ‖x‖ ≤ M := by
  rw [isBoundedMultifunction_def]

/-- Each value `F t` (`t ∈ [0, 1]`) of a bounded multifunction is bounded. -/
theorem IsBoundedMultifunction.isBounded_at {F : ℝ → Set E} (hF : IsBoundedMultifunction F)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : Bornology.IsBounded (F t) := by
  obtain ⟨M, hM⟩ := hF
  exact isBounded_iff_forall_norm_le.2 ⟨M, fun x hx ↦ hM t ht x hx⟩

/-- A singleton-valued multifunction from a bounded function is bounded. -/
theorem isBoundedMultifunction_singleton {f : ℝ → E} {M : ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) :
    IsBoundedMultifunction (fun t ↦ ({f t} : Set E)) :=
  ⟨M, fun t ht x hx ↦ by subst hx; exact hf t ht⟩

/-- The uniform norm bound `M(F) = sup { ‖a‖ : t ∈ [0, 1], a ∈ F t }` of a multifunction `F`. -/
def multiNormBound (F : ℝ → Set E) : ℝ :=
  sSup (⋃ t ∈ Set.Icc (0 : ℝ) 1, (fun x : E ↦ ‖x‖) '' F t)

/-- Definitional expansion of `multiNormBound`. -/
theorem multiNormBound_def (F : ℝ → Set E) :
    multiNormBound F = sSup (⋃ t ∈ Set.Icc (0 : ℝ) 1, (fun x : E ↦ ‖x‖) '' F t) := by
  rw [multiNormBound]

private lemma norm_set_nonempty {F : ℝ → Set E} (hne : IsNonemptyValued F) :
    (⋃ t ∈ Set.Icc (0 : ℝ) 1, (fun x : E ↦ ‖x‖) '' F t).Nonempty := by
  obtain ⟨x, hx⟩ := hne 0 ⟨le_rfl, zero_le_one⟩
  exact ⟨‖x‖, Set.mem_iUnion₂.2 ⟨0, ⟨le_rfl, zero_le_one⟩, x, hx, rfl⟩⟩

private lemma norm_set_bddAbove {F : ℝ → Set E} (hbdd : IsBoundedMultifunction F) :
    BddAbove (⋃ t ∈ Set.Icc (0 : ℝ) 1, (fun x : E ↦ ‖x‖) '' F t) := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨M, ?_⟩
  rintro _ hmem
  obtain ⟨t, ht, x, hx, rfl⟩ := Set.mem_iUnion₂.1 hmem
  exact hM t ht x hx

/-- For a nonempty-valued bounded multifunction `F`, `0 ≤ multiNormBound F`. -/
theorem multiNormBound_nonneg {F : ℝ → Set E} (hne : IsNonemptyValued F)
    (hbdd : IsBoundedMultifunction F) : 0 ≤ multiNormBound F := by
  rw [multiNormBound_def]
  obtain ⟨x, hx⟩ := hne 0 ⟨le_rfl, zero_le_one⟩
  exact (norm_nonneg x).trans (le_csSup (norm_set_bddAbove hbdd)
    (Set.mem_iUnion₂.2 ⟨0, ⟨le_rfl, zero_le_one⟩, x, hx, rfl⟩))

/-- Every element `x ∈ F t` (`t ∈ [0, 1]`) satisfies `‖x‖ ≤ multiNormBound F`. -/
theorem norm_le_multiNormBound {F : ℝ → Set E} (hbdd : IsBoundedMultifunction F)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {x : E} (hx : x ∈ F t) :
    ‖x‖ ≤ multiNormBound F := by
  rw [multiNormBound_def]
  exact le_csSup (norm_set_bddAbove hbdd) (Set.mem_iUnion₂.2 ⟨t, ht, x, hx, rfl⟩)

/-- Upper bound criterion for `multiNormBound F`. -/
theorem multiNormBound_le {F : ℝ → Set E} (hne : IsNonemptyValued F) {M : ℝ}
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ F t, ‖x‖ ≤ M) :
    multiNormBound F ≤ M := by
  rw [multiNormBound_def]
  refine csSup_le (norm_set_nonempty hne) fun _ hmem ↦ ?_
  obtain ⟨t, ht, x, hx, rfl⟩ := Set.mem_iUnion₂.1 hmem
  exact hM t ht x hx

/-- A multifunction `F : ℝ → Set E` is compact-valued on `[0, 1]`. -/
def IsCompactValued (F : ℝ → Set E) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, IsCompact (F t)

/-- Definitional expansion of `IsCompactValued`. -/
theorem isCompactValued_def (F : ℝ → Set E) :
    IsCompactValued F = ∀ t ∈ Set.Icc (0 : ℝ) 1, IsCompact (F t) := by
  rw [IsCompactValued]

/-- Characterization of `IsCompactValued`. -/
@[simp]
theorem isCompactValued_iff {F : ℝ → Set E} :
    IsCompactValued F ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, IsCompact (F t) := by
  rw [isCompactValued_def]

end NormedBasic

section ConvexBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A multifunction `F : ℝ → Set E` is convex-valued on `[0, 1]`. -/
def IsConvexValued (F : ℝ → Set E) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, Convex ℝ (F t)

/-- Definitional expansion of `IsConvexValued`. -/
theorem isConvexValued_def (F : ℝ → Set E) :
    IsConvexValued F = ∀ t ∈ Set.Icc (0 : ℝ) 1, Convex ℝ (F t) := by
  rw [IsConvexValued]

/-- Characterization of `IsConvexValued`. -/
@[simp]
theorem isConvexValued_iff {F : ℝ → Set E} :
    IsConvexValued F ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, Convex ℝ (F t) := by
  rw [isConvexValued_def]

/-- The pointwise convex hull multifunction `(convMultifunction F) t = convexHull ℝ (F t)`. -/
def convMultifunction (F : ℝ → Set E) (t : ℝ) : Set E :=
  convexHull ℝ (F t)

/-- Definitional expansion of `convMultifunction`. -/
theorem convMultifunction_def (F : ℝ → Set E) (t : ℝ) :
    convMultifunction F t = convexHull ℝ (F t) := by
  rw [convMultifunction]

/-- Evaluation of `convMultifunction F` at `t`. -/
@[simp]
theorem convMultifunction_apply (F : ℝ → Set E) (t : ℝ) :
    convMultifunction F t = convexHull ℝ (F t) := by
  rw [convMultifunction_def]

/-- `convMultifunction F` is convex-valued. -/
theorem isConvexValued_convMultifunction (F : ℝ → Set E) :
    IsConvexValued (convMultifunction F) := by
  rw [isConvexValued_iff]
  exact fun t _ ↦ convex_convexHull ℝ (F t)

/-- `convMultifunction F` preserves nonemptiness on `[0, 1]`. -/
theorem IsNonemptyValued.conv {F : ℝ → Set E} (hne : IsNonemptyValued F) :
    IsNonemptyValued (convMultifunction F) :=
  fun t ht ↦ (hne t ht).convexHull

/-- `convMultifunction F` preserves boundedness with the same bound. -/
theorem IsBoundedMultifunction.conv {F : ℝ → Set E} (hbdd : IsBoundedMultifunction F) :
    IsBoundedMultifunction (convMultifunction F) := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨M, fun t ht x hx ↦ ?_⟩
  have hsub : F t ⊆ Metric.closedBall (0 : E) M := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hM t ht y hy
  have hmem : x ∈ Metric.closedBall (0 : E) M :=
    convexHull_min hsub (convex_closedBall 0 M) hx
  rwa [Metric.mem_closedBall, dist_zero_right] at hmem

/-- `convMultifunction F` has the same uniform norm bound as `F`. -/
theorem multiNormBound_conv {F : ℝ → Set E} (hne : IsNonemptyValued F)
    (hbdd : IsBoundedMultifunction F) :
    multiNormBound (convMultifunction F) = multiNormBound F := by
  refine le_antisymm ?_ ?_
  · refine multiNormBound_le hne.conv fun t ht x hx ↦ ?_
    have hsub : F t ⊆ Metric.closedBall (0 : E) (multiNormBound F) := fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_le_multiNormBound hbdd ht hy
    have hmem : x ∈ Metric.closedBall (0 : E) (multiNormBound F) :=
      convexHull_min hsub (convex_closedBall 0 _) hx
    rwa [Metric.mem_closedBall, dist_zero_right] at hmem
  · refine multiNormBound_le hne fun t ht x hx ↦ ?_
    exact norm_le_multiNormBound hbdd.conv ht (subset_convexHull ℝ (F t) hx)

/-- Pushing a bounded multifunction forward along a bounded linear map preserves boundedness. -/
theorem IsBoundedMultifunction.clm {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : ℝ → Set E} (hbdd : IsBoundedMultifunction F) (T : E →L[ℝ] Z) :
    IsBoundedMultifunction (fun t ↦ T '' F t) := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨‖T‖ * max M 0, fun t ht z hz ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := hz
  calc ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
    _ ≤ ‖T‖ * max M 0 := mul_le_mul_of_nonneg_left ((hM t ht x hx).trans (le_max_left _ _))
        (norm_nonneg T)

/-- Pushing a compact-valued multifunction forward along a continuous linear map preserves
compact-valuedness. -/
theorem IsCompactValued.clm {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : ℝ → Set E} (hcpt : IsCompactValued F) (T : E →L[ℝ] Z) :
    IsCompactValued (fun t ↦ T '' F t) :=
  fun t ht ↦ (hcpt t ht).image T.continuous

/-- Pushing a multifunction forward along a linear isometry preserves `multiNormBound`. -/
theorem multiNormBound_image_linearIsometry {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : ℝ → Set E} (T : E →ₗᵢ[ℝ] Z) :
    multiNormBound (fun t ↦ T '' F t) = multiNormBound F := by
  rw [multiNormBound_def, multiNormBound_def]
  congr 1
  ext r
  simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
  constructor
  · rintro ⟨t, ht, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨t, ht, x, hx, (T.norm_map x).symm⟩
  · rintro ⟨t, ht, x, hx, rfl⟩
    exact ⟨t, ht, T x, ⟨x, hx, rfl⟩, T.norm_map x⟩

/-- `convMultifunction` commutes with linear maps. -/
theorem convMultifunction_image_linearMap {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : E →ₗ[ℝ] Z) (F : ℝ → Set E) (t : ℝ) :
    T '' convMultifunction F t = convMultifunction (fun s ↦ T '' F s) t := by
  rw [convMultifunction_apply, convMultifunction_apply]
  exact T.image_convexHull (F t)

end ConvexBasic

end BasicDefs

section MultiSumAndLimitSet

section MultiSumOps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Riemann integral sum of a multifunction `F : ℝ → Set E` on a tagged partition `P` of
`[0, 1]`, defined via Minkowski addition and scaling of sets. -/
def multiSum (F : ℝ → Set E) (P : RiemannSum.TaggedPartition) : Set E :=
  ∑ i : Fin P.size, (P.pts i.succ - P.pts i.castSucc) • F (P.tag i)

/-- Definitional expansion of `multiSum`. -/
theorem multiSum_def (F : ℝ → Set E) (P : RiemannSum.TaggedPartition) :
    multiSum F P = ∑ i : Fin P.size, (P.pts i.succ - P.pts i.castSucc) • F (P.tag i) := by
  rw [multiSum]

/-- Membership characterization for `multiSum F P`. -/
theorem mem_multiSum_iff {F : ℝ → Set E} {P : RiemannSum.TaggedPartition} {x : E} :
    x ∈ multiSum F P ↔ ∃ y : Fin P.size → E, (∀ i, y i ∈ F (P.tag i)) ∧
      x = ∑ i : Fin P.size, (P.pts i.succ - P.pts i.castSucc) • y i := by
  rw [multiSum_def, Set.mem_fintype_sum]
  constructor
  · rintro ⟨g, hg, rfl⟩
    have hex : ∀ i : Fin P.size, ∃ y ∈ F (P.tag i),
        (P.pts i.succ - P.pts i.castSucc) • y = g i := fun i ↦ by
      simpa [Set.mem_smul_set] using hg i
    choose y hy_mem hy_eq using hex
    exact ⟨y, hy_mem, Finset.sum_congr rfl fun i _ ↦ (hy_eq i).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun i ↦ (P.pts i.succ - P.pts i.castSucc) • y i,
      fun i ↦ Set.smul_mem_smul_set (hy i), rfl⟩

/-- `multiSum F P` is nonempty whenever `F` is nonempty-valued on `[0, 1]`. -/
theorem multiSum_nonempty {F : ℝ → Set E} (hne : IsNonemptyValued F)
    (P : RiemannSum.TaggedPartition) : (multiSum F P).Nonempty := by
  choose y hy using fun i : Fin P.size ↦ hne (P.tag i) (P.tag_mem_Icc i)
  exact ⟨_, mem_multiSum_iff.2 ⟨y, hy, rfl⟩⟩

/-- Every element of `multiSum F P` has norm at most `multiNormBound F`. -/
theorem norm_le_multiNormBound_of_mem_multiSum {F : ℝ → Set E}
    (hbdd : IsBoundedMultifunction F) {P : RiemannSum.TaggedPartition}
    {x : E} (hx : x ∈ multiSum F P) :
    ‖x‖ ≤ multiNormBound F := by
  obtain ⟨y, hy, rfl⟩ := mem_multiSum_iff.1 hx
  calc ‖∑ i : Fin P.size, (P.pts i.succ - P.pts i.castSucc) • y i‖
      ≤ ∑ i : Fin P.size, ‖(P.pts i.succ - P.pts i.castSucc) • y i‖ := norm_sum_le _ _
    _ = ∑ i : Fin P.size, (P.pts i.succ - P.pts i.castSucc) * ‖y i‖ :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (P.sub_pos i).le]
    _ ≤ ∑ i : Fin P.size, (P.pts i.succ - P.pts i.castSucc) * multiNormBound F :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (norm_le_multiNormBound hbdd (P.tag_mem_Icc i) (hy i)) (P.sub_pos i).le
    _ = (∑ i : Fin P.size, (P.pts i.succ - P.pts i.castSucc)) * multiNormBound F :=
        (Finset.sum_mul _ _ _).symm
    _ = multiNormBound F := by rw [P.sum_sub_eq_one, one_mul]

/-- `multiSum F P` is bounded whenever `F` is bounded on `[0, 1]`. -/
theorem multiSum_isBounded {F : ℝ → Set E} (hbdd : IsBoundedMultifunction F)
    (P : RiemannSum.TaggedPartition) : Bornology.IsBounded (multiSum F P) :=
  isBounded_iff_forall_norm_le.2 ⟨multiNormBound F,
    fun _ hx ↦ norm_le_multiNormBound_of_mem_multiSum hbdd hx⟩

/-- `multiSum F P` is convex whenever `F` is convex-valued on `[0, 1]`. -/
theorem multiSum_convex {F : ℝ → Set E} (hconv : IsConvexValued F)
    (P : RiemannSum.TaggedPartition) : Convex ℝ (multiSum F P) := by
  classical
  rw [multiSum_def]
  have hsum : ∀ (s : Finset (Fin P.size)),
      Convex ℝ (∑ i ∈ s, (P.pts i.succ - P.pts i.castSucc) • F (P.tag i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact convex_singleton (0 : E)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact ((hconv (P.tag a) (P.tag_mem_Icc a)).smul _).add ih
  exact hsum Finset.univ

/-- `multiSum F P` is compact whenever `F` is compact-valued on `[0, 1]`. -/
theorem multiSum_isCompact {F : ℝ → Set E} (hcpt : IsCompactValued F)
    (P : RiemannSum.TaggedPartition) : IsCompact (multiSum F P) := by
  classical
  rw [multiSum_def]
  have hsum : ∀ (s : Finset (Fin P.size)),
      IsCompact (∑ i ∈ s, (P.pts i.succ - P.pts i.castSucc) • F (P.tag i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact isCompact_singleton
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact ((hcpt (P.tag a) (P.tag_mem_Icc a)).smul _).add ih
  exact hsum Finset.univ

private lemma totallyBounded_smul_set {c : ℝ} {A : Set E} (hA : TotallyBounded A) :
    TotallyBounded (c • A) := by
  rw [Metric.totallyBounded_iff] at hA ⊢
  intro ε hε
  by_cases hc : c = 0
  · refine ⟨({(0 : E)} : Set E), Set.finite_singleton (0 : E), ?_⟩
    rintro _ ⟨a, _, rfl⟩
    simp [hc, hε]
  · have hc_pos : 0 < |c| := abs_pos.2 hc
    obtain ⟨T, hT_fin, hT_cov⟩ := hA (ε / |c|) (div_pos hε hc_pos)
    refine ⟨c • T, hT_fin.image _, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨y, hyT, hyball⟩ := Set.mem_iUnion₂.1 (hT_cov ha)
    refine Set.mem_iUnion₂.2 ⟨c • y, ⟨y, hyT, rfl⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
    rw [Metric.mem_ball, dist_eq_norm] at hyball
    calc |c| * ‖a - y‖ < |c| * (ε / |c|) := mul_lt_mul_of_pos_left hyball hc_pos
      _ = ε := mul_div_cancel₀ ε hc_pos.ne'

private lemma totallyBounded_add_sets {F : Type*} [NormedAddCommGroup F] {A B : Set F}
    (hA : TotallyBounded A) (hB : TotallyBounded B) : TotallyBounded (A + B) := by
  rw [Metric.totallyBounded_iff] at hA hB ⊢
  intro ε hε
  obtain ⟨TA, hTA_fin, hTA_cov⟩ := hA (ε / 2) (half_pos hε)
  obtain ⟨TB, hTB_fin, hTB_cov⟩ := hB (ε / 2) (half_pos hε)
  refine ⟨TA + TB, (hTA_fin.image2 (· + ·) hTB_fin), ?_⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  obtain ⟨ya, hya, hyaball⟩ := Set.mem_iUnion₂.1 (hTA_cov ha)
  obtain ⟨yb, hyb, hybball⟩ := Set.mem_iUnion₂.1 (hTB_cov hb)
  refine Set.mem_iUnion₂.2 ⟨ya + yb, Set.add_mem_add hya hyb, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_add_comm]
  rw [Metric.mem_ball, dist_eq_norm] at hyaball hybball
  exact (norm_add_le _ _).trans_lt ((add_lt_add hyaball hybball).trans_eq (add_halves ε))

/-- `multiSum F P` is totally bounded whenever every `F t` (`t ∈ [0, 1]`) is totally bounded. -/
theorem multiSum_totallyBounded {F : ℝ → Set E}
    (htb : ∀ t ∈ Set.Icc (0 : ℝ) 1, TotallyBounded (F t))
    (P : RiemannSum.TaggedPartition) : TotallyBounded (multiSum F P) := by
  classical
  rw [multiSum_def]
  have hsum : ∀ (s : Finset (Fin P.size)),
      TotallyBounded (∑ i ∈ s, (P.pts i.succ - P.pts i.castSucc) • F (P.tag i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact Set.subsingleton_singleton.totallyBounded
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact totallyBounded_add_sets
        (totallyBounded_smul_set (htb (P.tag a) (P.tag_mem_Icc a))) ih
  exact hsum Finset.univ

/-- **Minkowski-hull commutation (Section 1 remark)**: `convexHull ℝ (multiSum F P)` equals
`multiSum (convMultifunction F) P`. -/
theorem convexHull_multiSum (F : ℝ → Set E) (P : RiemannSum.TaggedPartition) :
    convexHull ℝ (multiSum F P) = multiSum (convMultifunction F) P := by
  rw [multiSum_def, multiSum_def, convexHull_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [convexHull_smul, convMultifunction_apply]

/-- For a singleton-valued multifunction, `multiSum` reduces to `{RiemannSum.eval f P}`. -/
@[simp]
theorem multiSum_singleton (f : ℝ → E) (P : RiemannSum.TaggedPartition) :
    multiSum (fun t ↦ ({f t} : Set E)) P = {RiemannSum.eval f P} := by
  rw [multiSum_def, RiemannSum.eval_def]
  have hsmul : ∀ i : Fin P.size,
      (P.pts i.succ - P.pts i.castSucc) • ({f (P.tag i)} : Set E) =
        {(P.pts i.succ - P.pts i.castSucc) • f (P.tag i)} := fun i ↦ by
    ext x; simp
  simp_rw [hsmul, Set.finsetSum_singleton]

/-- Linear maps commute with `multiSum`. -/
theorem image_multiSum_linearMap {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : E →ₗ[ℝ] Z) (F : ℝ → Set E) (P : RiemannSum.TaggedPartition) :
    T '' multiSum F P = multiSum (fun t ↦ T '' F t) P := by
  ext z
  simp only [Set.mem_image, mem_multiSum_iff]
  constructor
  · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨fun i ↦ T (y i), fun i ↦ ⟨y i, hy i, rfl⟩, ?_⟩
    simp [map_sum, map_smul]
  · rintro ⟨w, hw, rfl⟩
    choose y hy_mem hy_eq using hw
    refine ⟨∑ i : Fin P.size, (P.pts i.succ - P.pts i.castSucc) • y i, ⟨y, hy_mem, rfl⟩, ?_⟩
    simp [map_sum, map_smul, hy_eq]

/-- The set `I(F)` of closed nonempty bounded subsets of `E` attainable as Hausdorff limits
of Riemann integral sums of `F` along partition sequences with vanishing mesh. -/
def multiLimitSet (F : ℝ → Set E) : Set (Set E) :=
  {A : Set E | IsClosed A ∧ A.Nonempty ∧ Bornology.IsBounded A ∧
    ∃ P : ℕ → RiemannSum.TaggedPartition,
      Tendsto (fun k ↦ (P k).mesh) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ Metric.hausdorffEDist (multiSum F (P k)) A) atTop (𝓝 0)}

/-- Definitional expansion of `multiLimitSet`. -/
theorem multiLimitSet_def (F : ℝ → Set E) :
    multiLimitSet F =
      {A : Set E | IsClosed A ∧ A.Nonempty ∧ Bornology.IsBounded A ∧
        ∃ P : ℕ → RiemannSum.TaggedPartition,
          Tendsto (fun k ↦ (P k).mesh) atTop (𝓝 0) ∧
          Tendsto (fun k ↦ Metric.hausdorffEDist (multiSum F (P k)) A) atTop (𝓝 0)} := by
  rw [multiLimitSet]

/-- Membership characterization for `multiLimitSet F`. -/
theorem mem_multiLimitSet_iff {F : ℝ → Set E} {A : Set E} :
    A ∈ multiLimitSet F ↔
      IsClosed A ∧ A.Nonempty ∧ Bornology.IsBounded A ∧
      ∃ P : ℕ → RiemannSum.TaggedPartition,
        Tendsto (fun k ↦ (P k).mesh) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ Metric.hausdorffEDist (multiSum F (P k)) A) atTop (𝓝 0) := by
  rw [multiLimitSet_def]
  rfl

/-- Characterization of `A ∈ multiLimitSet F` using real Hausdorff distance `Metric.hausdorffDist`
when `F` is nonempty-valued and bounded. -/
theorem mem_multiLimitSet_iff_hausdorffDist {F : ℝ → Set E}
    (hne : IsNonemptyValued F) (hbdd : IsBoundedMultifunction F) {A : Set E} :
    A ∈ multiLimitSet F ↔
      IsClosed A ∧ A.Nonempty ∧ Bornology.IsBounded A ∧
      ∃ P : ℕ → RiemannSum.TaggedPartition,
        Tendsto (fun k ↦ (P k).mesh) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ Metric.hausdorffDist (multiSum F (P k)) A) atTop (𝓝 0) := by
  simp only [mem_multiLimitSet_iff]
  constructor
  · rintro ⟨hAcl, hAne, hAbdd, P, hmesh, hED⟩
    refine ⟨hAcl, hAne, hAbdd, P, hmesh, ?_⟩
    have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hED
    simpa [Metric.hausdorffDist, Function.comp_def, ENNReal.toReal_zero] using h0
  · rintro ⟨hAcl, hAne, hAbdd, P, hmesh, hD⟩
    refine ⟨hAcl, hAne, hAbdd, P, hmesh, ?_⟩
    have hfin : ∀ k, Metric.hausdorffEDist (multiSum F (P k)) A ≠ ⊤ := fun k ↦
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (multiSum_nonempty hne (P k)) hAne (multiSum_isBounded hbdd (P k)) hAbdd
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    by_cases hε_top : ε = ⊤
    · subst hε_top
      exact ⟨0, fun _ _ ↦ le_top⟩
    · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hD ε.toReal hε_pos
      refine ⟨N, fun k hk ↦ ?_⟩
      have hlt : Metric.hausdorffDist (multiSum F (P k)) A < ε.toReal := by
        simpa [Real.dist_eq, abs_of_nonneg Metric.hausdorffDist_nonneg] using hN k hk
      calc Metric.hausdorffEDist (multiSum F (P k)) A
          ≤ ENNReal.ofReal ε.toReal :=
            (ENNReal.le_ofReal_iff_toReal_le (hfin k) hε_pos.le).2 hlt.le
        _ = ε := ENNReal.ofReal_toReal hε_top

/-- `ε`-partition characterization of `multiLimitSet F`. -/
theorem mem_multiLimitSet_iff_forall_pos {F : ℝ → Set E}
    (hne : IsNonemptyValued F) (hbdd : IsBoundedMultifunction F)
    {A : Set E} (hAcl : IsClosed A) (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A) :
    A ∈ multiLimitSet F ↔
      ∀ ε > 0, ∃ P : RiemannSum.TaggedPartition,
        P.mesh < ε ∧ Metric.hausdorffDist (multiSum F P) A < ε := by
  rw [mem_multiLimitSet_iff_hausdorffDist hne hbdd]
  refine ⟨fun ⟨_, _, _, P, hmesh, hD⟩ ε hε ↦ ?_, fun hε_all ↦ ⟨hAcl, hAne, hAbdd, ?_⟩⟩
  · obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hmesh ε hε
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hD ε hε
    refine ⟨P (max N₁ N₂), ?_, ?_⟩
    · simpa [Real.dist_eq, abs_of_nonneg (P (max N₁ N₂)).mesh_pos.le] using
        hN₁ (max N₁ N₂) (le_max_left _ _)
    · simpa [Real.dist_eq, abs_of_nonneg Metric.hausdorffDist_nonneg] using
        hN₂ (max N₁ N₂) (le_max_right _ _)
  · choose P hP_mesh hP_dist using fun k : ℕ ↦
      hε_all (1 / ((k : ℝ) + 1)) (by positivity)
    refine ⟨P, Metric.tendsto_atTop.2 fun ε hε ↦ ?_, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun k hk ↦ ?_⟩
      have hdiv : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (P k).mesh_pos.le]
      exact (hP_mesh k).trans (hdiv.trans_lt hN)
    · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun k hk ↦ ?_⟩
      have hdiv : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
      exact (hP_dist k).trans (hdiv.trans_lt hN)

/-- **Section 1 Remark (norm bound on `I(F)`)**: every element `A ∈ multiLimitSet F` satisfies
`∀ a ∈ A, ‖a‖ ≤ multiNormBound F`. -/
theorem norm_le_multiNormBound_of_mem_multiLimitSet {F : ℝ → Set E}
    (hbdd : IsBoundedMultifunction F) {A : Set E} (hA : A ∈ multiLimitSet F)
    {a : E} (ha : a ∈ A) :
    ‖a‖ ≤ multiNormBound F := by
  obtain ⟨_, _, _, P, -, hED⟩ := mem_multiLimitSet_iff.1 hA
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (half_pos hε)
  obtain ⟨k, hk⟩ := ENNReal.tendsto_atTop_zero.1 hED (ENNReal.ofReal (ε / 2)) hε_pos
  have hlt : Metric.hausdorffEDist A (multiSum F (P k)) < ENNReal.ofReal ε := by
    rw [Metric.hausdorffEDist_comm]
    exact (hk k le_rfl).trans_lt (ENNReal.ofReal_lt_ofReal_iff hε |>.2 (by linarith))
  obtain ⟨x, hx, hax⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt ha hlt
  have hdist : dist a x < ε := by
    rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε] at hax
  calc ‖a‖ ≤ ‖x‖ + ‖a - x‖ := by
        calc ‖a‖ = ‖x + (a - x)‖ := by rw [add_sub_cancel]
          _ ≤ ‖x‖ + ‖a - x‖ := norm_add_le _ _
    _ = ‖x‖ + dist a x := by rw [dist_eq_norm]
    _ ≤ multiNormBound F + ε :=
        add_le_add (norm_le_multiNormBound_of_mem_multiSum hbdd hx) hdist.le

/-- **Section 1 Remark (Hausdorff norm bound)**: `d_H(A, {0}) ≤ M(F)` for `A ∈ multiLimitSet F`. -/
theorem hausdorffDist_zero_le_multiNormBound {F : ℝ → Set E} (hne : IsNonemptyValued F)
    (hbdd : IsBoundedMultifunction F) {A : Set E} (hA : A ∈ multiLimitSet F) :
    Metric.hausdorffDist A {0} ≤ multiNormBound F := by
  refine Metric.hausdorffDist_le_of_mem_dist (multiNormBound_nonneg hne hbdd) ?_ ?_
  · intro a ha
    refine ⟨0, Set.mem_singleton 0, ?_⟩
    rw [dist_zero_right]
    exact norm_le_multiNormBound_of_mem_multiLimitSet hbdd hA ha
  · rintro y hy
    rw [Set.mem_singleton_iff.1 hy]
    obtain ⟨a, ha⟩ := (mem_multiLimitSet_iff.1 hA).2.1
    refine ⟨a, ha, ?_⟩
    rw [dist_zero_left]
    exact norm_le_multiNormBound_of_mem_multiLimitSet hbdd hA ha

/-- **Section 1 Remark (closedness of `I(F)`)**: `multiLimitSet F` is sequentially closed under
Hausdorff distance among closed nonempty bounded subsets of `E`. -/
theorem mem_multiLimitSet_of_tendsto {F : ℝ → Set E}
    (hne : IsNonemptyValued F) (hbdd : IsBoundedMultifunction F)
    {A_seq : ℕ → Set E} (hA_mem : ∀ k, A_seq k ∈ multiLimitSet F)
    {A : Set E} (hAcl : IsClosed A) (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A)
    (htend : Tendsto (fun k ↦ Metric.hausdorffDist (A_seq k) A) atTop (𝓝 0)) :
    A ∈ multiLimitSet F := by
  rw [mem_multiLimitSet_iff_forall_pos hne hbdd hAcl hAne hAbdd]
  intro ε hε
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.1 htend (ε / 2) (half_pos hε)
  have hk_lt : Metric.hausdorffDist (A_seq k) A < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg Metric.hausdorffDist_nonneg] using hk k le_rfl
  obtain ⟨hAk_cl, hAk_ne, hAk_bdd, _⟩ := mem_multiLimitSet_iff.1 (hA_mem k)
  obtain ⟨P, hP_mesh, hP_dist⟩ :=
    (mem_multiLimitSet_iff_forall_pos hne hbdd hAk_cl hAk_ne hAk_bdd).1 (hA_mem k)
      (ε / 2) (half_pos hε)
  have hfin : Metric.hausdorffEDist (multiSum F P) (A_seq k) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (multiSum_nonempty hne P) hAk_ne (multiSum_isBounded hbdd P) hAk_bdd
  refine ⟨P, hP_mesh.trans (half_lt_self hε), ?_⟩
  calc Metric.hausdorffDist (multiSum F P) A
      ≤ Metric.hausdorffDist (multiSum F P) (A_seq k) + Metric.hausdorffDist (A_seq k) A :=
        Metric.hausdorffDist_triangle hfin
    _ < ε / 2 + ε / 2 := add_lt_add hP_dist hk_lt
    _ = ε := add_halves ε

/-- Singleton-valued multifunctions recover `RiemannSum.limitSet f` (Section 3 observation). -/
theorem multiLimitSet_singleton (f : ℝ → E) :
    multiLimitSet (fun t ↦ ({f t} : Set E)) =
      (fun x : E ↦ ({x} : Set E)) '' RiemannSum.limitSet f := by
  ext A
  simp only [Set.mem_image, mem_multiLimitSet_iff]
  constructor
  · rintro ⟨_, ⟨x₀, hx₀⟩, _, P, hmesh, hED⟩
    have hA_eq : A = {x₀} := by
      ext a
      refine ⟨fun ha ↦ ?_, fun ha ↦ ha ▸ hx₀⟩
      rw [Set.mem_singleton_iff]
      by_contra hne
      have hpos : 0 < dist a x₀ := dist_pos.2 hne
      have hε : (0 : ℝ≥0∞) < ENNReal.ofReal (dist a x₀ / 3) :=
        ENNReal.ofReal_pos.2 (by positivity)
      obtain ⟨k, hk⟩ := ENNReal.tendsto_atTop_zero.1 hED _ hε
      have hk' := hk k le_rfl
      have hlt : Metric.hausdorffEDist A {RiemannSum.eval f (P k)} <
          ENNReal.ofReal (dist a x₀ / 2) := by
        rw [Metric.hausdorffEDist_comm]
        rw [multiSum_singleton] at hk'
        exact hk'.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.2 (by linarith))
      obtain ⟨y₁, hy₁, h1⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt ha hlt
      obtain ⟨y₂, hy₂, h2⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hx₀ hlt
      rw [Set.mem_singleton_iff] at hy₁ hy₂
      subst hy₁ hy₂
      have hd1 : dist a (RiemannSum.eval f (P k)) < dist a x₀ / 2 := by
        rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h1
      have hd2 : dist x₀ (RiemannSum.eval f (P k)) < dist a x₀ / 2 := by
        rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h2
      have htri := dist_triangle_right a x₀ (RiemannSum.eval f (P k))
      linarith
    subst hA_eq
    refine ⟨x₀, RiemannSum.mem_limitSet_iff.2 ⟨P, hmesh, ?_⟩, rfl⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.1 hED (ENNReal.ofReal (ε / 2))
      (ENNReal.ofReal_pos.2 (half_pos hε))
    refine ⟨N, fun k hk ↦ ?_⟩
    have hk' := hN k hk
    rw [multiSum_singleton, Metric.hausdorffEDist_singleton, edist_dist] at hk'
    have hle : dist (RiemannSum.eval f (P k)) x₀ ≤ ε / 2 :=
      (ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).1 hk'
    linarith
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨P, hmesh, heval⟩ := RiemannSum.mem_limitSet_iff.1 hx
    refine ⟨isClosed_singleton, Set.singleton_nonempty x, Bornology.isBounded_singleton,
      P, hmesh, ?_⟩
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    by_cases hε_top : ε = ⊤
    · subst hε_top; exact ⟨0, fun _ _ ↦ le_top⟩
    · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 heval ε.toReal hε_pos
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [multiSum_singleton, Metric.hausdorffEDist_singleton, edist_dist]
      exact (ENNReal.ofReal_le_iff_le_toReal hε_top).2 (hN k hk).le

end MultiSumOps

section HausdorffLemmas

/-- **Section 1 Remark (closure ambiguity elimination)**: a set and its closure are at zero
Hausdorff distance. -/
theorem hausdorffDist_closure_zero {E : Type*} [NormedAddCommGroup E] (A : Set E) :
    Metric.hausdorffDist A (closure A) = 0 := by
  simp

/-- Closed limits of a sequence in Hausdorff edistance are unique (Section 1 Remark). -/
theorem eq_of_tendsto_hausdorffEDist {E : Type*} [NormedAddCommGroup E]
    {S : ℕ → Set E} {A B : Set E}
    (hAcl : IsClosed A) (hBcl : IsClosed B)
    (hA : Tendsto (fun k ↦ Metric.hausdorffEDist (S k) A) atTop (𝓝 0))
    (hB : Tendsto (fun k ↦ Metric.hausdorffEDist (S k) B) atTop (𝓝 0)) :
    A = B := by
  have hzero : Metric.hausdorffEDist A B = 0 := by
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.div_pos (by positivity) ENNReal.ofNat_ne_top
    obtain ⟨N₁, hN₁⟩ := ENNReal.tendsto_atTop_zero.1 hA _ hε2
    obtain ⟨N₂, hN₂⟩ := ENNReal.tendsto_atTop_zero.1 hB _ hε2
    calc Metric.hausdorffEDist A B
        ≤ Metric.hausdorffEDist A (S (max N₁ N₂)) +
            Metric.hausdorffEDist (S (max N₁ N₂)) B :=
          Metric.hausdorffEDist_triangle
      _ = Metric.hausdorffEDist (S (max N₁ N₂)) A +
            Metric.hausdorffEDist (S (max N₁ N₂)) B := by
          rw [Metric.hausdorffEDist_comm]
      _ ≤ (ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2 :=
          add_le_add (hN₁ _ (le_max_left _ _)) (hN₂ _ (le_max_right _ _))
      _ = (ε : ℝ≥0∞) := ENNReal.add_halves _
  exact (hAcl.hausdorffEDist_zero_iff hBcl).1 hzero

/-- **Lemma `convex limit` (Section 1)**: the Hausdorff edistance limit of a sequence of convex
sets is convex whenever it is closed. -/
theorem convex_of_tendsto_hausdorffEDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : ℕ → Set E} {A : Set E} (hS_conv : ∀ k, Convex ℝ (S k)) (hAcl : IsClosed A)
    (htend : Tendsto (fun k ↦ Metric.hausdorffEDist (S k) A) atTop (𝓝 0)) :
    Convex ℝ A := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [← hAcl.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := ENNReal.tendsto_atTop_zero.1 htend (ENNReal.ofReal (ε / 4))
    (ENNReal.ofReal_pos.2 (by positivity))
  have hk_lt : Metric.hausdorffEDist A (S k) < ENNReal.ofReal (ε / 3) := by
    rw [Metric.hausdorffEDist_comm]
    exact (hk k le_rfl).trans_lt
      (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.2 (by linarith))
  obtain ⟨y₁, hy₁, hd1⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hx₁ hk_lt
  obtain ⟨y₂, hy₂, hd2⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hx₂ hk_lt
  have hy_mem : a • y₁ + b • y₂ ∈ S k := hS_conv k hy₁ hy₂ ha hb hab
  have hk_lt2 : Metric.hausdorffEDist (S k) A < ENNReal.ofReal (ε / 3) :=
    (hk k le_rfl).trans_lt (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.2 (by linarith))
  obtain ⟨z, hzA, hdz⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hy_mem hk_lt2
  have hd1' : dist x₁ y₁ < ε / 3 := by
    rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hd1
  have hd2' : dist x₂ y₂ < ε / 3 := by
    rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hd2
  have hdz' : dist (a • y₁ + b • y₂) z < ε / 3 := by
    rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hdz
  refine ⟨z, hzA, ?_⟩
  have hcomb : dist (a • x₁ + b • x₂) (a • y₁ + b • y₂) ≤ ε / 3 := by
    rw [dist_eq_norm, add_sub_add_comm, ← smul_sub, ← smul_sub]
    calc ‖a • (x₁ - y₁) + b • (x₂ - y₂)‖
        ≤ ‖a • (x₁ - y₁)‖ + ‖b • (x₂ - y₂)‖ := norm_add_le _ _
      _ = a * dist x₁ y₁ + b * dist x₂ y₂ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
            ← dist_eq_norm, ← dist_eq_norm]
      _ ≤ a * (ε / 3) + b * (ε / 3) := by gcongr
      _ = (a + b) * (ε / 3) := by ring
      _ = ε / 3 := by rw [hab, one_mul]
  have htri : dist (a • x₁ + b • x₂) z ≤
      dist (a • x₁ + b • x₂) (a • y₁ + b • y₂) + dist (a • y₁ + b • y₂) z :=
    dist_triangle _ _ _
  linarith

/-- **Lemma `convex limit` (Section 1, Hausdorff distance form)**: if nonempty bounded convex
sets `S k` converge to a closed nonempty bounded set `A` in `Metric.hausdorffDist`, then `A` is
convex. -/
theorem convex_of_tendsto_hausdorffDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : ℕ → Set E} {A : Set E}
    (hS_ne : ∀ k, (S k).Nonempty) (hS_bdd : ∀ k, Bornology.IsBounded (S k))
    (hS_conv : ∀ k, Convex ℝ (S k))
    (hAcl : IsClosed A) (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A)
    (htend : Tendsto (fun k ↦ Metric.hausdorffDist (S k) A) atTop (𝓝 0)) :
    Convex ℝ A := by
  refine convex_of_tendsto_hausdorffEDist hS_conv hAcl ?_
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  by_cases hε_top : ε = ⊤
  · subst hε_top; exact ⟨0, fun _ _ ↦ le_top⟩
  · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend ε.toReal hε_pos
    refine ⟨N, fun k hk ↦ ?_⟩
    have hfin : Metric.hausdorffEDist (S k) A ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hS_ne k) hAne (hS_bdd k) hAbdd
    have hlt : Metric.hausdorffDist (S k) A < ε.toReal := by
      simpa [Real.dist_eq, abs_of_nonneg Metric.hausdorffDist_nonneg] using hN k hk
    calc Metric.hausdorffEDist (S k) A
        ≤ ENNReal.ofReal ε.toReal :=
          (ENNReal.le_ofReal_iff_toReal_le hfin hε_pos.le).2 hlt.le
      _ = ε := ENNReal.ofReal_toReal hε_top

/-- **Lemma `conv distance` (Section 1)**: `d_H(conv A, conv B) ≤ d_H(A, B)` for nonempty
bounded sets `A, B`. -/
theorem hausdorffDist_convexHull_le_nonempty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set E} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAbdd : Bornology.IsBounded A) (hBbdd : Bornology.IsBounded B) :
    Metric.hausdorffDist (convexHull ℝ A) (convexHull ℝ B) ≤ Metric.hausdorffDist A B :=
  Metric.hausdorffDist_convexHull_le hAne hBne hAbdd hBbdd

/-- **Lemma `limit of convex` (Section 1)**: if `A` is nonempty, bounded, and convex, and
`S k → A` in Hausdorff distance, then `convexHull ℝ (S k) → A`. -/
theorem tendsto_convexHull_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : ℕ → Set E} {A : Set E}
    (hS_ne : ∀ k, (S k).Nonempty) (hS_bdd : ∀ k, Bornology.IsBounded (S k))
    (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A) (hAconv : Convex ℝ A)
    (htend : Tendsto (fun k ↦ Metric.hausdorffDist (S k) A) atTop (𝓝 0)) :
    Tendsto (fun k ↦ Metric.hausdorffDist (convexHull ℝ (S k)) A) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at htend ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := htend ε hε
  refine ⟨N, fun k hk ↦ ?_⟩
  have hdist : Metric.hausdorffDist (convexHull ℝ (S k)) A ≤ Metric.hausdorffDist (S k) A := by
    conv_lhs => rw [← hAconv.convexHull_eq]
    exact Metric.hausdorffDist_convexHull_le (hS_ne k) hAne (hS_bdd k) hAbdd
  have hk_lt : Metric.hausdorffDist (S k) A < ε := by
    simpa [Real.dist_eq, abs_of_nonneg Metric.hausdorffDist_nonneg] using hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
  exact hdist.trans_lt hk_lt

/-- **Lemma `limit of totally bounded` (Section 1)**: the Hausdorff limit of a sequence of
totally bounded sets is totally bounded. -/
theorem totallyBounded_of_tendsto_hausdorffEDist {E : Type*} [NormedAddCommGroup E]
    {S : ℕ → Set E} {A : Set E} (hS_tb : ∀ k, TotallyBounded (S k))
    (htend : Tendsto (fun k ↦ Metric.hausdorffEDist (S k) A) atTop (𝓝 0)) :
    TotallyBounded A := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := ENNReal.tendsto_atTop_zero.1 htend (ENNReal.ofReal (ε / 3))
    (ENNReal.ofReal_pos.2 (by positivity))
  obtain ⟨T, hT_fin, hT_cov⟩ := Metric.totallyBounded_iff.1 (hS_tb k) (ε / 2) (half_pos hε)
  refine ⟨T, hT_fin, fun a ha ↦ ?_⟩
  have hlt : Metric.hausdorffEDist A (S k) < ENNReal.ofReal (ε / 2) := by
    rw [Metric.hausdorffEDist_comm]
    exact (hk k le_rfl).trans_lt
      (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.2 (by linarith))
  obtain ⟨s, hs, has⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt ha hlt
  have hdas : dist a s < ε / 2 := by
    rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff (half_pos hε)] at has
  obtain ⟨y, hyT, hys⟩ := Set.mem_iUnion₂.1 (hT_cov hs)
  rw [Metric.mem_ball] at hys
  refine Set.mem_iUnion₂.2 ⟨y, hyT, Metric.mem_ball.2 ?_⟩
  exact (dist_triangle a s y).trans_lt ((add_lt_add hdas hys).trans_eq (add_halves ε))

/-- In a complete normed space, every element of `multiLimitSet F` for a compact-valued
multifunction `F` is compact. -/
theorem isCompact_of_mem_multiLimitSet_of_isCompactValued {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : ℝ → Set E} (hcpt : IsCompactValued F)
    {A : Set E} (hA : A ∈ multiLimitSet F) :
    IsCompact A := by
  obtain ⟨hAcl, _, _, P, -, hED⟩ := mem_multiLimitSet_iff.1 hA
  have htb : TotallyBounded A := totallyBounded_of_tendsto_hausdorffEDist
    (fun k ↦ (multiSum_isCompact hcpt (P k)).totallyBounded) hED
  exact isCompact_iff_totallyBounded_isComplete.2 ⟨htb, hAcl.isComplete⟩

private lemma isBounded_image_linearIsometry_iff {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : E →ₗᵢ[ℝ] Z) {A : Set E} :
    Bornology.IsBounded (T '' A) ↔ Bornology.IsBounded A := by
  simp only [isBounded_iff_forall_norm_le]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun x hx ↦ ?_⟩
    simpa [T.norm_map x] using hC (T x) ⟨x, hx, rfl⟩
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    simpa [T.norm_map x] using hC x hx

/-- Invariance of `multiLimitSet` under linear isometries of Banach spaces. -/
theorem image_mem_multiLimitSet_iff_of_linearIsometry {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : E →ₗᵢ[ℝ] Z) (F : ℝ → Set E) {A : Set E} :
    T '' A ∈ multiLimitSet (fun t ↦ T '' F t) ↔ A ∈ multiLimitSet F := by
  have hT_closedEmb : Topology.IsClosedEmbedding T := T.isometry.isClosedEmbedding
  have himg : ∀ P : RiemannSum.TaggedPartition,
      multiSum (fun t ↦ T '' F t) P = T '' multiSum F P := fun P ↦
    (image_multiSum_linearMap T.toLinearMap F P).symm
  simp only [mem_multiLimitSet_iff]
  constructor
  · rintro ⟨hTA_cl, hTA_ne, hTA_bdd, P, hmesh, hED⟩
    refine ⟨hT_closedEmb.isClosed_iff_image_isClosed.2 hTA_cl,
      hTA_ne.of_image, (isBounded_image_linearIsometry_iff T).1 hTA_bdd, P, hmesh, ?_⟩
    simpa [himg, Metric.hausdorffEDist_image T.isometry] using hED
  · rintro ⟨hAcl, hAne, hAbdd, P, hmesh, hED⟩
    refine ⟨hT_closedEmb.isClosed_iff_image_isClosed.1 hAcl,
      hAne.image T, (isBounded_image_linearIsometry_iff T).2 hAbdd, P, hmesh, ?_⟩
    simpa [himg, Metric.hausdorffEDist_image T.isometry] using hED

/-- For a Banach space `E` and linear isometry `T : E →ₗᵢ[ℝ] Z`, every limit set `B` in
`multiLimitSet (fun t ↦ T '' F t)` is the `T`-image of a limit set in `multiLimitSet F`. -/
theorem multiLimitSet_image_linearIsometry {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : E →ₗᵢ[ℝ] Z) (F : ℝ → Set E) :
    multiLimitSet (fun t ↦ T '' F t) = (Set.image T) '' multiLimitSet F := by
  ext B
  constructor
  · intro hB
    obtain ⟨hBcl, hBne, hBbdd, P, hmesh, hED⟩ := mem_multiLimitSet_iff.1 hB
    have hsub : B ⊆ Set.range T := by
      have hrange_closed : IsClosed (Set.range T) := T.isometry.isClosedEmbedding.isClosed_range
      intro b hb
      rw [← hrange_closed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨k, hk⟩ := ENNReal.tendsto_atTop_zero.1 hED (ENNReal.ofReal (ε / 2))
        (ENNReal.ofReal_pos.2 (half_pos hε))
      have hlt : Metric.hausdorffEDist B (multiSum (fun t ↦ T '' F t) (P k)) <
          ENNReal.ofReal ε := by
        rw [Metric.hausdorffEDist_comm]
        exact (hk k le_rfl).trans_lt (ENNReal.ofReal_lt_ofReal_iff hε |>.2 (by linarith))
      obtain ⟨y, hy, hby⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hb hlt
      have himg : multiSum (fun t ↦ T '' F t) (P k) = T '' multiSum F (P k) :=
        (image_multiSum_linearMap T.toLinearMap F (P k)).symm
      rw [himg] at hy
      obtain ⟨x, -, rfl⟩ := hy
      refine ⟨T x, ⟨x, rfl⟩, ?_⟩
      rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε] at hby
    refine ⟨T ⁻¹' B, ?_, Set.image_preimage_eq_iff.2 hsub⟩
    rwa [← image_mem_multiLimitSet_iff_of_linearIsometry T F, Set.image_preimage_eq_iff.2 hsub]
  · rintro ⟨A, hA, rfl⟩
    exact (image_mem_multiLimitSet_iff_of_linearIsometry T F).2 hA

end HausdorffLemmas

end MultiSumAndLimitSet

end Papers.arxiv_2308_03178

end
