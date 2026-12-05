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
public import PaperLib.Analysis.Normed.BiorthogonalSystem
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.Biorthogonal
public import PaperLib.Geometry.Convex.Blaschke
public import PaperLib.Geometry.Convex.BoundedConvexSupport

import PaperLib.Analysis.Infratype.RiemannStarConvex
import PaperLib.Geometry.Convex.SupportFunction
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Rat.Encodable

/-!
# Existence and Nonexistence of Limit Sets

This module formalizes Section 4 of Slobodianiuk (`arXiv:2308.03178`) on the existence and
nonexistence of Hausdorff limit sets `multiLimitSet F` for bounded multifunctions:

- Minkowski star-shapedness `IsMinkowskiStarShaped` for sets of subsets of a real normed space,
  and nonemptiness of any Minkowski star-shaped family (`IsMinkowskiStarShaped.nonempty`).
- Completeness (`convexBody_completeSpace`) and separability (`convexBody_separableSpace`) of
  the hyperspace `ConvexBody E` of nonempty compact convex subsets under the Hausdorff metric.
- Theorem `star theorem`: in a separable real Banach space, for every compact-valued bounded
  nonempty-valued multifunction `F`, `multiLimitSet F` is Minkowski star-shaped
  (`isMinkowskiStarShaped_multiLimitSet_of_isCompactValued`) and hence nonempty
  (`nonempty_multiLimitSet_of_isCompactValued`).
- Finite-dimensional corollary: in any finite-dimensional real normed space, every bounded
  nonempty-valued multifunction `F` has nonempty `multiLimitSet F`
  (`nonempty_multiLimitSet_of_finiteDimensional`).
- Bounded biorthogonal systems in infinite-dimensional inner product and normed spaces
  (`exists_isAuerbach_of_not_finiteDimensional`,
  `exists_isBoundedBiorthogonal_of_infiniteDimensional`).
- Theorem `empty`: in any normed space admitting a bounded biorthogonal sequence (and in
  particular in every infinite-dimensional real normed space), there exists a bounded
  convex-valued nonempty-valued multifunction `F` with `multiLimitSet F = ∅`
  (`exists_convexValued_multiLimitSet_eq_empty_of_isBoundedBiorthogonal`,
  `exists_convexValued_multiLimitSet_eq_empty_of_not_finiteDimensional`).

## Main declarations

- `Papers.arxiv_2308_03178.IsMinkowskiStarShaped`
- `Papers.arxiv_2308_03178.isMinkowskiStarShaped_iff_unitInterval`
- `Papers.arxiv_2308_03178.IsMinkowskiStarShaped.nonempty`
- `Papers.arxiv_2308_03178.convexBody_completeSpace`
- `Papers.arxiv_2308_03178.convexBody_separableSpace`
- `Papers.arxiv_2308_03178.isMinkowskiStarShaped_multiLimitSet_of_isCompactValued`
- `Papers.arxiv_2308_03178.nonempty_multiLimitSet_of_isCompactValued`
- `Papers.arxiv_2308_03178.multiLimitSet_closure_eq`
- `Papers.arxiv_2308_03178.isMinkowskiStarShaped_multiLimitSet_of_finiteDimensional`
- `Papers.arxiv_2308_03178.nonempty_multiLimitSet_of_finiteDimensional`
- `Papers.arxiv_2308_03178.exists_isAuerbach_of_not_finiteDimensional`
- `Papers.arxiv_2308_03178.exists_isBoundedBiorthogonal_of_infiniteDimensional`
- `Papers.arxiv_2308_03178.exists_convexValued_multiLimitSet_eq_empty_of_isBoundedBiorthogonal`
- `Papers.arxiv_2308_03178.exists_convexValued_multiLimitSet_eq_empty_of_not_finiteDimensional`

## Source correspondence

Corresponds to `main.tex`, Section 4 (definition of star-shaped
families, remark on nonemptiness, hyperspace `K(M)` and `\label{K(M)}`,
finite-dimensional corollary, definition and remark on bounded biorthogonal systems, and
`\label{empty}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset PaperLib
open scoped BigOperators Pointwise Topology ENNReal

namespace Papers.arxiv_2308_03178

section StarShapedAndHyperspace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A family `S : Set (Set E)` is Minkowski star-shaped if there exists a center `A₀ ∈ S` such
that `a • A₀ + b • A ∈ S` for all `A ∈ S` and `a, b ≥ 0` with `a + b = 1`. -/
def IsMinkowskiStarShaped (S : Set (Set E)) : Prop :=
  ∃ A₀ ∈ S, ∀ A ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → a • A₀ + b • A ∈ S

/-- Definitional expansion of `IsMinkowskiStarShaped`. -/
theorem isMinkowskiStarShaped_def (S : Set (Set E)) :
    IsMinkowskiStarShaped S =
      ∃ A₀ ∈ S, ∀ A ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → a • A₀ + b • A ∈ S := by
  rw [IsMinkowskiStarShaped]

/-- Characterization of `IsMinkowskiStarShaped`. -/
@[simp]
theorem isMinkowskiStarShaped_iff {S : Set (Set E)} :
    IsMinkowskiStarShaped S ↔
      ∃ A₀ ∈ S, ∀ A ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → a • A₀ + b • A ∈ S := by
  rw [isMinkowskiStarShaped_def]

/-- Characterization of `IsMinkowskiStarShaped` in terms of a single parameter `t ∈ [0, 1]`. -/
theorem isMinkowskiStarShaped_iff_unitInterval {S : Set (Set E)} :
    IsMinkowskiStarShaped S ↔
      ∃ A₀ ∈ S, ∀ A ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1, t • A₀ + (1 - t) • A ∈ S := by
  rw [isMinkowskiStarShaped_iff]
  refine ⟨fun ⟨A₀, hA₀, h⟩ ↦ ⟨A₀, hA₀, fun A hA t ht ↦ h A hA t (1 - t) ht.1 (sub_nonneg.2 ht.2)
      (add_sub_cancel t 1)⟩,
    fun ⟨A₀, hA₀, h⟩ ↦ ⟨A₀, hA₀, fun A hA a b ha hb hab ↦ ?_⟩⟩
  have hb_eq : b = 1 - a := by linarith
  rw [hb_eq]
  exact h A hA a ⟨ha, by linarith⟩

/-- Every Minkowski star-shaped family of sets is nonempty. -/
theorem IsMinkowskiStarShaped.nonempty {S : Set (Set E)} (hS : IsMinkowskiStarShaped S) :
    S.Nonempty :=
  let ⟨A₀, hA₀, _⟩ := isMinkowskiStarShaped_iff.1 hS
  ⟨A₀, hA₀⟩

/-- The hyperspace `ConvexBody E` is complete whenever `E` is complete. -/
theorem convexBody_completeSpace [CompleteSpace E] : CompleteSpace (ConvexBody E) :=
  inferInstance

/-- The hyperspace `ConvexBody E` is separable whenever `E` is separable. -/
theorem convexBody_separableSpace [TopologicalSpace.SeparableSpace E] :
    TopologicalSpace.SeparableSpace (ConvexBody E) :=
  ConvexBody.isometry_toNonemptyCompacts.isEmbedding.separableSpace

end StarShapedAndHyperspace

section StarTheorem

private lemma radstromSupport_singleton_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    NormedSpace.radstromSupport ({(0 : E)} : Set E) = 0 := by
  ext f
  rw [NormedSpace.radstromSupport_apply (Set.singleton_nonempty 0)
    Bornology.isBounded_singleton]
  simp

private lemma radstromSupport_sum_multiSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Set E} (hne : IsNonemptyValued F) (hbdd : IsBoundedMultifunction F)
    (P : RiemannSum.TaggedPartition) :
    NormedSpace.radstromSupport (multiSum F P) =
      ∑ i : Fin P.size,
        (P.pts i.succ - P.pts i.castSucc) • NormedSpace.radstromSupport (F (P.tag i)) := by
  classical
  rw [multiSum_def]
  have hsum : ∀ (s : Finset (Fin P.size)),
      NormedSpace.radstromSupport
        (∑ i ∈ s, (P.pts i.succ - P.pts i.castSucc) • F (P.tag i)) =
          ∑ i ∈ s,
            (P.pts i.succ - P.pts i.castSucc) • NormedSpace.radstromSupport (F (P.tag i)) ∧
        (∑ i ∈ s, (P.pts i.succ - P.pts i.castSucc) • F (P.tag i)).Nonempty ∧
        Bornology.IsBounded
          (∑ i ∈ s, (P.pts i.succ - P.pts i.castSucc) • F (P.tag i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨radstromSupport_singleton_zero, Set.singleton_nonempty 0,
        Bornology.isBounded_singleton⟩
    | insert a s ha ih =>
      obtain ⟨ih_rad, ih_ne, ih_bdd⟩ := ih
      have ha_ne : ((P.pts a.succ - P.pts a.castSucc) • F (P.tag a)).Nonempty :=
        (hne.nonempty (P.tag_mem_Icc a)).smul_set
      have ha_bdd : Bornology.IsBounded ((P.pts a.succ - P.pts a.castSucc) • F (P.tag a)) :=
        (hbdd.isBounded_at (P.tag_mem_Icc a)).smul₀ _
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine ⟨?_, ha_ne.add ih_ne, ha_bdd.add ih_bdd⟩
      rw [NormedSpace.radstromSupport_add ha_ne ih_ne ha_bdd ih_bdd, ih_rad,
        NormedSpace.radstromSupport_smul_of_nonneg (hne.nonempty (P.tag_mem_Icc a))
          (hbdd.isBounded_at (P.tag_mem_Icc a)) (P.sub_pos a).le]
  exact (hsum Finset.univ).1

private lemma norm_radstromSupport_le_multiNormBound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → Set E} (hne : IsNonemptyValued F)
    (hbdd : IsBoundedMultifunction F) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖NormedSpace.radstromSupport (F t)‖ ≤ multiNormBound F := by
  have hM0 : 0 ≤ multiNormBound F := multiNormBound_nonneg hne hbdd
  refine (BoundedContinuousFunction.norm_le hM0).2 fun f ↦ ?_
  rw [NormedSpace.radstromSupport_apply (hne.nonempty ht) (hbdd.isBounded_at ht)]
  refine (NormedSpace.norm_sSup_image_closedBall_le (hne.nonempty ht)
    (hbdd.isBounded_at ht) f).trans ?_
  refine csSup_le ((hne.nonempty ht).image fun x ↦ ‖x‖) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact norm_le_multiNormBound hbdd ht hx

/-- **Theorem `star theorem` (Section 4)**: in a separable real Banach space, the limit set
`multiLimitSet F` of every compact-valued bounded nonempty-valued multifunction `F` is
Minkowski star-shaped. -/
theorem isMinkowskiStarShaped_multiLimitSet_of_isCompactValued
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    {F : ℝ → Set E} (hne : IsNonemptyValued F) (hbdd : IsBoundedMultifunction F)
    (hcpt : IsCompactValued F) :
    IsMinkowskiStarShaped (multiLimitSet F) := by
  let B := BoundedContinuousFunction (Metric.closedBall (0 : StrongDual ℝ E) 1) ℝ
  let W : Submodule ℝ B :=
    Submodule.span ℝ (Set.range fun K : ConvexBody E ↦ NormedSpace.radstromSupport (K : Set E))
  let Y := W.topologicalClosure
  have hY_complete : CompleteSpace Y :=
    (Submodule.isClosed_topologicalClosure W).isComplete.completeSpace_coe
  have hY_sep : TopologicalSpace.SeparableSpace Y :=
    NormedSpace.separableSpace_closure_span_range_radstromSupport
  let ι : ConvexBody E → Y := fun K ↦
    ⟨NormedSpace.radstromSupport (K : Set E),
      W.le_topologicalClosure (Submodule.subset_span ⟨K, rfl⟩)⟩
  have hι_isom : Isometry ι := by
    intro K L
    change edist (NormedSpace.radstromSupport (K : Set E))
      (NormedSpace.radstromSupport (L : Set E)) = edist K L
    rw [NormedSpace.radstromSupport_coe_convexBody, NormedSpace.radstromSupport_coe_convexBody]
    exact ConvexBody.isometry_radstromEmbedding K L
  have hι_closed : IsClosed (Set.range ι) :=
    hι_isom.isClosedEmbedding.isClosed_range
  have hι_add : ∀ K L : ConvexBody E, ι (K + L) = ι K + ι L := fun K L ↦ by
    apply Subtype.ext
    change NormedSpace.radstromSupport ((K + L : ConvexBody E) : Set E) =
      NormedSpace.radstromSupport (K : Set E) + NormedSpace.radstromSupport (L : Set E)
    simp only [NormedSpace.radstromSupport_coe_convexBody]
    exact ConvexBody.radstromEmbedding_add K L
  have hι_smul : ∀ {c : ℝ}, 0 ≤ c → ∀ K : ConvexBody E, ι (c • K) = c • ι K :=
    fun {c} hc K ↦ by
      apply Subtype.ext
      change NormedSpace.radstromSupport ((c • K : ConvexBody E) : Set E) =
        c • NormedSpace.radstromSupport (K : Set E)
      simp only [NormedSpace.radstromSupport_coe_convexBody]
      exact ConvexBody.radstromEmbedding_smul_of_nonneg hc K
  have hFt_mem_Y : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
      NormedSpace.radstromSupport (F t) ∈ Y := by
    intro t ht
    let Kt : ConvexBody E :=
      ⟨closure (convexHull ℝ (F t)), (convex_convexHull ℝ (F t)).closure,
        isCompact_iff_totallyBounded_isComplete.2
          ⟨((isCompactValued_iff.1 hcpt) t ht).totallyBounded.convexHull.closure,
            isClosed_closure.isComplete⟩,
        (hne.nonempty ht).convexHull.closure⟩
    have hrad : NormedSpace.radstromSupport (F t) = NormedSpace.radstromSupport (Kt : Set E) := by
      change NormedSpace.radstromSupport (F t) =
        NormedSpace.radstromSupport (closure (convexHull ℝ (F t)))
      rw [NormedSpace.radstromSupport_closure (hne.nonempty ht).convexHull
          (isBounded_convexHull.2 (hbdd.isBounded_at ht)),
        NormedSpace.radstromSupport_convexHull (hne.nonempty ht) (hbdd.isBounded_at ht)]
    rw [hrad]
    exact W.le_topologicalClosure (Submodule.subset_span ⟨Kt, rfl⟩)
  let fY : ℝ → Y := fun t ↦
    if ht : t ∈ Set.Icc (0 : ℝ) 1 then ⟨NormedSpace.radstromSupport (F t), hFt_mem_Y ht⟩ else 0
  have hfY_at : ∀ {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1),
      (fY t : B) = NormedSpace.radstromSupport (F t) := fun {t} ht ↦ by
    dsimp only [fY]
    split_ifs
    rfl
  have hfY_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖fY t‖ ≤ multiNormBound F := fun t ht ↦ by
    change ‖(fY t : B)‖ ≤ multiNormBound F
    rw [hfY_at ht]
    exact norm_radstromSupport_le_multiNormBound hne hbdd ht
  have heval_eq : ∀ P : RiemannSum.TaggedPartition,
      ((RiemannSum.eval fY P : Y) : B) = NormedSpace.radstromSupport (multiSum F P) := by
    intro P
    rw [RiemannSum.eval_def, radstromSupport_sum_multiSum hne hbdd P]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hfY_at (P.tag_mem_Icc i)]
  have heval_mem_range : ∀ P : RiemannSum.TaggedPartition,
      RiemannSum.eval fY P ∈ Set.range ι := by
    intro P
    classical
    rw [RiemannSum.eval_def]
    have hsum_mem : ∀ s : Finset (Fin P.size),
        (∑ i ∈ s, (P.pts i.succ - P.pts i.castSucc) • fY (P.tag i)) ∈ Set.range ι := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        refine ⟨0, Subtype.ext ?_⟩
        change NormedSpace.radstromSupport ((0 : ConvexBody E) : Set E) = 0
        rw [NormedSpace.radstromSupport_coe_convexBody, ConvexBody.radstromEmbedding_zero]
      | insert a s ha ih =>
        obtain ⟨Ks, hKs⟩ := ih
        have hfa : fY (P.tag a) ∈ Set.range ι := by
          have ht := P.tag_mem_Icc a
          let Ka : ConvexBody E :=
            ⟨closure (convexHull ℝ (F (P.tag a))), (convex_convexHull ℝ _).closure,
              isCompact_iff_totallyBounded_isComplete.2
                ⟨((isCompactValued_iff.1 hcpt) _ ht).totallyBounded.convexHull.closure,
                  isClosed_closure.isComplete⟩,
              (hne.nonempty ht).convexHull.closure⟩
          refine ⟨Ka, Subtype.ext ?_⟩
          change NormedSpace.radstromSupport (Ka : Set E) = (fY (P.tag a) : B)
          rw [hfY_at ht]
          change NormedSpace.radstromSupport (closure (convexHull ℝ (F (P.tag a)))) =
            NormedSpace.radstromSupport (F (P.tag a))
          rw [NormedSpace.radstromSupport_closure (hne.nonempty ht).convexHull
              (isBounded_convexHull.2 (hbdd.isBounded_at ht)),
            NormedSpace.radstromSupport_convexHull (hne.nonempty ht) (hbdd.isBounded_at ht)]
        obtain ⟨Ka, hKa⟩ := hfa
        rw [Finset.sum_insert ha, ← hKa, ← hKs, ← hι_smul (P.sub_pos a).le Ka, ← hι_add]
        exact ⟨_, rfl⟩
    exact hsum_mem Finset.univ
  have hconv_iff : ∀ K : ConvexBody E,
      (K : Set E) ∈ multiLimitSet (convMultifunction F) ↔ ι K ∈ RiemannSum.limitSet fY := by
    intro K
    rw [mem_multiLimitSet_iff_hausdorffDist hne.conv hbdd.conv, RiemannSum.mem_limitSet_iff]
    refine ⟨fun ⟨_, _, _, P, hmesh, hD⟩ ↦ ⟨P, hmesh, ?_⟩,
        fun ⟨P, hmesh, hY⟩ ↦ ⟨K.isClosed, K.nonempty, K.isBounded, P, hmesh, ?_⟩⟩
    · rw [tendsto_iff_dist_tendsto_zero]
      refine hD.congr fun k ↦ ?_
      change Metric.hausdorffDist (multiSum (convMultifunction F) (P k)) (K : Set E) =
        dist ((RiemannSum.eval fY (P k) : Y) : B) (ι K : B)
      rw [heval_eq (P k), NormedSpace.dist_radstromSupport_eq_hausdorffDist_convexHull
          (multiSum_nonempty hne (P k)) K.nonempty
          (multiSum_isBounded hbdd (P k)) K.isBounded,
        convexHull_multiSum, K.convex.convexHull_eq]
    · rw [tendsto_iff_dist_tendsto_zero] at hY
      refine hY.congr fun k ↦ ?_
      change dist ((RiemannSum.eval fY (P k) : Y) : B) (ι K : B) =
        Metric.hausdorffDist (multiSum (convMultifunction F) (P k)) (K : Set E)
      rw [heval_eq (P k), NormedSpace.dist_radstromSupport_eq_hausdorffDist_convexHull
          (multiSum_nonempty hne (P k)) K.nonempty
          (multiSum_isBounded hbdd (P k)) K.isBounded,
        convexHull_multiSum, K.convex.convexHull_eq]
  obtain ⟨y₀, hy₀_mem, hy₀_star⟩ :=
    RiemannSum.exists_starConvex_limitSet_of_separableSpace hfY_bdd
  have hy₀_range : y₀ ∈ Set.range ι := by
    obtain ⟨P, _, hP⟩ := RiemannSum.mem_limitSet_iff.1 hy₀_mem
    exact hι_closed.mem_of_tendsto hP (Eventually.of_forall fun k ↦ heval_mem_range (P k))
  obtain ⟨A₀, rfl⟩ := hy₀_range
  have hF_eq : multiLimitSet F = multiLimitSet (convMultifunction F) :=
    multiLimitSet_convMultifunction_eq_of_isCompactValued hne hbdd hcpt
  rw [isMinkowskiStarShaped_iff, hF_eq]
  refine ⟨(A₀ : Set E), (hconv_iff A₀).2 hy₀_mem, fun A hA a b ha hb hab ↦ ?_⟩
  have hA_F : A ∈ multiLimitSet F := hF_eq ▸ hA
  have hA_cpt : IsCompact A := isCompact_of_mem_multiLimitSet_of_isCompactValued hcpt hA_F
  have hA_conv : Convex ℝ A :=
    convex_of_mem_multiLimitSet_of_isConvexValued (isConvexValued_convMultifunction F) hA
  have hA_ne : A.Nonempty := (mem_multiLimitSet_iff.1 hA).2.1
  let K : ConvexBody E := ⟨A, hA_conv, hA_cpt, hA_ne⟩
  have hK_mem : ι K ∈ RiemannSum.limitSet fY := (hconv_iff K).1 hA
  have hcomb_Y : ι (a • A₀ + b • K) ∈ RiemannSum.limitSet fY := by
    rw [hι_add, hι_smul ha A₀, hι_smul hb K]
    exact hy₀_star hK_mem ha hb hab
  have hcomb_eq : ((a • A₀ + b • K : ConvexBody E) : Set E) = a • (A₀ : Set E) + b • A := by
    change ((a • A₀ + b • K : ConvexBody E) : Set E) = a • (A₀ : Set E) + b • (K : Set E)
    rw [ConvexBody.coe_add, ConvexBody.coe_smul, ConvexBody.coe_smul]
  have hmem := (hconv_iff (a • A₀ + b • K)).2 hcomb_Y
  rwa [hcomb_eq] at hmem

/-- In a separable real Banach space, the limit set `multiLimitSet F` of every compact-valued
bounded nonempty-valued multifunction `F` is nonempty. -/
theorem nonempty_multiLimitSet_of_isCompactValued
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    {F : ℝ → Set E} (hne : IsNonemptyValued F) (hbdd : IsBoundedMultifunction F)
    (hcpt : IsCompactValued F) :
    (multiLimitSet F).Nonempty :=
  (isMinkowskiStarShaped_multiLimitSet_of_isCompactValued hne hbdd hcpt).nonempty

end StarTheorem

section FiniteDimensionalCorollary

private lemma closure_multiSum_closure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → Set E) (P : RiemannSum.TaggedPartition) :
    closure (multiSum (fun t ↦ closure (F t)) P) = closure (multiSum F P) := by
  refine subset_antisymm ?_ ?_
  · rw [IsClosed.closure_subset_iff isClosed_closure]
    intro y hy
    obtain ⟨yvec, hyvec, rfl⟩ := mem_multiSum_iff.1 hy
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hex : ∀ i : Fin P.size, ∃ x ∈ F (P.tag i), dist (yvec i) x < ε := fun i ↦
      Metric.mem_closure_iff.1 (hyvec i) ε hε
    choose xvec hx_mem hx_dist using hex
    refine ⟨∑ i : Fin P.size, (P.pts i.succ - P.pts i.castSucc) • xvec i,
      mem_multiSum_iff.2 ⟨xvec, hx_mem, rfl⟩, ?_⟩
    rw [dist_eq_norm, ← Finset.sum_sub_distrib]
    calc ‖∑ i : Fin P.size,
          ((P.pts i.succ - P.pts i.castSucc) • yvec i -
            (P.pts i.succ - P.pts i.castSucc) • xvec i)‖
        ≤ ∑ i : Fin P.size,
            ‖(P.pts i.succ - P.pts i.castSucc) • (yvec i - xvec i)‖ := by
          refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [smul_sub]
      _ = ∑ i : Fin P.size, (P.pts i.succ - P.pts i.castSucc) * dist (yvec i) (xvec i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (P.sub_pos i).le, dist_eq_norm]
      _ < ∑ i : Fin P.size, (P.pts i.succ - P.pts i.castSucc) * ε := by
          refine Finset.sum_lt_sum (fun i _ ↦ ?_) ?_
          · exact mul_le_mul_of_nonneg_left (hx_dist i).le (P.sub_pos i).le
          · refine ⟨⟨0, P.size_pos⟩, Finset.mem_univ _, ?_⟩
            exact mul_lt_mul_of_pos_left (hx_dist _) (P.sub_pos _)
      _ = ε := by rw [← Finset.sum_mul, P.sum_sub_eq_one, one_mul]
  · refine closure_mono ?_
    intro x hx
    obtain ⟨xvec, hxvec, rfl⟩ := mem_multiSum_iff.1 hx
    exact mem_multiSum_iff.2 ⟨xvec, fun i ↦ subset_closure (hxvec i), rfl⟩

/-- Replacing each value `F t` by `closure (F t)` does not change `multiLimitSet F`. -/
theorem multiLimitSet_closure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → Set E) :
    multiLimitSet (fun t ↦ closure (F t)) = multiLimitSet F := by
  ext A
  simp only [mem_multiLimitSet_iff]
  have hED_eq : ∀ P : RiemannSum.TaggedPartition,
      Metric.hausdorffEDist (multiSum (fun t ↦ closure (F t)) P) A =
        Metric.hausdorffEDist (multiSum F P) A := fun P ↦ by
    rw [← Metric.hausdorffEDist_closure_left, closure_multiSum_closure,
      Metric.hausdorffEDist_closure_left]
  simp_rw [hED_eq]

/-- **Finite-dimensional star-shapedness (Section 4)**: in a finite-dimensional real normed
space, the limit set `multiLimitSet F` of every bounded nonempty-valued multifunction `F` is
Minkowski star-shaped. -/
theorem isMinkowskiStarShaped_multiLimitSet_of_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℝ → Set E} (hne : IsNonemptyValued F) (hbdd : IsBoundedMultifunction F) :
    IsMinkowskiStarShaped (multiLimitSet F) := by
  let G : ℝ → Set E := fun t ↦ closure (F t)
  have hG_ne : IsNonemptyValued G := isNonemptyValued_iff.2 fun t ht ↦ (hne.nonempty ht).closure
  have hG_bdd : IsBoundedMultifunction G := by
    obtain ⟨M, hM⟩ := isBoundedMultifunction_iff.1 hbdd
    refine isBoundedMultifunction_iff.2 ⟨M, fun t ht x hx ↦ ?_⟩
    have hsub : F t ⊆ Metric.closedBall (0 : E) M := fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hM t ht y hy
    have hmem : x ∈ Metric.closedBall (0 : E) M :=
      (Metric.isClosed_closedBall.closure_subset_iff.2 hsub) hx
    rwa [Metric.mem_closedBall, dist_zero_right] at hmem
  have hG_cpt : IsCompactValued G := isCompactValued_iff.2 fun t ht ↦
    Metric.isCompact_of_isClosed_isBounded isClosed_closure (hbdd.isBounded_at ht).closure
  rw [← multiLimitSet_closure_eq F]
  exact isMinkowskiStarShaped_multiLimitSet_of_isCompactValued hG_ne hG_bdd hG_cpt

/-- **Finite-dimensional corollary (Section 4)**: in a finite-dimensional real normed space, the
limit set `multiLimitSet F` of every bounded nonempty-valued multifunction `F` is nonempty. -/
theorem nonempty_multiLimitSet_of_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℝ → Set E} (hne : IsNonemptyValued F) (hbdd : IsBoundedMultifunction F) :
    (multiLimitSet F).Nonempty :=
  (isMinkowskiStarShaped_multiLimitSet_of_finiteDimensional hne hbdd).nonempty

end FiniteDimensionalCorollary

section BiorthogonalAndEmptyTheorem

/-- Every infinite-dimensional real inner product space admits an Auerbach (hence `(1, 1)`-bounded
biorthogonal) sequence indexed by `ℕ`. -/
theorem exists_isAuerbach_of_not_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hinf : ¬ FiniteDimensional ℝ E) :
    ∃ (x : ℕ → E) (f : ℕ → StrongDual ℝ E), NormedSpace.IsAuerbach x f := by
  let ι := Module.Free.ChooseBasisIndex ℝ E
  let b := Module.Free.chooseBasis ℝ E
  have hinf_idx : Infinite ι := by
    by_contra hnot
    have hfin : Finite ι := not_infinite_iff_finite.1 hnot
    exact hinf (Module.Finite.of_basis b)
  let e : ℕ ↪ ι := @Infinite.natEmbedding ι hinf_idx
  have hv : LinearIndependent ℝ (b ∘ e) := b.linearIndependent.comp e e.injective
  exact ⟨InnerProductSpace.gramSchmidtNormed ℝ (b ∘ e),
    fun i ↦ innerSL ℝ (InnerProductSpace.gramSchmidtNormed ℝ (b ∘ e) i),
    (InnerProductSpace.gramSchmidtNormed_orthonormal hv).isAuerbach_innerSL⟩

/-- **Remark on bounded biorthogonal systems (Section 4)**: every infinite-dimensional real
normed space admits a `(1, 4)`-bounded biorthogonal sequence indexed by `ℕ`. -/
theorem exists_isBoundedBiorthogonal_of_infiniteDimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinf : ¬ FiniteDimensional ℝ E) :
    ∃ (x : ℕ → E) (f : ℕ → StrongDual ℝ E),
      NormedSpace.IsBoundedBiorthogonal 1 4 x f :=
  NormedSpace.exists_isBoundedBiorthogonal_of_not_finiteDimensional hinf

private lemma tag_eq_card_le_two (Q : RiemannSum.TaggedPartition) (t : ℝ) :
    (Finset.univ.filter fun j : Fin Q.size ↦ Q.tag j = t).card ≤ 2 := by
  let S : Finset (Fin Q.size) := Finset.univ.filter fun j : Fin Q.size ↦ Q.tag j = t
  by_contra hlt
  have h3 : 3 ≤ S.card := Nat.lt_of_not_le hlt
  let e : Fin S.card ↪o Fin Q.size := S.orderEmbOfFin rfl
  let j₁ : Fin Q.size := e ⟨0, by omega⟩
  let j₂ : Fin Q.size := e ⟨1, by omega⟩
  let j₃ : Fin Q.size := e ⟨2, by omega⟩
  have hj₁ : j₁ ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨0, by omega⟩
  have hj₃ : j₃ ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨2, by omega⟩
  have h12 : j₁ < j₂ := e.strictMono (Fin.mk_lt_mk.2 (by decide))
  have h23 : j₂ < j₃ := e.strictMono (Fin.mk_lt_mk.2 (by decide))
  have hle₁ : Q.pts j₁.succ ≤ Q.pts j₂.castSucc :=
    Q.strictMono.monotone (Fin.succ_le_castSucc_iff.2 h12)
  have hlt₂ : Q.pts j₂.castSucc < Q.pts j₂.succ :=
    Q.strictMono (Fin.castSucc_lt_succ (i := j₂))
  have hle₃ : Q.pts j₂.succ ≤ Q.pts j₃.castSucc :=
    Q.strictMono.monotone (Fin.succ_le_castSucc_iff.2 h23)
  have ht₁ : t ≤ Q.pts j₁.succ := (Finset.mem_filter.1 hj₁).2 ▸ (Q.tag_mem j₁).2
  have ht₃ : Q.pts j₃.castSucc ≤ t := (Finset.mem_filter.1 hj₃).2 ▸ (Q.tag_mem j₃).1
  linarith

private lemma exists_rat_Ioo_disjoint_finset (T : Finset ℝ) {r : ℝ} (hr : r ∉ T) :
    ∃ p : ℚ × ℚ, r ∈ Set.Ioo (p.1 : ℝ) (p.2 : ℝ) ∧ ∀ t ∈ T, t ∉ Set.Ioo (p.1 : ℝ) (p.2 : ℝ) := by
  have hopen : IsOpen ((T : Set ℝ)ᶜ) := T.finite_toSet.isClosed.isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen r hr
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (sub_lt_self r hδ)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_add_of_pos_right r hδ)
  refine ⟨(a, b), ⟨ha2, hb1⟩, fun t ht hmem ↦ ?_⟩
  have hdist : dist t r < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hmem.1, hmem.2]
  exact hball hdist ht

/-- **Theorem `empty` (Section 4)**: if a real normed space admits a biorthogonal system `(x, f)`
with `∀ i, ‖x i‖ * ‖f i‖ ≤ C`, then there exists a bounded convex-valued nonempty-valued
multifunction `F : ℝ → Set E` with `multiLimitSet F = ∅`. -/
theorem exists_convexValued_multiLimitSet_eq_empty_of_isBoundedBiorthogonal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℕ → E} {f : ℕ → StrongDual ℝ E} (hbiorth : NormedSpace.IsBiorthogonal x f)
    {C : ℝ} (hbound : ∀ i, ‖x i‖ * ‖f i‖ ≤ C) :
    ∃ F : ℝ → Set E, IsNonemptyValued F ∧ IsBoundedMultifunction F ∧
      IsConvexValued F ∧ multiLimitSet F = ∅ := by
  have hC : 0 ≤ C := by
    have h1 := hbiorth.one_le_norm_mul_norm 0
    have h0 := hbound 0
    linarith [mul_comm (‖x 0‖) (‖f 0‖)]
  obtain ⟨x', f', hb', hx'_norm⟩ := hbiorth.exists_isBoundedBiorthogonal_unit_dual hC hbound
  have hb'_biorth : NormedSpace.IsBiorthogonal x' f' := hb'.isBiorthogonal
  have hf'_norm : ∀ i, ‖f' i‖ ≤ 1 := (NormedSpace.isBoundedBiorthogonal_iff.1 hb').2.2
  let enc : Encodable (Finset (ℚ × ℚ)) := Encodable.ofCountable (Finset (ℚ × ℚ))
  let π : ℕ → Finset (ℚ × ℚ) := fun n ↦ (@Encodable.decode (Finset (ℚ × ℚ)) enc n).getD ∅
  have hπ_surj : Function.Surjective π := @Encodable.surjective_decode_getD (Finset (ℚ × ℚ)) enc ∅
  let U : Finset (ℚ × ℚ) → Set ℝ := fun s ↦ ⋃ p ∈ s, Set.Ioo (p.1 : ℝ) (p.2 : ℝ)
  let F : ℝ → Set E := fun t ↦
    if t ∈ Set.Icc (0 : ℝ) 1 then convexHull ℝ (x' '' {n : ℕ | t ∈ U (π n)}) else {0}
  have hF_at : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
      F t = convexHull ℝ (x' '' {n : ℕ | t ∈ U (π n)}) := fun ht ↦
    ite_eq_left_iff.mpr (fun h ↦ absurd ht h)
  have hF_ne : IsNonemptyValued F := isNonemptyValued_iff.2 fun t ht ↦ by
    obtain ⟨n₀, hn₀⟩ := hπ_surj {((-1 : ℚ), (2 : ℚ))}
    have hmem : x' n₀ ∈ x' '' {n : ℕ | t ∈ U (π n)} := by
      refine ⟨n₀, ?_, rfl⟩
      change t ∈ U (π n₀)
      rw [hn₀]
      refine Set.mem_iUnion₂.2 ⟨((-1 : ℚ), (2 : ℚ)), Finset.mem_singleton_self _, ?_⟩
      constructor <;> norm_num <;> linarith [ht.1, ht.2]
    rw [hF_at ht]
    exact ⟨x' n₀, subset_convexHull ℝ _ hmem⟩
  have hF_bdd : IsBoundedMultifunction F := isBoundedMultifunction_iff.2 <| by
    refine ⟨C + 1, fun t ht y hy ↦ ?_⟩
    rw [hF_at ht] at hy
    have hsub : x' '' {n : ℕ | t ∈ U (π n)} ⊆ Metric.closedBall (0 : E) (C + 1) := by
      rintro _ ⟨n, _, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, hx'_norm n]
    have hy_ball : y ∈ Metric.closedBall (0 : E) (C + 1) :=
      convexHull_min hsub (convex_closedBall 0 (C + 1)) hy
    rwa [Metric.mem_closedBall, dist_zero_right] at hy_ball
  have hF_conv : IsConvexValued F := isConvexValued_iff.2 fun t ht ↦ by
    rw [hF_at ht]
    exact convex_convexHull ℝ _
  refine ⟨F, hF_ne, hF_bdd, hF_conv, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro A hA
  obtain ⟨_, hAne, hAbdd, P, hmesh, htend⟩ :=
    (mem_multiLimitSet_iff_hausdorffDist hF_ne hF_bdd).1 hA
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 htend (1 / 4) (by norm_num)
  have hmesh_pos : 0 < 1 / (4 * ((P n).size : ℝ)) := by
    have hsz : (0 : ℝ) < ((P n).size : ℝ) := Nat.cast_pos.2 (P n).size_pos
    positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hmesh _ hmesh_pos
  let m : ℕ := max n N
  have hdist_nm : Metric.hausdorffDist (multiSum F (P n)) (multiSum F (P m)) < 1 / 2 := by
    have hn_lt : Metric.hausdorffDist (multiSum F (P n)) A < 1 / 4 := by
      simpa [Real.dist_eq, abs_of_nonneg Metric.hausdorffDist_nonneg] using hn n le_rfl
    have hm_lt : Metric.hausdorffDist A (multiSum F (P m)) < 1 / 4 := by
      rw [Metric.hausdorffDist_comm]
      simpa [Real.dist_eq, abs_of_nonneg Metric.hausdorffDist_nonneg] using
        hn m (le_max_left n N)
    have hfin : Metric.hausdorffEDist (multiSum F (P n)) A ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (multiSum_nonempty hF_ne (P n)) hAne (multiSum_isBounded hF_bdd (P n)) hAbdd
    exact (Metric.hausdorffDist_triangle hfin).trans_lt (by linarith)
  have hm_mesh : (P m).mesh < 1 / (4 * ((P n).size : ℝ)) := by
    simpa [Real.dist_eq, abs_of_nonneg (P m).mesh_pos.le] using hN m (le_max_right n N)
  let Tn : Finset ℝ := Finset.univ.image (P n).tag
  let bad : Finset (Fin (P m).size) := Finset.univ.filter fun j ↦ (P m).tag j ∈ Tn
  let good : Finset (Fin (P m).size) := Finset.univ.filter fun j ↦ (P m).tag j ∉ Tn
  have hbad_card : bad.card ≤ 2 * (P n).size := by
    have hsub : bad ⊆ Tn.biUnion fun t ↦ Finset.univ.filter fun j : Fin (P m).size ↦
        (P m).tag j = t := by
      intro j hj
      obtain ⟨_, hj_mem⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_biUnion.2
        ⟨(P m).tag j, hj_mem, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    have hcard_Tn : Tn.card ≤ (P n).size := by
      simpa [Tn, Fintype.card_fin] using
        (Finset.card_image_le (f := (P n).tag) (s := (Finset.univ : Finset (Fin (P n).size))))
    calc bad.card
        ≤ (Tn.biUnion fun t ↦ Finset.univ.filter fun j : Fin (P m).size ↦
            (P m).tag j = t).card := Finset.card_le_card hsub
      _ ≤ ∑ t ∈ Tn, (Finset.univ.filter fun j : Fin (P m).size ↦ (P m).tag j = t).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ Tn, 2 := Finset.sum_le_sum fun t _ ↦ tag_eq_card_le_two (P m) t
      _ = 2 * Tn.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * (P n).size := Nat.mul_le_mul_left 2 hcard_Tn
  have hsep : ∀ j ∈ good, ∃ p : ℚ × ℚ, (P m).tag j ∈ Set.Ioo (p.1 : ℝ) (p.2 : ℝ) ∧
      ∀ t ∈ Tn, t ∉ Set.Ioo (p.1 : ℝ) (p.2 : ℝ) := fun j hj ↦
    exists_rat_Ioo_disjoint_finset Tn (Finset.mem_filter.1 hj).2
  choose p_of hp_tag hp_disj using hsep
  let s : Finset (ℚ × ℚ) := good.attach.image fun j ↦ p_of j.1 j.2
  obtain ⟨idx, hidx⟩ := hπ_surj s
  have hTn_not_mem : ∀ t ∈ Tn, t ∉ U (π idx) := by
    intro t ht hmem
    rw [hidx] at hmem
    obtain ⟨q, hq_mem, hq_Ioo⟩ := Set.mem_iUnion₂.1 hmem
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hq_mem
    exact hp_disj j.1 j.2 t ht hq_Ioo
  have hPn_zero : ∀ w ∈ multiSum F (P n), f' idx w = 0 := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := mem_multiSum_iff.1 hw
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    have hti : (P n).tag i ∈ Tn := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hnot : (P n).tag i ∉ U (π idx) := hTn_not_mem _ hti
    have hyi : y i ∈ convexHull ℝ (x' '' {k : ℕ | (P n).tag i ∈ U (π k)}) := by
      have hy_mem := hy i
      rwa [hF_at ((P n).tag_mem_Icc i)] at hy_mem
    have hker : x' '' {k : ℕ | (P n).tag i ∈ U (π k)} ⊆
        (LinearMap.ker (f' idx : E →ₗ[ℝ] ℝ) : Set E) := by
      rintro _ ⟨k, hk, rfl⟩
      have hkne : k ≠ idx := fun hkeq ↦ hnot (hkeq ▸ hk)
      change f' idx (x' k) = 0
      exact hb'_biorth.apply_ne hkne.symm
    have hfy : f' idx (y i) = 0 :=
      convexHull_min hker (LinearMap.ker (f' idx : E →ₗ[ℝ] ℝ)).convex hyi
    rw [hfy, mul_zero]
  classical
  have hz_exists : ∃ z ∈ multiSum F (P m), (1 / 2 : ℝ) < f' idx z := by
    have hex_bad : ∀ j : Fin (P m).size, ∃ zj ∈ F ((P m).tag j),
        j ∈ good → zj = x' idx := fun j ↦ by
      by_cases hj : j ∈ good
      · refine ⟨x' idx, ?_, fun _ ↦ rfl⟩
        rw [hF_at ((P m).tag_mem_Icc j)]
        refine subset_convexHull ℝ _ ⟨idx, ?_, rfl⟩
        change (P m).tag j ∈ U (π idx)
        rw [hidx]
        exact Set.mem_iUnion₂.2 ⟨p_of j hj,
          Finset.mem_image_of_mem _ (Finset.mem_attach good ⟨j, hj⟩), hp_tag j hj⟩
      · obtain ⟨zj, hzj⟩ := hF_ne.nonempty ((P m).tag_mem_Icc j)
        exact ⟨zj, hzj, fun h ↦ absurd h hj⟩
    choose zvec hz_mem hz_good using hex_bad
    refine ⟨∑ j : Fin (P m).size, ((P m).pts j.succ - (P m).pts j.castSucc) • zvec j,
      mem_multiSum_iff.2 ⟨zvec, hz_mem, rfl⟩, ?_⟩
    have hfz_sum :
        f' idx (∑ j : Fin (P m).size, ((P m).pts j.succ - (P m).pts j.castSucc) • zvec j) =
          ∑ j ∈ good, ((P m).pts j.succ - (P m).pts j.castSucc) := by
      rw [map_sum]
      have hterm : ∀ j : Fin (P m).size,
          f' idx (((P m).pts j.succ - (P m).pts j.castSucc) • zvec j) =
            if j ∈ good then (P m).pts j.succ - (P m).pts j.castSucc else 0 := fun j ↦ by
        rw [map_smul, smul_eq_mul]
        by_cases hj : j ∈ good
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h), hz_good j hj,
            hb'_biorth.apply_same idx, mul_one]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
          have hbad_mem : (P m).tag j ∈ Tn := by
            by_contra hnot
            exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot⟩)
          have hz_conv : zvec j ∈ convexHull ℝ (x' '' {k : ℕ | (P m).tag j ∈ U (π k)}) := by
            have hz' := hz_mem j
            rwa [hF_at ((P m).tag_mem_Icc j)] at hz'
          have hker : x' '' {k : ℕ | (P m).tag j ∈ U (π k)} ⊆
              (LinearMap.ker (f' idx : E →ₗ[ℝ] ℝ) : Set E) := by
            rintro _ ⟨k, hk, rfl⟩
            have hkne : k ≠ idx := fun hkeq ↦ hTn_not_mem _ hbad_mem (hkeq ▸ hk)
            change f' idx (x' k) = 0
            exact hb'_biorth.apply_ne hkne.symm
          have hfz : f' idx (zvec j) = 0 :=
            convexHull_min hker (LinearMap.ker (f' idx : E →ₗ[ℝ] ℝ)).convex hz_conv
          rw [hfz, mul_zero]
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
    have hpart :
        (∑ j ∈ good, ((P m).pts j.succ - (P m).pts j.castSucc)) +
          (∑ j ∈ bad, ((P m).pts j.succ - (P m).pts j.castSucc)) = 1 := by
      have hdisj : Disjoint good bad := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        exact (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
      have hunion : good ∪ bad = Finset.univ := by
        ext j
        simp only [good, bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (em' _)
      rw [← Finset.sum_union hdisj, hunion, (P m).sum_sub_eq_one]
    have hbad_sum :
        ∑ j ∈ bad, ((P m).pts j.succ - (P m).pts j.castSucc) < 1 / 2 := by
      have hle1 : ∑ j ∈ bad, ((P m).pts j.succ - (P m).pts j.castSucc) ≤
          (bad.card : ℝ) * (P m).mesh := by
        calc ∑ j ∈ bad, ((P m).pts j.succ - (P m).pts j.castSucc)
            ≤ ∑ _j ∈ bad, (P m).mesh :=
              Finset.sum_le_sum fun j _ ↦ (P m).sub_le_mesh j
          _ = (bad.card : ℝ) * (P m).mesh := by rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_r : (bad.card : ℝ) ≤ 2 * ((P n).size : ℝ) := by exact_mod_cast hbad_card
      have hpn_pos : (0 : ℝ) < 2 * ((P n).size : ℝ) := by
        have hsz : (0 : ℝ) < ((P n).size : ℝ) := Nat.cast_pos.2 (P n).size_pos
        positivity
      calc ∑ j ∈ bad, ((P m).pts j.succ - (P m).pts j.castSucc)
          ≤ (bad.card : ℝ) * (P m).mesh := hle1
        _ ≤ (2 * ((P n).size : ℝ)) * (P m).mesh :=
            mul_le_mul_of_nonneg_right hcard_r (P m).mesh_pos.le
        _ < (2 * ((P n).size : ℝ)) * (1 / (4 * ((P n).size : ℝ))) :=
            mul_lt_mul_of_pos_left hm_mesh hpn_pos
        _ = 1 / 2 := by
            have hsz_ne : ((P n).size : ℝ) ≠ 0 := (Nat.cast_pos.2 (P n).size_pos).ne'
            field_simp
            norm_num
    linarith
  obtain ⟨z, hz_mem, hz_gt⟩ := hz_exists
  have hfin_mn : Metric.hausdorffEDist (multiSum F (P m)) (multiSum F (P n)) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (multiSum_nonempty hF_ne (P m)) (multiSum_nonempty hF_ne (P n))
      (multiSum_isBounded hF_bdd (P m)) (multiSum_isBounded hF_bdd (P n))
  have hdist_mn : Metric.hausdorffDist (multiSum F (P m)) (multiSum F (P n)) < 1 / 2 := by
    rw [Metric.hausdorffDist_comm]
    exact hdist_nm
  obtain ⟨w, hw_mem, hzw⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hz_mem hdist_mn hfin_mn
  have hfw : f' idx w = 0 := hPn_zero w hw_mem
  have hbound_zw : f' idx z ≤ dist z w := by
    calc f' idx z = f' idx (z - w) := by rw [map_sub, hfw, sub_zero]
      _ ≤ ‖f' idx (z - w)‖ := le_abs_self _
      _ ≤ ‖f' idx‖ * ‖z - w‖ := (f' idx).le_opNorm _
      _ ≤ 1 * ‖z - w‖ := mul_le_mul_of_nonneg_right (hf'_norm idx) (norm_nonneg _)
      _ = dist z w := by rw [one_mul, dist_eq_norm]
  linarith

/-- In every infinite-dimensional real normed space, there exists a bounded convex-valued
nonempty-valued multifunction `F` with `multiLimitSet F = ∅`. -/
theorem exists_convexValued_multiLimitSet_eq_empty_of_not_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinf : ¬ FiniteDimensional ℝ E) :
    ∃ F : ℝ → Set E, IsNonemptyValued F ∧ IsBoundedMultifunction F ∧
      IsConvexValued F ∧ multiLimitSet F = ∅ := by
  obtain ⟨x, f, hb⟩ := exists_isBoundedBiorthogonal_of_infiniteDimensional hinf
  have hbiorth : NormedSpace.IsBiorthogonal x f := hb.isBiorthogonal
  have hbound : ∀ i, ‖x i‖ * ‖f i‖ ≤ 4 := fun i ↦ by
    have h1 := (NormedSpace.isBoundedBiorthogonal_iff.1 hb).2.1 i
    have h2 := (NormedSpace.isBoundedBiorthogonal_iff.1 hb).2.2 i
    calc ‖x i‖ * ‖f i‖ ≤ 1 * 4 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 4 := one_mul 4
  exact exists_convexValued_multiLimitSet_eq_empty_of_isBoundedBiorthogonal hbiorth hbound

end BiorthogonalAndEmptyTheorem

end Papers.arxiv_2308_03178

end
