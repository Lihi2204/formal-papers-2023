module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abel Douzal and Ferdinand Jacobé de
   Naurois, "Continuous Convexity Measures", arXiv:2306.02041 (v2),
   https://arxiv.org/abs/2306.02041. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Blaschke
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Convexity Measure Axioms, Hyperspace Transformations, and Catalogue Definitions

This module formalizes the foundational carriers, hyperspace transformations, axiomatic properties,
and six catalogued convexity measures studied in Abel Douzal and Ferdinand Jacobé de Naurois,
*Continuous Convexity Measures* (arXiv:2306.02041v2).

## Main declarations

- **Hyperspace carriers & transformations**:
  - `TopologicalSpace.CompactsOps.vadd`, `TopologicalSpace.CompactsOps.unionFin`,
    `TopologicalSpace.CompactsOps.convexHullCompacts`
  - `ConvexityMeasure.isometryToAffineEquiv`, `ConvexityMeasure.isometry_convex_image`,
    `ConvexityMeasure.isometry_convexHull_image`, `ConvexityMeasure.isometry_measurePreserving`,
    `ConvexityMeasure.isometry_volume_image`, `ConvexityMeasure.isometry_volumeReal_image`
  - `ConvexityMeasure.NontrivialCompacts`,
    `ConvexityMeasure.NontrivialCompacts.diam_pos`,
    `ConvexityMeasure.NontrivialCompacts.mapIsometry`,
    `ConvexityMeasure.NontrivialCompacts.smul`, `ConvexityMeasure.NontrivialCompacts.vadd`
- **Convexity measure axioms**:
  - `ConvexityMeasure.IsStandardisedOne`, `ConvexityMeasure.IsStandardisedTwo`,
    `ConvexityMeasure.IsIsometryInvariant`, `ConvexityMeasure.IsHomothetyInvariant`,
    `ConvexityMeasure.IsNonzeroHomothetyInvariant`, `ConvexityMeasure.IsTranslationInvariant`,
    `ConvexityMeasure.IsSimilarityInvariant`, `ConvexityMeasure.HasProximity`,
    `ConvexityMeasure.IsConvexityMeasure`
  - `ConvexityMeasure.IsStandardisedOneNontrivial`,
    `ConvexityMeasure.IsStandardisedTwoNontrivial`,
    `ConvexityMeasure.IsIsometryInvariantNontrivial`,
    `ConvexityMeasure.IsHomothetyInvariantNontrivial`,
    `ConvexityMeasure.IsSimilarityInvariantNontrivial`,
    `ConvexityMeasure.HasProximityNontrivial`, `ConvexityMeasure.IsConvexityMeasureNontrivial`,
    `ConvexityMeasure.IsConvexityMeasureWithoutProximityNontrivial`
  - `ConvexityMeasure.IsRemotelyStableOn`, `ConvexityMeasure.IsRemotelyStable`,
    `ConvexityMeasure.IsRemotelyStableNontrivial`
- **Catalogued convexity measures**:
  - `ConvexityMeasure.distToConvex`, `ConvexityMeasure.cihi`
  - `ConvexityMeasure.segmentPairSet`, `ConvexityMeasure.prob`
  - `ConvexityMeasure.env`
  - `ConvexityMeasure.maxdist`, `ConvexityMeasure.maxdistPrinted`,
    `ConvexityMeasure.sSup_infDist_convexHull_sdiff_eq_dist`,
    `ConvexityMeasure.maxdistPrinted_eq_one_sub_maxdist`
  - `ConvexityMeasure.ce`
  - `ConvexityMeasure.ci`, `ConvexityMeasure.ciPrinted`, `ConvexityMeasure.ciPrinted_eq_zero`

## Source correspondence

References to arXiv:2306.02041v2 (`main_eng.tex`):
- Section 2.1 (lines 155–169): convexity measure axioms and remoteness stability.
- Section 3.1 (lines 216–218): non-point compact carrier $\mathbf{C}'(\mathbb{R}^n)$
  (`ConvexityMeasure.NontrivialCompacts`).
- Section 3.4 (lines 265–284): Hausdorff distance to convex compacts
  (`ConvexityMeasure.distToConvex`) and $m_{\mathrm{cihi}}$ (`ConvexityMeasure.cihi`).
- Section 4.1 (lines 290–314): catalogued measures $m_{\mathrm{prob}}$ (`ConvexityMeasure.prob`),
  $m_{\mathrm{env}}$ (`ConvexityMeasure.env`), $m_{\mathrm{maxdist}}$ (`ConvexityMeasure.maxdist`
  and `ConvexityMeasure.maxdistPrinted`), $m_{\mathrm{CE}}$ (`ConvexityMeasure.ce`), and
  $m_{\mathrm{CI}}$ (`ConvexityMeasure.ci` and `ConvexityMeasure.ciPrinted`).

## Formalization Notes

- Section 3.4: $m_{\mathrm{cihi}}(A) \ge 2/3$ for every non-point compact set $A$
  (`ConvexityMeasure.two_div_three_le_cihi`), so $m_{\mathrm{cihi}}$ satisfies
  `ConvexityMeasure.IsConvexityMeasureWithoutProximityNontrivial` rather than the proximity axiom.
- Section 4.1, item 3 (line 308): the printed expression (`ConvexityMeasure.maxdistPrinted`) equals
  $1 - \mathrm{maxdist}(A)$ (`ConvexityMeasure.maxdistPrinted_eq_one_sub_maxdist`) and vanishes on
  convex sets (`ConvexityMeasure.maxdistPrinted_of_convex`), whereas `ConvexityMeasure.maxdist`
  equals $1$ iff $A$ is convex (`ConvexityMeasure.maxdist_eq_one_iff_convex`).
- Section 4.1, item 5 (line 312): the printed infimum over convex subsets $E \subseteq A$
  (`ConvexityMeasure.ciPrinted`) is identically $0$ (`ConvexityMeasure.ciPrinted_eq_zero`), whereas
  the supremum formulation `ConvexityMeasure.ci` takes values in $[0, 1]$ and equals $1$ on convex
  sets of positive volume (`ConvexityMeasure.ci_eq_one_of_convex`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace TopologicalSpace.NonemptyCompacts

section SMulCompat

/-- Scoped scalar multiplication on `NonemptyCompacts E` via pointwise scaling `c • (A : Set E)`.
-/
scoped instance instSMul {α E : Type*} [TopologicalSpace E] [SMul α E]
    [ContinuousConstSMul α E] : SMul α (NonemptyCompacts E) where
  smul c A := ⟨⟨c • (A : Set E), A.isCompact.image (continuous_const_smul c)⟩,
    A.nonempty.image (c • ·)⟩

/-- The underlying set of `c • A` is the pointwise scalar multiple `c • (A : Set E)`. -/
@[simp, grind =]
theorem coe_smul {α E : Type*} [TopologicalSpace E] [SMul α E] [ContinuousConstSMul α E]
    (c : α) (A : NonemptyCompacts E) :
    ((c • A : NonemptyCompacts E) : Set E) = c • (A : Set E) := rfl

/-- Scoped `MulAction` of a monoid on `NonemptyCompacts E`. -/
scoped instance instMulAction {α E : Type*} [TopologicalSpace E] [Monoid α] [MulAction α E]
    [ContinuousConstSMul α E] : MulAction α (NonemptyCompacts E) where
  one_smul A := by ext x; simp [coe_smul]
  mul_smul a b A := by ext x; simp [coe_smul, mul_smul]

/-- Scaling any nonempty compact set by `0` gives the singleton `{0}`. -/
theorem zero_smul_eq_singleton {α E : Type*} [Zero α] [TopologicalSpace E] [Zero E]
    [SMulWithZero α E] [ContinuousConstSMul α E] (A : NonemptyCompacts E) :
    (0 : α) • A = {0} := by
  ext x
  simp only [coe_smul, coe_singleton, Set.mem_smul_set, zero_smul, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ by
    obtain ⟨a, ha⟩ := A.nonempty
    exact ⟨a, ha, h.symm⟩⟩

end SMulCompat

section MetricCompat

variable {E F : Type*} [MetricSpace E] [MetricSpace F]

/-- The extended Hausdorff distance between two nonempty compact sets is finite. -/
theorem hausdorffEDist_ne_top (A B : NonemptyCompacts E) :
    Metric.hausdorffEDist (A : Set E) (B : Set E) ≠ ⊤ :=
  edist_ne_top A B

/-- Non-strict Hausdorff distance bound in terms of point-to-set `infDist`. -/
theorem dist_le_iff {A B : NonemptyCompacts E} {ε : ℝ} (hε : 0 ≤ ε) :
    dist A B ≤ ε ↔
      (∀ a ∈ A, Metric.infDist a (B : Set E) ≤ ε) ∧
        (∀ b ∈ B, Metric.infDist b (A : Set E) ≤ ε) := by
  refine ⟨fun h ↦ ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩, fun ⟨hAB, hBA⟩ ↦ ?_⟩
  · exact (Metric.infDist_le_hausdorffDist_of_mem ha (hausdorffEDist_ne_top A B)).trans
      (by rwa [← dist_eq])
  · exact (Metric.infDist_le_hausdorffDist_of_mem hb (hausdorffEDist_ne_top B A)).trans
      (by rwa [← dist_eq, dist_comm])
  · rw [dist_eq]
    exact Metric.hausdorffDist_le_of_infDist hε hAB hBA

/-- Non-strict Hausdorff distance bound in terms of pairwise witnesses. -/
theorem dist_le_iff_exists {A B : NonemptyCompacts E} {ε : ℝ} (hε : 0 ≤ ε) :
    dist A B ≤ ε ↔
      (∀ a ∈ A, ∃ b ∈ B, dist a b ≤ ε) ∧
        (∀ b ∈ B, ∃ a ∈ A, dist a b ≤ ε) := by
  rw [dist_le_iff hε]
  refine ⟨fun ⟨hAB, hBA⟩ ↦ ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩,
    fun ⟨hAB, hBA⟩ ↦ ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩⟩
  · obtain ⟨b, hb, hdb⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty a
    exact ⟨b, hb, hdb ▸ hAB a ha⟩
  · obtain ⟨a, ha, hda⟩ := A.isCompact.exists_infDist_eq_dist A.nonempty b
    exact ⟨a, ha, by rw [dist_comm, ← hda]; exact hBA b hb⟩
  · obtain ⟨b, hb, hdb⟩ := hAB a ha
    exact (Metric.infDist_le_dist_of_mem hb).trans hdb
  · obtain ⟨a, ha, hda⟩ := hBA b hb
    exact (Metric.infDist_le_dist_of_mem ha).trans (by rwa [dist_comm])

/-- For any point `a ∈ A`, there is a point `b ∈ B` within distance `dist A B`. -/
theorem exists_mem_dist_le (A B : NonemptyCompacts E) {a : E} (ha : a ∈ A) :
    ∃ b ∈ B, dist a b ≤ dist A B :=
  ((dist_le_iff_exists dist_nonneg).mp le_rfl).1 a ha

/-- Strict Hausdorff distance bound in terms of point-to-set `infDist`. -/
theorem dist_lt_iff {A B : NonemptyCompacts E} {ε : ℝ} :
    dist A B < ε ↔
      (∀ a ∈ A, Metric.infDist a (B : Set E) < ε) ∧
        (∀ b ∈ B, Metric.infDist b (A : Set E) < ε) := by
  refine ⟨fun h ↦ ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩, fun ⟨hAB, hBA⟩ ↦ ?_⟩
  · exact (Metric.infDist_le_hausdorffDist_of_mem ha (hausdorffEDist_ne_top A B)).trans_lt
      (by rwa [← dist_eq])
  · exact (Metric.infDist_le_hausdorffDist_of_mem hb (hausdorffEDist_ne_top B A)).trans_lt
      (by rwa [← dist_eq, dist_comm])
  · obtain ⟨a₀, ha₀, ha₀_max⟩ := A.isCompact.exists_isMaxOn A.nonempty
      (Metric.continuous_infDist_pt (B : Set E)).continuousOn
    obtain ⟨b₀, hb₀, hb₀_max⟩ := B.isCompact.exists_isMaxOn B.nonempty
      (Metric.continuous_infDist_pt (A : Set E)).continuousOn
    let δ : ℝ := max (Metric.infDist a₀ (B : Set E)) (Metric.infDist b₀ (A : Set E))
    have hδ_nonneg : 0 ≤ δ := le_trans Metric.infDist_nonneg (le_max_left _ _)
    have hδ_lt : δ < ε := max_lt (hAB a₀ ha₀) (hBA b₀ hb₀)
    have hle : dist A B ≤ δ :=
      (dist_le_iff hδ_nonneg).mpr
        ⟨fun a ha ↦ (ha₀_max ha).trans (le_max_left _ _),
         fun b hb ↦ (hb₀_max hb).trans (le_max_right _ _)⟩
    exact lt_of_le_of_lt hle hδ_lt

/-- Strict Hausdorff distance bound in terms of pairwise witnesses. -/
theorem dist_lt_iff_exists {A B : NonemptyCompacts E} {ε : ℝ} :
    dist A B < ε ↔
      (∀ a ∈ A, ∃ b ∈ B, dist a b < ε) ∧ (∀ b ∈ B, ∃ a ∈ A, dist a b < ε) := by
  rw [dist_lt_iff]
  refine ⟨fun ⟨hAB, hBA⟩ ↦ ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩,
    fun ⟨hAB, hBA⟩ ↦ ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩⟩
  · obtain ⟨b, hb, hdb⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty a
    exact ⟨b, hb, hdb ▸ hAB a ha⟩
  · obtain ⟨a, ha, hda⟩ := A.isCompact.exists_infDist_eq_dist A.nonempty b
    exact ⟨a, ha, by rw [dist_comm, ← hda]; exact hBA b hb⟩
  · obtain ⟨b, hb, hdb⟩ := hAB a ha
    exact (Metric.infDist_le_dist_of_mem hb).trans_lt hdb
  · obtain ⟨a, ha, hda⟩ := hBA b hb
    exact (Metric.infDist_le_dist_of_mem ha).trans_lt (by rwa [dist_comm])

/-- Pushforward along an isometry is an isometry on `NonemptyCompacts`. -/
theorem isometry_map {f : E → F} (hf : Isometry f) :
    Isometry (NonemptyCompacts.map f hf.continuous) :=
  fun A B ↦ by
    rw [edist_dist, edist_dist, dist_eq, dist_eq, coe_map, coe_map, Metric.hausdorffDist_image hf]

/-- Pushforward along an isometry preserves the diameter of a nonempty compact set. -/
theorem diam_map_isometry {f : E → F} (hf : Isometry f) (A : NonemptyCompacts E) :
    Metric.diam ((A.map f hf.continuous : NonemptyCompacts F) : Set F) =
      Metric.diam (A : Set E) := by
  rw [coe_map, hf.diam_image]

/-- A nonempty compact set in a metric space has positive diameter iff it is nontrivial. -/
theorem diam_pos_iff_nontrivial (A : NonemptyCompacts E) :
    0 < Metric.diam (A : Set E) ↔ (A : Set E).Nontrivial := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx, y, hy, hxy⟩ ↦ ?_⟩
  · by_contra hsub
    rw [Set.not_nontrivial_iff] at hsub
    exact h.ne' (Metric.diam_subsingleton hsub)
  · exact (dist_pos.mpr hxy).trans_le (Metric.dist_le_diam_of_mem A.isCompact.isBounded hx hy)

/-- The diameter functional on `NonemptyCompacts E` is `2`-Lipschitz:
`|diam A - diam B| ≤ 2 * dist A B`. -/
theorem abs_diam_sub_diam_le (A B : NonemptyCompacts E) :
    |Metric.diam (A : Set E) - Metric.diam (B : Set E)| ≤ 2 * dist A B := by
  have hle : ∀ X Y : NonemptyCompacts E,
      Metric.diam (X : Set E) - Metric.diam (Y : Set E) ≤ 2 * dist X Y := by
    intro X Y
    suffices Metric.diam (X : Set E) ≤ Metric.diam (Y : Set E) + 2 * dist X Y by linarith
    refine Metric.diam_le_of_forall_dist_le
      (add_nonneg Metric.diam_nonneg (by positivity)) fun x hx y hy ↦ ?_
    obtain ⟨x', hx', hxx'⟩ := ((dist_le_iff_exists dist_nonneg).mp le_rfl).1 x hx
    obtain ⟨y', hy', hyy'⟩ := ((dist_le_iff_exists dist_nonneg).mp le_rfl).1 y hy
    have hxy' : dist x' y' ≤ Metric.diam (Y : Set E) :=
      Metric.dist_le_diam_of_mem Y.isCompact.isBounded hx' hy'
    calc dist x y ≤ dist x x' + dist x' y := dist_triangle x x' y
      _ ≤ dist x x' + (dist x' y' + dist y' y) := by gcongr; exact dist_triangle x' y' y
      _ = dist x' y' + dist x x' + dist y y' := by rw [dist_comm y' y]; ring
      _ ≤ Metric.diam (Y : Set E) + dist X Y + dist X Y := by gcongr
      _ = Metric.diam (Y : Set E) + 2 * dist X Y := by ring
  rw [abs_le]
  exact ⟨by linarith [hle B A, dist_comm A B], hle A B⟩

/-- The diameter functional on `NonemptyCompacts E` is `2`-Lipschitz. -/
theorem lipschitzWith_two_diam :
    LipschitzWith 2 (fun A : NonemptyCompacts E ↦ Metric.diam (A : Set E)) :=
  LipschitzWith.of_dist_le_mul fun A B ↦ by
    simpa only [Real.dist_eq, NNReal.coe_ofNat] using abs_diam_sub_diam_le A B

/-- The diameter functional on `NonemptyCompacts E` is continuous. -/
@[continuity, fun_prop]
theorem continuous_diam :
    Continuous (fun A : NonemptyCompacts E ↦ Metric.diam (A : Set E)) :=
  lipschitzWith_two_diam.continuous

/-- Sharpness witness in `ℝ`: `dist {0} {1} ≤ 1` and `dist {0} {1} = 1`. -/
theorem dist_singleton_zero_one_le_one :
    dist ({(0 : ℝ)} : NonemptyCompacts ℝ) ({(1 : ℝ)} : NonemptyCompacts ℝ) ≤ 1 ∧
      dist ({(0 : ℝ)} : NonemptyCompacts ℝ) ({(1 : ℝ)} : NonemptyCompacts ℝ) = 1 := by
  have hd : dist ({(0 : ℝ)} : NonemptyCompacts ℝ) ({(1 : ℝ)} : NonemptyCompacts ℝ) = 1 := by
    rw [dist_eq, coe_singleton, coe_singleton, Metric.hausdorffDist_singleton]
    norm_num
  exact ⟨hd.le, hd⟩

/-- Sharpness witness in `ℝ`: `¬ dist {0} {1} < 1`. -/
theorem not_dist_singleton_zero_one_lt_one :
    ¬ dist ({(0 : ℝ)} : NonemptyCompacts ℝ) ({(1 : ℝ)} : NonemptyCompacts ℝ) < 1 := by
  rw [dist_singleton_zero_one_le_one.2]
  exact lt_irrefl 1

/-- Bundle a nonempty finite subset `F : Finset E` as an element of `NonemptyCompacts E`. -/
def ofFinset {X : Type*} [TopologicalSpace X] (F : Finset X) (hF : F.Nonempty) :
    NonemptyCompacts X :=
  ⟨⟨(F : Set X), F.finite_toSet.isCompact⟩, hF⟩

/-- The underlying set of `ofFinset F hF` is `(F : Set X)`. -/
@[simp, grind =]
theorem coe_ofFinset {X : Type*} [TopologicalSpace X] (F : Finset X) (hF : F.Nonempty) :
    (ofFinset F hF : Set X) = (F : Set X) := rfl

/-- Membership in `ofFinset F hF` coincides with membership in `F`. -/
@[simp, grind =]
theorem mem_ofFinset {X : Type*} [TopologicalSpace X] {F : Finset X} {hF : F.Nonempty} {x : X} :
    x ∈ ofFinset F hF ↔ x ∈ F := Iff.rfl

/-- Every nonempty compact set `A` in a metric space contains a nonempty finite subset within
Hausdorff distance `< ε`. -/
theorem exists_finset_subset_dist_lt (A : NonemptyCompacts E) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset E, F.Nonempty ∧ (F : Set E) ⊆ (A : Set E) ∧
      Metric.hausdorffDist (F : Set E) (A : Set E) < ε := by
  obtain ⟨t, htA, htFin, hcover⟩ := A.isCompact.elim_finite_subcover_image
    (c := fun x : E ↦ Metric.ball x ε) (fun _ _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_biUnion hx (Metric.mem_ball_self hε))
  let F : Finset E := htFin.toFinset
  have hFA : (F : Set E) ⊆ (A : Set E) := by simpa [F] using htA
  obtain ⟨a₀, ha₀⟩ := A.nonempty
  obtain ⟨x₀, hx₀t, -⟩ := Set.mem_iUnion₂.mp (hcover ha₀)
  have hF : F.Nonempty := ⟨x₀, htFin.mem_toFinset.mpr hx₀t⟩
  refine ⟨F, hF, hFA, ?_⟩
  rw [← coe_ofFinset F hF, ← dist_eq, dist_lt_iff_exists]
  refine ⟨fun x hx ↦ ⟨x, hFA hx, by simpa using hε⟩, fun a ha ↦ ?_⟩
  obtain ⟨x, hxt, hax⟩ := Set.mem_iUnion₂.mp (hcover ha)
  exact ⟨x, htFin.mem_toFinset.mpr hxt, by rwa [Metric.mem_ball, dist_comm] at hax⟩

/-- Finite nonempty compact subsets are dense in `NonemptyCompacts E`. -/
theorem dense_setOf_finite_of_metric :
    Dense {A : NonemptyCompacts E | (A : Set E).Finite} := by
  rw [Metric.dense_iff]
  intro A ε hε
  obtain ⟨F, hF, -, hdist⟩ := exists_finset_subset_dist_lt A hε
  refine ⟨ofFinset F hF, ?_, F.finite_toSet⟩
  rw [Metric.mem_ball, dist_eq, coe_ofFinset]
  exact hdist

end MetricCompat

section NormedCompat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Dilation homogeneity of Hausdorff distance on `NonemptyCompacts E`. -/
theorem dist_smul (c : ℝ) (A B : NonemptyCompacts E) :
    dist (c • A) (c • B) = |c| * dist A B := by
  have hle : ∀ (a : ℝ) (X Y : NonemptyCompacts E),
      dist (a • X) (a • Y) ≤ |a| * dist X Y := by
    intro a X Y
    rw [dist_eq]
    refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hxy⟩ := Y.isCompact.exists_infDist_eq_dist Y.nonempty x
      refine ⟨a • y, Set.smul_mem_smul_set hy, ?_⟩
      rw [dist_smul₀, Real.norm_eq_abs, ← hxy]
      exact mul_le_mul_of_nonneg_left
        (Metric.infDist_le_hausdorffDist_of_mem hx (hausdorffEDist_ne_top X Y)) (abs_nonneg a)
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, hyx⟩ := X.isCompact.exists_infDist_eq_dist X.nonempty y
      refine ⟨a • x, Set.smul_mem_smul_set hx, ?_⟩
      rw [dist_smul₀, Real.norm_eq_abs, ← hyx, dist_eq, Metric.hausdorffDist_comm]
      exact mul_le_mul_of_nonneg_left
        (Metric.infDist_le_hausdorffDist_of_mem hy (hausdorffEDist_ne_top Y X)) (abs_nonneg a)
  refine le_antisymm (hle c A B) ?_
  by_cases hc : c = 0
  · subst hc
    simp [zero_smul_eq_singleton]
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    have h1 := hle c⁻¹ (c • A) (c • B)
    rw [inv_smul_smul₀ hc, inv_smul_smul₀ hc, abs_inv, inv_mul_eq_div,
      le_div_iff₀' hc_pos] at h1
    exact h1

/-- Diameter homogeneity under scalar dilation on `NonemptyCompacts E`. -/
theorem diam_smul (c : ℝ) (A : NonemptyCompacts E) :
    Metric.diam ((c • A : NonemptyCompacts E) : Set E) = |c| * Metric.diam (A : Set E) := by
  have hle : ∀ (a : ℝ) (X : NonemptyCompacts E),
      Metric.diam ((a • X : NonemptyCompacts E) : Set E) ≤ |a| * Metric.diam (X : Set E) := by
    intro a X
    refine Metric.diam_le_of_forall_dist_le (mul_nonneg (abs_nonneg a) Metric.diam_nonneg) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [dist_smul₀, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem X.isCompact.isBounded hx hy)
      (abs_nonneg a)
  refine le_antisymm (hle c A) ?_
  by_cases hc : c = 0
  · subst hc
    simp [zero_smul_eq_singleton]
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    have h1 := hle c⁻¹ (c • A)
    rw [inv_smul_smul₀ hc, abs_inv, inv_mul_eq_div, le_div_iff₀' hc_pos] at h1
    exact h1

/-- Shrinking any nonempty compact set by `(k + 1)⁻¹` converges to `{0}` in Hausdorff distance.
-/
theorem tendsto_inv_nat_smul_singleton_zero (K : NonemptyCompacts E) :
    Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹) • K) atTop (𝓝 {(0 : E)}) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have heq : (fun k : ℕ ↦ dist (((k + 1 : ℝ)⁻¹) • K) {(0 : E)}) =
      fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) * dist K {(0 : E)} := by
    ext k
    have h0 : ((k + 1 : ℝ)⁻¹) • ({(0 : E)} : NonemptyCompacts E) = {(0 : E)} := by
      ext x; simp [coe_smul]
    conv_lhs => rw [← h0]
    rw [dist_smul, abs_of_nonneg (by positivity), one_div]
  rw [heq]
  simpa only [zero_mul] using
    tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (dist K {(0 : E)})

/-- Closed metric ball `Metric.closedBall x r` bundled in `NonemptyCompacts E` in a proper space. -/
def closedBall [ProperSpace E] (x : E) (r : ℝ≥0) : NonemptyCompacts E :=
  ⟨⟨Metric.closedBall x (r : ℝ), isCompact_closedBall x (r : ℝ)⟩,
    Metric.nonempty_closedBall.mpr r.coe_nonneg⟩

/-- Every closed ball `NonemptyCompacts.closedBall x r` is convex over `ℝ`. -/
theorem convex_closedBall [ProperSpace E] (x : E) (r : ℝ≥0) :
    Convex ℝ (closedBall x r : Set E) :=
  _root_.convex_closedBall x (r : ℝ)

/-- For any `x₀ ∈ A`, the Hausdorff distance from `A` to the closed ball centered at `x₀` of
radius `diam A / 2` is at most `diam A / 2`. -/
theorem dist_closedBall_diam_half_le [ProperSpace E] (A : NonemptyCompacts E) {x₀ : E}
    (hx₀ : x₀ ∈ A) :
    dist A (closedBall x₀ ⟨Metric.diam (A : Set E) / 2,
      div_nonneg Metric.diam_nonneg zero_le_two⟩) ≤ Metric.diam (A : Set E) / 2 := by
  set d : ℝ := Metric.diam (A : Set E)
  set r : ℝ≥0 := ⟨d / 2, div_nonneg Metric.diam_nonneg zero_le_two⟩
  refine (dist_le_iff_exists r.coe_nonneg).mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · by_cases hle : dist a x₀ ≤ d / 2
    · exact ⟨a, hle, by rw [dist_self]; exact r.coe_nonneg⟩
    · push Not at hle
      have hpos : 0 < ‖a - x₀‖ := by
        rw [← dist_eq_norm]; exact lt_of_le_of_lt r.coe_nonneg hle
      have hax_le : ‖a - x₀‖ ≤ d := by
        rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem A.isCompact.isBounded ha hx₀
      let t : ℝ := (d / 2) / ‖a - x₀‖
      let b : E := x₀ + t • (a - x₀)
      have ht_nonneg : 0 ≤ t := div_nonneg r.coe_nonneg hpos.le
      have hb_mem : b ∈ closedBall x₀ r := by
        change dist b x₀ ≤ d / 2
        rw [dist_eq_norm, show b - x₀ = t • (a - x₀) by simp [b], norm_smul, Real.norm_eq_abs,
          abs_of_nonneg ht_nonneg]
        simp only [t, div_mul_cancel₀ _ hpos.ne', le_rfl]
      refine ⟨b, hb_mem, ?_⟩
      have hab : a - b = (1 - t) • (a - x₀) := by
        simp only [b]; rw [sub_smul, one_smul]; abel
      have ht_le : t ≤ 1 := (div_le_one hpos).mpr (by rw [← dist_eq_norm]; exact hle.le)
      change dist a b ≤ d / 2
      rw [dist_eq_norm, hab, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht_le),
        sub_mul, one_mul]
      simp only [t, div_mul_cancel₀ _ hpos.ne']
      linarith
  · exact ⟨x₀, hx₀, by rw [dist_comm]; exact hb⟩

/-- The closed-ball operator `(x, r) ↦ NonemptyCompacts.closedBall x r` is continuous on
`E × ℝ≥0` for any proper real normed space `E`. -/
@[continuity, fun_prop]
theorem continuous_closedBall [ProperSpace E] :
    Continuous (fun p : E × ℝ≥0 ↦ closedBall p.1 p.2) := by
  have hdist_le : ∀ (x y : E) (r s : ℝ≥0),
      dist (closedBall x r) (closedBall y s) ≤ dist x y + dist r s := by
    have hdir : ∀ (x y : E) (r s : ℝ≥0) (a : E), a ∈ closedBall x r →
        ∃ b ∈ closedBall y s, dist a b ≤ dist x y + dist r s := by
      intro x y r s a ha
      change dist a x ≤ (r : ℝ) at ha
      let v : E := a - x
      have hv_le : ‖v‖ ≤ (r : ℝ) := by simpa [v, dist_eq_norm] using ha
      by_cases hvs : ‖v‖ ≤ (s : ℝ)
      · refine ⟨y + v, ?_, ?_⟩
        · change dist (y + v) y ≤ (s : ℝ)
          simpa [dist_eq_norm] using hvs
        · have hab : a - (y + v) = x - y := by simp only [v]; abel
          rw [dist_eq_norm, hab, ← dist_eq_norm]
          exact le_add_of_nonneg_right dist_nonneg
      · push Not at hvs
        have hv_pos : 0 < ‖v‖ := lt_of_le_of_lt s.coe_nonneg hvs
        let t : ℝ := (s : ℝ) / ‖v‖
        refine ⟨y + t • v, ?_, ?_⟩
        · change dist (y + t • v) y ≤ (s : ℝ)
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg s.coe_nonneg hv_pos.le), div_mul_cancel₀ _ hv_pos.ne']
        · have hab : a - (y + t • v) = (x - y) + (1 - t) • v := by
            simp only [v]; rw [sub_smul, one_smul]; abel
          have ht_le : t ≤ 1 := (div_le_one hv_pos).mpr hvs.le
          calc dist a (y + t • v) = ‖(x - y) + (1 - t) • v‖ := by rw [dist_eq_norm, hab]
            _ ≤ ‖x - y‖ + ‖(1 - t) • v‖ := norm_add_le _ _
            _ = dist x y + (‖v‖ - (s : ℝ)) := by
                rw [← dist_eq_norm, norm_smul, Real.norm_eq_abs,
                  abs_of_nonneg (sub_nonneg.mpr ht_le), sub_mul, one_mul,
                  div_mul_cancel₀ _ hv_pos.ne']
            _ ≤ dist x y + |(r : ℝ) - (s : ℝ)| := by
                have h1 : ‖v‖ - (s : ℝ) ≤ (r : ℝ) - (s : ℝ) := sub_le_sub_right hv_le _
                gcongr
                exact h1.trans (le_abs_self _)
            _ = dist x y + dist r s := by rw [NNReal.dist_eq]
    intro x y r s
    refine (dist_le_iff_exists (add_nonneg dist_nonneg dist_nonneg)).mpr
      ⟨hdir x y r s, fun b hb ↦ ?_⟩
    obtain ⟨a, ha, hba⟩ := hdir y x s r b hb
    exact ⟨a, ha, by rwa [dist_comm b a, dist_comm y x, dist_comm s r] at hba⟩
  rw [Metric.continuous_iff]
  rintro ⟨x, r⟩ ε hε
  refine ⟨ε / 2, half_pos hε, fun ⟨y, s⟩ h ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at h
  calc dist (closedBall y s) (closedBall x r)
      ≤ dist y x + dist s r := hdist_le y x s r
    _ < ε / 2 + ε / 2 := add_lt_add h.1 h.2
    _ = ε := add_halves ε

end NormedCompat

end TopologicalSpace.NonemptyCompacts

open scoped TopologicalSpace.NonemptyCompacts

namespace Papers.arxiv_2306_02041

/-! ### Part 1: Translations and Finite Nonempty Unions on `NonemptyCompacts` -/

namespace CompactsOps

section VAdd
variable {E : Type*} [TopologicalSpace E] [Add E] [ContinuousAdd E]

/-- Translate a nonempty compact set `A` on the left by a vector `v : E`. -/
def vadd (v : E) (A : NonemptyCompacts E) : NonemptyCompacts E :=
  A.map (v + ·) (continuous_const.add continuous_id)

theorem vadd_def (v : E) (A : NonemptyCompacts E) :
    CompactsOps.vadd v A = A.map (v + ·) (continuous_const.add continuous_id) := rfl

@[simp, grind =] theorem coe_vadd (v : E) (A : NonemptyCompacts E) :
    (CompactsOps.vadd v A : Set E) = (v + ·) '' (A : Set E) := rfl

@[simp, grind =] theorem mem_vadd {v : E} {A : NonemptyCompacts E} {x : E} :
    x ∈ CompactsOps.vadd v A ↔ ∃ a ∈ A, v + a = x := Set.mem_image _ _ _
end VAdd

section VAddMonoid
variable {E : Type*} [TopologicalSpace E] [AddMonoid E] [ContinuousAdd E]

@[simp, grind =] theorem vadd_zero (A : NonemptyCompacts E) :
    CompactsOps.vadd (0 : E) A = A := by ext x; simp

theorem vadd_vadd (u v : E) (A : NonemptyCompacts E) :
    CompactsOps.vadd u (CompactsOps.vadd v A) = CompactsOps.vadd (u + v) A := by
  ext x; simp [Set.image_image, add_assoc]
end VAddMonoid

section VAddNormed
variable {E : Type*} [NormedAddCommGroup E]

/-- Translation `CompactsOps.vadd v A` coincides with pushforward along
`IsometryEquiv.addLeft v`. -/
theorem vadd_eq_map_isometryEquiv (v : E) (A : NonemptyCompacts E) :
    CompactsOps.vadd v A = A.map (IsometryEquiv.addLeft v) (IsometryEquiv.addLeft v).continuous :=
  rfl

/-- Hausdorff distance is invariant under left translation on `NonemptyCompacts E`. -/
@[simp, grind =] theorem dist_vadd_left (v : E) (A B : NonemptyCompacts E) :
    dist (CompactsOps.vadd v A) (CompactsOps.vadd v B) = dist A B :=
  (NonemptyCompacts.isometry_map (isometry_add_left v)).dist_eq A B

/-- Diameter is invariant under left translation on `NonemptyCompacts E`. -/
@[grind =] theorem diam_vadd (v : E) (A : NonemptyCompacts E) :
    Metric.diam (CompactsOps.vadd v A : Set E) = Metric.diam (A : Set E) :=
  NonemptyCompacts.diam_map_isometry (isometry_add_left v) A
end VAddNormed

section UnionFin
variable {E : Type*} [TopologicalSpace E]

private lemma coe_sup'_finset {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (C : ι → NonemptyCompacts E) :
    ((s.sup' hs C : NonemptyCompacts E) : Set E) = ⋃ i ∈ s, (C i : Set E) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i t hit hne ih => simp [Finset.sup'_cons hne, ih]

/-- Finite union of a nonempty indexed family `C : Fin (k + 1) → NonemptyCompacts E`. -/
def unionFin {k : ℕ} (C : Fin (k + 1) → NonemptyCompacts E) : NonemptyCompacts E :=
  Finset.univ.sup' Finset.univ_nonempty C

theorem unionFin_def {k : ℕ} (C : Fin (k + 1) → NonemptyCompacts E) :
    unionFin C = Finset.univ.sup' Finset.univ_nonempty C := rfl

@[simp, grind =] theorem coe_unionFin {k : ℕ} (C : Fin (k + 1) → NonemptyCompacts E) :
    (unionFin C : Set E) = ⋃ i, (C i : Set E) := by
  rw [unionFin_def, coe_sup'_finset]; simp

@[simp, grind =] theorem mem_unionFin {k : ℕ} {C : Fin (k + 1) → NonemptyCompacts E} {x : E} :
    x ∈ unionFin C ↔ ∃ i, x ∈ C i := by
  rw [← SetLike.mem_coe, coe_unionFin, Set.mem_iUnion]; rfl

/-- Every member `C i` is contained in `unionFin C`. -/
theorem subset_unionFin {k : ℕ} (C : Fin (k + 1) → NonemptyCompacts E) (i : Fin (k + 1)) :
    (C i : Set E) ⊆ (unionFin C : Set E) :=
  fun _ hx ↦ mem_unionFin.mpr ⟨i, hx⟩
end UnionFin

end CompactsOps

/-! ### Part 2: Isometries on Finite-Dimensional Real Inner Product Spaces -/

namespace ConvexityMeasure

section IsometryAffine
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every self-isometry `f : E → E` of a finite-dimensional real inner product space upgrades to an
affine isometry equivalence `E ≃ᵃⁱ[ℝ] E`. -/
noncomputable def isometryToAffineEquiv {f : E → E} (hf : Isometry f) : E ≃ᵃⁱ[ℝ] E :=
  let g : E → E := fun x ↦ f x - f 0
  have hnorm : ∀ x, ‖g x‖ = ‖x‖ := fun x ↦ by
    dsimp only [g]; rw [← dist_eq_norm, hf.dist_eq, dist_zero_right]
  have hinner : ∀ x y, ⟪g x, g y⟫ = ⟪x, y⟫ := fun x y ↦ by
    have hxy : ‖g x - g y‖ = ‖x - y‖ := by
      dsimp only [g]; rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hf.dist_eq, dist_eq_norm]
    have hsq : ‖g x - g y‖ ^ 2 = ‖x - y‖ ^ 2 := congrArg (· ^ 2) hxy
    rw [norm_sub_sq_real (g x) (g y), norm_sub_sq_real x y, hnorm x, hnorm y] at hsq
    linarith
  have hadd : ∀ x y, g (x + y) = g x + g y := fun x y ↦ by
    have h0 : ⟪g (x + y) - (g x + g y), g (x + y) - (g x + g y)⟫ = 0 := by
      simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hinner]; ring
    rw [real_inner_self_eq_norm_mul_norm] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (mul_self_eq_zero.mp h0))
  have hsmul : ∀ (c : ℝ) (x : E), g (c • x) = c • g x := fun c x ↦ by
    have h0 : ⟪g (c • x) - c • g x, g (c • x) - c • g x⟫ = 0 := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hinner]
      ring
    rw [real_inner_self_eq_norm_mul_norm] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (mul_self_eq_zero.mp h0))
  let L : E →ₗ[ℝ] E := { toFun := g, map_add' := hadd, map_smul' := hsmul }
  have hinj : Function.Injective L := fun x y hxy ↦ by
    have hd : dist (f x) (f y) = 0 := by
      rw [dist_eq_norm, show f x - f y = L x - L y by simp [L, g], hxy, sub_self, norm_zero]
    exact dist_eq_zero.mp ((hf.dist_eq x y).symm.trans hd)
  let L_iso : E ≃ₗᵢ[ℝ] E :=
    { LinearEquiv.ofBijective L ⟨hinj, LinearMap.surjective_of_injective hinj⟩ with
      norm_map' := hnorm }
  AffineIsometryEquiv.mk' f L_iso 0 fun x ↦ by change f x = (f (x - 0) - f 0) + f 0; simp

@[simp, grind =] theorem isometryToAffineEquiv_apply {f : E → E} (hf : Isometry f) (x : E) :
    isometryToAffineEquiv hf x = f x := rfl

theorem coe_isometryToAffineEquiv {f : E → E} (hf : Isometry f) :
    (isometryToAffineEquiv hf : E → E) = f := rfl

/-- Image of a convex set under an isometry `f : E → E` of a finite-dimensional real inner product
space is convex. -/
theorem isometry_convex_image {f : E → E} (hf : Isometry f) {s : Set E} (hs : Convex ℝ s) :
    Convex ℝ (f '' s) :=
  coe_isometryToAffineEquiv hf ▸ hs.affine_image (isometryToAffineEquiv hf).toAffineMap

/-- Convexity of `f '' s` is equivalent to convexity of `s` for any self-isometry `f : E → E`. -/
theorem isometry_convex_image_iff {f : E → E} (hf : Isometry f) {s : Set E} :
    Convex ℝ (f '' s) ↔ Convex ℝ s := by
  refine ⟨fun h ↦ ?_, isometry_convex_image hf⟩
  let e := isometryToAffineEquiv hf
  have hs : s = e.symm '' (e '' s) := by ext x; simp
  rw [← coe_isometryToAffineEquiv hf] at h
  exact hs ▸ isometry_convex_image e.symm.isometry h

/-- Self-isometries of a finite-dimensional real inner product space commute with `convexHull ℝ`. -/
theorem isometry_convexHull_image {f : E → E} (hf : Isometry f) (s : Set E) :
    convexHull ℝ (f '' s) = f '' convexHull ℝ s := by
  rw [← coe_isometryToAffineEquiv hf]
  exact ((isometryToAffineEquiv hf).toAffineMap.image_convexHull s).symm
end IsometryAffine

section IsometryMeasure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Every self-isometry `f : E → E` of a finite-dimensional real inner product space preserves any
additive Haar volume measure. -/
theorem isometry_measurePreserving {f : E → E} (hf : Isometry f) :
    MeasurePreserving f volume volume := by
  let e := isometryToAffineEquiv hf
  let b := (stdOrthonormalBasis ℝ E).toBasis
  have hmp_inner : MeasurePreserving e b.addHaar b.addHaar := by
    let mInner : MeasureSpace E := { volume := b.addHaar }
    exact @AffineIsometryEquiv.measurePreserving E _ _ _ _ _ E _ _ _ _ _ e
  have hvol : (volume : Measure E) = volume (b.parallelepiped : Set E) • b.addHaar := by
    rw [Module.Basis.addHaar_def]
    exact Measure.addHaarMeasure_unique volume b.parallelepiped
  refine ⟨hf.continuous.measurable, ?_⟩
  rw [← coe_isometryToAffineEquiv hf]
  conv_lhs => rw [hvol]
  conv_rhs => rw [hvol]
  rw [Measure.map_smul _ e.continuous.measurable.aemeasurable, hmp_inner.map_eq]

/-- Every self-isometry `f : E → E` of a finite-dimensional real inner product space preserves the
volume of every subset `s : Set E`. -/
theorem isometry_volume_image {f : E → E} (hf : Isometry f) (s : Set E) :
    volume (f '' s) = volume s := by
  let φ : E ≃ᵐ E := (isometryToAffineEquiv hf).toHomeomorph.toMeasurableEquiv
  have hφ : (φ : E → E) = f := rfl
  have hmap : volume.map φ = volume := by rw [hφ]; exact (isometry_measurePreserving hf).map_eq
  calc volume (f '' s) = (volume.map φ) (f '' s) := by rw [hmap]
    _ = volume (φ ⁻¹' (f '' s)) := MeasurableEquiv.map_apply φ (f '' s)
    _ = volume s := by rw [hφ, Set.preimage_image_eq s hf.injective]

/-- Every self-isometry `f : E → E` preserves the real-valued volume `volume.real`. -/
theorem isometry_volumeReal_image {f : E → E} (hf : Isometry f) (s : Set E) :
    volume.real (f '' s) = volume.real s := by
  simp only [Measure.real, isometry_volume_image hf]
end IsometryMeasure

end ConvexityMeasure

/-! ### Part 3: Convex-Hull Operator on `NonemptyCompacts` and `NontrivialCompacts` Carrier -/

namespace CompactsOps

section ConvexHullTVS
variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  [Module ℝ E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]

/-- Convex hull of `A : NonemptyCompacts E` packaged as an element of `NonemptyCompacts E`. -/
def convexHullCompacts (A : NonemptyCompacts E) : NonemptyCompacts E :=
  A.convexHullBody.toNonemptyCompacts

theorem convexHullCompacts_def (A : NonemptyCompacts E) :
    CompactsOps.convexHullCompacts A = A.convexHullBody.toNonemptyCompacts := rfl

@[simp, grind =] theorem coe_convexHullCompacts (A : NonemptyCompacts E) :
    (CompactsOps.convexHullCompacts A : Set E) = convexHull ℝ (A : Set E) := rfl

@[simp, grind =] theorem mem_convexHullCompacts {A : NonemptyCompacts E} {x : E} :
    x ∈ CompactsOps.convexHullCompacts A ↔ x ∈ convexHull ℝ (A : Set E) := Iff.rfl

/-- Every nonempty compact set is contained in its compact convex hull. -/
theorem subset_convexHullCompacts (A : NonemptyCompacts E) :
    (A : Set E) ⊆ (CompactsOps.convexHullCompacts A : Set E) := subset_convexHull ℝ (A : Set E)

/-- The compact convex hull `CompactsOps.convexHullCompacts A` is convex over `ℝ`. -/
theorem convex_convexHullCompacts (A : NonemptyCompacts E) :
    Convex ℝ (CompactsOps.convexHullCompacts A : Set E) := convex_convexHull ℝ (A : Set E)

/-- `CompactsOps.convexHullCompacts A = A` if and only if `A` is convex over `ℝ`. -/
theorem convexHullCompacts_eq_self_iff (A : NonemptyCompacts E) :
    CompactsOps.convexHullCompacts A = A ↔ Convex ℝ (A : Set E) := by
  rw [← SetLike.coe_set_eq, coe_convexHullCompacts]
  exact ⟨fun h ↦ h ▸ convex_convexHull ℝ (A : Set E), Convex.convexHull_eq⟩

/-- `convexHullCompacts` commutes with scalar dilation `c • A`. -/
theorem convexHullCompacts_smul (c : ℝ) (A : NonemptyCompacts E) :
    CompactsOps.convexHullCompacts (c • A) = c • CompactsOps.convexHullCompacts A := by
  apply NonemptyCompacts.ext
  exact ((LinearMap.lsmul ℝ E c).image_convexHull (A : Set E)).symm

/-- `convexHullCompacts` commutes with left translation `CompactsOps.vadd v A`. -/
theorem convexHullCompacts_vadd (v : E) (A : NonemptyCompacts E) :
    CompactsOps.convexHullCompacts (CompactsOps.vadd v A) = CompactsOps.vadd v
        (CompactsOps.convexHullCompacts A) := by
  apply NonemptyCompacts.ext
  exact ((AffineEquiv.constVAdd ℝ E v).toAffineMap.image_convexHull (A : Set E)).symm
end ConvexHullTVS

section ConvexHullNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Taking `convexHullCompacts` does not increase Hausdorff distance. -/
theorem dist_convexHullCompacts_le (A B : NonemptyCompacts E) :
    dist (CompactsOps.convexHullCompacts A) (CompactsOps.convexHullCompacts B) ≤ dist A B := by
  rw [convexHullCompacts_def, convexHullCompacts_def, ConvexBody.dist_toNonemptyCompacts]
  exact A.dist_convexHullBody_le B

/-- `convexHullCompacts` is `1`-Lipschitz on `NonemptyCompacts E`. -/
theorem lipschitzWith_one_convexHullCompacts : LipschitzWith 1 (convexHullCompacts (E := E)) :=
  LipschitzWith.of_dist_le_mul fun A B ↦ by
    simpa only [NNReal.coe_one, one_mul] using CompactsOps.dist_convexHullCompacts_le A B

/-- `convexHullCompacts` is continuous with respect to the Hausdorff metric. -/
@[continuity, fun_prop] theorem continuous_convexHullCompacts :
    Continuous (convexHullCompacts (E := E)) :=
  lipschitzWith_one_convexHullCompacts.continuous

/-- `convexHullCompacts` commutes with pushforward along any isometric equivalence `f : E ≃ᵢ F`. -/
theorem convexHullCompacts_map_isometryEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (f : E ≃ᵢ F) (A : NonemptyCompacts E) :
    CompactsOps.convexHullCompacts (A.map f f.continuous) = (CompactsOps.convexHullCompacts A).map
        f f.continuous := by
  apply NonemptyCompacts.ext
  exact (f.toRealAffineIsometryEquiv.toAffineMap.image_convexHull (A : Set E)).symm
end ConvexHullNormed

section ConvexHullInner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `convexHullCompacts` commutes with pushforward along any self-isometry `f : E → E` in finite
dimensions. -/
theorem convexHullCompacts_map_isometry {f : E → E} (hf : Isometry f) (A : NonemptyCompacts E) :
    CompactsOps.convexHullCompacts (A.map f hf.continuous) = (CompactsOps.convexHullCompacts A).map
        f hf.continuous := by
  apply NonemptyCompacts.ext
  simp only [coe_convexHullCompacts, NonemptyCompacts.coe_map,
    ConvexityMeasure.isometry_convexHull_image hf]
end ConvexHullInner

end CompactsOps

namespace ConvexityMeasure

/-- The subspace $\mathbf{C}'(E)$ of non-point (nontrivial) nonempty compact subsets of $E$. -/
abbrev NontrivialCompacts (E : Type*) [TopologicalSpace E] :=
  {A : TopologicalSpace.NonemptyCompacts E // (A : Set E).Nontrivial}

namespace NontrivialCompacts

section Topological
variable {E : Type*} [TopologicalSpace E]

/-- Every `A : NontrivialCompacts E` has nonempty underlying set. -/
theorem nonempty (A : NontrivialCompacts E) : (A.1 : Set E).Nonempty := A.1.nonempty

/-- Every `A : NontrivialCompacts E` has compact underlying set. -/
theorem isCompact (A : NontrivialCompacts E) : IsCompact (A.1 : Set E) := A.1.isCompact

/-- Every `A : NontrivialCompacts E` has nontrivial underlying set. -/
theorem nontrivial (A : NontrivialCompacts E) : (A.1 : Set E).Nontrivial := A.2

/-- In a Hausdorff space, every `A : NontrivialCompacts E` is closed. -/
theorem isClosed [T2Space E] (A : NontrivialCompacts E) : IsClosed (A.1 : Set E) :=
  A.1.isCompact.isClosed

/-- In a Hausdorff space with measurable open sets, every `A : NontrivialCompacts E` is measurable.
-/
theorem measurableSet [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (A : NontrivialCompacts E) : MeasurableSet (A.1 : Set E) := A.isClosed.measurableSet
end Topological

section Metric
variable {E F : Type*} [MetricSpace E] [MetricSpace F]

/-- Every `A : NontrivialCompacts E` in a metric space has strictly positive diameter. -/
theorem diam_pos (A : NontrivialCompacts E) : 0 < Metric.diam (A.1 : Set E) :=
  (NonemptyCompacts.diam_pos_iff_nontrivial A.1).mpr A.2

/-- Pushforward of `A : NontrivialCompacts E` along an isometry `f : E → F`. -/
def mapIsometry {f : E → F} (hf : Isometry f) (A : NontrivialCompacts E) : NontrivialCompacts F :=
  ⟨A.1.map f hf.continuous, A.2.image hf.injective⟩

theorem mapIsometry_def {f : E → F} (hf : Isometry f) (A : NontrivialCompacts E) :
    A.mapIsometry hf = ⟨A.1.map f hf.continuous, A.2.image hf.injective⟩ := rfl

@[simp, grind =] theorem val_mapIsometry {f : E → F} (hf : Isometry f) (A : NontrivialCompacts E) :
    (A.mapIsometry hf).1 = A.1.map f hf.continuous := rfl

/-- `NontrivialCompacts.mapIsometry hf` is an isometry for the Hausdorff metric. -/
theorem isometry_mapIsometry {f : E → F} (hf : Isometry f) : Isometry (mapIsometry hf) :=
  fun A B ↦ NonemptyCompacts.isometry_map hf A.1 B.1
end Metric

section NormedGroup
variable {E : Type*} [NormedAddCommGroup E]

/-- Left translation `A.vadd v` on `NontrivialCompacts E`. -/
def vadd (v : E) (A : NontrivialCompacts E) : NontrivialCompacts E :=
  ⟨CompactsOps.vadd v A.1, A.2.image (add_right_injective v)⟩

theorem vadd_def (v : E) (A : NontrivialCompacts E) :
    A.vadd v = ⟨CompactsOps.vadd v A.1, A.2.image (add_right_injective v)⟩ := rfl

@[simp, grind =] theorem val_vadd (v : E) (A : NontrivialCompacts E) :
    (A.vadd v).1 = CompactsOps.vadd v A.1 := rfl

@[simp, grind =] theorem dist_vadd_left (v : E) (A B : NontrivialCompacts E) :
    dist (A.vadd v) (B.vadd v) = dist A B := CompactsOps.dist_vadd_left v A.1 B.1
end NormedGroup

section NormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nonzero scalar dilation `c • A` (`c ≠ 0`) on `NontrivialCompacts E`. -/
def smul (c : ℝ) (hc : c ≠ 0) (A : NontrivialCompacts E) : NontrivialCompacts E :=
  ⟨c • A.1, A.2.image (MulAction.injective₀ hc)⟩

theorem smul_def (c : ℝ) (hc : c ≠ 0) (A : NontrivialCompacts E) :
    A.smul c hc = ⟨c • A.1, A.2.image (MulAction.injective₀ hc)⟩ := rfl

@[simp, grind =] theorem val_smul (c : ℝ) (hc : c ≠ 0) (A : NontrivialCompacts E) :
    (A.smul c hc).1 = c • A.1 := rfl

theorem dist_smul (c : ℝ) (hc : c ≠ 0) (A B : NontrivialCompacts E) :
    dist (A.smul c hc) (B.smul c hc) = |c| * dist A B :=
  NonemptyCompacts.dist_smul c A.1 B.1
end NormedSpace

end NontrivialCompacts

/-! ### Part 4: Convexity Measure Axioms and Remoteness Stability -/

private lemma exists_seq_tendsto_zero_iff_forall_pos {X : Type*} {f : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    (∃ u : ℕ → X, Tendsto (fun n ↦ f (u n)) atTop (𝓝 0)) ↔ ∀ ε > 0, ∃ x : X, f x < ε := by
  constructor
  · rintro ⟨u, hu⟩ ε hε
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hu ε hε
    have hnn := hn n le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf (u n))] at hnn
    exact ⟨u n, hnn⟩
  · intro h
    choose u hu using fun n : ℕ ↦ h (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨u, squeeze_zero (fun n ↦ hf (u n)) (fun n ↦ (hu n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat⟩

section TopologicalAxioms
variable {E : Type*} [TopologicalSpace E]

/-- **Standardisation 1** on `NonemptyCompacts E`: `m` takes values in `[0, 1]`. -/
def IsStandardisedOne (m : NonemptyCompacts E → ℝ) : Prop :=
  ∀ A : NonemptyCompacts E, 0 ≤ m A ∧ m A ≤ 1
theorem isStandardisedOne_def (m : NonemptyCompacts E → ℝ) :
    IsStandardisedOne m = (∀ A : NonemptyCompacts E, 0 ≤ m A ∧ m A ≤ 1) := rfl
@[grind =] theorem isStandardisedOne_iff {m : NonemptyCompacts E → ℝ} :
    IsStandardisedOne m ↔ ∀ A : NonemptyCompacts E, 0 ≤ m A ∧ m A ≤ 1 := Iff.rfl

/-- **Proximity** on `NonemptyCompacts E`: `∃ A : ℕ → NonemptyCompacts E` with `m (A n) → 0`. -/
def HasProximity (m : NonemptyCompacts E → ℝ) : Prop :=
  ∃ A : ℕ → NonemptyCompacts E, Tendsto (fun n ↦ m (A n)) atTop (𝓝 0)
theorem hasProximity_def (m : NonemptyCompacts E → ℝ) :
    HasProximity m = (∃ A : ℕ → NonemptyCompacts E, Tendsto (fun n ↦ m (A n)) atTop (𝓝 0)) := rfl
@[grind =] theorem hasProximity_iff {m : NonemptyCompacts E → ℝ} :
    HasProximity m ↔ ∃ A : ℕ → NonemptyCompacts E, Tendsto (fun n ↦ m (A n)) atTop (𝓝 0) := Iff.rfl

/-- Under `IsStandardisedOne m`, `HasProximity m` holds iff `m` takes arbitrarily small values. -/
theorem hasProximity_iff_forall_pos {m : NonemptyCompacts E → ℝ} (h1 : IsStandardisedOne m) :
    HasProximity m ↔ ∀ ε > 0, ∃ A : NonemptyCompacts E, m A < ε :=
  exists_seq_tendsto_zero_iff_forall_pos fun A ↦ (h1 A).1

/-- **Standardisation 1** on `NontrivialCompacts E`: `m` takes values in `[0, 1]`. -/
def IsStandardisedOneNontrivial (m : NontrivialCompacts E → ℝ) : Prop :=
  ∀ A : NontrivialCompacts E, 0 ≤ m A ∧ m A ≤ 1
theorem isStandardisedOneNontrivial_def (m : NontrivialCompacts E → ℝ) :
    IsStandardisedOneNontrivial m = (∀ A : NontrivialCompacts E, 0 ≤ m A ∧ m A ≤ 1) := rfl
@[grind =] theorem isStandardisedOneNontrivial_iff {m : NontrivialCompacts E → ℝ} :
    IsStandardisedOneNontrivial m ↔ ∀ A : NontrivialCompacts E, 0 ≤ m A ∧ m A ≤ 1 := Iff.rfl

/-- Restricting `IsStandardisedOne` to `NontrivialCompacts E` gives `IsStandardisedOneNontrivial`.
-/
theorem IsStandardisedOne.nontrivial {m : NonemptyCompacts E → ℝ} (hm : IsStandardisedOne m) :
    IsStandardisedOneNontrivial (fun A : NontrivialCompacts E ↦ m A.1) := fun A ↦ hm A.1

/-- **Proximity** on `NontrivialCompacts E`: `∃ A : ℕ → NontrivialCompacts E` with `m (A n) → 0`. -/
def HasProximityNontrivial (m : NontrivialCompacts E → ℝ) : Prop :=
  ∃ A : ℕ → NontrivialCompacts E, Tendsto (fun n ↦ m (A n)) atTop (𝓝 0)
theorem hasProximityNontrivial_def (m : NontrivialCompacts E → ℝ) :
    HasProximityNontrivial m =
      (∃ A : ℕ → NontrivialCompacts E, Tendsto (fun n ↦ m (A n)) atTop (𝓝 0)) := rfl
@[grind =] theorem hasProximityNontrivial_iff {m : NontrivialCompacts E → ℝ} :
    HasProximityNontrivial m ↔
      ∃ A : ℕ → NontrivialCompacts E, Tendsto (fun n ↦ m (A n)) atTop (𝓝 0) := Iff.rfl

/-- Under `IsStandardisedOneNontrivial m`, `HasProximityNontrivial m` holds iff `m` takes
arbitrarily small values. -/
theorem hasProximityNontrivial_iff_forall_pos {m : NontrivialCompacts E → ℝ}
    (h1 : IsStandardisedOneNontrivial m) :
    HasProximityNontrivial m ↔ ∀ ε > 0, ∃ A : NontrivialCompacts E, m A < ε :=
  exists_seq_tendsto_zero_iff_forall_pos fun A ↦ (h1 A).1
end TopologicalAxioms

section MetricAxioms
variable {E : Type*} [MetricSpace E]

/-- **Isometry invariance** on `NonemptyCompacts E` under all `f : E ≃ᵢ E`. -/
def IsIsometryInvariant (m : NonemptyCompacts E → ℝ) : Prop :=
  ∀ (A : NonemptyCompacts E) (f : E ≃ᵢ E), m (A.map f f.continuous) = m A
theorem isIsometryInvariant_def (m : NonemptyCompacts E → ℝ) :
    IsIsometryInvariant m =
      (∀ (A : NonemptyCompacts E) (f : E ≃ᵢ E), m (A.map f f.continuous) = m A) := rfl
@[grind =] theorem isIsometryInvariant_iff {m : NonemptyCompacts E → ℝ} :
    IsIsometryInvariant m ↔
      ∀ (A : NonemptyCompacts E) (f : E ≃ᵢ E), m (A.map f f.continuous) = m A := Iff.rfl

/-- **Isometry invariance** on `NontrivialCompacts E` under all `f : E ≃ᵢ E`. -/
def IsIsometryInvariantNontrivial (m : NontrivialCompacts E → ℝ) : Prop :=
  ∀ (A : NontrivialCompacts E) (f : E ≃ᵢ E), m (A.mapIsometry f.isometry) = m A
theorem isIsometryInvariantNontrivial_def (m : NontrivialCompacts E → ℝ) :
    IsIsometryInvariantNontrivial m =
      (∀ (A : NontrivialCompacts E) (f : E ≃ᵢ E), m (A.mapIsometry f.isometry) = m A) := rfl
@[grind =] theorem isIsometryInvariantNontrivial_iff {m : NontrivialCompacts E → ℝ} :
    IsIsometryInvariantNontrivial m ↔
      ∀ (A : NontrivialCompacts E) (f : E ≃ᵢ E), m (A.mapIsometry f.isometry) = m A := Iff.rfl

/-- Restricting `IsIsometryInvariant` to `NontrivialCompacts E`. -/
theorem IsIsometryInvariant.nontrivial {m : NonemptyCompacts E → ℝ} (hm : IsIsometryInvariant m) :
    IsIsometryInvariantNontrivial (fun A : NontrivialCompacts E ↦ m A.1) := fun A f ↦ hm A.1 f
end MetricAxioms

section NormedGroupAxioms
variable {E : Type*} [NormedAddCommGroup E]

/-- **Translation invariance** on `NonemptyCompacts E`: `m (CompactsOps.vadd v A) = m A` for all `v
    : E`. -/
def IsTranslationInvariant (m : NonemptyCompacts E → ℝ) : Prop :=
  ∀ (A : NonemptyCompacts E) (v : E), m (CompactsOps.vadd v A) = m A
theorem isTranslationInvariant_def (m : NonemptyCompacts E → ℝ) :
    IsTranslationInvariant m = (∀ (A : NonemptyCompacts E) (v : E), m (CompactsOps.vadd v A) = m A)
        := rfl
@[grind =] theorem isTranslationInvariant_iff {m : NonemptyCompacts E → ℝ} :
    IsTranslationInvariant m ↔ ∀ (A : NonemptyCompacts E) (v : E), m (CompactsOps.vadd v A) = m A
        := Iff.rfl

/-- Isometry invariance implies translation invariance on `NonemptyCompacts E`. -/
theorem IsIsometryInvariant.isTranslationInvariant {m : NonemptyCompacts E → ℝ}
    (hm : IsIsometryInvariant m) : IsTranslationInvariant m := fun A v ↦ by
  rw [CompactsOps.vadd_eq_map_isometryEquiv]
  exact hm A (IsometryEquiv.addLeft v)

/-- **Translation invariance** on `NontrivialCompacts E`: `m (A.vadd v) = m A` for all `v : E`. -/
def IsTranslationInvariantNontrivial (m : NontrivialCompacts E → ℝ) : Prop :=
  ∀ (A : NontrivialCompacts E) (v : E), m (A.vadd v) = m A
theorem isTranslationInvariantNontrivial_def (m : NontrivialCompacts E → ℝ) :
    IsTranslationInvariantNontrivial m =
      (∀ (A : NontrivialCompacts E) (v : E), m (A.vadd v) = m A) := rfl
@[grind =] theorem isTranslationInvariantNontrivial_iff {m : NontrivialCompacts E → ℝ} :
    IsTranslationInvariantNontrivial m ↔
      ∀ (A : NontrivialCompacts E) (v : E), m (A.vadd v) = m A := Iff.rfl

/-- Isometry invariance implies translation invariance on `NontrivialCompacts E`. -/
theorem IsIsometryInvariantNontrivial.isTranslationInvariant {m : NontrivialCompacts E → ℝ}
    (hm : IsIsometryInvariantNontrivial m) : IsTranslationInvariantNontrivial m :=
  fun A v ↦ hm A (IsometryEquiv.addLeft v)

/-- **Remoteness stability** on a domain `S : Set (NonemptyCompacts E)`. -/
def IsRemotelyStableOn (S : Set (NonemptyCompacts E)) (m : NonemptyCompacts E → ℝ) : Prop :=
  ∀ {k : ℕ} (C : Fin (k + 1) → NonemptyCompacts E),
    (∀ i, IsConnected (C i : Set E)) →
    ∃ R > 0, ∃ c : ℝ, ∀ v : Fin (k + 1) → E,
      CompactsOps.unionFin (fun i ↦ CompactsOps.vadd (v i) (C i)) ∈ S →
      (∀ i j, i ≠ j → R ≤ dist (v i) (v j)) →
      m (CompactsOps.unionFin (fun i ↦ CompactsOps.vadd (v i) (C i))) = c
theorem isRemotelyStableOn_def (S : Set (NonemptyCompacts E)) (m : NonemptyCompacts E → ℝ) :
    IsRemotelyStableOn S m =
      (∀ {k : ℕ} (C : Fin (k + 1) → NonemptyCompacts E),
        (∀ i, IsConnected (C i : Set E)) →
        ∃ R > 0, ∃ c : ℝ, ∀ v : Fin (k + 1) → E,
          CompactsOps.unionFin (fun i ↦ CompactsOps.vadd (v i) (C i)) ∈ S →
          (∀ i j, i ≠ j → R ≤ dist (v i) (v j)) →
          m (CompactsOps.unionFin (fun i ↦ CompactsOps.vadd (v i) (C i))) = c) := rfl
@[grind =] theorem isRemotelyStableOn_iff {S : Set (NonemptyCompacts E)}
    {m : NonemptyCompacts E → ℝ} :
    IsRemotelyStableOn S m ↔
      ∀ {k : ℕ} (C : Fin (k + 1) → NonemptyCompacts E),
        (∀ i, IsConnected (C i : Set E)) →
        ∃ R > 0, ∃ c : ℝ, ∀ v : Fin (k + 1) → E,
          CompactsOps.unionFin (fun i ↦ CompactsOps.vadd (v i) (C i)) ∈ S →
          (∀ i j, i ≠ j → R ≤ dist (v i) (v j)) →
          m (CompactsOps.unionFin (fun i ↦ CompactsOps.vadd (v i) (C i))) = c := Iff.rfl

/-- **Remoteness stability** on all of `NonemptyCompacts E`. -/
def IsRemotelyStable (m : NonemptyCompacts E → ℝ) : Prop := IsRemotelyStableOn Set.univ m
theorem isRemotelyStable_def (m : NonemptyCompacts E → ℝ) :
    IsRemotelyStable m = IsRemotelyStableOn Set.univ m := rfl
@[grind =] theorem isRemotelyStable_iff {m : NonemptyCompacts E → ℝ} :
    IsRemotelyStable m ↔
      ∀ {k : ℕ} (C : Fin (k + 1) → NonemptyCompacts E),
        (∀ i, IsConnected (C i : Set E)) →
        ∃ R > 0, ∃ c : ℝ, ∀ v : Fin (k + 1) → E,
          (∀ i j, i ≠ j → R ≤ dist (v i) (v j)) →
          m (CompactsOps.unionFin (fun i ↦ CompactsOps.vadd (v i) (C i))) = c := by
  simp [IsRemotelyStable, IsRemotelyStableOn]

/-- **Remoteness stability** on `NontrivialCompacts E`. -/
def IsRemotelyStableNontrivial (m : NontrivialCompacts E → ℝ) : Prop :=
  ∀ {k : ℕ} (C : Fin (k + 1) → NonemptyCompacts E),
    (∀ i, IsConnected (C i : Set E)) →
    ∃ R > 0, ∃ c : ℝ, ∀ (v : Fin (k + 1) → E)
      (hnt : (CompactsOps.unionFin (fun i ↦ CompactsOps.vadd (v i) (C i)) : Set E).Nontrivial),
      (∀ i j, i ≠ j → R ≤ dist (v i) (v j)) →
      m ⟨CompactsOps.unionFin (fun i ↦ CompactsOps.vadd (v i) (C i)), hnt⟩ = c
theorem isRemotelyStableNontrivial_def (m : NontrivialCompacts E → ℝ) :
    IsRemotelyStableNontrivial m =
      (∀ {k : ℕ} (C : Fin (k + 1) → NonemptyCompacts E),
        (∀ i, IsConnected (C i : Set E)) →
        ∃ R > 0, ∃ c : ℝ, ∀ (v : Fin (k + 1) → E)
          (hnt : (CompactsOps.unionFin (fun i ↦ CompactsOps.vadd (v i) (C i)) : Set E).Nontrivial),
          (∀ i j, i ≠ j → R ≤ dist (v i) (v j)) →
          m ⟨CompactsOps.unionFin (fun i ↦ CompactsOps.vadd (v i) (C i)), hnt⟩ = c) := rfl
@[grind =] theorem isRemotelyStableNontrivial_iff {m : NontrivialCompacts E → ℝ} :
    IsRemotelyStableNontrivial m ↔
      ∀ {k : ℕ} (C : Fin (k + 1) → NonemptyCompacts E),
        (∀ i, IsConnected (C i : Set E)) →
        ∃ R > 0, ∃ c : ℝ, ∀ (v : Fin (k + 1) → E)
          (hnt : (CompactsOps.unionFin (fun i ↦ CompactsOps.vadd (v i) (C i)) : Set E).Nontrivial),
          (∀ i j, i ≠ j → R ≤ dist (v i) (v j)) →
          m ⟨CompactsOps.unionFin (fun i ↦ CompactsOps.vadd (v i) (C i)), hnt⟩ = c := Iff.rfl

theorem isRemotelyStableNontrivial_comp_val_iff {m : NonemptyCompacts E → ℝ} :
    IsRemotelyStableNontrivial (fun A : NontrivialCompacts E ↦ m A.1) ↔
      IsRemotelyStableOn {A : NonemptyCompacts E | (A : Set E).Nontrivial} m := Iff.rfl

private lemma exists_radius_pairwise_disjoint_vadd {k : ℕ} (C : Fin (k + 1) → NonemptyCompacts E) :
    ∃ R > 0, ∀ v : Fin (k + 1) → E,
      (∀ i j, i ≠ j → R ≤ dist (v i) (v j)) →
      Pairwise (fun i j ↦ Disjoint (CompactsOps.vadd (v i) (C i) : Set E) (CompactsOps.vadd (v j)
          (C j) : Set E)) := by
  obtain ⟨M, hM_pos, hM⟩ := (CompactsOps.unionFin C).isCompact.isBounded.exists_pos_norm_le
  refine ⟨2 * M + 1, by positivity, fun v hv i j hij ↦ Set.disjoint_left.mpr ?_⟩
  intro z hzi hzj
  rcases CompactsOps.mem_vadd.mp hzi with ⟨x, hx, rfl⟩
  rcases CompactsOps.mem_vadd.mp hzj with ⟨y, hy, heq⟩
  have hxM : ‖x‖ ≤ M := hM x (CompactsOps.subset_unionFin C i hx)
  have hyM : ‖y‖ ≤ M := hM y (CompactsOps.subset_unionFin C j hy)
  have hdiff : v i - v j = y - x := by
    calc v i - v j = (v i + x) - (v j + y) + (y - x) := by abel
      _ = y - x := by rw [heq, sub_self, zero_add]
  have hdist : dist (v i) (v j) ≤ 2 * M := by
    calc dist (v i) (v j) = ‖y - x‖ := by rw [dist_eq_norm, hdiff]
      _ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
      _ ≤ 2 * M := by linarith
  linarith [hv i j hij]

/-- Sufficient condition for `IsRemotelyStableOn` via pairwise disjoint translated components. -/
theorem isRemotelyStableOn_of_pairwise_disjoint {S : Set (NonemptyCompacts E)}
    {m : NonemptyCompacts E → ℝ}
    (h : ∀ {k : ℕ} (C : Fin (k + 1) → NonemptyCompacts E),
      (∀ i, IsConnected (C i : Set E)) →
      ∃ c : ℝ, ∀ v : Fin (k + 1) → E,
        CompactsOps.unionFin (fun i ↦ CompactsOps.vadd (v i) (C i)) ∈ S →
        Pairwise (fun i j ↦ Disjoint (CompactsOps.vadd (v i) (C i) : Set E) (CompactsOps.vadd (v j)
            (C j) : Set E)) →
        m (CompactsOps.unionFin (fun i ↦ CompactsOps.vadd (v i) (C i))) = c) :
    IsRemotelyStableOn S m := by
  intro k C hC
  obtain ⟨R, hR_pos, hR_disj⟩ := exists_radius_pairwise_disjoint_vadd C
  obtain ⟨c, hc⟩ := h C hC
  exact ⟨R, hR_pos, c, fun v hvS hv ↦ hc v hvS (hR_disj v hv)⟩

/-- Sufficient condition for `IsRemotelyStable` via pairwise disjoint translated components. -/
theorem isRemotelyStable_of_pairwise_disjoint {m : NonemptyCompacts E → ℝ}
    (h : ∀ {k : ℕ} (C : Fin (k + 1) → NonemptyCompacts E),
      (∀ i, IsConnected (C i : Set E)) →
      ∃ c : ℝ, ∀ v : Fin (k + 1) → E,
        Pairwise (fun i j ↦ Disjoint (CompactsOps.vadd (v i) (C i) : Set E) (CompactsOps.vadd (v j)
            (C j) : Set E)) →
        m (CompactsOps.unionFin (fun i ↦ CompactsOps.vadd (v i) (C i))) = c) :
    IsRemotelyStable m :=
  isRemotelyStableOn_of_pairwise_disjoint fun C hC ↦
    let ⟨c, hc⟩ := h C hC; ⟨c, fun v _ hdisj ↦ hc v hdisj⟩

/-- Sufficient condition for `IsRemotelyStableNontrivial` via pairwise disjoint translates. -/
theorem isRemotelyStableNontrivial_of_pairwise_disjoint {m : NontrivialCompacts E → ℝ}
    (h : ∀ {k : ℕ} (C : Fin (k + 1) → NonemptyCompacts E),
      (∀ i, IsConnected (C i : Set E)) →
      ∃ c : ℝ, ∀ (v : Fin (k + 1) → E)
        (hnt : (CompactsOps.unionFin (fun i ↦ CompactsOps.vadd (v i) (C i)) : Set E).Nontrivial),
        Pairwise (fun i j ↦ Disjoint (CompactsOps.vadd (v i) (C i) : Set E) (CompactsOps.vadd (v j)
            (C j) : Set E)) →
        m ⟨CompactsOps.unionFin (fun i ↦ CompactsOps.vadd (v i) (C i)), hnt⟩ = c) :
    IsRemotelyStableNontrivial m := by
  intro k C hC
  obtain ⟨R, hR_pos, hR_disj⟩ := exists_radius_pairwise_disjoint_vadd C
  obtain ⟨c, hc⟩ := h C hC
  exact ⟨R, hR_pos, c, fun v hnt hv ↦ hc v hnt (hR_disj v hv)⟩
end NormedGroupAxioms

section NormedSpaceAxioms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Standardisation 2** on `NonemptyCompacts E`: `m A = 1` iff `A` is convex over `ℝ`. -/
def IsStandardisedTwo (m : NonemptyCompacts E → ℝ) : Prop :=
  ∀ A : NonemptyCompacts E, m A = 1 ↔ Convex ℝ (A : Set E)
theorem isStandardisedTwo_def (m : NonemptyCompacts E → ℝ) :
    IsStandardisedTwo m = (∀ A : NonemptyCompacts E, m A = 1 ↔ Convex ℝ (A : Set E)) := rfl
@[grind =] theorem isStandardisedTwo_iff {m : NonemptyCompacts E → ℝ} :
    IsStandardisedTwo m ↔ ∀ A : NonemptyCompacts E, m A = 1 ↔ Convex ℝ (A : Set E) := Iff.rfl

/-- **Homothety invariance** on `NonemptyCompacts E`: `m (c • A) = m A` for all `0 < c`. -/
def IsHomothetyInvariant (m : NonemptyCompacts E → ℝ) : Prop :=
  ∀ (A : NonemptyCompacts E) (c : ℝ), 0 < c → m (c • A) = m A
theorem isHomothetyInvariant_def (m : NonemptyCompacts E → ℝ) :
    IsHomothetyInvariant m = (∀ (A : NonemptyCompacts E) (c : ℝ), 0 < c → m (c • A) = m A) := rfl
@[grind =] theorem isHomothetyInvariant_iff {m : NonemptyCompacts E → ℝ} :
    IsHomothetyInvariant m ↔ ∀ (A : NonemptyCompacts E) (c : ℝ), 0 < c → m (c • A) = m A := Iff.rfl

/-- **Nonzero homothety invariance** on `NonemptyCompacts E`: `m (c • A) = m A` for all `c ≠ 0`. -/
def IsNonzeroHomothetyInvariant (m : NonemptyCompacts E → ℝ) : Prop :=
  ∀ (A : NonemptyCompacts E) (c : ℝ), c ≠ 0 → m (c • A) = m A
theorem isNonzeroHomothetyInvariant_def (m : NonemptyCompacts E → ℝ) :
    IsNonzeroHomothetyInvariant m =
      (∀ (A : NonemptyCompacts E) (c : ℝ), c ≠ 0 → m (c • A) = m A) := rfl
@[grind =] theorem isNonzeroHomothetyInvariant_iff {m : NonemptyCompacts E → ℝ} :
    IsNonzeroHomothetyInvariant m ↔
      ∀ (A : NonemptyCompacts E) (c : ℝ), c ≠ 0 → m (c • A) = m A := Iff.rfl

theorem IsNonzeroHomothetyInvariant.isHomothetyInvariant {m : NonemptyCompacts E → ℝ}
    (hm : IsNonzeroHomothetyInvariant m) : IsHomothetyInvariant m := fun A c hc ↦ hm A c hc.ne'

/-- **Similarity invariance** on `NonemptyCompacts E`. -/
def IsSimilarityInvariant (m : NonemptyCompacts E → ℝ) : Prop :=
  IsIsometryInvariant m ∧ IsHomothetyInvariant m
theorem isSimilarityInvariant_def (m : NonemptyCompacts E → ℝ) :
    IsSimilarityInvariant m = (IsIsometryInvariant m ∧ IsHomothetyInvariant m) := rfl
@[grind =] theorem isSimilarityInvariant_iff {m : NonemptyCompacts E → ℝ} :
    IsSimilarityInvariant m ↔ IsIsometryInvariant m ∧ IsHomothetyInvariant m := Iff.rfl

/-- Similarity invariance implies translation invariance on `NonemptyCompacts E`. -/
theorem IsSimilarityInvariant.isTranslationInvariant {m : NonemptyCompacts E → ℝ}
    (hm : IsSimilarityInvariant m) : IsTranslationInvariant m := hm.1.isTranslationInvariant

/-- Similarity invariance implies nonzero homothety invariance (`c ≠ 0`). -/
theorem IsSimilarityInvariant.isNonzeroHomothetyInvariant {m : NonemptyCompacts E → ℝ}
    (hm : IsSimilarityInvariant m) : IsNonzeroHomothetyInvariant m := by
  intro A c hc
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have hpos' : 0 < -c := neg_pos.mpr hneg
    have hmap : c • A = ((-c) • A).map (IsometryEquiv.neg E) (IsometryEquiv.neg E).continuous := by
      apply NonemptyCompacts.ext
      ext x
      simp only [NonemptyCompacts.coe_smul, NonemptyCompacts.coe_map, Set.mem_smul_set,
        Set.mem_image, IsometryEquiv.neg_apply]
      exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨(-c) • y, ⟨y, hy, rfl⟩, by simp [← h]⟩,
        fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨y, hy, by simp [← h]⟩⟩
    rw [hmap, hm.1 _ (IsometryEquiv.neg E), hm.2 A (-c) hpos']
  · exact hm.2 A c hpos

/-- Full **convexity measure** on `NonemptyCompacts E`. -/
def IsConvexityMeasure (m : NonemptyCompacts E → ℝ) : Prop :=
  IsStandardisedOne m ∧ IsStandardisedTwo m ∧ Continuous m ∧ IsSimilarityInvariant m ∧
    HasProximity m
theorem isConvexityMeasure_def (m : NonemptyCompacts E → ℝ) :
    IsConvexityMeasure m =
      (IsStandardisedOne m ∧ IsStandardisedTwo m ∧ Continuous m ∧ IsSimilarityInvariant m ∧
        HasProximity m) := rfl
@[grind =] theorem isConvexityMeasure_iff {m : NonemptyCompacts E → ℝ} :
    IsConvexityMeasure m ↔
      IsStandardisedOne m ∧ IsStandardisedTwo m ∧ Continuous m ∧ IsSimilarityInvariant m ∧
        HasProximity m := Iff.rfl

/-- **Standardisation 2** on `NontrivialCompacts E`: `m A = 1` iff `A` is convex over `ℝ`. -/
def IsStandardisedTwoNontrivial (m : NontrivialCompacts E → ℝ) : Prop :=
  ∀ A : NontrivialCompacts E, m A = 1 ↔ Convex ℝ (A.1 : Set E)
theorem isStandardisedTwoNontrivial_def (m : NontrivialCompacts E → ℝ) :
    IsStandardisedTwoNontrivial m =
      (∀ A : NontrivialCompacts E, m A = 1 ↔ Convex ℝ (A.1 : Set E)) := rfl
@[grind =] theorem isStandardisedTwoNontrivial_iff {m : NontrivialCompacts E → ℝ} :
    IsStandardisedTwoNontrivial m ↔
      ∀ A : NontrivialCompacts E, m A = 1 ↔ Convex ℝ (A.1 : Set E) := Iff.rfl

/-- Restricting `IsStandardisedTwo` to `NontrivialCompacts E`. -/
theorem IsStandardisedTwo.nontrivial {m : NonemptyCompacts E → ℝ} (hm : IsStandardisedTwo m) :
    IsStandardisedTwoNontrivial (fun A : NontrivialCompacts E ↦ m A.1) := fun A ↦ hm A.1

/-- **Homothety invariance** on `NontrivialCompacts E`: `m (A.smul c hc.ne') = m A` for `0 < c`. -/
def IsHomothetyInvariantNontrivial (m : NontrivialCompacts E → ℝ) : Prop :=
  ∀ (A : NontrivialCompacts E) (c : ℝ) (hc : 0 < c), m (A.smul c hc.ne') = m A
theorem isHomothetyInvariantNontrivial_def (m : NontrivialCompacts E → ℝ) :
    IsHomothetyInvariantNontrivial m =
      (∀ (A : NontrivialCompacts E) (c : ℝ) (hc : 0 < c), m (A.smul c hc.ne') = m A) := rfl
@[grind =] theorem isHomothetyInvariantNontrivial_iff {m : NontrivialCompacts E → ℝ} :
    IsHomothetyInvariantNontrivial m ↔
      ∀ (A : NontrivialCompacts E) (c : ℝ) (hc : 0 < c), m (A.smul c hc.ne') = m A := Iff.rfl

/-- Restricting `IsHomothetyInvariant` to `NontrivialCompacts E`. -/
theorem IsHomothetyInvariant.nontrivial {m : NonemptyCompacts E → ℝ} (hm : IsHomothetyInvariant m) :
    IsHomothetyInvariantNontrivial (fun A : NontrivialCompacts E ↦ m A.1) :=
  fun A c hc ↦ hm A.1 c hc

/-- **Nonzero homothety invariance** on `NontrivialCompacts E`: `m (A.smul c hc) = m A`. -/
def IsNonzeroHomothetyInvariantNontrivial (m : NontrivialCompacts E → ℝ) : Prop :=
  ∀ (A : NontrivialCompacts E) (c : ℝ) (hc : c ≠ 0), m (A.smul c hc) = m A
theorem isNonzeroHomothetyInvariantNontrivial_def (m : NontrivialCompacts E → ℝ) :
    IsNonzeroHomothetyInvariantNontrivial m =
      (∀ (A : NontrivialCompacts E) (c : ℝ) (hc : c ≠ 0), m (A.smul c hc) = m A) := rfl
@[grind =] theorem isNonzeroHomothetyInvariantNontrivial_iff {m : NontrivialCompacts E → ℝ} :
    IsNonzeroHomothetyInvariantNontrivial m ↔
      ∀ (A : NontrivialCompacts E) (c : ℝ) (hc : c ≠ 0), m (A.smul c hc) = m A := Iff.rfl

/-- **Similarity invariance** on `NontrivialCompacts E`. -/
def IsSimilarityInvariantNontrivial (m : NontrivialCompacts E → ℝ) : Prop :=
  IsIsometryInvariantNontrivial m ∧ IsHomothetyInvariantNontrivial m
theorem isSimilarityInvariantNontrivial_def (m : NontrivialCompacts E → ℝ) :
    IsSimilarityInvariantNontrivial m =
      (IsIsometryInvariantNontrivial m ∧ IsHomothetyInvariantNontrivial m) := rfl
@[grind =] theorem isSimilarityInvariantNontrivial_iff {m : NontrivialCompacts E → ℝ} :
    IsSimilarityInvariantNontrivial m ↔
      IsIsometryInvariantNontrivial m ∧ IsHomothetyInvariantNontrivial m := Iff.rfl

theorem IsSimilarityInvariantNontrivial.isTranslationInvariant {m : NontrivialCompacts E → ℝ}
    (hm : IsSimilarityInvariantNontrivial m) : IsTranslationInvariantNontrivial m :=
  hm.1.isTranslationInvariant

/-- Restricting `IsSimilarityInvariant` to `NontrivialCompacts E`. -/
theorem IsSimilarityInvariant.nontrivial {m : NonemptyCompacts E → ℝ}
    (hm : IsSimilarityInvariant m) :
    IsSimilarityInvariantNontrivial (fun A : NontrivialCompacts E ↦ m A.1) :=
  ⟨hm.1.nontrivial, hm.2.nontrivial⟩

/-- Full **convexity measure** on `NontrivialCompacts E` (including proximity). -/
def IsConvexityMeasureNontrivial (m : NontrivialCompacts E → ℝ) : Prop :=
  IsStandardisedOneNontrivial m ∧ IsStandardisedTwoNontrivial m ∧ Continuous m ∧
    IsSimilarityInvariantNontrivial m ∧ HasProximityNontrivial m
theorem isConvexityMeasureNontrivial_def (m : NontrivialCompacts E → ℝ) :
    IsConvexityMeasureNontrivial m =
      (IsStandardisedOneNontrivial m ∧ IsStandardisedTwoNontrivial m ∧ Continuous m ∧
        IsSimilarityInvariantNontrivial m ∧ HasProximityNontrivial m) := rfl
@[grind =] theorem isConvexityMeasureNontrivial_iff {m : NontrivialCompacts E → ℝ} :
    IsConvexityMeasureNontrivial m ↔
      IsStandardisedOneNontrivial m ∧ IsStandardisedTwoNontrivial m ∧ Continuous m ∧
        IsSimilarityInvariantNontrivial m ∧ HasProximityNontrivial m := Iff.rfl

/-- **Convexity measure without proximity** on `NontrivialCompacts E`. -/
def IsConvexityMeasureWithoutProximityNontrivial (m : NontrivialCompacts E → ℝ) : Prop :=
  IsStandardisedOneNontrivial m ∧ IsStandardisedTwoNontrivial m ∧ Continuous m ∧
    IsSimilarityInvariantNontrivial m
theorem isConvexityMeasureWithoutProximityNontrivial_def (m : NontrivialCompacts E → ℝ) :
    IsConvexityMeasureWithoutProximityNontrivial m =
      (IsStandardisedOneNontrivial m ∧ IsStandardisedTwoNontrivial m ∧ Continuous m ∧
        IsSimilarityInvariantNontrivial m) := rfl
@[grind =] theorem isConvexityMeasureWithoutProximityNontrivial_iff
    {m : NontrivialCompacts E → ℝ} :
    IsConvexityMeasureWithoutProximityNontrivial m ↔
      IsStandardisedOneNontrivial m ∧ IsStandardisedTwoNontrivial m ∧ Continuous m ∧
        IsSimilarityInvariantNontrivial m := Iff.rfl

theorem IsConvexityMeasureNontrivial.isConvexityMeasureWithoutProximityNontrivial
    {m : NontrivialCompacts E → ℝ} (hm : IsConvexityMeasureNontrivial m) :
    IsConvexityMeasureWithoutProximityNontrivial m := ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩
end NormedSpaceAxioms

section AxiomsInner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real inner product space, `IsIsometryInvariant m` implies invariance
under every `Isometry f : E → E`. -/
theorem IsIsometryInvariant.map_isometry {m : NonemptyCompacts E → ℝ} (hm : IsIsometryInvariant m)
    {f : E → E} (hf : Isometry f) (A : NonemptyCompacts E) :
    m (A.map f hf.continuous) = m A := by
  let e := (isometryToAffineEquiv hf).toIsometryEquiv
  have he : A.map f hf.continuous = A.map e e.continuous := by ext x; simp [e]
  rw [he]; exact hm A e

/-- Equivalence between `IsIsometryInvariant` and invariance under all `Isometry f` in finite
dimensions. -/
theorem isIsometryInvariant_iff_forall_isometry {m : NonemptyCompacts E → ℝ} :
    IsIsometryInvariant m ↔
      ∀ (A : NonemptyCompacts E) {f : E → E} (hf : Isometry f), m (A.map f hf.continuous) = m A :=
  ⟨fun hm A _ hf ↦ hm.map_isometry hf A, fun hm A f ↦ hm A f.isometry⟩

/-- In a finite-dimensional real inner product space, `IsIsometryInvariantNontrivial m` implies
invariance under every `Isometry f : E → E`. -/
theorem IsIsometryInvariantNontrivial.map_isometry {m : NontrivialCompacts E → ℝ}
    (hm : IsIsometryInvariantNontrivial m) {f : E → E} (hf : Isometry f)
    (A : NontrivialCompacts E) : m (A.mapIsometry hf) = m A := by
  let e := (isometryToAffineEquiv hf).toIsometryEquiv
  have he : A.mapIsometry hf = A.mapIsometry e.isometry := Subtype.ext (by ext x; simp [e])
  rw [he]; exact hm A e

/-- Equivalence between `IsIsometryInvariantNontrivial` and invariance under all `Isometry f` in
finite dimensions. -/
theorem isIsometryInvariantNontrivial_iff_forall_isometry {m : NontrivialCompacts E → ℝ} :
    IsIsometryInvariantNontrivial m ↔
      ∀ (A : NontrivialCompacts E) {f : E → E} (hf : Isometry f), m (A.mapIsometry hf) = m A :=
  ⟨fun hm A _ hf ↦ hm.map_isometry hf A, fun hm A f ↦ hm A f.isometry⟩
end AxiomsInner

end ConvexityMeasure

end Papers.arxiv_2306_02041
