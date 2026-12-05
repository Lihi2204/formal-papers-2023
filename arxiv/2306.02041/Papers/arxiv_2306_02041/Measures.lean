module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abel Douzal and Ferdinand Jacobé de
   Naurois, "Continuous Convexity Measures", arXiv:2306.02041 (v1),
   https://arxiv.org/abs/2306.02041. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02041.Defs

import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Catalogued Convexity Measures: Definitions, Bounds, and Formula Errata

This module formalizes the six catalogued convexity measures studied in Abel Douzal and Ferdinand
Jacobé de Naurois, *Continuous Convexity Measures* (arXiv:2306.02041v1): $m_{\mathrm{cihi}}$,
$m_{\mathrm{prob}}$, $m_{\mathrm{env}}$, $m_{\mathrm{maxdist}}$, $m_{\mathrm{CE}}$, and
$m_{\mathrm{CI}}$, together with their basic bounds in $[0, 1]$, characterizations on convex
sets, and exact identities relating the printed formulas for $m_{\mathrm{maxdist}}$ and
$m_{\mathrm{CI}}$ to their intended normalizations.

## Main declarations

- `Papers.arxiv_2306_02041.ConvexityMeasure.distToConvex`,
  `Papers.arxiv_2306_02041.ConvexityMeasure.cihi`
- `Papers.arxiv_2306_02041.ConvexityMeasure.segmentPairSet`,
  `Papers.arxiv_2306_02041.ConvexityMeasure.prob`
- `Papers.arxiv_2306_02041.ConvexityMeasure.env`
- `Papers.arxiv_2306_02041.ConvexityMeasure.maxdist`,
  `Papers.arxiv_2306_02041.ConvexityMeasure.maxdistPrinted`
- `Papers.arxiv_2306_02041.ConvexityMeasure.ce`
- `Papers.arxiv_2306_02041.ConvexityMeasure.ci`,
  `Papers.arxiv_2306_02041.ConvexityMeasure.ciPrinted`

## Source correspondence

References to arXiv:2306.02041v1 (`main_eng.tex`):
- Section 3.4 (lines 265–284): `distToConvex` and `cihi`.
- Section 4.1 (lines 290–314): `prob`, `env`, `maxdist`, `ce`, and `ci`.

## Formalization Notes

- Section 3.4: `two_div_three_le_cihi` shows $m_{\mathrm{cihi}}(A) \ge 2/3$ on non-point compacts.
- Section 4.1, item 3 (line 308): `maxdistPrinted` equals $1 - \mathrm{maxdist}(A)$ and vanishes
  on convex sets.
- Section 4.1, item 5 (line 312): `ciPrinted` (defined via $\inf$) is identically $0$, whereas the
  $\sup$ form `ci` equals $1$ on convex bodies.
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology
open scoped TopologicalSpace.NonemptyCompacts

namespace Papers.arxiv_2306_02041

namespace ConvexityMeasure

/-! ### Part 5: Distance to Convex Compacts and the Similarity-Invariant Measure `cihi` -/

section DistToConvexAndCihi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Hausdorff distance $d_{H,\mathbf{C}_{\mathrm{Conv}}(E)}(A)$ from `A : NonemptyCompacts E` to the
closed subset of convex nonempty compact sets. -/
noncomputable def distToConvex (A : NonemptyCompacts E) : ℝ :=
  Metric.infDist A {C : NonemptyCompacts E | Convex ℝ (C : Set E)}

theorem distToConvex_def (A : NonemptyCompacts E) :
    distToConvex A = Metric.infDist A {C : NonemptyCompacts E | Convex ℝ (C : Set E)} := rfl

private lemma convex_nonemptyCompacts_nonempty :
    ({C : NonemptyCompacts E | Convex ℝ (C : Set E)}).Nonempty :=
  ⟨{(0 : E)}, by simp [convex_singleton]⟩

/-- `distToConvex A` is nonnegative for every `A : NonemptyCompacts E`. -/
theorem distToConvex_nonneg (A : NonemptyCompacts E) : 0 ≤ distToConvex A := Metric.infDist_nonneg

/-- `distToConvex A = 0` if and only if `A` is convex over `ℝ`. -/
theorem distToConvex_eq_zero_iff (A : NonemptyCompacts E) :
    distToConvex A = 0 ↔ Convex ℝ (A : Set E) := by
  rw [distToConvex_def]
  exact (NonemptyCompacts.isClosed_setOf_convex.mem_iff_infDist_zero
    convex_nonemptyCompacts_nonempty).symm

/-- `0 < distToConvex A` if and only if `A` is not convex over `ℝ`. -/
theorem distToConvex_pos_iff (A : NonemptyCompacts E) :
    0 < distToConvex A ↔ ¬ Convex ℝ (A : Set E) := by
  rw [← distToConvex_eq_zero_iff]; exact (distToConvex_nonneg A).lt_iff_ne'

/-- `distToConvex` is `1`-Lipschitz with respect to the Hausdorff metric. -/
theorem lipschitzWith_one_distToConvex : LipschitzWith 1 (distToConvex (E := E)) :=
  Metric.lipschitz_infDist_pt {C : NonemptyCompacts E | Convex ℝ (C : Set E)}

/-- `distToConvex` is continuous on `NonemptyCompacts E`. -/
@[continuity, fun_prop] theorem continuous_distToConvex : Continuous (distToConvex (E := E)) :=
  lipschitzWith_one_distToConvex.continuous

private lemma distToConvex_map_isometryEquiv_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : E ≃ᵢ F) (A : NonemptyCompacts E) :
    distToConvex (A.map f f.continuous) ≤ distToConvex A := by
  rw [distToConvex_def, distToConvex_def]
  refine (Metric.le_infDist convex_nonemptyCompacts_nonempty).mpr fun C hC ↦ ?_
  have hCf : Convex ℝ ((C.map f f.continuous : NonemptyCompacts F) : Set F) :=
    hC.affine_image f.toRealAffineIsometryEquiv.toAffineMap
  exact (Metric.infDist_le_dist_of_mem hCf).trans
    (le_of_eq ((NonemptyCompacts.isometry_map f.isometry).dist_eq A C))

/-- `distToConvex` is invariant under isometric bijections `f : E ≃ᵢ F`. -/
theorem distToConvex_map_isometryEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E ≃ᵢ F) (A : NonemptyCompacts E) :
    distToConvex (A.map f f.continuous) = distToConvex A := by
  refine le_antisymm (distToConvex_map_isometryEquiv_le f A) ?_
  have hsymm := distToConvex_map_isometryEquiv_le f.symm (A.map f f.continuous)
  have hcancel : (A.map f f.continuous).map f.symm f.symm.continuous = A := by ext x; simp
  rwa [hcancel] at hsymm

/-- Scalar dilation homogeneity: `distToConvex (c • A) = |c| * distToConvex A` for all `c : ℝ`. -/
theorem distToConvex_smul (c : ℝ) (A : NonemptyCompacts E) :
    distToConvex (c • A) = |c| * distToConvex A := by
  by_cases hc : c = 0
  · subst hc
    rw [NonemptyCompacts.zero_smul_eq_singleton, abs_zero, zero_mul,
      (distToConvex_eq_zero_iff _).mpr (by simp [convex_singleton])]
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    have hle : ∀ (a : ℝ), a ≠ 0 → ∀ (K : NonemptyCompacts E),
        distToConvex (a • K) ≤ |a| * distToConvex K := fun a ha K ↦ by
      rw [distToConvex_def, distToConvex_def, ← div_le_iff₀' (abs_pos.mpr ha)]
      refine (Metric.le_infDist convex_nonemptyCompacts_nonempty).mpr fun C hC ↦ ?_
      rw [div_le_iff₀' (abs_pos.mpr ha), ← NonemptyCompacts.dist_smul]
      exact Metric.infDist_le_dist_of_mem (hC.smul a)
    refine le_antisymm (hle c hc A) ?_
    have hinv := hle c⁻¹ (inv_ne_zero hc) (c • A)
    rwa [inv_smul_smul₀ hc, abs_inv, inv_mul_eq_div, le_div_iff₀' hc_pos] at hinv

/-- Translation invariance of `distToConvex`. -/
@[simp, grind =] theorem distToConvex_vadd (v : E) (A : NonemptyCompacts E) :
    distToConvex (CompactsOps.vadd v A) = distToConvex A := by
  rw [CompactsOps.vadd_eq_map_isometryEquiv]
  exact distToConvex_map_isometryEquiv (IsometryEquiv.addLeft v) A

/-- In a proper real normed space, `distToConvex A ≤ Metric.diam A / 2`. -/
theorem distToConvex_le_diam_half [ProperSpace E] (A : NonemptyCompacts E) :
    distToConvex A ≤ Metric.diam (A : Set E) / 2 := by
  obtain ⟨x₀, hx₀⟩ := A.nonempty
  let r : ℝ≥0 := ⟨Metric.diam (A : Set E) / 2, div_nonneg Metric.diam_nonneg zero_le_two⟩
  exact (Metric.infDist_le_dist_of_mem (NonemptyCompacts.convex_closedBall x₀ r)).trans
    (NonemptyCompacts.dist_closedBall_diam_half_le A hx₀)

/-- In finite dimensions, `distToConvex A ≤ dist A (CompactsOps.convexHullCompacts A)`. -/
theorem distToConvex_le_dist_convexHullCompacts [FiniteDimensional ℝ E] (A : NonemptyCompacts E) :
    distToConvex A ≤ dist A (CompactsOps.convexHullCompacts A) :=
  Metric.infDist_le_dist_of_mem (CompactsOps.convex_convexHullCompacts A)

/-- The continuous similarity-invariant convexity measure
$m_{\mathrm{cihi}}(A) = \mathrm{diam}(A) / (\mathrm{diam}(A) + d_{H,\mathbf{C}_{\mathrm{Conv}}}(A))$
on `NontrivialCompacts E`. -/
noncomputable def cihi (A : NontrivialCompacts E) : ℝ :=
  Metric.diam (A.1 : Set E) / (Metric.diam (A.1 : Set E) + distToConvex A.1)

theorem cihi_def (A : NontrivialCompacts E) :
    cihi A = Metric.diam (A.1 : Set E) / (Metric.diam (A.1 : Set E) + distToConvex A.1) := rfl

/-- `cihi A` is strictly positive for every `A : NontrivialCompacts E`. -/
theorem cihi_pos (A : NontrivialCompacts E) : 0 < cihi A :=
  div_pos A.diam_pos (add_pos_of_pos_of_nonneg A.diam_pos (distToConvex_nonneg A.1))

/-- `cihi A ≤ 1` for every `A : NontrivialCompacts E`. -/
theorem cihi_le_one (A : NontrivialCompacts E) : cihi A ≤ 1 :=
  div_le_one_of_le₀ (le_add_of_nonneg_right (distToConvex_nonneg A.1))
    (add_pos_of_pos_of_nonneg A.diam_pos (distToConvex_nonneg A.1)).le

/-- Universal `2 / 3` lower bound: in any proper real normed space, `2 / 3 ≤ cihi A`. -/
theorem two_div_three_le_cihi [ProperSpace E] (A : NontrivialCompacts E) :
    (2 : ℝ) / 3 ≤ cihi A := by
  rw [cihi_def]
  have hd : 0 < Metric.diam (A.1 : Set E) := A.diam_pos
  have hc : 0 ≤ distToConvex A.1 := distToConvex_nonneg A.1
  have hle : distToConvex A.1 ≤ Metric.diam (A.1 : Set E) / 2 := distToConvex_le_diam_half A.1
  rw [div_le_div_iff₀ zero_lt_three (add_pos_of_pos_of_nonneg hd hc)]
  linarith

/-- `cihi A = 1` if and only if `A` is convex over `ℝ`. -/
theorem cihi_eq_one_iff (A : NontrivialCompacts E) :
    cihi A = 1 ↔ Convex ℝ (A.1 : Set E) := by
  have hpos := add_pos_of_pos_of_nonneg A.diam_pos (distToConvex_nonneg A.1)
  rw [cihi_def, div_eq_one_iff_eq hpos.ne', ← distToConvex_eq_zero_iff]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- `cihi` is invariant under isometric bijections `f : E ≃ᵢ F`. -/
theorem cihi_map_isometryEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E ≃ᵢ F) (A : NontrivialCompacts E) :
    cihi (A.mapIsometry f.isometry) = cihi A := by
  rw [cihi_def, cihi_def, NontrivialCompacts.val_mapIsometry,
    NonemptyCompacts.diam_map_isometry f.isometry, distToConvex_map_isometryEquiv]

/-- `cihi` is invariant under all nonzero scalar dilations `c ≠ 0`. -/
theorem cihi_smul (c : ℝ) (hc : c ≠ 0) (A : NontrivialCompacts E) :
    cihi (A.smul c hc) = cihi A := by
  have habs : |c| ≠ 0 := abs_ne_zero.mpr hc
  rw [cihi_def, cihi_def, NontrivialCompacts.val_smul, NonemptyCompacts.diam_smul,
    distToConvex_smul, ← mul_add, mul_div_mul_left _ _ habs]

/-- `cihi` is invariant under translations. -/
@[simp, grind =] theorem cihi_vadd (v : E) (A : NontrivialCompacts E) :
    cihi (A.vadd v) = cihi A := by
  rw [cihi_def, cihi_def, NontrivialCompacts.val_vadd, CompactsOps.diam_vadd,
    distToConvex_vadd]
end DistToConvexAndCihi

section DistToConvexInner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In finite dimensions, `distToConvex` is invariant under every self-isometry `f : E → E`. -/
theorem distToConvex_map_isometry {f : E → E} (hf : Isometry f) (A : NonemptyCompacts E) :
    distToConvex (A.map f hf.continuous) = distToConvex A := by
  let e := (isometryToAffineEquiv hf).toIsometryEquiv
  have he : A.map f hf.continuous = A.map e e.continuous := by ext x; simp [e]
  rw [he]; exact distToConvex_map_isometryEquiv e A

/-- In finite dimensions, `cihi` is invariant under every self-isometry `f : E → E`. -/
theorem cihi_mapIsometry {f : E → E} (hf : Isometry f) (A : NontrivialCompacts E) :
    cihi (A.mapIsometry hf) = cihi A := by
  let e := (isometryToAffineEquiv hf).toIsometryEquiv
  have he : A.mapIsometry hf = A.mapIsometry e.isometry := Subtype.ext (by ext x; simp [e])
  rw [he]; exact cihi_map_isometryEquiv e A
end DistToConvexInner

/-! ### Part 6: Probabilistic Convexity Measure `prob` (`segmentPairSet`) -/

section SegmentPairSet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set of pairs `(x, y) ∈ E × E` whose closed line segment `segment ℝ x y` lies in `A`. -/
def segmentPairSet (A : Set E) : Set (E × E) := {p : E × E | segment ℝ p.1 p.2 ⊆ A}

theorem segmentPairSet_def (A : Set E) :
    segmentPairSet A = {p : E × E | segment ℝ p.1 p.2 ⊆ A} := rfl

@[simp, grind =] theorem mem_segmentPairSet {A : Set E} {p : E × E} :
    p ∈ segmentPairSet A ↔ segment ℝ p.1 p.2 ⊆ A := Iff.rfl

/-- If `A ⊆ E` is closed, then `segmentPairSet A` is closed in `E × E`. -/
theorem isClosed_segmentPairSet {A : Set E} (hA : IsClosed A) :
    IsClosed (segmentPairSet A) := by
  have heq : segmentPairSet A =
      ⋂ t ∈ Icc (0 : ℝ) 1, (fun p : E × E ↦ (1 - t) • p.1 + t • p.2) ⁻¹' A := by
    ext p
    simp only [mem_segmentPairSet, segment_eq_image ℝ p.1 p.2, Set.subset_def,
      Set.forall_mem_image, Set.mem_iInter, Set.mem_preimage]
  rw [heq]
  exact isClosed_biInter fun t _ ↦ hA.preimage (by fun_prop)

/-- In a finite-dimensional real normed Borel space, `segmentPairSet A` is measurable whenever `A`
is closed. -/
theorem measurableSet_segmentPairSet [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : Set E} (hA : IsClosed A) : MeasurableSet (segmentPairSet A) :=
  (isClosed_segmentPairSet hA).measurableSet

/-- Nonzero scalar dilation equivariance of `segmentPairSet`. -/
theorem segmentPairSet_smul {c : ℝ} (hc : c ≠ 0) (A : Set E) :
    segmentPairSet (c • A) = Prod.map (c • ·) (c • ·) '' segmentPairSet A := by
  have hsub : ∀ {x y : E}, segment ℝ (c • x) (c • y) ⊆ c • A ↔ segment ℝ x y ⊆ A := fun {x y} ↦ by
    have hseg : segment ℝ (c • x) (c • y) = c • segment ℝ x y :=
      (_root_.image_segment ℝ (LinearMap.lsmul ℝ E c).toAffineMap x y).symm
    rw [hseg]
    exact ⟨fun h z hz ↦ by
        have hcz : c • z ∈ c • A := h (Set.smul_mem_smul_set hz)
        rwa [Set.mem_smul_set_iff_inv_smul_mem₀ hc, inv_smul_smul₀ hc] at hcz,
      Set.smul_set_mono⟩
  ext ⟨x, y⟩
  simp only [mem_segmentPairSet, Set.mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq]
  refine ⟨fun h ↦ ⟨c⁻¹ • x, c⁻¹ • y, ?_, smul_inv_smul₀ hc x, smul_inv_smul₀ hc y⟩, ?_⟩
  · refine hsub.mp ?_; rwa [smul_inv_smul₀ hc, smul_inv_smul₀ hc]
  · rintro ⟨x', y', h', rfl, rfl⟩; exact hsub.mpr h'

/-- Equivariance of `segmentPairSet` under affine isometry equivalences. -/
theorem segmentPairSet_map_affineIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : E ≃ᵃⁱ[ℝ] F) (A : Set E) :
    segmentPairSet (f '' A) = Prod.map f f '' segmentPairSet A := by
  have hsub : ∀ {x y : E}, segment ℝ (f x) (f y) ⊆ f '' A ↔ segment ℝ x y ⊆ A := fun {x y} ↦ by
    have hseg : f '' segment ℝ x y = segment ℝ (f x) (f y) :=
      _root_.image_segment ℝ f.toAffineMap x y
    rw [← hseg]
    exact Set.image_subset_image_iff f.injective
  ext ⟨x, y⟩
  simp only [mem_segmentPairSet, Set.mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq]
  refine ⟨fun h ↦ ⟨f.symm x, f.symm y, ?_, f.apply_symm_apply x, f.apply_symm_apply y⟩, ?_⟩
  · refine hsub.mp ?_; rwa [f.apply_symm_apply, f.apply_symm_apply]
  · rintro ⟨x', y', h', rfl, rfl⟩; exact hsub.mpr h'
end SegmentPairSet

private lemma restrict_prod_real_univ {X : Type*} [MeasureSpace X] {s : Set X}
    (hlt : volume s < ∞) :
    ((volume.restrict s).prod (volume.restrict s)).real Set.univ = (volume.real s) ^ 2 := by
  have hfact : Fact (volume s < ∞) := ⟨hlt⟩
  rw [← Set.univ_prod_univ, Measure.real, Measure.prod_prod, Measure.restrict_apply_univ,
    ENNReal.toReal_mul, sq]
  rfl

section ProbMeasure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]

/-- Probabilistic convexity measure
$m_{\mathrm{prob}}(A) = (\lambda|_A \otimes \lambda|_A)(\{(x, y) : [x, y] \subseteq A\}) /
\lambda(A)^2$. -/
noncomputable def prob (A : NonemptyCompacts E) : ℝ :=
  ((volume.restrict (A : Set E)).prod (volume.restrict (A : Set E))).real
    (segmentPairSet (A : Set E)) / (volume.real (A : Set E)) ^ 2

theorem prob_def (A : NonemptyCompacts E) :
    prob A =
      ((volume.restrict (A : Set E)).prod (volume.restrict (A : Set E))).real
        (segmentPairSet (A : Set E)) / (volume.real (A : Set E)) ^ 2 := rfl

/-- `prob A` is nonnegative for every `A : NonemptyCompacts E`. -/
theorem prob_nonneg (A : NonemptyCompacts E) : 0 ≤ prob A :=
  div_nonneg measureReal_nonneg (sq_nonneg _)

/-- `prob A ≤ 1` for every `A : NonemptyCompacts E`. -/
theorem prob_le_one (A : NonemptyCompacts E) : prob A ≤ 1 := by
  rw [prob_def]
  rcases eq_top_or_lt_top (volume (A : Set E)) with htop | hlt
  · simp [Measure.real, htop]
  · have hfact : Fact (volume (A : Set E) < ∞) := ⟨hlt⟩
    refine div_le_one_of_le₀ ?_ (sq_nonneg _)
    rw [← restrict_prod_real_univ hlt]
    exact measureReal_mono (Set.subset_univ _)

/-- `prob A` equals the probability under `(volume[|A]).prod (volume[|A])` that `[X, Y] ⊆ A`. -/
theorem prob_eq_uniform_prod (A : NonemptyCompacts E) :
    prob A =
      ((ProbabilityTheory.cond volume (A : Set E)).prod
        (ProbabilityTheory.cond volume (A : Set E))).real (segmentPairSet (A : Set E)) := by
  rw [prob_def, ProbabilityTheory.cond]
  by_cases h0 : volume (A : Set E) = 0
  · have hrest : volume.restrict (A : Set E) = 0 := Measure.restrict_eq_zero.mpr h0
    simp [hrest, h0, Measure.real]
  · rcases eq_top_or_lt_top (volume (A : Set E)) with htop | hlt
    · simp [htop, Measure.real]
    · have hfact : Fact (volume (A : Set E) < ∞) := ⟨hlt⟩
      rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
        measureReal_ennreal_smul_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
        div_eq_inv_mul, sq, mul_inv]
      rfl

/-- If `A` is convex and has positive real volume, then `prob A = 1`. -/
theorem prob_eq_one_of_convex {A : NonemptyCompacts E} (hconv : Convex ℝ (A : Set E))
    (hvol : 0 < volume.real (A : Set E)) : prob A = 1 := by
  have hlt : volume (A : Set E) < ∞ := lt_top_iff_ne_top.mpr fun ht ↦ by
    simp [Measure.real, ht] at hvol
  have hfact : Fact (volume (A : Set E) < ∞) := ⟨hlt⟩
  have hsub : (A : Set E) ×ˢ (A : Set E) ⊆ segmentPairSet (A : Set E) :=
    fun p hp ↦ hconv.segment_subset hp.1 hp.2
  have hlow : (volume.real (A : Set E)) ^ 2 ≤
      ((volume.restrict (A : Set E)).prod (volume.restrict (A : Set E))).real
        (segmentPairSet (A : Set E)) := by
    have hprod : ((volume.restrict (A : Set E)).prod (volume.restrict (A : Set E))).real
        ((A : Set E) ×ˢ (A : Set E)) = (volume.real (A : Set E)) ^ 2 := by
      rw [Measure.real, Measure.prod_prod, Measure.restrict_apply_self, ENNReal.toReal_mul, sq]; rfl
    rw [← hprod]; exact measureReal_mono hsub
  have hup : ((volume.restrict (A : Set E)).prod (volume.restrict (A : Set E))).real
      (segmentPairSet (A : Set E)) ≤ (volume.real (A : Set E)) ^ 2 := by
    rw [← restrict_prod_real_univ hlt]; exact measureReal_mono (Set.subset_univ _)
  rw [prob_def, le_antisymm hup hlow, div_self (pow_ne_zero 2 hvol.ne')]
end ProbMeasure

/-! ### Part 7: Convex-Envelope Ratio `env` -/

section EnvMeasure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]

/-- Convex-envelope volume ratio $m_{\mathrm{env}}(A) = \lambda(A) / \lambda(\mathrm{co}(A))$. -/
noncomputable def env (A : NonemptyCompacts E) : ℝ :=
  volume.real (A : Set E) / volume.real (convexHull ℝ (A : Set E))
theorem env_def (A : NonemptyCompacts E) :
    env A = volume.real (A : Set E) / volume.real (convexHull ℝ (A : Set E)) := rfl

/-- `env A` is nonnegative for every `A : NonemptyCompacts E`. -/
theorem env_nonneg (A : NonemptyCompacts E) : 0 ≤ env A :=
  div_nonneg measureReal_nonneg measureReal_nonneg

/-- `env A ≤ 1` for every `A : NonemptyCompacts E`. -/
theorem env_le_one (A : NonemptyCompacts E) : env A ≤ 1 := by
  rw [env_def]
  rcases eq_top_or_lt_top (volume (convexHull ℝ (A : Set E))) with htop | hlt
  · simp [Measure.real, htop]
  · exact div_le_one_of_le₀ (measureReal_mono (subset_convexHull ℝ (A : Set E)) hlt.ne)
      measureReal_nonneg

/-- If `A` is convex and has positive real volume, then `env A = 1`. -/
theorem env_eq_one_of_convex {A : NonemptyCompacts E} (hconv : Convex ℝ (A : Set E))
    (hvol : 0 < volume.real (A : Set E)) : env A = 1 := by
  rw [env_def, hconv.convexHull_eq, div_self hvol.ne']
end EnvMeasure

/-! ### Part 8: Maximum-Distance Convexity Measure `maxdist` and Printed Form `maxdistPrinted` -/

section MaxdistMeasure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Literally printed expression from Section 4.1, item 3:
$-1 / (1 + \sup_{x \in \mathrm{co}(A) \setminus A} d(x, A)) + 1$. -/
noncomputable def maxdistPrinted (A : NonemptyCompacts E) : ℝ :=
  -1 / (1 + sSup ((fun x : E ↦ Metric.infDist x (A : Set E)) ''
    (convexHull ℝ (A : Set E) \ (A : Set E)))) + 1
theorem maxdistPrinted_def (A : NonemptyCompacts E) :
    maxdistPrinted A =
      -1 / (1 + sSup ((fun x : E ↦ Metric.infDist x (A : Set E)) ''
        (convexHull ℝ (A : Set E) \ (A : Set E)))) + 1 := rfl

section FiniteDim
variable [FiniteDimensional ℝ E]

/-- Maximum-distance convexity measure $m_{\mathrm{maxdist}}(A) = 1 / (1 + d_H(A, \mathrm{co}(A)))$.
-/
noncomputable def maxdist (A : NonemptyCompacts E) : ℝ :=
  1 / (1 + dist A (CompactsOps.convexHullCompacts A))
theorem maxdist_def (A : NonemptyCompacts E) :
    maxdist A = 1 / (1 + dist A (CompactsOps.convexHullCompacts A)) := rfl

/-- `maxdist A` is strictly positive for every `A : NonemptyCompacts E`. -/
theorem maxdist_pos (A : NonemptyCompacts E) : 0 < maxdist A := by
  rw [maxdist_def]; have hd : 0 ≤ dist A (CompactsOps.convexHullCompacts A) := dist_nonneg;
      positivity

/-- `maxdist A ≤ 1` for every `A : NonemptyCompacts E`. -/
theorem maxdist_le_one (A : NonemptyCompacts E) : maxdist A ≤ 1 := by
  rw [maxdist_def]
  have hd : 0 ≤ dist A (CompactsOps.convexHullCompacts A) := dist_nonneg
  exact div_le_one_of_le₀ (le_add_of_nonneg_right hd) (by positivity)

/-- `maxdist A = 1` if and only if `A` is convex over `ℝ`. -/
theorem maxdist_eq_one_iff_convex (A : NonemptyCompacts E) :
    maxdist A = 1 ↔ Convex ℝ (A : Set E) := by
  have hpos : 0 < 1 + dist A (CompactsOps.convexHullCompacts A) :=
    add_pos_of_pos_of_nonneg zero_lt_one dist_nonneg
  rw [maxdist_def, div_eq_one_iff_eq hpos.ne', eq_comm, add_eq_left, dist_eq_zero, eq_comm,
    CompactsOps.convexHullCompacts_eq_self_iff]

/-- The supremum of `Metric.infDist x A` over `convexHull ℝ A \ A` equals the Hausdorff distance
`dist A (CompactsOps.convexHullCompacts A)` for every `A : NonemptyCompacts E`. -/
theorem sSup_infDist_convexHull_sdiff_eq_dist (A : NonemptyCompacts E) :
    sSup ((fun x : E ↦ Metric.infDist x (A : Set E)) ''
      (convexHull ℝ (A : Set E) \ (A : Set E))) = dist A (CompactsOps.convexHullCompacts A) := by
  by_cases hconv : Convex ℝ (A : Set E)
  · have hco : convexHull ℝ (A : Set E) = (A : Set E) := hconv.convexHull_eq
    have hcomp : CompactsOps.convexHullCompacts A = A :=
        (CompactsOps.convexHullCompacts_eq_self_iff A).mpr hconv
    simp [hco, hcomp]
  · have hnot_sub : ¬ convexHull ℝ (A : Set E) ⊆ (A : Set E) := fun hsub ↦ by
      have heq_co : (A : Set E) = convexHull ℝ (A : Set E) :=
        Set.Subset.antisymm (subset_convexHull ℝ (A : Set E)) hsub
      exact hconv (heq_co.symm ▸ convex_convexHull ℝ (A : Set E))
    obtain ⟨w, hw_co, hw_notA⟩ := Set.not_subset.mp hnot_sub
    have hdiff_ne : (convexHull ℝ (A : Set E) \ (A : Set E)).Nonempty := ⟨w, hw_co, hw_notA⟩
    have hle_dist : ∀ x ∈ convexHull ℝ (A : Set E),
        Metric.infDist x (A : Set E) ≤ dist A (CompactsOps.convexHullCompacts A) := fun x hx ↦ by
      rw [dist_comm, TopologicalSpace.NonemptyCompacts.dist_eq]
      exact Metric.infDist_le_hausdorffDist_of_mem hx
        (NonemptyCompacts.hausdorffEDist_ne_top (CompactsOps.convexHullCompacts A) A)
    have hbdd : BddAbove ((fun x : E ↦ Metric.infDist x (A : Set E)) ''
        (convexHull ℝ (A : Set E) \ (A : Set E))) :=
      ⟨dist A (CompactsOps.convexHullCompacts A), by rintro _ ⟨x, hx, rfl⟩; exact hle_dist x hx.1⟩
    refine le_antisymm (csSup_le (hdiff_ne.image _) ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩; exact hle_dist x hx.1
    · obtain ⟨x₀, hx₀, hx₀_max⟩ :=
        (CompactsOps.convexHullCompacts A).isCompact.exists_isMaxOn (CompactsOps.convexHullCompacts
            A).nonempty
          (Metric.continuous_infDist_pt (A : Set E)).continuousOn
      have hx₀_notMem : x₀ ∉ (A : Set E) := fun hx₀A ↦ hnot_sub fun y hy ↦ by
        rw [A.isCompact.isClosed.mem_iff_infDist_zero A.nonempty]
        exact le_antisymm ((hx₀_max hy).trans (le_of_eq (Metric.infDist_zero_of_mem hx₀A)))
          Metric.infDist_nonneg
      have hdist_le : dist A (CompactsOps.convexHullCompacts A) ≤ Metric.infDist x₀ (A : Set E) :=
          by
        refine (NonemptyCompacts.dist_le_iff Metric.infDist_nonneg).mpr ⟨fun a ha ↦ ?_, hx₀_max⟩
        rw [CompactsOps.coe_convexHullCompacts,
          Metric.infDist_zero_of_mem (subset_convexHull ℝ (A : Set E) ha)]
        exact Metric.infDist_nonneg
      exact hdist_le.trans (le_csSup hbdd ⟨x₀, ⟨hx₀, hx₀_notMem⟩, rfl⟩)

/-- Exact relation `maxdistPrinted A = 1 - maxdist A`. -/
theorem maxdistPrinted_eq_one_sub_maxdist (A : NonemptyCompacts E) :
    maxdistPrinted A = 1 - maxdist A := by
  rw [maxdistPrinted_def, maxdist_def, sSup_infDist_convexHull_sdiff_eq_dist]; ring

/-- The printed expression `maxdistPrinted` evaluates to `0` on every convex compact set. -/
theorem maxdistPrinted_of_convex {A : NonemptyCompacts E} (hA : Convex ℝ (A : Set E)) :
    maxdistPrinted A = 0 := by
  rw [maxdistPrinted_eq_one_sub_maxdist, (maxdist_eq_one_iff_convex A).mpr hA, sub_self]
end FiniteDim
end MaxdistMeasure

/-! ### Part 9: Exterior and Interior Largest-Convex-Subset Ratios `ce` and `ci` -/

section CeMeasure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]

/-- Exterior convex-deficiency measure
$m_{\mathrm{CE}}(A) = \sup\{\lambda(S) : S \text{ convex},\ S \subseteq \mathrm{co}(A) \setminus A\}
/ \lambda(\mathrm{co}(A))$. -/
noncomputable def ce (A : NonemptyCompacts E) : ℝ :=
  sSup ((fun S : Set E ↦ volume.real S) ''
    {S : Set E | Convex ℝ S ∧ S ⊆ convexHull ℝ (A : Set E) \ (A : Set E)}) /
    volume.real (convexHull ℝ (A : Set E))
theorem ce_def (A : NonemptyCompacts E) :
    ce A =
      sSup ((fun S : Set E ↦ volume.real S) ''
        {S : Set E | Convex ℝ S ∧ S ⊆ convexHull ℝ (A : Set E) \ (A : Set E)}) /
        volume.real (convexHull ℝ (A : Set E)) := rfl

/-- The set of volumes in the numerator of `ce A` is nonempty (witnessed by `∅`). -/
theorem ce_num_nonempty (A : NonemptyCompacts E) :
    ((fun S : Set E ↦ volume.real S) ''
      {S : Set E | Convex ℝ S ∧ S ⊆ convexHull ℝ (A : Set E) \ (A : Set E)}).Nonempty :=
  ⟨0, ∅, ⟨convex_empty, Set.empty_subset _⟩, measureReal_empty⟩

/-- If `A` is convex, then `ce A = 0`. -/
theorem ce_eq_zero_of_convex {A : NonemptyCompacts E} (hconv : Convex ℝ (A : Set E)) :
    ce A = 0 := by
  have hset : {S : Set E | Convex ℝ S ∧ S ⊆ convexHull ℝ (A : Set E) \ (A : Set E)} = {∅} := by
    ext S
    simp only [hconv.convexHull_eq, sdiff_self, Set.subset_empty_iff, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, and_iff_right_iff_imp]
    rintro rfl; exact convex_empty
  rw [ce_def, hset]; simp

section CeFiniteDim
variable [FiniteDimensional ℝ E] [IsFiniteMeasureOnCompacts (volume : Measure E)]

/-- In finite dimensions with locally finite volume on compacts, the numerator set of `ce A` is
bounded above by `volume.real (convexHull ℝ A)`. -/
theorem ce_num_bddAbove (A : NonemptyCompacts E) :
    BddAbove ((fun S : Set E ↦ volume.real S) ''
      {S : Set E | Convex ℝ S ∧ S ⊆ convexHull ℝ (A : Set E) \ (A : Set E)}) := by
  refine ⟨volume.real (convexHull ℝ (A : Set E)), ?_⟩
  rintro _ ⟨S, ⟨-, hS⟩, rfl⟩
  exact measureReal_mono (hS.trans Set.sdiff_subset) A.isCompact.convexHull.measure_lt_top.ne

/-- `ce A` is nonnegative for every `A : NonemptyCompacts E`. -/
theorem ce_nonneg (A : NonemptyCompacts E) : 0 ≤ ce A := by
  rw [ce_def]
  exact div_nonneg (le_csSup (ce_num_bddAbove A)
    ⟨∅, ⟨convex_empty, Set.empty_subset _⟩, measureReal_empty⟩) measureReal_nonneg

/-- `ce A ≤ 1` for every `A : NonemptyCompacts E`. -/
theorem ce_le_one (A : NonemptyCompacts E) : ce A ≤ 1 := by
  rw [ce_def]
  refine div_le_one_of_le₀ (csSup_le (ce_num_nonempty A) ?_) measureReal_nonneg
  rintro _ ⟨S, ⟨-, hS⟩, rfl⟩
  exact measureReal_mono (hS.trans Set.sdiff_subset) A.isCompact.convexHull.measure_lt_top.ne
end CeFiniteDim
end CeMeasure

section CiMeasure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]

/-- Interior largest-convex-subset ratio
$m_{\mathrm{CI}}(A) = \sup\{\lambda(S) : S \text{ convex},\ S \subseteq A\} / \lambda(A)$. -/
noncomputable def ci (A : NonemptyCompacts E) : ℝ :=
  sSup ((fun S : Set E ↦ volume.real S) '' {S : Set E | Convex ℝ S ∧ S ⊆ (A : Set E)}) /
    volume.real (A : Set E)
theorem ci_def (A : NonemptyCompacts E) :
    ci A =
      sSup ((fun S : Set E ↦ volume.real S) '' {S : Set E | Convex ℝ S ∧ S ⊆ (A : Set E)}) /
        volume.real (A : Set E) := rfl

/-- Literally printed infimum expression from Section 4.1, item 5:
$\inf\{\lambda(S) : S \text{ convex},\ S \subseteq A\} / \lambda(A)$. -/
noncomputable def ciPrinted (A : NonemptyCompacts E) : ℝ :=
  sInf ((fun S : Set E ↦ volume.real S) '' {S : Set E | Convex ℝ S ∧ S ⊆ (A : Set E)}) /
    volume.real (A : Set E)
theorem ciPrinted_def (A : NonemptyCompacts E) :
    ciPrinted A =
      sInf ((fun S : Set E ↦ volume.real S) '' {S : Set E | Convex ℝ S ∧ S ⊆ (A : Set E)}) /
        volume.real (A : Set E) := rfl

/-- The set of volumes in the numerator of `ci A` is nonempty (witnessed by `∅`). -/
theorem ci_num_nonempty (A : NonemptyCompacts E) :
    ((fun S : Set E ↦ volume.real S) '' {S : Set E | Convex ℝ S ∧ S ⊆ (A : Set E)}).Nonempty :=
  ⟨0, ∅, ⟨convex_empty, Set.empty_subset _⟩, measureReal_empty⟩

/-- The printed infimum formulation `ciPrinted A` is identically `0` on `NonemptyCompacts E`. -/
theorem ciPrinted_eq_zero (A : NonemptyCompacts E) : ciPrinted A = 0 := by
  have hleast : IsLeast
      ((fun S : Set E ↦ volume.real S) '' {S : Set E | Convex ℝ S ∧ S ⊆ (A : Set E)}) 0 := by
    refine ⟨⟨∅, ⟨convex_empty, Set.empty_subset _⟩, measureReal_empty⟩, ?_⟩
    rintro _ ⟨S, -, rfl⟩; exact measureReal_nonneg
  rw [ciPrinted_def, hleast.csInf_eq, zero_div]

section CiFiniteOnCompacts
variable [IsFiniteMeasureOnCompacts (volume : Measure E)]

/-- When `volume` is finite on compacts, the numerator set of `ci A` is bounded above by
`volume.real A`. -/
theorem ci_num_bddAbove (A : NonemptyCompacts E) :
    BddAbove ((fun S : Set E ↦ volume.real S) '' {S : Set E | Convex ℝ S ∧ S ⊆ (A : Set E)}) := by
  refine ⟨volume.real (A : Set E), ?_⟩
  rintro _ ⟨S, ⟨-, hS⟩, rfl⟩
  exact measureReal_mono hS A.isCompact.measure_lt_top.ne

/-- `ci A` is nonnegative for every `A : NonemptyCompacts E`. -/
theorem ci_nonneg (A : NonemptyCompacts E) : 0 ≤ ci A := by
  rw [ci_def]
  exact div_nonneg (le_csSup (ci_num_bddAbove A)
    ⟨∅, ⟨convex_empty, Set.empty_subset _⟩, measureReal_empty⟩) measureReal_nonneg

/-- `ci A ≤ 1` for every `A : NonemptyCompacts E`. -/
theorem ci_le_one (A : NonemptyCompacts E) : ci A ≤ 1 := by
  rw [ci_def]
  refine div_le_one_of_le₀ (csSup_le (ci_num_nonempty A) ?_) measureReal_nonneg
  rintro _ ⟨S, ⟨-, hS⟩, rfl⟩
  exact measureReal_mono hS A.isCompact.measure_lt_top.ne

/-- If `A` is convex and has positive real volume, then `ci A = 1`. -/
theorem ci_eq_one_of_convex {A : NonemptyCompacts E} (hconv : Convex ℝ (A : Set E))
    (hvol : 0 < volume.real (A : Set E)) : ci A = 1 := by
  have hsup : sSup ((fun S : Set E ↦ volume.real S) ''
      {S : Set E | Convex ℝ S ∧ S ⊆ (A : Set E)}) = volume.real (A : Set E) := by
    refine le_antisymm (csSup_le (ci_num_nonempty A) ?_)
      (le_csSup (ci_num_bddAbove A) ⟨(A : Set E), ⟨hconv, Set.Subset.rfl⟩, rfl⟩)
    rintro _ ⟨S, ⟨-, hS⟩, rfl⟩
    exact measureReal_mono hS A.isCompact.measure_lt_top.ne
  rw [ci_def, hsup, div_self hvol.ne']
end CiFiniteOnCompacts
end CiMeasure

end ConvexityMeasure

end Papers.arxiv_2306_02041
