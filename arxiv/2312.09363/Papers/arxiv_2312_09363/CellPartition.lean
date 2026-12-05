module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "A continuous field of Roe
   algebras", arXiv:2312.09363 (2025-03-05 revision), https://arxiv.org/abs/2312.09363. Original
   paper copyright (c) 2023-2025 V. Manuilov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2312_09363.ControlledDelone

import Mathlib.Analysis.Real.Cardinality
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Delone Cell Partitions and Null-Boundary Weighted Voronoi Cells

This module formalizes the Delone cell partition theory of V. Manuilov, *A continuous field of Roe
algebras*, `arXiv:2312.09363` (2025-03-05 revision): inner `δ`-erosions `A^{(-δ)}`, Zorn existence
of open Delone cell partitions, and a repaired weighted-Voronoi construction yielding open Delone
cell partitions with `μ`-null complement, `μ`-null pairwise boundary overlaps, and dense orthogonal
`L²` direct sum. (An explicit counterexample on `(ℝ, volume)` showing that the un-strengthened
hypotheses `(V1)–(V4)` do not imply null shared boundaries or `L²` completeness is provided in
`Papers.arxiv_2312_09363.CellBoundaryErratum`.)

## Main declarations

* `innerErosion`: guarded inner `δ`-erosion `A^{(-δ)} = {x : X | ofReal δ < infEDist x Aᶜ}`.
* `iUnion_innerErosion_inv_succ_eq`,
  `exists_measure_sdiff_innerErosion_lt`: exhaustion of open sets by inner erosions
  and automatic inner-erosion measure regularity for finite-measure open sets.
* `CellL2.restrictCLM`, `CellL2.zeroExtendLI`,
  `CellL2.supportedSubmodule`, `CellL2.isHilbertSum_zeroExtendLI`,
  `CellL2.hilbertSumEquiv`,
  `CellL2.not_finiteDimensional_restrict_of_isOpen_of_perfectSpace`: cell restriction,
  isometric zero-extension, Hilbert direct-sum equivalence `L²(X) ≃ₗᵢ ⊕₂_{u ∈ D} L²(V_u)`
  under `μ ((⋃ u, V u)ᶜ) = 0`, and infinite-dimensionality of `L²(U)` without isolated points.
* `IsManuilovPartition`, `exists_isManuilovPartition`,
  `exists_isManuilovPartition_of_uniform_ball_measure`: Zorn existence of open Delone
  cell partitions.
* `IsNullBoundaryPartition`, `weightedVoronoiCell`,
  `exists_weightedVoronoi_nullBoundaryPartition`,
  `exists_isNullBoundaryPartition`,
  `exists_isNullBoundaryPartition_of_uniform_ball_measure`: repaired weighted-Voronoi
  null-boundary Delone partitions with `μ`-null complement, `μ`-null pairwise boundary overlaps,
  and Hilbert direct-sum isomorphism `L²(X) ≃ₗᵢ ⊕₂_{u ∈ D} L²(V u)`.

## Source correspondence

* `\label{S5}` (lines 423–470) — `innerErosion`, `IsManuilovPartition`,
  `exists_isManuilovPartition`,
  `exists_isManuilovPartition_of_uniform_ball_measure`.
* Line 472 (repaired claim) — `IsNullBoundaryPartition`,
  `weightedVoronoiCell`, `exists_weightedVoronoi_nullBoundaryPartition`,
  `exists_isNullBoundaryPartition`, `CellL2.hilbertSumEquiv`.

## Formalization Notes

* Boundary overlap and `L²` direct-sum decomposition from `(V1)–(V3)` (line 472): line 472 claims
  that `(V1)–(V3)` imply `μ(\overline{V}_u \cap \overline{V}_v) = 0` for `u ≠ v` and
  `L²(X) = \bigoplus_{u \in D} L²(V_u)`. This fails in general (see
  `Papers.arxiv_2312_09363.CellBoundaryErratum`); the repaired weighted-Voronoi theorem
  `exists_weightedVoronoi_nullBoundaryPartition` restores null pairwise boundary
  intersections, null complement, and the `L²` Hilbert direct sum.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

open Metric
namespace Papers.arxiv_2312_09363

/-! ### Inner `δ`-erosion `A^{(-δ)}` -/

section InnerErosion

variable {X : Type*} [MetricSpace X]

/-- Inner `δ`-erosion `A^{(-δ)}` of a subset `A ⊆ X`, defined as the set of points whose extended
infimum distance to `Aᶜ` strictly exceeds `ENNReal.ofReal δ`. Whenever `Aᶜ` is nonempty and
`0 ≤ δ`, this agrees with `{x : X | δ < Metric.infDist x Aᶜ}`, while for `A = Set.univ` it
evaluates to `Set.univ` rather than collapsing under `Metric.infDist x ∅ = 0`. -/
def innerErosion (δ : ℝ) (A : Set X) : Set X :=
  {x : X | ENNReal.ofReal δ < infEDist x Aᶜ}

lemma innerErosion_def (δ : ℝ) (A : Set X) :
    innerErosion δ A = {x : X | ENNReal.ofReal δ < infEDist x Aᶜ} := rfl

@[simp, grind =]
lemma mem_innerErosion_iff {δ : ℝ} {A : Set X} {x : X} :
    x ∈ innerErosion δ A ↔ ENNReal.ofReal δ < infEDist x Aᶜ := Iff.rfl

/-- `innerErosion δ A` is the complement of the closed `δ`-thickening of `Aᶜ`. -/
theorem innerErosion_eq_compl_cthickening (δ : ℝ) (A : Set X) :
    innerErosion δ A = (cthickening δ Aᶜ)ᶜ := by
  ext x; simp [innerErosion_def, mem_cthickening_iff]

/-- Every inner `δ`-erosion is an open set. -/
theorem isOpen_innerErosion (δ : ℝ) (A : Set X) : IsOpen (innerErosion δ A) := by
  rw [innerErosion_eq_compl_cthickening]; exact isClosed_cthickening.isOpen_compl

/-- The inner `δ`-erosion of the empty set is empty. -/
@[simp]
theorem innerErosion_empty (δ : ℝ) : innerErosion δ (∅ : Set X) = ∅ := by
  ext x; simp [innerErosion_def, infEDist_zero_of_mem (mem_univ x)]

/-- The inner `δ`-erosion of `Set.univ` is `Set.univ`. -/
@[simp]
theorem innerErosion_univ (δ : ℝ) : innerErosion δ (Set.univ : Set X) = Set.univ := by
  ext x; simp [innerErosion_def, ENNReal.ofReal_lt_top]

/-- For `δ ≤ 0`, `innerErosion δ A` coincides with `interior A`. -/
theorem innerErosion_of_nonpos {δ : ℝ} (hδ : δ ≤ 0) (A : Set X) :
    innerErosion δ A = interior A := by
  rw [innerErosion_eq_compl_cthickening, cthickening_of_nonpos hδ, interior_eq_compl_closure_compl]

/-- At `δ = 0`, `innerErosion 0 A` equals `interior A`. -/
@[simp]
theorem innerErosion_zero (A : Set X) : innerErosion 0 A = interior A :=
  innerErosion_of_nonpos le_rfl A

/-- Monotonicity of `innerErosion` with respect to set inclusion. -/
theorem innerErosion_mono {δ : ℝ} {A B : Set X} (hAB : A ⊆ B) :
    innerErosion δ A ⊆ innerErosion δ B := by
  rw [innerErosion_eq_compl_cthickening, innerErosion_eq_compl_cthickening]
  exact compl_subset_compl.mpr (cthickening_subset_of_subset δ (compl_subset_compl.mpr hAB))

/-- Antitonicity of `innerErosion` with respect to the erosion radius `δ`. -/
theorem innerErosion_anti {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (A : Set X) :
    innerErosion δ₂ A ⊆ innerErosion δ₁ A := by
  rw [innerErosion_eq_compl_cthickening, innerErosion_eq_compl_cthickening]
  exact compl_subset_compl.mpr (cthickening_mono hδ Aᶜ)

/-- For `0 ≤ δ`, `innerErosion δ A` is contained in `interior A`. -/
theorem innerErosion_subset_interior {δ : ℝ} (hδ : 0 ≤ δ) (A : Set X) :
    innerErosion δ A ⊆ interior A :=
  (innerErosion_anti hδ A).trans_eq (innerErosion_zero A)

/-- For `0 ≤ δ`, `innerErosion δ A` is contained in `A`. -/
theorem innerErosion_subset {δ : ℝ} (hδ : 0 ≤ δ) (A : Set X) :
    innerErosion δ A ⊆ A :=
  (innerErosion_subset_interior hδ A).trans interior_subset

/-- Whenever `Aᶜ` is nonempty and `0 ≤ δ`, `innerErosion δ A` coincides with
`{x : X | δ < Metric.infDist x Aᶜ}`. -/
theorem innerErosion_eq_setOf_lt_infDist {δ : ℝ} {A : Set X} (hδ : 0 ≤ δ) (hA : Aᶜ.Nonempty) :
    innerErosion δ A = {x : X | δ < infDist x Aᶜ} := by
  ext x; exact ENNReal.ofReal_lt_iff_lt_toReal hδ (infEDist_ne_top hA)

/-- Membership in `innerErosion δ A` via `Metric.infDist` when `0 ≤ δ` and `Aᶜ.Nonempty`. -/
theorem mem_innerErosion_iff_lt_infDist {δ : ℝ} {A : Set X} {x : X} (hδ : 0 ≤ δ)
    (hA : Aᶜ.Nonempty) :
    x ∈ innerErosion δ A ↔ δ < infDist x Aᶜ := by
  rw [innerErosion_eq_setOf_lt_infDist hδ hA, mem_ofPred_eq]

/-- Every point of `innerErosion δ A` (for `0 ≤ δ`) has distance strictly greater than `δ`
to every point outside `A`. -/
theorem lt_dist_of_mem_innerErosion {δ : ℝ} {A : Set X} {x y : X} (hδ : 0 ≤ δ)
    (hx : x ∈ innerErosion δ A) (hy : y ∉ A) : δ < dist x y := by
  have hlt : ENNReal.ofReal δ < edist x y := hx.trans_le (infEDist_le_edist_of_mem hy)
  rw [edist_dist] at hlt
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ).mp hlt

/-- If `x ∈ innerErosion δ A` with `0 ≤ δ`, then `Metric.closedBall x δ ⊆ A`. -/
theorem closedBall_subset_of_mem_innerErosion {δ : ℝ} {A : Set X} {x : X} (hδ : 0 ≤ δ)
    (hx : x ∈ innerErosion δ A) : closedBall x δ ⊆ A := by
  intro y hy; by_contra hyA
  have hlt := lt_dist_of_mem_innerErosion hδ hx hyA
  rw [mem_closedBall, dist_comm] at hy
  exact hlt.not_ge hy

/-- If `x ∈ innerErosion δ A` with `0 ≤ δ`, then `Metric.ball x δ ⊆ A`. -/
theorem ball_subset_of_mem_innerErosion {δ : ℝ} {A : Set X} {x : X} (hδ : 0 ≤ δ)
    (hx : x ∈ innerErosion δ A) : ball x δ ⊆ A :=
  ball_subset_closedBall.trans (closedBall_subset_of_mem_innerErosion hδ hx)

/-- If `0 ≤ δ < r` and `Metric.ball x r ⊆ A`, then `x ∈ innerErosion δ A`. -/
theorem mem_innerErosion_of_ball_subset {δ r : ℝ} {A : Set X} {x : X} (hδ : 0 ≤ δ)
    (hδr : δ < r) (hsub : ball x r ⊆ A) : x ∈ innerErosion δ A := by
  rw [mem_innerErosion_iff]
  have hr_pos : 0 < r := hδ.trans_lt hδr
  have hle : ENNReal.ofReal r ≤ infEDist x Aᶜ := by
    refine le_infEDist.mpr fun y hy ↦ ?_
    have hy_not : y ∉ ball x r := fun hyb ↦ hy (hsub hyb)
    rw [mem_ball, dist_comm, not_lt] at hy_not
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal hy_not
  exact ((ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hδr).trans_le hle

/-- If `0 < δ` and `Metric.ball x (2 * δ) ⊆ A`, then `x ∈ innerErosion δ A`. -/
theorem mem_innerErosion_of_ball_two_mul_subset {δ : ℝ} {A : Set X} {x : X} (hδ : 0 < δ)
    (hsub : ball x (2 * δ) ⊆ A) : x ∈ innerErosion δ A :=
  mem_innerErosion_of_ball_subset hδ.le (by linarith) hsub

/-- Every open set `U` in a metric space is the ascending union of its inner
`(n + 1)⁻¹`-erosions. -/
theorem iUnion_innerErosion_inv_succ_eq {U : Set X} (hU : IsOpen U) :
    (⋃ n : ℕ, innerErosion (1 / ((n : ℝ) + 1)) U) = U := by
  refine Subset.antisymm
    (iUnion_subset fun _ ↦ innerErosion_subset (by positivity) U) fun x hx ↦ ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
  have hn_lt : 1 / ((n : ℝ) + 1) < r :=
    (one_div_lt (by positivity) hr).mpr (hn.trans (lt_add_one (n : ℝ)))
  exact mem_iUnion.mpr ⟨n, mem_innerErosion_of_ball_subset (by positivity) hn_lt hball⟩

/-- Over a proper metric space, the inner `δ`-erosion (`0 < δ`) of any open set `U` equals
`{x ∈ U | ∀ y ∉ U, δ < dist x y}`. -/
theorem innerErosion_eq_setOf_forall_lt_dist [ProperSpace X] {δ : ℝ} {U : Set X}
    (hU : IsOpen U) (hδ : 0 < δ) :
    innerErosion δ U = {x ∈ U | ∀ y ∉ U, δ < dist x y} := by
  ext x
  refine ⟨fun hx ↦ ⟨innerErosion_subset hδ.le U hx,
    fun y hy ↦ lt_dist_of_mem_innerErosion hδ.le hx hy⟩, ?_⟩
  rintro ⟨_, hdist⟩
  rcases Uᶜ.eq_empty_or_nonempty with h_emp | h_ne
  · rw [compl_empty_iff] at h_emp; subst h_emp; simp
  · obtain ⟨y, hy, h_eq⟩ := hU.isClosed_compl.exists_infDist_eq_dist h_ne x
    rw [mem_innerErosion_iff_lt_infDist hδ.le h_ne, h_eq]; exact hdist y hy

end InnerErosion

/-! ### Delone separation balls, local finiteness, and countability -/

section DeloneGeometry

variable {X : Type*} [MetricSpace X]

/-- If `D ⊆ X` has at least two distinct points, then `deloneSep D ≠ ⊤`. -/
theorem deloneSep_ne_top_of_nontrivial {D : Set X} (hD : D.Nontrivial) : deloneSep D ≠ ⊤ := by
  obtain ⟨x, hx, y, hy, hne⟩ := hD
  rw [deloneSep_def]
  have hle : (⨅ (a : D) (b : D) (_ : (a : X) ≠ b), ENNReal.ofReal (dist a.1 b.1)) ≤
      ENNReal.ofReal (dist x y) := by
    have h1 := iInf_le (fun a : D ↦ ⨅ (b : D) (_ : (a : X) ≠ b), ENNReal.ofReal (dist a.1 b.1))
      ⟨x, hx⟩
    have h2 := iInf_le (fun b : D ↦ ⨅ (_ : x ≠ b.1), ENNReal.ofReal (dist x b.1)) ⟨y, hy⟩
    exact h1.trans (h2.trans (iInf_le (fun _ : x ≠ y ↦ ENNReal.ofReal (dist x y)) hne))
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- Every nontrivial Delone set has strictly positive real separation `(deloneSep D).toReal`. -/
theorem IsDeloneSet.toReal_deloneSep_pos {D : Set X} (hD : IsDeloneSet D) (hnt : D.Nontrivial) :
    0 < (deloneSep D).toReal :=
  ENNReal.toReal_pos hD.deloneSep_pos.ne' (deloneSep_ne_top_of_nontrivial hnt)

/-- Every nontrivial subset `D ⊆ X` is `(deloneSep D).toReal`-discrete. -/
theorem isRDiscrete_toReal_deloneSep {D : Set X} (hnt : D.Nontrivial) :
    IsRDiscrete (deloneSep D).toReal D := by
  rw [← ofReal_le_deloneSep_iff, ENNReal.ofReal_toReal (deloneSep_ne_top_of_nontrivial hnt)]

/-- On a nontrivial subset `D ⊆ X`, the `edist`-ball of radius `deloneSep D / ofReal k` (`0 < k`)
coincides with the metric ball `Metric.ball u ((deloneSep D).toReal / k)`. -/
theorem setOf_edist_lt_deloneSep_div_eq_ball {D : Set X} (hnt : D.Nontrivial) (u : X) {k : ℝ}
    (hk : 0 < k) :
    {x : X | edist x u < deloneSep D / ENNReal.ofReal k} = ball u ((deloneSep D).toReal / k) := by
  have hne_top : deloneSep D ≠ ⊤ := deloneSep_ne_top_of_nontrivial hnt
  have hdiv : deloneSep D / ENNReal.ofReal k = ENNReal.ofReal ((deloneSep D).toReal / k) := by
    rw [ENNReal.ofReal_div_of_pos hk, ENNReal.ofReal_toReal hne_top]
  ext x; rw [mem_ofPred_eq, mem_ball, edist_dist, hdiv]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg

/-- On a nontrivial subset `D ⊆ X`, `{x | edist x u < deloneSep D / 2}` equals
`Metric.ball u ((deloneSep D).toReal / 2)`. -/
theorem setOf_edist_lt_deloneSep_div_two_eq_ball {D : Set X} (hnt : D.Nontrivial) (u : X) :
    {x : X | edist x u < deloneSep D / 2} = ball u ((deloneSep D).toReal / 2) := by
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by norm_num]
  exact setOf_edist_lt_deloneSep_div_eq_ball hnt u two_pos

/-- On a nontrivial subset `D ⊆ X`, `{x | edist x u < deloneSep D / 4}` equals
`Metric.ball u ((deloneSep D).toReal / 4)`. -/
theorem setOf_edist_lt_deloneSep_div_four_eq_ball {D : Set X} (hnt : D.Nontrivial) (u : X) :
    {x : X | edist x u < deloneSep D / 4} = ball u ((deloneSep D).toReal / 4) := by
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 from by norm_num]
  exact setOf_edist_lt_deloneSep_div_eq_ball hnt u (by norm_num)

/-- The half-separation `edist`-balls `{x : X | edist x u.1 < deloneSep D / 2}` around points of
`D` are pairwise disjoint. -/
theorem pairwise_disjoint_edist_lt_deloneSep_div_two (D : Set X) :
    Pairwise (fun u v : D ↦
      Disjoint {x : X | edist x u.1 < deloneSep D / 2}
        {x : X | edist x v.1 < deloneSep D / 2}) := by
  intro u v huv; refine Set.disjoint_left.mpr fun x hxu hxv ↦ ?_
  have huv_val : (u : X) ≠ v := Subtype.val_injective.ne huv
  have hsep : deloneSep D ≤ edist u.1 v.1 := by
    rw [edist_dist, deloneSep_def]
    have h1 := iInf_le (fun a : D ↦ ⨅ (b : D) (_ : (a : X) ≠ b), ENNReal.ofReal (dist a.1 b.1)) u
    have h2 := iInf_le (fun b : D ↦ ⨅ (_ : (u : X) ≠ b), ENNReal.ofReal (dist u.1 b.1)) v
    exact h1.trans (h2.trans (iInf_le _ huv_val))
  have htri : edist u.1 v.1 ≤ edist x u.1 + edist x v.1 := by
    rw [edist_comm x u.1]; exact edist_triangle u.1 x v.1
  have hlt : edist x u.1 + edist x v.1 < deloneSep D :=
    (ENNReal.add_lt_add hxu hxv).trans_eq (ENNReal.add_halves (deloneSep D))
  exact (hsep.trans htri).not_gt hlt

/-- In a nonempty metric space without isolated points, every half-separation `edist`-ball of a
Delone set `D` is contained in `Metric.ball u.1 (2 * deloneCovRad D)`. -/
theorem IsDeloneSet.edist_lt_deloneSep_div_two_subset_ball [Nonempty X] [PerfectSpace X]
    {D : Set X} (hD : IsDeloneSet D) (u : D) :
    {x : X | edist x u.1 < deloneSep D / 2} ⊆ ball u.1 (2 * deloneCovRad D) := by
  intro x hx
  have hR_pos : 0 < deloneCovRad D := hD.deloneCovRad_pos
  obtain ⟨w, hwD, hxw⟩ := hD.isRDense_deloneCovRad_add (half_pos hR_pos) x
  by_cases hwu : w = u.1
  · subst hwu; rw [mem_ball]; linarith
  · have hsep : deloneSep D ≤ edist w u.1 := by
      rw [edist_dist, deloneSep_def]
      have h1 := iInf_le (fun a : D ↦ ⨅ (b : D) (_ : (a : X) ≠ b), ENNReal.ofReal (dist a.1 b.1))
        ⟨w, hwD⟩
      have h2 := iInf_le (fun b : D ↦ ⨅ (_ : w ≠ b.1), ENNReal.ofReal (dist w b.1)) u
      exact h1.trans (h2.trans (iInf_le _ hwu))
    have hlt_edist : edist x u.1 < edist x w := by
      by_contra hge; push Not at hge
      have htri : edist w u.1 ≤ edist x w + edist x u.1 := by
        rw [edist_comm x w]; exact edist_triangle w x u.1
      have hlt : edist x w + edist x u.1 < deloneSep D :=
        (ENNReal.add_lt_add (hge.trans_lt hx) hx).trans_eq (ENNReal.add_halves (deloneSep D))
      exact (hsep.trans htri).not_gt hlt
    rw [edist_dist, edist_dist] at hlt_edist
    have hlt_dist : dist x u.1 < dist x w :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mp hlt_edist
    rw [mem_ball]; linarith

/-- Every `r`-discrete subset (`0 < r`) has finite intersection with every compact set. -/
theorem IsRDiscrete.finite_inter_isCompact {r : ℝ} {D K : Set X} (hr : 0 < r)
    (hD : IsRDiscrete r D) (hK : IsCompact K) : (D ∩ K).Finite := by
  have hDK_comp : IsCompact (D ∩ K) := hK.inter_left (hD.isClosed hr)
  obtain ⟨t, ht_cov⟩ := hDK_comp.elim_finite_subcover
    (fun y : X ↦ ball y (r / 2)) (fun _ ↦ isOpen_ball)
    (fun y _ ↦ mem_iUnion.mpr ⟨y, mem_ball_self (half_pos hr)⟩)
  refine (t.finite_toSet.biUnion (t := fun y : X ↦ D ∩ ball y (r / 2)) fun y _ ↦ ?_).subset ?_
  · refine Set.Subsingleton.finite fun a ha b hb ↦ ?_; by_contra hne
    have htri : dist a b ≤ dist a y + dist y b := dist_triangle a y b
    rw [dist_comm y b] at htri
    linarith [hD a ha.1 b hb.1 hne, mem_ball.mp ha.2, mem_ball.mp hb.2]
  · intro x hx
    obtain ⟨y, hy_t, hxy⟩ := mem_iUnion₂.mp (ht_cov hx)
    exact mem_biUnion hy_t ⟨hx.1, hxy⟩

/-- Every Delone set has finite intersection with every compact set. -/
theorem IsDeloneSet.finite_inter_isCompact {D K : Set X} (hD : IsDeloneSet D) (hK : IsCompact K) :
    (D ∩ K).Finite := by
  rw [isDeloneSet_iff] at hD; obtain ⟨r, _, hr⟩ := hD; rw [isDeloneWith_iff] at hr
  exact hr.2.2.1.finite_inter_isCompact hr.1 hK

/-- Over a proper metric space, every Delone set has finite intersection with every closed ball. -/
theorem IsDeloneSet.finite_inter_closedBall [ProperSpace X] {D : Set X} (hD : IsDeloneSet D)
    (x : X) (R : ℝ) : (D ∩ closedBall x R).Finite :=
  hD.finite_inter_isCompact (isCompact_closedBall x R)

/-- Over a proper metric space, every Delone set is countable. -/
theorem IsDeloneSet.countable [ProperSpace X] {D : Set X} (hD : IsDeloneSet D) : D.Countable := by
  rcases isEmpty_or_nonempty X with _ | hne
  · exact Set.to_countable D
  · obtain ⟨x₀⟩ := hne
    have h_eq : D = ⋃ n : ℕ, D ∩ closedBall x₀ (n : ℝ) := by
      ext x; simp only [mem_iUnion, mem_inter_iff, mem_closedBall]
      refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (dist x x₀); exact ⟨n, hx, hn⟩
    rw [h_eq]; exact countable_iUnion fun n ↦ (hD.finite_inter_closedBall x₀ (n : ℝ)).countable

/-- Over a proper metric space, any family of sets `A : D → Set X` indexed by a Delone set `D` and
uniformly bounded in radius around `u.1` is locally finite. -/
theorem IsDeloneSet.locallyFinite_of_subset_closedBall [ProperSpace X] {D : Set X}
    (hD : IsDeloneSet D) {A : D → Set X} {S : ℝ} (hS : ∀ u : D, A u ⊆ closedBall u.1 S) :
    LocallyFinite A := by
  intro x; refine ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩
  have hfin : (D ∩ closedBall x (max S 0 + 1)).Finite :=
    hD.finite_inter_closedBall x (max S 0 + 1)
  refine (hfin.preimage Subtype.val_injective.injOn).subset fun u ⟨y, hyA, hyx⟩ ↦ ⟨u.2, ?_⟩
  rw [mem_closedBall, dist_comm]
  have hyu : dist y u.1 ≤ S := mem_closedBall.mp (hS u hyA)
  have hdx : dist y x < 1 := mem_ball.mp hyx
  have htri : dist x u.1 ≤ dist x y + dist y u.1 := dist_triangle x y u.1
  rw [dist_comm x y] at htri
  linarith [le_max_left S 0]

end DeloneGeometry



/-! ### Inner-erosion measure regularity -/

/-- Every finite-measure open subset `U` of a metric space satisfies inner-erosion measure
regularity: for each `ε > 0` there exists `δ > 0` with
`μ (U \ innerErosion δ U) < ENNReal.ofReal ε`. -/
theorem exists_measure_sdiff_innerErosion_lt {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {U : Set X} (hU : IsOpen U) (hμU : μ U ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, μ (U \ innerErosion δ U) < ENNReal.ofReal ε := by
  let E : ℕ → Set X := fun n ↦ U \ innerErosion (1 / ((n : ℝ) + 1)) U
  have hE_meas : ∀ n, NullMeasurableSet (E n) μ := fun n ↦
    (hU.measurableSet.diff (isOpen_innerErosion _ U).measurableSet).nullMeasurableSet
  have hE_anti : Antitone E := fun m n hmn ↦ by
    have hle_nat : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact sdiff_subset_sdiff_right
      (innerErosion_anti (one_div_le_one_div_of_le (by positivity) hle_nat) U)
  have hE_fin : ∃ n, μ (E n) ≠ ⊤ := ⟨0, ((measure_mono sdiff_subset).trans_lt hμU.lt_top).ne⟩
  have hE_inter : (⋂ n : ℕ, E n) = ∅ := by
    rw [← sdiff_iUnion, iUnion_innerErosion_inv_succ_eq hU, Set.sdiff_self]
  have h_tendsto : Tendsto (μ ∘ E) atTop (𝓝 0) := by
    simpa [hE_inter] using tendsto_measure_iInter_atTop hE_meas hE_anti hE_fin
  obtain ⟨n, hn⟩ := (h_tendsto.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn⟩

/-- If a subset `U` satisfies inner-erosion measure regularity, then along any sequence
`δ : ℕ → ℝ` tending to `0`, `μ (U \ innerErosion (δ n) U)` tends to `0`. -/
theorem tendsto_measure_sdiff_innerErosion_zero {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {U : Set X}
    (hreg : ∀ ε > 0, ∃ δ > 0, μ (U \ innerErosion δ U) < ENNReal.ofReal ε)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n ↦ μ (U \ innerErosion (δ n) U)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_atTop_zero.mpr fun η hη ↦ ?_
  set ε : ℝ := (min η 1).toReal
  have hmin_pos : 0 < min η 1 := lt_min hη zero_lt_one
  have hmin_ne_top : min η 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right η 1)
  obtain ⟨δ₀, hδ₀_pos, hμ_lt⟩ := hreg ε (ENNReal.toReal_pos hmin_pos.ne' hmin_ne_top)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hδ.eventually (gt_mem_nhds hδ₀_pos))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsub : U \ innerErosion (δ n) U ⊆ U \ innerErosion δ₀ U :=
    sdiff_subset_sdiff_right (innerErosion_anti (hN n hn).le U)
  have hofReal : ENNReal.ofReal ε ≤ η := by
    rw [ENNReal.ofReal_toReal hmin_ne_top]; exact min_le_left η 1
  exact (measure_mono hsub).trans (hμ_lt.le.trans hofReal)

/-! ### `L²` cell restriction, zero-extension, Hilbert direct sum, and infinite-dimensionality -/

namespace CellL2

section CellOperators

variable {α : Type*} [MeasurableSpace α] (𝕜 : Type*) [RCLike 𝕜] (μ : Measure α)

/-- Continuous linear restriction map `Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 (μ.restrict U)` onto a subset `U`. -/
noncomputable def restrictCLM (U : Set α) : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 (μ.restrict U) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).restrict U).toLp f
      map_add' := fun f g ↦ by
        refine Lp.ext ?_
        filter_upwards [((Lp.memLp (f + g)).restrict U).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp f).restrict U).toLp f) (((Lp.memLp g).restrict U).toLp g),
          ((Lp.memLp f).restrict U).coeFn_toLp, ((Lp.memLp g).restrict U).coeFn_toLp,
          ae_restrict_of_ae (Lp.coeFn_add f g)] with x hfg hadd hf hg hfg_orig
        rw [hfg, hadd, Pi.add_apply, hf, hg, hfg_orig, Pi.add_apply]
      map_smul' := fun c f ↦ by
        refine Lp.ext ?_
        filter_upwards [((Lp.memLp (c • f)).restrict U).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp f).restrict U).toLp f),
          ((Lp.memLp f).restrict U).coeFn_toLp,
          ae_restrict_of_ae (Lp.coeFn_smul c f)] with x hcf hsmul hf hcf_orig
        rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, hf, hcf_orig, Pi.smul_apply] }
    1
    fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_restrict_le f 2 μ U)

/-- Almost-everywhere evaluation of `CellL2.restrictCLM`. -/
theorem coeFn_restrictCLM {U : Set α} (f : Lp 𝕜 2 μ) :
    (restrictCLM 𝕜 μ U f : α → 𝕜) =ᵐ[μ.restrict U] f :=
  ((Lp.memLp f).restrict U).coeFn_toLp

/-- Isometric zero-extension `Lp 𝕜 2 (μ.restrict U) →ₗᵢ[𝕜] Lp 𝕜 2 μ` for a measurable set `U`. -/
noncomputable def zeroExtendLI {U : Set α} (hU : MeasurableSet U) :
    Lp 𝕜 2 (μ.restrict U) →ₗᵢ[𝕜] Lp 𝕜 2 μ where
  toFun g := ((memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr (Lp.memLp g)).toLp
    (U.indicator g)
  map_add' g₁ g₂ := by
    refine Lp.ext ?_
    have h_ae : ∀ᵐ x ∂μ, x ∈ U → (g₁ + g₂ : Lp 𝕜 2 (μ.restrict U)) x = g₁ x + g₂ x :=
      (ae_restrict_iff' hU).mp (Lp.coeFn_add g₁ g₂)
    filter_upwards [((memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr
        (Lp.memLp (g₁ + g₂))).coeFn_toLp,
      Lp.coeFn_add (((memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr
          (Lp.memLp g₁)).toLp (U.indicator g₁))
        (((memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr
          (Lp.memLp g₂)).toLp (U.indicator g₂)),
      ((memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr (Lp.memLp g₁)).coeFn_toLp,
      ((memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr (Lp.memLp g₂)).coeFn_toLp,
      h_ae] with x h12 hadd h1 h2 hx
    rw [h12, hadd, Pi.add_apply, h1, h2]
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU, indicator_of_mem hxU, indicator_of_mem hxU, hx hxU]
    · simp [hxU]
  map_smul' c g := by
    refine Lp.ext ?_
    have h_ae : ∀ᵐ x ∂μ, x ∈ U → (c • g : Lp 𝕜 2 (μ.restrict U)) x = c • g x :=
      (ae_restrict_iff' hU).mp (Lp.coeFn_smul c g)
    filter_upwards [((memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr
        (Lp.memLp (c • g))).coeFn_toLp,
      Lp.coeFn_smul c (((memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr
          (Lp.memLp g)).toLp (U.indicator g)),
      ((memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr (Lp.memLp g)).coeFn_toLp,
      h_ae] with x hcg hsmul hg hx
    rw [hcg, RingHom.id_apply, hsmul, Pi.smul_apply, hg]
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU, indicator_of_mem hxU, hx hxU]
    · simp [hxU]
  norm_map' g := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hU.nullMeasurableSet, ← Lp.norm_def]

/-- Almost-everywhere evaluation of `CellL2.zeroExtendLI`. -/
theorem coeFn_zeroExtendLI {U : Set α} (hU : MeasurableSet U) (g : Lp 𝕜 2 (μ.restrict U)) :
    (zeroExtendLI 𝕜 μ hU g : α → 𝕜) =ᵐ[μ] U.indicator g :=
  ((memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr (Lp.memLp g)).coeFn_toLp

/-- Restricting a zero-extended `L²` function recovers the original element. -/
@[simp]
theorem restrictCLM_zeroExtendLI {U : Set α} (hU : MeasurableSet U)
    (g : Lp 𝕜 2 (μ.restrict U)) :
    restrictCLM 𝕜 μ U (zeroExtendLI 𝕜 μ hU g) = g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_restrictCLM 𝕜 μ (zeroExtendLI 𝕜 μ hU g),
    ae_restrict_of_ae (coeFn_zeroExtendLI 𝕜 μ hU g),
    self_mem_ae_restrict hU] with x hres hext hxU
  rw [hres, hext, indicator_of_mem hxU]

/-- Adjointness of `CellL2.zeroExtendLI` and `CellL2.restrictCLM`. -/
theorem inner_zeroExtendLI_eq {U : Set α} (hU : MeasurableSet U)
    (g : Lp 𝕜 2 (μ.restrict U)) (f : Lp 𝕜 2 μ) :
    ⟪zeroExtendLI 𝕜 μ hU g, f⟫_𝕜 = ⟪g, restrictCLM 𝕜 μ U f⟫_𝕜 := by
  rw [L2.inner_def, L2.inner_def, ← integral_indicator hU]
  refine integral_congr_ae ?_
  have h_res : ∀ᵐ x ∂μ, x ∈ U → (restrictCLM 𝕜 μ U f : α → 𝕜) x = f x :=
    (ae_restrict_iff' hU).mp (coeFn_restrictCLM 𝕜 μ f)
  filter_upwards [coeFn_zeroExtendLI 𝕜 μ hU g, h_res] with x hext hres
  by_cases hxU : x ∈ U
  · rw [hext, indicator_of_mem hxU, indicator_of_mem hxU, hres hxU]
  · rw [hext, indicator_of_notMem hxU, indicator_of_notMem hxU, inner_zero_left]

/-- Zero-extended `L²` functions supported on disjoint measurable sets are orthogonal. -/
theorem inner_zeroExtendLI_of_disjoint {U₁ U₂ : Set α} (hU₁ : MeasurableSet U₁)
    (hU₂ : MeasurableSet U₂) (hdisj : Disjoint U₁ U₂)
    (g₁ : Lp 𝕜 2 (μ.restrict U₁)) (g₂ : Lp 𝕜 2 (μ.restrict U₂)) :
    ⟪zeroExtendLI 𝕜 μ hU₁ g₁, zeroExtendLI 𝕜 μ hU₂ g₂⟫_𝕜 = 0 := by
  rw [L2.inner_def]
  refine (integral_congr_ae (g := fun _ : α ↦ (0 : 𝕜)) ?_).trans (integral_zero α 𝕜)
  filter_upwards [coeFn_zeroExtendLI 𝕜 μ hU₁ g₁, coeFn_zeroExtendLI 𝕜 μ hU₂ g₂] with x h₁ h₂
  rw [h₁, h₂]
  by_cases hx₁ : x ∈ U₁
  · rw [indicator_of_notMem (Set.disjoint_left.mp hdisj hx₁), inner_zero_right]
  · rw [indicator_of_notMem hx₁, inner_zero_left]

/-- Submodule of `Lp 𝕜 2 μ` consisting of classes vanishing `μ`-almost everywhere outside `U`. -/
noncomputable def supportedSubmodule (U : Set α) : Submodule 𝕜 (Lp 𝕜 2 μ) where
  carrier := {f : Lp 𝕜 2 μ | (f : α → 𝕜) =ᵐ[μ.restrict Uᶜ] 0}
  zero_mem' := ae_restrict_of_ae (Lp.coeFn_zero 𝕜 2 μ)
  add_mem' {f g} hf hg := by
    change (↑(f + g) : α → 𝕜) =ᵐ[μ.restrict Uᶜ] 0
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_add f g), hf, hg] with x hadd hfx hgx
    rw [hadd, Pi.add_apply, hfx, hgx, Pi.zero_apply, add_zero]
  smul_mem' c {f} hf := by
    change (↑(c • f) : α → 𝕜) =ᵐ[μ.restrict Uᶜ] 0
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c f), hf] with x hsmul hfx
    rw [hsmul, Pi.smul_apply, hfx, Pi.zero_apply, smul_zero]

lemma mem_supportedSubmodule_iff {U : Set α} {f : Lp 𝕜 2 μ} :
    f ∈ supportedSubmodule 𝕜 μ U ↔ (f : α → 𝕜) =ᵐ[μ.restrict Uᶜ] 0 := Iff.rfl

/-- For any measurable set `U`, `CellL2.supportedSubmodule 𝕜 μ U` is the exact range of
`CellL2.zeroExtendLI 𝕜 μ hU`. -/
theorem range_zeroExtendLI_eq_supportedSubmodule {U : Set α} (hU : MeasurableSet U) :
    LinearMap.range (zeroExtendLI 𝕜 μ hU).toLinearMap = supportedSubmodule 𝕜 μ U := by
  ext f
  simp only [LinearMap.mem_range, LinearIsometry.coe_toLinearMap, mem_supportedSubmodule_iff]
  constructor
  · rintro ⟨g, rfl⟩
    filter_upwards [ae_restrict_of_ae (coeFn_zeroExtendLI 𝕜 μ hU g),
      self_mem_ae_restrict hU.compl] with x hext hxU
    rw [hext, indicator_of_notMem hxU, Pi.zero_apply]
  · intro hf
    refine ⟨restrictCLM 𝕜 μ U f, Lp.ext ?_⟩
    have h_on : ∀ᵐ x ∂μ, x ∈ U → (restrictCLM 𝕜 μ U f : α → 𝕜) x = f x :=
      (ae_restrict_iff' hU).mp (coeFn_restrictCLM 𝕜 μ f)
    have h_off : ∀ᵐ x ∂μ, x ∈ Uᶜ → (f : α → 𝕜) x = 0 := (ae_restrict_iff' hU.compl).mp hf
    filter_upwards [coeFn_zeroExtendLI 𝕜 μ hU (restrictCLM 𝕜 μ U f), h_on, h_off] with x hext h1 h2
    rw [hext]
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU, h1 hxU]
    · rw [indicator_of_notMem hxU, h2 hxU]

end CellOperators

section HilbertSumDecomposition

/-- An orthogonal family of measurable sets indexed by a countable type whose union has `μ`-null
complement induces an `IsHilbertSum` decomposition of `Lp 𝕜 2 μ` into the cell spaces
`Lp 𝕜 2 (μ.restrict (V u))`. -/
theorem isHilbertSum_zeroExtendLI {α ι 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜] [Countable ι]
    {μ : Measure α} {V : ι → Set α} (hV_meas : ∀ u : ι, MeasurableSet (V u))
    (hV_disj : Pairwise (fun u v : ι ↦ Disjoint (V u) (V v)))
    (hV_null : μ (⋃ u : ι, V u)ᶜ = 0) :
    IsHilbertSum 𝕜 (fun u : ι ↦ Lp 𝕜 2 (μ.restrict (V u)))
      (fun u : ι ↦ zeroExtendLI 𝕜 μ (hV_meas u)) := by
  have hOrtho : OrthogonalFamily 𝕜 (fun u : ι ↦ Lp 𝕜 2 (μ.restrict (V u)))
      (fun u : ι ↦ zeroExtendLI 𝕜 μ (hV_meas u)) :=
    fun u v huv g₁ g₂ ↦ inner_zeroExtendLI_of_disjoint 𝕜 μ (hV_meas u) (hV_meas v)
      (hV_disj huv) g₁ g₂
  refine IsHilbertSum.mk hOrtho ?_
  rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf_ortho
  have hf_res : ∀ u : ι, restrictCLM 𝕜 μ (V u) f = 0 := fun u ↦ by
    refine ext_inner_left 𝕜 fun g ↦ ?_
    rw [inner_zero_right, ← inner_zeroExtendLI_eq 𝕜 μ (hV_meas u) g f]
    exact (Submodule.mem_orthogonal _ f).mp hf_ortho (zeroExtendLI 𝕜 μ (hV_meas u) g)
      (Submodule.mem_iSup_of_mem u (LinearMap.mem_range_self _ g))
  have hf_ae_cell : ∀ u : ι, ∀ᵐ x ∂μ, x ∈ V u → (f : α → 𝕜) x = 0 := fun u ↦ by
    have h1 := (ae_restrict_iff' (hV_meas u)).mp (coeFn_restrictCLM 𝕜 μ (U := V u) f)
    have h2 : (restrictCLM 𝕜 μ (V u) f : α → 𝕜) =ᵐ[μ.restrict (V u)] 0 := by
      rw [hf_res u]; exact Lp.coeFn_zero 𝕜 2 (μ.restrict (V u))
    have h2' := (ae_restrict_iff' (hV_meas u)).mp h2
    filter_upwards [h1, h2'] with x hx1 hx2 hxU
    exact (hx1 hxU).symm.trans (hx2 hxU)
  have hf_ae_all : ∀ᵐ x ∂μ, ∀ u : ι, x ∈ V u → (f : α → 𝕜) x = 0 := ae_all_iff.mpr hf_ae_cell
  have hf_ae_compl : ∀ᵐ x ∂μ, x ∈ (⋃ u : ι, V u) := by rw [ae_iff]; exact hV_null
  refine Lp.ext (Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero 𝕜 2 μ).symm)
  filter_upwards [hf_ae_all, hf_ae_compl] with x hx_all hx_union
  obtain ⟨u, hu⟩ := mem_iUnion.mp hx_union
  exact hx_all u hu

/-- Canonical linear isometric equivalence
`Lp 𝕜 2 μ ≃ₗᵢ[𝕜] lp (fun u ↦ Lp 𝕜 2 (μ.restrict (V u))) 2` for a countable pairwise-disjoint
measurable cell family whose union has `μ`-null complement. -/
noncomputable def hilbertSumEquiv {α ι 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜] [Countable ι]
    {μ : Measure α} {V : ι → Set α} (hV_meas : ∀ u : ι, MeasurableSet (V u))
    (hV_disj : Pairwise (fun u v : ι ↦ Disjoint (V u) (V v)))
    (hV_null : μ (⋃ u : ι, V u)ᶜ = 0) :
    Lp 𝕜 2 μ ≃ₗᵢ[𝕜] lp (fun u : ι ↦ Lp 𝕜 2 (μ.restrict (V u))) 2 :=
  (isHilbertSum_zeroExtendLI hV_meas hV_disj hV_null).linearIsometryEquiv

end HilbertSumDecomposition

/-- Over any metric space without isolated points equipped with an open-positive Borel-compatible
measure, `Lp 𝕜 2 (μ.restrict U)` is infinite-dimensional for every nonempty open set `U` of finite
measure. -/
theorem not_finiteDimensional_restrict_of_isOpen_of_perfectSpace
    {X 𝕜 : Type*} [MetricSpace X] [PerfectSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [RCLike 𝕜] (μ : Measure X) [μ.IsOpenPosMeasure] {U : Set X} (hU : IsOpen U) (hne : U.Nonempty)
    (hfin : μ U ≠ ⊤) : ¬ FiniteDimensional 𝕜 (Lp 𝕜 2 (μ.restrict U)) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hex_near : ∀ s : ℝ, 0 < s → ∃ y : X, y ≠ x₀ ∧ dist y x₀ < s := fun s hs ↦ by
    have hmem : Metric.ball x₀ s \ {x₀} ∈ 𝓝[≠] x₀ :=
      sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds x₀ hs) {x₀}
    obtain ⟨y, hy_ball, hy_ne⟩ := (PerfectSpace.not_isolated x₀).nonempty_of_mem hmem
    exact ⟨y, mem_singleton_iff.not.mp hy_ne, Metric.mem_ball.mp hy_ball⟩
  choose nextPt hnext_ne hnext_lt using hex_near
  let step : {y : X // y ≠ x₀} → {y : X // y ≠ x₀} := fun y ↦
    ⟨nextPt (dist y.1 x₀ / 3) (div_pos (dist_pos.mpr y.2) (by norm_num)),
      hnext_ne (dist y.1 x₀ / 3) (div_pos (dist_pos.mpr y.2) (by norm_num))⟩
  let y₀ : {y : X // y ≠ x₀} :=
    ⟨nextPt (r₀ / 2) (half_pos hr₀), hnext_ne (r₀ / 2) (half_pos hr₀)⟩
  let pts : ℕ → {y : X // y ≠ x₀} := fun k ↦ Nat.rec y₀ (fun _ p ↦ step p) k
  have hd_pos : ∀ k : ℕ, 0 < dist (pts k).1 x₀ := fun k ↦ dist_pos.mpr (pts k).2
  have hd_step : ∀ k : ℕ, dist (pts (k + 1)).1 x₀ < dist (pts k).1 x₀ / 3 := fun k ↦
    hnext_lt (dist (pts k).1 x₀ / 3) (div_pos (hd_pos k) (by norm_num))
  have hd_lt_half : ∀ k : ℕ, dist (pts k).1 x₀ < r₀ / 2 := by
    intro k; induction k with
    | zero => exact hnext_lt (r₀ / 2) (half_pos hr₀)
    | succ k ih => linarith [hd_step k, hd_pos (k + 1)]
  have hd_mono : ∀ {j k : ℕ}, j < k → 3 * dist (pts k).1 x₀ < dist (pts j).1 x₀ := by
    intro j k hjk; induction k, hjk using Nat.le_induction with
    | base => linarith [hd_step j]
    | succ k _ ih => linarith [hd_step k, hd_pos (k + 1)]
  let A : ℕ → Set X := fun k ↦ Metric.ball (pts k).1 (dist (pts k).1 x₀ / 4)
  have hA_sub : ∀ k : ℕ, A k ⊆ U := fun k z hz ↦ hball₀ <| Metric.mem_ball.mpr <| by
    have hzk : dist z (pts k).1 < dist (pts k).1 x₀ / 4 := Metric.mem_ball.mp hz
    have htri : dist z x₀ ≤ dist z (pts k).1 + dist (pts k).1 x₀ := dist_triangle z (pts k).1 x₀
    linarith [hd_lt_half k]
  refine L2.not_finiteDimensional_of_pairwise_disjoint (A := A)
    (fun _ ↦ Metric.isOpen_ball.measurableSet) (fun k ↦ ?_) (fun _ ↦ ?_) ?_
  · rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, inter_eq_left.mpr (hA_sub k)]
    exact (Metric.isOpen_ball.measure_pos μ
      ⟨(pts k).1, Metric.mem_ball_self (by linarith [hd_pos k])⟩).ne'
  · rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
    exact ((measure_mono inter_subset_right).trans_lt hfin.lt_top).ne
  · intro j k hjk
    wlog hlt : j < k generalizing j k
    · exact (this hjk.symm ((Nat.lt_or_gt_of_ne hjk).resolve_left hlt)).symm
    refine Set.disjoint_left.mpr fun z hzj hzk ↦ ?_
    have h1 : dist z (pts j).1 < dist (pts j).1 x₀ / 4 := Metric.mem_ball.mp hzj
    have h2 : dist z (pts k).1 < dist (pts k).1 x₀ / 4 := Metric.mem_ball.mp hzk
    have htri1 : dist (pts j).1 x₀ ≤ dist (pts j).1 z + dist z x₀ := dist_triangle (pts j).1 z x₀
    have htri2 : dist z x₀ ≤ dist z (pts k).1 + dist (pts k).1 x₀ := dist_triangle z (pts k).1 x₀
    rw [dist_comm (pts j).1 z] at htri1
    linarith [hd_mono hlt, hd_pos k]

end CellL2

/-! ### Uniform ball-measure regularity helpers -/

section UniformBallMeasure

/-- If open balls of positive radius have uniformly bounded measure, then every compact subset has
finite measure (`IsFiniteMeasureOnCompacts μ`). -/
theorem isFiniteMeasureOnCompacts_of_uniform_ball_measure {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X}
    (hbg : ∀ R > 0, ∃ c > 0, ∃ C > 0, ∀ x : X,
      ENNReal.ofReal c ≤ μ (Metric.ball x R) ∧ μ (Metric.ball x R) ≤ ENNReal.ofReal C) :
    IsFiniteMeasureOnCompacts μ := by
  refine ⟨fun K hK ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · simp
  · obtain ⟨B, hB⟩ := hK.isBounded.subset_ball x₀
    set R : ℝ := max B 1
    obtain ⟨_, _, C, _, hC⟩ := hbg R (lt_of_lt_of_le one_pos (le_max_right B 1))
    have hsub : K ⊆ Metric.ball x₀ R := hB.trans (Metric.ball_subset_ball (le_max_left B 1))
    exact ((measure_mono hsub).trans (hC x₀).2).trans_lt ENNReal.ofReal_lt_top

/-- If open balls of positive radius have uniformly positive measure, then every nonempty open set
has positive measure (`μ.IsOpenPosMeasure`). -/
theorem isOpenPosMeasure_of_uniform_ball_measure {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X}
    (hbg : ∀ R > 0, ∃ c > 0, ∃ C > 0, ∀ x : X,
      ENNReal.ofReal c ≤ μ (Metric.ball x R) ∧ μ (Metric.ball x R) ≤ ENNReal.ofReal C) :
    μ.IsOpenPosMeasure := by
  refine ⟨fun U hU hne ↦ ?_⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨c, hc, _, _, hbounds⟩ := hbg R hR
  exact ((ENNReal.ofReal_pos.mpr hc).trans_le ((hbounds x).1.trans (measure_mono hball))).ne'

end UniformBallMeasure

/-! ### Manuilov cell partitions and Zorn existence -/

section ManuilovPartition

/-- A *Manuilov cell partition* associated with a Delone set `D ⊆ X` and a measure `μ` on `X` is a
family `V : D → Set X` of pairwise disjoint open subsets whose closures cover `X` such that each
`V u` contains `{x : X | edist x u.1 < deloneSep D / 2}`, is contained in
`Metric.ball u.1 (2 * deloneCovRad D)`, satisfies inner-erosion measure regularity, and has
infinite-dimensional complex `L²` space `Lp ℂ 2 (μ.restrict (V u))`. -/
def IsManuilovPartition {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (D : Set X) (V : D → Set X) : Prop :=
  (∀ u : D, IsOpen (V u)) ∧
  (∀ u : D, {x : X | edist x u.1 < deloneSep D / 2} ⊆ V u ∧
    V u ⊆ Metric.ball u.1 (2 * deloneCovRad D)) ∧
  Pairwise (fun u v : D ↦ Disjoint (V u) (V v)) ∧
  (⋃ u : D, closure (V u)) = Set.univ ∧
  (∀ u : D, ∀ ε > 0, ∃ δ > 0, μ (V u \ innerErosion δ (V u)) < ENNReal.ofReal ε) ∧
  (∀ u : D, ¬ FiniteDimensional ℂ (Lp ℂ 2 (μ.restrict (V u))))

lemma isManuilovPartition_def {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (D : Set X) (V : D → Set X) :
    IsManuilovPartition μ D V =
      ((∀ u : D, IsOpen (V u)) ∧
      (∀ u : D, {x : X | edist x u.1 < deloneSep D / 2} ⊆ V u ∧
        V u ⊆ Metric.ball u.1 (2 * deloneCovRad D)) ∧
      Pairwise (fun u v : D ↦ Disjoint (V u) (V v)) ∧
      (⋃ u : D, closure (V u)) = Set.univ ∧
      (∀ u : D, ∀ ε > 0, ∃ δ > 0, μ (V u \ innerErosion δ (V u)) < ENNReal.ofReal ε) ∧
      (∀ u : D, ¬ FiniteDimensional ℂ (Lp ℂ 2 (μ.restrict (V u))))) := rfl

@[simp, grind =]
lemma isManuilovPartition_iff {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {D : Set X} {V : D → Set X} :
    IsManuilovPartition μ D V ↔
      (∀ u : D, IsOpen (V u)) ∧
      (∀ u : D, {x : X | edist x u.1 < deloneSep D / 2} ⊆ V u ∧
        V u ⊆ Metric.ball u.1 (2 * deloneCovRad D)) ∧
      Pairwise (fun u v : D ↦ Disjoint (V u) (V v)) ∧
      (⋃ u : D, closure (V u)) = Set.univ ∧
      (∀ u : D, ∀ ε > 0, ∃ δ > 0, μ (V u \ innerErosion δ (V u)) < ENNReal.ofReal ε) ∧
      (∀ u : D, ¬ FiniteDimensional ℂ (Lp ℂ 2 (μ.restrict (V u)))) := Iff.rfl

namespace IsManuilovPartition

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {D : Set X}
  {V : D → Set X}

/-- Every cell of a Manuilov partition is open. -/
theorem isOpen (hV : IsManuilovPartition μ D V) (u : D) : IsOpen (V u) := hV.1 u

/-- Every cell contains the half-separation `edist`-ball `{x | edist x u.1 < deloneSep D / 2}`. -/
theorem edist_ball_subset (hV : IsManuilovPartition μ D V) (u : D) :
    {x : X | edist x u.1 < deloneSep D / 2} ⊆ V u := (hV.2.1 u).1

/-- On a nontrivial Delone set `D`, every cell contains
`Metric.ball u.1 ((deloneSep D).toReal / 2)`. -/
theorem ball_subset (hV : IsManuilovPartition μ D V) (hnt : D.Nontrivial) (u : D) :
    Metric.ball u.1 ((deloneSep D).toReal / 2) ⊆ V u := by
  rw [← setOf_edist_lt_deloneSep_div_two_eq_ball hnt u.1]
  exact hV.edist_ball_subset u

/-- Every cell is contained in `Metric.ball u.1 (2 * deloneCovRad D)`. -/
theorem subset_ball (hV : IsManuilovPartition μ D V) (u : D) :
    V u ⊆ Metric.ball u.1 (2 * deloneCovRad D) := (hV.2.1 u).2

/-- Distinct cells of a Manuilov partition are disjoint. -/
theorem pairwise_disjoint (hV : IsManuilovPartition μ D V) :
    Pairwise (fun u v : D ↦ Disjoint (V u) (V v)) := hV.2.2.1

/-- The closures of the cells cover `X`. -/
theorem iUnion_closure_eq_univ (hV : IsManuilovPartition μ D V) :
    (⋃ u : D, closure (V u)) = Set.univ := hV.2.2.2.1

/-- Inner-erosion measure regularity of each cell `V u`. -/
theorem measure_sdiff_innerErosion (hV : IsManuilovPartition μ D V) (u : D) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, μ (V u \ innerErosion δ (V u)) < ENNReal.ofReal ε :=
  hV.2.2.2.2.1 u ε hε

/-- Complex `L²` infinite-dimensionality of each cell `V u`. -/
theorem not_finiteDimensional_Lp (hV : IsManuilovPartition μ D V) (u : D) :
    ¬ FiniteDimensional ℂ (Lp ℂ 2 (μ.restrict (V u))) :=
  hV.2.2.2.2.2 u

end IsManuilovPartition

/-- Zorn existence of a Manuilov open Delone cell partition over any nonempty proper metric space
without isolated points equipped with an open-positive Borel measure that is finite on compacts. -/
theorem exists_isManuilovPartition {X : Type*} [MetricSpace X] [ProperSpace X] [PerfectSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] {D : Set X} (hD : IsDeloneSet D) :
    ∃ V : D → Set X, IsManuilovPartition μ D V := by
  let S : Set (D → Set X) :=
    {W : D → Set X |
      (∀ u : D, IsOpen (W u)) ∧
      (∀ u : D, {x : X | edist x u.1 < deloneSep D / 2} ⊆ W u ∧
        W u ⊆ Metric.ball u.1 (2 * deloneCovRad D)) ∧
      Pairwise (fun u v : D ↦ Disjoint (W u) (W v))}
  let W₀ : D → Set X := fun u ↦ {x : X | edist x u.1 < deloneSep D / 2}
  have hW₀_mem : W₀ ∈ S :=
    ⟨fun _ ↦ isOpen_lt (continuous_id.edist continuous_const) continuous_const,
      fun u ↦ ⟨Subset.rfl, hD.edist_lt_deloneSep_div_two_subset_ball u⟩,
      pairwise_disjoint_edist_lt_deloneSep_div_two D⟩
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ W₁ ∈ c, ∃ ub ∈ S, ∀ W ∈ c, W ≤ ub := by
    intro c hcS hc_chain W₁ hW₁
    let ub : D → Set X := fun u ↦ ⋃ W ∈ c, W u
    refine ⟨ub, ⟨fun u ↦ isOpen_biUnion fun W hW ↦ (hcS hW).1 u, fun u ↦ ⟨?_, ?_⟩, ?_⟩,
      fun W hW u ↦ subset_biUnion_of_mem (u := fun M : D → Set X ↦ M u) hW⟩
    · exact ((hcS hW₁).2.1 u).1.trans (subset_biUnion_of_mem (u := fun M : D → Set X ↦ M u) hW₁)
    · exact iUnion₂_subset fun W hW ↦ ((hcS hW).2.1 u).2
    · intro u v huv; refine Set.disjoint_left.mpr fun x hxu hxv ↦ ?_
      obtain ⟨Wa, hWa, hxa⟩ := mem_iUnion₂.mp hxu
      obtain ⟨Wb, hWb, hxb⟩ := mem_iUnion₂.mp hxv
      rcases hc_chain.total hWa hWb with hab | hba
      · exact Set.disjoint_left.mp ((hcS hWb).2.2 huv) (hab u hxa) hxb
      · exact Set.disjoint_left.mp ((hcS hWa).2.2 huv) hxa (hba v hxb)
  obtain ⟨V, -, hV_max⟩ := zorn_le_nonempty₀ S hchain W₀ hW₀_mem
  have hVS : V ∈ S := hV_max.prop
  have hV_lf : LocallyFinite V :=
    hD.locallyFinite_of_subset_closedBall (S := 2 * deloneCovRad D) fun u ↦
      ((hVS.2.1 u).2).trans Metric.ball_subset_closedBall
  have hV_cov : (⋃ u : D, closure (V u)) = Set.univ := by
    classical
    by_contra hne_univ
    obtain ⟨x, hx_not⟩ := nonempty_compl.mpr hne_univ
    rw [mem_compl_iff] at hx_not
    have hcl_closed : IsClosed (⋃ u : D, closure (V u)) :=
      hV_lf.closure.isClosed_iUnion fun _ ↦ isClosed_closure
    obtain ⟨c₁, hc₁, hc₁_sub⟩ := Metric.isOpen_iff.mp hcl_closed.isOpen_compl x hx_not
    have hR_pos : 0 < deloneCovRad D := hD.deloneCovRad_pos
    obtain ⟨u₀, hu₀, hxu₀⟩ := hD.isRDense_deloneCovRad_add (half_pos hR_pos) x
    set c : ℝ := min c₁ (deloneCovRad D / 4)
    have hc_pos : 0 < c := lt_min hc₁ (by positivity)
    have hc_ball_u₀ : Metric.ball x c ⊆ Metric.ball u₀ (2 * deloneCovRad D) := by
      intro y hy; rw [Metric.mem_ball] at hy ⊢
      have hc_le : c ≤ deloneCovRad D / 4 := min_le_right _ _
      have htri : dist y u₀ ≤ dist y x + dist x u₀ := dist_triangle y x u₀
      linarith
    have hc_disj : ∀ w : D, Disjoint (Metric.ball x c) (V w) := fun w ↦ by
      refine Set.disjoint_left.mpr fun y hy_ball hy_Vw ↦ ?_
      have hy_compl : y ∈ (⋃ u : D, closure (V u))ᶜ :=
        hc₁_sub (Metric.ball_subset_ball (min_le_left _ _) hy_ball)
      exact hy_compl (mem_iUnion.mpr ⟨w, subset_closure hy_Vw⟩)
    let u_pt : D := ⟨u₀, hu₀⟩
    let V' : D → Set X := fun w ↦ if w = u_pt then V w ∪ Metric.ball x c else V w
    have hV'_mem : V' ∈ S := by
      refine ⟨fun w ↦ ?_, fun w ↦ ?_, fun w₁ w₂ hw ↦ ?_⟩
      · dsimp only [V']
        split_ifs
        · exact (hVS.1 w).union Metric.isOpen_ball
        · exact hVS.1 w
      · dsimp only [V']; split_ifs with hwu
        · subst hwu
          exact ⟨((hVS.2.1 u_pt).1).trans subset_union_left,
            union_subset ((hVS.2.1 u_pt).2) hc_ball_u₀⟩
        · exact hVS.2.1 w
      · dsimp only [V']; split_ifs with h₁ h₂
        · exact absurd (h₁.trans h₂.symm) hw
        · exact (hVS.2.2 hw).union_left (hc_disj w₂)
        · exact (hVS.2.2 hw).union_right (hc_disj w₁).symm
        · exact hVS.2.2 hw
    have hle_V' : V ≤ V' := fun w ↦ by
      dsimp only [V']
      split_ifs
      · exact subset_union_left
      · exact Subset.rfl
    have hx_in_V : x ∈ V u_pt :=
      hV_max.le_of_ge hV'_mem hle_V' u_pt (by simp [V', Metric.mem_ball_self hc_pos])
    exact hx_not (mem_iUnion.mpr ⟨u_pt, subset_closure hx_in_V⟩)
  have hV_fin : ∀ u : D, μ (V u) ≠ ⊤ := fun u ↦ by
    have hsub : V u ⊆ Metric.closedBall u.1 (2 * deloneCovRad D) :=
      ((hVS.2.1 u).2).trans Metric.ball_subset_closedBall
    exact ((measure_mono hsub).trans_lt
      (isCompact_closedBall u.1 (2 * deloneCovRad D)).measure_lt_top).ne
  have hV_ne : ∀ u : D, (V u).Nonempty := fun u ↦ by
    refine ⟨u.1, (hVS.2.1 u).1 ?_⟩
    rw [mem_ofPred_eq, edist_self]
    exact ENNReal.div_pos hD.deloneSep_pos.ne' ENNReal.ofNat_ne_top
  exact ⟨V, hVS.1, hVS.2.1, hVS.2.2, hV_cov,
    fun u ε hε ↦ exists_measure_sdiff_innerErosion_lt (hVS.1 u) (hV_fin u) hε,
    fun u ↦ CellL2.not_finiteDimensional_restrict_of_isOpen_of_perfectSpace μ
      (hVS.1 u) (hV_ne u) (hV_fin u)⟩

/-- Specialization of `exists_isManuilovPartition` to proper metric measure spaces of
bounded geometry (`∀ R > 0, ∃ c > 0, ∃ C > 0, ∀ x, c ≤ μ (ball x R) ≤ C`) with no isolated
points. -/
theorem exists_isManuilovPartition_of_uniform_ball_measure {X : Type*} [MetricSpace X]
    [ProperSpace X] [PerfectSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X)
    (hbg : ∀ R > 0, ∃ c > 0, ∃ C > 0, ∀ x : X,
      ENNReal.ofReal c ≤ μ (Metric.ball x R) ∧ μ (Metric.ball x R) ≤ ENNReal.ofReal C)
    {D : Set X} (hD : IsDeloneSet D) :
    ∃ V : D → Set X, IsManuilovPartition μ D V := by
  have : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_of_uniform_ball_measure hbg
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_uniform_ball_measure hbg
  exact exists_isManuilovPartition μ hD

end ManuilovPartition

/-! ### Repaired weighted-Voronoi null-boundary Delone cell partitions -/

section NullBoundaryPartition

/-- A *null-boundary Manuilov cell partition* associated with a Delone set `D ⊆ X` and a measure
`μ` on `X` strengthens `IsManuilovPartition` (with quarter-separation inner balls
`{x : X | edist x u.1 < deloneSep D / 4}`) by requiring `μ ((⋃ u, V u)ᶜ) = 0` and
`μ (closure (V u) ∩ closure (V v)) = 0` for all `u ≠ v`, which yields the `L²` Hilbert direct sum
`L²(X) ≃ₗᵢ ⊕₂_{u ∈ D} L²(V u)`. -/
def IsNullBoundaryPartition {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (D : Set X) (V : D → Set X) : Prop :=
  (∀ u : D, IsOpen (V u)) ∧
  (∀ u : D, {x : X | edist x u.1 < deloneSep D / 4} ⊆ V u ∧
    V u ⊆ Metric.ball u.1 (2 * deloneCovRad D)) ∧
  Pairwise (fun u v : D ↦ Disjoint (V u) (V v)) ∧
  (⋃ u : D, closure (V u)) = Set.univ ∧
  μ (⋃ u : D, V u)ᶜ = 0 ∧
  (∀ u v : D, u ≠ v → μ (closure (V u) ∩ closure (V v)) = 0) ∧
  (∀ u : D, ∀ ε > 0, ∃ δ > 0, μ (V u \ innerErosion δ (V u)) < ENNReal.ofReal ε) ∧
  (∀ u : D, ¬ FiniteDimensional ℂ (Lp ℂ 2 (μ.restrict (V u))))

lemma isNullBoundaryPartition_def {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (D : Set X) (V : D → Set X) :
    IsNullBoundaryPartition μ D V =
      ((∀ u : D, IsOpen (V u)) ∧
      (∀ u : D, {x : X | edist x u.1 < deloneSep D / 4} ⊆ V u ∧
        V u ⊆ Metric.ball u.1 (2 * deloneCovRad D)) ∧
      Pairwise (fun u v : D ↦ Disjoint (V u) (V v)) ∧
      (⋃ u : D, closure (V u)) = Set.univ ∧
      μ (⋃ u : D, V u)ᶜ = 0 ∧
      (∀ u v : D, u ≠ v → μ (closure (V u) ∩ closure (V v)) = 0) ∧
      (∀ u : D, ∀ ε > 0, ∃ δ > 0, μ (V u \ innerErosion δ (V u)) < ENNReal.ofReal ε) ∧
      (∀ u : D, ¬ FiniteDimensional ℂ (Lp ℂ 2 (μ.restrict (V u))))) := rfl

@[simp, grind =]
lemma isNullBoundaryPartition_iff {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {D : Set X} {V : D → Set X} :
    IsNullBoundaryPartition μ D V ↔
      (∀ u : D, IsOpen (V u)) ∧
      (∀ u : D, {x : X | edist x u.1 < deloneSep D / 4} ⊆ V u ∧
        V u ⊆ Metric.ball u.1 (2 * deloneCovRad D)) ∧
      Pairwise (fun u v : D ↦ Disjoint (V u) (V v)) ∧
      (⋃ u : D, closure (V u)) = Set.univ ∧
      μ (⋃ u : D, V u)ᶜ = 0 ∧
      (∀ u v : D, u ≠ v → μ (closure (V u) ∩ closure (V v)) = 0) ∧
      (∀ u : D, ∀ ε > 0, ∃ δ > 0, μ (V u \ innerErosion δ (V u)) < ENNReal.ofReal ε) ∧
      (∀ u : D, ¬ FiniteDimensional ℂ (Lp ℂ 2 (μ.restrict (V u)))) := Iff.rfl

namespace IsNullBoundaryPartition

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {D : Set X}
  {V : D → Set X}

/-- Every cell of a null-boundary partition is open. -/
theorem isOpen (hV : IsNullBoundaryPartition μ D V) (u : D) : IsOpen (V u) := hV.1 u

/-- Every cell contains the quarter-separation `edist`-ball
`{x : X | edist x u.1 < deloneSep D / 4}`. -/
theorem edist_ball_subset (hV : IsNullBoundaryPartition μ D V) (u : D) :
    {x : X | edist x u.1 < deloneSep D / 4} ⊆ V u := (hV.2.1 u).1

/-- On a nontrivial Delone set `D`, every cell contains
`Metric.ball u.1 ((deloneSep D).toReal / 4)`. -/
theorem ball_subset (hV : IsNullBoundaryPartition μ D V) (hnt : D.Nontrivial) (u : D) :
    Metric.ball u.1 ((deloneSep D).toReal / 4) ⊆ V u := by
  rw [← setOf_edist_lt_deloneSep_div_four_eq_ball hnt u.1]
  exact hV.edist_ball_subset u

/-- Every cell is contained in `Metric.ball u.1 (2 * deloneCovRad D)`. -/
theorem subset_ball (hV : IsNullBoundaryPartition μ D V) (u : D) :
    V u ⊆ Metric.ball u.1 (2 * deloneCovRad D) := (hV.2.1 u).2

/-- Distinct cells of a null-boundary partition are disjoint. -/
theorem pairwise_disjoint (hV : IsNullBoundaryPartition μ D V) :
    Pairwise (fun u v : D ↦ Disjoint (V u) (V v)) := hV.2.2.1

/-- The closures of the cells cover `X`. -/
theorem iUnion_closure_eq_univ (hV : IsNullBoundaryPartition μ D V) :
    (⋃ u : D, closure (V u)) = Set.univ := hV.2.2.2.1

/-- The complement of `⋃ u, V u` has `μ`-measure zero. -/
theorem measure_compl_iUnion_eq_zero (hV : IsNullBoundaryPartition μ D V) :
    μ (⋃ u : D, V u)ᶜ = 0 := hV.2.2.2.2.1

/-- Any two distinct cells have `μ`-null closure intersection. -/
theorem measure_closure_inter_eq_zero (hV : IsNullBoundaryPartition μ D V) {u v : D} (huv : u ≠ v) :
    μ (closure (V u) ∩ closure (V v)) = 0 := hV.2.2.2.2.2.1 u v huv

/-- Inner-erosion measure regularity of each cell `V u`. -/
theorem measure_sdiff_innerErosion (hV : IsNullBoundaryPartition μ D V) (u : D) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, μ (V u \ innerErosion δ (V u)) < ENNReal.ofReal ε :=
  hV.2.2.2.2.2.2.1 u ε hε

/-- Complex `L²` infinite-dimensionality of each cell `V u`. -/
theorem not_finiteDimensional_Lp (hV : IsNullBoundaryPartition μ D V) (u : D) :
    ¬ FiniteDimensional ℂ (Lp ℂ 2 (μ.restrict (V u))) :=
  hV.2.2.2.2.2.2.2 u

/-- Over a proper metric space, every null-boundary Delone partition induces a canonical Hilbert
direct-sum isometric equivalence `Lp 𝕜 2 μ ≃ₗᵢ[𝕜] lp (fun u ↦ Lp 𝕜 2 (μ.restrict (V u))) 2`. -/
noncomputable def hilbertSumEquiv {𝕜 : Type*} [RCLike 𝕜] [ProperSpace X]
    [OpensMeasurableSpace X] {hD : IsDeloneSet D} (hV : IsNullBoundaryPartition μ D V) :
    Lp 𝕜 2 μ ≃ₗᵢ[𝕜] lp (fun u : D ↦ Lp 𝕜 2 (μ.restrict (V u))) 2 :=
  let : Countable D := hD.countable.to_subtype
  CellL2.hilbertSumEquiv (fun u ↦ (hV.isOpen u).measurableSet) hV.pairwise_disjoint
    hV.measure_compl_iUnion_eq_zero

end IsNullBoundaryPartition

/-- Open weighted Voronoi cell centered at `u : D` with weight function `w : D → ℝ`. -/
def weightedVoronoiCell {X : Type*} [MetricSpace X] (D : Set X) (w : D → ℝ) (u : D) : Set X :=
  {x : X | ∀ v : D, v ≠ u → dist x u.1 - w u < dist x v.1 - w v}

lemma weightedVoronoiCell_def {X : Type*} [MetricSpace X] (D : Set X) (w : D → ℝ) (u : D) :
    weightedVoronoiCell D w u =
      {x : X | ∀ v : D, v ≠ u → dist x u.1 - w u < dist x v.1 - w v} := rfl

@[simp, grind =]
lemma mem_weightedVoronoiCell_iff {X : Type*} [MetricSpace X] {D : Set X} {w : D → ℝ} {u : D}
    {x : X} :
    x ∈ weightedVoronoiCell D w u ↔ ∀ v : D, v ≠ u → dist x u.1 - w u < dist x v.1 - w v :=
  Iff.rfl

private lemma weightedVoronoiCell_pairwise_disjoint {X : Type*} [MetricSpace X] (D : Set X)
    (w : D → ℝ) :
    Pairwise (fun u v : D ↦ Disjoint (weightedVoronoiCell D w u) (weightedVoronoiCell D w v)) := by
  intro u v huv; refine Set.disjoint_left.mpr fun x hxu hxv ↦ ?_
  linarith [hxu v huv.symm, hxv u huv]

private lemma weightedVoronoiCell_subset_ball {X : Type*} [MetricSpace X] [Nonempty X]
    [PerfectSpace X] {D : Set X} (hD : IsDeloneSet D) {w : D → ℝ} {η : ℝ}
    (hw : ∀ u : D, |w u| < η) (hη : η ≤ deloneCovRad D / 4) (u : D) :
    weightedVoronoiCell D w u ⊆ Metric.ball u.1 (2 * deloneCovRad D) := by
  intro x hx
  have hR_pos : 0 < deloneCovRad D := hD.deloneCovRad_pos
  obtain ⟨v, hvD, hxv⟩ := hD.isRDense_deloneCovRad_add (half_pos hR_pos) x
  by_cases hvu : v = u.1
  · subst hvu; rw [Metric.mem_ball]; linarith
  · have hv_ne : (⟨v, hvD⟩ : D) ≠ u := fun h ↦ hvu (congrArg Subtype.val h)
    have hlt := hx ⟨v, hvD⟩ hv_ne
    rw [Metric.mem_ball]
    linarith [(abs_lt.mp (hw u)).2, (abs_lt.mp (hw ⟨v, hvD⟩)).1]

private lemma edist_ball_subset_weightedVoronoiCell {X : Type*} [MetricSpace X]
    {D : Set X} {w : D → ℝ} {η : ℝ}
    (hw : ∀ u : D, |w u| < η)
    (hη : D.Nontrivial → η ≤ (deloneSep D).toReal / 8) (u : D) :
    {x : X | edist x u.1 < deloneSep D / 4} ⊆ weightedVoronoiCell D w u := by
  intro x hx v hv
  have hnt : D.Nontrivial := ⟨u.1, u.2, v.1, v.2, Subtype.val_injective.ne hv.symm⟩
  have hη_sep := hη hnt
  rw [setOf_edist_lt_deloneSep_div_four_eq_ball hnt u.1, Metric.mem_ball] at hx
  have hdisc := isRDiscrete_toReal_deloneSep hnt u.1 u.2 v.1 v.2
    (Subtype.val_injective.ne hv.symm)
  have htri : dist u.1 v.1 ≤ dist u.1 x + dist x v.1 := dist_triangle u.1 x v.1
  rw [dist_comm u.1 x] at htri
  have h1 : -η < w u := (abs_lt.mp (hw u)).1
  have h2 : w v < η := (abs_lt.mp (hw v)).2
  have hs : 0 ≤ (deloneSep D).toReal := ENNReal.toReal_nonneg
  linarith

private lemma isOpen_weightedVoronoiCell {X : Type*} [MetricSpace X] [ProperSpace X]
    {D : Set X} (hD : IsDeloneSet D) {w : D → ℝ} {η : ℝ}
    (hw : ∀ u : D, |w u| < η) (u : D) :
    IsOpen (weightedVoronoiCell D w u) := by
  classical
  rw [Metric.isOpen_iff]
  intro x hx
  have h_fin : (D ∩ Metric.closedBall x (dist x u.1 + 2 * η + 1)).Finite :=
    hD.finite_inter_closedBall x (dist x u.1 + 2 * η + 1)
  let competitors : Finset D :=
    (h_fin.preimage Subtype.val_injective.injOn).toFinset.filter (· ≠ u)
  set margin_comp : ℝ :=
    if hne : competitors.Nonempty then
      competitors.inf' hne fun v ↦ (dist x v.1 - w v) - (dist x u.1 - w u)
    else 1
  have h_margin_pos : 0 < margin_comp := by
    dsimp only [margin_comp]; split_ifs with hne
    · rw [Finset.lt_inf'_iff]; intro v hv
      exact sub_pos.mpr (hx v (Finset.mem_filter.mp hv).2)
    · exact one_pos
  set δ : ℝ := min (1 / 2) (margin_comp / 3)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  refine ⟨δ, hδ_pos, fun y hy v hv ↦ ?_⟩
  rw [Metric.mem_ball] at hy
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_m : δ ≤ margin_comp / 3 := min_le_right _ _
  by_cases hv_comp : v ∈ competitors
  · have hm_le : margin_comp ≤ (dist x v.1 - w v) - (dist x u.1 - w u) := by
      have hne : competitors.Nonempty := ⟨v, hv_comp⟩
      dsimp only [margin_comp]; rw [dite_eq_left hne]
      exact Finset.inf'_le _ hv_comp
    have hyu : dist y u.1 ≤ dist y x + dist x u.1 := dist_triangle y x u.1
    have hxv : dist x v.1 ≤ dist x y + dist y v.1 := dist_triangle x y v.1
    rw [dist_comm x y] at hxv
    linarith
  · have hv_far : dist x u.1 + 2 * η + 1 < dist x v.1 := by
      by_contra hle; push Not at hle
      exact hv_comp (Finset.mem_filter.mpr
        ⟨(Finite.mem_toFinset _).mpr ⟨v.2, Metric.mem_closedBall'.mpr hle⟩, hv⟩)
    have hyu : dist y u.1 ≤ dist y x + dist x u.1 := dist_triangle y x u.1
    have hxv : dist x v.1 ≤ dist x y + dist y v.1 := dist_triangle x y v.1
    rw [dist_comm x y] at hxv
    linarith [(abs_lt.mp (hw u)).1, (abs_lt.mp (hw v)).2]

private lemma closure_weightedVoronoiCell_subset {X : Type*} [MetricSpace X]
    {D : Set X} (w : D → ℝ) (u : D) :
    closure (weightedVoronoiCell D w u) ⊆
      {x : X | ∀ v : D, v ≠ u → dist x u.1 - w u ≤ dist x v.1 - w v} := by
  intro x hx v hv
  have hcont1 : Continuous fun z : X ↦ dist z u.1 - w u :=
    (continuous_id.dist continuous_const).sub continuous_const
  have hcont2 : Continuous fun z : X ↦ dist z v.1 - w v :=
    (continuous_id.dist continuous_const).sub continuous_const
  exact (isClosed_le hcont1 hcont2).closure_subset_iff.mpr (fun z hz ↦ (hz v hv).le) hx

private lemma exists_null_bisector_weights {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    {D : Set X} (hD : IsDeloneSet D) {η : ℝ} (hη : 0 < η) :
    ∃ w : D → ℝ, (∀ u : D, |w u| < η) ∧
      ∀ u v : D, u ≠ v → μ {x : X | dist x u.1 - dist x v.1 = w u - w v} = 0 := by
  classical
  have : SigmaFinite μ := inferInstance
  have : Countable D := hD.countable.to_subtype
  let enc : Encodable D := Encodable.ofCountable D
  let badLevels (u v : D) : Set ℝ := {t : ℝ | 0 < μ {x : X | dist x u.1 - dist x v.1 = t}}
  have h_bad_countable : ∀ u v : D, (badLevels u v).Countable := fun u v ↦
    Measure.countable_meas_level_set_pos
      ((continuous_id.dist continuous_const).sub
        (continuous_id.dist continuous_const)).measurable
  let P : ∀ n : ℕ, (Fin n → ℝ) → Prop := fun n w ↦
    (∀ k : Fin n, |w k| < η) ∧
      ∀ j k : Fin n, j ≠ k → ∀ hj : (enc.decode j.1).isSome,
        ∀ hk : (enc.decode k.1).isSome,
          μ {x : X | dist x ((enc.decode j.1).get hj).1 -
            dist x ((enc.decode k.1).get hk).1 = w j - w k} = 0
  let step : ∀ n : ℕ, {w : Fin n → ℝ // P n w} → {w : Fin (n + 1) → ℝ // P (n + 1) w} :=
    fun n ⟨wPrev, hwPrev_bd, hwPrev_null⟩ ↦
      let forbidden : Set ℝ := ⋃ j : Fin n,
        match enc.decode n, enc.decode j.1 with
        | some u, some v => (fun t ↦ wPrev j + t) '' badLevels u v ∪
            (fun t ↦ wPrev j - t) '' badLevels v u
        | _, _ => ∅
      have h_forb_ct : forbidden.Countable := by
        refine countable_iUnion fun j ↦ ?_
        cases enc.decode n with
        | none => simp
        | some u =>
          cases enc.decode j.1 with
          | none => simp
          | some v => exact ((h_bad_countable u v).image _).union ((h_bad_countable v u).image _)
      have h_uncount : ¬ (Ioo (-η) η).Countable := by
        rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real (by linarith), not_le]
        exact Cardinal.aleph0_lt_continuum
      have h_nonempty : (Ioo (-η) η \ forbidden).Nonempty := by
        by_contra h_emp
        rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h_emp
        exact h_uncount (h_forb_ct.mono h_emp)
      let wn : ℝ := h_nonempty.some
      have hwn_mem : wn ∈ Ioo (-η) η \ forbidden := h_nonempty.some_mem
      have hwn_bd : |wn| < η := abs_lt.mpr hwn_mem.1
      have hwn_not_forb : wn ∉ forbidden := hwn_mem.2
      let wNew : Fin (n + 1) → ℝ := Fin.snoc wPrev wn
      ⟨wNew, fun k ↦ by
        cases k using Fin.lastCases with
        | last => simpa [wNew] using hwn_bd
        | cast k₀ => simpa [wNew] using hwPrev_bd k₀,
      fun j k hjk hj hk ↦ by
        have h_step : ∀ (a b : Fin (n + 1)), a.1 < b.1 →
            ∀ ha : (enc.decode a.1).isSome,
            ∀ hb : (enc.decode b.1).isSome,
              μ {x : X | dist x ((enc.decode a.1).get ha).1 -
                dist x ((enc.decode b.1).get hb).1 = wNew a - wNew b} = 0 := by
          intro a b hab ha hb
          have ha_lt : a.1 < n := lt_of_lt_of_le hab (Nat.lt_succ_iff.mp b.2)
          let a₀ : Fin n := ⟨a.1, ha_lt⟩
          have hwa : wNew a = wPrev a₀ := by
            have hcast : a = a₀.castSucc := Fin.ext rfl
            rw [hcast]
            exact Fin.snoc_castSucc (α := fun _ : Fin (n + 1) ↦ ℝ) wn wPrev a₀
          by_cases hbn : b.1 = n
          · have hb_eq : b = Fin.last n := Fin.ext hbn
            have hwb : wNew b = wn := by
              rw [hb_eq]
              exact Fin.snoc_last (α := fun _ : Fin (n + 1) ↦ ℝ) wn wPrev
            let u := (enc.decode b.1).get hb
            let v := (enc.decode a.1).get ha
            have hdec_b : enc.decode n = some u := by
              have h1 : enc.decode n = enc.decode b.1 := by rw [hbn]
              rw [h1]; exact (Option.some_get hb).symm
            have hdec_a : enc.decode a₀.1 = some v := (Option.some_get ha).symm
            have h_not_in_Vu : wPrev a₀ - wn ∉ badLevels v u := fun hmem ↦ hwn_not_forb <|
              mem_iUnion.mpr
                ⟨a₀, by rw [hdec_b, hdec_a]; exact Or.inr ⟨wPrev a₀ - wn, hmem, by ring⟩⟩
            have h_zero : μ {x : X | dist x v.1 - dist x u.1 = wPrev a₀ - wn} = 0 := by
              by_contra hne; exact h_not_in_Vu (pos_iff_ne_zero.mpr hne)
            simpa [hwa, hwb, u, v] using h_zero
          · have hb_lt : b.1 < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp b.2) hbn
            let b₀ : Fin n := ⟨b.1, hb_lt⟩
            have hwb : wNew b = wPrev b₀ := by
              have hcast : b = b₀.castSucc := Fin.ext rfl
              rw [hcast]
              exact Fin.snoc_castSucc (α := fun _ : Fin (n + 1) ↦ ℝ) wn wPrev b₀
            rw [hwa, hwb]
            exact hwPrev_null a₀ b₀ (Fin.ne_of_val_ne hab.ne) ha hb
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
        · exact h_step j k hlt hj hk
        · have h_symm := h_step k j hgt hk hj
          have h_set_eq : {x : X | dist x ((enc.decode j.1).get hj).1 -
              dist x ((enc.decode k.1).get hk).1 = wNew j - wNew k} =
            {x : X | dist x ((enc.decode k.1).get hk).1 -
              dist x ((enc.decode j.1).get hj).1 = wNew k - wNew j} := by
            ext x; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
          rwa [h_set_eq]⟩
  let choiceFn : ∀ n : ℕ, {w : Fin n → ℝ // P n w} := fun n ↦
    Nat.rec ⟨Fin.elim0, fun k ↦ Fin.elim0 k, fun j ↦ Fin.elim0 j⟩ step n
  have h_coh : ∀ {n m : ℕ} (hnm : n ≤ m) (k : Fin n),
      (choiceFn m).1 ⟨k.1, lt_of_lt_of_le k.2 hnm⟩ = (choiceFn n).1 k := by
    intro n m hnm k; induction hnm with
    | refl => rfl
    | @step m hnm ih =>
      have h_cast : (⟨k.1, Nat.lt_succ_of_lt (lt_of_lt_of_le k.2 hnm)⟩ : Fin (m + 1)) =
          (⟨k.1, lt_of_lt_of_le k.2 hnm⟩ : Fin m).castSucc := Fin.ext rfl
      change (step m (choiceFn m)).1 ⟨k.1, Nat.lt_succ_of_lt (lt_of_lt_of_le k.2 hnm)⟩ =
        (choiceFn n).1 k
      rw [h_cast]
      exact (Fin.snoc_castSucc (α := fun _ : Fin (m + 1) ↦ ℝ) _ (choiceFn m).1 _).trans ih
  let w : D → ℝ := fun u ↦ (choiceFn (enc.encode u + 1)).1 (Fin.last (enc.encode u))
  refine ⟨w, fun u ↦ (choiceFn (enc.encode u + 1)).2.1 _, fun u v huv ↦ ?_⟩
  let m : ℕ := max (enc.encode u) (enc.encode v) + 1
  have hu_le : enc.encode u + 1 ≤ m := Nat.succ_le_succ (le_max_left _ _)
  have hv_le : enc.encode v + 1 ≤ m := Nat.succ_le_succ (le_max_right _ _)
  have hw_u : w u = (choiceFn m).1 ⟨enc.encode u, lt_of_lt_of_le (Nat.lt_succ_self _) hu_le⟩ :=
    (h_coh hu_le (Fin.last (enc.encode u))).symm
  have hw_v : w v = (choiceFn m).1 ⟨enc.encode v, lt_of_lt_of_le (Nat.lt_succ_self _) hv_le⟩ :=
    (h_coh hv_le (Fin.last (enc.encode v))).symm
  have hne_fin : (⟨enc.encode u, lt_of_lt_of_le (Nat.lt_succ_self _) hu_le⟩ : Fin m) ≠
      ⟨enc.encode v, lt_of_lt_of_le (Nat.lt_succ_self _) hv_le⟩ :=
    fun h ↦ huv (enc.encode_injective (Fin.ext_iff.mp h))
  have hdec_u : enc.decode (enc.encode u) = some u := enc.encodek u
  have hdec_v : enc.decode (enc.encode v) = some v := enc.encodek v
  have hsome_u : (enc.decode (enc.encode u)).isSome := by simp [hdec_u]
  have hsome_v : (enc.decode (enc.encode v)).isSome := by simp [hdec_v]
  have h_get_u : (enc.decode (enc.encode u)).get hsome_u = u := by simp [hdec_u]
  have h_get_v : (enc.decode (enc.encode v)).get hsome_v = v := by simp [hdec_v]
  have h_null := (choiceFn m).2.2 _ _ hne_fin hsome_u hsome_v
  simpa [hw_u, hw_v, h_get_u, h_get_v] using h_null

/-- Explicit weighted-Voronoi realization of a null-boundary Delone cell partition on every
nonempty proper metric space without isolated points carrying an open-positive Borel measure that
is finite on compacts. -/
theorem exists_weightedVoronoi_nullBoundaryPartition {X : Type*} [MetricSpace X] [ProperSpace X]
    [PerfectSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] {D : Set X} (hD : IsDeloneSet D) :
    ∃ w : D → ℝ,
      IsNullBoundaryPartition μ D (weightedVoronoiCell D w) ∧
      (∀ u : D, |w u| < deloneCovRad D / 4) ∧
      (D.Nontrivial → ∀ u : D, |w u| < (deloneSep D).toReal / 8) := by
  classical
  have hR_pos : 0 < deloneCovRad D := hD.deloneCovRad_pos
  set η : ℝ := if hnt : D.Nontrivial then
      min (deloneCovRad D / 4) ((deloneSep D).toReal / 8)
    else deloneCovRad D / 4
  have hη_pos : 0 < η := by
    dsimp only [η]; split_ifs with hnt
    · exact lt_min (by positivity) (div_pos (hD.toReal_deloneSep_pos hnt) (by norm_num))
    · positivity
  have hη_cov : η ≤ deloneCovRad D / 4 := by
    dsimp only [η]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hη_sep : D.Nontrivial → η ≤ (deloneSep D).toReal / 8 := fun hnt ↦ by
    dsimp only [η]; rw [dite_eq_left hnt]; exact min_le_right _ _
  obtain ⟨w, hw_bd, hw_null⟩ := exists_null_bisector_weights μ hD hη_pos
  let V := weightedVoronoiCell D w
  have hV_open : ∀ u : D, IsOpen (V u) := fun u ↦ isOpen_weightedVoronoiCell hD hw_bd u
  have hV_bounds : ∀ u : D, {x : X | edist x u.1 < deloneSep D / 4} ⊆ V u ∧
      V u ⊆ Metric.ball u.1 (2 * deloneCovRad D) := fun u ↦
    ⟨edist_ball_subset_weightedVoronoiCell hw_bd hη_sep u,
      weightedVoronoiCell_subset_ball hD hw_bd hη_cov u⟩
  have hV_disj : Pairwise (fun u v : D ↦ Disjoint (V u) (V v)) :=
    weightedVoronoiCell_pairwise_disjoint D w
  have hV_compl_null : μ (⋃ u : D, V u)ᶜ = 0 := by
    have : Countable D := hD.countable.to_subtype
    have h_sub : (⋃ u : D, V u)ᶜ ⊆
        ⋃ (u : D) (v : D) (_ : u ≠ v), {x : X | dist x u.1 - dist x v.1 = w u - w v} := by
      intro x hx; rw [mem_compl_iff, mem_iUnion] at hx; push Not at hx
      obtain ⟨u₀, hu₀, _⟩ := hD.isRDense_deloneCovRad_add one_pos x
      let u₀_pt : D := ⟨u₀, hu₀⟩
      have h_fin : (D ∩ Metric.closedBall x (dist x u₀_pt.1 + 2 * η + 1)).Finite :=
        hD.finite_inter_closedBall x (dist x u₀_pt.1 + 2 * η + 1)
      let cands : Finset D := (h_fin.preimage Subtype.val_injective.injOn).toFinset
      have hu₀_mem : u₀_pt ∈ cands := (Finite.mem_toFinset _).mpr
        ⟨u₀_pt.2, Metric.mem_closedBall.mpr (by rw [dist_comm]; linarith [hη_pos])⟩
      obtain ⟨u_min, _, hu_min_le⟩ :=
        cands.exists_min_image (fun u : D ↦ dist x u.1 - w u) ⟨u₀_pt, hu₀_mem⟩
      have h_all_le : ∀ v : D, dist x u_min.1 - w u_min ≤ dist x v.1 - w v := fun v ↦ by
        by_cases hv_cands : v ∈ cands
        · exact hu_min_le v hv_cands
        · have hv_far : dist x u₀_pt.1 + 2 * η + 1 < dist x v.1 := by
            by_contra hle; push Not at hle
            exact hv_cands ((Finite.mem_toFinset _).mpr ⟨v.2, Metric.mem_closedBall'.mpr hle⟩)
          have h1 := hu_min_le u₀_pt hu₀_mem
          have h2 := (abs_lt.mp (hw_bd u₀_pt)).1
          have h3 := (abs_lt.mp (hw_bd v)).2
          linarith
      have h_not_in := hx u_min
      simp only [V, mem_weightedVoronoiCell_iff, not_forall, not_lt] at h_not_in
      obtain ⟨v, hv_ne, hv_le⟩ := h_not_in
      have h_eq : dist x u_min.1 - dist x v.1 = w u_min - w v := by linarith [h_all_le v]
      exact mem_iUnion.mpr ⟨u_min, mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨hv_ne.symm, h_eq⟩⟩⟩
    refine measure_mono_null h_sub (measure_iUnion_null fun u ↦
      measure_iUnion_null fun v ↦ measure_iUnion_null fun huv ↦ hw_null u v huv)
  have hV_lf : LocallyFinite V :=
    hD.locallyFinite_of_subset_closedBall (S := 2 * deloneCovRad D) fun u ↦
      ((hV_bounds u).2).trans Metric.ball_subset_closedBall
  have hV_cov : (⋃ u : D, closure (V u)) = Set.univ := by
    rw [← hV_lf.closure_iUnion]; by_contra hne_univ
    obtain ⟨x, hx⟩ := nonempty_compl.mpr hne_univ
    have h_pos : 0 < μ (closure (⋃ u : D, V u))ᶜ :=
      isClosed_closure.isOpen_compl.measure_pos μ ⟨x, hx⟩
    have h_le : μ (closure (⋃ u : D, V u))ᶜ ≤ μ (⋃ u : D, V u)ᶜ :=
      measure_mono (compl_subset_compl.mpr subset_closure)
    rw [hV_compl_null] at h_le; exact h_pos.not_ge h_le
  have hV_inter_null : ∀ u v : D, u ≠ v → μ (closure (V u) ∩ closure (V v)) = 0 := by
    intro u v huv; refine measure_mono_null (fun x ⟨hxu, hxv⟩ ↦ ?_) (hw_null u v huv)
    have h1 := closure_weightedVoronoiCell_subset w u hxu v huv.symm
    have h2 := closure_weightedVoronoiCell_subset w v hxv u huv
    change dist x u.1 - dist x v.1 = w u - w v; linarith
  have hV_fin : ∀ u : D, μ (V u) ≠ ⊤ := fun u ↦ by
    have hsub := ((hV_bounds u).2).trans Metric.ball_subset_closedBall
    exact ((measure_mono hsub).trans_lt
      (isCompact_closedBall u.1 (2 * deloneCovRad D)).measure_lt_top).ne
  have hV_ne : ∀ u : D, (V u).Nonempty := fun u ↦ by
    refine ⟨u.1, (hV_bounds u).1 ?_⟩; rw [mem_ofPred_eq, edist_self]
    exact ENNReal.div_pos hD.deloneSep_pos.ne' ENNReal.ofNat_ne_top
  refine ⟨w, ⟨hV_open, hV_bounds, hV_disj, hV_cov, hV_compl_null, hV_inter_null,
    fun u ε hε ↦ exists_measure_sdiff_innerErosion_lt (hV_open u) (hV_fin u) hε,
    fun u ↦ CellL2.not_finiteDimensional_restrict_of_isOpen_of_perfectSpace μ
      (hV_open u) (hV_ne u) (hV_fin u)⟩,
    fun u ↦ (hw_bd u).trans_le hη_cov,
    fun hnt u ↦ (hw_bd u).trans_le (hη_sep hnt)⟩

/-- Every nonempty proper metric space without isolated points equipped with an open-positive Borel
measure that is finite on compacts admits a null-boundary Manuilov cell partition (`(V0)–(V4)`
with quarter-separation inner balls, `μ`-null complement, and `μ`-null pairwise closure overlaps).
-/
theorem exists_isNullBoundaryPartition {X : Type*} [MetricSpace X] [ProperSpace X] [PerfectSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] {D : Set X} (hD : IsDeloneSet D) :
    ∃ V : D → Set X, IsNullBoundaryPartition μ D V := by
  obtain ⟨w, hV, -⟩ := exists_weightedVoronoi_nullBoundaryPartition μ hD
  exact ⟨weightedVoronoiCell D w, hV⟩

/-- Specialization of `exists_isNullBoundaryPartition` to proper metric measure
spaces of bounded geometry with no isolated points. -/
theorem exists_isNullBoundaryPartition_of_uniform_ball_measure {X : Type*} [MetricSpace X]
    [ProperSpace X] [PerfectSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X)
    (hbg : ∀ R > 0, ∃ c > 0, ∃ C > 0, ∀ x : X,
      ENNReal.ofReal c ≤ μ (Metric.ball x R) ∧ μ (Metric.ball x R) ≤ ENNReal.ofReal C)
    {D : Set X} (hD : IsDeloneSet D) :
    ∃ V : D → Set X, IsNullBoundaryPartition μ D V := by
  have : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_of_uniform_ball_measure hbg
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_uniform_ball_measure hbg
  exact exists_isNullBoundaryPartition μ hD

end NullBoundaryPartition

end Papers.arxiv_2312_09363
