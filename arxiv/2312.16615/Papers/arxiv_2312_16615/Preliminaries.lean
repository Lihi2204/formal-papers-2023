module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pigar Biteng, Mathieu Caguiat, Dipok Deb,
   Mrinal Kanti Roychowdhury, Beatriz Vela Villanueva, "Constrained quantization for a uniform
   distribution", arXiv:2312.16615, https://arxiv.org/abs/2312.16615. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Papers.arxiv_2312_16615.Defs

import PaperLib.MeasureTheory.OptimalTransport.SemiDiscreteVoronoi
import Mathlib.Tactic.FinCases

/-!
# Voronoi Regions, Perpendicular-Foot Clamping, and Section 2 Preliminaries

This module formalizes under standard Lean axioms the Voronoi geometry, canonical bisector
equations, perpendicular-foot clamping (Note 2.1), Voronoi positivity and boundary nullity
properties together with counterexamples to the unguarded general formulation (Proposition 2.2),
and base-line Voronoi interval adjacency (Remark 2.3) from Section 2 of Biteng, Caguiat, Deb,
Roychowdhury, and Villanueva, *Constrained quantization for a uniform distribution*
(`arXiv:2312.16615v1`).

## Main declarations

- `voronoiRegion`, `AreAdjacentIn`, `frontier_voronoiRegion_inter_eq`,
  `areAdjacentIn_iff_isDelaunayPair`, `canonical_eq_of_mem_common_boundary`: Voronoi regions,
  adjacency via common Voronoi boundaries, equivalence with `Metric.IsDelaunayPair`, and canonical
  perpendicular-bisector equations.
- `sideS1_bisector_le_iff`, `sideS1_bisector_eq_iff`, `sideS2_bisector_le_iff`,
  `sideS2_bisector_eq_iff`, `crossBisector`, `crossBisector_le_iff`, `crossBisector_eq_iff`:
  same-side and cross-side perpendicular-bisector coordinates on the base line $y = 0$.
- `perp_foot_sideS1`, `perp_foot_sideS2`, `clampConstraintPt`,
  `paperDistortion_image_clampConstraintPt_le`, `paperDistortion_image_clampConstraintPt_lt`,
  `activeOptimal_mem_clamped_range`: orthogonal feet $(4a, 0)$ and $(4b - 6, 0)$, clamping onto
  $a \in [0, 1/2]$ and $b \in [3/2, 2]$, and confinement of positive-mass optimal elements.
- `frontier_voronoiRegion_measure_zero_of_ac`, `baseUniformMeasure_frontier_voronoiRegion_eq_zero`,
  `ncard_eq_and_voronoi_measure_pos_of_strict_decrease`,
  `voronoi_measure_eq_one_of_isOptimalPointSet_one`,
  `exists_optimal_zero_voronoi_measure_counterexample`,
  `exists_optimal_pos_boundary_measure_counterexample`: sharp repaired general theorems,
  unconditional boundary nullity for the paper's uniform measure and triangle-side constraint, and
  counterexamples to the unguarded general formulation of Proposition 2.2.
- `baseVoronoi_inter_nonempty_only_adjacent`, `exists_nonadjacent_common_boundary_in_plane`:
  base-support Voronoi interval adjacency and two-dimensional non-adjacent Voronoi contact below
  the base line for $n = 4$.

## Source correspondence

- Section 2 (`main.tex`, lines 246–293):
  - Voronoi regions, adjacency, and canonical equation (lines 247–258): `voronoiRegion`,
    `AreAdjacentIn`, `frontier_voronoiRegion_inter_eq`, `areAdjacentIn_iff_isDelaunayPair`,
    `canonical_eq_of_mem_common_boundary`.
  - Note 2.1 (`\label{note11}`, lines 270–278): `perp_foot_sideS1`, `perp_foot_sideS2`,
    `clampConstraintPt`, `paperDistortion_image_clampConstraintPt_le`,
    `paperDistortion_image_clampConstraintPt_lt`, `activeOptimal_mem_clamped_range`.
  - Proposition 2.2 (`\label{prop000}`, lines 281–284):
    `frontier_voronoiRegion_measure_zero_of_ac`,
    `baseUniformMeasure_frontier_voronoiRegion_eq_zero`,
    `ncard_eq_and_voronoi_measure_pos_of_strict_decrease`,
    `voronoi_measure_eq_one_of_isOptimalPointSet_one`,
    `exists_optimal_zero_voronoi_measure_counterexample`,
    `exists_optimal_pos_boundary_measure_counterexample`.
  - Remark 2.3 (lines 287–289): `baseVoronoi_inter_nonempty_only_adjacent`,
    `exists_nonadjacent_common_boundary_in_plane`.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2312_16615

/-! ### 1. Voronoi Regions, Canonical Equations, and Clamping -/

/-- Closed Voronoi region $M(a \mid \alpha)$ of $a \in \mathbb{R}^2$. -/
abbrev voronoiRegion (α : Set Plane) (a : Plane) : Set Plane := Metric.voronoiCell α a

/-- Two distinct sites $p, q \in \alpha$ are adjacent if their Voronoi regions share a common
topological boundary point. -/
def AreAdjacentIn (α : Set Plane) (p q : Plane) : Prop :=
  p ∈ α ∧ q ∈ α ∧ p ≠ q ∧ (frontier (voronoiRegion α p) ∩ frontier (voronoiRegion α q)).Nonempty

@[simp, grind =]
lemma areAdjacentIn_iff {α : Set Plane} {p q : Plane} :
    AreAdjacentIn α p q ↔
      p ∈ α ∧ q ∈ α ∧ p ≠ q ∧
        (frontier (voronoiRegion α p) ∩ frontier (voronoiRegion α q)).Nonempty := Iff.rfl

/-- For distinct sites $p, q \in \alpha$, the intersection of the Voronoi boundaries equals the
intersection of the closed Voronoi regions themselves. -/
theorem frontier_voronoiRegion_inter_eq {α : Set Plane} {p q : Plane}
    (hp : p ∈ α) (hq : q ∈ α) (hpq : p ≠ q) :
    frontier (voronoiRegion α p) ∩ frontier (voronoiRegion α q) =
      voronoiRegion α p ∩ voronoiRegion α q := by
  have hsub : ∀ {u v : Plane}, u ∈ α → v ∈ α → u ≠ v →
      voronoiRegion α u ∩ voronoiRegion α v ⊆ frontier (voronoiRegion α u) := by
    intro u v hu hv huv e ⟨heu, hev⟩
    rw [(Metric.isClosed_voronoiCell α u).frontier_eq]
    refine ⟨heu, fun hint ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
    have hnorm : 0 < ‖v - u‖ := norm_pos_iff.2 (sub_ne_zero.2 huv.symm)
    let t : ℝ := ε / (2 * ‖v - u‖)
    have ht : 0 < t := div_pos hε (by positivity)
    let y : Plane := e + t • (v - u)
    have hy_ball : y ∈ Metric.ball e ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
      have hhalf : t * ‖v - u‖ = ε / 2 := by dsimp [t]; field_simp [hnorm.ne']
      linarith
    have hy_le : 2 * ⟪y, v - u⟫ ≤ ‖v‖ ^ 2 - ‖u‖ ^ 2 :=
      Metric.mem_bisectorHalfSpace_iff.1 (Metric.dist_le_dist_iff_mem_bisectorHalfSpace.1
        (Metric.mem_voronoiCell_iff.1 (hball hy_ball) v hv))
    have he_ge : ‖v‖ ^ 2 - ‖u‖ ^ 2 ≤ 2 * ⟪e, v - u⟫ := by
      have h1 := Metric.mem_bisectorHalfSpace_iff.1
        (Metric.dist_le_dist_iff_mem_bisectorHalfSpace.1 (Metric.mem_voronoiCell_iff.1 hev u hu))
      have h2 : ⟪e, u - v⟫ = -⟪e, v - u⟫ := by rw [← neg_sub v u, inner_neg_right]
      linarith
    rw [show ⟪y, v - u⟫ = ⟪e, v - u⟫ + t * ‖v - u‖ ^ 2 by
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]] at hy_le
    linarith [mul_pos ht (sq_pos_of_pos hnorm)]
  refine Set.Subset.antisymm (fun e ⟨hep, heq⟩ ↦ ?_) (fun e he ↦ ⟨hsub hp hq hpq he, ?_⟩)
  · rw [(Metric.isClosed_voronoiCell α p).frontier_eq] at hep
    rw [(Metric.isClosed_voronoiCell α q).frontier_eq] at heq
    exact ⟨hep.1, heq.1⟩
  · exact hsub hq hp hpq.symm ⟨he.2, he.1⟩

/-- Equivalence between `AreAdjacentIn` via Voronoi topological frontiers and
`Metric.IsDelaunayPair`. -/
theorem areAdjacentIn_iff_isDelaunayPair {α : Set Plane} {p q : Plane} :
    AreAdjacentIn α p q ↔ Metric.IsDelaunayPair α p q := by
  rw [areAdjacentIn_iff, Metric.isDelaunayPair_iff]
  exact and_congr_right fun hp ↦ and_congr_right fun hq ↦ and_congr_right fun hpq ↦ by
    rw [frontier_voronoiRegion_inter_eq hp hq hpq]

/-- Canonical perpendicular-bisector equation: any point $e$ on the common Voronoi boundary of
$p, q \in \alpha$ satisfies $\rho(p, e) - \rho(q, e) = 0$. -/
theorem canonical_eq_of_mem_common_boundary {α : Set Plane} {p q e : Plane}
    (hp : p ∈ α) (hq : q ∈ α)
    (he : e ∈ frontier (voronoiRegion α p) ∩ frontier (voronoiRegion α q)) :
    sqDist2D p e - sqDist2D q e = 0 := by
  rw [(Metric.isClosed_voronoiCell α p).frontier_eq,
    (Metric.isClosed_voronoiCell α q).frontier_eq] at he
  have hdist : dist e p = dist e q :=
    le_antisymm (Metric.mem_voronoiCell_iff.1 he.1.1 q hq)
      (Metric.mem_voronoiCell_iff.1 he.2.1 p hp)
  rw [sqDist2D_eq_dist_sq, sqDist2D_eq_dist_sq, dist_comm p e, dist_comm q e, hdist, sub_self]

/-- Along $y = 0$, for $a_1 < a_2$ on $S_1$, $(x, 0)$ is at least as close to `sideS1Pt a₁` as to
`sideS1Pt a₂` iff $x \le 2(a_1 + a_2)$. -/
theorem sideS1_bisector_le_iff {a₁ a₂ x : ℝ} (ha : a₁ < a₂) :
    sqDistBase x (sideS1Pt a₁) ≤ sqDistBase x (sideS1Pt a₂) ↔ x ≤ 2 * (a₁ + a₂) := by
  rw [sqDistBase_sideS1Pt, sqDistBase_sideS1Pt]
  have : ((x - a₁) ^ 2 + 3 * a₁ ^ 2) - ((x - a₂) ^ 2 + 3 * a₂ ^ 2) =
      2 * (a₂ - a₁) * (x - 2 * (a₁ + a₂)) := by ring
  exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩

/-- Along $y = 0$, for $a_1 < a_2$ on $S_1$, $(x, 0)$ is equidistant from `sideS1Pt a₁` and
`sideS1Pt a₂` iff $x = 2(a_1 + a_2)$. -/
theorem sideS1_bisector_eq_iff {a₁ a₂ x : ℝ} (ha : a₁ < a₂) :
    sqDistBase x (sideS1Pt a₁) = sqDistBase x (sideS1Pt a₂) ↔ x = 2 * (a₁ + a₂) := by
  rw [sqDistBase_sideS1Pt, sqDistBase_sideS1Pt]
  have : ((x - a₁) ^ 2 + 3 * a₁ ^ 2) - ((x - a₂) ^ 2 + 3 * a₂ ^ 2) =
      2 * (a₂ - a₁) * (x - 2 * (a₁ + a₂)) := by ring
  exact ⟨fun _ ↦ by nlinarith, fun h ↦ by subst h; ring⟩

/-- Along $y = 0$, for $b_1 < b_2$ on $S_2$, $(x, 0)$ is at least as close to `sideS2Pt b₁` as to
`sideS2Pt b₂` iff $x \le 2(b_1 + b_2) - 6$. -/
theorem sideS2_bisector_le_iff {b₁ b₂ x : ℝ} (hb : b₁ < b₂) :
    sqDistBase x (sideS2Pt b₁) ≤ sqDistBase x (sideS2Pt b₂) ↔ x ≤ 2 * (b₁ + b₂) - 6 := by
  rw [sqDistBase_sideS2Pt, sqDistBase_sideS2Pt]
  have : ((x - b₁) ^ 2 + 3 * (b₁ - 2) ^ 2) - ((x - b₂) ^ 2 + 3 * (b₂ - 2) ^ 2) =
      2 * (b₂ - b₁) * (x - (2 * (b₁ + b₂) - 6)) := by ring
  exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩

/-- Along $y = 0$, for $b_1 < b_2$ on $S_2$, $(x, 0)$ is equidistant from `sideS2Pt b₁` and
`sideS2Pt b₂` iff $x = 2(b_1 + b_2) - 6$. -/
theorem sideS2_bisector_eq_iff {b₁ b₂ x : ℝ} (hb : b₁ < b₂) :
    sqDistBase x (sideS2Pt b₁) = sqDistBase x (sideS2Pt b₂) ↔ x = 2 * (b₁ + b₂) - 6 := by
  rw [sqDistBase_sideS2Pt, sqDistBase_sideS2Pt]
  have : ((x - b₁) ^ 2 + 3 * (b₁ - 2) ^ 2) - ((x - b₂) ^ 2 + 3 * (b₂ - 2) ^ 2) =
      2 * (b₂ - b₁) * (x - (2 * (b₁ + b₂) - 6)) := by ring
  exact ⟨fun _ ↦ by nlinarith, fun h ↦ by subst h; ring⟩

/-- Horizontal coordinate $d = \frac{2(a^2 - b^2 + 3b - 3)}{a - b}$ of the cross-bisector on
$y = 0$. -/
def crossBisector (a b : ℝ) : ℝ := 2 * (a ^ 2 - b ^ 2 + 3 * b - 3) / (a - b)

/-- Along $y = 0$, for $a < b$, $(x, 0)$ is at least as close to `sideS1Pt a` as to `sideS2Pt b`
iff $x \le \mathrm{crossBisector}\,a\,b$. -/
theorem crossBisector_le_iff {a b x : ℝ} (hab : a < b) :
    sqDistBase x (sideS1Pt a) ≤ sqDistBase x (sideS2Pt b) ↔ x ≤ crossBisector a b := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hcb : crossBisector a b = (-2 * (a ^ 2 - b ^ 2 + 3 * b - 3)) / (b - a) := by
    rw [crossBisector, div_eq_div_iff (sub_ne_zero.2 hab.ne) hba.ne']; ring
  rw [sqDistBase_sideS1Pt, sqDistBase_sideS2Pt, hcb, le_div_iff₀ hba]
  have : ((x - a) ^ 2 + 3 * a ^ 2) - ((x - b) ^ 2 + 3 * (b - 2) ^ 2) =
      2 * (x * (b - a) - (-2 * (a ^ 2 - b ^ 2 + 3 * b - 3))) := by ring
  exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

/-- Along $y = 0$, for $a < b$, $(x, 0)$ is equidistant from `sideS1Pt a` and `sideS2Pt b` iff
$x = \mathrm{crossBisector}\,a\,b$. -/
theorem crossBisector_eq_iff {a b x : ℝ} (hab : a < b) :
    sqDistBase x (sideS1Pt a) = sqDistBase x (sideS2Pt b) ↔ x = crossBisector a b := by
  rw [sqDistBase_sideS1Pt, sqDistBase_sideS2Pt, crossBisector]
  have hne : a - b ≠ 0 := sub_ne_zero.2 hab.ne
  refine ⟨fun h ↦ (eq_div_iff hne).2 ?_, fun h ↦ by subst h; field_simp [hne]; ring⟩
  linarith [show ((x - a) ^ 2 + 3 * a ^ 2) - ((x - b) ^ 2 + 3 * (b - 2) ^ 2) =
    -2 * x * (a - b) + 4 * (a ^ 2 - b ^ 2 + 3 * b - 3) by ring]

/-- The perpendicular to $S_1$ at $(a, \sqrt{3}\,a)$ meets the base line at $(4a, 0)$, which lies
in $[0, 2] \times \{0\}$ iff $a \in [0, 1/2]$ (Note 2.1). -/
theorem perp_foot_sideS1 (a : ℝ) :
    ⟪embedBase (4 * a) - sideS1Pt a, pt 1 (Real.sqrt 3)⟫ = 0 ∧
      (4 * a ∈ Set.Icc (0 : ℝ) 2 ↔ a ∈ Set.Icc (0 : ℝ) (1 / 2)) := by
  refine ⟨?_, by simp only [Set.mem_Icc]; constructor <;> rintro ⟨h0, h2⟩ <;>
    exact ⟨by linarith, by linarith⟩⟩
  rw [inner_plane]
  simp only [PiLp.sub_apply, embedBase_zero, embedBase_one, sideS1Pt_zero, sideS1Pt_one,
    pt_zero, pt_one]
  linear_combination -a * Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)

/-- The perpendicular to $S_2$ at $(b, -\sqrt{3}(b - 2))$ meets the base line at $(4b - 6, 0)$,
which lies in $[0, 2] \times \{0\}$ iff $b \in [3/2, 2]$ (Note 2.1). -/
theorem perp_foot_sideS2 (b : ℝ) :
    ⟪embedBase (4 * b - 6) - sideS2Pt b, pt 1 (-Real.sqrt 3)⟫ = 0 ∧
      (4 * b - 6 ∈ Set.Icc (0 : ℝ) 2 ↔ b ∈ Set.Icc (3 / 2 : ℝ) 2) := by
  refine ⟨?_, by simp only [Set.mem_Icc]; constructor <;> rintro ⟨h0, h2⟩ <;>
    exact ⟨by linarith, by linarith⟩⟩
  rw [inner_plane]
  simp only [PiLp.sub_apply, embedBase_zero, embedBase_one, sideS2Pt_zero, sideS2Pt_one,
    pt_zero, pt_one]
  linear_combination (2 - b) * Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)

/-- Every point $(x, 0)$ with $x \in [0, 2]$ is strictly closer to `sideS1Pt (1 / 2)` than to
`sideS1Pt a` for any $a > 1/2$. -/
theorem sqDistBase_sideS1Pt_half_lt {a x : ℝ} (ha : 1 / 2 < a) (hx : x ∈ Set.Icc 0 2) :
    sqDistBase x (sideS1Pt (1 / 2)) < sqDistBase x (sideS1Pt a) := by
  rw [sqDistBase_sideS1Pt_decomp, sqDistBase_sideS1Pt_decomp]; nlinarith [hx.1, hx.2]

/-- Every point $(x, 0)$ with $x \in [0, 2]$ is strictly closer to `sideS2Pt (3 / 2)` than to
`sideS2Pt b` for any $b < 3/2$. -/
theorem sqDistBase_sideS2Pt_three_halves_lt {b x : ℝ} (hb : b < 3 / 2) (hx : x ∈ Set.Icc 0 2) :
    sqDistBase x (sideS2Pt (3 / 2)) < sqDistBase x (sideS2Pt b) := by
  rw [sqDistBase_sideS2Pt_decomp, sqDistBase_sideS2Pt_decomp]; nlinarith [hx.1, hx.2]

/-- Clamping map projecting onto $S_1' = \{ (a, \sqrt{3}\,a) : a \in [0, 1/2] \}$ and
$S_2' = \{ (b, -\sqrt{3}(b - 2)) : b \in [3/2, 2] \}$. -/
def clampConstraintPt (p : Plane) : Plane :=
  if p 0 ≤ 1 then sideS1Pt (min (max (p 0) 0) (1 / 2))
  else sideS2Pt (max (min (p 0) 2) (3 / 2))

private lemma clampConstraintPt_mem (p : Plane) : clampConstraintPt p ∈ constraintSet := by
  unfold clampConstraintPt; split_ifs
  · exact Or.inl (mem_sideS1_iff.2 ⟨le_min (le_max_right _ _) (by norm_num),
      (min_le_right _ _).trans (by norm_num), rfl⟩)
  · exact Or.inr (mem_sideS2_iff.2 ⟨(by norm_num : (1 : ℝ) ≤ 3 / 2).trans (le_max_right _ _),
      max_le (min_le_right _ _) (by norm_num), rfl⟩)

private lemma sideS2Pt_one_eq_sideS1Pt_one : sideS2Pt 1 = sideS1Pt 1 := by
  ext i; fin_cases i
  · simp
  · simp; ring

private lemma sqDistBase_clampConstraintPt_lt {p : Plane} (hp : p ∈ constraintSet)
    (hout : ¬ ((p ∈ sideS1 ∧ p 0 ∈ Set.Icc 0 (1 / 2)) ∨ (p ∈ sideS2 ∧ p 0 ∈ Set.Icc (3 / 2) 2)))
    {x : ℝ} (hx : x ∈ Set.Icc 0 2) :
    sqDistBase x (clampConstraintPt p) < sqDistBase x p := by
  unfold clampConstraintPt
  rcases hp with hp1 | hp2
  · have hgt : 1 / 2 < p 0 :=
      lt_of_not_ge fun hle ↦ hout (Or.inl ⟨hp1, (mem_sideS1_iff.1 hp1).1, hle⟩)
    rw [mem_sideS1_iff] at hp1
    have hp_eq : p = sideS1Pt (p 0) := by rw [sideS1Pt_def, ← hp1.2.2, pt_eta]
    rw [ite_eq_left hp1.2.1, max_eq_left hp1.1, min_eq_right hgt.le, hp_eq]
    exact sqDistBase_sideS1Pt_half_lt hgt hx
  · have hlt : p 0 < 3 / 2 :=
      lt_of_not_ge fun hge ↦ hout (Or.inr ⟨hp2, hge, (mem_sideS2_iff.1 hp2).2.1⟩)
    rw [mem_sideS2_iff] at hp2
    have hp_eq : p = sideS2Pt (p 0) := by rw [sideS2Pt_def, ← hp2.2.2, pt_eta]
    by_cases h1 : p 0 ≤ 1
    · have hp0 : p 0 = 1 := le_antisymm h1 hp2.1
      rw [ite_eq_left h1, hp_eq, hp0, sideS2Pt_one_eq_sideS1Pt_one,
        max_eq_left (by norm_num), min_eq_right (by norm_num)]
      exact sqDistBase_sideS1Pt_half_lt (by norm_num) hx
    · rw [ite_eq_right h1, min_eq_left hp2.2.1, max_eq_right hlt.le, hp_eq]
      exact sqDistBase_sideS2Pt_three_halves_lt hlt hx

private lemma sqDistBase_clampConstraintPt_le {p : Plane} (hp : p ∈ constraintSet) {x : ℝ}
    (hx : x ∈ Set.Icc 0 2) :
    sqDistBase x (clampConstraintPt p) ≤ sqDistBase x p := by
  by_cases hin : (p ∈ sideS1 ∧ p 0 ∈ Set.Icc 0 (1 / 2)) ∨ (p ∈ sideS2 ∧ p 0 ∈ Set.Icc (3 / 2) 2)
  · have hfix : clampConstraintPt p = p := by
      unfold clampConstraintPt
      rcases hin with ⟨hp1, h0, hhalf⟩ | ⟨hp2, h32, h2⟩
      · rw [mem_sideS1_iff] at hp1
        rw [ite_eq_left hp1.2.1, max_eq_left h0, min_eq_left hhalf, sideS1Pt_def, ← hp1.2.2,
          pt_eta]
      · rw [mem_sideS2_iff] at hp2
        rw [ite_eq_right (by linarith), min_eq_left h2, max_eq_left h32, sideS2Pt_def, ← hp2.2.2,
          pt_eta]
    rw [hfix]
  · exact (sqDistBase_clampConstraintPt_lt hp hin hx).le

private lemma infDist_clamp_ae_le {α : Set Plane} (hfin : α.Finite) (hne : α.Nonempty)
    (hsub : α ⊆ constraintSet) :
    (fun q ↦ Metric.infDist q (clampConstraintPt '' α) ^ 2) ≤ᵐ[baseUniformMeasure]
      (fun q ↦ Metric.infDist q α ^ 2) := by
  filter_upwards [mem_ae_iff.2 baseUniformMeasure_compl_base_eq_zero] with q hq
  rcases hq with ⟨x, hx, rfl⟩
  obtain ⟨a, ha, hdist⟩ := hfin.isCompact.exists_infDist_eq_dist hne (embedBase x)
  calc Metric.infDist (embedBase x) (clampConstraintPt '' α) ^ 2
      ≤ dist (embedBase x) (clampConstraintPt a) ^ 2 :=
        sq_le_sq.2 (by
          rw [abs_of_nonneg Metric.infDist_nonneg, abs_of_nonneg dist_nonneg]
          exact Metric.infDist_le_dist_of_mem ⟨a, ha, rfl⟩)
    _ ≤ dist (embedBase x) a ^ 2 := by
        simpa [sqDistBase_eq_dist_sq] using sqDistBase_clampConstraintPt_le (hsub ha) hx
    _ = Metric.infDist (embedBase x) α ^ 2 := by rw [← hdist]

/-- Clamping any finite nonempty subset $\alpha \subseteq S$ onto $[0, 1/2]$ and $[3/2, 2]$ never
increases `paperDistortion`. -/
theorem paperDistortion_image_clampConstraintPt_le {α : Set Plane}
    (hfin : α.Finite) (hne : α.Nonempty) (hsub : α ⊆ constraintSet) :
    paperDistortion (clampConstraintPt '' α) ≤ paperDistortion α :=
  integral_mono_ae
    (integrable_infDist_sq integrable_dist_sq_zero_baseUniformMeasure (hne.image _))
    (integrable_infDist_sq integrable_dist_sq_zero_baseUniformMeasure hne)
    (infDist_clamp_ae_le hfin hne hsub)

/-- Clamping strictly decreases `paperDistortion` whenever some $p \in \alpha$ outside the clamped
parameter range has positive Voronoi measure under `baseUniformMeasure`. -/
theorem paperDistortion_image_clampConstraintPt_lt {α : Set Plane}
    (hfin : α.Finite) (hsub : α ⊆ constraintSet) {p : Plane} (hp : p ∈ α)
    (hout : ¬ ((p ∈ sideS1 ∧ p 0 ∈ Set.Icc 0 (1 / 2)) ∨ (p ∈ sideS2 ∧ p 0 ∈ Set.Icc (3 / 2) 2)))
    (hpos : 0 < baseUniformMeasure (voronoiRegion α p)) :
    paperDistortion (clampConstraintPt '' α) < paperDistortion α := by
  have hne : α.Nonempty := ⟨p, hp⟩
  let f : Plane → ℝ := fun q ↦ Metric.infDist q (clampConstraintPt '' α) ^ 2
  let g : Plane → ℝ := fun q ↦ Metric.infDist q α ^ 2
  have hf_int :=
    integrable_infDist_sq integrable_dist_sq_zero_baseUniformMeasure (hne.image clampConstraintPt)
  have hg_int := integrable_infDist_sq integrable_dist_sq_zero_baseUniformMeasure hne
  let h : Plane → ℝ := fun q ↦ max (g q - f q) 0
  have hh_cont : Continuous h :=
    (((Metric.continuous_infDist_pt α).pow 2).sub
      ((Metric.continuous_infDist_pt _).pow 2)).max continuous_const
  have hh_int : Integrable h baseUniformMeasure := by
    refine (hg_int.add hf_int).mono' hh_cont.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _), Pi.add_apply]
    exact max_le (by linarith [sq_nonneg (Metric.infDist q (clampConstraintPt '' α))])
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hh_ae : h =ᵐ[baseUniformMeasure] fun q ↦ g q - f q := by
    filter_upwards [infDist_clamp_ae_le hfin hne hsub] with q hq
    exact max_eq_left (sub_nonneg.2 hq)
  have hsupp_pos : 0 < baseUniformMeasure (Function.support h) := by
    have hinter_pos : 0 < baseUniformMeasure (embedBase '' Set.Icc 0 2 ∩ voronoiRegion α p) := by
      have heq : baseUniformMeasure (embedBase '' Set.Icc 0 2 ∩ voronoiRegion α p) =
          baseUniformMeasure (voronoiRegion α p) := by
        refine measure_congr ?_
        filter_upwards [mem_ae_iff.2 baseUniformMeasure_compl_base_eq_zero] with q hq
        simp only [Set.mem_inter_iff, hq, true_and]
      rwa [heq]
    refine hinter_pos.trans_le (measure_mono ?_)
    rintro _ ⟨⟨x, hx, rfl⟩, hxp⟩
    rw [Function.mem_support]
    have hg_eq : g (embedBase x) = sqDistBase x p := by
      dsimp [g]; rw [← Metric.dist_eq_infDist_of_mem_voronoiCell hp hxp, sqDistBase_eq_dist_sq]
    have hf_le : f (embedBase x) ≤ sqDistBase x (clampConstraintPt p) := by
      dsimp [f]; rw [sqDistBase_eq_dist_sq]
      exact sq_le_sq.2 (by
        rw [abs_of_nonneg Metric.infDist_nonneg, abs_of_nonneg dist_nonneg]
        exact Metric.infDist_le_dist_of_mem ⟨p, hp, rfl⟩)
    exact (lt_max_of_lt_left (by linarith [sqDistBase_clampConstraintPt_lt (hsub hp) hout hx])).ne'
  have hint_pos : 0 < ∫ q, h q ∂baseUniformMeasure :=
    (integral_pos_iff_support_of_nonneg (fun _ ↦ le_max_right _ _) hh_int).2 hsupp_pos
  rw [integral_congr_ae hh_ae, integral_sub hg_int hf_int] at hint_pos
  change ∫ q, f q ∂baseUniformMeasure < ∫ q, g q ∂baseUniformMeasure
  linarith

/-- Every element $p$ of an optimal $n$-point set for the paper's problem whose Voronoi region has
positive `baseUniformMeasure` lies in $a \in [0, 1/2]$ on $S_1$ or $b \in [3/2, 2]$ on $S_2$. -/
theorem activeOptimal_mem_clamped_range {n : ℕ} {α : Set Plane}
    (hopt : IsPaperOptimalSet n α) {p : Plane} (hp : p ∈ α)
    (hpos : 0 < baseUniformMeasure (voronoiRegion α p)) :
    (p ∈ sideS1 ∧ p 0 ∈ Set.Icc 0 (1 / 2)) ∨ (p ∈ sideS2 ∧ p 0 ∈ Set.Icc (3 / 2) 2) := by
  by_contra hout
  rcases hopt with ⟨hfin, hsub, _, hn, herr⟩
  have hlt := paperDistortion_image_clampConstraintPt_lt hfin hsub hp hout hpos
  have himg_fin : (clampConstraintPt '' α).Finite := hfin.image _
  have hle : paperQuantError n ≤ paperDistortion (clampConstraintPt '' α) :=
    constrainedQuantError_le himg_fin (by rintro _ ⟨q, -, rfl⟩; exact clampConstraintPt_mem q)
      ((Set.ncard_pos himg_fin).2 ⟨_, p, hp, rfl⟩) ((Set.ncard_image_le hfin).trans hn)
  linarith

/-! ### 2. Voronoi Cell Positivity, Boundary Nullity, Counterexamples, and Base Adjacency -/

private lemma frontier_voronoiRegion_subset_biUnion {α : Set Plane} (hfin : α.Finite) (a : Plane) :
    frontier (voronoiRegion α a) ⊆ ⋃ b ∈ α \ {a}, {q : Plane | dist q a = dist q b} := by
  intro q hq
  rw [(Metric.isClosed_voronoiCell α a).frontier_eq] at hq
  have hnot : q ∉ Metric.openVoronoiCell α a := fun ho ↦
    hq.2 (interior_maximal (Metric.openVoronoiCell_subset_voronoiCell α a)
      (Metric.isOpen_openVoronoiCell_of_finite hfin a) ho)
  rw [Metric.mem_openVoronoiCell_iff] at hnot; push Not at hnot
  obtain ⟨b, hb, hba, hle⟩ := hnot
  exact Set.mem_iUnion₂.2 ⟨b, ⟨hb, hba⟩,
    le_antisymm (Metric.mem_voronoiCell_iff.1 hq.1 b hb) hle⟩

/-- Sharp general boundary nullity for two-dimensional Lebesgue-absolutely-continuous measures:
for any $P \ll \mathrm{volume}$ on `Plane` and finite $\alpha \subseteq \mathbb{R}^2$, every
Voronoi boundary $\partial M(a \mid \alpha)$ has $P$-measure zero. -/
theorem frontier_voronoiRegion_measure_zero_of_ac {P : Measure Plane} (hP : P ≪ volume)
    {α : Set Plane} (hfin : α.Finite) (a : Plane) :
    P (frontier (voronoiRegion α a)) = 0 :=
  hP (measure_mono_null (frontier_voronoiRegion_subset_biUnion hfin a)
    ((measure_biUnion_null_iff hfin.sdiff.countable).2 fun _ hb ↦
      MeasureTheory.volume_bisector_euclidean_eq_zero (Ne.symm (Set.notMem_singleton_iff.1 hb.2))))

/-- Unconditional Voronoi boundary nullity for `baseUniformMeasure` and any finite subset
$\alpha \subseteq \mathrm{constraintSet}$. -/
theorem baseUniformMeasure_frontier_voronoiRegion_eq_zero {α : Set Plane}
    (hfin : α.Finite) (hsub : α ⊆ constraintSet) {a : Plane} (ha : a ∈ α) :
    baseUniformMeasure (frontier (voronoiRegion α a)) = 0 := by
  rw [baseUniformMeasure_def,
    Measure.map_apply isometry_embedBase.continuous.measurable isClosed_frontier.measurableSet]
  have hpre_fin : (embedBase ⁻¹' frontier (voronoiRegion α a)).Finite := by
    refine ((hfin.sdiff (t := {a})).biUnion fun b _ ↦
      Set.finite_singleton ((b 0 ^ 2 + b 1 ^ 2 - a 0 ^ 2 - a 1 ^ 2) / (2 * (b 0 - a 0)))).subset ?_
    intro x hx
    obtain ⟨b, ⟨hb, hba⟩, hdist⟩ :=
      Set.mem_iUnion₂.1 (frontier_voronoiRegion_subset_biUnion hfin a hx)
    have h0ne : b 0 - a 0 ≠ 0 := sub_ne_zero.2 fun h0 ↦
      hba (eq_of_mem_constraintSet_of_coord_zero_eq (hsub hb) (hsub ha) h0)
    have hsq : sqDistBase x a = sqDistBase x b := by
      rw [sqDistBase_eq_dist_sq, sqDistBase_eq_dist_sq, hdist]
    rw [sqDistBase_def, sqDistBase_def] at hsq
    exact Set.mem_iUnion₂.2 ⟨b, ⟨hb, hba⟩,
      Set.mem_singleton_iff.2 ((eq_div_iff (mul_ne_zero two_ne_zero h0ne)).2 (by linarith))⟩
  rw [baseUniformMeasure1D_def, TauCeti.Probability.uniformMeasure_apply,
    measure_mono_null Set.inter_subset_left (hpre_fin.measure_zero volume), mul_zero]

/-- Sharp general Voronoi positivity under strict quantization-error decrease $V_n(P) < V_{n-1}(P)$
($n \ge 2$): every optimal $n$-point set has exact cardinality $n$ and every optimal element has
strictly positive Voronoi measure. -/
theorem ncard_eq_and_voronoi_measure_pos_of_strict_decrease {P : Measure Plane}
    {S : Set Plane} {n : ℕ} (hn : 2 ≤ n)
    (hstrict : constrainedQuantError P S n < constrainedQuantError P S (n - 1))
    {α : Set Plane} (hopt : IsOptimalPointSet P S n α) :
    α.ncard = n ∧ ∀ a ∈ α, 0 < P (voronoiRegion α a) := by
  rcases hopt with ⟨hfin, hsub, h1, hle, herr⟩
  have hcard : α.ncard = n := by
    by_contra hne
    linarith [constrainedQuantError_le (P := P) (n := n - 1) hfin hsub h1 (by omega)]
  refine ⟨hcard, fun a ha ↦ pos_iff_ne_zero.2 fun hzero ↦ ?_⟩
  let β : Set Plane := α \ {a}
  have hβfin : β.Finite := hfin.sdiff
  have hβcard : β.ncard = n - 1 := by rw [Set.ncard_sdiff_singleton_of_mem ha, hcard]
  have hβne : β.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hae : (fun x ↦ Metric.infDist x β ^ 2) =ᵐ[P] (fun x ↦ Metric.infDist x α ^ 2) := by
    filter_upwards [(mem_ae_iff.2 (by rwa [compl_compl]) : (voronoiRegion α a)ᶜ ∈ ae P)] with x hx
    have hcov : x ∈ ⋃ b ∈ α, voronoiRegion α b := by
      rw [Metric.iUnion_voronoiCell_of_finite hfin ⟨a, ha⟩]; exact Set.mem_univ x
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.1 hcov
    have hbβ : b ∈ β := ⟨hb, fun h ↦ hx (h ▸ hxb)⟩
    rw [le_antisymm
      ((Metric.infDist_le_dist_of_mem hbβ).trans_eq
        (Metric.dist_eq_infDist_of_mem_voronoiCell hb hxb))
      (Metric.infDist_le_infDist_of_subset Set.sdiff_subset hβne)]
  have hdist_eq : distortionError P β = distortionError P α := integral_congr_ae hae
  have hbound := constrainedQuantError_le (P := P) (n := n - 1) hβfin
    (Set.sdiff_subset.trans hsub) (by omega) (by omega)
  linarith

/-- For $n = 1$, the single element of any optimal $1$-point set has Voronoi measure $1 > 0$. -/
theorem voronoi_measure_eq_one_of_isOptimalPointSet_one {P : Measure Plane} [IsProbabilityMeasure P]
    {S : Set Plane} {α : Set Plane} (hopt : IsOptimalPointSet P S 1 α) {a : Plane} (ha : a ∈ α) :
    P (voronoiRegion α a) = 1 := by
  obtain ⟨b, rfl⟩ := Set.ncard_eq_one.1 (le_antisymm hopt.2.2.2.1 hopt.2.2.1)
  rw [Set.mem_singleton_iff.1 ha, voronoiRegion, Metric.voronoiCell_singleton_self, measure_univ]

/-- Counterexample to the unguarded statement of Voronoi positivity in constrained quantization:
there exists a Borel probability measure $P \ll \mathrm{volume}$ on `Plane` (atomless, with finite
second moment), a nonempty compact connected constraint $S \subseteq \mathbb{R}^2$, and a
$2$-element optimal set $\alpha_2$ containing $a \in \alpha_2$ with $P(M(a \mid \alpha_2)) = 0$. -/
theorem exists_optimal_zero_voronoi_measure_counterexample :
    ∃ (P : Measure Plane) (S α₂ : Set Plane) (a : Plane),
      IsProbabilityMeasure P ∧ P ≪ volume ∧ NullSingletonClass P ∧
      Integrable (fun x : Plane ↦ dist x 0 ^ 2) P ∧
      IsCompact S ∧ S.Nonempty ∧ IsOptimalPointSet P S 2 α₂ ∧
      α₂.ncard = 2 ∧ a ∈ α₂ ∧ P (voronoiRegion α₂ a) = 0 := by
  let B : Set Plane := Metric.closedBall 0 1
  have hB_pos : volume B ≠ 0 := (Metric.measure_closedBall_pos volume (0 : Plane) one_pos).ne'
  have hB_fin : volume B ≠ ⊤ := (isCompact_closedBall (0 : Plane) 1).measure_lt_top.ne
  let P : Measure Plane := ProbabilityTheory.cond volume B
  have hP_prob : IsProbabilityMeasure P := cond_isProbabilityMeasure_of_finite hB_pos hB_fin
  have hP_ac : P ≪ volume := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    dsimp [P]; rw [ProbabilityTheory.cond_apply measurableSet_closedBall,
      measure_mono_null Set.inter_subset_right hs, mul_zero]
  have hP_int : Integrable (fun x : Plane ↦ dist x 0 ^ 2) P := by
    dsimp [P]; rw [ProbabilityTheory.cond]
    exact (((continuous_id.dist continuous_const).pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Plane) 1)).smul_measure (ENNReal.inv_ne_top.2 hB_pos)
  let S : Set Plane := (fun y : ℝ ↦ pt 0 y) '' Set.Icc 2 3
  have hS_comp : IsCompact S :=
    isCompact_Icc.image (continuous_pt.comp (continuous_const.prodMk continuous_id))
  let α₂ : Set Plane := {pt 0 2, pt 0 3}
  have h23 : pt 0 2 ≠ pt 0 3 := fun h ↦ by have := (pt_inj.1 h).2; norm_num at this
  have hα₂_fin : α₂.Finite := (Set.finite_singleton _).insert _
  have hα₂_sub : α₂ ⊆ S := by
    rintro p (rfl | rfl) <;> [exact ⟨2, by norm_num, rfl⟩; exact ⟨3, by norm_num, rfl⟩]
  have hx1_of_B : ∀ x ∈ B, x 1 ≤ 1 := fun x hxB ↦ by
    have hd : dist x 0 ≤ 1 := Metric.mem_closedBall.1 hxB
    have hd2 : dist x 0 ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := x) (y := 0)]
    rw [dist_sq_plane, show (0 : Plane) 0 = 0 from rfl,
      show (0 : Plane) 1 = 0 from rfl, sub_zero, sub_zero] at hd2
    nlinarith [sq_nonneg (x 0)]
  have hα₂_ncard : α₂.ncard = 2 := Set.ncard_pair h23
  have hopt : IsOptimalPointSet P S 2 α₂ := by
    rw [isOptimalPointSet_iff_forall_le]
    refine ⟨hα₂_fin, hα₂_sub, by omega, by omega, fun β hβf hβS hβ1 _ ↦ ?_⟩
    have hβne : β.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    refine integral_mono_ae (integrable_infDist_sq hP_int ⟨pt 0 2, Or.inl rfl⟩)
      (integrable_infDist_sq hP_int hβne) ?_
    filter_upwards [ae_cond_mem (μ := volume) measurableSet_closedBall] with x hxB
    obtain ⟨q, hqβ, hqdist⟩ := hβf.isCompact.exists_infDist_eq_dist hβne x
    rcases hβS hqβ with ⟨y, ⟨hy2, _⟩, rfl⟩
    have hle_pt : Metric.infDist x α₂ ^ 2 ≤ dist x (pt 0 2) ^ 2 :=
      sq_le_sq.2 (by
        rw [abs_of_nonneg Metric.infDist_nonneg, abs_of_nonneg dist_nonneg]
        exact Metric.infDist_le_dist_of_mem (Or.inl rfl))
    have hpt_y : dist x (pt 0 2) ^ 2 ≤ dist x (pt 0 y) ^ 2 := by
      rw [dist_sq_plane, dist_sq_plane, pt_zero, pt_one, pt_zero, pt_one]
      nlinarith [hx1_of_B x hxB]
    exact hle_pt.trans (hqdist ▸ hpt_y)
  have hzero : P (voronoiRegion α₂ (pt 0 3)) = 0 := by
    dsimp [P]; rw [ProbabilityTheory.cond_apply measurableSet_closedBall]
    have hempty : B ∩ voronoiRegion α₂ (pt 0 3) = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hxB hxv
      have h1 : dist x (pt 0 3) ^ 2 ≤ dist x (pt 0 2) ^ 2 :=
        sq_le_sq.2 (by
          rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]
          exact Metric.mem_voronoiCell_iff.1 hxv (pt 0 2) (Or.inl rfl))
      rw [dist_sq_plane, dist_sq_plane, pt_zero, pt_one, pt_zero, pt_one] at h1
      linarith [hx1_of_B x hxB]
    rw [hempty, measure_empty, mul_zero]
  exact ⟨P, S, α₂, pt 0 3, hP_prob, hP_ac, ⟨fun x ↦ hP_ac (measure_singleton x)⟩, hP_int, hS_comp,
    ⟨pt 0 2, 2, by norm_num, rfl⟩, hopt, hα₂_ncard, Or.inr rfl, hzero⟩

/-- Counterexample to Voronoi boundary nullity for general atomless Borel probability measures in
constrained quantization: on `baseUniformMeasure` itself with compact constraint
$S = \{(1, 1), (1, -1)\}$, $\alpha_2 = S$ is an optimal $2$-point set yet
`baseUniformMeasure (frontier (voronoiRegion α₂ (pt 1 1))) = 1`. -/
theorem exists_optimal_pos_boundary_measure_counterexample :
    ∃ (S α₂ : Set Plane) (a : Plane),
      IsCompact S ∧ S.Nonempty ∧
      IsOptimalPointSet baseUniformMeasure S 2 α₂ ∧ α₂.ncard = 2 ∧ a ∈ α₂ ∧
      baseUniformMeasure (frontier (voronoiRegion α₂ a)) = 1 := by
  let S : Set Plane := {pt 1 1, pt 1 (-1)}
  have hne_pts : pt 1 1 ≠ pt 1 (-1) := fun h ↦ by have := (pt_inj.1 h).2; norm_num at this
  have hS_fin : S.Finite := (Set.finite_singleton _).insert _
  have hncard : S.ncard = 2 := Set.ncard_pair hne_pts
  have hopt : IsOptimalPointSet baseUniformMeasure S 2 S :=
    isOptimalPointSet_iff_forall_le.2 ⟨hS_fin, Set.Subset.rfl, by omega, by omega,
      fun _ _ hβS hβ1 _ ↦ distortionError_anti integrable_dist_sq_zero_baseUniformMeasure
        (Set.nonempty_of_ncard_ne_zero (by omega)) hβS⟩
  have hbase_sub : embedBase '' Set.Icc 0 2 ⊆ frontier (voronoiRegion S (pt 1 1)) := by
    rintro _ ⟨x, -, rfl⟩
    rw [(Metric.isClosed_voronoiCell S (pt 1 1)).frontier_eq]
    refine ⟨Metric.mem_voronoiCell_iff.2 ?_, fun hint ↦ ?_⟩
    · rintro q (rfl | rfl)
      · exact le_rfl
      · exact (sq_le_sq₀ dist_nonneg dist_nonneg).1
          (by rw [embedBase_def, dist_pt_sq, dist_pt_sq]; linarith)
    · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
      let y : Plane := pt x (-ε / 2)
      have hy_ball : y ∈ Metric.ball (embedBase x) ε := by
        rw [Metric.mem_ball]
        have hd : dist y (embedBase x) = ε / 2 :=
          (sq_eq_sq₀ dist_nonneg (by linarith)).1 (by rw [embedBase_def, dist_pt_sq]; ring)
        linarith
      have hy_le := Metric.mem_voronoiCell_iff.1 (hball hy_ball) (pt 1 (-1)) (Or.inr rfl)
      have hsq_le : dist y (pt 1 1) ^ 2 ≤ dist y (pt 1 (-1)) ^ 2 :=
        sq_le_sq.2 (by rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]; exact hy_le)
      rw [dist_pt_sq, dist_pt_sq] at hsq_le; linarith
  have hmeas : MeasurableSet (embedBase '' Set.Icc 0 2) :=
    (isCompact_Icc.image isometry_embedBase.continuous).isClosed.measurableSet
  have hmeas1 : baseUniformMeasure (frontier (voronoiRegion S (pt 1 1))) = 1 :=
    le_antisymm prob_le_one
      (((prob_compl_eq_zero_iff hmeas).1 baseUniformMeasure_compl_base_eq_zero) ▸
        measure_mono hbase_sub)
  exact ⟨S, S, pt 1 1, hS_fin.isCompact, ⟨pt 1 1, Or.inl rfl⟩, hopt, hncard, Or.inl rfl, hmeas1⟩

/-- Along the support line `Set.range embedBase` ($y = 0$), if every site in a finite configuration
$\alpha \subseteq \mathrm{constraintSet}$ has positive `baseUniformMeasure` of its Voronoi region,
then two sites $p, q \in \alpha$ can share a Voronoi point on the base line only when no site
$r \in \alpha$ has $p_0 < r_0 < q_0$. -/
theorem baseVoronoi_inter_nonempty_only_adjacent {α : Set Plane}
    (hfin : α.Finite) (hsub : α ⊆ constraintSet)
    (hpos : ∀ a ∈ α, 0 < baseUniformMeasure (voronoiRegion α a))
    {p q : Plane} (hp : p ∈ α) (hq : q ∈ α)
    (hinter : ((voronoiRegion α p ∩ voronoiRegion α q) ∩ Set.range embedBase).Nonempty) :
    ∀ r ∈ α, ¬ (p 0 < r 0 ∧ r 0 < q 0) := by
  rintro r hr ⟨hpr, hrq⟩
  obtain ⟨_, ⟨hxp, hxq⟩, x, rfl⟩ := hinter
  have hopen_pos : 0 < baseUniformMeasure (Metric.openVoronoiCell α r ∩ Set.range embedBase) := by
    have hfr := baseUniformMeasure_frontier_voronoiRegion_eq_zero hfin hsub hr
    have hdiff_null : baseUniformMeasure (voronoiRegion α r \ Metric.openVoronoiCell α r) = 0 := by
      refine measure_mono_null (fun w hw ↦ ?_) hfr
      rw [(Metric.isClosed_voronoiCell α r).frontier_eq]
      refine ⟨hw.1, fun hint ↦ hw.2 (Metric.mem_openVoronoiCell_iff.2 fun b hb hbr ↦ ?_)⟩
      by_contra hge
      have heq : w ∈ voronoiRegion α r ∩ voronoiRegion α b :=
        ⟨hw.1, Metric.mem_voronoiCell_iff.2 fun c hc ↦
          (le_of_not_gt hge).trans (Metric.mem_voronoiCell_iff.1 hw.1 c hc)⟩
      have hfr_rb : w ∈ frontier (voronoiRegion α r) :=
        ((frontier_voronoiRegion_inter_eq hr hb (Ne.symm hbr)).symm ▸ heq).1
      rw [(Metric.isClosed_voronoiCell α r).frontier_eq] at hfr_rb; exact hfr_rb.2 hint
    have ho_pos : 0 < baseUniformMeasure (Metric.openVoronoiCell α r) := by
      have hcov : voronoiRegion α r ⊆
          Metric.openVoronoiCell α r ∪ (voronoiRegion α r \ Metric.openVoronoiCell α r) :=
        fun w hw ↦ (em (w ∈ Metric.openVoronoiCell α r)).imp id fun h ↦ ⟨hw, h⟩
      have hle := (measure_mono (μ := baseUniformMeasure) hcov).trans (measure_union_le _ _)
      rw [hdiff_null, add_zero] at hle
      exact (hpos r hr).trans_le hle
    have hbase_ae : Set.range embedBase ∈ ae baseUniformMeasure := by
      refine Filter.mem_of_superset (mem_ae_iff.2 baseUniformMeasure_compl_base_eq_zero) ?_
      rintro _ ⟨t, -, rfl⟩; exact ⟨t, rfl⟩
    have heq : baseUniformMeasure (Metric.openVoronoiCell α r ∩ Set.range embedBase) =
        baseUniformMeasure (Metric.openVoronoiCell α r) := by
      refine measure_congr ?_; filter_upwards [hbase_ae] with w hw
      simp only [Set.mem_inter_iff, hw, and_true]
    rwa [heq]
  obtain ⟨_, ⟨hxr_open, x_r, rfl⟩⟩ := nonempty_of_measure_ne_zero hopen_pos.ne'
  have h1 : sqDistBase x p ≤ sqDistBase x r := by
    rw [sqDistBase_eq_dist_sq, sqDistBase_eq_dist_sq]
    exact sq_le_sq.2 (by
      rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]
      exact Metric.mem_voronoiCell_iff.1 hxp r hr)
  have h2 : sqDistBase x_r r < sqDistBase x_r p := by
    rw [sqDistBase_eq_dist_sq, sqDistBase_eq_dist_sq]
    have hlt := Metric.mem_openVoronoiCell_iff.1 hxr_open p hp (fun h ↦ hpr.ne (congrArg (· 0) h))
    nlinarith [dist_nonneg (x := embedBase x_r) (y := r), dist_nonneg (x := embedBase x_r) (y := p)]
  have h3 : sqDistBase x q ≤ sqDistBase x r := by
    rw [sqDistBase_eq_dist_sq, sqDistBase_eq_dist_sq]
    exact sq_le_sq.2 (by
      rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]
      exact Metric.mem_voronoiCell_iff.1 hxq r hr)
  have h4 : sqDistBase x_r r < sqDistBase x_r q := by
    rw [sqDistBase_eq_dist_sq, sqDistBase_eq_dist_sq]
    have hlt := Metric.mem_openVoronoiCell_iff.1 hxr_open q hq (fun h ↦ hrq.ne' (congrArg (· 0) h))
    nlinarith [dist_nonneg (x := embedBase x_r) (y := r), dist_nonneg (x := embedBase x_r) (y := q)]
  rw [sqDistBase_def, sqDistBase_def] at h1 h2 h3 h4
  nlinarith [show 0 < 2 * (r 0 - p 0) * (x_r - x) by linarith,
    show 0 < 2 * (q 0 - r 0) * (x - x_r) by linarith]

/-- In $\mathbb{R}^2$ away from $y = 0$, non-adjacent sites for $n = 4$ share a common Voronoi
boundary below the base line: for $a_1 = 1/16$, $a_2 = 3/16$, $b_2 = 29/16$, $b_1 = 31/16$, the
site $a_2$ separates $a_1$ and $b_1$ in coordinate order yet
$(1, -1) \in \partial M(a_1 \mid \alpha_4) \cap \partial M(b_1 \mid \alpha_4)$. -/
theorem exists_nonadjacent_common_boundary_in_plane :
    let α₄ : Set Plane :=
      {sideS1Pt (1 / 16), sideS1Pt (3 / 16), sideS2Pt (29 / 16), sideS2Pt (31 / 16)}
    α₄ ⊆ constraintSet ∧ sideS1Pt (1 / 16) 0 < sideS1Pt (3 / 16) 0 ∧
      sideS1Pt (3 / 16) 0 < sideS2Pt (31 / 16) 0 ∧
      pt 1 (-1) ∈ frontier (voronoiRegion α₄ (sideS1Pt (1 / 16))) ∩
        frontier (voronoiRegion α₄ (sideS2Pt (31 / 16))) ∧
      AreAdjacentIn α₄ (sideS1Pt (1 / 16)) (sideS2Pt (31 / 16)) := by
  intro α₄
  have hp : sideS1Pt (1 / 16) ∈ α₄ := Or.inl rfl
  have hq : sideS2Pt (31 / 16) ∈ α₄ := Or.inr (Or.inr (Or.inr rfl))
  have hpq : sideS1Pt (1 / 16) ≠ sideS2Pt (31 / 16) := fun h ↦ by
    have := congrArg (fun w : Plane ↦ w 0) h; norm_num [sideS1Pt_zero, sideS2Pt_zero] at this
  have hsub : α₄ ⊆ constraintSet := by
    rintro w (rfl | rfl | rfl | rfl) <;>
      [exact Or.inl (by simp [mem_sideS1_iff]; norm_num);
       exact Or.inl (by simp [mem_sideS1_iff]; norm_num);
       exact Or.inr (by simp [mem_sideS2_iff]; norm_num);
       exact Or.inr (by simp [mem_sideS2_iff]; norm_num)]
  have hsqrt : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have he_p : pt 1 (-1) ∈ voronoiRegion α₄ (sideS1Pt (1 / 16)) := by
    refine Metric.mem_voronoiCell_iff.2 fun w hw ↦ (sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_
    rcases hw with rfl | rfl | rfl | rfl
    · rfl
    · rw [sideS1Pt_def, sideS1Pt_def, dist_pt_sq, dist_pt_sq]; nlinarith
    · rw [sideS1Pt_def, sideS2Pt_def, dist_pt_sq, dist_pt_sq]; nlinarith
    · rw [sideS1Pt_def, sideS2Pt_def, dist_pt_sq, dist_pt_sq]; ring_nf; linarith
  have he_q : pt 1 (-1) ∈ voronoiRegion α₄ (sideS2Pt (31 / 16)) :=
    Metric.mem_voronoiCell_iff.2 fun w hw ↦
      ((sq_eq_sq₀ dist_nonneg dist_nonneg).1
        (by rw [sideS1Pt_def, sideS2Pt_def, dist_pt_sq, dist_pt_sq]; ring) :
          dist (pt 1 (-1)) (sideS2Pt (31 / 16)) = dist (pt 1 (-1)) (sideS1Pt (1 / 16))) ▸
        Metric.mem_voronoiCell_iff.1 he_p w hw
  have hfr : pt 1 (-1) ∈ frontier (voronoiRegion α₄ (sideS1Pt (1 / 16))) ∩
      frontier (voronoiRegion α₄ (sideS2Pt (31 / 16))) :=
    (frontier_voronoiRegion_inter_eq hp hq hpq) ▸ ⟨he_p, he_q⟩
  exact ⟨hsub, by norm_num, by norm_num, hfr, hp, hq, hpq, ⟨pt 1 (-1), hfr⟩⟩

end Papers.arxiv_2312_16615
