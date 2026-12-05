module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henry-Louis de Kergorlay and Desmond John Higham, "Connectivity of Random Geometric Hypergraphs",
arXiv:2309.09305 (v1), https://arxiv.org/abs/2309.09305. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Cubic Grid Covers and Connectivity Reduction on Bounded Lipschitz Domains

This module constructs the axis-aligned cubic grid partition of $\mathbb{R}^d$ (`gridCube`,
`gridCubeCenter`), finite sets of interior grid cubes (`interiorCubeIndices`, `interiorCubeFinset`)
with their cardinality-volume bound, the literal boundary-adjacent cells from the source preprint
(`gridAdj`, `paperCell`, `paperCellWithCenter`), and the repaired covering cells `repCell` given
by $D \cap \overline{B}(c_i, R_{\mathrm{cell}})$.

Using an interior ball-lifting corkscrew lemma for domains with `HasLipschitzBoundary`, we show
that for every connected bounded Lipschitz domain $D \subseteq \mathbb{R}^d$ ($d > 0$) and every
sufficiently small threshold radius $r > 0$, the repaired cells indexed by interior grid cubes cover
$D$, have diameter strictly less than $r$, form a connected overlap graph `cellOverlapGraph`, yield
ball coverings from hitting sets, and reduce connectivity of bipartite geometric graphs on
$A \oplus B$ to simultaneous hitting of every repaired cell
(`SimpleGraph.connected_bipartite_of_cell_cover`). We also prove that every open Euclidean ball
$B(x_0, R) \subset \mathbb{R}^d$ ($d > 0$, $R > 0$) is a connected bounded Lipschitz domain.

## Main declarations

* `MeasureTheory.gridCube`, `MeasureTheory.gridCubeCenter`, `MeasureTheory.measurableSet_gridCube`,
  `MeasureTheory.volume_gridCube`, `MeasureTheory.pairwise_disjoint_gridCube`,
  `MeasureTheory.iUnion_gridCube`, `MeasureTheory.dist_mem_gridCube_center_le`,
  `MeasureTheory.gridCube_subset_closedBall_of_mem`: axis-aligned grid cubes and metric bounds.
* `MeasureTheory.interiorCubeIndices`, `MeasureTheory.finite_interiorCubeIndices`,
  `MeasureTheory.interiorCubeFinset`,
  `MeasureTheory.card_interiorCubeFinset_mul_pow_le_volume_real`: interior grid cubes and total
  volume bound.
* `MeasureTheory.gridAdj`, `MeasureTheory.paperCell`, `MeasureTheory.paperCellWithCenter`: literal
  grid adjacency and boundary-cell definitions from the source text.
* `MeasureTheory.repCell`, `MeasureTheory.exists_ball_subset_of_hasLipschitzBoundary`,
  `MeasureTheory.lipCoverConst`, `MeasureTheory.lipCoverMaxWidth`, `MeasureTheory.lipCellRadius`,
  `MeasureTheory.cellOverlapGraph`, `MeasureTheory.exists_repCell_cover_of_hasLipschitzBoundary`,
  `MeasureTheory.exists_repCell_cover_of_isBoundedLipschitzDomain`: repaired Lipschitz covering
  cells and connectivity theorem.
* `SimpleGraph.connected_bipartite_of_cell_cover`: alternating-path connectivity reduction for
  bipartite geometric graphs hitting every repaired cell.
* `MeasureTheory.isBoundedLipschitzDomain_ball`, `MeasureTheory.isConnected_ball`: all-dimensions
  Euclidean ball witnesses.

## Source correspondence

Corresponds to Section 3 (`\label{sec:conn}`) of
`RandomGeomHypergraph.tex`:
* Grid construction and volume/cardinality count (`\label{lemma: existence weak version}` proof).
* Pairwise diameter bound (`\label{ineq: cube max pairwise distance}`), hitting-set ball covering,
  and alternating-path bipartite graph connectivity (`\label{thm:conn}` proof).

-/

public section

noncomputable section

open Metric Set MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2309_09305

namespace MeasureTheory

section GridCubes

/-- Axis-aligned half-open grid cube of side length $h$ indexed by
$i : \mathrm{Fin}\, d \to \mathbb{Z}$ in $\mathbb{R}^d$. -/
def gridCube (d : ℕ) (h : ℝ) (i : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k, (i k : ℝ) * h ≤ x k ∧ x k < ((i k : ℝ) + 1) * h}

/-- Unfolding of `gridCube`. -/
theorem gridCube_def (d : ℕ) (h : ℝ) (i : Fin d → ℤ) :
    gridCube d h i = {x | ∀ k, (i k : ℝ) * h ≤ x k ∧ x k < ((i k : ℝ) + 1) * h} := by rfl

/-- Membership characterization for `gridCube`. -/
@[simp, grind =] theorem mem_gridCube {d : ℕ} {h : ℝ} {i : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ gridCube d h i ↔ ∀ k, (i k : ℝ) * h ≤ x k ∧ x k < ((i k : ℝ) + 1) * h := by rfl

/-- Center of the grid cube `gridCube d h i` with coordinates $(i_k + 1/2) h$. -/
def gridCubeCenter (d : ℕ) (h : ℝ) (i : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k ↦ ((i k : ℝ) + 1 / 2) * h

/-- Unfolding of `gridCubeCenter`. -/
theorem gridCubeCenter_def (d : ℕ) (h : ℝ) (i : Fin d → ℤ) :
    gridCubeCenter d h i = WithLp.toLp 2 fun k ↦ ((i k : ℝ) + 1 / 2) * h := by rfl

/-- Coordinate evaluation of `gridCubeCenter`. -/
@[simp, grind =] theorem gridCubeCenter_apply {d : ℕ} {h : ℝ} {i : Fin d → ℤ} (k : Fin d) :
    gridCubeCenter d h i k = ((i k : ℝ) + 1 / 2) * h := by rfl

/-- When $h > 0$, `gridCubeCenter d h i` belongs to `gridCube d h i`. -/
theorem gridCubeCenter_mem_gridCube {d : ℕ} {h : ℝ} (hh : 0 < h) (i : Fin d → ℤ) :
    gridCubeCenter d h i ∈ gridCube d h i := fun k ↦ by
  rw [gridCubeCenter_apply]
  constructor <;> nlinarith

/-- When $h > 0$, every `gridCube d h i` is nonempty. -/
theorem gridCube_nonempty {d : ℕ} {h : ℝ} (hh : 0 < h) (i : Fin d → ℤ) :
    (gridCube d h i).Nonempty :=
  ⟨gridCubeCenter d h i, gridCubeCenter_mem_gridCube hh i⟩

/-- Every `gridCube d h i` is Borel measurable. -/
theorem measurableSet_gridCube {d : ℕ} {h : ℝ} {i : Fin d → ℤ} :
    MeasurableSet (gridCube d h i) := by
  have heq : gridCube d h i =
      ⋂ k : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) ⁻¹'
        Ico ((i k : ℝ) * h) (((i k : ℝ) + 1) * h) := by
    ext x; simp [mem_gridCube, mem_Ico]
  rw [heq]
  exact MeasurableSet.iInter fun k ↦
    measurableSet_Ico.preimage (EuclideanSpace.proj k).continuous.measurable

/-- Lebesgue volume of `gridCube d h i` equals $h^d$ for $h \ge 0$. -/
theorem volume_gridCube {d : ℕ} {h : ℝ} (hh : 0 ≤ h) (i : Fin d → ℤ) :
    volume (gridCube d h i) = ENNReal.ofReal (h ^ d) := by
  let me : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hmp : MeasurePreserving me volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  have hpre : me ⁻¹' gridCube d h i =
      Set.univ.pi fun k : Fin d ↦ Ico ((i k : ℝ) * h) (((i k : ℝ) + 1) * h) := by
    ext y
    simp only [mem_preimage, mem_gridCube, mem_univ_pi, mem_Ico]
    rfl
  rw [← hmp.measure_preimage measurableSet_gridCube.nullMeasurableSet, hpre, volume_pi_pi]
  have hsub : ∀ k : Fin d, ((i k : ℝ) + 1) * h - (i k : ℝ) * h = h := fun k ↦ by ring
  simp only [Real.volume_Ico, hsub, Finset.prod_const, Finset.card_fin, ENNReal.ofReal_pow hh]

/-- Distinct grid cubes of width $h > 0$ are pairwise disjoint. -/
theorem pairwise_disjoint_gridCube {d : ℕ} {h : ℝ} (hh : 0 < h) :
    Pairwise (Function.onFun Disjoint (gridCube d h)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  have hne : ∃ k : Fin d, i k ≠ j k := by
    by_contra! hall
    exact hij (funext hall)
  rcases hne with ⟨k, hk⟩
  rcases (mem_gridCube.mp hxi) k with ⟨hxi_lo, hxi_hi⟩
  rcases (mem_gridCube.mp hxj) k with ⟨hxj_lo, hxj_hi⟩
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · have hle : (i k : ℝ) + 1 ≤ (j k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have hmul : ((i k : ℝ) + 1) * h ≤ (j k : ℝ) * h := mul_le_mul_of_nonneg_right hle hh.le
    linarith
  · have hle : (j k : ℝ) + 1 ≤ (i k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    have hmul : ((j k : ℝ) + 1) * h ≤ (i k : ℝ) * h := mul_le_mul_of_nonneg_right hle hh.le
    linarith

/-- Grid cubes of width $h > 0$ cover all of $\mathbb{R}^d$. -/
theorem iUnion_gridCube {d : ℕ} {h : ℝ} (hh : 0 < h) :
    (⋃ i : Fin d → ℤ, gridCube d h i) = univ := by
  ext x
  simp only [mem_iUnion, mem_gridCube, mem_univ, iff_true]
  refine ⟨fun k ↦ ⌊x k / h⌋, fun k ↦ ?_⟩
  have hlo : (⌊x k / h⌋ : ℝ) ≤ x k / h := Int.floor_le (x k / h)
  have hhi : x k / h < (⌊x k / h⌋ : ℝ) + 1 := Int.lt_floor_add_one (x k / h)
  exact ⟨(le_div_iff₀ hh).mp hlo, (div_lt_iff₀ hh).mp hhi⟩

/-- Any point in `gridCube d h i` ($h \ge 0$) lies within distance $\frac{\sqrt{d}}{2} h$ of
`gridCubeCenter d h i`. -/
theorem dist_mem_gridCube_center_le {d : ℕ} {h : ℝ} (hh : 0 ≤ h) {i : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ gridCube d h i) :
    dist x (gridCubeCenter d h i) ≤ Real.sqrt d / 2 * h := by
  rw [← sq_le_sq₀ dist_nonneg (by positivity), dist_eq_norm, EuclideanSpace.norm_sq_eq]
  have hterm : ∀ k : Fin d, ‖(x - gridCubeCenter d h i) k‖ ^ 2 ≤ (h / 2) ^ 2 := by
    intro k
    rcases (mem_gridCube.mp hx) k with ⟨hlo, hhi⟩
    rw [PiLp.sub_apply, gridCubeCenter_apply, Real.norm_eq_abs, sq_abs]
    have h1 : -(h / 2) ≤ x k - ((i k : ℝ) + 1 / 2) * h := by linarith
    have h2 : x k - ((i k : ℝ) + 1 / 2) * h ≤ h / 2 := by linarith
    nlinarith [abs_le.mpr ⟨h1, h2⟩, sq_abs (x k - ((i k : ℝ) + 1 / 2) * h)]
  calc
    ∑ k : Fin d, ‖(x - gridCubeCenter d h i) k‖ ^ 2
      ≤ ∑ _k : Fin d, (h / 2) ^ 2 := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (d : ℝ) * (h / 2) ^ 2 := by simp
    _ = (Real.sqrt d / 2 * h) ^ 2 := by
      rw [mul_pow (Real.sqrt d / 2) h 2, div_pow (Real.sqrt d) 2 2,
        Real.sq_sqrt (Nat.cast_nonneg d)]
      ring

/-- Any grid cube containing $w$ ($h \ge 0$) is contained in $\overline{B}(w, \sqrt{d}\,h)$. -/
theorem gridCube_subset_closedBall_of_mem {d : ℕ} {h : ℝ} (hh : 0 ≤ h) {i : Fin d → ℤ}
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ gridCube d h i) :
    gridCube d h i ⊆ closedBall w (Real.sqrt d * h) := fun x hx ↦ by
  rw [mem_closedBall]
  calc
    dist x w ≤ dist x (gridCubeCenter d h i) + dist (gridCubeCenter d h i) w := dist_triangle _ _ _
    _ = dist x (gridCubeCenter d h i) + dist w (gridCubeCenter d h i) := by rw [dist_comm w]
    _ ≤ Real.sqrt d / 2 * h + Real.sqrt d / 2 * h :=
      add_le_add (dist_mem_gridCube_center_le hh hx) (dist_mem_gridCube_center_le hh hw)
    _ = Real.sqrt d * h := by ring

/-- Set of grid indices whose cubes of width $h$ lie entirely inside $D$. -/
def interiorCubeIndices {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ) :
    Set (Fin d → ℤ) :=
  {i | gridCube d h i ⊆ D}

/-- Unfolding of `interiorCubeIndices`. -/
theorem interiorCubeIndices_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ) :
    interiorCubeIndices D h = {i | gridCube d h i ⊆ D} := by rfl

/-- Membership characterization for `interiorCubeIndices`. -/
@[simp, grind =] theorem mem_interiorCubeIndices {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {h : ℝ} {i : Fin d → ℤ} :
    i ∈ interiorCubeIndices D h ↔ gridCube d h i ⊆ D := by rfl

/-- A bounded set $D \subseteq \mathbb{R}^d$ contains only finitely many grid cubes of width
$h > 0$. -/
theorem finite_interiorCubeIndices {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : Bornology.IsBounded D) {h : ℝ} (hh : 0 < h) :
    (interiorCubeIndices D h).Finite := by
  obtain ⟨R, hR⟩ := hD.subset_closedBall 0
  let R' : ℝ := max R 0
  let N : ℤ := ⌈R' / h + 1⌉
  let box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-N) N
  refine box.finite_toSet.subset fun i hi ↦ ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro k
  have hc_mem : gridCubeCenter d h i ∈ D :=
    (mem_interiorCubeIndices.mp hi) (gridCubeCenter_mem_gridCube hh i)
  have hc_ball : ‖gridCubeCenter d h i‖ ≤ R' :=
    (mem_closedBall_zero_iff.mp (hR hc_mem)).trans (le_max_left R 0)
  have hcoord : |((i k : ℝ) + 1 / 2) * h| ≤ R' := by
    simpa [gridCubeCenter_apply] using (PiLp.norm_apply_le (gridCubeCenter d h i) k).trans hc_ball
  rw [abs_mul, abs_of_pos hh] at hcoord
  have hdiv : |(i k : ℝ) + 1 / 2| ≤ R' / h := (le_div_iff₀ hh).mpr hcoord
  have hi_abs : |(i k : ℝ)| ≤ (N : ℝ) := by
    have htri : |(i k : ℝ)| ≤ |(i k : ℝ) + 1 / 2| + 1 / 2 := by
      have hadd := abs_add_le ((i k : ℝ) + 1 / 2) (-1 / 2 : ℝ)
      have hnorm : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
      have heq : ((i k : ℝ) + 1 / 2) + (-1 / 2 : ℝ) = (i k : ℝ) := by ring
      rw [heq, hnorm] at hadd
      exact hadd
    have hceil : R' / h + 1 ≤ (N : ℝ) := Int.le_ceil _
    linarith
  rw [Finset.mem_Icc]
  have hpair : -(N : ℝ) ≤ (i k : ℝ) ∧ (i k : ℝ) ≤ (N : ℝ) := abs_le.mp hi_abs
  exact ⟨by exact_mod_cast hpair.1, by exact_mod_cast hpair.2⟩

/-- Finite set of interior grid cube indices for $D$ at width $h$, defaulting to $\emptyset$ when
infinitely many cubes lie inside $D$. -/
noncomputable def interiorCubeFinset {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ) :
    Finset (Fin d → ℤ) :=
  @dite _ ((interiorCubeIndices D h).Finite) (Classical.propDecidable _)
    (fun hfin ↦ hfin.toFinset) (fun _ ↦ ∅)

/-- Unfolding of `interiorCubeFinset`. -/
theorem interiorCubeFinset_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ) :
    interiorCubeFinset D h =
      @dite _ ((interiorCubeIndices D h).Finite) (Classical.propDecidable _)
        (fun hfin ↦ hfin.toFinset) (fun _ ↦ ∅) := by rfl

/-- When `interiorCubeIndices D h` is finite, `interiorCubeFinset D h` equals `hfin.toFinset`. -/
theorem interiorCubeFinset_eq_toFinset {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} {h : ℝ}
    (hfin : (interiorCubeIndices D h).Finite) :
    interiorCubeFinset D h = hfin.toFinset := by
  rw [interiorCubeFinset_def]
  split_ifs
  rfl

/-- Membership characterization for `interiorCubeFinset` when `interiorCubeIndices D h` is
finite. -/
theorem mem_interiorCubeFinset_of_finite {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} {h : ℝ}
    (hfin : (interiorCubeIndices D h).Finite) {i : Fin d → ℤ} :
    i ∈ interiorCubeFinset D h ↔ i ∈ interiorCubeIndices D h := by
  rw [interiorCubeFinset_eq_toFinset hfin, Set.Finite.mem_toFinset]

/-- Membership characterization for `interiorCubeFinset` on a bounded set at width $h > 0$. -/
@[simp, grind =] theorem mem_interiorCubeFinset {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : Bornology.IsBounded D) {h : ℝ} (hh : 0 < h) {i : Fin d → ℤ} :
    i ∈ interiorCubeFinset D h ↔ i ∈ interiorCubeIndices D h :=
  mem_interiorCubeFinset_of_finite (finite_interiorCubeIndices hD hh)

/-- Total volume of the interior grid cubes of a bounded domain $D$ at width $h > 0$ is bounded
above by `volume.real D`. -/
theorem card_interiorCubeFinset_mul_pow_le_volume_real {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) {h : ℝ} (hh : 0 < h) :
    ((interiorCubeFinset D h).card : ℝ) * h ^ d ≤ volume.real D := by
  let S := interiorCubeFinset D h
  have hsub : (⋃ i ∈ S, gridCube d h i) ⊆ D := fun x hx ↦ by
    rcases mem_iUnion₂.mp hx with ⟨i, hiS, hxi⟩
    exact ((mem_interiorCubeFinset hD hh).mp hiS) hxi
  have hvol_union : volume (⋃ i ∈ S, gridCube d h i) = ∑ i ∈ S, volume (gridCube d h i) :=
    measure_biUnion_finset (fun _ _ _ _ hij ↦ pairwise_disjoint_gridCube hh hij)
      fun _ _ ↦ measurableSet_gridCube
  have hsum : (∑ i ∈ S, volume (gridCube d h i)) = ENNReal.ofReal ((S.card : ℝ) * h ^ d) := by
    simp_rw [volume_gridCube hh.le]
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  have hle : ENNReal.ofReal ((S.card : ℝ) * h ^ d) ≤ volume D := by
    rw [← hsum, ← hvol_union]
    exact measure_mono hsub
  obtain ⟨R, hR⟩ := hD.subset_closedBall 0
  have hD_lt : volume D < ⊤ := (measure_mono hR).trans_lt measure_closedBall_lt_top
  rw [Measure.real_def, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ (S.card : ℝ) * h ^ d)]
  exact ENNReal.toReal_mono hD_lt.ne hle

/-- Literal $\ell^\infty$ grid adjacency between distinct grid indices $i, j : \mathrm{Fin}\, d \to
\mathbb{Z}$. -/
def gridAdj {d : ℕ} (i j : Fin d → ℤ) : Prop :=
  i ≠ j ∧ ∀ k, |i k - j k| ≤ 1

/-- Unfolding of `gridAdj`. -/
theorem gridAdj_def {d : ℕ} (i j : Fin d → ℤ) :
    gridAdj i j = (i ≠ j ∧ ∀ k, |i k - j k| ≤ 1) := by rfl

/-- Characterization of `gridAdj`. -/
@[simp, grind =] theorem gridAdj_iff {d : ℕ} {i j : Fin d → ℤ} :
    gridAdj i j ↔ i ≠ j ∧ ∀ k, |i k - j k| ≤ 1 := by rfl

/-- Boundary-crossing neighbor-cube union cell
$Q_{i,h} = \bigcup_{j \notin S_h,\; j \sim i} (C_{j,h} \cap D)$ formed from grid neighbors of
$i$ outside the interior cube index set. -/
def paperCell {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ) (i : Fin d → ℤ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ j ∈ {j | j ∉ interiorCubeIndices D h ∧ gridAdj i j}, gridCube d h j ∩ D

/-- Unfolding of `paperCell`. -/
theorem paperCell_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ) (i : Fin d → ℤ) :
    paperCell D h i =
      ⋃ j ∈ {j | j ∉ interiorCubeIndices D h ∧ gridAdj i j}, gridCube d h j ∩ D := by rfl

/-- Membership characterization for `paperCell`. -/
@[simp, grind =] theorem mem_paperCell {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} {h : ℝ}
    {i : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ paperCell D h i ↔
      ∃ j, j ∉ interiorCubeIndices D h ∧ gridAdj i j ∧ x ∈ gridCube d h j ∧ x ∈ D := by
  simp only [paperCell_def, mem_iUnion, mem_ofPred_eq, mem_inter_iff, exists_prop]
  tauto

/-- Boundary-crossing neighbor-cube cell `paperCell D h i` augmented with the center cube
`gridCube d h i`. -/
def paperCellWithCenter {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ) (i : Fin d → ℤ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  gridCube d h i ∪ paperCell D h i

/-- Unfolding of `paperCellWithCenter`. -/
theorem paperCellWithCenter_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ)
    (i : Fin d → ℤ) :
    paperCellWithCenter D h i = gridCube d h i ∪ paperCell D h i := by rfl

/-- Membership characterization for `paperCellWithCenter`. -/
@[simp, grind =] theorem mem_paperCellWithCenter {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {h : ℝ} {i : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ paperCellWithCenter D h i ↔ x ∈ gridCube d h i ∨ x ∈ paperCell D h i := by rfl

end GridCubes

section RepairedCover

private lemma tangentialCoord_sub {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    tangentialCoord (x - y) = tangentialCoord x - tangentialCoord y := by
  ext i
  simp only [tangentialCoord_apply, PiLp.sub_apply]

private lemma verticalCoord_sub {d : ℕ} (hd : 0 < d) (x y : EuclideanSpace ℝ (Fin d)) :
    verticalCoord (x - y) = verticalCoord x - verticalCoord y := by
  simp only [verticalCoord_apply_of_pos hd, PiLp.sub_apply]

private lemma abs_verticalCoord_le_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    |verticalCoord x| ≤ ‖x‖ := by
  by_cases hd : 0 < d
  · rw [verticalCoord_apply_of_pos hd]
    exact PiLp.norm_apply_le x ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  · simp [verticalCoord_def, hd]

/-- Repaired covering cell $D \cap \overline{B}(c_i, R_{\mathrm{cell}})$ centered at
`gridCubeCenter d h i`. -/
def repCell {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (h R_cell : ℝ) (i : Fin d → ℤ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  D ∩ closedBall (gridCubeCenter d h i) R_cell

/-- Unfolding of `repCell`. -/
theorem repCell_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (h R_cell : ℝ)
    (i : Fin d → ℤ) :
    repCell D h R_cell i = D ∩ closedBall (gridCubeCenter d h i) R_cell := by rfl

/-- Membership characterization for `repCell`. -/
@[simp, grind =] theorem mem_repCell {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {h R_cell : ℝ} {i : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ repCell D h R_cell i ↔ x ∈ D ∧ dist x (gridCubeCenter d h i) ≤ R_cell := by rfl

/-- Every `repCell` of a measurable domain is measurable. -/
theorem measurableSet_repCell {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : MeasurableSet D) (h R_cell : ℝ) (i : Fin d → ℤ) :
    MeasurableSet (repCell D h R_cell i) :=
  hD.inter measurableSet_closedBall

/-- Every `repCell` is contained in the domain $D$. -/
theorem repCell_subset_domain {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (h R_cell : ℝ)
    (i : Fin d → ℤ) : repCell D h R_cell i ⊆ D :=
  inter_subset_left

/-- Any interior grid cube is contained in its repaired cell whenever
$\frac{\sqrt{d}}{2} h \le R_{\mathrm{cell}}$. -/
theorem gridCube_subset_repCell {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} {h R_cell : ℝ}
    {i : Fin d → ℤ} (hi : i ∈ interiorCubeIndices D h) (hh : 0 ≤ h)
    (hR : Real.sqrt d / 2 * h ≤ R_cell) :
    gridCube d h i ⊆ repCell D h R_cell i := by
  intro x hx
  exact ⟨hi hx, (dist_mem_gridCube_center_le hh hx).trans hR⟩

private lemma exists_frontier_on_segment {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen D) {x p : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) (hp : p ∉ D) :
    ∃ z ∈ frontier D, dist x z ≤ dist x p := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • x + t • p
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let A : Set ℝ := Icc (0 : ℝ) 1 ∩ γ ⁻¹' Dᶜ
  have hA_closed : IsClosed A := isClosed_Icc.inter (hopen.isClosed_compl.preimage hγ_cont)
  have h1A : (1 : ℝ) ∈ A := ⟨right_mem_Icc.mpr zero_le_one, by simpa [γ] using hp⟩
  have hA_bdd : BddBelow A := ⟨0, fun _ ht ↦ ht.1.1⟩
  let t₀ : ℝ := sInf A
  have ht₀_mem : t₀ ∈ A := hA_closed.csInf_mem ⟨1, h1A⟩ hA_bdd
  have ht₀_ne : t₀ ≠ 0 := fun h0 ↦ (h0 ▸ ht₀_mem.2) (by simpa [γ] using hx)
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 ht₀_ne.symm
  have ht₀_le : t₀ ≤ 1 := ht₀_mem.1.2
  refine ⟨γ t₀, ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, ?_⟩, ?_⟩
  · let δ : ℝ := min (t₀ / 2) (ε / (2 * (dist x p + 1)))
    have hδ_pos : 0 < δ := lt_min (half_pos ht₀_pos) (div_pos hε (by positivity))
    have hδ_lt : δ < t₀ := (min_le_left _ _).trans_lt (half_lt_self ht₀_pos)
    let t : ℝ := t₀ - δ
    have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have ht_not : t ∉ A := fun htA ↦ by linarith [csInf_le hA_bdd htA]
    have hγt_mem : γ t ∈ D := by by_contra hnot; exact ht_not ⟨ht_mem, hnot⟩
    have hdiff : γ t₀ - γ t = δ • (p - x) := by
      dsimp only [γ, t]; ext k
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hdist_lt : dist (γ t₀) (γ t) < ε := by
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hδ_pos.le, ← dist_eq_norm,
        dist_comm p x]
      have hδ_le : δ ≤ ε / (2 * (dist x p + 1)) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_right hδ_le (dist_nonneg (x := x) (y := p))
      have hfrac : ε / (2 * (dist x p + 1)) * dist x p < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [dist_nonneg (x := x) (y := p)]
      exact hmul.trans_lt hfrac
    exact ⟨γ t, hγt_mem, hdist_lt⟩
  · rw [hopen.interior_eq]; exact ht₀_mem.2
  · have hdiff : x - γ t₀ = t₀ • (x - p) := by
      dsimp only [γ]; ext k
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg ht₀_pos.le, ← dist_eq_norm]
    exact mul_le_of_le_one_left dist_nonneg ht₀_le

/-- **Interior Ball Lifting Lemma for `HasLipschitzBoundary`**: every point $x \in D$ admits a
nearby point $w \in D$ at distance at most $(M + 1) R$ such that $B(w, R) \subseteq D$, for every
$0 < R \le r_0 / (4 (M + 2))$. -/
theorem exists_ball_subset_of_hasLipschitzBoundary {d : ℕ} {r₀ M : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hL : HasLipschitzBoundary r₀ M D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) {R : ℝ} (hR₀ : 0 < R)
    (hR₁ : R ≤ r₀ / (4 * (M + 2))) :
    ∃ w ∈ D, dist x w ≤ (M + 1) * R ∧ ball w R ⊆ D := by
  by_cases hball : ball x R ⊆ D
  · exact ⟨x, hx, by rw [dist_self]; have hM := (hasLipschitzBoundary_iff.mp hL).2.2.1; positivity,
      hball⟩
  rcases hasLipschitzBoundary_iff.mp hL with ⟨hd, hr₀, hM, hopen, hcharts⟩
  obtain ⟨p, hp_ball, hp_not⟩ := Set.not_subset.mp hball
  obtain ⟨z, hz_fr, hxz_le⟩ := exists_frontier_on_segment hopen hx hp_not
  have hxz_dist : dist x z < R := hxz_le.trans_lt (by rwa [mem_ball, dist_comm] at hp_ball)
  obtain ⟨C, hC_cent, _, hC_lip, hC_match⟩ := hcharts z hz_fr
  rw [BoundaryGraphChart.matchesCylinder_iff] at hC_match
  let y : EuclideanSpace ℝ (Fin d) := C.toCoord x
  have hy_norm : ‖y‖ < R := by
    dsimp only [y]
    rw [C.toCoord_apply, C.rotation.norm_map, hC_cent, ← dist_eq_norm]
    exact hxz_dist
  have hR_lt_r0 : (M + 3) * R ≤ r₀ := by
    have hM3 : M + 3 ≤ 4 * (M + 2) := by linarith
    calc
      (M + 3) * R ≤ (4 * (M + 2)) * R := mul_le_mul_of_nonneg_right hM3 hR₀.le
      _ ≤ (4 * (M + 2)) * (r₀ / (4 * (M + 2))) :=
        mul_le_mul_of_nonneg_left hR₁ (by positivity)
      _ = r₀ := by field_simp
  have hx_ball_r0 : x ∈ ball C.center r₀ := by
    rw [mem_ball, hC_cent]
    have hle : R ≤ (M + 3) * R := le_mul_of_one_le_left hR₀.le (by linarith)
    exact hxz_dist.trans_le (hle.trans hR_lt_r0)
  have hy_cyl : y ∈ boundaryCylinder d r₀ M :=
    C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le hx_ball_r0
  have hy_graph : C.profile (tangentialCoord y) < verticalCoord y := by
    have hm : y ∈ C.toCoord '' D ∩ boundaryCylinder d r₀ M := ⟨⟨x, hx, rfl⟩, hy_cyl⟩
    rw [hC_match.1, mem_ofPred_eq] at hm
    exact hm.2
  let Δ : ℝ := (M + 1) * R
  let u : EuclideanSpace ℝ (Fin d) := y + @euclideanSplitJoin d 0 Δ
  let w : EuclideanSpace ℝ (Fin d) := C.fromCoord u
  have hΔ_nonneg : 0 ≤ Δ := by positivity
  have huy_norm : ‖u - y‖ = Δ := by
    have hsub : u - y = @euclideanSplitJoin d 0 Δ := by simp [u]
    rw [hsub, ← sq_eq_sq₀ (norm_nonneg _) hΔ_nonneg, norm_sq_euclideanSplitJoin hd]
    simp
  have hw_ball : ball w R ⊆ D := by
    intro q hq
    let v : EuclideanSpace ℝ (Fin d) := C.toCoord q
    have hvu_norm : ‖v - u‖ < R := by
      have hw_to : C.toCoord w = u := C.toCoord_fromCoord u
      have hvu_eq : v - u = C.rotation (q - w) := by
        dsimp only [v]
        rw [← hw_to, C.toCoord_apply, C.toCoord_apply, ← map_sub]
        congr 1; abel
      rw [hvu_eq, C.rotation.norm_map, ← dist_eq_norm]
      exact mem_ball.mp hq
    have hv_norm : ‖v‖ < (M + 3) * R := by
      have hsum : (v - u) + (u - y) + y = v := by abel
      have htri1 : ‖v‖ ≤ ‖(v - u) + (u - y)‖ + ‖y‖ := by
        calc
          ‖v‖ = ‖(v - u) + (u - y) + y‖ := by rw [hsum]
          _ ≤ ‖(v - u) + (u - y)‖ + ‖y‖ := norm_add_le ((v - u) + (u - y)) y
      have htri2 : ‖(v - u) + (u - y)‖ ≤ ‖v - u‖ + ‖u - y‖ := norm_add_le (v - u) (u - y)
      linarith [htri1, htri2, hvu_norm, huy_norm, hy_norm]
    have hq_ball_r0 : q ∈ ball C.center r₀ := by
      rw [mem_ball, dist_eq_norm, ← C.rotation.norm_map, ← C.toCoord_apply]
      exact hv_norm.trans_le hR_lt_r0
    have hv_cyl : v ∈ boundaryCylinder d r₀ M :=
      C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le hq_ball_r0
    have htan_u : tangentialCoord u = tangentialCoord y := by
      simp [u]
    have htan_dist : ‖tangentialCoord v - tangentialCoord y‖ < R := by
      rw [← htan_u, ← tangentialCoord_sub]
      exact (norm_tangentialCoord_le _).trans_lt hvu_norm
    have hprof_le : C.profile (tangentialCoord v) ≤ C.profile (tangentialCoord y) + M * R := by
      have h1 := hC_lip (tangentialCoord v) (tangentialCoord y)
      have h2 :=
        (le_abs_self (C.profile (tangentialCoord v) - C.profile (tangentialCoord y))).trans h1
      have h3 : M * ‖tangentialCoord v - tangentialCoord y‖ ≤ M * R :=
        mul_le_mul_of_nonneg_left htan_dist.le hM.le
      linarith
    have hvert_u : verticalCoord u = verticalCoord y + Δ := by
      simp [u, hd]
    have hvert_diff : |verticalCoord v - verticalCoord u| < R := by
      rw [← verticalCoord_sub hd]
      exact (abs_verticalCoord_le_norm _).trans_lt hvu_norm
    have hvert_lt : verticalCoord y + M * R < verticalCoord v := by
      have hlo := (abs_lt.mp hvert_diff).1
      dsimp only [Δ] at hvert_u
      linarith
    have hv_above : C.profile (tangentialCoord v) < verticalCoord v := by
      linarith
    have hm : v ∈ C.toCoord '' D ∩ boundaryCylinder d r₀ M := by
      rw [hC_match.1, mem_ofPred_eq]
      exact ⟨hv_cyl, hv_above⟩
    rw [mem_inter_iff, C.mem_image_toCoord] at hm
    simpa [v] using hm.1
  refine ⟨w, hw_ball (mem_ball_self hR₀), ?_, hw_ball⟩
  have hxw : x - w = C.rotation.symm (y - u) := by
    dsimp only [w, y]
    conv_lhs => rw [← C.fromCoord_toCoord x]
    rw [BoundaryGraphChart.fromCoord_apply, BoundaryGraphChart.fromCoord_apply,
      add_sub_add_left_eq_sub, ← map_sub]
  rw [dist_eq_norm, hxw, C.rotation.symm.norm_map, norm_sub_rev, huy_norm]

/-- Lipschitz covering constant $2(2M + 3)\sqrt{d} + 1$. -/
def lipCoverConst (M : ℝ) (d : ℕ) : ℝ :=
  2 * (2 * M + 3) * Real.sqrt d + 1

/-- Unfolding of `lipCoverConst`. -/
theorem lipCoverConst_def (M : ℝ) (d : ℕ) :
    lipCoverConst M d = 2 * (2 * M + 3) * Real.sqrt d + 1 := by rfl

/-- Positivity of `lipCoverConst M d` for $M \ge 0$. -/
theorem lipCoverConst_pos {M : ℝ} (hM : 0 ≤ M) (d : ℕ) : 0 < lipCoverConst M d := by
  rw [lipCoverConst_def]; positivity

/-- Strict bound $2(2M + 3)\sqrt{d} < \mathrm{lipCoverConst}(M, d)$. -/
theorem two_mul_mul_sqrt_lt_lipCoverConst (M : ℝ) (d : ℕ) :
    2 * (2 * M + 3) * Real.sqrt d < lipCoverConst M d := by
  rw [lipCoverConst_def]; linarith

/-- Maximum allowable grid width $r_0 / (8(M + 2)(\sqrt{d} + 1))$ for the repaired Lipschitz cube
cover. -/
def lipCoverMaxWidth (r₀ M : ℝ) (d : ℕ) : ℝ :=
  r₀ / (8 * (M + 2) * (Real.sqrt d + 1))

/-- Unfolding of `lipCoverMaxWidth`. -/
theorem lipCoverMaxWidth_def (r₀ M : ℝ) (d : ℕ) :
    lipCoverMaxWidth r₀ M d = r₀ / (8 * (M + 2) * (Real.sqrt d + 1)) := by rfl

/-- Positivity of `lipCoverMaxWidth r₀ M d` for $r_0 > 0$ and $M \ge 0$. -/
theorem lipCoverMaxWidth_pos {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M) (d : ℕ) :
    0 < lipCoverMaxWidth r₀ M d := by
  rw [lipCoverMaxWidth_def]; positivity

/-- Radius $(2M + 3)\sqrt{d}\,h$ of each repaired covering cell `repCell`. -/
def lipCellRadius (M : ℝ) (d : ℕ) (h : ℝ) : ℝ :=
  (2 * M + 3) * Real.sqrt d * h

/-- Unfolding of `lipCellRadius`. -/
theorem lipCellRadius_def (M : ℝ) (d : ℕ) (h : ℝ) :
    lipCellRadius M d h = (2 * M + 3) * Real.sqrt d * h := by rfl

/-- Nonnegativity of `lipCellRadius M d h` for $M \ge 0$ and $h \ge 0$. -/
theorem lipCellRadius_nonneg {M : ℝ} (hM : 0 ≤ M) (d : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ lipCellRadius M d h := by
  rw [lipCellRadius_def]; positivity

/-- Overlap graph on a finite set $S$ of grid cube indices, joining distinct indices $i \ne j$
whose repaired cells `repCell D h R_cell i` and `repCell D h R_cell j` intersect. -/
def cellOverlapGraph {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (h R_cell : ℝ)
    (S : Finset (Fin d → ℤ)) : _root_.SimpleGraph S where
  Adj i j := i ≠ j ∧ (repCell D h R_cell i.1 ∩ repCell D h R_cell j.1).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Set.inter_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Unfolding of `cellOverlapGraph`. -/
theorem cellOverlapGraph_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (h R_cell : ℝ)
    (S : Finset (Fin d → ℤ)) :
    (cellOverlapGraph D h R_cell S).Adj =
      fun i j ↦ i ≠ j ∧ (repCell D h R_cell i.1 ∩ repCell D h R_cell j.1).Nonempty := by rfl

/-- Adjacency characterization for `cellOverlapGraph`. -/
@[simp, grind =] theorem cellOverlapGraph_adj {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {h R_cell : ℝ} {S : Finset (Fin d → ℤ)} {i j : S} :
    (cellOverlapGraph D h R_cell S).Adj i j ↔
      i ≠ j ∧ (repCell D h R_cell i.1 ∩ repCell D h R_cell j.1).Nonempty := by rfl

/-- Any hitting set $P$ meeting every repaired cell in a cover of diameter $< r$ yields an open
$r$-ball cover of $D$. -/
theorem subset_iUnion_ball_of_repCell_cover {d : ℕ} {D P : Set (EuclideanSpace ℝ (Fin d))}
    {h R_cell r : ℝ} {S : Finset (Fin d → ℤ)}
    (hcov : D ⊆ ⋃ i ∈ S, repCell D h R_cell i)
    (hdiam : ∀ i ∈ S, ∀ x ∈ repCell D h R_cell i, ∀ y ∈ repCell D h R_cell i, dist x y < r)
    (hP : ∀ i ∈ S, (P ∩ repCell D h R_cell i).Nonempty) :
    D ⊆ ⋃ x ∈ P, ball x r := by
  intro y hyD
  rcases mem_iUnion₂.mp (hcov hyD) with ⟨i, hiS, hyi⟩
  rcases hP i hiS with ⟨x, hxP, hxi⟩
  exact mem_iUnion₂.mpr ⟨x, hxP, mem_ball.mpr (hdiam i hiS y hyi x hxi)⟩

private lemma cellOverlapGraph_connected_of_cover {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {h R_cell : ℝ} {S : Finset (Fin d → ℤ)}
    (hconn : IsConnected D) (hh_pos : 0 < h) (hS_ne : S.Nonempty)
    (hcov : D ⊆ ⋃ i ∈ S, repCell D h R_cell i)
    (hsub : ∀ i ∈ S, gridCube d h i ⊆ repCell D h R_cell i) :
    (cellOverlapGraph D h R_cell S).Connected := by
  classical
  rw [_root_.SimpleGraph.connected_iff_exists_forall_reachable]
  rcases hS_ne with ⟨i₀, hi₀⟩
  refine ⟨⟨i₀, hi₀⟩, fun j ↦ ?_⟩
  let T : Finset (Fin d → ℤ) :=
    S.filter fun k ↦ ∃ hk : k ∈ S, (cellOverlapGraph D h R_cell S).Reachable ⟨i₀, hi₀⟩ ⟨k, hk⟩
  have hi₀_T : i₀ ∈ T := Finset.mem_filter.mpr ⟨hi₀, hi₀, _root_.SimpleGraph.Reachable.rfl⟩
  let U' : Set (EuclideanSpace ℝ (Fin d)) := ⋃ i ∈ T, closedBall (gridCubeCenter d h i) R_cell
  let V' : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋃ i ∈ S \ T, closedBall (gridCubeCenter d h i) R_cell
  have hU'_cl : IsClosed U' := isClosed_biUnion_finset fun _ _ ↦ isClosed_closedBall
  have hV'_cl : IsClosed V' := isClosed_biUnion_finset fun _ _ ↦ isClosed_closedBall
  have hD_sub_UV : D ⊆ U' ∪ V' := fun x hxD ↦ by
    rcases mem_iUnion₂.mp (hcov hxD) with ⟨i, hiS, _, hxi⟩
    by_cases hiT : i ∈ T
    · exact Or.inl (mem_iUnion₂.mpr ⟨i, hiT, hxi⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_sdiff.mpr ⟨hiS, hiT⟩, hxi⟩)
  have hD_disj : D ∩ (U' ∩ V') = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro x ⟨hxD, hxU, hxV⟩
    rcases mem_iUnion₂.mp hxU with ⟨i, hiT, hxi⟩
    rcases mem_iUnion₂.mp hxV with ⟨k, hkST, hxk⟩
    rcases Finset.mem_filter.mp hiT with ⟨_, hiS', hreach⟩
    rcases Finset.mem_sdiff.mp hkST with ⟨hkS, hk_not_T⟩
    have hik : i ≠ k := fun heq ↦ hk_not_T (heq ▸ hiT)
    have hadj : (cellOverlapGraph D h R_cell S).Adj ⟨i, hiS'⟩ ⟨k, hkS⟩ := by
      rw [cellOverlapGraph_adj]
      exact ⟨fun heq ↦ hik (congrArg Subtype.val heq), ⟨x, ⟨hxD, hxi⟩, ⟨hxD, hxk⟩⟩⟩
    exact hk_not_T (Finset.mem_filter.mpr ⟨hkS, hkS, hreach.trans hadj.reachable⟩)
  rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hconn.isPreconnected)
      U' V' hU'_cl hV'_cl hD_sub_UV hD_disj with hDU | hDV
  · have hj_not_sdiff : j.1 ∉ S \ T := fun hj_sdiff ↦ by
      obtain ⟨x, hxj_cube⟩ := gridCube_nonempty hh_pos j.1
      have hxj_cell : x ∈ repCell D h R_cell j.1 := hsub j.1 j.2 hxj_cube
      exact absurd (show x ∈ D ∩ (U' ∩ V') from ⟨(mem_repCell.mp hxj_cell).1,
        hDU (mem_repCell.mp hxj_cell).1,
        mem_iUnion₂.mpr ⟨j.1, hj_sdiff, (mem_repCell.mp hxj_cell).2⟩⟩)
        (hD_disj ▸ notMem_empty x)
    have hj_T : j.1 ∈ T := by
      by_contra hj_not_T; exact hj_not_sdiff (Finset.mem_sdiff.mpr ⟨j.2, hj_not_T⟩)
    exact (Finset.mem_filter.mp hj_T).2.2
  · exfalso
    obtain ⟨x₀, hx₀_cube⟩ := gridCube_nonempty hh_pos i₀
    have hx₀_cell : x₀ ∈ repCell D h R_cell i₀ := hsub i₀ hi₀ hx₀_cube
    exact absurd (show x₀ ∈ D ∩ (U' ∩ V') from ⟨(mem_repCell.mp hx₀_cell).1,
      mem_iUnion₂.mpr ⟨i₀, hi₀_T, (mem_repCell.mp hx₀_cell).2⟩,
      hDV (mem_repCell.mp hx₀_cell).1⟩)
      (hD_disj ▸ notMem_empty x₀)

/-- **Repaired Lipschitz Cube Cover Theorem** (fixed-parameter version): for a connected bounded
domain $D \subseteq \mathbb{R}^d$ ($d > 0$) with `HasLipschitzBoundary r₀ M D`, every threshold
radius $r > 0$ with $h = r / \mathrm{lipCoverConst}(M, d) \le \mathrm{lipCoverMaxWidth}(r_0, M, d)$
yields a nonempty finite cover $\{Q_i\}_{i \in S}$ by `repCell D h R_cell i` with interior cube
containment, exact coverage of $D$, cell diameter $< r$, connected `cellOverlapGraph`, adjacent
cell diameter $< 2r$, and hitting-set ball coverage. -/
theorem exists_repCell_cover_of_hasLipschitzBoundary {d : ℕ} (hd : 0 < d)
    {r₀ M : ℝ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hDbdd : Bornology.IsBounded D) (hconn : IsConnected D) (hL : HasLipschitzBoundary r₀ M D)
    {r : ℝ} (hr : 0 < r) (hh_max : r / lipCoverConst M d ≤ lipCoverMaxWidth r₀ M d) :
    let h := r / lipCoverConst M d
    let R_cell := lipCellRadius M d h
    let S := interiorCubeFinset D h
    S.Nonempty ∧
    (∀ i ∈ S, gridCube d h i ⊆ repCell D h R_cell i ∧
      repCell D h R_cell i ⊆ D ∧ MeasurableSet (repCell D h R_cell i)) ∧
    (⋃ i ∈ S, repCell D h R_cell i) = D ∧
    (∀ i ∈ S, ∀ x ∈ repCell D h R_cell i, ∀ y ∈ repCell D h R_cell i, dist x y < r) ∧
    (cellOverlapGraph D h R_cell S).Connected ∧
    (∀ i ∈ S, ∀ j ∈ S, (repCell D h R_cell i ∩ repCell D h R_cell j).Nonempty →
      ∀ x ∈ repCell D h R_cell i, ∀ y ∈ repCell D h R_cell j, dist x y < 2 * r) ∧
    (∀ P : Set (EuclideanSpace ℝ (Fin d)),
      (∀ i ∈ S, (P ∩ repCell D h R_cell i).Nonempty) → D ⊆ ⋃ x ∈ P, ball x r) := by
  intro h R_cell S
  rcases hasLipschitzBoundary_iff.mp hL with ⟨_, hr₀, hM, hopen, _⟩
  have hC_pos : 0 < lipCoverConst M d := lipCoverConst_pos hM.le d
  have hh_pos : 0 < h := div_pos hr hC_pos
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  let R' : ℝ := 2 * Real.sqrt d * h
  have hR'_pos : 0 < R' := by positivity
  have hR'_le : R' ≤ r₀ / (4 * (M + 2)) := by
    have hstep1 : R' ≤ 2 * Real.sqrt d * lipCoverMaxWidth r₀ M d :=
      mul_le_mul_of_nonneg_left hh_max (by positivity)
    have hstep2 : 2 * Real.sqrt d * lipCoverMaxWidth r₀ M d ≤ r₀ / (4 * (M + 2)) := by
      rw [lipCoverMaxWidth_def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        2 * Real.sqrt d * r₀ * (4 * (M + 2))
          ≤ 2 * (Real.sqrt d + 1) * r₀ * (4 * (M + 2)) := by
            have hle : Real.sqrt d ≤ Real.sqrt d + 1 := by linarith
            nlinarith [hr₀.le, hM.le]
        _ = r₀ * (8 * (M + 2) * (Real.sqrt d + 1)) := by ring
    exact hstep1.trans hstep2
  have hcov : (⋃ i ∈ S, repCell D h R_cell i) = D := by
    refine Subset.antisymm (iUnion₂_subset fun i _ ↦ repCell_subset_domain D h R_cell i) ?_
    intro x hxD
    obtain ⟨w, _, hxw, hw_ball⟩ :=
      exists_ball_subset_of_hasLipschitzBoundary hL hxD hR'_pos hR'_le
    have hw_univ : w ∈ ⋃ i : Fin d → ℤ, gridCube d h i := by rw [iUnion_gridCube hh_pos]; trivial
    rcases mem_iUnion.mp hw_univ with ⟨i, hwi⟩
    have hcube_sub : gridCube d h i ⊆ D := by
      have h1 : gridCube d h i ⊆ closedBall w (Real.sqrt d * h) :=
        gridCube_subset_closedBall_of_mem hh_pos.le hwi
      have h2 : closedBall w (Real.sqrt d * h) ⊆ ball w R' :=
        closedBall_subset_ball (by dsimp [R']; linarith [mul_pos hsqrt_pos hh_pos])
      exact h1.trans (h2.trans hw_ball)
    have hiS : i ∈ S := (mem_interiorCubeFinset hDbdd hh_pos).mpr hcube_sub
    have hxc : dist x (gridCubeCenter d h i) ≤ R_cell := by
      calc
        dist x (gridCubeCenter d h i) ≤ dist x w + dist w (gridCubeCenter d h i) :=
          dist_triangle _ _ _
        _ ≤ (M + 1) * R' + Real.sqrt d / 2 * h :=
          add_le_add hxw (dist_mem_gridCube_center_le hh_pos.le hwi)
        _ = (2 * M + 5 / 2) * Real.sqrt d * h := by dsimp [R']; ring
        _ ≤ (2 * M + 3) * Real.sqrt d * h := by nlinarith [mul_pos hsqrt_pos hh_pos]
        _ = R_cell := (lipCellRadius_def M d h).symm
    exact mem_iUnion₂.mpr ⟨i, hiS, hxD, hxc⟩
  have hS_ne : S.Nonempty := by
    rcases hconn.nonempty with ⟨x, hxD⟩
    rw [← hcov] at hxD
    rcases mem_iUnion₂.mp hxD with ⟨i, hiS, _⟩
    exact ⟨i, hiS⟩
  have hcell_props : ∀ i ∈ S, gridCube d h i ⊆ repCell D h R_cell i ∧
      repCell D h R_cell i ⊆ D ∧ MeasurableSet (repCell D h R_cell i) := fun i hiS ↦ by
    have hi_idx : i ∈ interiorCubeIndices D h := (mem_interiorCubeFinset hDbdd hh_pos).mp hiS
    have hR_ge : Real.sqrt d / 2 * h ≤ R_cell := by
      dsimp only [R_cell]
      rw [lipCellRadius_def]
      have hhalf : (1 / 2 : ℝ) ≤ 2 * M + 3 := by linarith
      nlinarith [mul_nonneg hsqrt_pos.le hh_pos.le]
    exact ⟨gridCube_subset_repCell hi_idx hh_pos.le hR_ge, repCell_subset_domain D h R_cell i,
      measurableSet_repCell hopen.measurableSet h R_cell i⟩
  have hdiam : ∀ i ∈ S, ∀ x ∈ repCell D h R_cell i, ∀ y ∈ repCell D h R_cell i,
      dist x y < r := fun i _ x hx y hy ↦ by
    rcases mem_repCell.mp hx with ⟨_, hxc⟩
    rcases mem_repCell.mp hy with ⟨_, hyc⟩
    calc
      dist x y ≤ dist x (gridCubeCenter d h i) + dist (gridCubeCenter d h i) y :=
        dist_triangle _ _ _
      _ = dist x (gridCubeCenter d h i) + dist y (gridCubeCenter d h i) := by rw [dist_comm y]
      _ ≤ R_cell + R_cell := add_le_add hxc hyc
      _ = 2 * (2 * M + 3) * Real.sqrt d * h := by dsimp [R_cell]; rw [lipCellRadius_def]; ring
      _ < lipCoverConst M d * h :=
        mul_lt_mul_of_pos_right (two_mul_mul_sqrt_lt_lipCoverConst M d) hh_pos
      _ = r := mul_div_cancel₀ r hC_pos.ne'
  have hG_conn : (cellOverlapGraph D h R_cell S).Connected :=
    cellOverlapGraph_connected_of_cover hconn hh_pos hS_ne hcov.symm.subset
      fun i hiS ↦ (hcell_props i hiS).1
  have hadj_diam : ∀ i ∈ S, ∀ j ∈ S, (repCell D h R_cell i ∩ repCell D h R_cell j).Nonempty →
      ∀ x ∈ repCell D h R_cell i, ∀ y ∈ repCell D h R_cell j, dist x y < 2 * r := by
    intro i hiS j hjS ⟨z, hzi, hzj⟩ x hx y hy
    calc
      dist x y ≤ dist x z + dist z y := dist_triangle _ _ _
      _ < r + r := add_lt_add (hdiam i hiS x hx z hzi) (hdiam j hjS z hzj y hy)
      _ = 2 * r := by ring
  have hball_cov : ∀ P : Set (EuclideanSpace ℝ (Fin d)),
      (∀ i ∈ S, (P ∩ repCell D h R_cell i).Nonempty) → D ⊆ ⋃ x ∈ P, ball x r :=
    fun P hP ↦ subset_iUnion_ball_of_repCell_cover hcov.symm.subset hdiam hP
  exact ⟨hS_ne, hcell_props, hcov, hdiam, hG_conn, hadj_diam, hball_cov⟩

/-- **Repaired Lipschitz Cube Cover Theorem** (domain-level existential version): any connected
`IsBoundedLipschitzDomain` $D \subseteq \mathbb{R}^d$ ($d > 0$) admits fixed parameters $r_0, M > 0$
such that the repaired cover conclusions hold for all sufficiently small threshold radii $r > 0$. -/
theorem exists_repCell_cover_of_isBoundedLipschitzDomain {d : ℕ} (hd : 0 < d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsBoundedLipschitzDomain D)
    (hconn : IsConnected D) :
    ∃ r₀ M : ℝ, 0 < r₀ ∧ 0 < M ∧ HasLipschitzBoundary r₀ M D ∧
      ∀ {r : ℝ}, 0 < r → r / lipCoverConst M d ≤ lipCoverMaxWidth r₀ M d →
        let h := r / lipCoverConst M d
        let R_cell := lipCellRadius M d h
        let S := interiorCubeFinset D h
        S.Nonempty ∧
        (∀ i ∈ S, gridCube d h i ⊆ repCell D h R_cell i ∧
          repCell D h R_cell i ⊆ D ∧ MeasurableSet (repCell D h R_cell i)) ∧
        (⋃ i ∈ S, repCell D h R_cell i) = D ∧
        (∀ i ∈ S, ∀ x ∈ repCell D h R_cell i, ∀ y ∈ repCell D h R_cell i, dist x y < r) ∧
        (cellOverlapGraph D h R_cell S).Connected ∧
        (∀ i ∈ S, ∀ j ∈ S, (repCell D h R_cell i ∩ repCell D h R_cell j).Nonempty →
          ∀ x ∈ repCell D h R_cell i, ∀ y ∈ repCell D h R_cell j, dist x y < 2 * r) ∧
        (∀ P : Set (EuclideanSpace ℝ (Fin d)),
          (∀ i ∈ S, (P ∩ repCell D h R_cell i).Nonempty) → D ⊆ ⋃ x ∈ P, ball x r) := by
  rcases isBoundedLipschitzDomain_iff.mp hD with ⟨hbdd, r₀, M, hL⟩
  rcases hasLipschitzBoundary_iff.mp hL with ⟨_, hr₀, hM, _, _⟩
  exact ⟨r₀, M, hr₀, hM, hL, fun hr hh_max ↦
    exists_repCell_cover_of_hasLipschitzBoundary hd hbdd hconn hL hr hh_max⟩

end RepairedCover

end MeasureTheory

namespace SimpleGraph

open MeasureTheory Metric Set

/-- **Alternating-Path Bipartite Connectivity Lemma**: given two point sets $A, B \subseteq D$
meeting every repaired cell of a connected cell cover of diameter $< r$, any bipartite graph on
$A \oplus B$ joining every pair $(a, b)$ at distance $< 2r$ is connected. -/
theorem connected_bipartite_of_cell_cover {d : ℕ} {D A B : Set (EuclideanSpace ℝ (Fin d))}
    {h R_cell r : ℝ} {S : Finset (Fin d → ℤ)} (G : _root_.SimpleGraph (A ⊕ B))
    (hS : S.Nonempty) (hcov : D ⊆ ⋃ i ∈ S, repCell D h R_cell i)
    (hdiam : ∀ i ∈ S, ∀ x ∈ repCell D h R_cell i, ∀ y ∈ repCell D h R_cell i, dist x y < r)
    (hconn_cell : (cellOverlapGraph D h R_cell S).Connected)
    (hA_sub : A ⊆ D) (hB_sub : B ⊆ D)
    (hG : ∀ (a : A) (b : B), dist a.1 b.1 < 2 * r → G.Adj (Sum.inl a) (Sum.inr b))
    (hAB : ∀ i ∈ S, (A ∩ repCell D h R_cell i).Nonempty ∧ (B ∩ repCell D h R_cell i).Nonempty) :
    G.Connected := by
  classical
  rw [_root_.SimpleGraph.connected_iff_exists_forall_reachable]
  have ha_ex : ∀ i : S, ∃ a : A, a.1 ∈ repCell D h R_cell i.1 := fun i ↦ by
    rcases (hAB i.1 i.2).1 with ⟨x, hxA, hxi⟩
    exact ⟨⟨x, hxA⟩, hxi⟩
  have hb_ex : ∀ i : S, ∃ b : B, b.1 ∈ repCell D h R_cell i.1 := fun i ↦ by
    rcases (hAB i.1 i.2).2 with ⟨y, hyB, hyi⟩
    exact ⟨⟨y, hyB⟩, hyi⟩
  let aRep : S → A := fun i ↦ Classical.choose (ha_ex i)
  let bRep : S → B := fun i ↦ Classical.choose (hb_ex i)
  have haRep_mem : ∀ i : S, (aRep i).1 ∈ repCell D h R_cell i.1 :=
    fun i ↦ Classical.choose_spec (ha_ex i)
  have hbRep_mem : ∀ i : S, (bRep i).1 ∈ repCell D h R_cell i.1 :=
    fun i ↦ Classical.choose_spec (hb_ex i)
  rcases hS with ⟨i₀, hi₀⟩
  let i₀S : S := ⟨i₀, hi₀⟩
  have hr_pos : 0 < r := by
    have h0 := hdiam i₀ hi₀ (aRep i₀S).1 (haRep_mem i₀S) (aRep i₀S).1 (haRep_mem i₀S)
    rwa [dist_self] at h0
  have hadj_same : ∀ i : S, G.Adj (Sum.inl (aRep i)) (Sum.inr (bRep i)) := fun i ↦
    hG (aRep i) (bRep i)
      ((hdiam i.1 i.2 (aRep i).1 (haRep_mem i) (bRep i).1 (hbRep_mem i)).trans (by linarith))
  have hreach_adj : ∀ {i j : S},
      (cellOverlapGraph D h R_cell S).Adj i j →
      G.Reachable (Sum.inl (aRep i)) (Sum.inl (aRep j)) := by
    intro i j hij
    rw [cellOverlapGraph_adj] at hij
    rcases hij.2 with ⟨z, hzi, hzj⟩
    have hdist : dist (aRep i).1 (bRep j).1 < 2 * r := by
      calc
        dist (aRep i).1 (bRep j).1 ≤ dist (aRep i).1 z + dist z (bRep j).1 :=
          dist_triangle _ _ _
        _ < r + r := add_lt_add
          (hdiam i.1 i.2 (aRep i).1 (haRep_mem i) z hzi)
          (hdiam j.1 j.2 z hzj (bRep j).1 (hbRep_mem j))
        _ = 2 * r := by ring
    exact (hG (aRep i) (bRep j) hdist).reachable.trans (hadj_same j).symm.reachable
  have hreach_cell : ∀ i j : S, G.Reachable (Sum.inl (aRep i)) (Sum.inl (aRep j)) := by
    intro i j
    obtain ⟨w⟩ := hconn_cell i j
    induction w with
    | nil => exact _root_.SimpleGraph.Reachable.rfl
    | cons hadj _ ih => exact (hreach_adj hadj).trans ih
  refine ⟨Sum.inl (aRep i₀S), fun u ↦ ?_⟩
  rcases u with a | b
  · have ha_cov : a.1 ∈ ⋃ i ∈ S, repCell D h R_cell i := hcov (hA_sub a.2)
    rcases mem_iUnion₂.mp ha_cov with ⟨i, hiS, hai⟩
    let iS : S := ⟨i, hiS⟩
    have hadj_ab : G.Adj (Sum.inl a) (Sum.inr (bRep iS)) :=
      hG a (bRep iS) ((hdiam i hiS a.1 hai (bRep iS).1 (hbRep_mem iS)).trans (by linarith))
    have hreach_ai : G.Reachable (Sum.inl (aRep iS)) (Sum.inl a) :=
      (hadj_same iS).reachable.trans hadj_ab.symm.reachable
    exact (hreach_cell i₀S iS).trans hreach_ai
  · have hb_cov : b.1 ∈ ⋃ i ∈ S, repCell D h R_cell i := hcov (hB_sub b.2)
    rcases mem_iUnion₂.mp hb_cov with ⟨i, hiS, hbi⟩
    let iS : S := ⟨i, hiS⟩
    have hadj_ab : G.Adj (Sum.inl (aRep iS)) (Sum.inr b) :=
      hG (aRep iS) b ((hdiam i hiS (aRep iS).1 (haRep_mem iS) b.1 hbi).trans (by linarith))
    exact (hreach_cell i₀S iS).trans hadj_ab.reachable

end SimpleGraph

namespace MeasureTheory

section BallWitness

private lemma ball_hemisphere_lip {d : ℕ} {R : ℝ} (hR : 0 < R)
    (a b : EuclideanSpace ℝ (Fin (d - 1))) :
    |(R - Real.sqrt (R ^ 2 - (min ‖a‖ (R / 2)) ^ 2)) -
      (R - Real.sqrt (R ^ 2 - (min ‖b‖ (R / 2)) ^ 2))| ≤ 1 * ‖a - b‖ := by
  let ta : ℝ := min ‖a‖ (R / 2)
  let tb : ℝ := min ‖b‖ (R / 2)
  have hta_nn : 0 ≤ ta := le_min (norm_nonneg a) (by positivity)
  have htb_nn : 0 ≤ tb := le_min (norm_nonneg b) (by positivity)
  have hta_le : ta ≤ R / 2 := min_le_right _ _
  have htb_le : tb ≤ R / 2 := min_le_right _ _
  let A : ℝ := R ^ 2 - ta ^ 2
  let B : ℝ := R ^ 2 - tb ^ 2
  have hA_lo : (R / 2) ^ 2 ≤ A := by
    have hsq : ta ^ 2 ≤ (R / 2) ^ 2 := (sq_le_sq₀ hta_nn (by positivity)).mpr hta_le
    dsimp only [A]; nlinarith [sq_pos_of_pos hR]
  have hB_lo : (R / 2) ^ 2 ≤ B := by
    have hsq : tb ^ 2 ≤ (R / 2) ^ 2 := (sq_le_sq₀ htb_nn (by positivity)).mpr htb_le
    dsimp only [B]; nlinarith [sq_pos_of_pos hR]
  have hsA_ge : R / 2 ≤ Real.sqrt A := Real.le_sqrt_of_sq_le hA_lo
  have hsB_ge : R / 2 ≤ Real.sqrt B := Real.le_sqrt_of_sq_le hB_lo
  have hs_sum_ge : R ≤ Real.sqrt A + Real.sqrt B := by linarith
  have hs_sum_pos : 0 < Real.sqrt A + Real.sqrt B := lt_of_lt_of_le hR hs_sum_ge
  have hdiff_id :
      (Real.sqrt B - Real.sqrt A) * (Real.sqrt A + Real.sqrt B) = ta ^ 2 - tb ^ 2 := by
    have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt (le_trans (sq_nonneg _) hA_lo)
    have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt (le_trans (sq_nonneg _) hB_lo)
    dsimp only [A, B]; nlinarith
  have hmul_abs :
      |(R - Real.sqrt A) - (R - Real.sqrt B)| * (Real.sqrt A + Real.sqrt B) ≤ R * ‖a - b‖ := by
    rw [show (R - Real.sqrt A) - (R - Real.sqrt B) = Real.sqrt B - Real.sqrt A by ring,
      ← abs_of_pos hs_sum_pos, ← abs_mul, hdiff_id,
      show ta ^ 2 - tb ^ 2 = (ta - tb) * (ta + tb) by ring, abs_mul]
    have hlip_min : |ta - tb| ≤ ‖a - b‖ := by
      have hm : |min ‖a‖ (R / 2) - min ‖b‖ (R / 2)| ≤ |‖a‖ - ‖b‖| := by
        rcases le_total ‖a‖ (R / 2) with ha | ha <;>
          rcases le_total ‖b‖ (R / 2) with hb | hb
        · rw [min_eq_left ha, min_eq_left hb]
        · rw [min_eq_left ha, min_eq_right hb, abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith)]
          linarith
        · rw [min_eq_right ha, min_eq_left hb, abs_of_nonneg (by linarith),
            abs_of_nonneg (by linarith)]
          linarith
        · rw [min_eq_right ha, min_eq_right hb, sub_self, abs_zero]
          exact abs_nonneg _
      exact hm.trans (abs_norm_sub_norm_le a b)
    have hsum_bd : |ta + tb| ≤ R := by
      rw [abs_of_nonneg (add_nonneg hta_nn htb_nn)]; linarith
    calc
      |ta - tb| * |ta + tb| ≤ ‖a - b‖ * R :=
        mul_le_mul hlip_min hsum_bd (abs_nonneg _) (norm_nonneg _)
      _ = R * ‖a - b‖ := mul_comm _ _
  have hmul_le : |(R - Real.sqrt A) - (R - Real.sqrt B)| * (Real.sqrt A + Real.sqrt B) ≤
      ‖a - b‖ * (Real.sqrt A + Real.sqrt B) :=
    hmul_abs.trans ((mul_le_mul_of_nonneg_right hs_sum_ge (norm_nonneg _)).trans_eq (mul_comm _ _))
  simpa [one_mul, A, B, ta, tb] using (mul_le_mul_iff_left₀ hs_sum_pos).mp hmul_le

/-- Every open Euclidean ball $B(x_0, R) \subset \mathbb{R}^d$ ($d > 0$, $R > 0$) has uniformly
Lipschitz boundary with parameters $r_0 = R / 16$ and $M = 1$. -/
theorem hasLipschitzBoundary_ball {d : ℕ} (hd : 0 < d) (x₀ : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) :
    HasLipschitzBoundary (R / 16) 1 (ball x₀ R) := by
  let r₀ : ℝ := R / 16
  let M : ℝ := 1
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
  have hM_pos : 0 < M := zero_lt_one
  have hr₀_half : r₀ ≤ R / 2 := by dsimp [r₀]; linarith
  have hcyl_vert : (2 * M + 2) * r₀ = R / 4 := by dsimp [r₀, M]; ring
  let ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ :=
    fun y' ↦ R - Real.sqrt (R ^ 2 - (min ‖y'‖ (R / 2)) ^ 2)
  have hψ0 : ψ 0 = 0 := by
    dsimp only [ψ]
    rw [norm_zero, min_eq_left (by positivity), zero_pow (by norm_num), sub_zero,
      Real.sqrt_sq hR.le, sub_self]
  have hψ_cap : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), ‖y'‖ < R / 2 →
      ψ y' = R - Real.sqrt (R ^ 2 - ‖y'‖ ^ 2) := fun y' hy' ↦ by
    dsimp only [ψ]
    rw [min_eq_left hy'.le]
  have hψ_lip : ∀ a b : EuclideanSpace ℝ (Fin (d - 1)), |ψ a - ψ b| ≤ M * ‖a - b‖ :=
    ball_hemisphere_lip hR
  let e : EuclideanSpace ℝ (Fin d) := @euclideanSplitJoin d 0 (-1)
  have he_norm : ‖e‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg e) zero_le_one, norm_sq_euclideanSplitJoin hd]
    simp
  refine hasLipschitzBoundary_iff.mpr ⟨hd, hr₀_pos, hM_pos, isOpen_ball, fun z hz ↦ ?_⟩
  rw [frontier_ball x₀ hR.ne', mem_sphere, dist_eq_norm] at hz
  let u : EuclideanSpace ℝ (Fin d) := R⁻¹ • (z - x₀)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hz, inv_mul_cancel₀ hR.ne']
  let Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (ℝ ∙ (u - e))ᗮ.reflection
  have hQz : Q (z - x₀) = R • e := by
    have hzu : z - x₀ = R • u := by simp [u, smul_smul, mul_inv_cancel₀ hR.ne']
    rw [hzu, map_smul, Submodule.reflection_sub (hu_norm.trans he_norm.symm)]
  let C : BoundaryGraphChart d := { center := z, rotation := Q, profile := ψ }
  refine ⟨C, rfl, hψ0, hψ_lip, ?_⟩
  have hfrom_sq : ∀ y : EuclideanSpace ℝ (Fin d),
      dist (C.fromCoord y) x₀ ^ 2 = ‖tangentialCoord y‖ ^ 2 + (R - verticalCoord y) ^ 2 := by
    intro y
    have hsub : C.fromCoord y - x₀ = Q.symm (y + R • e) := by
      simp only [BoundaryGraphChart.fromCoord_apply, C, map_add, Q.symm_apply_eq.mpr hQz.symm]
      abel
    have hsplit : y + R • e = @euclideanSplitJoin d (tangentialCoord y) (verticalCoord y - R) := by
      have hRe_t : tangentialCoord (R • e) = 0 := by
        ext i
        rw [tangentialCoord_apply, PiLp.smul_apply, smul_eq_mul, euclideanSplitJoin_apply]
        split_ifs with hlt
        · simp
        · exact absurd i.isLt hlt
      have hRe_v : verticalCoord (R • e) = -R := by
        rw [verticalCoord_apply_of_pos hd, PiLp.smul_apply, smul_eq_mul, euclideanSplitJoin_apply]
        split_ifs with hlt
        · exact absurd hlt (lt_irrefl _)
        · ring
      rw [← euclideanSplitJoin_tangentialCoord_verticalCoord (y + R • e), tangentialCoord_add,
        verticalCoord_add, hRe_t, hRe_v, add_zero, sub_eq_add_neg]
    rw [dist_eq_norm, hsub, Q.symm.norm_map, hsplit, norm_sq_euclideanSplitJoin hd]
    ring
  have hcyl_iff : ∀ y ∈ boundaryCylinder d r₀ M,
      (dist (C.fromCoord y) x₀ < R ↔ ψ (tangentialCoord y) < verticalCoord y) ∧
      (dist (C.fromCoord y) x₀ = R ↔ verticalCoord y = ψ (tangentialCoord y)) := by
    intro y hy
    rcases mem_boundaryCylinder.mp hy with ⟨hty, hvy⟩
    have hty_half : ‖tangentialCoord y‖ < R / 2 := hty.trans_le hr₀_half
    have hvy_qtr : |verticalCoord y| < R / 4 := by rwa [hcyl_vert] at hvy
    have hvR_pos : 0 < R - verticalCoord y := by rw [abs_lt] at hvy_qtr; linarith
    have hrad_y : 0 < R ^ 2 - ‖tangentialCoord y‖ ^ 2 := by
      have hlt_sq : ‖tangentialCoord y‖ ^ 2 < (R / 2) ^ 2 :=
        (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr hty_half
      have hqtr : (R / 2) ^ 2 < R ^ 2 := by
        have h14 : (1 / 4 : ℝ) * R ^ 2 < 1 * R ^ 2 :=
          mul_lt_mul_of_pos_right (by norm_num) (sq_pos_of_pos hR)
        linarith
      linarith
    set S : ℝ := Real.sqrt (R ^ 2 - ‖tangentialCoord y‖ ^ 2)
    have hS_pos : 0 < S := Real.sqrt_pos.mpr hrad_y
    have hS_sq : S ^ 2 = R ^ 2 - ‖tangentialCoord y‖ ^ 2 := Real.sq_sqrt hrad_y.le
    have hψ_eq : ψ (tangentialCoord y) = R - S := hψ_cap _ hty_half
    have hd_sq := hfrom_sq y
    refine ⟨?_, ?_⟩
    · rw [← sq_lt_sq₀ dist_nonneg hR.le, hd_sq, hψ_eq]
      refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
      · have hAS : (R - verticalCoord y) ^ 2 < S ^ 2 := by linarith
        have hlt' := (sq_lt_sq₀ hvR_pos.le hS_pos.le).mp hAS
        linarith
      · have hAS : (R - verticalCoord y) ^ 2 < S ^ 2 :=
          (sq_lt_sq₀ hvR_pos.le hS_pos.le).mpr (by linarith)
        linarith
    · rw [← sq_eq_sq₀ dist_nonneg hR.le, hd_sq, hψ_eq]
      refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
      · have hAS : (R - verticalCoord y) ^ 2 = S ^ 2 := by linarith
        have heq' := (sq_eq_sq₀ hvR_pos.le hS_pos.le).mp hAS
        linarith
      · have hAS : (R - verticalCoord y) ^ 2 = S ^ 2 :=
          (sq_eq_sq₀ hvR_pos.le hS_pos.le).mpr (by linarith)
        linarith
  rw [BoundaryGraphChart.matchesCylinder_iff, frontier_ball x₀ hR.ne']
  exact ⟨ext fun y ↦ ⟨fun ⟨hm, hy⟩ ↦ ⟨hy, (hcyl_iff y hy).1.mp (C.mem_image_toCoord.mp hm)⟩,
      fun ⟨hy, hp⟩ ↦ ⟨C.mem_image_toCoord.mpr ((hcyl_iff y hy).1.mpr hp), hy⟩⟩,
    ext fun y ↦ ⟨fun ⟨hm, hy⟩ ↦ ⟨hy, (hcyl_iff y hy).2.mp (C.mem_image_toCoord.mp hm)⟩,
      fun ⟨hy, hp⟩ ↦ ⟨C.mem_image_toCoord.mpr ((hcyl_iff y hy).2.mpr hp), hy⟩⟩⟩

/-- Positive witness: every open Euclidean ball $B(x_0, R) \subset \mathbb{R}^d$ ($d > 0$,
$R > 0$) is a bounded Lipschitz domain. -/
theorem isBoundedLipschitzDomain_ball {d : ℕ} (hd : 0 < d) (x₀ : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) :
    IsBoundedLipschitzDomain (ball x₀ R) :=
  isBoundedLipschitzDomain_iff.mpr
    ⟨isBounded_ball, R / 16, 1, hasLipschitzBoundary_ball hd x₀ hR⟩

/-- Every open Euclidean ball $B(x_0, R) \subset \mathbb{R}^d$ ($d > 0$, $R > 0$) is
connected. -/
theorem isConnected_ball {d : ℕ} (hd : 0 < d) (x₀ : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) :
    IsConnected (ball x₀ R) := by
  have hne : (ball x₀ R).Nonempty := by
    refine ⟨x₀ + (R / 2) • EuclideanSpace.single ⟨0, hd⟩ 1, ?_⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]
    linarith
  exact (convex_ball x₀ R).isConnected hne

end BallWitness

end MeasureTheory

end Papers.arxiv_2309_09305

end
