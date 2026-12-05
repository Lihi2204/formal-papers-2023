module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bläsius, Tobias Friedrich,
   Maximilian Katzmann, Janosch Ruff, Ziena Zeif, "On the Giant Component of Geometric
   Inhomogeneous Random Graphs", arXiv:2306.09506, https://arxiv.org/abs/2306.09506. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Finite

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.PointProcess.Poisson.Sampling.Counts

/-!
# Core Definitions for Geometric Inhomogeneous Random Graphs (`arXiv:2306.09506`)

This module defines the Poisson variant of Geometric Inhomogeneous Random Graphs (GIRGs)
$\mathcal{G}(n, \mathbb{B}^d, \tau, \lambda, T)$ on the $d$-dimensional unit hypercube
$\mathbb{B}^d = [0, 1]^d$ and on the $d$-dimensional torus $\mathbb{T}^d$, matching Section 2
(`sec:preliminaries`) of Bläsius, Friedrich, Katzmann, Ruff, and Zeif,
*On the Giant Component of Geometric Inhomogeneous Random Graphs* (`arXiv:2306.09506`).

## Main definitions

* `Papers.arxiv_2306_09506.VertexState`: a vertex position in $\mathbb{R}^d$ paired with a
  weight in $\mathbb{R}$.
* `Papers.arxiv_2306_09506.PointList`: a finite ordered configuration $\Sigma k : \mathbb{N},
  \mathrm{Fin}\, k \to X$ of points in a measurable space $X$.
* `Papers.arxiv_2306_09506.Cell`: an axis-aligned hypercube cell $\prod_i [a_i, a_i + \Delta]
  \subseteq [0, 1]^d$ of side length $\Delta > 0$.
* `Papers.arxiv_2306_09506.boxUniform`, `Papers.arxiv_2306_09506.weightMeasure`,
  `Papers.arxiv_2306_09506.vertexLaw`: uniform position law on $[0, 1]^d$, Pareto$(1, \tau - 1)$
  weight law, and their product.
* `Papers.arxiv_2306_09506.poissonListLaw`: the Poisson point-configuration law sampling
  $N \sim \mathrm{Po}(r)$ and $N$ i.i.d. points from $Q$.
* `Papers.arxiv_2306_09506.FiniteGraph`: a finite simple graph on `Fin numVertices` equipped
  with discrete measurability.
* `Papers.arxiv_2306_09506.girgSampleLaw`, `Papers.arxiv_2306_09506.mkGirgGraph`,
  `Papers.arxiv_2306_09506.girgGraphLaw`, `Papers.arxiv_2306_09506.thresholdGirgLaw`,
  `Papers.arxiv_2306_09506.torusThresholdGirgLaw`: the GIRG probability distributions for
  general temperature $T \in [0, 1)$ and threshold ($T = 0$) box and torus variants.
* `Papers.arxiv_2306_09506.inducedSubgraphOnSet`: the induced subgraph on vertices whose
  positions lie in a subset $S \subseteq \mathbb{R}^d$.

## Main results

* `Papers.arxiv_2306_09506.isPoissonRandomMeasure_poissonListLaw`: the empirical counting
  measure of `poissonListLaw r Q` is a `TauCeti.Probability.IsPoissonRandomMeasure` with
  intensity $r \cdot Q$.
* `Papers.arxiv_2306_09506.torusDist_le_dist`: torus $L_\infty$ distances are bounded above by
  hypercube $L_\infty$ distances.
* `Papers.arxiv_2306_09506.girgGraphLaw_zero`: specializing `girgGraphLaw` to temperature
  $T = 0$ recovers `thresholdGirgLaw`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2306_09506

/-! ### Ground spaces, distances, and cells -/

/-- A vertex state consisting of a geometric position in `Fin d → ℝ` and a real weight. -/
abbrev VertexState (d : ℕ) : Type := (Fin d → ℝ) × ℝ

/-- A finite ordered configuration of points in `X`: a length `k : ℕ` together with `Fin k → X`. -/
abbrev PointList (X : Type*) : Type _ := Σ k : ℕ, Fin k → X

/-- The $d$-dimensional unit hypercube $\mathbb{B}^d = [0, 1]^d$. -/
def unitBox (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1

/-- Membership characterization for `unitBox`. -/
theorem mem_unitBox_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ unitBox d ↔ ∀ i : Fin d, 0 ≤ x i ∧ x i ≤ 1 := by
  simp [unitBox, Pi.le_def, forall_and]

/-- `unitBox d` as a product of unit intervals. -/
theorem unitBox_eq_pi (d : ℕ) :
    unitBox d = Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 := by
  rfl

/-- `unitBox d` is a measurable set. -/
@[measurability]
theorem measurableSet_unitBox (d : ℕ) : MeasurableSet (unitBox d) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- In one coordinate, the torus distance `min |a - b| (1 - |a - b|)`. -/
def torusCoordDist (a b : ℝ) : ℝ :=
  min |a - b| (1 - |a - b|)

/-- Coordinatewise nonnegative torus distance as an `ℝ≥0`. -/
private noncomputable def torusCoordNNDist (a b : ℝ) : ℝ≥0 :=
  ⟨max 0 (torusCoordDist a b), le_max_left _ _⟩

/-- The $L_\infty$ torus distance on $\mathbb{T}^d$ (viewed on $[0, 1]^d$), clamped below at `0`
so it is nonnegative everywhere on `Fin d → ℝ` and equals $\max_i \min\{|x_i - y_i|,
1 - |x_i - y_i|\}$ on $[0, 1]^d$. -/
noncomputable def torusDist {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  (((Finset.univ : Finset (Fin d)).sup fun i ↦ torusCoordNNDist (x i) (y i) : ℝ≥0) : ℝ)

/-- `torusDist` is always nonnegative. -/
theorem torusDist_nonneg {d : ℕ} (x y : Fin d → ℝ) : 0 ≤ torusDist x y := by
  unfold torusDist
  exact NNReal.coe_nonneg _

/-- Characterization of upper bounds on `torusDist` for `0 ≤ r`: `torusDist x y ≤ r` iff every
coordinate satisfies `min |x i - y i| (1 - |x i - y i|) ≤ r`. -/
theorem torusDist_le_iff {d : ℕ} {x y : Fin d → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    torusDist x y ≤ r ↔ ∀ i : Fin d, min |x i - y i| (1 - |x i - y i|) ≤ r := by
  unfold torusDist
  rw [← NNReal.coe_mk r hr, NNReal.coe_le_coe, Finset.sup_le_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [Finset.mem_univ, forall_const]
  rw [← NNReal.coe_le_coe]
  change max 0 (min |x i - y i| (1 - |x i - y i|)) ≤ r ↔ min |x i - y i| (1 - |x i - y i|) ≤ r
  simp only [max_le_iff, hr, true_and]

/-- `torusDist` is symmetric. -/
theorem torusDist_comm {d : ℕ} (x y : Fin d → ℝ) : torusDist x y = torusDist y x := by
  unfold torusDist torusCoordNNDist torusCoordDist
  simp only [abs_sub_comm]

/-- `torusDist` is bounded above by the hypercube $L_\infty$ distance `dist`. -/
theorem torusDist_le_dist {d : ℕ} (x y : Fin d → ℝ) : torusDist x y ≤ dist x y := by
  unfold torusDist
  rw [← NNReal.coe_mk (dist x y) dist_nonneg, NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ ↦ ?_
  rw [← NNReal.coe_le_coe]
  change max 0 (min |x i - y i| (1 - |x i - y i|)) ≤ dist x y
  refine max_le dist_nonneg ?_
  exact (min_le_left _ _).trans (by simpa [Real.dist_eq] using dist_le_pi_dist x y i)

/-- Every coordinate torus distance is at most `torusDist`. -/
theorem torusCoordDist_le_torusDist {d : ℕ} (x y : Fin d → ℝ) (i : Fin d) :
    torusCoordDist (x i) (y i) ≤ torusDist x y := by
  have h1 : torusCoordDist (x i) (y i) ≤ (torusCoordNNDist (x i) (y i) : ℝ) :=
    le_max_right _ _
  have h2 : torusCoordNNDist (x i) (y i) ≤
      (Finset.univ : Finset (Fin d)).sup fun j ↦ torusCoordNNDist (x j) (y j) :=
    Finset.le_sup (f := fun j ↦ torusCoordNNDist (x j) (y j)) (Finset.mem_univ i)
  exact h1.trans (NNReal.coe_le_coe.mpr h2)

/-- `torusDist` is measurable in both arguments. -/
@[fun_prop]
theorem measurable_torusDist {d : ℕ} :
    Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ torusDist p.1 p.2) := by
  have hcoord : ∀ i : Fin d, Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      torusCoordNNDist (p.1 i) (p.2 i)) := by
    intro i
    refine Measurable.subtype_mk ?_
    have hsub : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ |p.1 i - p.2 i|) :=
      continuous_abs.measurable.comp
        (((measurable_pi_apply i).comp measurable_fst).sub
          ((measurable_pi_apply i).comp measurable_snd))
    exact measurable_const.max (hsub.min (measurable_const.sub hsub))
  have hsup : ∀ s : Finset (Fin d), Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      s.sup fun i ↦ torusCoordNNDist (p.1 i) (p.2 i)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp only [Finset.sup_empty]
      exact measurable_const
    · intro a s _ ih
      simp only [Finset.sup_insert]
      exact (hcoord a).max ih
  exact NNReal.continuous_coe.measurable.comp (hsup Finset.univ)

/-- An axis-aligned hypercube cell $\prod_{i=1}^d [a_i, a_i + \Delta] \subseteq [0, 1]^d$ of
positive side length `width`. -/
@[ext]
structure Cell (d : ℕ) where
  /-- Lower-left corner coordinate in each dimension. -/
  corner : Fin d → ℝ
  /-- Side length $\Delta > 0$ of the cell. -/
  width : ℝ
  /-- Positivity of the side length. -/
  width_pos : 0 < width
  /-- Every corner coordinate is nonnegative. -/
  corner_nonneg : ∀ i : Fin d, 0 ≤ corner i
  /-- The cell stays inside $[0, 1]^d$. -/
  corner_add_le_one : ∀ i : Fin d, corner i + width ≤ 1

namespace Cell

/-- The closed hypercube set $\prod_i [a_i, a_i + \Delta]$ represented by `C`. -/
def toSet {d : ℕ} (C : Cell d) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦ Set.Icc (C.corner i) (C.corner i + C.width)

/-- The half-open hypercube set $\prod_i [a_i, a_i + \Delta)$ represented by `C`. -/
def toHalfOpenSet {d : ℕ} (C : Cell d) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦ Set.Ico (C.corner i) (C.corner i + C.width)

/-- Affine rescaling mapping `C` onto the unit hypercube $[0, 1]^d$. -/
noncomputable def rescale {d : ℕ} (C : Cell d) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ (x i - C.corner i) / C.width

/-- Inverse affine map sending $[0, 1]^d$ onto `C`. -/
def unscale {d : ℕ} (C : Cell d) (y : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ C.corner i + C.width * y i

/-- In positive dimension, any cell in $[0, 1]^d$ has side length at most `1`. -/
theorem width_le_one {d : ℕ} (hd : 0 < d) (C : Cell d) : C.width ≤ 1 := by
  let i0 : Fin d := ⟨0, hd⟩
  linarith [C.corner_nonneg i0, C.corner_add_le_one i0]

/-- `C.toSet` is a subset of `unitBox d`. -/
theorem toSet_subset_unitBox {d : ℕ} (C : Cell d) : C.toSet ⊆ unitBox d := by
  intro x hx i _
  have hxi := hx i (Set.mem_univ i)
  exact ⟨(C.corner_nonneg i).trans hxi.1, hxi.2.trans (C.corner_add_le_one i)⟩

/-- `C.toHalfOpenSet` is a subset of `C.toSet`. -/
theorem toHalfOpenSet_subset_toSet {d : ℕ} (C : Cell d) : C.toHalfOpenSet ⊆ C.toSet := by
  intro x hx i _
  have hxi := hx i (Set.mem_univ i)
  exact ⟨hxi.1, hxi.2.le⟩

/-- `C.toSet` is measurable. -/
@[measurability]
theorem measurableSet_toSet {d : ℕ} (C : Cell d) : MeasurableSet C.toSet :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- Membership characterization for `Cell.toSet`. -/
theorem mem_toSet_iff {d : ℕ} (C : Cell d) {x : Fin d → ℝ} :
    x ∈ C.toSet ↔ ∀ i : Fin d, C.corner i ≤ x i ∧ x i ≤ C.corner i + C.width := by
  simp [toSet, Pi.le_def, forall_and]

/-- `C.toSet` as a product of closed intervals. -/
theorem toSet_eq_pi {d : ℕ} (C : Cell d) :
    C.toSet = Set.univ.pi fun i ↦ Set.Icc (C.corner i) (C.corner i + C.width) := by
  rfl

/-- `C.toHalfOpenSet` as a product of half-open intervals. -/
theorem toHalfOpenSet_eq_pi {d : ℕ} (C : Cell d) :
    C.toHalfOpenSet = Set.univ.pi fun i ↦ Set.Ico (C.corner i) (C.corner i + C.width) := by
  rfl

/-- Coordinatewise formula for `Cell.rescale`. -/
theorem rescale_apply {d : ℕ} (C : Cell d) (x : Fin d → ℝ) (i : Fin d) :
    C.rescale x i = (x i - C.corner i) / C.width := by
  rfl

/-- Coordinatewise formula for `Cell.unscale`. -/
theorem unscale_apply {d : ℕ} (C : Cell d) (y : Fin d → ℝ) (i : Fin d) :
    C.unscale y i = C.corner i + C.width * y i := by
  rfl

/-- `C.toHalfOpenSet` is measurable. -/
@[measurability]
theorem measurableSet_toHalfOpenSet {d : ℕ} (C : Cell d) : MeasurableSet C.toHalfOpenSet :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

/-- `C.rescale` is measurable. -/
@[fun_prop]
theorem measurable_rescale {d : ℕ} (C : Cell d) : Measurable C.rescale :=
  Measurable.of_eval fun i ↦ ((measurable_pi_apply i).sub measurable_const).div_const _

/-- `C.unscale` is measurable. -/
@[fun_prop]
theorem measurable_unscale {d : ℕ} (C : Cell d) : Measurable C.unscale :=
  Measurable.of_eval fun i ↦
    measurable_const.add (measurable_const.mul (measurable_pi_apply i))

/-- `C.rescale` is left inverse to `C.unscale`. -/
@[simp]
theorem rescale_unscale {d : ℕ} (C : Cell d) (y : Fin d → ℝ) :
    C.rescale (C.unscale y) = y := by
  ext i
  have hw : C.width ≠ 0 := C.width_pos.ne'
  simp [rescale, unscale, mul_div_cancel_left₀ _ hw]

/-- `C.unscale` is left inverse to `C.rescale`. -/
@[simp]
theorem unscale_rescale {d : ℕ} (C : Cell d) (x : Fin d → ℝ) :
    C.unscale (C.rescale x) = x := by
  ext i
  have hw : C.width ≠ 0 := C.width_pos.ne'
  simp [rescale, unscale, mul_div_cancel₀ _ hw]

/-- A point belongs to `C.toSet` iff its rescaled image belongs to `unitBox d`. -/
theorem mem_toSet_iff_rescale_mem_unitBox {d : ℕ} (C : Cell d) {x : Fin d → ℝ} :
    x ∈ C.toSet ↔ C.rescale x ∈ unitBox d := by
  have hw : 0 < C.width := C.width_pos
  simp only [toSet, unitBox, rescale, Set.mem_univ_pi, Set.mem_Icc]
  refine forall_congr' fun i ↦ ?_
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨div_nonneg (sub_nonneg.mpr h1) hw.le,
      (div_le_one hw).mpr (sub_le_iff_le_add'.mpr h2)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨sub_nonneg.mp ((div_nonneg_iff.mp h1).resolve_right
        (fun h ↦ not_lt.mpr h.2 hw) |>.1),
      sub_le_iff_le_add'.mp ((div_le_one hw).mp h2)⟩

/-- `C.rescale` scales $L_\infty$ distances by `1 / C.width`. -/
theorem dist_rescale {d : ℕ} (C : Cell d) (x y : Fin d → ℝ) :
    dist (C.rescale x) (C.rescale y) = dist x y / C.width := by
  have hw : 0 < C.width := C.width_pos
  have hcoord : ∀ i : Fin d, dist (C.rescale x i) (C.rescale y i) = dist (x i) (y i) / C.width := by
    intro i
    rw [Real.dist_eq, Real.dist_eq, rescale, rescale, ← sub_div,
      show x i - C.corner i - (y i - C.corner i) = x i - y i by ring, abs_div,
      abs_of_pos hw]
  apply le_antisymm
  · rw [dist_pi_le_iff (div_nonneg dist_nonneg hw.le)]
    intro i
    rw [hcoord i]
    exact div_le_div_of_nonneg_right (dist_le_pi_dist x y i) hw.le
  · rw [div_le_iff₀ hw, dist_pi_le_iff (mul_nonneg dist_nonneg hw.le)]
    intro i
    rw [← div_le_iff₀ hw, ← hcoord i]
    exact dist_le_pi_dist (C.rescale x) (C.rescale y) i

/-- Any two points in `C.toSet` have $L_\infty$ distance at most `C.width`. -/
theorem dist_le_width {d : ℕ} (C : Cell d) {x y : Fin d → ℝ}
    (hx : x ∈ C.toSet) (hy : y ∈ C.toSet) : dist x y ≤ C.width := by
  rw [dist_pi_le_iff C.width_pos.le]
  intro i
  have hxi := hx i (Set.mem_univ i)
  have hyi := hy i (Set.mem_univ i)
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hxi.1, hxi.2, hyi.1, hyi.2]

end Cell

/-! ### Sigma measurability helpers for `PointList` -/

/-- `Sigma.mk k` is measurable into `PointList X`. -/
@[fun_prop]
theorem measurable_sigmaMk_pointList {X : Type*} [MeasurableSpace X] (k : ℕ) :
    Measurable (@Sigma.mk ℕ (fun m ↦ Fin m → X) k) := by
  intro s hs
  exact MeasurableSpace.measurableSet_iInf.mp hs k

/-- A function out of `PointList X` is measurable iff its restriction to each length `k` is
measurable. -/
theorem measurable_from_pointList {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : PointList X → Y} (hf : ∀ k : ℕ, Measurable fun x : Fin k → X ↦ f ⟨k, x⟩) :
    Measurable f := by
  intro s hs
  rw [MeasurableSpace.measurableSet_iInf]
  intro k
  exact hf k hs

/-- A set in `PointList X` is measurable iff its slice at every length `k` is measurable. -/
theorem measurableSet_pointList_iff {X : Type*} [MeasurableSpace X] {s : Set (PointList X)} :
    MeasurableSet s ↔ ∀ k : ℕ, MeasurableSet {x : Fin k → X | (⟨k, x⟩ : PointList X) ∈ s} :=
  MeasurableSpace.measurableSet_iInf

/-! ### Position, weight, and Poisson point-configuration measures -/

/-- The uniform probability measure on the $d$-dimensional unit hypercube $[0, 1]^d$. -/
noncomputable def boxUniform (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1)

/-- The unit interval restriction `volume.restrict (Set.Icc 0 1)` is a probability measure. -/
private theorem isProbabilityMeasure_volume_Icc_zero_one :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  refine ⟨?_⟩
  simp

/-- `boxUniform d` is the product of unit-interval Lebesgue measures. -/
theorem boxUniform_eq_pi (d : ℕ) :
    boxUniform d = Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rfl

/-- `boxUniform d` is a probability measure. -/
instance isProbabilityMeasure_boxUniform (d : ℕ) : IsProbabilityMeasure (boxUniform d) := by
  let _ : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_Icc_zero_one
  unfold boxUniform
  infer_instance

/-- The Pareto$(1, \tau - 1)$ weight distribution on $\mathbb{R}$, with survival function
$\Pr[w_v \ge w] = w^{-(\tau - 1)}$ for $w \ge 1$. -/
noncomputable def weightMeasure (τ : ℝ) : Measure ℝ :=
  ProbabilityTheory.paretoMeasure 1 (τ - 1)

/-- `weightMeasure τ` is `ProbabilityTheory.paretoMeasure 1 (τ - 1)`. -/
theorem weightMeasure_eq_paretoMeasure (τ : ℝ) :
    weightMeasure τ = ProbabilityTheory.paretoMeasure 1 (τ - 1) := by
  rfl

/-- `weightMeasure τ` is a probability measure whenever `1 < τ`. -/
theorem isProbabilityMeasure_weightMeasure {τ : ℝ} (hτ : 1 < τ) :
    IsProbabilityMeasure (weightMeasure τ) :=
  ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one (sub_pos.mpr hτ)

/-- The single-vertex law on $\mathbb{B}^d \times \mathbb{R}$: uniform position times Pareto
weight. -/
noncomputable def vertexLaw (d : ℕ) (τ : ℝ) : Measure (VertexState d) :=
  (boxUniform d).prod (weightMeasure τ)

/-- `vertexLaw d τ` is the product of `boxUniform d` and `weightMeasure τ`. -/
theorem vertexLaw_eq_prod (d : ℕ) (τ : ℝ) :
    vertexLaw d τ = (boxUniform d).prod (weightMeasure τ) := by
  rfl

/-- `vertexLaw d τ` is a probability measure whenever `1 < τ`. -/
theorem isProbabilityMeasure_vertexLaw (d : ℕ) {τ : ℝ} (hτ : 1 < τ) :
    IsProbabilityMeasure (vertexLaw d τ) := by
  let _ := isProbabilityMeasure_weightMeasure hτ
  unfold vertexLaw
  infer_instance

/-- The law of a Poisson($r$) number of i.i.d. points from `Q`, valued in finite ordered
point configurations `PointList X`. -/
noncomputable def poissonListLaw {X : Type*} [MeasurableSpace X] (r : ℝ≥0) (Q : Measure X) :
    Measure (PointList X) :=
  Measure.sum fun k : ℕ ↦
    (poissonMeasure r {k}) • (Measure.pi fun _ : Fin k ↦ Q).map (Sigma.mk k)

/-- Evaluating `poissonListLaw r Q` on a measurable set sums over configuration lengths `k`. -/
theorem poissonListLaw_apply {X : Type*} [MeasurableSpace X] (r : ℝ≥0) (Q : Measure X)
    {s : Set (PointList X)} (hs : MeasurableSet s) :
    poissonListLaw r Q s =
      ∑' k : ℕ, poissonMeasure r {k} *
        (Measure.pi fun _ : Fin k ↦ Q) {x : Fin k → X | (⟨k, x⟩ : PointList X) ∈ s} := by
  rw [poissonListLaw, Measure.sum_apply _ hs]
  refine tsum_congr fun k ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_sigmaMk_pointList k) hs]
  rfl

/-- `poissonListLaw r Q` is a probability measure when `Q` is a probability measure. -/
instance isProbabilityMeasure_poissonListLaw {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (Q : Measure X) [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (poissonListLaw r Q) := by
  refine ⟨?_⟩
  rw [poissonListLaw_apply r Q MeasurableSet.univ]
  have h1 : ∀ k : ℕ,
      (Measure.pi fun _ : Fin k ↦ Q) {x : Fin k → X | (⟨k, x⟩ : PointList X) ∈ Set.univ} = 1 := by
    intro k
    simp
  simp_rw [h1, mul_one]
  have huniv : (⋃ k : ℕ, ({k} : Set ℕ)) = Set.univ := by
    ext k; simp
  have hdisj : Pairwise fun i j : ℕ ↦ Disjoint ({i} : Set ℕ) {j} := fun _ _ hij ↦
    Set.disjoint_singleton.mpr hij
  rw [← measure_iUnion hdisj (fun k ↦ measurableSet_singleton k), huniv, measure_univ]

/-- The empirical counting measure associated with a `PointList X`. -/
noncomputable def toPointMeasure {X : Type*} [MeasurableSpace X] (pts : PointList X) :
    Measure X :=
  ∑ i : Fin pts.1, Measure.dirac (pts.2 i)

/-- `toPointMeasure` is measurable into the Giry measurable space `Measure X`. -/
@[fun_prop]
theorem measurable_toPointMeasure {X : Type*} [MeasurableSpace X] :
    Measurable (toPointMeasure (X := X)) := by
  refine measurable_from_pointList fun k ↦ ?_
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    Measure.measurable_dirac.comp (measurable_pi_apply i)

/-- Pushing forward `poissonListLaw r Q` by `toPointMeasure` recovers TauCeti's
`finitePoissonLaw r Q`. -/
theorem map_toPointMeasure_poissonListLaw {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (Q : Measure X) [IsProbabilityMeasure Q] :
    (poissonListLaw r Q).map toPointMeasure = TauCeti.Probability.finitePoissonLaw r Q := by
  ext s hs
  rw [Measure.map_apply measurable_toPointMeasure hs,
    poissonListLaw_apply r Q (measurable_toPointMeasure hs),
    TauCeti.Probability.finitePoissonLaw_apply r Q hs, lintegral_countable']
  refine tsum_congr fun k ↦ ?_
  rw [mul_comm]
  congr 1
  let e : (ℕ → X) → (Fin k → X) := fun f i ↦ f i.1
  have he_meas : Measurable e := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hmp : MeasurePreserving e (Measure.infinitePi fun _ : ℕ ↦ Q)
      (Measure.pi fun _ : Fin k ↦ Q) := by
    have hlaw : HasLaw e (Measure.pi fun _ : Fin k ↦ Q) (Measure.infinitePi fun _ : ℕ ↦ Q) := by
      have hind : iIndepFun (fun (i : Fin k) (f : ℕ → X) ↦ f i.1)
          (Measure.infinitePi fun _ : ℕ ↦ Q) :=
        (iIndepFun_infinitePi (fun _ : ℕ ↦ measurable_id)).precomp
          Fin.val_injective
      exact hind.hasLaw_pi fun i ↦
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) i.1).hasLaw
    exact ⟨he_meas, hlaw.map_eq⟩
  have hset : MeasurableSet {x : Fin k → X | toPointMeasure ⟨k, x⟩ ∈ s} :=
    (measurable_toPointMeasure.comp (measurable_sigmaMk_pointList k)) hs
  change (Measure.pi fun _ : Fin k ↦ Q) {x : Fin k → X | toPointMeasure ⟨k, x⟩ ∈ s} = _
  rw [← hmp.measure_preimage hset.nullMeasurableSet]
  congr 1
  ext f
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, toPointMeasure, e]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ Measure.dirac (f j)) k]

/-- The empirical counting measure of `poissonListLaw r Q` is a `TauCeti` Poisson random measure
with intensity `r • Q`. -/
theorem isPoissonRandomMeasure_poissonListLaw {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (Q : Measure X) [IsProbabilityMeasure Q] :
    TauCeti.Probability.IsPoissonRandomMeasure (poissonListLaw r Q) toPointMeasure
      ((r : ℝ≥0∞) • Q) := by
  have hbase := TauCeti.Probability.isPoissonRandomMeasure_finitePoissonLaw r Q
  have hid : IdentDistrib id toPointMeasure (TauCeti.Probability.finitePoissonLaw r Q)
      (poissonListLaw r Q) :=
    ⟨measurable_id.aemeasurable, measurable_toPointMeasure.aemeasurable, by
      rw [Measure.map_id, map_toPointMeasure_poissonListLaw]⟩
  exact hbase.of_identDistrib measurable_toPointMeasure hid

/-! ### Finite graphs and GIRG laws -/

/-- A finite simple graph on vertices `Fin numVertices`. -/
@[ext]
structure FiniteGraph where
  /-- Number of vertices. -/
  numVertices : ℕ
  /-- Simple adjacency relation on `Fin numVertices`. -/
  graph : SimpleGraph (Fin numVertices)

namespace FiniteGraph

/-- Discrete measurable space on `FiniteGraph`. -/
instance instMeasurableSpace : MeasurableSpace FiniteGraph := ⊤

/-- Singletons in `FiniteGraph` are measurable. -/
instance instMeasurableSingletonClass : MeasurableSingletonClass FiniteGraph :=
  ⟨fun _ ↦ trivial⟩

/-- `FiniteGraph` is countable because there are finitely many simple graphs on `Fin n`. -/
instance instCountable : Countable FiniteGraph := by
  let f : FiniteGraph → Σ n : ℕ, SimpleGraph (Fin n) := fun G ↦ ⟨G.numVertices, G.graph⟩
  have hf : Function.Injective f := by
    intro G H h
    cases G; cases H
    cases h
    rfl
  exact hf.countable

/-- The size of the connected component containing vertex `v` in `G`. -/
noncomputable def componentSize (G : FiniteGraph) (v : Fin G.numVertices) : ℕ :=
  Nat.card {u : Fin G.numVertices // G.graph.Reachable v u}

/-- The connected component size of any vertex is at most `G.numVertices`. -/
theorem componentSize_le_numVertices (G : FiniteGraph) (v : Fin G.numVertices) :
    G.componentSize v ≤ G.numVertices := by
  classical
  unfold componentSize
  rw [Nat.card_eq_fintype_card]
  simpa using Fintype.card_subtype_le (fun u : Fin G.numVertices ↦ G.graph.Reachable v u)

/-- Lower bound on `componentSize` from any `Finset` of vertices reachable from `v`. -/
theorem card_le_componentSize (G : FiniteGraph) (v : Fin G.numVertices)
    (S : Finset (Fin G.numVertices)) (hS : ∀ u ∈ S, G.graph.Reachable v u) :
    S.card ≤ G.componentSize v := by
  classical
  unfold componentSize
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe S]
  refine Fintype.card_le_of_injective
    (fun u : S ↦ (⟨u.1, hS u.1 u.2⟩ : {u : Fin G.numVertices // G.graph.Reachable v u}))
    fun a b h ↦ ?_
  exact Subtype.ext
    (congrArg (Subtype.val : {u : Fin G.numVertices // G.graph.Reachable v u} → Fin G.numVertices)
      h)

/-- Adding edges cannot shrink any connected component. -/
theorem componentSize_mono {G H : FiniteGraph} (hV : G.numVertices = H.numVertices)
    (hle : ∀ i j : Fin G.numVertices,
      G.graph.Adj i j → H.graph.Adj (Fin.cast hV i) (Fin.cast hV j))
    (v : Fin G.numVertices) :
    G.componentSize v ≤ H.componentSize (Fin.cast hV v) := by
  classical
  cases G with | mk n g =>
  cases H with | mk m h =>
  dsimp only at hV hle v
  subst hV
  unfold componentSize
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let φ : {u : Fin n // g.Reachable v u} → {u : Fin n // h.Reachable v u} :=
    fun u ↦ ⟨u.1, u.2.mono (fun a b hab ↦ hle a b hab)⟩
  refine Fintype.card_le_of_injective φ fun a b hab ↦ ?_
  exact Subtype.ext (congrArg (Subtype.val : {u : Fin n // h.Reachable v u} → Fin n) hab)

/-- For every vertex `v`, there exists a `Finset` of vertices reachable from `v` of cardinality
`G.componentSize v`. -/
theorem exists_reachable_finset_card (G : FiniteGraph) (v : Fin G.numVertices) :
    ∃ S : Finset (Fin G.numVertices),
      (∀ u ∈ S, G.graph.Reachable v u) ∧ S.card = G.componentSize v := by
  classical
  refine ⟨Finset.univ.filter fun u : Fin G.numVertices ↦ G.graph.Reachable v u,
    fun u hu ↦ (Finset.mem_filter.mp hu).2, ?_⟩
  unfold componentSize
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- `G` has a connected component whose size lies in the closed interval `[lo, hi]`. -/
def HasComponentOfSizeIn (G : FiniteGraph) (lo hi : ℝ) : Prop :=
  ∃ v : Fin G.numVertices, lo ≤ (G.componentSize v : ℝ) ∧ (G.componentSize v : ℝ) ≤ hi

/-- Characterization of `HasComponentOfSizeIn`. -/
theorem hasComponentOfSizeIn_iff (G : FiniteGraph) (lo hi : ℝ) :
    G.HasComponentOfSizeIn lo hi ↔
      ∃ v : Fin G.numVertices, lo ≤ (G.componentSize v : ℝ) ∧ (G.componentSize v : ℝ) ≤ hi := by
  rfl

end FiniteGraph

/-- The product of independent uniform `[0, 1]` edge variables indexed by unordered pairs
`Sym2 ℕ`. -/
noncomputable def edgeUniformsLaw : Measure (Sym2 ℕ → ℝ) :=
  Measure.infinitePi fun _ : Sym2 ℕ ↦ volume.restrict (Set.Icc (0 : ℝ) 1)

/-- `edgeUniformsLaw` is a probability measure. -/
instance isProbabilityMeasure_edgeUniformsLaw : IsProbabilityMeasure edgeUniformsLaw := by
  let _ : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_Icc_zero_one
  unfold edgeUniformsLaw
  infer_instance

/-- The joint sample law of a GIRG: a Poisson list of vertex states `(position, weight)` paired
with independent uniform `[0, 1]` edge variables on `Sym2 ℕ`. -/
noncomputable def girgSampleLaw (n : ℝ) (d : ℕ) (τ : ℝ) :
    Measure (PointList (VertexState d) × (Sym2 ℕ → ℝ)) :=
  (poissonListLaw n.toNNReal (vertexLaw d τ)).prod edgeUniformsLaw

/-- Product representation of `girgSampleLaw`. -/
theorem girgSampleLaw_eq_prod (n : ℝ) (d : ℕ) (τ : ℝ) :
    girgSampleLaw n d τ = (poissonListLaw n.toNNReal (vertexLaw d τ)).prod edgeUniformsLaw := by
  rfl

/-- `edgeUniformsLaw` as an infinite product of unit-interval uniform measures. -/
theorem edgeUniformsLaw_eq_infinitePi :
    edgeUniformsLaw = Measure.infinitePi fun _ : Sym2 ℕ ↦ volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rfl

/-- `girgSampleLaw n d τ` is a probability measure whenever `1 < τ`. -/
theorem isProbabilityMeasure_girgSampleLaw (n : ℝ) (d : ℕ) {τ : ℝ} (hτ : 1 < τ) :
    IsProbabilityMeasure (girgSampleLaw n d τ) := by
  let _ := isProbabilityMeasure_vertexLaw d hτ
  unfold girgSampleLaw
  infer_instance

/-- The connection threshold radius $(\lambda w_1 w_2 / n)^{1/d}$ for two weights $w_1, w_2$. -/
noncomputable def thresholdRadius (n : ℝ) (d : ℕ) (lam w₁ w₂ : ℝ) : ℝ :=
  (lam * w₁ * w₂ / n) ^ (1 / (d : ℝ))

/-- Explicit formula for `thresholdRadius`. -/
theorem thresholdRadius_eq (n : ℝ) (d : ℕ) (lam w₁ w₂ : ℝ) :
    thresholdRadius n d lam w₁ w₂ = (lam * w₁ * w₂ / n) ^ (1 / (d : ℝ)) := by
  rfl

/-- `thresholdRadius` is symmetric in the two weights. -/
theorem thresholdRadius_comm (n : ℝ) (d : ℕ) (lam w₁ w₂ : ℝ) :
    thresholdRadius n d lam w₁ w₂ = thresholdRadius n d lam w₂ w₁ := by
  unfold thresholdRadius
  congr 2
  ring

/-- The temperate GIRG edge probability
$\min\{1, (\lambda w_u w_v / (n \cdot \mathrm{dist}(u, v)^d))^{1/T}\}$, with the coincident-point
limit $\mathrm{dist}(u, v) = 0$ guarded to `1`. -/
noncomputable def temperateEdgeProb (n : ℝ) (d : ℕ) (lam T : ℝ)
    (u v : VertexState d) : ℝ :=
  if dist u.1 v.1 = 0 then 1
  else min 1 ((lam * u.2 * v.2 / (n * dist u.1 v.1 ^ d)) ^ (1 / T))

/-- At zero distance, `temperateEdgeProb` equals `1`. -/
theorem temperateEdgeProb_of_dist_zero {n : ℝ} {d : ℕ} {lam T : ℝ} {u v : VertexState d}
    (h : dist u.1 v.1 = 0) :
    temperateEdgeProb n d lam T u v = 1 := by
  simp [temperateEdgeProb, h]

/-- At nonzero distance, `temperateEdgeProb` equals the capped power-law connection probability. -/
theorem temperateEdgeProb_of_dist_ne_zero {n : ℝ} {d : ℕ} {lam T : ℝ} {u v : VertexState d}
    (h : dist u.1 v.1 ≠ 0) :
    temperateEdgeProb n d lam T u v =
      min 1 ((lam * u.2 * v.2 / (n * dist u.1 v.1 ^ d)) ^ (1 / T)) := by
  simp [temperateEdgeProb, h]

/-- `temperateEdgeProb` is symmetric in its two vertex states. -/
theorem temperateEdgeProb_comm (n : ℝ) (d : ℕ) (lam T : ℝ) (u v : VertexState d) :
    temperateEdgeProb n d lam T u v = temperateEdgeProb n d lam T v u := by
  unfold temperateEdgeProb
  rw [dist_comm u.1 v.1]
  split_ifs
  · rfl
  · congr 3
    ring

/-- The GIRG edge predicate for general temperature `T ∈ [0, 1)`: threshold rule when `T = 0` and
uniform coupling `uEdge < temperateEdgeProb` when `T ≠ 0`. -/
def girgAdj (n : ℝ) (d : ℕ) (lam T : ℝ) (u v : VertexState d) (uEdge : ℝ) : Prop :=
  if T = 0 then dist u.1 v.1 ≤ thresholdRadius n d lam u.2 v.2
  else uEdge < temperateEdgeProb n d lam T u v

/-- At `T = 0`, `girgAdj` is the deterministic threshold adjacency condition. -/
theorem girgAdj_zero (n : ℝ) (d : ℕ) (lam : ℝ) (u v : VertexState d) (uEdge : ℝ) :
    girgAdj n d lam 0 u v uEdge ↔ dist u.1 v.1 ≤ thresholdRadius n d lam u.2 v.2 := by
  simp [girgAdj]

/-- At `T ≠ 0`, `girgAdj` is the uniform-coupling condition `uEdge < temperateEdgeProb`. -/
theorem girgAdj_of_ne_zero {n : ℝ} {d : ℕ} {lam T : ℝ} (hT : T ≠ 0)
    (u v : VertexState d) (uEdge : ℝ) :
    girgAdj n d lam T u v uEdge ↔ uEdge < temperateEdgeProb n d lam T u v := by
  simp [girgAdj, hT]

/-- `girgAdj` is symmetric in the two vertex states. -/
theorem girgAdj_comm (n : ℝ) (d : ℕ) (lam T : ℝ) (u v : VertexState d) (uEdge : ℝ) :
    girgAdj n d lam T u v uEdge ↔ girgAdj n d lam T v u uEdge := by
  unfold girgAdj
  split_ifs
  · rw [dist_comm, thresholdRadius_comm]
  · rw [temperateEdgeProb_comm]

/-- Construct the GIRG `FiniteGraph` from a sample `(pts, uEdge)`. -/
@[expose] def mkGirgGraph (n : ℝ) (d : ℕ) (lam T : ℝ)
    (ω : PointList (VertexState d) × (Sym2 ℕ → ℝ)) : FiniteGraph where
  numVertices := ω.1.1
  graph :=
    { Adj := fun i j ↦ i ≠ j ∧ girgAdj n d lam T (ω.1.2 i) (ω.1.2 j) (ω.2 s(i.1, j.1))
      symm := ⟨fun i j ⟨hne, hadj⟩ ↦
        ⟨hne.symm, by
          rw [Sym2.eq_swap]
          exact (girgAdj_comm n d lam T _ _ _).mp hadj⟩⟩
      loopless := ⟨fun i ⟨hne, _⟩ ↦ hne rfl⟩ }

/-- Construct the threshold GIRG `FiniteGraph` on $\mathbb{B}^d$ directly from a `PointList`. -/
@[expose] def mkThresholdGraph (n : ℝ) (d : ℕ) (lam : ℝ)
    (pts : PointList (VertexState d)) : FiniteGraph where
  numVertices := pts.1
  graph :=
    { Adj := fun i j ↦
        i ≠ j ∧ dist (pts.2 i).1 (pts.2 j).1 ≤ thresholdRadius n d lam (pts.2 i).2 (pts.2 j).2
      symm := ⟨fun i j ⟨hne, hadj⟩ ↦
        ⟨hne.symm, by rwa [dist_comm, thresholdRadius_comm]⟩⟩
      loopless := ⟨fun i ⟨hne, _⟩ ↦ hne rfl⟩ }

/-- Construct the threshold GIRG `FiniteGraph` on the torus $\mathbb{T}^d$ from a `PointList`. -/
@[expose] def mkTorusThresholdGraph (n : ℝ) (d : ℕ) (lam : ℝ)
    (pts : PointList (VertexState d)) : FiniteGraph where
  numVertices := pts.1
  graph :=
    { Adj := fun i j ↦
        i ≠ j ∧ torusDist (pts.2 i).1 (pts.2 j).1 ≤
          thresholdRadius n d lam (pts.2 i).2 (pts.2 j).2
      symm := ⟨fun i j ⟨hne, hadj⟩ ↦
        ⟨hne.symm, by rwa [torusDist_comm, thresholdRadius_comm]⟩⟩
      loopless := ⟨fun i ⟨hne, _⟩ ↦ hne rfl⟩ }

/-- At temperature `T = 0`, `mkGirgGraph` agrees with `mkThresholdGraph`. -/
theorem mkGirgGraph_zero (n : ℝ) (d : ℕ) (lam : ℝ)
    (ω : PointList (VertexState d) × (Sym2 ℕ → ℝ)) :
    mkGirgGraph n d lam 0 ω = mkThresholdGraph n d lam ω.1 := by
  cases ω with | mk pts u =>
  refine FiniteGraph.ext rfl ?_
  refine heq_of_eq ?_
  ext i j
  simp [mkGirgGraph, mkThresholdGraph, girgAdj]

/-- Every box-threshold GIRG edge is also a torus-threshold GIRG edge. -/
theorem mkThresholdGraph_adj_imp_torus (n : ℝ) (d : ℕ) (lam : ℝ)
    (pts : PointList (VertexState d)) (i j : Fin pts.1)
    (h : (mkThresholdGraph n d lam pts).graph.Adj i j) :
    (mkTorusThresholdGraph n d lam pts).graph.Adj i j :=
  ⟨h.1, (torusDist_le_dist _ _).trans h.2⟩

/-- Filter a `PointList X` to the ordered subsequence of entries satisfying predicate `P`. -/
@[expose] noncomputable def filterPointList {X : Type*} (P : X → Prop) (pts : PointList X) :
    PointList X := by
  classical
  let s : Finset (Fin pts.1) := Finset.univ.filter fun i ↦ P (pts.2 i)
  exact ⟨s.card, fun j ↦ pts.2 ((s.orderIsoOfFin rfl) j).1⟩

/-- The order-preserving embedding of filtered indices into the original vertex indices. -/
@[expose] noncomputable def filterIndexEmb {X : Type*} (P : X → Prop) (pts : PointList X) :
    Fin (filterPointList P pts).1 ↪o Fin pts.1 := by
  classical
  let s : Finset (Fin pts.1) := Finset.univ.filter fun i ↦ P (pts.2 i)
  exact (s.orderIsoOfFin rfl).toOrderEmbedding.trans (OrderEmbedding.subtype _)

/-- Every entry of `filterPointList P pts` equals the corresponding entry of `pts` at
`filterIndexEmb P pts`. -/
theorem filterPointList_apply {X : Type*} (P : X → Prop) (pts : PointList X)
    (j : Fin (filterPointList P pts).1) :
    (filterPointList P pts).2 j = pts.2 (filterIndexEmb P pts j) :=
  rfl

/-- Every entry of `filterPointList P pts` satisfies `P`. -/
theorem filterPointList_mem {X : Type*} (P : X → Prop) (pts : PointList X)
    (j : Fin (filterPointList P pts).1) :
    P ((filterPointList P pts).2 j) := by
  classical
  let s : Finset (Fin pts.1) := Finset.univ.filter fun i ↦ P (pts.2 i)
  have hj := ((s.orderIsoOfFin rfl) j).2
  exact (Finset.mem_filter.mp hj).2

/-- Filtering a `PointList` by pointwise-equivalent predicates gives the same sublist. -/
theorem filterPointList_congr {X : Type*} {P₁ P₂ : X → Prop} {pts : PointList X}
    (h : ∀ i : Fin pts.1, P₁ (pts.2 i) ↔ P₂ (pts.2 i)) :
    filterPointList P₁ pts = filterPointList P₂ pts := by
  classical
  unfold filterPointList
  have hset : (Finset.univ.filter fun i : Fin pts.1 ↦ P₁ (pts.2 i)) =
      Finset.univ.filter fun i : Fin pts.1 ↦ P₂ (pts.2 i) := by
    ext i; simp [h i]
  dsimp only
  generalize_proofs h1 h2
  revert h1 h2
  rw [hset]
  intro _ _
  rfl

/-- If `I` is the set of indices whose entries satisfy `P`, then `filterPointList P pts` equals
the `I`-indexed sublist. -/
theorem filterPointList_eq_of_mem_iff {X : Type*} (P : X → Prop)
    {pts : PointList X} {I : Finset (Fin pts.1)}
    (hI : ∀ i : Fin pts.1, P (pts.2 i) ↔ i ∈ I) :
    filterPointList P pts = ⟨I.card, fun j ↦ pts.2 ((I.orderIsoOfFin rfl) j).1⟩ := by
  classical
  unfold filterPointList
  have hset : (Finset.univ.filter fun i : Fin pts.1 ↦ P (pts.2 i)) = I := by
    ext i; simp [hI i]
  dsimp only
  generalize_proofs h1
  revert h1
  rw [hset]
  intro _
  rfl

/-- `filterPointList P pts` has positive length iff some entry of `pts` satisfies `P`. -/
theorem filterPointList_len_pos_iff {X : Type*} (P : X → Prop) (pts : PointList X) :
    0 < (filterPointList P pts).1 ↔ ∃ i : Fin pts.1, P (pts.2 i) := by
  classical
  unfold filterPointList
  simp only [Finset.card_pos, Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The induced subgraph of `mkGirgGraph n d lam T ω` on vertices satisfying `P`, canonically
reindexed in order as a `FiniteGraph`. -/
@[expose] noncomputable def inducedSubgraphOnPred {d : ℕ} (P : VertexState d → Prop)
    (n : ℝ) (lam T : ℝ) (ω : PointList (VertexState d) × (Sym2 ℕ → ℝ)) : FiniteGraph where
  numVertices := (filterPointList P ω.1).1
  graph :=
    { Adj := fun a b ↦
        (mkGirgGraph n d lam T ω).graph.Adj (filterIndexEmb P ω.1 a) (filterIndexEmb P ω.1 b)
      symm := ⟨fun _ _ h ↦ (mkGirgGraph n d lam T ω).graph.symm.symm _ _ h⟩
      loopless := ⟨fun _ h ↦ (mkGirgGraph n d lam T ω).graph.loopless.irrefl _ h⟩ }

/-- The induced subgraph of a GIRG on vertices whose positions lie in `S ⊆ ℝ^d`. -/
@[expose] noncomputable def inducedSubgraphOnSet {d : ℕ} (S : Set (Fin d → ℝ))
    (n : ℝ) (lam T : ℝ) (ω : PointList (VertexState d) × (Sym2 ℕ → ℝ)) : FiniteGraph :=
  inducedSubgraphOnPred (fun v ↦ v.1 ∈ S) n lam T ω

/-- At temperature `T = 0`, `inducedSubgraphOnPred` coincides with `mkThresholdGraph` on the
filtered point list. -/
theorem inducedSubgraphOnPred_zero {d : ℕ} (P : VertexState d → Prop) (n : ℝ) (lam : ℝ)
    (ω : PointList (VertexState d) × (Sym2 ℕ → ℝ)) :
    inducedSubgraphOnPred P n lam 0 ω = mkThresholdGraph n d lam (filterPointList P ω.1) := by
  refine FiniteGraph.ext rfl ?_
  refine heq_of_eq ?_
  ext a b
  simp [inducedSubgraphOnPred, mkGirgGraph, mkThresholdGraph, girgAdj, filterPointList_apply]

/-- `inducedSubgraphOnPred` is isomorphic to the Mathlib induced subgraph
`(mkGirgGraph n d lam T ω).graph.induce {i | P (ω.1.2 i)}`. -/
noncomputable def inducedSubgraphOnPredIso {d : ℕ} (P : VertexState d → Prop)
    (n : ℝ) (lam T : ℝ) (ω : PointList (VertexState d) × (Sym2 ℕ → ℝ)) :
    (inducedSubgraphOnPred P n lam T ω).graph ≃g
      (mkGirgGraph n d lam T ω).graph.induce {i : Fin ω.1.1 | P (ω.1.2 i)} := by
  classical
  let s : Finset (Fin ω.1.1) := Finset.univ.filter fun i ↦ P (ω.1.2 i)
  refine
    { toFun := fun a ↦ ⟨filterIndexEmb P ω.1 a, filterPointList_mem P ω.1 a⟩
      invFun := fun i ↦
        (s.orderIsoOfFin rfl).symm ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
      left_inv := fun a ↦ by
        change (s.orderIsoOfFin rfl).symm ((s.orderIsoOfFin rfl) a) = a
        exact (s.orderIsoOfFin rfl).symm_apply_apply a
      right_inv := fun i ↦ by
        apply Subtype.ext
        change ((s.orderIsoOfFin rfl) ((s.orderIsoOfFin rfl).symm
          ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩)).1 = i.1
        simp
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }

/-- The probability law $\mathcal{G}(n, \mathbb{B}^d, \tau, \lambda, T)$ on `FiniteGraph`. -/
noncomputable def girgGraphLaw (n : ℝ) (d : ℕ) (τ lam T : ℝ) : Measure FiniteGraph :=
  (girgSampleLaw n d τ).map (mkGirgGraph n d lam T)

/-- Pushforward representation of `girgGraphLaw`. -/
theorem girgGraphLaw_eq_map (n : ℝ) (d : ℕ) (τ lam T : ℝ) :
    girgGraphLaw n d τ lam T = (girgSampleLaw n d τ).map (mkGirgGraph n d lam T) := by
  rfl

/-- The threshold GIRG law $\mathcal{G}(n, \mathbb{B}^d, \tau, \lambda)$ on `FiniteGraph`. -/
noncomputable def thresholdGirgLaw (n : ℝ) (d : ℕ) (τ lam : ℝ) : Measure FiniteGraph :=
  (poissonListLaw n.toNNReal (vertexLaw d τ)).map (mkThresholdGraph n d lam)

/-- Pushforward representation of `thresholdGirgLaw`. -/
theorem thresholdGirgLaw_eq_map (n : ℝ) (d : ℕ) (τ lam : ℝ) :
    thresholdGirgLaw n d τ lam =
      (poissonListLaw n.toNNReal (vertexLaw d τ)).map (mkThresholdGraph n d lam) := by
  rfl

/-- The torus threshold GIRG law $\mathcal{G}(n, \mathbb{T}^d, \tau, \lambda)$ on `FiniteGraph`. -/
noncomputable def torusThresholdGirgLaw (n : ℝ) (d : ℕ) (τ lam : ℝ) : Measure FiniteGraph :=
  (poissonListLaw n.toNNReal (vertexLaw d τ)).map (mkTorusThresholdGraph n d lam)

/-- Pushforward representation of `torusThresholdGirgLaw`. -/
theorem torusThresholdGirgLaw_eq_map (n : ℝ) (d : ℕ) (τ lam : ℝ) :
    torusThresholdGirgLaw n d τ lam =
      (poissonListLaw n.toNNReal (vertexLaw d τ)).map (mkTorusThresholdGraph n d lam) := by
  rfl

/-- `mkThresholdGraph` is measurable into `FiniteGraph`. -/
@[fun_prop]
theorem measurable_mkThresholdGraph (n : ℝ) (d : ℕ) (lam : ℝ) :
    Measurable (mkThresholdGraph n d lam) := by
  refine measurable_to_countable' fun G ↦ ?_
  rcases G with ⟨m, g⟩
  rw [measurableSet_pointList_iff]
  intro k
  by_cases hk : k = m
  · subst hk
    have hset :
        {x : Fin k → VertexState d | ⟨k, x⟩ ∈ mkThresholdGraph n d lam ⁻¹' {⟨k, g⟩}} =
        ⋂ i : Fin k, ⋂ j : Fin k,
          {x : Fin k → VertexState d | g.Adj i j ↔
            (i ≠ j ∧ dist (x i).1 (x j).1 ≤ thresholdRadius n d lam (x i).2 (x j).2)} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
      constructor
      · intro hG i j
        have hgr : (mkThresholdGraph n d lam ⟨k, x⟩).graph = g := eq_of_heq (by
          cases hG; rfl)
        rw [← hgr]
        rfl
      · intro h
        refine FiniteGraph.ext rfl (heq_of_eq ?_)
        ext i j
        exact (h i j).symm
    rw [hset]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    rw [measurableSet_setOfPred]
    refine Measurable.iff measurable_const (Measurable.and measurable_const ?_)
    have h1 : Measurable fun x : Fin k → VertexState d ↦ dist (x i).1 (x j).1 :=
      continuous_dist.measurable.comp
        ((measurable_fst.comp (measurable_pi_apply i)).prodMk
          (measurable_fst.comp (measurable_pi_apply j)))
    have h2 : Measurable fun x : Fin k → VertexState d ↦
        thresholdRadius n d lam (x i).2 (x j).2 := by
      unfold thresholdRadius
      exact (((measurable_const.mul (measurable_snd.comp (measurable_pi_apply i))).mul
        (measurable_snd.comp (measurable_pi_apply j))).div_const n).pow_const _
    exact measurableSet_setOfPred.mp (measurableSet_le h1 h2)
  · have hemp :
        {x : Fin k → VertexState d | ⟨k, x⟩ ∈ mkThresholdGraph n d lam ⁻¹' {⟨m, g⟩}} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      intro h
      exact hk (congrArg FiniteGraph.numVertices h)
    rw [hemp]
    exact MeasurableSet.empty

/-- `mkTorusThresholdGraph` is measurable into `FiniteGraph`. -/
@[fun_prop]
theorem measurable_mkTorusThresholdGraph (n : ℝ) (d : ℕ) (lam : ℝ) :
    Measurable (mkTorusThresholdGraph n d lam) := by
  refine measurable_to_countable' fun G ↦ ?_
  rcases G with ⟨m, g⟩
  rw [measurableSet_pointList_iff]
  intro k
  by_cases hk : k = m
  · subst hk
    have hset :
        {x : Fin k → VertexState d | ⟨k, x⟩ ∈ mkTorusThresholdGraph n d lam ⁻¹' {⟨k, g⟩}} =
        ⋂ i : Fin k, ⋂ j : Fin k,
          {x : Fin k → VertexState d | g.Adj i j ↔
            (i ≠ j ∧ torusDist (x i).1 (x j).1 ≤ thresholdRadius n d lam (x i).2 (x j).2)} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
      constructor
      · intro hG i j
        have hgr : (mkTorusThresholdGraph n d lam ⟨k, x⟩).graph = g := eq_of_heq (by
          cases hG; rfl)
        rw [← hgr]
        rfl
      · intro h
        refine FiniteGraph.ext rfl (heq_of_eq ?_)
        ext i j
        exact (h i j).symm
    rw [hset]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    rw [measurableSet_setOfPred]
    refine Measurable.iff measurable_const (Measurable.and measurable_const ?_)
    have h1 : Measurable fun x : Fin k → VertexState d ↦ torusDist (x i).1 (x j).1 :=
      measurable_torusDist.comp
        ((measurable_fst.comp (measurable_pi_apply i)).prodMk
          (measurable_fst.comp (measurable_pi_apply j)))
    have h2 : Measurable fun x : Fin k → VertexState d ↦
        thresholdRadius n d lam (x i).2 (x j).2 := by
      unfold thresholdRadius
      exact (((measurable_const.mul (measurable_snd.comp (measurable_pi_apply i))).mul
        (measurable_snd.comp (measurable_pi_apply j))).div_const n).pow_const _
    exact measurableSet_setOfPred.mp (measurableSet_le h1 h2)
  · have hemp :
        {x : Fin k → VertexState d | ⟨k, x⟩ ∈ mkTorusThresholdGraph n d lam ⁻¹' {⟨m, g⟩}} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      intro h
      exact hk (congrArg FiniteGraph.numVertices h)
    rw [hemp]
    exact MeasurableSet.empty

/-- `mkGirgGraph` is measurable into `FiniteGraph`. -/
@[fun_prop]
theorem measurable_mkGirgGraph (n : ℝ) (d : ℕ) (lam T : ℝ) :
    Measurable (mkGirgGraph n d lam T) := by
  refine measurable_to_countable' fun G ↦ ?_
  rcases G with ⟨k, g⟩
  have hpart : mkGirgGraph n d lam T ⁻¹' {⟨k, g⟩} =
      {p : PointList (VertexState d) × (Sym2 ℕ → ℝ) | p.1.1 = k} ∩
        ⋂ i : Fin k, ⋂ j : Fin k,
          {p : PointList (VertexState d) × (Sym2 ℕ → ℝ) |
            g.Adj i j ↔
              (i ≠ j ∧ girgAdj n d lam T
                (if h : p.1.1 = k then p.1.2 (Fin.cast h.symm i) else (0, 0))
                (if h : p.1.1 = k then p.1.2 (Fin.cast h.symm j) else (0, 0))
                (p.2 s(i.1, j.1)))} := by
    ext ⟨⟨m, x⟩, u⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iInter]
    constructor
    · intro hG
      have hm : m = k := congrArg FiniteGraph.numVertices hG
      subst hm
      refine ⟨rfl, fun i j ↦ ?_⟩
      simp only [↓reduceDIte, Fin.cast_refl, id_eq]
      have hgr : (mkGirgGraph n d lam T (⟨m, x⟩, u)).graph = g := eq_of_heq (by cases hG; rfl)
      rw [← hgr]
      rfl
    · rintro ⟨hm, h⟩
      subst hm
      refine FiniteGraph.ext rfl (heq_of_eq ?_)
      ext i j
      have hij := h i j
      simp only [↓reduceDIte, Fin.cast_refl] at hij
      exact hij.symm
  rw [hpart]
  have hlen : Measurable fun p : PointList (VertexState d) × (Sym2 ℕ → ℝ) ↦ p.1.1 :=
    (measurable_from_pointList fun _ ↦ measurable_const).comp measurable_fst
  refine MeasurableSet.inter (hlen (measurableSet_singleton k))
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_)
  have hget (a : Fin k) :
      Measurable (fun p : PointList (VertexState d) × (Sym2 ℕ → ℝ) ↦
        if h : p.1.1 = k then p.1.2 (Fin.cast h.symm a) else (0, 0)) := by
    have h1 : Measurable (fun pts : PointList (VertexState d) ↦
        if h : pts.1 = k then pts.2 (Fin.cast h.symm a) else (0, 0)) := by
      refine measurable_from_pointList fun m ↦ ?_
      by_cases hm : m = k
      · subst hm
        simpa only [↓reduceDIte, Fin.cast_refl, id_eq] using measurable_pi_apply a
      · simpa only [hm, ↓reduceDIte] using measurable_const
    exact h1.comp measurable_fst
  rw [measurableSet_setOfPred]
  refine Measurable.iff measurable_const (Measurable.and measurable_const ?_)
  rw [← measurableSet_setOfPred]
  unfold girgAdj
  split_ifs
  · have hd : Measurable fun p : PointList (VertexState d) × (Sym2 ℕ → ℝ) ↦
        dist (if h : p.1.1 = k then p.1.2 (Fin.cast h.symm i) else (0, 0)).1
          (if h : p.1.1 = k then p.1.2 (Fin.cast h.symm j) else (0, 0)).1 :=
      continuous_dist.measurable.comp
        ((measurable_fst.comp (hget i)).prodMk (measurable_fst.comp (hget j)))
    have hr : Measurable fun p : PointList (VertexState d) × (Sym2 ℕ → ℝ) ↦
        thresholdRadius n d lam
          (if h : p.1.1 = k then p.1.2 (Fin.cast h.symm i) else (0, 0)).2
          (if h : p.1.1 = k then p.1.2 (Fin.cast h.symm j) else (0, 0)).2 := by
      unfold thresholdRadius
      exact (((measurable_const.mul (measurable_snd.comp (hget i))).mul
        (measurable_snd.comp (hget j))).div_const n).pow_const _
    exact measurableSet_le hd hr
  · have hu : Measurable fun p : PointList (VertexState d) × (Sym2 ℕ → ℝ) ↦ p.2 s(i.1, j.1) :=
      (measurable_pi_apply s(i.1, j.1)).comp measurable_snd
    have hp : Measurable fun p : PointList (VertexState d) × (Sym2 ℕ → ℝ) ↦
        temperateEdgeProb n d lam T
          (if h : p.1.1 = k then p.1.2 (Fin.cast h.symm i) else (0, 0))
          (if h : p.1.1 = k then p.1.2 (Fin.cast h.symm j) else (0, 0)) := by
      unfold temperateEdgeProb
      have hdist : Measurable fun p : PointList (VertexState d) × (Sym2 ℕ → ℝ) ↦
          dist (if h : p.1.1 = k then p.1.2 (Fin.cast h.symm i) else (0, 0)).1
            (if h : p.1.1 = k then p.1.2 (Fin.cast h.symm j) else (0, 0)).1 :=
        continuous_dist.measurable.comp
          ((measurable_fst.comp (hget i)).prodMk (measurable_fst.comp (hget j)))
      refine Measurable.ite (hdist (measurableSet_singleton 0)) measurable_const ?_
      exact measurable_const.min
        ((((measurable_const.mul (measurable_snd.comp (hget i))).mul
          (measurable_snd.comp (hget j))).div
          (measurable_const.mul (hdist.pow_const d))).pow_const (1 / T))
    exact measurableSet_lt hu hp

/-- At temperature `T = 0`, `girgGraphLaw` equals `thresholdGirgLaw`. -/
theorem girgGraphLaw_zero (n : ℝ) (d : ℕ) {τ : ℝ} (hτ : 1 < τ) (lam : ℝ) :
    girgGraphLaw n d τ lam 0 = thresholdGirgLaw n d τ lam := by
  let _ := isProbabilityMeasure_vertexLaw d hτ
  unfold girgGraphLaw thresholdGirgLaw girgSampleLaw
  have hfun : mkGirgGraph n d lam 0 = mkThresholdGraph n d lam ∘ Prod.fst := by
    funext ω
    exact mkGirgGraph_zero n d lam ω
  rw [hfun, ← Measure.map_map (measurable_mkThresholdGraph n d lam) measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul]

end Papers.arxiv_2306_09506
