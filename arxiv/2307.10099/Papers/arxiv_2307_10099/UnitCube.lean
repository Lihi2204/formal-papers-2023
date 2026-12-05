module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Matthew Jacobs, Lekha Patel, Anirban
   Bhattacharya, Debdeep Pati, "Memory Efficient And Minimax Distribution Estimation Under
   Wasserstein Distance Using Bayesian Histograms", arXiv:2307.10099,
   https://arxiv.org/abs/2307.10099. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Measurable
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Measure.Restrict

/-! # Unit Cube Metric Space, Regular Grid Cells, and Wasserstein Distance

This module formalizes the foundational metric and measure-theoretic objects from Section 1 and
Section 2 of `arXiv:2307.10099v1` under standard Lean axioms:

- `UnitCube d p`: the half-open unit cube $[0, 1)^d$ equipped with the $\ell^p$ metric (`1 ≤ p`),
  together with `MetricSpace`, `BoundedSpace`, `PolishSpace`, `SecondCountableTopology`,
  `MeasurableSpace`, and `BorelSpace` instances, explicit $\ell^p$ distance formula, and exact
  diameter $d^{1/p}$.
- `GridIdx d b` and `gridCell d p b j`: regular $b^d$ grid index set and half-open grid cells
  $A_{\mathbf{i}, b}$, pairwise disjointness, partition of $[0, 1)^d$, cell centers, measurable
  bin-index lookup `binIndex`, and exact cell diameter $d^{1/p} / b$.
- `unitCubeVolume d p`: the canonical Lebesgue probability measure on $[0, 1)^d$ and its exact
  evaluation $b^{-d}$ on each grid cell.
- `ProbSpace d p` and `wassersteinDist d p v`: Borel probability measures $\mathcal{P}_d$ on
  $[0, 1)^d$ and the Wasserstein-$v$ distance $W_v$, including finiteness, symmetry, triangle
  and reverse triangle inequalities, diameter bound, joint measurability, and coupling infimum.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_10099

open Function MeasureTheory Set
open scoped ENNReal NNReal

/-! ### 1. The half-open unit cube $[0, 1)^d$ with $\ell^p$ metric -/

/-- The half-open unit cube $[0, 1)^d$ equipped with the $\ell^p$ metric structure inherited as a
subtype of `PiLp p (fun _ : Fin d ↦ ℝ)`. -/
@[expose] def UnitCube (d : ℕ) (p : ℝ≥0∞) : Type :=
  {x : PiLp p (fun _ : Fin d ↦ ℝ) // ∀ i : Fin d, WithLp.ofLp x i ∈ Set.Ico (0 : ℝ) 1}

/-- Underlying subtype definition of `UnitCube d p`. -/
theorem unitCube_def (d : ℕ) (p : ℝ≥0∞) :
    UnitCube d p =
      {x : PiLp p (fun _ : Fin d ↦ ℝ) // ∀ i : Fin d, WithLp.ofLp x i ∈ Set.Ico (0 : ℝ) 1} :=
  rfl

/-- Underlying `PiLp` vector of a point in `UnitCube d p`. -/
def UnitCube.val {d : ℕ} {p : ℝ≥0∞} (x : UnitCube d p) : PiLp p (fun _ : Fin d ↦ ℝ) :=
  Subtype.val x

/-- Unapplied definition of `UnitCube.val`. -/
theorem UnitCube.val_def (d : ℕ) (p : ℝ≥0∞) :
    (@UnitCube.val d p) = Subtype.val := by
  rfl

/-- Applying `UnitCube.val` yields `Subtype.val`. -/
@[simp]
theorem UnitCube.val_apply {d : ℕ} {p : ℝ≥0∞} (x : UnitCube d p) :
    x.val = Subtype.val x := by
  rfl

/-- Coordinate projection $x_i \in [0, 1)$ of a point $x \in [0, 1)^d$. -/
def UnitCube.coord {d : ℕ} {p : ℝ≥0∞} (x : UnitCube d p) (i : Fin d) : ℝ :=
  WithLp.ofLp (Subtype.val x) i

/-- Unapplied definition of `UnitCube.coord`. -/
theorem UnitCube.coord_def (d : ℕ) (p : ℝ≥0∞) :
    (@UnitCube.coord d p) =
      fun (x : UnitCube d p) (i : Fin d) ↦ WithLp.ofLp (Subtype.val x) i := by
  rfl

/-- Coordinate projection agrees with `WithLp.ofLp` of the underlying vector. -/
@[simp]
theorem UnitCube.coord_eq_ofLp_val {d : ℕ} {p : ℝ≥0∞} (x : UnitCube d p) (i : Fin d) :
    WithLp.ofLp (Subtype.val x) i = x.coord i := by
  rfl

/-- Coordinate-level extensionality on `UnitCube d p`. -/
@[ext]
theorem UnitCube.ext {d : ℕ} {p : ℝ≥0∞} {x y : UnitCube d p}
    (h : ∀ i : Fin d, x.coord i = y.coord i) : x = y :=
  Subtype.ext (PiLp.ext h)

/-- Each coordinate of $x \in [0, 1)^d$ lies in $[0, 1)$. -/
theorem UnitCube.coord_mem_Ico {d : ℕ} {p : ℝ≥0∞} (x : UnitCube d p) (i : Fin d) :
    x.coord i ∈ Set.Ico (0 : ℝ) 1 :=
  x.2 i

/-- Each coordinate of $x \in [0, 1)^d$ is nonnegative. -/
@[simp]
theorem UnitCube.coord_nonneg {d : ℕ} {p : ℝ≥0∞} (x : UnitCube d p) (i : Fin d) :
    0 ≤ x.coord i :=
  (x.coord_mem_Ico i).1

/-- Each coordinate of $x \in [0, 1)^d$ is strictly less than $1$. -/
theorem UnitCube.coord_lt_one {d : ℕ} {p : ℝ≥0∞} (x : UnitCube d p) (i : Fin d) :
    x.coord i < 1 :=
  (x.coord_mem_Ico i).2

/-- Construct a point of `UnitCube d p` from its coordinate function `Fin d → ℝ`. -/
def UnitCube.mkCoord (d : ℕ) (p : ℝ≥0∞) (c : Fin d → ℝ)
    (hc : ∀ i : Fin d, c i ∈ Set.Ico (0 : ℝ) 1) : UnitCube d p :=
  ⟨WithLp.toLp p c, hc⟩

/-- Unapplied definition of `UnitCube.mkCoord`. -/
theorem UnitCube.mkCoord_def (d : ℕ) (p : ℝ≥0∞) :
    UnitCube.mkCoord d p = fun c hc ↦ ⟨WithLp.toLp p c, hc⟩ := by
  rfl

/-- Coordinate access on `UnitCube.mkCoord`. -/
@[simp]
theorem UnitCube.coord_mkCoord (d : ℕ) (p : ℝ≥0∞) (c : Fin d → ℝ)
    (hc : ∀ i : Fin d, c i ∈ Set.Ico (0 : ℝ) 1) (i : Fin d) :
    (UnitCube.mkCoord d p c hc).coord i = c i := by
  rfl

/-- Underlying `PiLp` vector of `UnitCube.mkCoord`. -/
@[simp]
theorem UnitCube.val_mkCoord (d : ℕ) (p : ℝ≥0∞) (c : Fin d → ℝ)
    (hc : ∀ i : Fin d, c i ∈ Set.Ico (0 : ℝ) 1) :
    Subtype.val (UnitCube.mkCoord d p c hc) = WithLp.toLp p c := by
  rfl

/-- Reconstructing a point of `UnitCube d p` from its coordinates is the identity. -/
@[simp]
theorem UnitCube.mkCoord_coord {d : ℕ} {p : ℝ≥0∞} (x : UnitCube d p) :
    UnitCube.mkCoord d p x.coord x.coord_mem_Ico = x := by
  ext i
  simp

/-- The origin $(0, \dots, 0) \in [0, 1)^d$. -/
def UnitCube.origin (d : ℕ) (p : ℝ≥0∞) : UnitCube d p :=
  UnitCube.mkCoord d p (fun _ ↦ 0) (fun _ ↦ ⟨le_rfl, zero_lt_one⟩)

/-- Unapplied definition of `UnitCube.origin`. -/
theorem UnitCube.origin_def (d : ℕ) (p : ℝ≥0∞) :
    UnitCube.origin d p = UnitCube.mkCoord d p (fun _ ↦ 0) (fun _ ↦ ⟨le_rfl, zero_lt_one⟩) := by
  rfl

/-- Every coordinate of `UnitCube.origin` is zero. -/
@[simp]
theorem UnitCube.coord_origin (d : ℕ) (p : ℝ≥0∞) (i : Fin d) :
    (UnitCube.origin d p).coord i = 0 := by
  rfl

/-- The unit cube $[0, 1)^d$ is nonempty for every dimension $d$. -/
instance instNonemptyUnitCube (d : ℕ) (p : ℝ≥0∞) : Nonempty (UnitCube d p) :=
  ⟨UnitCube.origin d p⟩

/-- Subspace topology on `UnitCube d p`. -/
instance instTopologicalSpaceUnitCube (d : ℕ) (p : ℝ≥0∞) : TopologicalSpace (UnitCube d p) :=
  inferInstanceAs (TopologicalSpace
    {x : PiLp p (fun _ : Fin d ↦ ℝ) // ∀ i : Fin d, WithLp.ofLp x i ∈ Set.Ico (0 : ℝ) 1})

/-- Subtype Borel measurable space on `UnitCube d p`. -/
instance instMeasurableSpaceUnitCube (d : ℕ) (p : ℝ≥0∞) : MeasurableSpace (UnitCube d p) :=
  inferInstanceAs (MeasurableSpace
    {x : PiLp p (fun _ : Fin d ↦ ℝ) // ∀ i : Fin d, WithLp.ofLp x i ∈ Set.Ico (0 : ℝ) 1})

/-- Borel measurable space compatibility on `UnitCube d p`. -/
instance instBorelSpaceUnitCube (d : ℕ) (p : ℝ≥0∞) : BorelSpace (UnitCube d p) :=
  inferInstanceAs (BorelSpace
    {x : PiLp p (fun _ : Fin d ↦ ℝ) // ∀ i : Fin d, WithLp.ofLp x i ∈ Set.Ico (0 : ℝ) 1})

/-- $\ell^p$ metric space structure on `UnitCube d p` (`1 ≤ p`). -/
instance instMetricSpaceUnitCube (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    MetricSpace (UnitCube d p) :=
  inferInstanceAs (MetricSpace
    {x : PiLp p (fun _ : Fin d ↦ ℝ) // ∀ i : Fin d, WithLp.ofLp x i ∈ Set.Ico (0 : ℝ) 1})

/-- Continuity of the inclusion `UnitCube d p → PiLp p (fun _ : Fin d ↦ ℝ)`. -/
theorem UnitCube.continuous_val (d : ℕ) (p : ℝ≥0∞) :
    Continuous (Subtype.val : UnitCube d p → PiLp p (fun _ : Fin d ↦ ℝ)) :=
  continuous_subtype_val

/-- Continuity of coordinate projections on `UnitCube d p`. -/
theorem UnitCube.continuous_coord (d : ℕ) (p : ℝ≥0∞) (i : Fin d) :
    Continuous (fun x : UnitCube d p ↦ x.coord i) :=
  (PiLp.continuous_apply p (fun _ : Fin d ↦ ℝ) i).comp continuous_subtype_val

/-- Measurability of coordinate projections on `UnitCube d p`. -/
theorem UnitCube.measurable_coord (d : ℕ) (p : ℝ≥0∞) (i : Fin d) :
    Measurable (fun x : UnitCube d p ↦ x.coord i) :=
  (UnitCube.continuous_coord d p i).measurable

/-- Distance on `UnitCube d p` equals the ambient `PiLp` distance. -/
theorem UnitCube.dist_eq_subtype_dist (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (x y : UnitCube d p) :
    dist x y = dist (Subtype.val x) (Subtype.val y) :=
  rfl

/-- Extended distance on `UnitCube d p` equals the ambient `PiLp` extended distance. -/
theorem UnitCube.edist_eq_subtype_edist (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (x y : UnitCube d p) :
    edist x y = edist (Subtype.val x) (Subtype.val y) :=
  rfl

private lemma abs_coord_sub_le_one {d : ℕ} {p : ℝ≥0∞} (x y : UnitCube d p) (i : Fin d) :
    |x.coord i - y.coord i| ≤ 1 := by
  rw [abs_sub_le_iff]
  exact ⟨by linarith [x.coord_lt_one i, y.coord_nonneg i],
    by linarith [y.coord_lt_one i, x.coord_nonneg i]⟩

/-- Explicit $\ell^p$ distance formula on $[0, 1)^d$ for $1 \le p < \infty$
(`3notation_defs.tex:6`). -/
theorem UnitCube.dist_eq_sum_rpow (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (x y : UnitCube d p) :
    dist x y = (∑ i : Fin d, |x.coord i - y.coord i| ^ p.toReal) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  rw [UnitCube.dist_eq_subtype_dist, PiLp.dist_eq_sum hp_pos]
  simp only [Real.dist_eq, UnitCube.coord_eq_ofLp_val]

/-- Uniform upper bound $\|x - y\|_p \le d^{1/p}$ on $[0, 1)^d$ for $1 \le p < \infty$. -/
theorem UnitCube.dist_le (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (x y : UnitCube d p) :
    dist x y ≤ (d : ℝ) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  rw [UnitCube.dist_eq_sum_rpow d p hp]
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ?_
    (by positivity)
  calc
    ∑ i : Fin d, |x.coord i - y.coord i| ^ p.toReal
      ≤ ∑ _i : Fin d, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        calc
          |x.coord i - y.coord i| ^ p.toReal ≤ (1 : ℝ) ^ p.toReal :=
            Real.rpow_le_rpow (abs_nonneg _) (abs_coord_sub_le_one x y i) hp_pos.le
          _ = 1 := Real.one_rpow _
    _ = (d : ℝ) := by simp

private lemma UnitCube.dist_le_one_top (d : ℕ) (x y : UnitCube d ∞) :
    dist x y ≤ 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hxy : x = y := UnitCube.ext fun i ↦ Fin.elim0 i
    subst hxy
    simp
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    rw [UnitCube.dist_eq_subtype_dist d ∞, PiLp.dist_eq_iSup]
    exact ciSup_le fun i ↦ by simpa [Real.dist_eq] using abs_coord_sub_le_one x y i

/-- Bounded metric space structure on `UnitCube d p` (`1 ≤ p`). -/
instance instBoundedSpaceUnitCube (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    BoundedSpace (UnitCube d p) := by
  rw [Metric.boundedSpace_iff]
  by_cases hp : p = ∞
  · subst hp
    exact ⟨1, UnitCube.dist_le_one_top d⟩
  · exact ⟨(d : ℝ) ^ (1 / p.toReal), UnitCube.dist_le d p hp⟩

private lemma isGδ_unitCubeSet (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsGδ {x : PiLp p (fun _ : Fin d ↦ ℝ) |
      ∀ i : Fin d, WithLp.ofLp x i ∈ Set.Ico (0 : ℝ) 1} := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have huniv : {x : PiLp p (fun _ : Fin 0 ↦ ℝ) |
        ∀ i : Fin 0, WithLp.ofLp x i ∈ Set.Ico (0 : ℝ) 1} = Set.univ :=
      Set.eq_univ_of_forall fun _ i ↦ Fin.elim0 i
    rw [huniv]
    exact isOpen_univ.isGδ
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    have hset :
        {x : PiLp p (fun _ : Fin d ↦ ℝ) | ∀ i : Fin d, WithLp.ofLp x i ∈ Set.Ico (0 : ℝ) 1} =
          ⋂ i : Fin d, (fun x : PiLp p (fun _ : Fin d ↦ ℝ) ↦ x i) ⁻¹' Set.Ici (0 : ℝ) ∩
            (fun x : PiLp p (fun _ : Fin d ↦ ℝ) ↦ x i) ⁻¹' Set.Iio (1 : ℝ) := by
      ext x
      simp [Set.mem_Ico]
    rw [hset]
    refine IsGδ.iInter fun i ↦ ?_
    have hcont : Continuous (fun x : PiLp p (fun _ : Fin d ↦ ℝ) ↦ x i) :=
      PiLp.continuous_apply p (fun _ : Fin d ↦ ℝ) i
    exact (isClosed_Ici.preimage hcont).isGδ.inter (isOpen_Iio.preimage hcont).isGδ

private lemma polishSpace_piLp (d : ℕ) (p : ℝ≥0∞) :
    PolishSpace (PiLp p (fun _ : Fin d ↦ ℝ)) :=
  (PiLp.homeomorph p (fun _ : Fin d ↦ ℝ)).isClosedEmbedding.polishSpace

/-- Polish space structure on `UnitCube d p` (`1 ≤ p`), obtained as a $G_\delta$ subset of
`PiLp p (fun _ : Fin d ↦ ℝ)`. -/
instance instPolishSpaceUnitCube (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    PolishSpace (UnitCube d p) := by
  have : PolishSpace (PiLp p (fun _ : Fin d ↦ ℝ)) := polishSpace_piLp d p
  exact (isGδ_unitCubeSet d p).polishSpace

/-- Second-countable topology on `UnitCube d p` (`1 ≤ p`). -/
instance instSecondCountableTopologyUnitCube (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    SecondCountableTopology (UnitCube d p) :=
  PolishSpace.toSecondCountableTopology

private lemma dist_const_diff {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (x y : UnitCube d p) {c : ℝ} (hc : 0 ≤ c) (hxy : ∀ l : Fin d, x.coord l - y.coord l = c) :
    dist x y = c * (d : ℝ) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  rw [UnitCube.dist_eq_sum_rpow d p hp]
  have hterm : ∀ l : Fin d, |x.coord l - y.coord l| ^ p.toReal = c ^ p.toReal :=
    fun l ↦ by rw [hxy l, abs_of_nonneg hc]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    Real.mul_rpow (Nat.cast_nonneg d) (Real.rpow_nonneg hc _),
    ← Real.rpow_mul hc, mul_one_div_cancel hp_pos.ne', Real.rpow_one, mul_comm]

/-- Exact diameter of the unit cube $[0, 1)^d$ under $\|\cdot\|_p$ ($1 \le p < \infty$). -/
theorem diam_univ_unitCube (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Metric.diam (Set.univ : Set (UnitCube d p)) = (d : ℝ) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  have hinv_pos : 0 < 1 / p.toReal := one_div_pos.mpr hp_pos
  apply le_antisymm
  · exact Metric.diam_le_of_forall_dist_le (by positivity) fun x _ y _ ↦
      UnitCube.dist_le d p hp x y
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [Nat.cast_zero, Real.zero_rpow hinv_pos.ne']; exact Metric.diam_nonneg
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      let δ : ℝ := min (1 / 2) (ε / (2 * (d : ℝ) ^ (1 / p.toReal)))
      have hdp_pos : 0 < (d : ℝ) ^ (1 / p.toReal) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd) _
      have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
      have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have h1δ_mem : ∀ _i : Fin d, 1 - δ ∈ Set.Ico (0 : ℝ) 1 :=
        fun _ ↦ ⟨by linarith, by linarith⟩
      let xδ : UnitCube d p := UnitCube.mkCoord d p (fun _ ↦ 1 - δ) h1δ_mem
      have hdist : dist xδ (UnitCube.origin d p) = (1 - δ) * (d : ℝ) ^ (1 / p.toReal) :=
        dist_const_diff hp xδ (UnitCube.origin d p) (by linarith) fun _ ↦ by simp [xδ]
      have hle_diam : dist xδ (UnitCube.origin d p) ≤
          Metric.diam (Set.univ : Set (UnitCube d p)) :=
        Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _) (mem_univ _) (mem_univ _)
      have hδ_mul : δ * (d : ℝ) ^ (1 / p.toReal) ≤ ε / 2 := by
        calc
          δ * (d : ℝ) ^ (1 / p.toReal)
            ≤ (ε / (2 * (d : ℝ) ^ (1 / p.toReal))) * (d : ℝ) ^ (1 / p.toReal) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hdp_pos.le
          _ = ε / 2 := by field_simp
      linarith

/-- Extended diameter of the unit cube $[0, 1)^d$ under $\|\cdot\|_p$ ($1 \le p < \infty$). -/
theorem ediam_univ_unitCube (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Metric.ediam (Set.univ : Set (UnitCube d p)) =
      ENNReal.ofReal ((d : ℝ) ^ (1 / p.toReal)) := by
  have hfin : Metric.ediam (Set.univ : Set (UnitCube d p)) ≠ ∞ :=
    (Bornology.IsBounded.all (Set.univ : Set (UnitCube d p))).ediam_ne_top
  rw [← diam_univ_unitCube d p hp, Metric.diam, ENNReal.ofReal_toReal hfin]

/-! ### 2. Regular grid index set $[b]^d$ and half-open grid cells $A_{\mathbf{i}, b}$ -/

/-- The 0-indexed regular grid index set `Fin d → Fin b` of cardinality $b^d$, corresponding
1-to-1 to $[b]^d = \{1, \dots, b\}^d$ via $j_l = i_l - 1$ (`3notation_defs.tex:21`). -/
abbrev GridIdx (d b : ℕ) : Type :=
  Fin d → Fin b

/-- Half-open grid cell $A_{\mathbf{i}, b} = \prod_{l=1}^d [j_l / b, (j_l + 1) / b) \subseteq
[0, 1)^d$ (`3notation_defs.tex:28-30`, `\label{AsetDefinition}`). -/
def gridCell (d : ℕ) (p : ℝ≥0∞) (b : ℕ) (j : GridIdx d b) : Set (UnitCube d p) :=
  {x : UnitCube d p |
    ∀ l : Fin d, x.coord l ∈ Set.Ico ((j l : ℝ) / (b : ℝ)) (((j l : ℝ) + 1) / (b : ℝ))}

/-- Unapplied definition of `gridCell`. -/
theorem gridCell_def (d : ℕ) (p : ℝ≥0∞) (b : ℕ) :
    gridCell d p b = fun j ↦
      {x : UnitCube d p |
        ∀ l : Fin d, x.coord l ∈ Set.Ico ((j l : ℝ) / (b : ℝ)) (((j l : ℝ) + 1) / (b : ℝ))} := by
  rfl

/-- Membership characterization of `gridCell`. -/
@[simp]
theorem mem_gridCell_iff {d : ℕ} {p : ℝ≥0∞} {b : ℕ} {j : GridIdx d b} {x : UnitCube d p} :
    x ∈ gridCell d p b j ↔
      ∀ l : Fin d, x.coord l ∈ Set.Ico ((j l : ℝ) / (b : ℝ)) (((j l : ℝ) + 1) / (b : ℝ)) := by
  rfl

/-- Every regular grid cell $A_{\mathbf{i}, b}$ is Borel measurable in `UnitCube d p`. -/
theorem measurableSet_gridCell (d : ℕ) (p : ℝ≥0∞) (b : ℕ) (j : GridIdx d b) :
    MeasurableSet (gridCell d p b j) := by
  have h : gridCell d p b j = ⋂ l : Fin d, (fun x : UnitCube d p ↦ x.coord l) ⁻¹'
      Set.Ico ((j l : ℝ) / (b : ℝ)) (((j l : ℝ) + 1) / (b : ℝ)) := by ext x; simp [gridCell]
  exact h ▸ MeasurableSet.iInter fun l ↦
    measurableSet_Ico.preimage (UnitCube.measurable_coord d p l)

private lemma gridCellCenter_coord_mem_Ico {d b : ℕ} (hb : 1 ≤ b) (j : GridIdx d b)
    (l : Fin d) :
    ((j l : ℝ) + 1 / 2) / (b : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hjl_lt : ((j l : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (j l).isLt
  refine ⟨div_nonneg (by positivity) hb_pos.le, ?_⟩
  rw [div_lt_one hb_pos]
  linarith

/-- Center point $((j_l + 1/2) / b)_{l=1}^d \in A_{\mathbf{j}, b}$ of a grid cell (`b ≥ 1`). -/
def gridCellCenter (d : ℕ) (p : ℝ≥0∞) (b : ℕ) (hb : 1 ≤ b) (j : GridIdx d b) : UnitCube d p :=
  UnitCube.mkCoord d p (fun l ↦ ((j l : ℝ) + 1 / 2) / (b : ℝ)) (gridCellCenter_coord_mem_Ico hb j)

/-- Unapplied definition of `gridCellCenter`. -/
theorem gridCellCenter_def (d : ℕ) (p : ℝ≥0∞) (b : ℕ) (hb : 1 ≤ b) :
    ∀ j l, (gridCellCenter d p b hb j).coord l = ((j l : ℝ) + 1 / 2) / (b : ℝ) := by
  intro j l
  simp [gridCellCenter]

/-- Coordinate value of `gridCellCenter`. -/
@[simp]
theorem coord_gridCellCenter (d : ℕ) (p : ℝ≥0∞) (b : ℕ) (hb : 1 ≤ b) (j : GridIdx d b)
    (l : Fin d) :
    (gridCellCenter d p b hb j).coord l = ((j l : ℝ) + 1 / 2) / (b : ℝ) := by
  simp [gridCellCenter]

/-- The center of each grid cell belongs to that grid cell. -/
theorem gridCellCenter_mem_gridCell (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b)
    (j : GridIdx d b) :
    gridCellCenter d p b hb j ∈ gridCell d p b j := by
  rw [mem_gridCell_iff]
  intro l
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  simp only [coord_gridCellCenter, Set.mem_Ico]
  exact ⟨div_le_div_of_nonneg_right (by linarith) hb_pos.le,
    div_lt_div_of_pos_right (by linarith) hb_pos⟩

/-- Every grid cell $A_{\mathbf{j}, b}$ (`1 ≤ b`) is nonempty. -/
theorem gridCell_nonempty (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b) (j : GridIdx d b) :
    (gridCell d p b j).Nonempty :=
  ⟨gridCellCenter d p b hb j, gridCellCenter_mem_gridCell d p hb j⟩

/-- Distinct grid cells are pairwise disjoint (`3notation_defs.tex:31`). -/
theorem pairwise_disjoint_gridCell (d : ℕ) (p : ℝ≥0∞) (b : ℕ) :
    Pairwise (Disjoint on gridCell d p b) := by
  intro j₁ j₂ hj
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  apply hj
  ext l
  by_cases hb0 : b = 0
  · exact Fin.elim0 (hb0 ▸ j₁ l)
  · have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb0)
    have h₁ := (mem_gridCell_iff.mp hx₁) l
    have h₂ := (mem_gridCell_iff.mp hx₂) l
    have hlt₁ : (j₁ l : ℝ) < (j₂ l : ℝ) + 1 :=
      (div_lt_div_iff_of_pos_right hb_pos).mp (lt_of_le_of_lt h₁.1 h₂.2)
    have hlt₂ : (j₂ l : ℝ) < (j₁ l : ℝ) + 1 :=
      (div_lt_div_iff_of_pos_right hb_pos).mp (lt_of_le_of_lt h₂.1 h₁.2)
    have hn₁ : (j₁ l : ℕ) < (j₂ l : ℕ) + 1 := by exact_mod_cast hlt₁
    have hn₂ : (j₂ l : ℕ) < (j₁ l : ℕ) + 1 := by exact_mod_cast hlt₂
    omega

private lemma floor_coord_mul_lt {d : ℕ} {p : ℝ≥0∞} {b : ℕ} (hb : 1 ≤ b)
    (x : UnitCube d p) (l : Fin d) :
    ⌊x.coord l * (b : ℝ)⌋₊ < b := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hlt : x.coord l * (b : ℝ) < (b : ℝ) := by
    simpa using mul_lt_mul_of_pos_right (x.coord_lt_one l) hb_pos
  exact (Nat.floor_lt (mul_nonneg (x.coord_nonneg l) hb_pos.le)).mpr hlt

/-- Coordinate bin index $\lfloor x_l b \rfloor \in \mathrm{Fin}\,b$ of $x \in [0, 1)^d$
(`1 ≤ b`). -/
def binIndex (d : ℕ) (p : ℝ≥0∞) (b : ℕ) (hb : 1 ≤ b) (x : UnitCube d p) : GridIdx d b :=
  fun l ↦ ⟨⌊x.coord l * (b : ℝ)⌋₊, floor_coord_mul_lt hb x l⟩

/-- Unapplied definition of `binIndex` on natural-number coordinates. -/
theorem binIndex_def (d : ℕ) (p : ℝ≥0∞) (b : ℕ) (hb : 1 ≤ b) :
    ∀ x l, (binIndex d p b hb x l : ℕ) = ⌊x.coord l * (b : ℝ)⌋₊ := by
  intro x l
  rfl

/-- Natural-number coordinate value of `binIndex`. -/
@[simp]
theorem coe_binIndex_apply (d : ℕ) (p : ℝ≥0∞) (b : ℕ) (hb : 1 ≤ b) (x : UnitCube d p)
    (l : Fin d) :
    (binIndex d p b hb x l : ℕ) = ⌊x.coord l * (b : ℝ)⌋₊ := by
  rfl

/-- A point $x \in [0, 1)^d$ belongs to $A_{\mathbf{j}, b}$ if and only if its bin index equals
$\mathbf{j}$. -/
theorem mem_gridCell_iff_binIndex_eq (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b)
    (x : UnitCube d p) (j : GridIdx d b) :
    x ∈ gridCell d p b j ↔ binIndex d p b hb x = j := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  rw [mem_gridCell_iff]
  constructor
  · intro hx
    ext l
    have hxl := hx l
    rw [Set.mem_Ico, div_le_iff₀ hb_pos, lt_div_iff₀ hb_pos] at hxl
    simp only [coe_binIndex_apply]
    exact (Nat.floor_eq_iff (mul_nonneg (x.coord_nonneg l) hb_pos.le)).mpr hxl
  · rintro rfl l
    rw [Set.mem_Ico, div_le_iff₀ hb_pos, lt_div_iff₀ hb_pos]
    simp only [coe_binIndex_apply]
    have hnn : 0 ≤ x.coord l * (b : ℝ) := mul_nonneg (x.coord_nonneg l) hb_pos.le
    exact ⟨Nat.floor_le hnn, Nat.lt_floor_add_one _⟩

/-- Every point $x \in [0, 1)^d$ belongs to the grid cell indexed by its `binIndex`. -/
theorem mem_gridCell_binIndex (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b) (x : UnitCube d p) :
    x ∈ gridCell d p b (binIndex d p b hb x) :=
  (mem_gridCell_iff_binIndex_eq d p hb x _).mpr rfl

/-- The grid cells $\{A_{\mathbf{j}, b}\}_{\mathbf{j} \in [b]^d}$ cover `[0, 1)^d` (`1 ≤ b`). -/
theorem iUnion_gridCell (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b) :
    (⋃ j : GridIdx d b, gridCell d p b j) = Set.univ :=
  Set.eq_univ_of_forall fun x ↦
    Set.mem_iUnion.mpr ⟨binIndex d p b hb x, mem_gridCell_binIndex d p hb x⟩

/-- The grid-cell map `j ↦ gridCell d p b j` is injective when `1 ≤ b`. -/
theorem gridCell_injective (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b) :
    Function.Injective (gridCell d p b) := by
  intro j₁ j₂ h
  by_contra hj
  obtain ⟨x, hx⟩ := gridCell_nonempty d p hb j₁
  exact Set.disjoint_left.mp (pairwise_disjoint_gridCell d p b hj) hx (h ▸ hx)

/-- `binIndex` is measurable with respect to the discrete measurable structure on
`GridIdx d b`. -/
theorem measurable_binIndex (d : ℕ) (p : ℝ≥0∞) {b : ℕ} (hb : 1 ≤ b) :
    Measurable (binIndex d p b hb) := by
  refine measurable_to_countable' fun j ↦ ?_
  have hpre : binIndex d p b hb ⁻¹' {j} = gridCell d p b j := by
    ext x
    simp [mem_gridCell_iff_binIndex_eq d p hb]
  rw [hpre]
  exact measurableSet_gridCell d p b j

/-- Exact diameter of each grid cell $A_{\mathbf{j}, b}$ (`1 ≤ b`, `1 ≤ p < ∞`), used in
Lemma 1(1) (`appendix.tex:35`). -/
theorem diam_gridCell (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) {b : ℕ} (hb : 1 ≤ b)
    (j : GridIdx d b) :
    Metric.diam (gridCell d p b j) = (d : ℝ) ^ (1 / p.toReal) / (b : ℝ) := by
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  have hinv_pos : 0 < 1 / p.toReal := one_div_pos.mpr hp_pos
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
    rw [UnitCube.dist_eq_sum_rpow d p hp]
    have hbound : ∀ l : Fin d, |x.coord l - y.coord l| ≤ 1 / (b : ℝ) := by
      intro l
      have hxl := (mem_gridCell_iff.mp hx) l
      have hyl := (mem_gridCell_iff.mp hy) l
      rw [Set.mem_Ico] at hxl hyl
      rw [abs_sub_le_iff]
      have hsub : ((j l : ℝ) + 1) / (b : ℝ) - (j l : ℝ) / (b : ℝ) = 1 / (b : ℝ) := by ring
      exact ⟨by linarith [hxl.2, hyl.1], by linarith [hyl.2, hxl.1]⟩
    calc
      (∑ l : Fin d, |x.coord l - y.coord l| ^ p.toReal) ^ (1 / p.toReal)
        ≤ (∑ _l : Fin d, (1 / (b : ℝ)) ^ p.toReal) ^ (1 / p.toReal) := by
          refine Real.rpow_le_rpow
            (Finset.sum_nonneg fun l _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ?_ hinv_pos.le
          exact Finset.sum_le_sum fun l _ ↦
            Real.rpow_le_rpow (abs_nonneg _) (hbound l) hp_pos.le
      _ = (d : ℝ) ^ (1 / p.toReal) / (b : ℝ) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            Real.mul_rpow (Nat.cast_nonneg d) (Real.rpow_nonneg (by positivity) _),
            ← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
            mul_one_div]
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [Nat.cast_zero, Real.zero_rpow hinv_pos.ne', zero_div]
      exact Metric.diam_nonneg
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hdp_pos : 0 < (d : ℝ) ^ (1 / p.toReal) := Real.rpow_pos_of_pos hd_pos _
      let δ : ℝ := min (1 / 2) (ε * (b : ℝ) / (2 * (d : ℝ) ^ (1 / p.toReal)))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (mul_pos hε hb_pos) (by positivity))
      have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hleft_mem_Ico : ∀ l : Fin d, (j l : ℝ) / (b : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
        intro l
        have hjl_lt : (j l : ℝ) < (b : ℝ) := by exact_mod_cast (j l).isLt
        exact ⟨div_nonneg (Nat.cast_nonneg _) hb_pos.le, (div_lt_one hb_pos).mpr hjl_lt⟩
      have hright_mem_Ico : ∀ l : Fin d,
          ((j l : ℝ) + (1 - δ)) / (b : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
        intro l
        have hjl_le : (j l : ℝ) + 1 ≤ (b : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (j l).isLt
        refine ⟨div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (j l)]) hb_pos.le, ?_⟩
        rw [div_lt_one hb_pos]
        linarith
      let x₀ : UnitCube d p := UnitCube.mkCoord d p (fun l ↦ (j l : ℝ) / (b : ℝ)) hleft_mem_Ico
      let xδ : UnitCube d p :=
        UnitCube.mkCoord d p (fun l ↦ ((j l : ℝ) + (1 - δ)) / (b : ℝ)) hright_mem_Ico
      have hx₀ : x₀ ∈ gridCell d p b j := mem_gridCell_iff.mpr fun l ↦
        ⟨le_rfl, div_lt_div_of_pos_right (by linarith) hb_pos⟩
      have hxδ : xδ ∈ gridCell d p b j := mem_gridCell_iff.mpr fun l ↦
        ⟨div_le_div_of_nonneg_right (by linarith) hb_pos.le,
          div_lt_div_of_pos_right (by linarith) hb_pos⟩
      have hdist : dist xδ x₀ = ((1 - δ) / (b : ℝ)) * (d : ℝ) ^ (1 / p.toReal) :=
        dist_const_diff hp xδ x₀ (div_nonneg (by linarith) hb_pos.le) fun l ↦ by
          simp only [xδ, x₀, UnitCube.coord_mkCoord]; ring
      have hle_diam : dist xδ x₀ ≤ Metric.diam (gridCell d p b j) :=
        Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _) hxδ hx₀
      have hδ_mul : (δ / (b : ℝ)) * (d : ℝ) ^ (1 / p.toReal) ≤ ε / 2 := by
        have hle : δ ≤ ε * (b : ℝ) / (2 * (d : ℝ) ^ (1 / p.toReal)) := min_le_right _ _
        calc
          (δ / (b : ℝ)) * (d : ℝ) ^ (1 / p.toReal)
            ≤ ((ε * (b : ℝ) / (2 * (d : ℝ) ^ (1 / p.toReal))) / (b : ℝ)) *
                (d : ℝ) ^ (1 / p.toReal) := by gcongr
          _ = ε / 2 := by field_simp
      have hsplit : ((1 - δ) / (b : ℝ)) * (d : ℝ) ^ (1 / p.toReal) =
          (d : ℝ) ^ (1 / p.toReal) / (b : ℝ) - (δ / (b : ℝ)) * (d : ℝ) ^ (1 / p.toReal) := by
        ring
      linarith

/-- Extended diameter of each grid cell $A_{\mathbf{j}, b}$ (`1 ≤ b`, `1 ≤ p < ∞`). -/
theorem ediam_gridCell (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) {b : ℕ} (hb : 1 ≤ b)
    (j : GridIdx d b) :
    Metric.ediam (gridCell d p b j) =
      ENNReal.ofReal ((d : ℝ) ^ (1 / p.toReal) / (b : ℝ)) := by
  have hfin : Metric.ediam (gridCell d p b j) ≠ ∞ :=
    (Bornology.IsBounded.subset (Bornology.IsBounded.all _) (Set.subset_univ _)).ediam_ne_top
  rw [← diam_gridCell d p hp hb j, Metric.diam, ENNReal.ofReal_toReal hfin]

/-! ### 3. Canonical Lebesgue probability measure on $[0, 1)^d$ -/

/-- The inclusion `UnitCube.val : UnitCube d p → PiLp p (fun _ : Fin d ↦ ℝ)` is a measurable
embedding. -/
theorem measurableEmbedding_unitCubeVal (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    MeasurableEmbedding (@UnitCube.val d p) := by
  rw [UnitCube.val_def]
  exact MeasurableEmbedding.subtype_coe (isGδ_unitCubeSet d p).measurableSet

private def unitIntervalIcoMeasure : Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)

private instance instIsProbabilityMeasureUnitIntervalIco :
    IsProbabilityMeasure unitIntervalIcoMeasure where
  measure_univ := by
    simp [unitIntervalIcoMeasure, Real.volume_Ico]

private lemma toLp_preimage_symm_preimage (d : ℕ) (p : ℝ≥0∞)
    (t : Set (Fin d → ℝ)) :
    (MeasurableEquiv.toLp p (Fin d → ℝ)) ⁻¹'
      ((MeasurableEquiv.toLp p (Fin d → ℝ)).symm ⁻¹' t) = t := by
  ext y; simp

/-- Canonical uniform (Lebesgue) probability measure on $[0, 1)^d$. -/
def unitCubeVolume (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : ProbabilityMeasure (UnitCube d p) :=
  ⟨Measure.comap (@UnitCube.val d p)
    ((Measure.pi fun _ : Fin d ↦ unitIntervalIcoMeasure).map
      (MeasurableEquiv.toLp p (Fin d → ℝ))),
    by
      constructor
      rw [(measurableEmbedding_unitCubeVal d p).comap_apply, Set.image_univ]
      have hrange : Set.range (@UnitCube.val d p) =
          (MeasurableEquiv.toLp p (Fin d → ℝ)).symm ⁻¹'
            Set.pi Set.univ (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1) := by
        ext x; simp [UnitCube.val_def, UnitCube]
      rw [hrange, Measure.map_apply (MeasurableEquiv.toLp p (Fin d → ℝ)).measurable]
      · rw [toLp_preimage_symm_preimage, Measure.pi_pi]
        simp [unitIntervalIcoMeasure, Real.volume_Ico]
      · exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
          (MeasurableEquiv.toLp p (Fin d → ℝ)).symm.measurable⟩

/-- Unapplied definition of `unitCubeVolume` on underlying `Measure`. -/
theorem unitCubeVolume_def (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (unitCubeVolume d p : Measure (UnitCube d p)) =
      Measure.comap (@UnitCube.val d p)
        ((Measure.pi fun _ : Fin d ↦ MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)).map
          (MeasurableEquiv.toLp p (Fin d → ℝ))) := by
  rfl

/-- Evaluation of `unitCubeVolume d p` on any product of coordinate subsets in $[0, 1)^d$. -/
theorem unitCubeVolume_coord_pi (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (s : Fin d → Set ℝ) (hs : ∀ l : Fin d, MeasurableSet (s l)) :
    (unitCubeVolume d p : Measure (UnitCube d p))
        {x : UnitCube d p | ∀ l : Fin d, x.coord l ∈ s l} =
      ∏ l : Fin d, MeasureTheory.volume (s l ∩ Set.Ico (0 : ℝ) 1) := by
  rw [unitCubeVolume_def, (measurableEmbedding_unitCubeVal d p).comap_apply]
  have himg : (@UnitCube.val d p) ''
        {x : UnitCube d p | ∀ l : Fin d, x.coord l ∈ s l} =
      (MeasurableEquiv.toLp p (Fin d → ℝ)).symm ⁻¹'
        Set.pi Set.univ (fun l : Fin d ↦ s l ∩ Set.Ico (0 : ℝ) 1) := by
    ext z
    exact ⟨fun ⟨x, hx, hxz⟩ l _ ↦ hxz ▸ ⟨hx l, x.coord_mem_Ico l⟩,
      fun hz ↦ ⟨⟨z, fun l ↦ (hz l trivial).2⟩, fun l ↦ (hz l trivial).1, rfl⟩⟩
  have hmeas : MeasurableSet
      ((MeasurableEquiv.toLp p (Fin d → ℝ)).symm ⁻¹'
        Set.pi Set.univ (fun l : Fin d ↦ s l ∩ Set.Ico (0 : ℝ) 1)) :=
    (MeasurableSet.univ_pi fun l ↦ (hs l).inter measurableSet_Ico).preimage
      (MeasurableEquiv.toLp p (Fin d → ℝ)).symm.measurable
  rw [himg, Measure.map_apply (MeasurableEquiv.toLp p (Fin d → ℝ)).measurable hmeas,
    toLp_preimage_symm_preimage, Measure.pi_pi]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [Measure.restrict_apply ((hs l).inter measurableSet_Ico), Set.inter_assoc, Set.inter_self]

/-- Exact Lebesgue volume $b^{-d}$ of every regular grid cell $A_{\mathbf{j}, b}$ (`1 ≤ b`). -/
theorem unitCubeVolume_gridCell (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {b : ℕ} (hb : 1 ≤ b)
    (j : GridIdx d b) :
    (unitCubeVolume d p : Measure (UnitCube d p)) (gridCell d p b j) =
      ((b : ℝ≥0∞) ^ d)⁻¹ := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  rw [gridCell_def, unitCubeVolume_coord_pi d p _ (fun _ ↦ measurableSet_Ico)]
  have hfactor : ∀ l : Fin d,
      MeasureTheory.volume
        (Set.Ico ((j l : ℝ) / (b : ℝ)) (((j l : ℝ) + 1) / (b : ℝ)) ∩ Set.Ico (0 : ℝ) 1) =
        (b : ℝ≥0∞)⁻¹ := by
    intro l
    have hsub : Set.Ico ((j l : ℝ) / (b : ℝ)) (((j l : ℝ) + 1) / (b : ℝ)) ⊆
        Set.Ico (0 : ℝ) 1 := by
      intro t ht
      rw [Set.mem_Ico] at ht ⊢
      have hjl_le : (j l : ℝ) + 1 ≤ (b : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (j l).isLt
      have hup : ((j l : ℝ) + 1) / (b : ℝ) ≤ 1 := (div_le_one hb_pos).mpr hjl_le
      exact ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hb_pos.le) ht.1, lt_of_lt_of_le ht.2 hup⟩
    rw [Set.inter_eq_left.mpr hsub, Real.volume_Ico]
    have hdiff : ((j l : ℝ) + 1) / (b : ℝ) - (j l : ℝ) / (b : ℝ) = (b : ℝ)⁻¹ := by ring
    rw [hdiff, ENNReal.ofReal_inv_of_pos hb_pos, ENNReal.ofReal_natCast]
  simp_rw [hfactor]
  rw [Finset.prod_const, Finset.card_fin, ENNReal.inv_pow]

/-- Real-valued Lebesgue volume $b^{-d}$ of every regular grid cell $A_{\mathbf{j}, b}$
(`1 ≤ b`). -/
theorem unitCubeVolume_real_gridCell (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {b : ℕ} (hb : 1 ≤ b)
    (j : GridIdx d b) :
    (unitCubeVolume d p : Measure (UnitCube d p)).real (gridCell d p b j) =
      ((b : ℝ) ^ d)⁻¹ := by
  rw [Measure.real, unitCubeVolume_gridCell d p hb j, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_natCast]

/-! ### 4. Borel probability space $\mathcal{P}_d$ and Wasserstein-$v$ distance $W_v$ -/

/-- Space $\mathcal{P}_d$ of Borel probability measures on $[0, 1)^d$
(`3notation_defs.tex:10`, `\label{def: prob space}`). -/
abbrev ProbSpace (d : ℕ) (p : ℝ≥0∞) : Type :=
  MeasureTheory.ProbabilityMeasure (UnitCube d p)

/-- Wasserstein-$v$ distance $W_v(\mu, \nu)$ on $\mathcal{P}_d$ with respect to the $\ell^p$
metric on $[0, 1)^d$ (`1introduction.tex:8`, `3notation_defs.tex:12-17`). -/
def wassersteinDist (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : ℝ) (μ ν : ProbSpace d p) : ℝ :=
  (TauCeti.wassersteinEDist (ENNReal.ofReal v)
    (μ : Measure (UnitCube d p)) (ν : Measure (UnitCube d p))).toReal

/-- Definition of `wassersteinDist`. -/
theorem wassersteinDist_def (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : ℝ)
    (μ ν : ProbSpace d p) :
    wassersteinDist d p v μ ν =
      (TauCeti.wassersteinEDist (ENNReal.ofReal v)
        (μ : Measure (UnitCube d p)) (ν : Measure (UnitCube d p))).toReal := by
  rfl

/-- Wasserstein distance is nonnegative. -/
@[simp]
theorem wassersteinDist_nonneg (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : ℝ)
    (μ ν : ProbSpace d p) :
    0 ≤ wassersteinDist d p v μ ν := by
  rw [wassersteinDist_def]
  exact ENNReal.toReal_nonneg

private lemma measurable_edist_unitCube (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Measurable (fun z : UnitCube d p × UnitCube d p ↦ edist z.1 z.2) :=
  continuous_edist.measurable

/-- On the bounded metric space `UnitCube d p`, the extended Wasserstein distance between any two
probability measures is finite for every $v \in \mathbb{R}$. -/
theorem wassersteinEDist_unitCube_ne_top (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : ℝ)
    (μ ν : ProbSpace d p) :
    TauCeti.wassersteinEDist (ENNReal.ofReal v)
      (μ : Measure (UnitCube d p)) (ν : Measure (UnitCube d p)) ≠ ∞ := by
  have hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal v) (μ : Measure (UnitCube d p)) :=
    TauCeti.hasFiniteMoment_of_boundedSpace (μ : Measure (UnitCube d p))
  have hν : TauCeti.HasFiniteMoment (ENNReal.ofReal v) (ν : Measure (UnitCube d p)) :=
    TauCeti.hasFiniteMoment_of_boundedSpace (ν : Measure (UnitCube d p))
  exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    (measurable_edist_unitCube d p) hμ).mp hν

/-- Coercing `wassersteinDist` back to `ℝ≥0∞` recovers `TauCeti.wassersteinEDist`. -/
@[simp]
theorem ofReal_wassersteinDist (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : ℝ)
    (μ ν : ProbSpace d p) :
    ENNReal.ofReal (wassersteinDist d p v μ ν) =
      TauCeti.wassersteinEDist (ENNReal.ofReal v)
        (μ : Measure (UnitCube d p)) (ν : Measure (UnitCube d p)) := by
  rw [wassersteinDist_def]
  exact ENNReal.ofReal_toReal (wassersteinEDist_unitCube_ne_top d p v μ ν)

/-- Wasserstein distance from any probability measure to itself is zero. -/
@[simp]
theorem wassersteinDist_self (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {v : ℝ} (_hv : 0 ≤ v)
    (μ : ProbSpace d p) :
    wassersteinDist d p v μ μ = 0 := by
  rw [wassersteinDist_def,
    TauCeti.wassersteinEDist_self_of_measurable_edist (measurable_edist_unitCube d p),
    ENNReal.toReal_zero]

/-- Symmetry of $W_v$ on $\mathcal{P}_d$. -/
theorem wassersteinDist_comm (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : ℝ)
    (μ ν : ProbSpace d p) :
    wassersteinDist d p v μ ν = wassersteinDist d p v ν μ := by
  rw [wassersteinDist_def, wassersteinDist_def,
    TauCeti.wassersteinEDist_comm (measurable_edist_unitCube d p)]

/-- Identity of indiscernibles for $W_v$ ($v > 0$) on $\mathcal{P}_d$. -/
theorem wassersteinDist_eq_zero_iff (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {v : ℝ} (hv : 0 < v)
    (μ ν : ProbSpace d p) :
    wassersteinDist d p v μ ν = 0 ↔ μ = ν := by
  have hv0 : ENNReal.ofReal v ≠ 0 := (ENNReal.ofReal_pos.mpr hv).ne'
  rw [wassersteinDist_def, ENNReal.toReal_eq_zero_iff,
    or_iff_left (wassersteinEDist_unitCube_ne_top d p v μ ν),
    TauCeti.wassersteinEDist_eq_zero_iff hv0 ENNReal.ofReal_ne_top]
  exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩

/-- Triangle inequality for $W_v$ ($1 \le v$) on $\mathcal{P}_d$. -/
theorem wassersteinDist_triangle (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {v : ℝ} (hv : 1 ≤ v)
    (μ ν ρ : ProbSpace d p) :
    wassersteinDist d p v μ ρ ≤ wassersteinDist d p v μ ν + wassersteinDist d p v ν ρ := by
  have hv1 : 1 ≤ ENNReal.ofReal v := by simpa using ENNReal.ofReal_le_ofReal hv
  have htri := TauCeti.wassersteinEDist_triangle (measurable_edist_unitCube d p) hv1
    (μ : Measure (UnitCube d p)) (ν : Measure (UnitCube d p)) (ρ : Measure (UnitCube d p))
  rw [wassersteinDist_def, wassersteinDist_def, wassersteinDist_def,
    ← ENNReal.toReal_add (wassersteinEDist_unitCube_ne_top d p v μ ν)
      (wassersteinEDist_unitCube_ne_top d p v ν ρ)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨wassersteinEDist_unitCube_ne_top d p v μ ν,
      wassersteinEDist_unitCube_ne_top d p v ν ρ⟩) htri

/-- Reverse triangle inequality $|W_v(\mu, \rho) - W_v(\nu, \rho)| \le W_v(\mu, \nu)$ ($1 \le v$),
used in Section 4.3 Eqs. (4.2)–(4.3) (`5mem_eff.tex:29-37`). -/
theorem abs_wassersteinDist_sub_le (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {v : ℝ} (hv : 1 ≤ v)
    (μ ν ρ : ProbSpace d p) :
    |wassersteinDist d p v μ ρ - wassersteinDist d p v ν ρ| ≤ wassersteinDist d p v μ ν :=
  abs_sub_le_iff.mpr ⟨by linarith [wassersteinDist_triangle d p hv μ ν ρ],
    by linarith [wassersteinDist_triangle d p hv ν μ ρ, wassersteinDist_comm d p v ν μ]⟩

/-- Diameter upper bound $W_v(\mu, \nu) \le d^{1/p}$ on $\mathcal{P}_d$ (`1 ≤ p < ∞`, `1 ≤ v`). -/
theorem wassersteinDist_le_diam (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {v : ℝ} (hv : 1 ≤ v) (μ ν : ProbSpace d p) :
    wassersteinDist d p v μ ν ≤ (d : ℝ) ^ (1 / p.toReal) := by
  have hv_pos : 0 < v := zero_lt_one.trans_le hv
  have hv0 : ENNReal.ofReal v ≠ 0 := (ENNReal.ofReal_pos.mpr hv_pos).ne'
  let π := (μ : Measure (UnitCube d p)).prod (ν : Measure (UnitCube d p))
  have hpi : TauCeti.IsCoupling π (μ : Measure _) (ν : Measure _) :=
    ⟨Measure.fst_prod, Measure.snd_prod⟩
  have hle := TauCeti.wassersteinEDist_rpow_le_lintegral (measurable_edist_unitCube d p)
    hv0 ENNReal.ofReal_ne_top hpi
  rw [ENNReal.toReal_ofReal hv_pos.le] at hle
  have hbound : ∫⁻ z, edist z.1 z.2 ^ v ∂π ≤
      ENNReal.ofReal ((d : ℝ) ^ (1 / p.toReal)) ^ v := by
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal ((d : ℝ) ^ (1 / p.toReal)) ^ v)
      fun z ↦ ENNReal.rpow_le_rpow ?_ hv_pos.le).trans_eq (by simp [π])
    exact edist_dist z.1 z.2 ▸ ENNReal.ofReal_le_ofReal (UnitCube.dist_le d p hp z.1 z.2)
  have hinv := ENNReal.rpow_le_rpow (hle.trans hbound) (inv_nonneg.mpr hv_pos.le)
  rw [ENNReal.rpow_rpow_inv hv_pos.ne', ENNReal.rpow_rpow_inv hv_pos.ne'] at hinv
  rw [wassersteinDist_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hinv).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Joint Giry measurability of $(\mu, \nu) \mapsto W_v(\mu, \nu)$ on $\mathcal{P}_d \times
\mathcal{P}_d$. -/
theorem measurable_wassersteinDist (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : ℝ) :
    Measurable (fun q : ProbSpace d p × ProbSpace d p ↦ wassersteinDist d p v q.1 q.2) := by
  have h : (fun q : ProbSpace d p × ProbSpace d p ↦ wassersteinDist d p v q.1 q.2) =
      fun q : ProbSpace d p × ProbSpace d p ↦
        (TauCeti.wassersteinEDist (ENNReal.ofReal v) q.1.toMeasure q.2.toMeasure).toReal := by
    ext q
    exact wassersteinDist_def d p v q.1 q.2
  rw [h]
  exact (TauCeti.measurable_wassersteinEDist
    (X := UnitCube d p) (ENNReal.ofReal v)).ennreal_toReal

/-- Primal Kantorovich coupling infimum representation of $W_v(\mu, \nu)^v$
(`1introduction.tex:8`, `\label{wassersteinDef}`):
$W_v(\mu, \nu)^v = \inf_{\pi \in \mathcal{M}(\mu, \nu)} \int d(x, y)^v \, d\pi(x, y)$. -/
theorem wassersteinDist_rpow_eq_inf_coupling (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {v : ℝ} (hv : 1 ≤ v) (μ ν : ProbSpace d p) :
    ENNReal.ofReal (wassersteinDist d p v μ ν ^ v) =
      TauCeti.transportCost (fun z : UnitCube d p × UnitCube d p ↦ edist z.1 z.2 ^ v)
        (μ : Measure (UnitCube d p)) (ν : Measure (UnitCube d p)) := by
  have hv_pos : 0 < v := zero_lt_one.trans_le hv
  have hv0 : ENNReal.ofReal v ≠ 0 := (ENNReal.ofReal_pos.mpr hv_pos).ne'
  rw [← ENNReal.ofReal_rpow_of_nonneg (wassersteinDist_nonneg d p v μ ν) hv_pos.le,
    ofReal_wassersteinDist]
  simpa [ENNReal.toReal_ofReal hv_pos.le] using
    TauCeti.wassersteinEDist_rpow_eq_transportCost (measurable_edist_unitCube d p)
      hv0 ENNReal.ofReal_ne_top (μ : Measure (UnitCube d p)) (ν : Measure (UnitCube d p))

/-- Real-valued coupling infimum representation of $W_v(\mu, \nu)^v$ (`1introduction.tex:8`). -/
theorem wassersteinDist_rpow_eq_toReal_transportCost (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {v : ℝ} (hv : 1 ≤ v) (μ ν : ProbSpace d p) :
    wassersteinDist d p v μ ν ^ v =
      (TauCeti.transportCost (fun z : UnitCube d p × UnitCube d p ↦ edist z.1 z.2 ^ v)
        (μ : Measure (UnitCube d p)) (ν : Measure (UnitCube d p))).toReal := by
  rw [← wassersteinDist_rpow_eq_inf_coupling d p hv μ ν,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (wassersteinDist_nonneg d p v μ ν) _)]

end Papers.arxiv_2307_10099
