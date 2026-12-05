module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tigran Bakaryan, Yuliang Gu, Naira
   Hovakimyan, Tarek Abdelzaher, Christian Lebiere, "Multi-population opinion dynamics model",
   arXiv:2311.16986 (v2), https://arxiv.org/abs/2311.16986v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.FilippovSignum
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Opinion State Space, Profile Extrema, Piecewise Continuity, and Filippov Convexification

This module establishes the foundational state-space geometry, piecewise-continuous cutoff
regularity, and Filippov differential inclusion framework for Bakaryan, Gu, Hovakimyan,
Abdelzaher, and Lebiere, *Multi-population opinion dynamics model* (`arXiv:2311.16986v2`), under
standard Lean axioms:

1. **Opinion state space and extremal hull geometry**: $\Omega = [-1, 1]$ (`opinionSpace`),
   $\Omega^N$ (`opinionCube`), $d(x, y) = |x - y|$ (`opinionDist`), extrema `sMin` and `sMax`,
   `1`-Lipschitz regularity, and $y \in \mathrm{conv}\{X^1, \dots, X^N\} \iff s_{\min}(X) \le y
   \le s_{\max}(X)$ (`mem_convexHull_range_iff_Icc_sMin_sMax`).
2. **Piecewise continuity (`IsPiecewiseContinuous`)**: measurability, compact norm bounds, and
   almost-everywhere continuity, 2D bounded-confidence cutoff regularity, and a negative witness.
3. **Filippov essential convexification and Marchaud regularity**: `filippovConvexification`,
   singleton collapse at continuity points, vanishing-perturbation stability, and
   `isMarchaudMap_filippovConvexification`.
4. **Autonomous and non-autonomous Filippov solutions on $\mathbb{R}^N$**: `IsFilippovSolution`,
   `timeAugmentedField`, `IsNonautFilippovSolution`, and equivalence for time-independent fields.

## Main declarations

- `Papers.arxiv_2311_16986.opinionSpace`, `Papers.arxiv_2311_16986.opinionCube`,
  `Papers.arxiv_2311_16986.opinionDist`, `Papers.arxiv_2311_16986.sMin`,
  `Papers.arxiv_2311_16986.sMax`,
  `Papers.arxiv_2311_16986.mem_convexHull_range_iff_Icc_sMin_sMax`.
- `Papers.arxiv_2311_16986.IsPiecewiseContinuous`,
  `Papers.arxiv_2311_16986.isPiecewiseContinuous_cutoff_of_continuous`,
  `Papers.arxiv_2311_16986.not_isPiecewiseContinuous_indicator_ratRange`.
- `Papers.arxiv_2311_16986.filippovConvexification`,
  `Papers.arxiv_2311_16986.isMarchaudMap_filippovConvexification`.
- `Papers.arxiv_2311_16986.IsFilippovSolution`,
  `Papers.arxiv_2311_16986.IsNonautFilippovSolution`,
  `Papers.arxiv_2311_16986.isNonautFilippovSolution_const_iff`.

## Source correspondence

- `Multi-population-v2.tex`, Section 2:
  - `\eqref{l1}`, lines 309--318 and 379--385: `opinionSpace`, `opinionCube`, `opinionDist`,
    `sMin`, `sMax`, `mem_convexHull_range_iff_Icc_sMin_sMax`, `mem_opinionCube_iff_sMin_sMax`.
  - Proposition 2.2 (`\label{pro-well-pose-ODE}`, citing Filippov `\cite{Fillipov}`):
    `IsPiecewiseContinuous`, `isPiecewiseContinuous_cutoff_of_continuous`,
    `filippovConvexification`, `isMarchaudMap_filippovConvexification`, `IsFilippovSolution`,
    `IsNonautFilippovSolution`.

## Formalization Notes

None for Section 2. Discontinuous bounded-confidence kernels are interpreted via
Filippov differential inclusions as cited in Proposition 2.2 (`\cite{Fillipov}`).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2311_16986

/-! ## 1. Opinion State Space, Metric, and Profile Extrema -/

/-- Scalar opinion state space $\Omega = [-1, 1]$. -/
abbrev opinionSpace : Set ℝ := Set.Icc (-1) 1

/-- Collective $N$-agent opinion hypercube $\Omega^N = [-1, 1]^N$. -/
abbrev opinionCube (N : ℕ) : Set (Fin N → ℝ) := {X | ∀ i, X i ∈ opinionSpace}

/-- Membership characterization for `opinionCube N`. -/
@[grind =]
theorem mem_opinionCube_iff {N : ℕ} {X : Fin N → ℝ} :
    X ∈ opinionCube N ↔ ∀ i, X i ∈ opinionSpace :=
  Iff.rfl

/-- Pairwise $L^1$ opinion distance $d(x, y) = |x - y|$ on $\mathbb{R}$. -/
def opinionDist (x y : ℝ) : ℝ := |x - y|

theorem opinionDist_def (x y : ℝ) : opinionDist x y = |x - y| := by rfl

@[simp, grind =]
theorem opinionDist_self (x : ℝ) : opinionDist x x = 0 := by simp [opinionDist]

/-- Symmetry of pairwise opinion distance. -/
theorem opinionDist_comm (x y : ℝ) : opinionDist x y = opinionDist y x := abs_sub_comm x y

/-- Nonnegativity of pairwise opinion distance. -/
theorem opinionDist_nonneg (x y : ℝ) : 0 ≤ opinionDist x y := abs_nonneg (x - y)

/-- Agreement of `opinionDist` with the standard Euclidean distance on `ℝ`. -/
theorem opinionDist_eq_dist (x y : ℝ) : opinionDist x y = dist x y := (Real.dist_eq x y).symm

/-- Triangle inequality for `opinionDist`. -/
theorem opinionDist_triangle (x y z : ℝ) :
    opinionDist x z ≤ opinionDist x y + opinionDist y z := by
  simpa only [opinionDist_eq_dist] using dist_triangle x y z

section Extrema

variable {N : ℕ} [NeZero N]

/-- Minimum opinion $s_{\min}(X) = \min_{1 \le i \le N} X^i$ of an $N$-agent profile. -/
def sMin (X : Fin N → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty X

/-- Maximum opinion $s_{\max}(X) = \max_{1 \le i \le N} X^i$ of an $N$-agent profile. -/
def sMax (X : Fin N → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty X

theorem sMin_def (X : Fin N → ℝ) : sMin X = Finset.univ.inf' Finset.univ_nonempty X := by rfl

theorem sMax_def (X : Fin N → ℝ) : sMax X = Finset.univ.sup' Finset.univ_nonempty X := by rfl

/-- Every agent's opinion is bounded below by `sMin X`. -/
theorem sMin_le (X : Fin N → ℝ) (i : Fin N) : sMin X ≤ X i :=
  Finset.inf'_le X (Finset.mem_univ i)

/-- Every agent's opinion is bounded above by `sMax X`. -/
theorem le_sMax (X : Fin N → ℝ) (i : Fin N) : X i ≤ sMax X :=
  Finset.le_sup' X (Finset.mem_univ i)

@[simp, grind =]
theorem le_sMin_iff {c : ℝ} {X : Fin N → ℝ} : c ≤ sMin X ↔ ∀ i, c ≤ X i := by
  simp [sMin]

@[simp, grind =]
theorem sMax_le_iff {X : Fin N → ℝ} {c : ℝ} : sMax X ≤ c ↔ ∀ i, X i ≤ c := by
  simp [sMax]

/-- The minimum opinion does not exceed the maximum opinion. -/
theorem sMin_le_sMax (X : Fin N → ℝ) : sMin X ≤ sMax X :=
  (sMin_le X ⟨0, NeZero.pos N⟩).trans (le_sMax X ⟨0, NeZero.pos N⟩)

/-- At least one agent attains `sMin X`. -/
theorem exists_eq_sMin (X : Fin N → ℝ) : ∃ i : Fin N, X i = sMin X := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty X
  exact ⟨i, hi.symm⟩

/-- At least one agent attains `sMax X`. -/
theorem exists_eq_sMax (X : Fin N → ℝ) : ∃ i : Fin N, X i = sMax X := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty X
  exact ⟨i, hi.symm⟩

/-- Duality between `sMax` and `sMin` under profile negation. -/
theorem sMax_neg (X : Fin N → ℝ) : sMax (-X) = -sMin X := by
  refine le_antisymm (sMax_le_iff.mpr fun i ↦ neg_le_neg (sMin_le X i)) ?_
  obtain ⟨j, hj⟩ := exists_eq_sMin X
  calc -sMin X = (-X) j := by simp [hj]
    _ ≤ sMax (-X) := le_sMax (-X) j

/-- Exact characterization of the convex hull of an $N$-agent profile in $\mathbb{R}$:
$y \in \mathrm{conv}\{X^1, \dots, X^N\} \iff s_{\min}(X) \le y \le s_{\max}(X)$. -/
theorem mem_convexHull_range_iff_Icc_sMin_sMax (X : Fin N → ℝ) (y : ℝ) :
    y ∈ convexHull ℝ (Set.range X) ↔ y ∈ Set.Icc (sMin X) (sMax X) := by
  constructor
  · exact fun hy ↦ convexHull_min (by rintro _ ⟨i, rfl⟩; exact ⟨sMin_le X i, le_sMax X i⟩)
      (convex_Icc (sMin X) (sMax X)) hy
  · rintro ⟨hy_min, hy_max⟩
    obtain ⟨i_min, hi_min⟩ := exists_eq_sMin X
    obtain ⟨i_max, hi_max⟩ := exists_eq_sMax X
    have hmin_mem : sMin X ∈ convexHull ℝ (Set.range X) :=
      subset_convexHull ℝ (Set.range X) ⟨i_min, hi_min⟩
    have hmax_mem : sMax X ∈ convexHull ℝ (Set.range X) :=
      subset_convexHull ℝ (Set.range X) ⟨i_max, hi_max⟩
    rcases eq_or_lt_of_le (sMin_le_sMax X) with heq | hlt
    · rwa [le_antisymm (hy_max.trans heq.symm.le) hy_min]
    · have hsub : 0 < sMax X - sMin X := sub_pos.mpr hlt
      let θ : ℝ := (y - sMin X) / (sMax X - sMin X)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hy_min) hsub.le
      have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hsub).mpr (by linarith))
      have hcomb : (1 - θ) • sMin X + θ • sMax X = y := by
        dsimp only [θ]; simp only [smul_eq_mul]; field_simp [hsub.ne']; ring
      rw [← hcomb]
      exact (convex_convexHull ℝ (Set.range X)) hmin_mem hmax_mem hθ1 hθ0 (by ring)

/-- An $N$-agent profile lies in $\Omega^N$ iff $-1 \le s_{\min}(X)$ and $s_{\max}(X) \le 1$. -/
theorem mem_opinionCube_iff_sMin_sMax {X : Fin N → ℝ} :
    X ∈ opinionCube N ↔ -1 ≤ sMin X ∧ sMax X ≤ 1 := by
  simp only [mem_opinionCube_iff, opinionSpace, Set.mem_Icc, le_sMin_iff, sMax_le_iff, forall_and]

/-- `sMin` is `1`-Lipschitz on `Fin N → ℝ` with respect to the supremum distance. -/
theorem lipschitzWith_sMin : LipschitzWith 1 (sMin (N := N)) := by
  refine LipschitzWith.of_le_add fun X Y ↦ ?_
  obtain ⟨j, hj⟩ := exists_eq_sMin Y
  have h := dist_le_pi_dist X Y j; rw [Real.dist_eq] at h
  linarith [sMin_le X j, (abs_le.mp h).2, hj]

/-- `sMax` is `1`-Lipschitz on `Fin N → ℝ` with respect to the supremum distance. -/
theorem lipschitzWith_sMax : LipschitzWith 1 (sMax (N := N)) := by
  refine LipschitzWith.of_le_add fun X Y ↦ ?_
  obtain ⟨i, hi⟩ := exists_eq_sMax X
  have h := dist_le_pi_dist X Y i; rw [Real.dist_eq] at h
  linarith [le_sMax Y i, (abs_le.mp h).2, hi]

end Extrema

/-! ## 2. Piecewise Continuity -/

section PiecewiseContinuous

/-- A function `f : X → Y` is *piecewise continuous* with respect to `volume` if it is Borel
measurable, bounded in norm on every compact subset of `X`, and continuous almost everywhere. -/
def IsPiecewiseContinuous {X Y : Type*} [TopologicalSpace X] [MeasureSpace X]
    [NormedAddCommGroup Y] [MeasurableSpace Y] (f : X → Y) : Prop :=
  Measurable f ∧ (∀ K : Set X, IsCompact K → ∃ M : ℝ, ∀ x ∈ K, ‖f x‖ ≤ M) ∧
    ∀ᵐ x ∂volume, ContinuousAt f x

theorem isPiecewiseContinuous_def {X Y : Type*} [TopologicalSpace X] [MeasureSpace X]
    [NormedAddCommGroup Y] [MeasurableSpace Y] (f : X → Y) :
    IsPiecewiseContinuous f =
      (Measurable f ∧ (∀ K : Set X, IsCompact K → ∃ M : ℝ, ∀ x ∈ K, ‖f x‖ ≤ M) ∧
        ∀ᵐ x ∂volume, ContinuousAt f x) := by rfl

@[simp, grind =]
theorem isPiecewiseContinuous_iff {X Y : Type*} [TopologicalSpace X] [MeasureSpace X]
    [NormedAddCommGroup Y] [MeasurableSpace Y] {f : X → Y} :
    IsPiecewiseContinuous f ↔
      Measurable f ∧ (∀ K : Set X, IsCompact K → ∃ M : ℝ, ∀ x ∈ K, ‖f x‖ ≤ M) ∧
        ∀ᵐ x ∂volume, ContinuousAt f x :=
  Iff.rfl

/-- Every continuous map into a Borel normed space is piecewise continuous. -/
theorem isPiecewiseContinuous_of_continuous {X Y : Type*} [TopologicalSpace X] [MeasureSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} (hf : Continuous f) : IsPiecewiseContinuous f :=
  ⟨hf.measurable, fun _ hK ↦ hK.exists_bound_of_continuousOn hf.continuousOn,
    Eventually.of_forall fun _ ↦ hf.continuousAt⟩

/-- Every locally Lipschitz map into a Borel normed space is piecewise continuous. -/
theorem isPiecewiseContinuous_of_locallyLipschitz {X Y : Type*} [PseudoMetricSpace X]
    [MeasureSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup Y] [MeasurableSpace Y]
    [BorelSpace Y] {f : X → Y} (hf : LocallyLipschitz f) : IsPiecewiseContinuous f :=
  isPiecewiseContinuous_of_continuous hf.continuous

/-- Scalar multiplication preserves piecewise continuity. -/
theorem IsPiecewiseContinuous.const_smul {X : Type*} [TopologicalSpace X] [MeasureSpace X]
    {f : X → ℝ} (hf : IsPiecewiseContinuous f) (c : ℝ) :
    IsPiecewiseContinuous (fun x ↦ c * f x) := by
  refine ⟨measurable_const.mul hf.1, fun K hK ↦ ?_,
    hf.2.2.mono fun _ hx ↦ continuousAt_const.mul hx⟩
  obtain ⟨M, hM⟩ := hf.2.1 K hK
  exact ⟨|c| * max M 0, fun x hx ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left M 0)) (abs_nonneg c)⟩

/-- Pointwise addition preserves piecewise continuity. -/
theorem IsPiecewiseContinuous.add {X : Type*} [TopologicalSpace X] [MeasureSpace X]
    {f g : X → ℝ} (hf : IsPiecewiseContinuous f) (hg : IsPiecewiseContinuous g) :
    IsPiecewiseContinuous (fun x ↦ f x + g x) := by
  refine ⟨hf.1.add hg.1, fun K hK ↦ ?_, ?_⟩
  · obtain ⟨Mf, hMf⟩ := hf.2.1 K hK; obtain ⟨Mg, hMg⟩ := hg.2.1 K hK
    exact ⟨Mf + Mg, fun x hx ↦ (norm_add_le _ _).trans (add_le_add (hMf x hx) (hMg x hx))⟩
  · filter_upwards [hf.2.2, hg.2.2] with _ hfx hgx; exact hfx.add hgx

private lemma volume_abs_sub_eq_zero (ε : ℝ) :
    volume {p : ℝ × ℝ | |p.1 - p.2| = ε} = 0 := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1 - p.2| = ε}
  have hS_closed : IsClosed S :=
    isClosed_eq (continuous_abs.comp (continuous_fst.sub continuous_snd)) continuous_const
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply hS_closed.measurableSet]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) = 0 := fun x ↦ by
    have hsub : Prod.mk x ⁻¹' S ⊆ {x - ε} ∪ {x + ε} := fun y (hy : |x - y| = ε) ↦ by
      rcases le_total 0 (x - y) with hxy | hxy
      · rw [abs_of_nonneg hxy] at hy; exact Or.inl (Set.mem_singleton_iff.mpr (by linarith))
      · rw [abs_of_nonpos hxy] at hy; exact Or.inr (Set.mem_singleton_iff.mpr (by linarith))
    exact measure_mono_null hsub (measure_union_null (measure_singleton _) (measure_singleton _))
  simp [hslice]

/-- Truncating any piecewise continuous planar function `g : ℝ × ℝ → ℝ` to `{|x - y| ≤ ε}` yields
a piecewise continuous function on `ℝ × ℝ`. -/
theorem IsPiecewiseContinuous.cutoff {g : ℝ × ℝ → ℝ} (hg : IsPiecewiseContinuous g) (ε : ℝ) :
    IsPiecewiseContinuous (fun p : ℝ × ℝ ↦ if |p.1 - p.2| ≤ ε then g p else 0) := by
  let f : ℝ × ℝ → ℝ := fun p ↦ if |p.1 - p.2| ≤ ε then g p else 0
  have hstrip : IsClosed {p : ℝ × ℝ | |p.1 - p.2| ≤ ε} :=
    isClosed_le (continuous_abs.comp (continuous_fst.sub continuous_snd)) continuous_const
  refine ⟨Measurable.ite hstrip.measurableSet hg.1 measurable_const, fun K hK ↦ ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hg.2.1 K hK
    exact ⟨max M 0, fun p hp ↦ by
      dsimp only [f]; split_ifs; exacts [(hM p hp).trans (le_max_left _ _), by simp]⟩
  · have hS_ae : ∀ᵐ p : ℝ × ℝ ∂volume, |p.1 - p.2| ≠ ε := by
      rw [ae_iff]; simpa only [not_ne_iff] using volume_abs_sub_eq_zero ε
    filter_upwards [hg.2.2, hS_ae] with p hgp hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hopen : IsOpen {q : ℝ × ℝ | |q.1 - q.2| < ε} :=
        isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_snd)) continuous_const
      exact hgp.congr (Filter.eventually_of_mem (hopen.mem_nhds hlt)
        fun _ hq ↦ (ite_eq_left (le_of_lt hq)).symm)
    · have hopen : IsOpen {q : ℝ × ℝ | ε < |q.1 - q.2|} :=
        isOpen_lt continuous_const (continuous_abs.comp (continuous_fst.sub continuous_snd))
      exact continuousAt_const.congr (Filter.eventually_of_mem (hopen.mem_nhds hgt)
        fun _ hq ↦ (ite_eq_right (not_le_of_gt hq)).symm)

/-- Truncating any continuous planar function `g : ℝ × ℝ → ℝ` to `{|x - y| ≤ ε}` yields a
piecewise continuous function on `ℝ × ℝ`. -/
theorem isPiecewiseContinuous_cutoff_of_continuous {g : ℝ × ℝ → ℝ} (hg : Continuous g) (ε : ℝ) :
    IsPiecewiseContinuous (fun p : ℝ × ℝ ↦ if |p.1 - p.2| ≤ ε then g p else 0) :=
  (isPiecewiseContinuous_of_continuous hg).cutoff ε

/-- Negative benchmark witness: the indicator of `ℚ` in `ℝ` is not piecewise continuous. -/
theorem not_isPiecewiseContinuous_indicator_ratRange :
    ¬ IsPiecewiseContinuous (Set.indicator (Set.range (Rat.cast : ℚ → ℝ)) (fun _ ↦ (1 : ℝ))) := by
  intro hpc
  let f : ℝ → ℝ := Set.indicator (Set.range (Rat.cast : ℚ → ℝ)) (fun _ ↦ (1 : ℝ))
  have hnowhere : ∀ x : ℝ, ¬ ContinuousAt f x := fun x hcont ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
    obtain ⟨q, hq_gt, _⟩ := exists_rat_btwn (lt_add_of_pos_right x hδ)
    have hq_dist : dist (q : ℝ) x < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq_gt)]; linarith
    have hirr : ∃ z ∈ Set.Ioo x (x + δ), z ∉ Set.range (Rat.cast : ℚ → ℝ) := by
      by_contra hsub; push Not at hsub
      have hvol0 : volume (Set.Ioo x (x + δ)) = 0 :=
        ((Set.countable_range (Rat.cast : ℚ → ℝ)).mono hsub).measure_zero volume
      rw [Real.volume_Ioo, add_sub_cancel_left] at hvol0
      exact (ENNReal.ofReal_pos.mpr hδ).ne' hvol0
    obtain ⟨z, ⟨hz1, _⟩, hz_not⟩ := hirr
    have hz_dist : dist z x < δ := by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz1)]; linarith
    have h1 := hball hq_dist; have h2 := hball hz_dist
    have hfq : f q = 1 := Set.indicator_of_mem (Set.mem_range.mpr ⟨q, rfl⟩) _
    have hfz : f z = 0 := Set.indicator_of_notMem hz_not _
    rw [hfq, Real.dist_eq] at h1
    rw [hfz, Real.dist_eq, zero_sub, abs_neg] at h2
    linarith [(abs_lt.mp h1).2, (abs_lt.mp h2).2]
  have hvol : volume (Set.Icc (0 : ℝ) 1) = 0 :=
    measure_mono_null (Set.subset_univ _) (by simpa [ae_iff] using hpc.2.2.mono hnowhere)
  rw [Real.volume_Icc] at hvol; norm_num at hvol

end PiecewiseContinuous

/-! ## 3. Filippov Essential Convexification and Marchaud Regularity -/

section FilippovConvexification

/-- Filippov's essential convexification $\mathcal{K}[G](x) = \bigcap_{\delta > 0}
\bigcap_{\mu(N) = 0} \overline{\mathrm{conv}}\, G(B(x, \delta) \setminus N)$. -/
def filippovConvexification {E F : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (G : E → F) (x : E) : Set F :=
  ⋂ (δ : {δ : ℝ // 0 < δ}) (N : {N : Set E // volume N = 0}),
    closure (convexHull ℝ (G '' (Metric.ball x δ.1 \ N.1)))

theorem filippovConvexification_def {E F : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (G : E → F) (x : E) :
    filippovConvexification G x =
      ⋂ (δ : {δ : ℝ // 0 < δ}) (N : {N : Set E // volume N = 0}),
        closure (convexHull ℝ (G '' (Metric.ball x δ.1 \ N.1))) := by rfl

@[simp, grind =]
theorem mem_filippovConvexification_iff {E F : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} {x : E} {v : F} :
    v ∈ filippovConvexification G x ↔
      ∀ δ > 0, ∀ N : Set E, volume N = 0 →
        v ∈ closure (convexHull ℝ (G '' (Metric.ball x δ \ N))) := by
  simp [filippovConvexification, Subtype.forall]

/-- Every value of `filippovConvexification G` is convex. -/
theorem convex_filippovConvexification {E F : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (G : E → F) (x : E) :
    Convex ℝ (filippovConvexification G x) :=
  convex_iInter fun _ ↦ convex_iInter fun _ ↦ (convex_convexHull ℝ _).closure

/-- Every value of `filippovConvexification G` is closed. -/
theorem isClosed_filippovConvexification {E F : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (G : E → F) (x : E) :
    IsClosed (filippovConvexification G x) :=
  isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_closure

/-- If `G` maps `B(x, δ) \ N` (`volume N = 0`) into a closed convex set `C`, then
`filippovConvexification G x ⊆ C`. -/
theorem filippovConvexification_subset_of_ball_diff_null {E F : Type*} [PseudoMetricSpace E]
    [MeasureSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} {x : E} {C : Set F}
    (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) {δ : ℝ} (hδ : 0 < δ) {N : Set E}
    (hN : volume N = 0) (hG : ∀ y ∈ Metric.ball x δ \ N, G y ∈ C) :
    filippovConvexification G x ⊆ C := fun _ hv ↦
  closure_minimal (convexHull_min (by rintro _ ⟨y, hy, rfl⟩; exact hG y hy) hC_conv) hC_closed
    (mem_filippovConvexification_iff.mp hv δ hδ N hN)

/-- Global norm bound inherited by `filippovConvexification G`. -/
theorem norm_le_of_mem_filippovConvexification {E F : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} {M : ℝ} (hM : ∀ y : E, ‖G y‖ ≤ M)
    (x : E) {v : F} (hv : v ∈ filippovConvexification G x) :
    ‖v‖ ≤ max M 0 := by
  have hmem := filippovConvexification_subset_of_ball_diff_null (convex_closedBall 0 (max M 0))
    Metric.isClosed_closedBall zero_lt_one measure_empty
    (fun y _ ↦ by simpa [mem_closedBall, dist_zero_right] using (hM y).trans (le_max_left M 0)) hv
  simpa [mem_closedBall, dist_zero_right] using hmem

/-- `filippovConvexification G x` depends only on the germ of `G` at `x`. -/
theorem filippovConvexification_congr_nhds {E F : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G₁ G₂ : E → F} {x : E} (h : G₁ =ᶠ[𝓝 x] G₂) :
    filippovConvexification G₁ x = filippovConvexification G₂ x := by
  have hsub : ∀ {H₁ H₂ : E → F}, H₁ =ᶠ[𝓝 x] H₂ →
      filippovConvexification H₁ x ⊆ filippovConvexification H₂ x := fun hev v hv ↦ by
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.mp hev
    rw [mem_filippovConvexification_iff] at hv ⊢
    intro δ hδ N hN
    refine closure_mono (convexHull_mono ?_) (hv (min δ δ₀) (lt_min hδ hδ₀) N hN)
    rintro _ ⟨y, ⟨hy_ball, hyN⟩, rfl⟩
    rw [hball (Metric.ball_subset_ball (min_le_right _ _) hy_ball)]
    exact ⟨y, ⟨Metric.ball_subset_ball (min_le_left _ _) hy_ball, hyN⟩, rfl⟩
  exact Set.Subset.antisymm (hsub h) (hsub h.symm)

private lemma ball_diff_null_nonempty {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    [Measure.IsOpenPosMeasure (volume : Measure E)] (x : E) {δ : ℝ} (hδ : 0 < δ) {N : Set E}
    (hN : volume N = 0) : (Metric.ball x δ \ N).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
  exact Metric.isOpen_ball.measure_ne_zero volume ⟨x, Metric.mem_ball_self hδ⟩
    (measure_mono_null hemp hN)

/-- At any continuity point `x` of `G`, `filippovConvexification G x` collapses to `{G x}`. -/
theorem filippovConvexification_eq_singleton_of_continuousAt {E F : Type*} [PseudoMetricSpace E]
    [MeasureSpace E] [Measure.IsOpenPosMeasure (volume : Measure E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} {x : E} (hG : ContinuousAt G x) :
    filippovConvexification G x = {G x} := by
  refine Set.Subset.antisymm (fun v hv ↦ ?_) ?_
  · rw [Set.mem_singleton_iff, ← dist_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg
    rw [zero_add]
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hG ε hε
    exact Metric.mem_closedBall.mp <| filippovConvexification_subset_of_ball_diff_null
      (convex_closedBall (G x) ε) Metric.isClosed_closedBall hδ measure_empty
      (fun y hy ↦ Metric.mem_closedBall.mpr (hball (Metric.mem_ball.mp hy.1)).le) hv
  · rintro _ rfl
    refine mem_filippovConvexification_iff.mpr fun δ hδ N hN ↦
      Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp hG ε hε
    obtain ⟨y, hy_ball, hyN⟩ := ball_diff_null_nonempty x (lt_min hδ hη) hN
    exact ⟨G y, subset_convexHull ℝ _ ⟨y, ⟨Metric.ball_subset_ball (min_le_left _ _) hy_ball, hyN⟩,
      rfl⟩, dist_comm (G x) (G y) ▸ hball (Metric.mem_ball.mp
        (Metric.ball_subset_ball (min_le_right _ _) hy_ball))⟩

/-- Adding a perturbation `p` continuous at `x` with `p x = 0` cannot enlarge
`filippovConvexification G x`. -/
theorem filippovConvexification_add_zero_subset {E F : Type*} [PseudoMetricSpace E]
    [MeasureSpace E] [Measure.IsOpenPosMeasure (volume : Measure E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G p : E → F} {x : E}
    (hp_cont : ContinuousAt p x) (hp0 : p x = 0) :
    filippovConvexification (fun z ↦ G z + p z) x ⊆ filippovConvexification G x := by
  intro v hv
  rw [mem_filippovConvexification_iff]
  intro δ hδ N hN
  let C : Set F := closure (convexHull ℝ (G '' (Metric.ball x δ \ N)))
  obtain ⟨y₀, hy₀⟩ := ball_diff_null_nonempty x hδ hN
  have hC_closed : IsClosed C := isClosed_closure
  have hC_ne : C.Nonempty := ⟨G y₀, subset_closure (subset_convexHull ℝ _ ⟨y₀, hy₀, rfl⟩)⟩
  change v ∈ C
  rw [hC_closed.mem_iff_infDist_zero hC_ne]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) Metric.infDist_nonneg
  rw [zero_add]
  obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp hp_cont (ε / 2) (half_pos hε)
  let T : Set F := closure (Metric.thickening (ε / 2) C)
  have hvT : v ∈ T := by
    refine filippovConvexification_subset_of_ball_diff_null
      ((convex_convexHull ℝ _).closure.thickening (ε / 2)).closure isClosed_closure
      (lt_min hδ hη) hN (fun z ⟨hz_ball, hzN⟩ ↦ ?_) hv
    have hzδ : z ∈ Metric.ball x δ \ N := ⟨Metric.ball_subset_ball (min_le_left _ _) hz_ball, hzN⟩
    have h1 := hball (Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _) hz_ball))
    rw [hp0, dist_zero_right] at h1
    exact subset_closure (Metric.mem_thickening_iff.mpr
      ⟨G z, subset_closure (subset_convexHull ℝ _ ⟨z, hzδ, rfl⟩), by simpa [dist_eq_norm] using h1⟩)
  have hinf : Metric.infDist v C ≤ ε / 2 := by
    rw [Metric.infDist]
    exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le <| Metric.mem_cthickening_iff.mp <|
      closure_minimal (Metric.thickening_subset_cthickening _ _) Metric.isClosed_cthickening hvT
  linarith

/-- On any finite-dimensional real normed space with an open-positive `volume` (including any
additive Haar measure), `filippovConvexification G` of a bounded map is a Marchaud map. -/
theorem isMarchaudMap_filippovConvexification {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [Measure.IsOpenPosMeasure (volume : Measure E)]
    {G : E → E} {M : ℝ} (hM : ∀ y : E, ‖G y‖ ≤ M) :
    ODE.IsMarchaudMap (filippovConvexification G) ∧
      ∀ x : E, ∀ v ∈ filippovConvexification G x, ‖v‖ ≤ max M 0 := by
  have hbdd : ∀ x : E, ∀ v ∈ filippovConvexification G x, ‖v‖ ≤ max M 0 :=
    fun x _ hv ↦ norm_le_of_mem_filippovConvexification hM x hv
  refine ⟨ODE.isMarchaudMap_iff.mpr ⟨?_, convex_filippovConvexification G, ?_, ?_⟩, hbdd⟩
  · intro x
    let Idx := {δ : ℝ // 0 < δ} × {N : Set E // volume N = 0}
    have : Nonempty Idx := ⟨(⟨1, zero_lt_one⟩, ⟨∅, measure_empty⟩)⟩
    let C : Idx → Set E := fun p ↦ closure (convexHull ℝ (G '' (Metric.ball x p.1.1 \ p.2.1)))
    have hdir : Directed (· ⊇ ·) C := by
      rintro ⟨⟨δ₁, hδ₁⟩, ⟨N₁, hN₁⟩⟩ ⟨⟨δ₂, hδ₂⟩, ⟨N₂, hN₂⟩⟩
      refine ⟨(⟨min δ₁ δ₂, lt_min hδ₁ hδ₂⟩, ⟨N₁ ∪ N₂, measure_union_null hN₁ hN₂⟩), ?_, ?_⟩
      · exact closure_mono (convexHull_mono (Set.image_mono
          (Set.sdiff_subset_sdiff (Metric.ball_subset_ball (min_le_left _ _))
            Set.subset_union_left)))
      · exact closure_mono (convexHull_mono (Set.image_mono
          (Set.sdiff_subset_sdiff (Metric.ball_subset_ball (min_le_right _ _))
            Set.subset_union_right)))
    have hne_C : ∀ p : Idx, (C p).Nonempty := fun p ↦ by
      obtain ⟨y, hy⟩ := ball_diff_null_nonempty x p.1.2 p.2.2
      exact ⟨G y, subset_closure (subset_convexHull ℝ _ ⟨y, hy, rfl⟩)⟩
    have hcomp_C : ∀ p : Idx, IsCompact (C p) := fun p ↦
      (isCompact_closedBall (0 : E) (max M 0)).of_isClosed_subset isClosed_closure <|
        closure_minimal (convexHull_min (by
          rintro _ ⟨y, _, rfl⟩
          simpa [mem_closedBall, dist_zero_right] using (hM y).trans (le_max_left M 0))
          (convex_closedBall 0 (max M 0))) Metric.isClosed_closedBall
    obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      C hdir hne_C hcomp_C fun _ ↦ isClosed_closure
    exact ⟨v, mem_filippovConvexification_iff.mpr fun δ hδ N hN ↦
      Set.mem_iInter.mp hv (⟨δ, hδ⟩, ⟨N, hN⟩)⟩
  · rw [ODE.hasClosedGraphSetValued_iff, ← isSeqClosed_iff_isClosed]
    intro seq q hmem hlim
    rw [Set.mem_ofPred_eq, mem_filippovConvexification_iff]
    intro δ hδ N hN
    refine isClosed_closure.mem_of_tendsto (continuous_snd.continuousAt.tendsto.comp hlim) ?_
    filter_upwards [(continuous_fst.continuousAt.tendsto.comp hlim).eventually
      (Metric.ball_mem_nhds q.1 (half_pos hδ))] with n hn
    have hsub : Metric.ball (seq n).1 (δ / 2) \ N ⊆ Metric.ball q.1 δ \ N := by
      rintro y ⟨hy_ball, hyN⟩
      exact ⟨Metric.mem_ball.mpr ((dist_triangle y (seq n).1 q.1).trans_lt
        ((add_lt_add (Metric.mem_ball.mp hy_ball) (Metric.mem_ball.mp hn)).trans_eq
          (add_halves δ))), hyN⟩
    exact closure_mono (convexHull_mono (Set.image_mono hsub))
      (mem_filippovConvexification_iff.mp (hmem n) (δ / 2) (half_pos hδ) N hN)
  · exact ODE.isLocallyBoundedSetValued_iff.mpr
      fun _ ↦ ⟨Set.univ, Filter.univ_mem, max M 0, fun y _ v hv ↦ hbdd y v hv⟩

end FilippovConvexification

/-! ## 4. Autonomous and Non-Autonomous Filippov Solutions on $\mathbb{R}^N$ -/

section FilippovSolutions

/-- Autonomous Filippov solution on `Fin N → ℝ` starting at `t₀`. -/
structure IsFilippovSolution {N : ℕ} (F : (Fin N → ℝ) → (Fin N → ℝ))
    (t₀ : ℝ) (X : ℝ → Fin N → ℝ) : Prop where
  measurable_field : Measurable F
  isSol : ODE.IsNonautDiffInclusionSolFrom (fun _ x ↦ filippovConvexification F x) t₀ X

@[simp, grind =]
theorem isFilippovSolution_iff {N : ℕ} {F : (Fin N → ℝ) → (Fin N → ℝ)} {t₀ : ℝ}
    {X : ℝ → Fin N → ℝ} :
    IsFilippovSolution F t₀ X ↔
      Measurable F ∧
        ODE.IsNonautDiffInclusionSolFrom (fun _ x ↦ filippovConvexification F x) t₀ X :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Time-augmented vector field `(t, x) ↦ (1, F t x)` on `ℝ × (Fin N → ℝ)`. -/
def timeAugmentedField {N : ℕ} (F : ℝ → (Fin N → ℝ) → (Fin N → ℝ))
    (p : ℝ × (Fin N → ℝ)) : ℝ × (Fin N → ℝ) := (1, F p.1 p.2)

theorem timeAugmentedField_def {N : ℕ} (F : ℝ → (Fin N → ℝ) → (Fin N → ℝ))
    (p : ℝ × (Fin N → ℝ)) : timeAugmentedField F p = (1, F p.1 p.2) := by rfl

/-- Non-autonomous Filippov solution on `Fin N → ℝ` starting at `t₀`. -/
structure IsNonautFilippovSolution {N : ℕ} (F : ℝ → (Fin N → ℝ) → (Fin N → ℝ))
    (t₀ : ℝ) (X : ℝ → Fin N → ℝ) : Prop where
  measurable_field : Measurable (Function.uncurry F)
  isSol : ODE.IsNonautDiffInclusionSolFrom
    (fun t x ↦ Prod.snd '' filippovConvexification (timeAugmentedField F) (t, x)) t₀ X

@[simp, grind =]
theorem isNonautFilippovSolution_iff {N : ℕ} {F : ℝ → (Fin N → ℝ) → (Fin N → ℝ)} {t₀ : ℝ}
    {X : ℝ → Fin N → ℝ} :
    IsNonautFilippovSolution F t₀ X ↔
      Measurable (Function.uncurry F) ∧
        ODE.IsNonautDiffInclusionSolFrom
          (fun t x ↦ Prod.snd '' filippovConvexification (timeAugmentedField F) (t, x)) t₀ X :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- The time component of any element in `filippovConvexification (timeAugmentedField F) (t, x)`
equals `1`. -/
theorem fst_eq_one_of_mem_filippovConvexification_timeAugmentedField {N : ℕ}
    (F : ℝ → (Fin N → ℝ) → (Fin N → ℝ)) (t : ℝ) (x : Fin N → ℝ)
    {w : ℝ × (Fin N → ℝ)} (hw : w ∈ filippovConvexification (timeAugmentedField F) (t, x)) :
    w.1 = 1 :=
  filippovConvexification_subset_of_ball_diff_null
    ((convex_singleton (1 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ (Fin N → ℝ)))
    (isClosed_eq continuous_fst continuous_const) zero_lt_one measure_empty (fun _ _ ↦ rfl) hw

/-- Any trajectory `γ = (τ, X)` of the time-augmented Filippov inclusion starting at `(t₀, X₀)` at
time `t₀` satisfies `τ t = t` for all `t ≥ t₀` and projects to a spatial Filippov trajectory. -/
theorem time_eq_and_snd_sol_of_timeAugmented_sol {N : ℕ}
    {F : ℝ → (Fin N → ℝ) → (Fin N → ℝ)} {t₀ : ℝ} {γ : ℝ → ℝ × (Fin N → ℝ)}
    (hinit : (γ t₀).1 = t₀)
    (hsol : ODE.IsNonautDiffInclusionSolFrom
      (fun _ p ↦ filippovConvexification (timeAugmentedField F) p) t₀ γ) :
    (∀ t ≥ t₀, (γ t).1 = t) ∧
      ODE.IsNonautDiffInclusionSolFrom
        (fun t x ↦ Prod.snd '' filippovConvexification (timeAugmentedField F) (t, x))
        t₀ (fun t ↦ (γ t).2) := by
  have hsol_iff := ODE.isNonautDiffInclusionSolFrom_iff.mp hsol
  let π₁ := ContinuousLinearMap.fst ℝ ℝ (Fin N → ℝ)
  let π₂ := ContinuousLinearMap.snd ℝ ℝ (Fin N → ℝ)
  have hτ_eq : ∀ t ≥ t₀, (γ t).1 = t := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | hlt
    · exact hinit
    · obtain ⟨w, hw_int, hrep, hae⟩ := ODE.isNonautDiffInclusionSolOn_iff.mp (hsol_iff.2 t hlt)
      have hfst_rep : (γ t).1 = (γ t₀).1 + ∫ s in t₀..t, (w s).1 := by
        have h1 := congrArg Prod.fst (hrep t (Set.right_mem_Icc.mpr hlt.le))
        have h2 := π₁.intervalIntegral_comp_comm hw_int
        simpa [π₁, Prod.fst_add] using h1.trans (congrArg ((γ t₀).1 + ·) h2.symm)
      have hae_one : ∀ᵐ s ∂(volume.restrict (Set.Icc t₀ t)), (w s).1 = 1 :=
        hae.mono fun s hs ↦ fst_eq_one_of_mem_filippovConvexification_timeAugmentedField F _ _ hs
      have hcongr : ∫ s in t₀..t, (w s).1 = ∫ _s in t₀..t, (1 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae_one] with s hs hsmem
        exact hs (Set.Ioc_subset_Icc_self (Set.uIoc_of_le hlt.le ▸ hsmem))
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hcongr
      linarith [hfst_rep, hinit, hcongr]
  refine ⟨hτ_eq, ODE.isNonautDiffInclusionSolFrom_iff.mpr ⟨continuous_snd.comp_continuousOn
    hsol_iff.1, fun T hT ↦ ?_⟩⟩
  obtain ⟨w, hw_int, hrep, hae⟩ := ODE.isNonautDiffInclusionSolOn_iff.mp (hsol_iff.2 T hT)
  refine ODE.isNonautDiffInclusionSolOn_iff.mpr
    ⟨fun s ↦ (w s).2, ⟨π₂.integrable_comp hw_int.1, π₂.integrable_comp hw_int.2⟩,
      fun t ht ↦ ?_, ?_⟩
  · have hsub : Set.uIcc t₀ t ⊆ Set.uIcc t₀ T :=
      Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rwa [Set.uIcc_of_le hT.le])
    have h1 := congrArg Prod.snd (hrep t ht)
    have h2 := π₂.intervalIntegral_comp_comm (hw_int.mono_set hsub)
    simpa [π₂, Prod.snd_add] using h1.trans (congrArg ((γ t₀).2 + ·) h2.symm)
  · filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with s hs hsmem
    have hγs : γ s = (s, (γ s).2) := Prod.ext (hτ_eq s hsmem.1) rfl
    exact ⟨w s, hγs ▸ hs, rfl⟩

/-- When `F` is independent of time, `Prod.snd '' filippovConvexification (timeAugmentedField _)
(t, x)` coincides with `filippovConvexification F x`. -/
theorem snd_image_filippovConvexification_const {N : ℕ} (F : (Fin N → ℝ) → (Fin N → ℝ))
    (t : ℝ) (x : Fin N → ℝ) :
    Prod.snd '' filippovConvexification (timeAugmentedField fun _ ↦ F) (t, x) =
      filippovConvexification F x := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro v ⟨w, hw, rfl⟩
    rw [mem_filippovConvexification_iff]
    intro δ hδ S hS
    let M : Set (ℝ × (Fin N → ℝ)) := Set.univ ×ˢ S
    have hM : volume M = 0 := by
      rw [Measure.volume_eq_prod ℝ (Fin N → ℝ), Measure.prod_prod, hS, mul_zero]
    have hw_mem := mem_filippovConvexification_iff.mp hw δ hδ M hM
    let π₂ := LinearMap.snd ℝ ℝ (Fin N → ℝ)
    have h1 : Prod.snd '' closure (convexHull ℝ
        (timeAugmentedField (fun _ ↦ F) '' (Metric.ball (t, x) δ \ M))) ⊆
        closure (π₂ '' convexHull ℝ
          (timeAugmentedField (fun _ ↦ F) '' (Metric.ball (t, x) δ \ M))) :=
      image_closure_subset_closure_image continuous_snd
    have h2 : closure (π₂ '' convexHull ℝ
        (timeAugmentedField (fun _ ↦ F) '' (Metric.ball (t, x) δ \ M))) ⊆
        closure (convexHull ℝ (F '' (Metric.ball x δ \ S))) := by
      rw [π₂.image_convexHull]
      refine closure_mono (convexHull_mono ?_)
      rintro _ ⟨_, ⟨⟨_, y⟩, ⟨hball, hnotM⟩, rfl⟩, rfl⟩
      exact ⟨y, ⟨Metric.mem_ball.mpr ((le_max_right _ _).trans_lt (Metric.mem_ball.mp hball)),
        fun hyS ↦ hnotM ⟨trivial, hyS⟩⟩, rfl⟩
    exact h2 (h1 ⟨w, hw_mem, rfl⟩)
  · intro v hv
    refine ⟨(1, v), mem_filippovConvexification_iff.mpr fun δ hδ M hM ↦ ?_, rfl⟩
    have hae_prod : ∀ᵐ p : ℝ × (Fin N → ℝ) ∂(volume.prod volume), p ∉ M := by
      rw [← Measure.volume_eq_prod ℝ (Fin N → ℝ), ae_iff]
      simpa using hM
    have hae_slice : ∀ᵐ s : ℝ ∂volume, volume {a : Fin N → ℝ | (s, a) ∈ M} = 0 :=
      (Measure.ae_ae_of_ae_prod hae_prod).mono fun s hs ↦ by
        rw [ae_iff] at hs
        simpa only [Classical.not_not] using hs
    have hex_s : ∃ s ∈ Metric.ball t δ, volume {a : Fin N → ℝ | (s, a) ∈ M} = 0 := by
      by_contra hnone; push Not at hnone
      exact Metric.isOpen_ball.measure_ne_zero volume ⟨t, Metric.mem_ball_self hδ⟩
        (measure_mono_null (fun s hs ↦ hnone s hs) (ae_iff.mp hae_slice))
    obtain ⟨s, hs_ball, hs_null⟩ := hex_s
    let S : Set (Fin N → ℝ) := {a : Fin N → ℝ | (s, a) ∈ M}
    have hv_mem := mem_filippovConvexification_iff.mp hv δ hδ S hs_null
    let φ : (Fin N → ℝ) →ᵃ[ℝ] ℝ × (Fin N → ℝ) :=
      (AffineMap.const ℝ (Fin N → ℝ) (1 : ℝ)).prod (AffineMap.id ℝ (Fin N → ℝ))
    have h1 : φ '' closure (convexHull ℝ (F '' (Metric.ball x δ \ S))) ⊆
        closure (φ '' convexHull ℝ (F '' (Metric.ball x δ \ S))) :=
      image_closure_subset_closure_image (continuous_const.prodMk continuous_id)
    have h2 : closure (φ '' convexHull ℝ (F '' (Metric.ball x δ \ S))) ⊆
        closure (convexHull ℝ (timeAugmentedField (fun _ ↦ F) '' (Metric.ball (t, x) δ \ M))) := by
      rw [AffineMap.image_convexHull φ]
      refine closure_mono (convexHull_mono ?_)
      rintro _ ⟨_, ⟨y, ⟨hy_ball, hyS⟩, rfl⟩, rfl⟩
      exact ⟨(s, y), ⟨Metric.mem_ball.mpr (max_lt (Metric.mem_ball.mp hs_ball)
        (Metric.mem_ball.mp hy_ball)), hyS⟩, rfl⟩
    exact h2 (h1 ⟨v, hv_mem, rfl⟩)

/-- A time-independent vector field has identical non-autonomous and autonomous Filippov
solutions. -/
theorem isNonautFilippovSolution_const_iff {N : ℕ} {F : (Fin N → ℝ) → (Fin N → ℝ)}
    {t₀ : ℝ} {X : ℝ → Fin N → ℝ} :
    IsNonautFilippovSolution (fun _ ↦ F) t₀ X ↔ IsFilippovSolution F t₀ X := by
  rw [isNonautFilippovSolution_iff, isFilippovSolution_iff]
  have hmeas : Measurable (Function.uncurry fun _ : ℝ ↦ F) ↔ Measurable F :=
    ⟨fun h ↦ h.comp (measurable_const (a := (0 : ℝ)).prodMk measurable_id),
      fun h ↦ h.comp measurable_snd⟩
  simp_rw [hmeas, snd_image_filippovConvexification_const]

end FilippovSolutions

end Papers.arxiv_2311_16986
