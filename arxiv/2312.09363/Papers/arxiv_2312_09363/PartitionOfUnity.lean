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

public import PaperLib.Analysis.CStarAlgebra.UniformRoe
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2312_09363.ControlledDelone

/-!
# Partitions of Unity and the Gram Operator on Metric Measure Spaces

This module formalizes Section 3 of V. Manuilov, *A continuous field of Roe algebras*,
`arXiv:2312.09363` (2025-03-05 revision): metric measure spaces of bounded geometry, discrete
bounded geometry of `r`-discrete subsets, Lipschitz partitions of unity subordinated to `(r, R)`
Delone sets with controlled supports and inner-ball plateaus, the `L²(X, μ)` Gram matrix and
bounded finite-propagation Gram operator `G^D` on `ℓ²(D, ℂ)`, coercivity and invertibility of
`G^D`, membership of `(G^D)^{1/2}` and `(G^D)^{-1/2}` in the uniform Roe `C*`-algebra `C*_u(D)`,
and concrete witnesses on `(ℝ, volume)` and `[0, 1]`.

## Main declarations

* `HasBoundedGeometryMeasure`, `hasBoundedGeometryMeasure_iff_toReal`,
  `HasBoundedGeometryMeasure.isLocallyFiniteMeasure`,
  `HasBoundedGeometryMeasure.isFiniteMeasureOnCompacts`,
  `HasBoundedGeometryMeasure.isOpenPosMeasure`: metric measure spaces of bounded
  geometry, real-valued ball-volume characterization, and local-finiteness / open-positivity
  consequences.
* `hasBoundedGeometryMeasure_real_volume`,
  `hasBoundedGeometryMeasure_comap_volume_Icc`,
  `not_hasBoundedGeometryMeasure_zero`: concrete positive witnesses on `ℝ` and
  `[0, 1]` and zero-measure sharpness check.
* `HasBoundedGeometryMeasure.exists_inter_closedBall_ncard_le`,
  `HasBoundedGeometryMeasure.exists_inter_ball_ncard_le`,
  `HasBoundedGeometryMeasure.hasBoundedGeometryDiscrete_of_isRDiscrete`: uniform
  ball-cardinality bounds and discrete bounded geometry of `r`-discrete subsets.
* `IsDelonePartitionOfUnity`, `delonePouL2`,
  `exists_isDelonePartitionOfUnity`: Lipschitz Delone partitions of unity, their
  canonical `L²(X, μ)` lifts, and general existence over metric measure spaces of bounded geometry.
* `gramEntry`, `gramOperator`,
  `gramOperator_mem_and_coercive`,
  `gramOperator_isPositive_and_isUnit`,
  `exists_posSqrt_and_inv_gramOperator`,
  `gramOperatorSqrt`, `gramOperatorInvSqrt`: the `L²(X, μ)` Gram
  matrix and bounded Gram operator on `ℓ²(D, ℂ)`, finite propagation in `ℂ_u[D] ⊆ C*_u(D)`,
  coercivity, positivity, invertibility, and positive / inverse square roots inside `C*_u(D)`.
* `exists_delonePou_and_invertible_gramOperator_scaledIntDelone`: end-to-end
  instantiation on `(ℝ, volume)` across the sequence `scaledIntDelone n`.

## Source correspondence

* `\label{S3}` bounded-geometry definition (lines 291–294) —
  `HasBoundedGeometryMeasure`, `hasBoundedGeometryMeasure_iff_toReal`.
* `\label{boundedgeometry}` (lines 299–309) —
  `HasBoundedGeometryMeasure.hasBoundedGeometryDiscrete_of_isRDiscrete`,
  `HasBoundedGeometryMeasure.exists_inter_ball_ncard_le`.
* `\label{L-pu}` (lines 316–340) — `IsDelonePartitionOfUnity`,
  `delonePouL2`, `exists_isDelonePartitionOfUnity`.
* `\label{L-bi}` (lines 342–370) — `gramEntry`, `gramOperator`,
  `gramOperator_mem_and_coercive`,
  `gramOperator_isPositive_and_isUnit`,
  `exists_posSqrt_and_inv_gramOperator`.

## Formalization Notes

* Properness assumption in Section 3 (line 287) and nearest-point step in `\label{L-pu}` (line
  339): Section 3 states a standing properness assumption on `X` and line 339 selects a nearest
  point `u ∈ D` to `x` with strict inequality `d(x, u) < R`. None of the results in Section 3
  require `ProperSpace X`: splitting on whether `∃ u ∈ D, dist x u < 5 * r / 12` and using the
  shrunk cover sets `W_u = B_{3R/2}(u) \ ⋃_{v ≠ u} \overline{B}_{r/6}(v)` with Lebesgue radius
  `min (r / 4) (R / 4)` establishes `\label{L-pu}` without properness, strengthens `(p1)` to
  `tsupport (φ u) ⊆ Metric.ball u.1 (2 * R)`, and guards the `W_u = X` case where `X \ W_u = ∅`.
* Minor proof-step typos in `\label{L-bi}` (lines 356, 369): line 356 writes `N² g ‖ξ‖²` for
  `N² g² ‖ξ‖²`, and line 369 writes `g¹_{uu} = μ(B_{r/3}(u))` where `Y = ⋃_{u ∈ D} B_{r/6}(u)`
  (line 360) and `(p2)` give `g¹_{uu} = μ(B_{r/6}(u)) ≥ c_{r/6} > 0`. Neither affects the
  statement of `\label{L-bi}`.
-/

public section

open Filter Metric Set Topology
open scoped ComplexOrder ENNReal InnerProductSpace NNReal
open PaperLib (ell2Basis inner_ell2Basis_left inner_ell2Basis_of_ne ell2Basis_apply_self
  ell2Basis_apply_of_ne norm_ell2Basis)

open MeasureTheory
namespace Papers.arxiv_2312_09363

/-! ### Metric Measure Spaces of Bounded Geometry -/

section BoundedGeometryMeasure

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- A metric measure space `(X, d, μ)` has *bounded geometry* if for every radius `R > 0` there
exist constants `c > 0` and `C > 0` such that `ENNReal.ofReal c ≤ μ (Metric.ball x R)` and
`μ (Metric.ball x R) ≤ ENNReal.ofReal C` for all `x : X`. -/
@[expose]
def HasBoundedGeometryMeasure (μ : Measure X) : Prop :=
  ∀ R > 0, ∃ c > 0, ∃ C > 0, ∀ x : X,
    ENNReal.ofReal c ≤ μ (Metric.ball x R) ∧ μ (Metric.ball x R) ≤ ENNReal.ofReal C

lemma hasBoundedGeometryMeasure_def (μ : Measure X) :
    HasBoundedGeometryMeasure μ =
      (∀ R > 0, ∃ c > 0, ∃ C > 0, ∀ x : X,
        ENNReal.ofReal c ≤ μ (Metric.ball x R) ∧ μ (Metric.ball x R) ≤ ENNReal.ofReal C) := rfl

@[grind =]
theorem hasBoundedGeometryMeasure_iff {μ : Measure X} :
    HasBoundedGeometryMeasure μ ↔
      ∀ R > 0, ∃ c > 0, ∃ C > 0, ∀ x : X,
        ENNReal.ofReal c ≤ μ (Metric.ball x R) ∧ μ (Metric.ball x R) ≤ ENNReal.ofReal C := Iff.rfl

/-- Equivalence of `HasBoundedGeometryMeasure` with finite ball measures and uniform
positive real lower and upper bounds on `(μ (Metric.ball x R)).toReal`. -/
theorem hasBoundedGeometryMeasure_iff_toReal {μ : Measure X} :
    HasBoundedGeometryMeasure μ ↔
      ∀ R > 0, ∃ c > 0, ∃ C > 0, ∀ x : X,
        μ (Metric.ball x R) ≠ ⊤ ∧
          c ≤ (μ (Metric.ball x R)).toReal ∧ (μ (Metric.ball x R)).toReal ≤ C := by
  refine ⟨fun hμ R hR ↦ ?_, fun hμ R hR ↦ ?_⟩
  · obtain ⟨c, hc, C, hC, hbounds⟩ := hμ R hR
    refine ⟨c, hc, C, hC, fun x ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hbounds x
    have hne : μ (Metric.ball x R) ≠ ⊤ := (hhi.trans_lt ENNReal.ofReal_lt_top).ne
    refine ⟨hne, ?_, ?_⟩
    · rw [← ENNReal.toReal_ofReal hc.le]
      exact ENNReal.toReal_mono hne hlo
    · rw [← ENNReal.toReal_ofReal hC.le]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi
  · obtain ⟨c, hc, C, hC, hbounds⟩ := hμ R hR
    refine ⟨c, hc, C, hC, fun x ↦ ?_⟩
    obtain ⟨hne, hlo, hhi⟩ := hbounds x
    refine ⟨?_, ?_⟩
    · rw [← ENNReal.ofReal_toReal hne]
      exact ENNReal.ofReal_le_ofReal hlo
    · rw [← ENNReal.ofReal_toReal hne]
      exact ENNReal.ofReal_le_ofReal hhi

/-- Under `HasBoundedGeometryMeasure μ`, every open metric ball (for any real radius `R`) has
finite `μ`-measure. -/
theorem HasBoundedGeometryMeasure.measure_ball_lt_top {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) (x : X) (R : ℝ) :
    μ (Metric.ball x R) < ⊤ := by
  rcases le_or_gt R 0 with hR | hR
  · rw [Metric.ball_eq_empty.mpr hR, measure_empty]
    exact ENNReal.zero_lt_top
  · obtain ⟨_, _, C, _, hbounds⟩ := hμ R hR
    exact (hbounds x).2.trans_lt ENNReal.ofReal_lt_top

/-- Under `HasBoundedGeometryMeasure μ`, every open metric ball has `μ`-measure different from
`⊤`. -/
theorem HasBoundedGeometryMeasure.measure_ball_ne_top {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) (x : X) (R : ℝ) :
    μ (Metric.ball x R) ≠ ⊤ :=
  (hμ.measure_ball_lt_top x R).ne

/-- Under `HasBoundedGeometryMeasure μ`, every closed metric ball has finite `μ`-measure. -/
theorem HasBoundedGeometryMeasure.measure_closedBall_lt_top {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) (x : X) (R : ℝ) :
    μ (Metric.closedBall x R) < ⊤ := by
  have hsub : Metric.closedBall x R ⊆ Metric.ball x (max R 0 + 1) :=
    Metric.closedBall_subset_ball (by linarith [le_max_left R 0])
  exact (measure_mono hsub).trans_lt (hμ.measure_ball_lt_top x (max R 0 + 1))

/-- Under `HasBoundedGeometryMeasure μ`, every open ball of positive radius has strictly positive
`μ`-measure. -/
theorem HasBoundedGeometryMeasure.measure_ball_pos {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) (x : X) {R : ℝ} (hR : 0 < R) :
    0 < μ (Metric.ball x R) := by
  obtain ⟨c, hc, _, _, hbounds⟩ := hμ R hR
  exact (ENNReal.ofReal_pos.mpr hc).trans_le (hbounds x).1

/-- Every measure satisfying `HasBoundedGeometryMeasure` is locally finite. -/
theorem HasBoundedGeometryMeasure.isLocallyFiniteMeasure {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) : IsLocallyFiniteMeasure μ :=
  ⟨fun x ↦ ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, hμ.measure_ball_lt_top x 1⟩⟩

/-- Every measure satisfying `HasBoundedGeometryMeasure` is finite on compact subsets. -/
theorem HasBoundedGeometryMeasure.isFiniteMeasureOnCompacts {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) : IsFiniteMeasureOnCompacts μ := by
  have := hμ.isLocallyFiniteMeasure
  infer_instance

/-- Every measure satisfying `HasBoundedGeometryMeasure` assigns strictly positive measure to
nonempty open subsets. -/
theorem HasBoundedGeometryMeasure.isOpenPosMeasure {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) : μ.IsOpenPosMeasure :=
  ⟨fun U hU ⟨x, hx⟩ ↦ by
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hU x hx
    exact ((hμ.measure_ball_pos x hR).trans_le (measure_mono hball)).ne'⟩

end BoundedGeometryMeasure

/-! ### Concrete Bounded-Geometry Measure Witnesses -/

section ConcreteWitnesses

/-- Lebesgue measure on `ℝ` has bounded geometry, since `volume (Metric.ball x R) = 2 * R` for
every `x : ℝ` and `R > 0`. -/
theorem hasBoundedGeometryMeasure_real_volume :
    HasBoundedGeometryMeasure (volume : Measure ℝ) := by
  intro R hR
  have h2R : 0 < 2 * R := by positivity
  refine ⟨2 * R, h2R, 2 * R, h2R, fun x ↦ ?_⟩
  have hvol : (volume : Measure ℝ) (Metric.ball x R) = ENNReal.ofReal (2 * R) := by
    rw [Real.ball_eq_Ioo, Real.volume_Ioo]
    congr 1
    ring
  rw [hvol]
  exact ⟨le_rfl, le_rfl⟩

/-- Explicit lower and upper ball-volume bounds on `[0, 1]` equipped with the subspace Lebesgue
measure `Measure.comap Subtype.val volume`: for every `R > 0` and `x ∈ [0, 1]`,
`min 1 R ≤ μ(B_R(x)) ≤ 1`. -/
theorem comap_volume_Icc_ball_bounds {R : ℝ} (hR : 0 < R) (x : Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (min 1 R) ≤
        Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume (Metric.ball x R) ∧
      Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume (Metric.ball x R) ≤
        ENNReal.ofReal 1 := by
  have hemb : MeasurableEmbedding (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe isClosed_Icc.measurableSet
  rw [hemb.comap_apply]
  have hx0 : 0 ≤ x.1 := x.2.1
  have hx1 : x.1 ≤ 1 := x.2.2
  set a : ℝ := max 0 (x.1 - R)
  set b : ℝ := min 1 (x.1 + R)
  have hIoo_sub : Set.Ioo a b ⊆ Subtype.val '' Metric.ball x R := fun y hy ↦ by
    have hy0 : 0 ≤ y := (le_max_left 0 (x.1 - R)).trans hy.1.le
    have hy1 : y ≤ 1 := hy.2.le.trans (min_le_left 1 (x.1 + R))
    have hlo : x.1 - R < y := (le_max_right 0 (x.1 - R)).trans_lt hy.1
    have hhi : y < x.1 + R := hy.2.trans_le (min_le_right 1 (x.1 + R))
    let y_sub : Set.Icc (0 : ℝ) 1 := ⟨y, Set.mem_Icc.mpr ⟨hy0, hy1⟩⟩
    refine ⟨y_sub, Metric.mem_ball.mpr ?_, rfl⟩
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have himg_sub : Subtype.val '' Metric.ball x R ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have hlen : min 1 R ≤ b - a := by
    rcases max_cases 0 (x.1 - R) with ⟨ha_eq, ha_ge⟩ | ⟨ha_eq, ha_gt⟩ <;>
      rcases min_cases 1 (x.1 + R) with ⟨hb_eq, hb_le⟩ | ⟨hb_eq, hb_lt⟩
    · have : min 1 R ≤ 1 := min_le_left 1 R
      linarith
    · have : min 1 R ≤ R := min_le_right 1 R
      linarith
    · have : min 1 R ≤ R := min_le_right 1 R
      linarith
    · have : min 1 R ≤ R := min_le_right 1 R
      linarith
  refine ⟨?_, ?_⟩
  · calc ENNReal.ofReal (min 1 R)
      _ ≤ ENNReal.ofReal (b - a) := ENNReal.ofReal_le_ofReal hlen
      _ = volume (Set.Ioo a b) := (Real.volume_Ioo).symm
      _ ≤ volume (Subtype.val '' Metric.ball x R) := measure_mono hIoo_sub
  · calc volume (Subtype.val '' Metric.ball x R)
      _ ≤ volume (Set.Icc (0 : ℝ) 1) := measure_mono himg_sub
      _ = ENNReal.ofReal 1 := by rw [Real.volume_Icc, sub_zero]

/-- The compact interval `[0, 1]` equipped with the subspace Lebesgue measure
`Measure.comap Subtype.val volume` has bounded geometry. -/
theorem hasBoundedGeometryMeasure_comap_volume_Icc :
    HasBoundedGeometryMeasure (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) :=
  fun R hR ↦ ⟨min 1 R, lt_min zero_lt_one hR, 1, zero_lt_one, comap_volume_Icc_ball_bounds hR⟩

/-- Sharpness check: on any nonempty metric space, the zero measure does not satisfy
`HasBoundedGeometryMeasure`. -/
theorem not_hasBoundedGeometryMeasure_zero (X : Type*) [MetricSpace X] [MeasurableSpace X]
    [Nonempty X] : ¬ HasBoundedGeometryMeasure (0 : Measure X) := by
  intro h0
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hpos := h0.measure_ball_pos x₀ zero_lt_one
  simp at hpos

end ConcreteWitnesses

/-! ### Discrete Bounded Geometry of `r`-Discrete Subsets -/

section DiscreteBoundedGeometry

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Volume-packing bound: on a Borel metric measure space `(X, d, μ)` of bounded geometry, for
every `r`-discrete subset `D ⊆ X` (`r > 0`) and every radius `R > 0` there exists `N : ℕ`
uniformly bounding the cardinality of `D ∩ Metric.closedBall x R` across all centers `x : X`. -/
theorem HasBoundedGeometryMeasure.exists_inter_closedBall_ncard_le {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {r : ℝ} (hr : 0 < r) {D : Set X}
    (hD : IsRDiscrete r D) :
    ∀ R > 0, ∃ N : ℕ, ∀ x : X,
      (D ∩ Metric.closedBall x R).Finite ∧ (D ∩ Metric.closedBall x R).ncard ≤ N := by
  obtain ⟨c, hc, _, _, hc_bounds⟩ := hμ (r / 2) (half_pos hr)
  intro R hR
  obtain ⟨_, _, C, hC, hC_bounds⟩ := hμ (R + r / 2) (by positivity)
  let N : ℕ := ⌊C / c⌋₊
  have hcard_le : ∀ x : X, ∀ s : Finset X,
      (s : Set X) ⊆ D ∩ Metric.closedBall x R → s.card ≤ N := by
    intro x s hs
    have hdisj : (s : Set X).PairwiseDisjoint (fun u ↦ Metric.ball u (r / 2)) := by
      intro u hu v hv huv
      exact Metric.ball_disjoint_ball <| by
        have huD : u ∈ D := (hs hu).1
        have hvD : v ∈ D := (hs hv).1
        linarith [hD u huD v hvD huv]
    have hsub : (⋃ u ∈ s, Metric.ball u (r / 2)) ⊆ Metric.ball x (R + r / 2) := by
      intro z hz
      obtain ⟨u, hu, hzu⟩ := Set.mem_iUnion₂.mp hz
      have hux : dist u x ≤ R := Metric.mem_closedBall.mp (hs hu).2
      have hzu' : dist z u < r / 2 := Metric.mem_ball.mp hzu
      exact Metric.mem_ball.mpr ((dist_triangle z u x).trans_lt (by linarith))
    have hmeas : ∀ u ∈ s, MeasurableSet (Metric.ball u (r / 2)) :=
      fun _ _ ↦ Metric.isOpen_ball.measurableSet
    have hsum_le : s.card • ENNReal.ofReal c ≤ ENNReal.ofReal C := calc
      s.card • ENNReal.ofReal c
        = ∑ _u ∈ s, ENNReal.ofReal c := (Finset.sum_const _).symm
      _ ≤ ∑ u ∈ s, μ (Metric.ball u (r / 2)) :=
          Finset.sum_le_sum fun u _ ↦ (hc_bounds u).1
      _ = μ (⋃ u ∈ s, Metric.ball u (r / 2)) := (measure_biUnion_finset hdisj hmeas).symm
      _ ≤ μ (Metric.ball x (R + r / 2)) := measure_mono hsub
      _ ≤ ENNReal.ofReal C := (hC_bounds x).2
    have hreal : (s.card : ℝ) * c ≤ C := by
      have h1 : ENNReal.ofReal ((s.card : ℝ) * c) ≤ ENNReal.ofReal C := by
        rwa [ENNReal.ofReal_mul (Nat.cast_nonneg s.card), ENNReal.ofReal_natCast, ← nsmul_eq_mul]
      exact (ENNReal.ofReal_le_ofReal_iff hC.le).mp h1
    exact Nat.le_floor ((le_div_iff₀ hc).mpr hreal)
  refine ⟨N, fun x ↦ ?_⟩
  have hfin : (D ∩ Metric.closedBall x R).Finite := by
    by_contra hinf
    obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
    have hle := hcard_le x s hs_sub
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact hcard_le x hfin.toFinset (by simp)

/-- Uniform open-ball cardinality bound for `D ∩ Metric.ball x R` across all ambient centers
`x : X` when `D` is `r`-discrete (`r > 0`) in a Borel metric measure space of bounded geometry. -/
theorem HasBoundedGeometryMeasure.exists_inter_ball_ncard_le {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {r : ℝ} (hr : 0 < r) {D : Set X}
    (hD : IsRDiscrete r D) :
    ∀ R > 0, ∃ N : ℕ, ∀ x : X,
      (D ∩ Metric.ball x R).Finite ∧ (D ∩ Metric.ball x R).ncard ≤ N := by
  intro R hR
  obtain ⟨N, hN⟩ := hμ.exists_inter_closedBall_ncard_le hr hD R hR
  refine ⟨N, fun x ↦ ?_⟩
  have hsub : D ∩ Metric.ball x R ⊆ D ∩ Metric.closedBall x R :=
    Set.inter_subset_inter_right D Metric.ball_subset_closedBall
  exact ⟨(hN x).1.subset hsub, (Set.ncard_le_ncard hsub (hN x).1).trans (hN x).2⟩

/-- Every `r`-discrete subset `D` (`r > 0`) of a Borel metric measure space `(X, d, μ)` of bounded
geometry has discrete bounded geometry as a metric subspace. -/
theorem HasBoundedGeometryMeasure.hasBoundedGeometryDiscrete_of_isRDiscrete {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {r : ℝ} (hr : 0 < r) {D : Set X}
    (hD : IsRDiscrete r D) :
    Metric.HasBoundedGeometryDiscrete D := by
  intro R hR
  obtain ⟨N, hN⟩ := hμ.exists_inter_closedBall_ncard_le hr hD R hR
  refine ⟨N, fun u ↦ ?_⟩
  have himg_sub : (Subtype.val : D → X) '' Metric.closedBall u R ⊆
      D ∩ Metric.closedBall u.1 R := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v.2, Metric.mem_closedBall.mpr (Subtype.dist_eq v u ▸ Metric.mem_closedBall.mp hv)⟩
  have hfin_img : ((Subtype.val : D → X) '' Metric.closedBall u R).Finite :=
    (hN u.1).1.subset himg_sub
  have hfin : (Metric.closedBall u R).Finite :=
    hfin_img.of_finite_image Subtype.val_injective.injOn
  refine ⟨hfin, ?_⟩
  rw [← Set.ncard_image_of_injective (Metric.closedBall u R) Subtype.val_injective]
  exact (Set.ncard_le_ncard himg_sub (hN u.1).1).trans (hN u.1).2

end DiscreteBoundedGeometry

/-! ### Delone Partitions of Unity and `L²(X, μ)` Lifts -/

section DelonePartitionOfUnity

/-- A family `φ : D → X → ℝ` indexed by `D : Set X` is a *Delone partition of unity* with scale
parameters `(r, R)` if:
* each `φ u` takes values in `[0, 1]`;
* each topological support `tsupport (φ u)` is contained in `Metric.ball u.1 (2 * R)`;
* each `φ u` equals `1` on `Metric.ball u.1 (r / 6)`;
* at every point `x : X`, `{u : D | φ u x ≠ 0}` is finite and `∑' u : D, φ u x = 1`;
* there exists `L : ℝ≥0` with `0 < (L : ℝ)` such that every `φ u` is `L`-Lipschitz. -/
@[expose]
def IsDelonePartitionOfUnity {X : Type*} [MetricSpace X] (r R : ℝ) (D : Set X)
    (φ : D → X → ℝ) : Prop :=
  (∀ u : D, ∀ x : X, 0 ≤ φ u x ∧ φ u x ≤ 1) ∧
    (∀ u : D, tsupport (φ u) ⊆ Metric.ball u.1 (2 * R)) ∧
    (∀ u : D, ∀ x ∈ Metric.ball u.1 (r / 6), φ u x = 1) ∧
    (∀ x : X, {u : D | φ u x ≠ 0}.Finite) ∧
    (∀ x : X, ∑' u : D, φ u x = 1) ∧
    (∃ L : ℝ≥0, 0 < (L : ℝ) ∧ ∀ u : D, LipschitzWith L (φ u))

lemma isDelonePartitionOfUnity_def {X : Type*} [MetricSpace X] (r R : ℝ) (D : Set X)
    (φ : D → X → ℝ) :
    IsDelonePartitionOfUnity r R D φ =
      ((∀ u : D, ∀ x : X, 0 ≤ φ u x ∧ φ u x ≤ 1) ∧
        (∀ u : D, tsupport (φ u) ⊆ Metric.ball u.1 (2 * R)) ∧
        (∀ u : D, ∀ x ∈ Metric.ball u.1 (r / 6), φ u x = 1) ∧
        (∀ x : X, {u : D | φ u x ≠ 0}.Finite) ∧
        (∀ x : X, ∑' u : D, φ u x = 1) ∧
        (∃ L : ℝ≥0, 0 < (L : ℝ) ∧ ∀ u : D, LipschitzWith L (φ u))) := rfl

@[grind =]
theorem isDelonePartitionOfUnity_iff {X : Type*} [MetricSpace X] {r R : ℝ} {D : Set X}
    {φ : D → X → ℝ} :
    IsDelonePartitionOfUnity r R D φ ↔
      (∀ u : D, ∀ x : X, 0 ≤ φ u x ∧ φ u x ≤ 1) ∧
        (∀ u : D, tsupport (φ u) ⊆ Metric.ball u.1 (2 * R)) ∧
        (∀ u : D, ∀ x ∈ Metric.ball u.1 (r / 6), φ u x = 1) ∧
        (∀ x : X, {u : D | φ u x ≠ 0}.Finite) ∧
        (∀ x : X, ∑' u : D, φ u x = 1) ∧
        (∃ L : ℝ≥0, 0 < (L : ℝ) ∧ ∀ u : D, LipschitzWith L (φ u)) := Iff.rfl

section PouBasicAPI

variable {X : Type*} [MetricSpace X] {r R : ℝ} {D : Set X} {φ : D → X → ℝ}

/-- Pointwise nonnegativity of a Delone partition of unity. -/
theorem IsDelonePartitionOfUnity.nonneg (hφ : IsDelonePartitionOfUnity r R D φ) (u : D) (x : X) :
    0 ≤ φ u x :=
  (hφ.1 u x).1

/-- Pointwise unit upper bound of a Delone partition of unity. -/
theorem IsDelonePartitionOfUnity.le_one (hφ : IsDelonePartitionOfUnity r R D φ) (u : D) (x : X) :
    φ u x ≤ 1 :=
  (hφ.1 u x).2

/-- Pointwise norm bound `‖φ u x‖ ≤ 1` for a Delone partition of unity. -/
theorem IsDelonePartitionOfUnity.norm_le_one (hφ : IsDelonePartitionOfUnity r R D φ)
    (u : D) (x : X) : ‖φ u x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (hφ.nonneg u x)]
  exact hφ.le_one u x

/-- Topological support containment `tsupport (φ u) ⊆ Metric.ball u.1 (2 * R)`. -/
theorem IsDelonePartitionOfUnity.tsupport_subset (hφ : IsDelonePartitionOfUnity r R D φ)
    (u : D) : tsupport (φ u) ⊆ Metric.ball u.1 (2 * R) :=
  hφ.2.1 u

/-- Set-theoretic support containment `Function.support (φ u) ⊆ Metric.ball u.1 (2 * R)`. -/
theorem IsDelonePartitionOfUnity.support_subset (hφ : IsDelonePartitionOfUnity r R D φ)
    (u : D) : Function.support (φ u) ⊆ Metric.ball u.1 (2 * R) :=
  (subset_tsupport (φ u)).trans (hφ.tsupport_subset u)

/-- Vanishing of `φ u` outside `Metric.ball u.1 (2 * R)`. -/
theorem IsDelonePartitionOfUnity.apply_eq_zero_of_notMem_ball
    (hφ : IsDelonePartitionOfUnity r R D φ) {u : D} {x : X}
    (hx : x ∉ Metric.ball u.1 (2 * R)) : φ u x = 0 := by
  by_contra hne
  exact hx (hφ.support_subset u hne)

/-- Plateau property `φ u x = 1` on `Metric.ball u.1 (r / 6)`. -/
theorem IsDelonePartitionOfUnity.eq_one_on_ball (hφ : IsDelonePartitionOfUnity r R D φ)
    (u : D) {x : X} (hx : x ∈ Metric.ball u.1 (r / 6)) : φ u x = 1 :=
  hφ.2.2.1 u x hx

/-- Pointwise finiteness of `{u : D | φ u x ≠ 0}`. -/
theorem IsDelonePartitionOfUnity.finite_support_eval (hφ : IsDelonePartitionOfUnity r R D φ)
    (x : X) : {u : D | φ u x ≠ 0}.Finite :=
  hφ.2.2.2.1 x

/-- Pointwise summability of `u ↦ φ u x`. -/
theorem IsDelonePartitionOfUnity.summable_eval (hφ : IsDelonePartitionOfUnity r R D φ)
    (x : X) : Summable (fun u : D ↦ φ u x) :=
  summable_of_ne_finset_zero (s := (hφ.finite_support_eval x).toFinset) fun u hu ↦ by
    simpa [Set.Finite.mem_toFinset] using hu

/-- Pointwise partition-of-unity identity `∑' u : D, φ u x = 1`. -/
theorem IsDelonePartitionOfUnity.tsum_eq_one (hφ : IsDelonePartitionOfUnity r R D φ) (x : X) :
    ∑' u : D, φ u x = 1 :=
  hφ.2.2.2.2.1 x

/-- For any `v ≠ u` and `x ∈ Metric.ball u.1 (r / 6)`, nonnegativity, `φ u x = 1`, and
`∑' w, φ w x = 1` force `φ v x = 0`. -/
theorem IsDelonePartitionOfUnity.eq_zero_on_ball_of_ne (hφ : IsDelonePartitionOfUnity r R D φ)
    {u v : D} (hvu : v ≠ u) {x : X} (hx : x ∈ Metric.ball u.1 (r / 6)) :
    φ v x = 0 := by
  classical
  let s : Finset D := insert u (hφ.finite_support_eval x).toFinset
  have hsum_eq : ∑ w ∈ s, φ w x = 1 := by
    rw [← hφ.tsum_eq_one x, tsum_eq_sum]
    intro w hw
    have hw' : w ∉ (hφ.finite_support_eval x).toFinset :=
      fun hm ↦ hw (Finset.mem_insert_of_mem hm)
    simpa [Set.Finite.mem_toFinset] using hw'
  have hu_mem : u ∈ s := Finset.mem_insert_self u _
  rw [← Finset.add_sum_erase s _ hu_mem, hφ.eq_one_on_ball u hx] at hsum_eq
  have herase_zero : ∑ w ∈ s.erase u, φ w x = 0 := by linarith
  have hall_zero : ∀ w ∈ s.erase u, φ w x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ hφ.nonneg w x).mp herase_zero
  by_cases hvs : v ∈ s
  · exact hall_zero v (Finset.mem_erase.mpr ⟨hvu, hvs⟩)
  · have hv' : v ∉ (hφ.finite_support_eval x).toFinset :=
      fun hm ↦ hvs (Finset.mem_insert_of_mem hm)
    simpa [Set.Finite.mem_toFinset] using hv'

/-- Every member `φ u` of a Delone partition of unity is continuous. -/
theorem IsDelonePartitionOfUnity.continuous (hφ : IsDelonePartitionOfUnity r R D φ) (u : D) :
    Continuous (φ u) := by
  obtain ⟨L, _, hL⟩ := hφ.2.2.2.2.2
  exact (hL u).continuous

end PouBasicAPI

section PouL2

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Over a Borel metric measure space `(X, d, μ)` of bounded geometry, every complexified member
`x ↦ (φ u x : ℂ)` of a Delone partition of unity belongs to `MemLp · 2 μ`. -/
theorem IsDelonePartitionOfUnity.memLp_complex {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) (u : D) :
    MemLp (fun x ↦ (φ u x : ℂ)) 2 μ := by
  have hB_meas : MeasurableSet (Metric.ball u.1 (2 * R)) := Metric.isOpen_ball.measurableSet
  have hB_ne : μ (Metric.ball u.1 (2 * R)) ≠ ⊤ := hμ.measure_ball_ne_top u.1 (2 * R)
  have hind : MemLp ((Metric.ball u.1 (2 * R)).indicator (fun _ : X ↦ (1 : ℝ))) 2 μ :=
    memLp_indicator_const 2 hB_meas.nullMeasurableSet (1 : ℝ) (Or.inr hB_ne)
  have hmeas : AEStronglyMeasurable (fun x ↦ (φ u x : ℂ)) μ :=
    (Complex.continuous_ofReal.comp (hφ.continuous u)).aestronglyMeasurable
  refine MemLp.mono hind hmeas (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Metric.ball u.1 (2 * R)
  · rw [Set.indicator_of_mem hx, Complex.norm_real, norm_one]
    exact hφ.norm_le_one u x
  · rw [Set.indicator_of_notMem hx, hφ.apply_eq_zero_of_notMem_ball hx, Complex.ofReal_zero,
      norm_zero, norm_zero]

/-- Canonical `L²(X, μ)` element attached to `φ u` for a Delone partition of unity `φ`. -/
@[expose]
noncomputable def delonePouL2 {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) (u : D) :
    Lp ℂ 2 μ :=
  (hφ.memLp_complex hμ u).toLp (fun x ↦ (φ u x : ℂ))

lemma delonePouL2_def {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) (u : D) :
    delonePouL2 hμ hφ u = (hφ.memLp_complex hμ u).toLp (fun x ↦ (φ u x : ℂ)) := rfl

/-- Almost-everywhere evaluation of `delonePouL2` as `x ↦ (φ u x : ℂ)`. -/
theorem coeFn_delonePouL2 {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) (u : D) :
    (delonePouL2 hμ hφ u : X → ℂ) =ᵐ[μ] fun x ↦ (φ u x : ℂ) :=
  MemLp.coeFn_toLp (hφ.memLp_complex hμ u)

end PouL2

/-! ### Existence of Lipschitz Delone Partitions of Unity -/

section ExistenceOfPou

variable {X : Type*} [MetricSpace X]

private noncomputable def deloneExclUnion (r : ℝ) (D : Set X) (u : D) : Set X :=
  ⋃ (v : D) (_ : v ≠ u), Metric.closedBall v.1 (r / 6)

private noncomputable def deloneCoverSet (r R : ℝ) (D : Set X) (u : D) : Set X :=
  Metric.ball u.1 (3 * R / 2) \ deloneExclUnion r D u

private lemma isClosed_deloneExclUnion {r : ℝ} (hr : 0 < r) {D : Set X}
    (hdisc : IsRDiscrete r D) (u : D) :
    IsClosed (deloneExclUnion r D u) := by
  rw [← isOpen_compl_iff]
  refine Metric.isOpen_iff.mpr fun x hx ↦ ?_
  by_cases hex : ∃ v : D, v ≠ u ∧ (Metric.ball x (r / 3) ∩ Metric.closedBall v.1 (r / 6)).Nonempty
  · obtain ⟨v₀, hv₀u, z₀, hz₀_ball, hz₀_cb⟩ := hex
    have hx_not_cb : x ∉ Metric.closedBall v₀.1 (r / 6) :=
      fun hmem ↦ hx (Set.mem_iUnion₂.mpr ⟨v₀, hv₀u, hmem⟩)
    have hpos : 0 < min (r / 3) (dist x v₀.1 - r / 6) :=
      lt_min (by positivity) (sub_pos.mpr (not_le.mp (Metric.mem_closedBall.not.mp hx_not_cb)))
    refine ⟨min (r / 3) (dist x v₀.1 - r / 6), hpos, fun y hy hmem ↦ ?_⟩
    obtain ⟨v, _, hy_cb⟩ := Set.mem_iUnion₂.mp hmem
    have hy_r3 : dist y x < r / 3 := (Metric.mem_ball.mp hy).trans_le (min_le_left _ _)
    have hvv₀ : v = v₀ := by
      by_contra hne
      have hd1 : dist z₀ x < r / 3 := Metric.mem_ball.mp hz₀_ball
      have hd2 : dist z₀ v₀.1 ≤ r / 6 := Metric.mem_closedBall.mp hz₀_cb
      have hd3 : dist y v.1 ≤ r / 6 := Metric.mem_closedBall.mp hy_cb
      have hge : r ≤ dist v.1 v₀.1 := hdisc v.1 v.2 v₀.1 v₀.2 (Subtype.coe_ne_coe.mpr hne)
      have htri1 : dist v.1 v₀.1 ≤ dist v.1 y + dist y x + dist x z₀ + dist z₀ v₀.1 :=
        (dist_triangle4 v.1 y x v₀.1).trans (by linarith [dist_triangle x z₀ v₀.1])
      rw [dist_comm v.1 y, dist_comm x z₀] at htri1
      linarith
    subst hvv₀
    have hy_lt : dist y x < dist x v.1 - r / 6 :=
      (Metric.mem_ball.mp hy).trans_le (min_le_right _ _)
    have hy_le : dist y v.1 ≤ r / 6 := Metric.mem_closedBall.mp hy_cb
    have htri : dist x v.1 ≤ dist x y + dist y v.1 := dist_triangle x y v.1
    rw [dist_comm x y] at htri
    linarith
  · push Not at hex
    refine ⟨r / 3, by positivity, fun y hy hmem ↦ ?_⟩
    obtain ⟨v, hvu, hy_cb⟩ := Set.mem_iUnion₂.mp hmem
    exact Set.notMem_empty y (hex v hvu ▸ ⟨hy, hy_cb⟩)

private lemma isOpen_deloneCoverSet {r R : ℝ} (hr : 0 < r) {D : Set X}
    (hdisc : IsRDiscrete r D) (u : D) :
    IsOpen (deloneCoverSet r R D u) :=
  Metric.isOpen_ball.sdiff (isClosed_deloneExclUnion hr hdisc u)

private lemma dist_le_of_lt_five_twelfths {r R : ℝ} {D : Set X}
    (hD : IsDeloneWith r R D) {u : D} {x : X} (hxu : dist x u.1 < 5 * r / 12) :
    dist x u.1 ≤ R := by
  have hr : 0 < r := hD.1
  obtain ⟨w, hwD, hxw⟩ := hD.2.2.2 x
  by_cases hwu : w = u.1
  · subst hwu; exact hxw
  · have hge : r ≤ dist u.1 w := hD.2.2.1 u.1 u.2 w hwD (Ne.symm hwu)
    have htri : dist u.1 w ≤ dist u.1 x + dist x w := dist_triangle u.1 x w
    rw [dist_comm u.1 x] at htri
    linarith

private lemma exists_ball_subset_deloneCoverSet {r R : ℝ} {D : Set X}
    (hD : IsDeloneWith r R D) (x : X) :
    ∃ u : D, Metric.ball x (min (r / 4) (R / 4)) ⊆ deloneCoverSet r R D u := by
  set a : ℝ := min (r / 4) (R / 4)
  have ha_r : a ≤ r / 4 := min_le_left _ _
  have ha_R : a ≤ R / 4 := min_le_right _ _
  have hr_pos : 0 < r := hD.1
  have hR_pos : 0 < R := hD.2.1
  by_cases hnear : ∃ u : D, dist x u.1 < 5 * r / 12
  · obtain ⟨u, hxu⟩ := hnear
    have hxu_R : dist x u.1 ≤ R := dist_le_of_lt_five_twelfths hD hxu
    refine ⟨u, fun y hy ↦ ⟨?_, ?_⟩⟩
    · have hyx : dist y x < a := Metric.mem_ball.mp hy
      exact Metric.mem_ball.mpr ((dist_triangle y x u.1).trans_lt (by linarith))
    · intro hmem
      obtain ⟨v, hvu, hyv⟩ := Set.mem_iUnion₂.mp hmem
      have hyx : dist y x < a := Metric.mem_ball.mp hy
      have hyv' : dist y v.1 ≤ r / 6 := Metric.mem_closedBall.mp hyv
      have hge : r ≤ dist u.1 v.1 := hD.2.2.1 u.1 u.2 v.1 v.2 (Subtype.coe_ne_coe.mpr hvu.symm)
      have htri : dist u.1 v.1 ≤ dist u.1 x + dist x y + dist y v.1 :=
        dist_triangle4 u.1 x y v.1
      rw [dist_comm u.1 x, dist_comm x y] at htri
      linarith
  · push Not at hnear
    obtain ⟨u₀, hu₀D, hxu₀⟩ := hD.2.2.2 x
    let u : D := ⟨u₀, hu₀D⟩
    refine ⟨u, fun y hy ↦ ⟨?_, ?_⟩⟩
    · have hyx : dist y x < a := Metric.mem_ball.mp hy
      exact Metric.mem_ball.mpr ((dist_triangle y x u.1).trans_lt (by linarith))
    · intro hmem
      obtain ⟨v, _, hyv⟩ := Set.mem_iUnion₂.mp hmem
      have hyx : dist y x < a := Metric.mem_ball.mp hy
      have hyv' : dist y v.1 ≤ r / 6 := Metric.mem_closedBall.mp hyv
      have hxv : 5 * r / 12 ≤ dist x v.1 := hnear v
      have htri : dist x v.1 ≤ dist x y + dist y v.1 := dist_triangle x y v.1
      rw [dist_comm x y] at htri
      linarith

private lemma ball_r_div_six_subset_deloneCoverSet {r R : ℝ} {D : Set X}
    (hD : IsDeloneWith r R D) (u : D) :
    Metric.ball u.1 (r / 6) ⊆ deloneCoverSet r R D u := by
  have hr : 0 < r := hD.1
  have hR : 0 < R := hD.2.1
  intro x hx
  have hxu : dist x u.1 < r / 6 := Metric.mem_ball.mp hx
  have hxu_R : dist x u.1 ≤ R := dist_le_of_lt_five_twelfths hD (by linarith)
  refine ⟨Metric.mem_ball.mpr (by linarith), fun hmem ↦ ?_⟩
  obtain ⟨v, hvu, hxv⟩ := Set.mem_iUnion₂.mp hmem
  have hxv' : dist x v.1 ≤ r / 6 := Metric.mem_closedBall.mp hxv
  have hge : r ≤ dist u.1 v.1 := hD.2.2.1 u.1 u.2 v.1 v.2 (Subtype.coe_ne_coe.mpr hvu.symm)
  have htri : dist u.1 v.1 ≤ dist u.1 x + dist x v.1 := dist_triangle u.1 x v.1
  rw [dist_comm u.1 x] at htri
  linarith

private noncomputable def deloneBump (r R : ℝ) (D : Set X) (u : D) (x : X) : ℝ := by
  classical
  exact if (deloneCoverSet r R D u)ᶜ.Nonempty then
    min (min (r / 4) (R / 4)) (Metric.infDist x (deloneCoverSet r R D u)ᶜ)
  else
    min (r / 4) (R / 4)

private lemma deloneBump_nonneg_and_le {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (D : Set X)
    (u : D) (x : X) :
    0 ≤ deloneBump r R D u x ∧ deloneBump r R D u x ≤ min (r / 4) (R / 4) := by
  have ha : 0 < min (r / 4) (R / 4) := lt_min (by positivity) (by positivity)
  unfold deloneBump
  split_ifs
  · exact ⟨le_min ha.le Metric.infDist_nonneg, min_le_left _ _⟩
  · exact ⟨ha.le, le_rfl⟩

private lemma deloneBump_pos_iff_mem {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    (u : D) (x : X) :
    0 < deloneBump r R D u x ↔ x ∈ deloneCoverSet r R D u := by
  have ha : 0 < min (r / 4) (R / 4) := lt_min (by linarith [hD.1]) (by linarith [hD.2.1])
  have hclosed : IsClosed (deloneCoverSet r R D u)ᶜ :=
    (isOpen_deloneCoverSet hD.1 hD.2.2.1 u).isClosed_compl
  unfold deloneBump
  split_ifs with hne
  · rw [lt_min_iff, and_iff_right ha, ← hclosed.notMem_iff_infDist_pos hne, Set.notMem_compl_iff]
  · rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hne
    simp [hne, ha]

private lemma deloneBump_ne_zero_iff_mem {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    (u : D) (x : X) :
    deloneBump r R D u x ≠ 0 ↔ x ∈ deloneCoverSet r R D u := by
  rw [← (deloneBump_nonneg_and_le hD.1 hD.2.1 D u x).1.lt_iff_ne', deloneBump_pos_iff_mem hD]

private lemma deloneBump_eq_lebesgue_of_ball_subset {r R : ℝ} (D : Set X) {u : D} {x : X}
    (hsub : Metric.ball x (min (r / 4) (R / 4)) ⊆ deloneCoverSet r R D u) :
    deloneBump r R D u x = min (r / 4) (R / 4) := by
  unfold deloneBump
  split_ifs with hne
  · refine min_eq_left ((Metric.le_infDist hne).mpr fun z hz ↦ ?_)
    by_contra hlt
    push Not at hlt
    exact hz (hsub (Metric.mem_ball.mpr (dist_comm z x ▸ hlt)))
  · rfl

private lemma lipschitzWith_one_deloneBump (r R : ℝ) (D : Set X) (u : D) :
    LipschitzWith 1 (deloneBump r R D u) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul]
  unfold deloneBump
  split_ifs
  · have hlip := (Metric.lipschitz_infDist_pt (deloneCoverSet r R D u)ᶜ).dist_le_mul x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
    rw [Real.dist_eq]
    set a : ℝ := min (r / 4) (R / 4)
    set dx : ℝ := Metric.infDist x (deloneCoverSet r R D u)ᶜ
    set dy : ℝ := Metric.infDist y (deloneCoverSet r R D u)ᶜ
    rcases min_cases a dx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
      rcases min_cases a dy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
      rw [hx1, hy1]
    · simp [dist_nonneg]
    · rw [abs_le]
      obtain ⟨h1, h2⟩ := abs_le.mp hlip
      exact ⟨by linarith, by linarith⟩
    · rw [abs_le]
      obtain ⟨h1, h2⟩ := abs_le.mp hlip
      exact ⟨by linarith, by linarith⟩
    · exact hlip
  · simp [dist_nonneg]

private lemma lipschitzWith_div_of_lower_bound {h S : X → ℝ} {a : ℝ} {N : ℕ}
    (ha : 0 < a) (hlip_h : LipschitzWith 1 h)
    (hS_ge : ∀ x : X, a ≤ S x)
    (hdiv_bounds : ∀ x : X, 0 ≤ h x / S x ∧ h x / S x ≤ 1)
    (hdiff_S : ∀ x y : X, dist x y < a → |S y - S x| ≤ (N : ℝ) * dist x y) :
    LipschitzWith ⟨((N : ℝ) + 1) / a, div_nonneg (by positivity) ha.le⟩
      (fun x ↦ h x / S x) := by
  let L_real : ℝ := ((N : ℝ) + 1) / a
  have hL_pos : 0 < L_real := div_pos (by positivity) ha
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  change dist (h x / S x) (h y / S y) ≤ L_real * dist x y
  rcases le_or_gt a (dist x y) with hfar | hclose
  · have h1 : dist (h x / S x) (h y / S y) ≤ 1 := by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [hdiv_bounds x, hdiv_bounds y],
        by linarith [hdiv_bounds x, hdiv_bounds y]⟩
    calc dist (h x / S x) (h y / S y)
      _ ≤ 1 := h1
      _ ≤ (N : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg N)
      _ = L_real * a := by simp [L_real, div_mul_cancel₀ _ ha.ne']
      _ ≤ L_real * dist x y := mul_le_mul_of_nonneg_left hfar hL_pos.le
  · have hSx_pos : 0 < S x := ha.trans_le (hS_ge x)
    have hSy_pos : 0 < S y := ha.trans_le (hS_ge y)
    have hdiff_h : |h x - h y| ≤ dist x y := by
      have hb := hlip_h.dist_le_mul x y
      rwa [NNReal.coe_one, one_mul, Real.dist_eq] at hb
    have halg : h x / S x - h y / S y =
        (h x - h y + (h y / S y) * (S y - S x)) / S x := by
      field_simp [hSx_pos.ne', hSy_pos.ne']
      ring
    rw [Real.dist_eq, halg, abs_div, abs_of_pos hSx_pos]
    have hnum_le :
        |h x - h y + (h y / S y) * (S y - S x)| ≤ ((N : ℝ) + 1) * dist x y := by
      calc |h x - h y + (h y / S y) * (S y - S x)|
        _ ≤ |h x - h y| + |(h y / S y) * (S y - S x)| := abs_add_le _ _
        _ = |h x - h y| + (h y / S y) * |S y - S x| := by
            rw [abs_mul, abs_of_nonneg (hdiv_bounds y).1]
        _ ≤ dist x y + 1 * ((N : ℝ) * dist x y) :=
            add_le_add hdiff_h
              (mul_le_mul (hdiv_bounds y).2 (hdiff_S x y hclose) (abs_nonneg _) zero_le_one)
        _ = ((N : ℝ) + 1) * dist x y := by ring
    calc |h x - h y + (h y / S y) * (S y - S x)| / S x
      _ ≤ (((N : ℝ) + 1) * dist x y) / S x :=
          div_le_div_of_nonneg_right hnum_le hSx_pos.le
      _ ≤ (((N : ℝ) + 1) * dist x y) / a :=
          div_le_div_of_nonneg_left (by positivity) ha (hS_ge x)
      _ = L_real * dist x y := by simp [L_real, mul_div_right_comm]

/-- Every `(r, R)`-Delone subset `D` of a Borel metric measure space `(X, d, μ)` of bounded
geometry admits a Lipschitz Delone partition of unity `φ : D → X → ℝ`. -/
theorem exists_isDelonePartitionOfUnity [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ) {r R : ℝ} {D : Set X}
    (hD : IsDeloneWith r R D) :
    ∃ φ : D → X → ℝ, IsDelonePartitionOfUnity r R D φ := by
  classical
  have hr : 0 < r := hD.1
  have hR : 0 < R := hD.2.1
  set a : ℝ := min (r / 4) (R / 4)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  obtain ⟨N, hN⟩ := hμ.exists_inter_closedBall_ncard_le hr hD.2.2.1 (2 * R) (by positivity)
  let activeSet (x : X) : Set D := {v : D | v.1 ∈ Metric.closedBall x (2 * R)}
  have hactive_fin : ∀ x : X, (activeSet x).Finite ∧ (activeSet x).ncard ≤ N := fun x ↦ by
    have himg : (Subtype.val : D → X) '' activeSet x ⊆ D ∩ Metric.closedBall x (2 * R) := by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨v.2, hv⟩
    have hfin : (activeSet x).Finite :=
      ((hN x).1.subset himg).of_finite_image Subtype.val_injective.injOn
    refine ⟨hfin, ?_⟩
    rw [← Set.ncard_image_of_injective (activeSet x) Subtype.val_injective]
    exact (Set.ncard_le_ncard himg (hN x).1).trans (hN x).2
  let K (x : X) : Finset D := (hactive_fin x).1.toFinset
  have hK_card : ∀ x : X, (K x).card ≤ N := fun x ↦ by
    rw [← Set.ncard_eq_toFinset_card _ (hactive_fin x).1]
    exact (hactive_fin x).2
  have hbump_mem_K : ∀ {x y : X} {v : D}, dist x y ≤ a →
      deloneBump r R D v y ≠ 0 → v ∈ K x := by
    intro x y v hxy hne
    have hy_mem : y ∈ deloneCoverSet r R D v := (deloneBump_ne_zero_iff_mem hD v y).mp hne
    have hyv : dist y v.1 < 3 * R / 2 := Metric.mem_ball.mp hy_mem.1
    have ha_R : a ≤ R / 4 := min_le_right _ _
    have hvx : dist v.1 x ≤ 2 * R := by
      have htri : dist v.1 x ≤ dist v.1 y + dist y x := dist_triangle v.1 y x
      rw [dist_comm v.1 y, dist_comm y x] at htri
      linarith
    exact (hactive_fin x).1.mem_toFinset.mpr (Metric.mem_closedBall.mpr hvx)
  let S (x : X) : ℝ := ∑' v : D, deloneBump r R D v x
  have hS_eq_sum : ∀ {x y : X}, dist x y ≤ a → S y = ∑ v ∈ K x, deloneBump r R D v y :=
    fun hxy ↦ tsum_eq_sum fun v hv ↦ by
      by_contra hne
      exact hv (hbump_mem_K hxy hne)
  have hS_ge_a : ∀ x : X, a ≤ S x := fun x ↦ by
    obtain ⟨u, hu_sub⟩ := exists_ball_subset_deloneCoverSet hD x
    have hu_eq : deloneBump r R D u x = a := deloneBump_eq_lebesgue_of_ball_subset D hu_sub
    have hu_mem : u ∈ K x := hbump_mem_K (by simp [ha.le]) (hu_eq ▸ ha.ne')
    rw [hS_eq_sum (x := x) (y := x) (by simp [ha.le])]
    calc a = deloneBump r R D u x := hu_eq.symm
      _ ≤ ∑ v ∈ K x, deloneBump r R D v x :=
          Finset.single_le_sum (fun v _ ↦ (deloneBump_nonneg_and_le hr hR D v x).1) hu_mem
  have hS_pos : ∀ x : X, 0 < S x := fun x ↦ ha.trans_le (hS_ge_a x)
  let φ (u : D) (x : X) : ℝ := deloneBump r R D u x / S x
  have hφ_bounds : ∀ u : D, ∀ x : X, 0 ≤ φ u x ∧ φ u x ≤ 1 := fun u x ↦ by
    refine ⟨div_nonneg (deloneBump_nonneg_and_le hr hR D u x).1 (hS_pos x).le, ?_⟩
    rw [div_le_one (hS_pos x)]
    by_cases h0 : deloneBump r R D u x = 0
    · rw [h0]; exact (hS_pos x).le
    · rw [hS_eq_sum (x := x) (y := x) (by simp [ha.le])]
      exact Finset.single_le_sum (fun v _ ↦ (deloneBump_nonneg_and_le hr hR D v x).1)
        (hbump_mem_K (by simp [ha.le]) h0)
  have hφ_supp : ∀ u : D, Function.support (φ u) ⊆ Metric.ball u.1 (3 * R / 2) := fun u x hx ↦
    ((deloneBump_ne_zero_iff_mem hD u x).mp fun h0 ↦ hx (by simp [φ, h0])).1
  have hφ_tsupp : ∀ u : D, tsupport (φ u) ⊆ Metric.ball u.1 (2 * R) := fun u ↦ calc
    tsupport (φ u) = closure (Function.support (φ u)) := rfl
    _ ⊆ closure (Metric.ball u.1 (3 * R / 2)) := closure_mono (hφ_supp u)
    _ ⊆ Metric.closedBall u.1 (3 * R / 2) := Metric.closure_ball_subset_closedBall
    _ ⊆ Metric.ball u.1 (2 * R) := Metric.closedBall_subset_ball (by linarith)
  have hφ_one : ∀ u : D, ∀ x ∈ Metric.ball u.1 (r / 6), φ u x = 1 := by
    intro u x hx
    have hu_pos : 0 < deloneBump r R D u x :=
      (deloneBump_pos_iff_mem hD u x).mpr (ball_r_div_six_subset_deloneCoverSet hD u hx)
    have hS_single : S x = deloneBump r R D u x :=
      tsum_eq_single u fun v hvu ↦ by
        by_contra hne
        exact ((deloneBump_ne_zero_iff_mem hD v x).mp hne).2
          (Set.mem_iUnion₂.mpr ⟨u, hvu.symm, Metric.ball_subset_closedBall hx⟩)
    change deloneBump r R D u x / S x = 1
    rw [hS_single, div_self hu_pos.ne']
  have hφ_fin : ∀ x : X, {u : D | φ u x ≠ 0}.Finite := fun x ↦
    (hactive_fin x).1.subset fun u hu ↦
      (hactive_fin x).1.mem_toFinset.mp
        (hbump_mem_K (x := x) (y := x) (by simp [ha.le]) fun h0 ↦ hu (by simp [φ, h0]))
  have hφ_tsum : ∀ x : X, ∑' u : D, φ u x = 1 := fun x ↦ by
    have hsum_phi : ∑' u : D, φ u x = ∑ u ∈ K x, deloneBump r R D u x / S x :=
      tsum_eq_sum fun u hu ↦ by
        have h0 : deloneBump r R D u x = 0 := by
          by_contra hne
          exact hu (hbump_mem_K (by simp [ha.le]) hne)
        simp [φ, h0]
    rw [hsum_phi, ← Finset.sum_div, ← hS_eq_sum (x := x) (y := x) (by simp [ha.le]),
      div_self (hS_pos x).ne']
  have hdiff_S : ∀ x y : X, dist x y < a → |S y - S x| ≤ (N : ℝ) * dist x y := by
    intro x y hclose
    rw [hS_eq_sum hclose.le, hS_eq_sum (x := x) (y := x) (by simp [ha.le]),
      ← Finset.sum_sub_distrib]
    calc |∑ v ∈ K x, (deloneBump r R D v y - deloneBump r R D v x)|
      _ ≤ ∑ v ∈ K x, |deloneBump r R D v y - deloneBump r R D v x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v ∈ K x, dist x y := Finset.sum_le_sum fun v _ ↦ by
          have hlip := (lipschitzWith_one_deloneBump r R D v).dist_le_mul y x
          rwa [NNReal.coe_one, one_mul, dist_comm y x, Real.dist_eq] at hlip
      _ = ((K x).card : ℝ) * dist x y := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * dist x y :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hK_card x)) dist_nonneg
  let L : ℝ≥0 := ⟨((N : ℝ) + 1) / a, div_nonneg (by positivity) ha.le⟩
  exact ⟨φ, hφ_bounds, hφ_tsupp, hφ_one, hφ_fin, hφ_tsum,
    ⟨L, div_pos (by positivity) ha, fun u ↦
      lipschitzWith_div_of_lower_bound ha (lipschitzWith_one_deloneBump r R D u)
        hS_ge_a (hφ_bounds u) hdiff_S⟩⟩

end ExistenceOfPou

end DelonePartitionOfUnity

/-! ### Gram Matrix Entries, the Bounded Gram Operator `G^D`, and Coercivity -/

section GramOperator

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The `(u, v)` Gram matrix entry `⟨φ_u, φ_v⟩_{L²(X, μ)} = ∫ conj(φ_u) φ_v dμ` associated to a
Delone partition of unity `φ`. -/
@[expose]
noncomputable def gramEntry {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ)
    (u v : D) : ℂ :=
  ⟪delonePouL2 hμ hφ u, delonePouL2 hμ hφ v⟫_ℂ

lemma gramEntry_def {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ)
    (u v : D) :
    gramEntry hμ hφ u v = ⟪delonePouL2 hμ hφ u, delonePouL2 hμ hφ v⟫_ℂ := rfl

/-- Pointwise products `x ↦ φ u x * φ v x` of a Delone partition of unity are `μ`-integrable on
any Borel metric measure space of bounded geometry. -/
theorem integrable_mul_delonePou {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ)
    (u v : D) :
    Integrable (fun x ↦ φ u x * φ v x) μ := by
  have hint_c : Integrable (fun x ↦ ⟪(delonePouL2 hμ hφ u : X → ℂ) x,
      (delonePouL2 hμ hφ v : X → ℂ) x⟫_ℂ) μ :=
    L2.integrable_inner (delonePouL2 hμ hφ u) (delonePouL2 hμ hφ v)
  have hae : (fun x ↦ RCLike.re ⟪(delonePouL2 hμ hφ u : X → ℂ) x,
      (delonePouL2 hμ hφ v : X → ℂ) x⟫_ℂ) =ᵐ[μ] fun x ↦ φ u x * φ v x := by
    filter_upwards [coeFn_delonePouL2 hμ hφ u, coeFn_delonePouL2 hμ hφ v] with x hxu hxv
    rw [hxu, hxv]
    simp [mul_comm]
  exact Integrable.congr hint_c.re hae

/-- Explicit Bochner integral representation of `gramEntry`:
`gramEntry hμ hφ u v = ((∫ x, φ u x * φ v x ∂μ : ℝ) : ℂ)`. -/
theorem gramEntry_eq_integral {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ)
    (u v : D) :
    gramEntry hμ hφ u v = ((∫ x, φ u x * φ v x ∂μ : ℝ) : ℂ) := by
  rw [gramEntry_def, L2.inner_def]
  have hae : (fun x ↦ ⟪(delonePouL2 hμ hφ u : X → ℂ) x,
      (delonePouL2 hμ hφ v : X → ℂ) x⟫_ℂ) =ᵐ[μ] fun x ↦ ((φ u x * φ v x : ℝ) : ℂ) := by
    filter_upwards [coeFn_delonePouL2 hμ hφ u, coeFn_delonePouL2 hμ hφ v] with x hxu hxv
    rw [hxu, hxv]
    simp [mul_comm]
  rw [integral_congr_ae hae, integral_complex_ofReal]

/-- Symmetry of the real-valued Gram matrix entries: `gramEntry hμ hφ u v = gramEntry hμ hφ v u`. -/
theorem gramEntry_comm {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ)
    (u v : D) :
    gramEntry hμ hφ u v = gramEntry hμ hφ v u := by
  rw [gramEntry_eq_integral, gramEntry_eq_integral]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm (φ u x) (φ v x))

/-- Complex conjugation leaves `gramEntry` invariant because `φ` is real-valued. -/
@[simp, grind =]
theorem star_gramEntry {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ)
    (u v : D) :
    star (gramEntry hμ hφ u v) = gramEntry hμ hφ u v := by
  rw [gramEntry_eq_integral, Complex.star_def, Complex.conj_ofReal]

/-- Finite-propagation vanishing of `gramEntry`: whenever `4 * R < dist u v`,
`Metric.ball u.1 (2 * R)` and `Metric.ball v.1 (2 * R)` are disjoint and
`gramEntry hμ hφ u v = 0`. -/
theorem gramEntry_eq_zero_of_lt_dist {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ)
    {u v : D} (huv : 4 * R < dist u v) :
    gramEntry hμ hφ u v = 0 := by
  rw [gramEntry_eq_integral]
  have hzero : (fun x ↦ φ u x * φ v x) = fun _ ↦ (0 : ℝ) := by
    ext x
    by_cases hxu : x ∈ Metric.ball u.1 (2 * R)
    · have hxv : x ∉ Metric.ball v.1 (2 * R) := fun hxv ↦ by
        have htri : dist u.1 v.1 ≤ dist u.1 x + dist x v.1 := dist_triangle u.1 x v.1
        have h1 : dist x u.1 < 2 * R := Metric.mem_ball.mp hxu
        have h2 : dist x v.1 < 2 * R := Metric.mem_ball.mp hxv
        rw [dist_comm u.1 x] at htri
        rw [Subtype.dist_eq] at huv
        linarith
      rw [hφ.apply_eq_zero_of_notMem_ball hxv, mul_zero]
    · rw [hφ.apply_eq_zero_of_notMem_ball hxu, zero_mul]
  rw [hzero, integral_zero, Complex.ofReal_zero]

/-- Entrywise norm bound `‖gramEntry hμ hφ u v‖ ≤ (μ (Metric.ball u.1 (2 * R))).toReal`. -/
theorem norm_gramEntry_le_toReal {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ)
    (u v : D) :
    ‖gramEntry hμ hφ u v‖ ≤ (μ (Metric.ball u.1 (2 * R))).toReal := by
  rw [gramEntry_eq_integral, Complex.norm_real]
  have hnonneg : 0 ≤ ∫ x, φ u x * φ v x ∂μ :=
    integral_nonneg fun x ↦ mul_nonneg (hφ.nonneg u x) (hφ.nonneg v x)
  rw [Real.norm_of_nonneg hnonneg]
  have hB_meas : MeasurableSet (Metric.ball u.1 (2 * R)) := Metric.isOpen_ball.measurableSet
  have hB_ne : μ (Metric.ball u.1 (2 * R)) ≠ ⊤ := hμ.measure_ball_ne_top u.1 (2 * R)
  have hind_int : Integrable ((Metric.ball u.1 (2 * R)).indicator (fun _ : X ↦ (1 : ℝ))) μ :=
    (integrableOn_const (hs := hB_ne)).integrable_indicator hB_meas
  have hle : ∫ x, φ u x * φ v x ∂μ ≤
      ∫ x, (Metric.ball u.1 (2 * R)).indicator (fun _ : X ↦ (1 : ℝ)) x ∂μ := by
    refine integral_mono (integrable_mul_delonePou hμ hφ u v) hind_int fun x ↦ ?_
    by_cases hx : x ∈ Metric.ball u.1 (2 * R)
    · rw [Set.indicator_of_mem hx]
      exact (mul_le_of_le_one_right (hφ.nonneg u x) (hφ.le_one v x)).trans (hφ.le_one u x)
    · rw [Set.indicator_of_notMem hx, hφ.apply_eq_zero_of_notMem_ball hx, zero_mul]
  rw [integral_indicator_const (1 : ℝ) hB_meas, smul_eq_mul, mul_one, Measure.real_def] at hle
  exact hle

/-- Uniform entrywise norm bound `‖gramEntry hμ hφ u v‖ ≤ C` from any uniform upper bound
`μ (Metric.ball x (2 * R)) ≤ ENNReal.ofReal C` (`0 ≤ C`). -/
theorem norm_gramEntry_le_of_measure_ball_le {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R C : ℝ} {D : Set X} {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ)
    (hC₀ : 0 ≤ C) (hC : ∀ x : X, μ (Metric.ball x (2 * R)) ≤ ENNReal.ofReal C)
    (u v : D) :
    ‖gramEntry hμ hφ u v‖ ≤ C :=
  (norm_gramEntry_le_toReal hμ hφ u v).trans <| by
    rw [← ENNReal.toReal_ofReal hC₀]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hC u.1)

private noncomputable def gramOperatorBound {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D) : ℝ :=
  (hμ (2 * R) (by linarith [hD.2.1])).choose_spec.2.choose

omit [BorelSpace X] in
private lemma gramOperatorBound_nonneg {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D) :
    0 ≤ gramOperatorBound hμ hD :=
  (hμ (2 * R) (by linarith [hD.2.1])).choose_spec.2.choose_spec.1.le

private lemma norm_gramEntry_le_gramOperatorBound {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) (u v : D) :
    ‖gramEntry hμ hφ u v‖ ≤ gramOperatorBound hμ hD :=
  norm_gramEntry_le_of_measure_ball_le hμ hφ (gramOperatorBound_nonneg hμ hD)
    (fun x ↦ ((hμ (2 * R) (by linarith [hD.2.1])).choose_spec.2.choose_spec.2 x).2) u v

private noncomputable def gramOperatorSliceN {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D) : ℕ :=
  ((hμ.hasBoundedGeometryDiscrete_of_isRDiscrete hD.1 hD.2.2.1).exists_slice_bound (4 * R)).choose

private lemma gramOperatorSlice_spec {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D) :
    (∀ u : D, {v : D | dist u v ≤ 4 * R}.Finite ∧
      {v : D | dist u v ≤ 4 * R}.ncard ≤ gramOperatorSliceN hμ hD) ∧
    (∀ v : D, {u : D | dist u v ≤ 4 * R}.Finite ∧
      {u : D | dist u v ≤ 4 * R}.ncard ≤ gramOperatorSliceN hμ hD) :=
  ((hμ.hasBoundedGeometryDiscrete_of_isRDiscrete hD.1 hD.2.2.1).exists_slice_bound
    (4 * R)).choose_spec

/-- The bounded Gram operator `G^D : ℓ²(D, ℂ) →L[ℂ] ℓ²(D, ℂ)` with matrix entries
`gramEntry hμ hφ u v = ⟨φ_u, φ_v⟩_{L²(X, μ)}`, constructed via the Schur kernel test of
propagation `4 * R`. -/
noncomputable def gramOperator {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2 :=
  ContinuousLinearMap.ofBoundedPropKernel (gramEntry hμ hφ)
    (gramOperatorBound_nonneg hμ hD)
    (norm_gramEntry_le_gramOperatorBound hμ hD hφ)
    (gramOperatorSlice_spec hμ hD).1
    (gramOperatorSlice_spec hμ hD).2

/-- Unconditional series formula `(gramOperator hμ hD hφ ξ) u = ∑' v : D, gramEntry hμ hφ u v * ξ v`
on `ℓ²(D, ℂ)`. -/
theorem gramOperator_apply_tsum {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ)
    (ξ : lp (fun _ : D ↦ ℂ) 2) (u : D) :
    gramOperator hμ hD hφ ξ u = ∑' v : D, gramEntry hμ hφ u v * ξ v := by
  rw [gramOperator]
  exact ContinuousLinearMap.ofBoundedPropKernel_apply_tsum _ _ _ _ _
    (fun _ _ huv ↦ gramEntry_eq_zero_of_lt_dist hμ hφ huv) ξ u

/-- Matrix entries of `gramOperator` with respect to `TauCeti.ell2Basis D` equal
`gramEntry`. -/
@[grind =]
theorem inner_ell2Basis_gramOperator {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) (u v : D) :
    ⟪ell2Basis D u, gramOperator hμ hD hφ (ell2Basis D v)⟫_ℂ = gramEntry hμ hφ u v := by
  rw [gramOperator]
  exact ContinuousLinearMap.inner_ell2Basis_ofBoundedPropKernel _ _ _ _ _
    (fun _ _ huv ↦ gramEntry_eq_zero_of_lt_dist hμ hφ huv) u v

/-- Coordinate evaluation `(gramOperator hμ hD hφ (ell2Basis D v)) u = gramEntry hμ hφ u v`. -/
@[simp, grind =]
theorem gramOperator_ell2Basis_apply {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) (u v : D) :
    gramOperator hμ hD hφ (ell2Basis D v) u = gramEntry hμ hφ u v := by
  rw [← inner_ell2Basis_left, inner_ell2Basis_gramOperator]

/-- `gramOperator` has uniform propagation at most `4 * R`. -/
theorem hasUniformPropagationLE_gramOperator {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    (gramOperator hμ hD hφ).HasUniformPropagationLE (4 * R) := by
  rw [gramOperator]
  exact ContinuousLinearMap.hasUniformPropagationLE_ofBoundedPropKernel _ _ _ _ _
    (by linarith [hD.2.1]) (fun _ _ huv ↦ gramEntry_eq_zero_of_lt_dist hμ hφ huv)

/-- `gramOperator` belongs to the algebraic uniform Roe `*-`algebra
`Metric.algebraicUniformRoeAlgebra D`. -/
theorem gramOperator_mem_algebraicUniformRoeAlgebra {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    gramOperator hμ hD hφ ∈ Metric.algebraicUniformRoeAlgebra D := by
  rw [gramOperator]
  exact ContinuousLinearMap.ofBoundedPropKernel_mem_algebraicUniformRoeAlgebra _ _ _ _ _
    (by linarith [hD.2.1]) (fun _ _ huv ↦ gramEntry_eq_zero_of_lt_dist hμ hφ huv)

/-- `gramOperator` belongs to the uniform Roe `C*`-subalgebra
`Metric.uniformRoeSubalgebra D`. -/
theorem gramOperator_mem_uniformRoeSubalgebra {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    gramOperator hμ hD hφ ∈ Metric.uniformRoeSubalgebra D :=
  (hasUniformPropagationLE_gramOperator hμ hD hφ).mem_uniformRoeSubalgebra

/-- `gramOperator` is self-adjoint on `ℓ²(D, ℂ)`. -/
theorem isSelfAdjoint_gramOperator {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    IsSelfAdjoint (gramOperator hμ hD hφ) := by
  change star (gramOperator hμ hD hφ) = gramOperator hμ hD hφ
  refine ContinuousLinearMap.ext_ell2Basis fun u v ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, inner_ell2Basis_gramOperator, inner_ell2Basis_gramOperator,
    ← Complex.star_def, star_gramEntry, gramEntry_comm]

private lemma lp_single_eq_smul_ell2Basis_local {Y : Type*} [DecidableEq Y] (y : Y) (c : ℂ) :
    lp.single 2 y c = c • ell2Basis Y y := by
  ext x
  by_cases hx : x = y
  · subst hx; simp
  · simp [ell2Basis_apply_of_ne hx, lp.single_apply, Pi.single_eq_of_ne hx]

private lemma coeFn_finset_sum_delonePouL2 {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ)
    (c : D → ℂ) (s : Finset D) :
    ((∑ u ∈ s, c u • delonePouL2 hμ hφ u : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
      fun x ↦ ∑ u ∈ s, c u * (φ u x : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact Lp.coeFn_zero ℂ 2 μ
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (c a • delonePouL2 hμ hφ a)
        (∑ u ∈ t, c u • delonePouL2 hμ hφ u),
        Lp.coeFn_smul (c a) (delonePouL2 hμ hφ a),
        coeFn_delonePouL2 hμ hφ a, ih] with x hadd hsmul hphi ht
      rw [Finset.sum_insert ha, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hphi, ht]

/-- Quantitative coercivity of `gramOperator`: for every `c > 0` satisfying
`ENNReal.ofReal c ≤ μ (Metric.ball x (r / 6))` for all `x : X`, one has
`c * ‖ξ‖ ^ 2 ≤ RCLike.re ⟪ξ, gramOperator hμ hD hφ ξ⟫_ℂ` for all `ξ : ℓ²(D, ℂ)`. -/
theorem gramOperator_coercive_of_measure_ball_ge {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {r R c : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ)
    (hc : 0 < c) (hc_ball : ∀ x : X, ENNReal.ofReal c ≤ μ (Metric.ball x (r / 6)))
    (ξ : lp (fun _ : D ↦ ℂ) 2) :
    c * ‖ξ‖ ^ 2 ≤ RCLike.re ⟪ξ, gramOperator hμ hD hφ ξ⟫_ℂ := by
  classical
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  let cF : D → ℂ := fun u ↦ ξ u
  have hfin_bound : ∀ s : Finset D,
      c * ‖∑ u ∈ s, lp.single 2 u (cF u)‖ ^ 2 ≤
        RCLike.re ⟪∑ u ∈ s, lp.single 2 u (cF u),
          gramOperator hμ hD hφ (∑ u ∈ s, lp.single 2 u (cF u))⟫_ℂ := by
    intro s
    let ξs : lp (fun _ : D ↦ ℂ) 2 := ∑ u ∈ s, cF u • ell2Basis D u
    have hξs_eq : (∑ u ∈ s, lp.single 2 u (cF u)) = ξs :=
      Finset.sum_congr rfl fun u _ ↦ lp_single_eq_smul_ell2Basis_local u (cF u)
    rw [hξs_eq]
    have hnorm_ξs : ‖ξs‖ ^ 2 = ∑ u ∈ s, ‖cF u‖ ^ 2 := by
      have hinner_self : ⟪ξs, ξs⟫_ℂ = ∑ u ∈ s, ((‖cF u‖ ^ 2 : ℝ) : ℂ) := by
        dsimp only [ξs]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [inner_sum, Finset.sum_eq_single u]
        · rw [inner_smul_left, inner_smul_right, inner_ell2Basis_left, ell2Basis_apply_self,
            mul_one, RCLike.conj_mul]
          push_cast
          rfl
        · intro v _ hvu
          rw [inner_smul_left, inner_smul_right, inner_ell2Basis_left,
            ell2Basis_apply_of_ne hvu.symm, mul_zero, mul_zero]
        · intro hnot; exact (hnot hu).elim
      have hre := congrArg RCLike.re hinner_self
      rw [inner_self_eq_norm_sq, map_sum] at hre
      exact hre.trans (Finset.sum_congr rfl fun u _ ↦ Complex.ofReal_re (‖cF u‖ ^ 2))
    let Ψ : Lp ℂ 2 μ := ∑ u ∈ s, cF u • delonePouL2 hμ hφ u
    have hG_inner : ⟪ξs, gramOperator hμ hD hφ ξs⟫_ℂ = ⟪Ψ, Ψ⟫_ℂ := by
      dsimp only [ξs, Ψ]
      rw [map_sum, sum_inner, sum_inner]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [inner_sum, inner_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [map_smul, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_ell2Basis_gramOperator, gramEntry_def]
    have hae_Ψ : (Ψ : X → ℂ) =ᵐ[μ] fun x ↦ ∑ u ∈ s, cF u * (φ u x : ℂ) :=
      coeFn_finset_sum_delonePouL2 hμ hφ cF s
    have hΨ_re_int : Integrable (fun x ↦ ‖∑ u ∈ s, cF u * (φ u x : ℂ)‖ ^ 2) μ := by
      have hint0 := (L2.integrable_inner (𝕜 := ℂ) Ψ Ψ).re
      refine Integrable.congr hint0 (hae_Ψ.mono fun x hx ↦ ?_)
      change RCLike.re ⟪(Ψ : X → ℂ) x, (Ψ : X → ℂ) x⟫_ℂ = ‖∑ u ∈ s, cF u * (φ u x : ℂ)‖ ^ 2
      rw [inner_self_eq_norm_sq, hx]
    have hΨ_inner_eq : RCLike.re ⟪Ψ, Ψ⟫_ℂ = ∫ x, ‖∑ u ∈ s, cF u * (φ u x : ℂ)‖ ^ 2 ∂μ := by
      rw [L2.inner_def]
      have hae_sq : (fun x ↦ ⟪(Ψ : X → ℂ) x, (Ψ : X → ℂ) x⟫_ℂ) =ᵐ[μ]
          fun x ↦ ((‖∑ u ∈ s, cF u * (φ u x : ℂ)‖ ^ 2 : ℝ) : ℂ) :=
        hae_Ψ.mono fun x hx ↦ by
          change ⟪(Ψ : X → ℂ) x, (Ψ : X → ℂ) x⟫_ℂ =
            ((‖∑ u ∈ s, cF u * (φ u x : ℂ)‖ ^ 2 : ℝ) : ℂ)
          rw [hx, inner_self_eq_norm_sq_to_K]
          push_cast
          rfl
      rw [integral_congr_ae hae_sq, integral_complex_ofReal]
      exact Complex.ofReal_re _
    let B (u : D) : Set X := Metric.ball u.1 (r / 6)
    have hB_disj : ∀ {u v : D}, u ≠ v → Disjoint (B u) (B v) := by
      intro u v huv
      exact Metric.ball_disjoint_ball <| by
        have hge : r ≤ dist u.1 v.1 := hD.2.2.1 u.1 u.2 v.1 v.2 (Subtype.coe_ne_coe.mpr huv)
        linarith [hD.1]
    have hind_le : ∀ x : X,
        (∑ u ∈ s, (B u).indicator (fun _ : X ↦ ‖cF u‖ ^ 2) x) ≤
          ‖∑ w ∈ s, cF w * (φ w x : ℂ)‖ ^ 2 := by
      intro x
      by_cases hex : ∃ u₀ ∈ s, x ∈ B u₀
      · obtain ⟨u₀, hu₀_s, hx_u₀⟩ := hex
        have hlhs : (∑ u ∈ s, (B u).indicator (fun _ : X ↦ ‖cF u‖ ^ 2) x) = ‖cF u₀‖ ^ 2 := by
          rw [Finset.sum_eq_single u₀]
          · exact Set.indicator_of_mem hx_u₀ _
          · intro u _ huu₀
            exact Set.indicator_of_notMem
              (Set.disjoint_left.mp (hB_disj huu₀.symm) hx_u₀) _
          · intro hnot; exact (hnot hu₀_s).elim
        have hrhs : (∑ w ∈ s, cF w * (φ w x : ℂ)) = cF u₀ := by
          rw [Finset.sum_eq_single u₀]
          · rw [hφ.eq_one_on_ball u₀ hx_u₀, Complex.ofReal_one, mul_one]
          · intro w _ hwu₀
            rw [hφ.eq_zero_on_ball_of_ne hwu₀ hx_u₀, Complex.ofReal_zero, mul_zero]
          · intro hnot; exact (hnot hu₀_s).elim
        rw [hlhs, hrhs]
      · push Not at hex
        have hlhs : (∑ u ∈ s, (B u).indicator (fun _ : X ↦ ‖cF u‖ ^ 2) x) = 0 :=
          Finset.sum_eq_zero fun u hu ↦ Set.indicator_of_notMem (hex u hu) _
        rw [hlhs]
        exact sq_nonneg _
    have hind_int :
        Integrable (fun x ↦ ∑ u ∈ s, (B u).indicator (fun _ : X ↦ ‖cF u‖ ^ 2) x) μ :=
      integrable_finsetSum s fun u _ ↦
        (integrableOn_const (hs := hμ.measure_ball_ne_top u.1 (r / 6))).integrable_indicator
          Metric.isOpen_ball.measurableSet
    have hint_mono :
        (∫ x, (∑ u ∈ s, (B u).indicator (fun _ : X ↦ ‖cF u‖ ^ 2) x) ∂μ) ≤
          ∫ x, ‖∑ w ∈ s, cF w * (φ w x : ℂ)‖ ^ 2 ∂μ :=
      integral_mono hind_int hΨ_re_int hind_le
    have hint_lhs :
        (∫ x, (∑ u ∈ s, (B u).indicator (fun _ : X ↦ ‖cF u‖ ^ 2) x) ∂μ) =
          ∑ u ∈ s, (μ (B u)).toReal * ‖cF u‖ ^ 2 := by
      rw [integral_finsetSum s fun u _ ↦
        (integrableOn_const (hs := hμ.measure_ball_ne_top u.1 (r / 6))).integrable_indicator
          Metric.isOpen_ball.measurableSet]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [integral_indicator_const (‖cF u‖ ^ 2) Metric.isOpen_ball.measurableSet,
        smul_eq_mul, Measure.real_def]
    have hc_le_sum : c * ∑ u ∈ s, ‖cF u‖ ^ 2 ≤ ∑ u ∈ s, (μ (B u)).toReal * ‖cF u‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← ENNReal.toReal_ofReal hc.le]
      exact ENNReal.toReal_mono (hμ.measure_ball_ne_top u.1 (r / 6)) (hc_ball u.1)
    rw [hnorm_ξs, hG_inner, hΨ_inner_eq]
    exact hc_le_sum.trans (hint_lhs ▸ hint_mono)
  have hhas : HasSum (fun u : D ↦ lp.single 2 u (cF u)) ξ := lp.hasSum_single (by norm_num) ξ
  have hlim_lhs : Tendsto (fun s : Finset D ↦ c * ‖∑ u ∈ s, lp.single 2 u (cF u)‖ ^ 2)
      atTop (𝓝 (c * ‖ξ‖ ^ 2)) :=
    tendsto_const_nhds.mul (hhas.norm.pow 2)
  have hlim_rhs : Tendsto (fun s : Finset D ↦
      RCLike.re ⟪∑ u ∈ s, lp.single 2 u (cF u),
        gramOperator hμ hD hφ (∑ u ∈ s, lp.single 2 u (cF u))⟫_ℂ)
      atTop (𝓝 (RCLike.re ⟪ξ, gramOperator hμ hD hφ ξ⟫_ℂ)) :=
    (RCLike.continuous_re.tendsto _).comp
      (Filter.Tendsto.inner hhas (((gramOperator hμ hD hφ).continuous.tendsto ξ).comp hhas))
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hfin_bound)

/-- Uniform Roe membership, self-adjointness, and strict coercivity of `gramOperator`
on `ℓ²(D, ℂ)`. -/
theorem gramOperator_mem_and_coercive {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    gramOperator hμ hD hφ ∈ Metric.algebraicUniformRoeAlgebra D ∧
      gramOperator hμ hD hφ ∈ Metric.uniformRoeSubalgebra D ∧
      IsSelfAdjoint (gramOperator hμ hD hφ) ∧
      ∃ c > 0, ∀ ξ : lp (fun _ : D ↦ ℂ) 2,
        c * ‖ξ‖ ^ 2 ≤ RCLike.re ⟪ξ, gramOperator hμ hD hφ ξ⟫_ℂ := by
  obtain ⟨c, hc, _, _, hc_bounds⟩ := hμ (r / 6) (by linarith [hD.1])
  exact ⟨gramOperator_mem_algebraicUniformRoeAlgebra hμ hD hφ,
    gramOperator_mem_uniformRoeSubalgebra hμ hD hφ,
    isSelfAdjoint_gramOperator hμ hD hφ,
    c, hc, gramOperator_coercive_of_measure_ball_ge hμ hD hφ hc fun x ↦ (hc_bounds x).1⟩

/-- `gramOperator` is positive (`0 ≤ G^D`) and invertible (`IsUnit G^D`) as a bounded
linear operator on `ℓ²(D, ℂ)`. -/
theorem gramOperator_isPositive_and_isUnit {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    (gramOperator hμ hD hφ).IsPositive ∧ IsUnit (gramOperator hμ hD hφ) := by
  obtain ⟨_, _, hsa, c, hc, hcoer⟩ := gramOperator_mem_and_coercive hμ hD hφ
  exact ContinuousLinearMap.isPositive_and_isUnit_of_coercive hsa hc hcoer

/-- Both the positive square root `(G^D)^{1/2}` and the inverse positive square root `(G^D)^{-1/2}`
of `gramOperator` exist as self-adjoint positive operators inside
`Metric.uniformRoeSubalgebra D`. -/
theorem exists_posSqrt_and_inv_gramOperator {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    ∃ S S_inv : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2,
      S ∈ Metric.uniformRoeSubalgebra D ∧
        S_inv ∈ Metric.uniformRoeSubalgebra D ∧
        IsSelfAdjoint S ∧ IsSelfAdjoint S_inv ∧
        S.IsPositive ∧ S_inv.IsPositive ∧
        S.comp S = gramOperator hμ hD hφ ∧
        S.comp S_inv = 1 ∧ S_inv.comp S = 1 := by
  obtain ⟨_, hmem, hsa, c, hc, hcoer⟩ := gramOperator_mem_and_coercive hμ hD hφ
  exact Metric.exists_posSqrt_and_inv_mem_uniformRoeSubalgebra hmem hsa hc hcoer

/-- Canonical positive square root `(G^D)^{1/2}` of `gramOperator` in
`Metric.uniformRoeSubalgebra D`. -/
noncomputable def gramOperatorSqrt {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2 :=
  (exists_posSqrt_and_inv_gramOperator hμ hD hφ).choose

/-- Canonical inverse positive square root `(G^D)^{-1/2}` of `gramOperator` in
`Metric.uniformRoeSubalgebra D`. -/
noncomputable def gramOperatorInvSqrt {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2 :=
  (exists_posSqrt_and_inv_gramOperator hμ hD hφ).choose_spec.choose

/-- Bundled membership, positivity, square, and two-sided inverse identities for
`gramOperatorSqrt` and `gramOperatorInvSqrt`. -/
theorem gramOperatorSqrt_and_inv_spec {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    gramOperatorSqrt hμ hD hφ ∈ Metric.uniformRoeSubalgebra D ∧
      gramOperatorInvSqrt hμ hD hφ ∈ Metric.uniformRoeSubalgebra D ∧
      IsSelfAdjoint (gramOperatorSqrt hμ hD hφ) ∧
      IsSelfAdjoint (gramOperatorInvSqrt hμ hD hφ) ∧
      (gramOperatorSqrt hμ hD hφ).IsPositive ∧
      (gramOperatorInvSqrt hμ hD hφ).IsPositive ∧
      (gramOperatorSqrt hμ hD hφ).comp (gramOperatorSqrt hμ hD hφ) = gramOperator hμ hD hφ ∧
      (gramOperatorSqrt hμ hD hφ).comp (gramOperatorInvSqrt hμ hD hφ) = 1 ∧
      (gramOperatorInvSqrt hμ hD hφ).comp (gramOperatorSqrt hμ hD hφ) = 1 :=
  (exists_posSqrt_and_inv_gramOperator hμ hD hφ).choose_spec.choose_spec

end GramOperator

/-! ### End-to-End Instantiation on `(ℝ, volume)` and `scaledIntDelone` -/

section ScaledIntWitness

/-- End-to-end instantiation on `(ℝ, volume)`: for every `n : ℕ`, the controlled Delone lattice
`scaledIntDelone n` has discrete bounded geometry and admits a Lipschitz Delone partition of
unity whose Gram operator lies in `Metric.uniformRoeSubalgebra (scaledIntDelone n)`, is
positive and invertible, and has positive and inverse square roots inside
`Metric.uniformRoeSubalgebra (scaledIntDelone n)`. -/
theorem exists_delonePou_and_invertible_gramOperator_scaledIntDelone (n : ℕ) :
    Metric.HasBoundedGeometryDiscrete (scaledIntDelone n) ∧
      ∃ φ : scaledIntDelone n → ℝ → ℝ,
        ∃ hφ : IsDelonePartitionOfUnity
            (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 2)) (scaledIntDelone n) φ,
          (gramOperator hasBoundedGeometryMeasure_real_volume
              (isDeloneWith_scaledIntDelone n) hφ).IsPositive ∧
            IsUnit (gramOperator hasBoundedGeometryMeasure_real_volume
              (isDeloneWith_scaledIntDelone n) hφ) ∧
            gramOperatorSqrt hasBoundedGeometryMeasure_real_volume
              (isDeloneWith_scaledIntDelone n) hφ ∈
                Metric.uniformRoeSubalgebra (scaledIntDelone n) ∧
            gramOperatorInvSqrt hasBoundedGeometryMeasure_real_volume
              (isDeloneWith_scaledIntDelone n) hφ ∈
                Metric.uniformRoeSubalgebra (scaledIntDelone n) := by
  have hD := isDeloneWith_scaledIntDelone n
  have hμ := hasBoundedGeometryMeasure_real_volume
  obtain ⟨φ, hφ⟩ := exists_isDelonePartitionOfUnity hμ hD
  obtain ⟨hpos, hunit⟩ := gramOperator_isPositive_and_isUnit hμ hD hφ
  have hsqrt := gramOperatorSqrt_and_inv_spec hμ hD hφ
  exact ⟨hμ.hasBoundedGeometryDiscrete_of_isRDiscrete hD.1 hD.2.2.1,
    φ, hφ, hpos, hunit, hsqrt.1, hsqrt.2.1⟩

end ScaledIntWitness

end Papers.arxiv_2312_09363
