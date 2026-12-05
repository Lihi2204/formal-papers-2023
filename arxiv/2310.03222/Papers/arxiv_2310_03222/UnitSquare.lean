module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Frieze, Wesley Pegden, "The Bright
   Side of Simple Heuristics for the TSP", arXiv:2310.03222, https://arxiv.org/abs/2310.03222v2,
   DOI: https://doi.org/10.37236/12651. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03222.LowerBound
public import Papers.arxiv_2310_03222.HeuristicsUpperBound
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi

/-!
# Euclidean Unit Square `[0, 1]^2` and Typical Constant-Factor Approximation

This module constructs the canonical `2`-Ahlfors regular Euclidean unit-square carrier
`UnitSquare = ↥(EuclideanSpace.unitCube 2)` equipped with uniform Borel probability measure
`unitSquareMeasure`, proves the deterministic `Ω(n ^ (1 - 1 / d))` / `Ω(√n)` constant-factor
approximation corollary highlighted in the abstract and introduction (`main.tex:148, 154`), and
instantiates both the almost-sure optimal-tour lower bound (`theorem1_optimal_tour_lower_bound`)
and the worst-case Nearest-Neighbor and Greedy heuristic upper bound
(`theorem2_heuristics_upper_bound`) simultaneously on an explicit countable i.i.d. uniform process
on `[0, 1]^2`.

## Main declarations

* `Papers.arxiv_2310_03222.UnitSquare`,
  `Papers.arxiv_2310_03222.unitSquareMeasure`,
  `Papers.arxiv_2310_03222.diam_univ_unitSquare`,
  `Papers.arxiv_2310_03222.unitSquare_isDiamAhlforsRegularWith`,
  `Papers.arxiv_2310_03222.unitSquare_isDiamAhlforsRegular`,
  `Papers.arxiv_2310_03222.instIsAhlforsRegularUnitSquare`
* `Papers.arxiv_2310_03222.heuristics_constant_factor_of_optimal_ge`,
  `Papers.arxiv_2310_03222.unitSquare_constant_factor_of_optimal_ge`
* `Papers.arxiv_2310_03222.unitSquareSampleMeasure`,
  `Papers.arxiv_2310_03222.unitSquareCoord`,
  `Papers.arxiv_2310_03222.measurable_unitSquareCoord`,
  `Papers.arxiv_2310_03222.iIndepFun_unitSquareCoord`,
  `Papers.arxiv_2310_03222.map_unitSquareCoord`,
  `Papers.arxiv_2310_03222.unitSquare_typical_constant_factor_approx`

## Source correspondence

* `main.tex` (`arXiv:2310.03222v2`):
  - `main.tex:148, 154, 160-164` (`\eqref{e.ahlfors}` on `[0, 1]^2`): `UnitSquare`,
    `unitSquareMeasure`, `unitSquare_isDiamAhlforsRegular`, `instIsAhlforsRegularUnitSquare`.
  - `main.tex:148, 154, 167-174` (constant-factor approximation on `Ω(√n)` instances and typical
    random configurations in `[0, 1]^2`): `heuristics_constant_factor_of_optimal_ge`,
    `unitSquare_constant_factor_of_optimal_ge`, `unitSquare_typical_constant_factor_approx`.

## Formalization Notes

None in this module; all results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_03222

open Filter Finset MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Euclidean Unit Square `[0, 1]^2` Carrier and `2`-Ahlfors Regularity -/

section UnitSquareCarrier

private lemma diam_univ_eq_of_forall_dist_le_aux {M : Type*} [MetricSpace M] {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hle : ∀ x y : M, dist x y ≤ Δ) {x₀ y₀ : M} (hpair : dist x₀ y₀ = Δ) :
    Bornology.IsBounded (Set.univ : Set M) ∧ Metric.diam (Set.univ : Set M) = Δ := by
  have hbd : Bornology.IsBounded (Set.univ : Set M) :=
    Metric.isBounded_iff.mpr ⟨Δ, fun x _ y _ ↦ hle x y⟩
  refine ⟨hbd, le_antisymm (Metric.diam_le_of_forall_dist_le hΔ fun x _ y _ ↦ hle x y) ?_⟩
  exact hpair ▸ Metric.dist_le_diam_of_mem hbd (Set.mem_univ x₀) (Set.mem_univ y₀)

/-- The planar unit square `[0, 1]^2` as the subtype `↥(EuclideanSpace.unitCube 2)` in
`EuclideanSpace ℝ (Fin 2)`. -/
abbrev UnitSquare : Type := ↥(EuclideanSpace.unitCube 2)

private noncomputable def unitSquareZero : UnitSquare := ⟨0, EuclideanSpace.zero_mem_unitCube 2⟩

private noncomputable def unitSquareOne : UnitSquare :=
  ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm 1,
    EuclideanSpace.mem_unitCube_iff.mpr fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩

/-- `UnitSquare` contains at least two distinct points (`(0, 0)` and `(1, 1)`). -/
instance instNontrivialUnitSquare : Nontrivial UnitSquare :=
  ⟨unitSquareZero, unitSquareOne, fun h ↦ by
    have h0 := congr_arg (fun p : UnitSquare ↦ p.1 0) h
    simp [unitSquareZero, unitSquareOne] at h0⟩

/-- Theorem alias for nontriviality of `UnitSquare`. -/
theorem nontrivial_unitSquare : Nontrivial UnitSquare := inferInstance

private lemma dist_opposite_corners_unitSquare :
    dist unitSquareZero unitSquareOne = Real.sqrt 2 := by
  rw [Subtype.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [unitSquareZero, unitSquareOne, one_add_one_eq_two]

private lemma isBounded_and_diam_unitSquare :
    Bornology.IsBounded (Set.univ : Set UnitSquare) ∧
      Metric.diam (Set.univ : Set UnitSquare) = Real.sqrt 2 :=
  diam_univ_eq_of_forall_dist_le_aux (Real.sqrt_nonneg 2)
    (fun x y ↦ by simpa [Subtype.dist_eq] using
      EuclideanSpace.dist_le_sqrt_of_mem_unitCube x.2 y.2)
    dist_opposite_corners_unitSquare

/-- `UnitSquare` is metrically bounded (`Bornology.IsBounded (Set.univ : Set UnitSquare)`). -/
theorem isBounded_univ_unitSquare : Bornology.IsBounded (Set.univ : Set UnitSquare) :=
  isBounded_and_diam_unitSquare.1

/-- The Euclidean diameter of `UnitSquare` (`[0, 1]^2`) is `√2`. -/
theorem diam_univ_unitSquare : Metric.diam (Set.univ : Set UnitSquare) = Real.sqrt 2 :=
  isBounded_and_diam_unitSquare.2

/-- Uniform Borel probability measure on `UnitSquare = ↥(EuclideanSpace.unitCube 2)`, pulled back
from `EuclideanSpace.unitCubeMeasure 2` via `Subtype.val`. -/
noncomputable def unitSquareMeasure : Measure UnitSquare :=
  Measure.comap Subtype.val (EuclideanSpace.unitCubeMeasure 2)

/-- Definitional unfolding of `unitSquareMeasure`. -/
theorem unitSquareMeasure_def :
    unitSquareMeasure = Measure.comap Subtype.val (EuclideanSpace.unitCubeMeasure 2) := by
  rfl

private lemma measurableEmbedding_unitSquare :
    MeasurableEmbedding (Subtype.val : UnitSquare → EuclideanSpace ℝ (Fin 2)) :=
  MeasurableEmbedding.subtype_coe (EuclideanSpace.measurableSet_unitCube 2)

/-- `unitSquareMeasure` is a Borel probability measure on `UnitSquare`. -/
instance instIsProbabilityMeasureUnitSquareMeasure : IsProbabilityMeasure unitSquareMeasure :=
  ⟨by
    rw [unitSquareMeasure, measurableEmbedding_unitSquare.comap_apply, Subtype.coe_image_univ,
      EuclideanSpace.unitCubeMeasure_unitCube]⟩

/-- Every open ball in `UnitSquare` has `unitSquareMeasure` equal to the `unitCubeMeasure 2` of the
ambient ball in `EuclideanSpace ℝ (Fin 2)`. -/
theorem unitSquareMeasure_ball_eq (p : UnitSquare) (r : ℝ) :
    unitSquareMeasure (Metric.ball p r) =
      EuclideanSpace.unitCubeMeasure 2 (Metric.ball p.1 r) := by
  have himg : (Subtype.val : UnitSquare → EuclideanSpace ℝ (Fin 2)) '' Metric.ball p r =
      Metric.ball p.1 r ∩ EuclideanSpace.unitCube 2 := by
    ext y; simp only [Set.mem_image, Metric.mem_ball, Subtype.dist_eq, Set.mem_inter_iff]
    exact ⟨fun ⟨q, hq, hqy⟩ ↦ ⟨hqy ▸ hq, hqy ▸ q.2⟩,
      fun ⟨hy_ball, hy_cube⟩ ↦ ⟨⟨y, hy_cube⟩, hy_ball, rfl⟩⟩
  rw [unitSquareMeasure, measurableEmbedding_unitSquare.comap_apply, himg,
    EuclideanSpace.unitCubeMeasure_def,
    Measure.restrict_apply
      (Metric.isOpen_ball.measurableSet.inter (EuclideanSpace.measurableSet_unitCube 2)),
    inter_assoc, inter_self, ← Measure.restrict_apply Metric.isOpen_ball.measurableSet]

private lemma volume_ball_planar_le (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr0 : 0 < r) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) (Metric.ball x r) ≤
      ENNReal.ofReal (4 * r ^ 2) := by
  let rect : Set (Fin 2 → ℝ) := Set.univ.pi fun j ↦ Set.Icc (x j - r) (x j + r)
  have hsub : Metric.ball x r ⊆ (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' rect := by
    intro y hy j _
    rw [Metric.mem_ball, EuclideanSpace.dist_eq] at hy
    have hsq : dist (y j) (x j) ^ 2 ≤ ∑ c : Fin 2, dist (y c) (x c) ^ 2 :=
      Finset.single_le_sum (f := fun c : Fin 2 ↦ dist (y c) (x c) ^ 2)
        (fun c _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have habs : |y j - x j| ≤ r := by
      have h1 : |y j - x j| = Real.sqrt (dist (y j) (x j) ^ 2) := by
        rw [Real.dist_eq, Real.sqrt_sq_eq_abs, abs_abs]
      exact (h1.trans_le (Real.sqrt_le_sqrt hsq)).trans hy.le
    rw [abs_le] at habs; change y j ∈ Set.Icc (x j - r) (x j + r)
    exact ⟨by linarith, by linarith⟩
  have hm : MeasurableSet rect := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hterm : ∀ j : Fin 2, (volume : Measure ℝ) (Set.Icc (x j - r) (x j + r)) =
      ENNReal.ofReal (2 * r) := fun j ↦ by rw [Real.volume_Icc]; congr 1; ring
  calc
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) (Metric.ball x r)
        ≤ volume ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' rect) := measure_mono hsub
    _ = (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) rect :=
          (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
            hm.nullMeasurableSet
    _ = ENNReal.ofReal (4 * r ^ 2) := by
          rw [Measure.pi_pi]
          simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [← ENNReal.ofReal_pow (by positivity)]; congr 1; ring

/-- `unitSquareMeasure` is `2`-Ahlfors regular up to diameter `√2` with constants `1 / 8` and
`4`. -/
theorem unitSquare_isDiamAhlforsRegularWith :
    IsDiamAhlforsRegularWith unitSquareMeasure 2 (1 / 8) 4 := by
  rw [isDiamAhlforsRegularWith_iff_of_isBounded isBounded_univ_unitSquare, diam_univ_unitSquare]
  refine ⟨by norm_num, by norm_num, fun p r hr0 hr ↦ ?_⟩
  rw [unitSquareMeasure_ball_eq, Real.rpow_two]
  refine ⟨?_, ?_⟩
  · have hlow := EuclideanSpace.unitCubeMeasure_ball_ge (by decide : 1 ≤ 2) p.2 hr0
      (by simpa using hr)
    have halg : ((r / (2 * Real.sqrt 2)) ^ 2 : ℝ) = 1 / 8 * r ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    simpa [halg] using hlow
  · rw [EuclideanSpace.unitCubeMeasure_def, Measure.restrict_apply Metric.isOpen_ball.measurableSet]
    exact (measure_mono inter_subset_left).trans (volume_ball_planar_le p.1 hr0)

/-- `unitSquareMeasure` satisfies `IsDiamAhlforsRegular unitSquareMeasure 2`. -/
theorem unitSquare_isDiamAhlforsRegular : IsDiamAhlforsRegular unitSquareMeasure 2 :=
  unitSquare_isDiamAhlforsRegularWith.isDiamAhlforsRegular

/-- Canonical `MeasureTheory.IsAhlforsRegular 2` instance for `unitSquareMeasure` on `[0, 1]^2`. -/
instance instIsAhlforsRegularUnitSquare : MeasureTheory.IsAhlforsRegular 2 unitSquareMeasure :=
  unitSquare_isDiamAhlforsRegularWith.toMeasureTheory_isAhlforsRegular two_pos
    isBounded_univ_unitSquare

end UnitSquareCarrier

/-! ### 2. Constant-Factor Approximation on `Ω(n ^ (1 - 1 / d))` Instances -/

section ConstantFactorApproximation

/-- On any metrically bounded Borel metric space carrying a `[MeasureTheory.IsAhlforsRegular d μ]`
measure with `1 < d`, whenever an `n`-point configuration (`n ≥ n₀`) has optimal tour length at
least `c * n ^ (1 - 1 / d)` (`0 < c`), both the Nearest-Neighbor and Greedy heuristics produce
tours within a fixed constant factor `K > 0` of `ProbabilityTheory.euclideanTourLength pts`. -/
theorem heuristics_constant_factor_of_optimal_ge {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] (hbd : Bornology.IsBounded (Set.univ : Set M))
    {μ : Measure M} {d : ℝ} (hd : 1 < d) [MeasureTheory.IsAhlforsRegular d μ]
    {c : ℝ} (hc : 0 < c) :
    ∃ K > 0, ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (pts : Fin n → M),
      c * (n : ℝ) ^ (1 - 1 / d) ≤ ProbabilityTheory.euclideanTourLength pts →
        (∀ σ : Equiv.Perm (Fin n), IsNearestNeighborTour pts σ →
          ProbabilityTheory.cycleTourLength pts σ ≤
            K * ProbabilityTheory.euclideanTourLength pts) ∧
        (∀ σ : Equiv.Perm (Fin n), IsGreedyTour pts σ →
          ProbabilityTheory.cycleTourLength pts σ ≤
            K * ProbabilityTheory.euclideanTourLength pts) ∧
        (∃ σ : Equiv.Perm (Fin n), IsNearestNeighborTour pts σ ∧
          ProbabilityTheory.cycleTourLength pts σ ≤
            K * ProbabilityTheory.euclideanTourLength pts) ∧
        (∃ σ : Equiv.Perm (Fin n), IsGreedyTour pts σ ∧
          ProbabilityTheory.cycleTourLength pts σ ≤
            K * ProbabilityTheory.euclideanTourLength pts) := by
  obtain ⟨C, hC_pos, n₀, hupper⟩ := theorem2_heuristics_upper_bound_ahlfors (μ := μ) hbd hd
  refine ⟨C / c, div_pos hC_pos hc, n₀, fun n hn pts hopt ↦ ?_⟩
  rcases hupper hn pts with ⟨hnn_all, hgr_all, ⟨σ_nn, hσ_nn, _⟩, ⟨σ_gr, hσ_gr, _⟩⟩
  have hmul : C * (n : ℝ) ^ (1 - 1 / d) ≤ (C / c) * ProbabilityTheory.euclideanTourLength pts := by
    calc
      C * (n : ℝ) ^ (1 - 1 / d) = (C / c) * (c * (n : ℝ) ^ (1 - 1 / d)) := by
        field_simp [hc.ne']
      _ ≤ (C / c) * ProbabilityTheory.euclideanTourLength pts :=
        mul_le_mul_of_nonneg_left hopt (div_pos hC_pos hc).le
  exact ⟨fun σ hσ ↦ (hnn_all σ hσ).trans hmul,
    fun σ hσ ↦ (hgr_all σ hσ).trans hmul,
    ⟨σ_nn, hσ_nn, (hnn_all σ_nn hσ_nn).trans hmul⟩,
    ⟨σ_gr, hσ_gr, (hgr_all σ_gr hσ_gr).trans hmul⟩⟩

/-- Unit-square constant-factor approximation (`main.tex:154`): for `n` points in `UnitSquare`
(`[0, 1]^2`) whose optimal TSP tour has length at least `c * √n` (`0 < c`), both the
Nearest-Neighbor and Greedy heuristics produce tours within a fixed constant factor `K > 0` of
optimal. -/
theorem unitSquare_constant_factor_of_optimal_ge {c : ℝ} (hc : 0 < c) :
    ∃ K > 0, ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (pts : Fin n → UnitSquare),
      c * Real.sqrt n ≤ ProbabilityTheory.euclideanTourLength pts →
        (∀ σ : Equiv.Perm (Fin n), IsNearestNeighborTour pts σ →
          ProbabilityTheory.cycleTourLength pts σ ≤
            K * ProbabilityTheory.euclideanTourLength pts) ∧
        (∀ σ : Equiv.Perm (Fin n), IsGreedyTour pts σ →
          ProbabilityTheory.cycleTourLength pts σ ≤
            K * ProbabilityTheory.euclideanTourLength pts) ∧
        (∃ σ : Equiv.Perm (Fin n), IsNearestNeighborTour pts σ ∧
          ProbabilityTheory.cycleTourLength pts σ ≤
            K * ProbabilityTheory.euclideanTourLength pts) ∧
        (∃ σ : Equiv.Perm (Fin n), IsGreedyTour pts σ ∧
          ProbabilityTheory.cycleTourLength pts σ ≤
            K * ProbabilityTheory.euclideanTourLength pts) := by
  obtain ⟨K, hK_pos, n₀, happrox⟩ := heuristics_constant_factor_of_optimal_ge
    (μ := unitSquareMeasure) (d := 2) isBounded_univ_unitSquare one_lt_two hc
  refine ⟨K, hK_pos, n₀, fun n hn pts hopt ↦ happrox hn pts ?_⟩
  rwa [show (1 : ℝ) - 1 / (2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

end ConstantFactorApproximation

/-! ### 3. Canonical i.i.d. Process on `[0, 1]^2` and Joint Non-Vacuity -/

section TypicalUnitSquareTours

/-- Countable product probability measure `(unitSquareMeasure)^ℕ` on sample paths
`ℕ → UnitSquare`. -/
noncomputable def unitSquareSampleMeasure : Measure (ℕ → UnitSquare) :=
  Measure.infinitePi fun _ : ℕ ↦ unitSquareMeasure

/-- Definitional unfolding of `unitSquareSampleMeasure`. -/
theorem unitSquareSampleMeasure_def :
    unitSquareSampleMeasure = Measure.infinitePi fun _ : ℕ ↦ unitSquareMeasure := by
  rfl

/-- `unitSquareSampleMeasure` is a probability measure on `ℕ → UnitSquare`. -/
instance instIsProbabilityMeasureUnitSquareSampleMeasure :
    IsProbabilityMeasure unitSquareSampleMeasure := by
  unfold unitSquareSampleMeasure
  infer_instance

/-- Coordinate evaluation `ω ↦ ω k` for the canonical uniform i.i.d. sequence in `UnitSquare`. -/
def unitSquareCoord (k : ℕ) (ω : ℕ → UnitSquare) : UnitSquare := ω k

/-- Definitional unfolding of `unitSquareCoord`. -/
@[simp, grind =]
theorem unitSquareCoord_apply (k : ℕ) (ω : ℕ → UnitSquare) :
    unitSquareCoord k ω = ω k := by
  rfl

/-- Each coordinate projection `unitSquareCoord k` is Borel measurable. -/
theorem measurable_unitSquareCoord (k : ℕ) : Measurable (unitSquareCoord k) :=
  measurable_pi_apply k

/-- The coordinate projections `unitSquareCoord` are mutually independent under
`unitSquareSampleMeasure`. -/
theorem iIndepFun_unitSquareCoord :
    ProbabilityTheory.iIndepFun unitSquareCoord unitSquareSampleMeasure :=
  ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ unitSquareMeasure)
    (X := fun _ (p : UnitSquare) ↦ p) fun _ ↦ measurable_id

/-- Each coordinate `unitSquareCoord k` has marginal law `unitSquareMeasure` under
`unitSquareSampleMeasure`. -/
theorem map_unitSquareCoord (k : ℕ) :
    Measure.map (unitSquareCoord k) unitSquareSampleMeasure = unitSquareMeasure :=
  Measure.infinitePi_map_eval (fun _ : ℕ ↦ unitSquareMeasure) k

/-- **Joint almost-sure `Θ(√n)` scaling and constant-factor heuristic optimality on `[0, 1]^2`.**
Simultaneously instantiating the optimal-tour lower bound (`theorem1_optimal_tour_lower_bound`) and
the Nearest-Neighbor / Greedy upper bound (`theorem2_heuristics_upper_bound`) on the canonical
i.i.d. uniform sequence `unitSquareCoord` in `UnitSquare = [0, 1]^2`, there exist positive constants
`C₁`, `C₂`, and `K` such that almost surely, for all sufficiently large `n`:
1. the optimal tour has length at least `C₁ * √n`,
2. Nearest-Neighbor and Greedy tours exist, and
3. every Nearest-Neighbor tour and every Greedy tour has length at most `C₂ * √n` and within factor
   `K` of `ProbabilityTheory.euclideanTourLength`. -/
theorem unitSquare_typical_constant_factor_approx :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ K > 0,
      ∀ᵐ ω ∂unitSquareSampleMeasure, ∀ᶠ (n : ℕ) in Filter.atTop,
        let pts : Fin n → UnitSquare := fun i ↦ unitSquareCoord i.1 ω
        C₁ * Real.sqrt n ≤ ProbabilityTheory.euclideanTourLength pts ∧
        (∃ σ : Equiv.Perm (Fin n), IsNearestNeighborTour pts σ) ∧
        (∃ σ : Equiv.Perm (Fin n), IsGreedyTour pts σ) ∧
        (∀ σ : Equiv.Perm (Fin n), IsNearestNeighborTour pts σ →
          ProbabilityTheory.cycleTourLength pts σ ≤ C₂ * Real.sqrt n ∧
            ProbabilityTheory.cycleTourLength pts σ ≤
              K * ProbabilityTheory.euclideanTourLength pts) ∧
        (∀ σ : Equiv.Perm (Fin n), IsGreedyTour pts σ →
          ProbabilityTheory.cycleTourLength pts σ ≤ C₂ * Real.sqrt n ∧
            ProbabilityTheory.cycleTourLength pts σ ≤
              K * ProbabilityTheory.euclideanTourLength pts) := by
  obtain ⟨C₁, hC₁_pos, hae⟩ := theorem1_optimal_tour_lower_bound two_pos
    unitSquare_isDiamAhlforsRegular measurable_unitSquareCoord iIndepFun_unitSquareCoord
    map_unitSquareCoord
  obtain ⟨C₂, hC₂_pos, n₀, hupper⟩ := theorem2_heuristics_upper_bound isBounded_univ_unitSquare
    one_lt_two unitSquare_isDiamAhlforsRegular
  refine ⟨C₁, hC₁_pos, C₂, hC₂_pos, C₂ / C₁, div_pos hC₂_pos hC₁_pos, ?_⟩
  have hexp : (1 : ℝ) - 1 / (2 : ℝ) = 1 / 2 := by norm_num
  filter_upwards [hae] with ω hω
  filter_upwards [hω, Filter.eventually_ge_atTop n₀] with n hlow hn₀
  let pts : Fin n → UnitSquare := fun i ↦ unitSquareCoord i.1 ω
  have hlow_sqrt : C₁ * Real.sqrt n ≤ ProbabilityTheory.euclideanTourLength pts := by
    simpa only [hexp, Real.sqrt_eq_rpow] using hlow
  rcases hupper hn₀ pts with ⟨hnn_all, hgr_all, ⟨σ_nn, hσ_nn, _⟩, ⟨σ_gr, hσ_gr, _⟩⟩
  have hmul : C₂ * Real.sqrt n ≤ (C₂ / C₁) * ProbabilityTheory.euclideanTourLength pts := by
    calc
      C₂ * Real.sqrt n = (C₂ / C₁) * (C₁ * Real.sqrt n) := by field_simp [hC₁_pos.ne']
      _ ≤ (C₂ / C₁) * ProbabilityTheory.euclideanTourLength pts :=
        mul_le_mul_of_nonneg_left hlow_sqrt (div_pos hC₂_pos hC₁_pos).le
  refine ⟨hlow_sqrt, ⟨σ_nn, hσ_nn⟩, ⟨σ_gr, hσ_gr⟩, fun σ hσ ↦ ?_, fun σ hσ ↦ ?_⟩
  · have hle : ProbabilityTheory.cycleTourLength pts σ ≤ C₂ * Real.sqrt n := by
      simpa only [hexp, Real.sqrt_eq_rpow] using hnn_all σ hσ
    exact ⟨hle, hle.trans hmul⟩
  · have hle : ProbabilityTheory.cycleTourLength pts σ ≤ C₂ * Real.sqrt n := by
      simpa only [hexp, Real.sqrt_eq_rpow] using hgr_all σ hσ
    exact ⟨hle, hle.trans hmul⟩

end TypicalUnitSquareTours

end Papers.arxiv_2310_03222

end
