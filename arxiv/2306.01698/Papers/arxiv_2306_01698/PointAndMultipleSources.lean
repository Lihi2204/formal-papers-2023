module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lionel Levine, Vittoria Silvestri,
   "Universality Conjectures for Activated Random Walk", arXiv:2306.01698,
   https://arxiv.org/abs/2306.01698, DOI: https://doi.org/10.1214/24-ps25. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.ActivityCriterion
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Point-Source and Multiple-Source Universality Formulations for Activated Random Walk

Formalization of Sections 2 and 3 of Lionel Levine and Vittoria Silvestri,
*Universality Conjectures for Activated Random Walk* (`arXiv:2306.01698v1`,
`universality-conjectures-ARW_arxiv_v1.tex`), on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers under standard Lean axioms.

## Main declarations

- **Point-source ARW and Euclidean balls**: `pointSourceInit`, `visitedSet`,
  `visitedSet_zero_particles`, `zero_mem_visitedSet`, `visitedSet_mono`,
  `measurableSet_mem_visitedSet`, `zLatticeToEuclidean`, `unitBallVolume`, `originBallRadius`,
  `originBallOfVolume`, `volume_originBallOfVolume`, `volumeReal_originBallOfVolume`.
- **Aggregate density and macroscopic scaling**: `IsAggregateDensity`,
  `PointSourceAggregateDensityProp`, `IsAggregateDensity.unique`, `rescaledAggregate`,
  `WeakStarTendsto`, `HasUniformRescaledAggregate`, `UniformAggregateScalingProp`,
  `HasUniformRescaledAggregate.unique`.
- **Microscopic limit, Kolmogorov extension, shift invariance, and bulk density**:
  `pointSourceAggregateLaw`, `configMarginal`, `PointSourceMicroscopicLimitProp`,
  `IsPointSourceMicroscopicLimit`, `IsPointSourceMicroscopicLimit.unique`,
  `existsUnique_pointSourceMicroscopicLimit`, `PointSourceTranslationInvarianceProp`,
  `HasAsymptoticSiteDensity`, `PointSourceBulkDensityProp`,
  `origin_sleepProb_eq_of_shiftInvariant_of_ae_density`,
  `pointSource_origin_sleepProb_eq_aggregateDensity`.
- **Multiple sources, superharmonic quadrature domains, and microstructure**:
  `IsAdmissibleSourceDomain`, `isAdmissibleSourceDomain_ball`, `multiSourceInit`,
  `finite_support_multiSourceInit`, `rescaledMultiSourceAggregate`, `IsQuadratureDomain`,
  `volume_eq_of_isQuadratureDomain`, `volume_of_isQuadratureDomain`,
  `volume_sdiff_eq_zero_of_isQuadratureDomain`, `volume_quadratureDomain_originBallOfVolume`,
  `isQuadratureDomain_self`, `WeakStarTendstoInMeasure`, `HasQuadratureScalingLimit`,
  `MultipleSourceQuadratureProp`, `multiSourceAggregateLaw`, `HasMultiSourceMicrostructureLimit`,
  `MultipleSourceMicrostructureProp`, `exists_d2_pointAndMultipleSources_witness`.

## Source correspondence

- **Section 2**:
  - `\label{c.agg}`: `IsAggregateDensity`, `PointSourceAggregateDensityProp`, and uniqueness
    `IsAggregateDensity.unique`.
  - `\label{c.uniform}`: `rescaledAggregate`, `WeakStarTendsto`, `HasUniformRescaledAggregate`,
    `UniformAggregateScalingProp`, and uniqueness `HasUniformRescaledAggregate.unique`.
  - `\label{c.micro}` and Kolmogorov extension: `pointSourceAggregateLaw`, `configMarginal`,
    `PointSourceMicroscopicLimitProp`, `IsPointSourceMicroscopicLimit`, and
    `existsUnique_pointSourceMicroscopicLimit`.
  - `\label{c.translation}`: `PointSourceTranslationInvarianceProp`.
  - `\label{c.bulkaggdensity}`: `HasAsymptoticSiteDensity`, `PointSourceBulkDensityProp`,
    `origin_sleepProb_eq_of_shiftInvariant_of_ae_density`, and
    `pointSource_origin_sleepProb_eq_aggregateDensity`.
- **Section 3**:
  - `\label{c.quadrature}` and `\label{eq:quadrature}`: `IsAdmissibleSourceDomain`,
    `multiSourceInit`, `rescaledMultiSourceAggregate`, `IsQuadratureDomain`,
    `volume_eq_of_isQuadratureDomain`, `volume_of_isQuadratureDomain`,
    `volume_sdiff_eq_zero_of_isQuadratureDomain`, `HasQuadratureScalingLimit`, and
    `MultipleSourceQuadratureProp`.
  - `\label{c.microsame}`: `multiSourceAggregateLaw`, `HasMultiSourceMicrostructureLimit`, and
    `MultipleSourceMicrostructureProp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_01698

open ProbabilityTheory MeasureTheory Filter Topology Set
open scoped ENNReal

/-! ### 1. Point-source initial configuration and visited set -/

/-- Point-source initial configuration `n δ₀` on `ℤ^d` with `n` active particles at `0`. -/
def pointSourceInit (d n : ℕ) : (Fin d → ℤ) → ℕ := fun x ↦ if x = 0 then n else 0

/-- Definitional expansion of `pointSourceInit`. -/
theorem pointSourceInit_def (d n : ℕ) :
    pointSourceInit d n = fun x ↦ if x = 0 then n else 0 := by rfl

/-- Pointwise evaluation of `pointSourceInit`. -/
theorem pointSourceInit_apply (d n : ℕ) (x : Fin d → ℤ) :
    pointSourceInit d n x = if x = 0 then n else 0 := by rfl

/-- At the origin, `pointSourceInit d n` places `n` particles. -/
@[simp, grind =] theorem pointSourceInit_zero (d n : ℕ) : pointSourceInit d n 0 = n := by
  simp [pointSourceInit_apply]

/-- Away from the origin, `pointSourceInit d n` places `0` particles. -/
@[simp, grind =] theorem pointSourceInit_of_ne (d n : ℕ) {x : Fin d → ℤ} (hx : x ≠ 0) :
    pointSourceInit d n x = 0 := by simp [pointSourceInit_apply, hx]

/-- With `0` particles, `pointSourceInit d 0` is identically `0`. -/
theorem pointSourceInit_zero_particles (d : ℕ) : pointSourceInit d 0 = 0 := by
  ext x; simp [pointSourceInit_apply]

/-- `pointSourceInit d n` is monotone in the particle count `n`. -/
theorem pointSourceInit_mono {d m n : ℕ} (hmn : m ≤ n) :
    pointSourceInit d m ≤ pointSourceInit d n := by
  intro x; by_cases hx : x = 0 <;> simp [hx, hmn]

/-- The random set `A_n` of sites visited during ARW stabilization of `n` particles at `0`. -/
def visitedSet (d n : ℕ) (ω : ARWStack (Fin d → ℤ)) : Set (Fin d → ℤ) :=
  {x | 0 < infiniteFlatOdometer d (pointSourceInit d n) ω x}

/-- Definitional expansion of `visitedSet`. -/
theorem visitedSet_def (d n : ℕ) (ω : ARWStack (Fin d → ℤ)) :
    visitedSet d n ω = {x | 0 < infiniteFlatOdometer d (pointSourceInit d n) ω x} := by rfl

/-- Membership characterization for `visitedSet`. -/
@[simp, grind =] theorem mem_visitedSet_iff {d n : ℕ} {ω : ARWStack (Fin d → ℤ)}
    {x : Fin d → ℤ} :
    x ∈ visitedSet d n ω ↔ 0 < infiniteFlatOdometer d (pointSourceInit d n) ω x := by rfl

/-- Starting with `0` particles visits no lattice sites. -/
@[simp] theorem visitedSet_zero_particles (d : ℕ) (ω : ARWStack (Fin d → ℤ)) :
    visitedSet d 0 ω = ∅ := by
  ext x; simp only [mem_visitedSet_iff, mem_empty_iff_false, iff_false, not_lt,
    nonpos_iff_eq_zero, pointSourceInit_zero_particles, infiniteFlatOdometer_def,
    ENat.iSup_eq_zero]; intro N
  have hstab : IsStabilizingSeq (latticeBox d N) ω (initConfig 0) [] := by
    rw [isStabilizingSeq_iff]; refine ⟨isLegalSeq_nil (latticeBox d N) ω (initConfig 0), ?_⟩
    rw [toppleOn_nil, isStableOn_restrictConfig, isStableOn_iff]; intro y _; simp
  rw [leastActionFlatOdometer_eq_of_isStabilizingSeq hstab x, wordOdom_nil, Nat.cast_zero]

/-- Whenever `1 ≤ n`, the origin belongs to `visitedSet d n ω` for every instruction stack `ω`. -/
theorem zero_mem_visitedSet {d n : ℕ} (hn : 1 ≤ n) (ω : ARWStack (Fin d → ℤ)) :
    (0 : Fin d → ℤ) ∈ visitedSet d n ω := by
  rw [mem_visitedSet_iff]
  have hleg : IsLegalSeq (latticeBox d 0) ω (initConfig (pointSourceInit d n)) [0] := by
    rw [isLegalSeq_cons]
    refine ⟨isLegalSeq_nil (latticeBox d 0) ω (initConfig (pointSourceInit d n)),
      zero_mem_latticeBox d 0, ?_⟩
    rw [toppleOn_nil, restrictConfig_apply,
      ite_eq_left_iff.mpr (fun h ↦ (h (zero_mem_latticeBox d 0)).elim),
      initConfig_isActive_iff, pointSourceInit_zero]; omega
  have h1 : (1 : ℕ∞) ≤ leastActionFlatOdometer (latticeBox d 0)
      (initConfig (pointSourceInit d n)) ω 0 := by
    rw [leastActionFlatOdometer_def]; exact le_trans (by simp [wordOdom_nil])
      (le_iSup₂ (f := fun (α : List (Fin d → ℤ))
        (_ : IsLegalSeq (latticeBox d 0) ω (initConfig (pointSourceInit d n)) α) ↦
        (wordOdom α 0 : ℕ∞)) [0] hleg)
  exact lt_of_lt_of_le zero_lt_one
    (h1.trans (leastActionFlatOdometer_le_infiniteFlatOdometer (latticeBox d 0) _ ω 0))

/-- Monotonicity of `visitedSet d n ω` in the particle count `n`. -/
theorem visitedSet_mono {d m n : ℕ} (hmn : m ≤ n) (ω : ARWStack (Fin d → ℤ)) :
    visitedSet d m ω ⊆ visitedSet d n ω :=
  fun x hx ↦ lt_of_lt_of_le hx (infiniteFlatOdometer_mono (pointSourceInit_mono hmn) ω x)

/-- For every site `x`, the event `{ω | x ∈ visitedSet d n ω}` is measurable. -/
theorem measurableSet_mem_visitedSet (d n : ℕ) (x : Fin d → ℤ) :
    MeasurableSet {ω : ARWStack (Fin d → ℤ) | x ∈ visitedSet d n ω} := by
  have hm : Measurable (fun ω : ARWStack (Fin d → ℤ) ↦
      infiniteFlatOdometer d (pointSourceInit d n) ω x) :=
    (measurable_infiniteFlatOdometer (d := d) x).comp (measurable_const.prodMk measurable_id)
  have heq : {ω : ARWStack (Fin d → ℤ) | x ∈ visitedSet d n ω} =
      (fun ω ↦ infiniteFlatOdometer d (pointSourceInit d n) ω x) ⁻¹' ({0} : Set ℕ∞)ᶜ := by
    ext ω; simp [pos_iff_ne_zero]
  rw [heq]; exact hm (MeasurableSet.singleton (0 : ℕ∞)).compl

/-! ### 2. Euclidean lattice embedding and origin-centered balls of prescribed volume -/

/-- Canonical embedding of `ℤ^d` (`Fin d → ℤ`) into `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def zLatticeToEuclidean (d : ℕ) (x : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (x i : ℝ))

/-- Definitional expansion of `zLatticeToEuclidean`. -/
theorem zLatticeToEuclidean_def (d : ℕ) (x : Fin d → ℤ) :
    zLatticeToEuclidean d x = WithLp.toLp 2 (fun i ↦ (x i : ℝ)) := by rfl

/-- Coordinate projection of `zLatticeToEuclidean`. -/
@[simp, grind =] theorem zLatticeToEuclidean_ofLp (d : ℕ) (x : Fin d → ℤ) (i : Fin d) :
    (zLatticeToEuclidean d x).ofLp i = (x i : ℝ) := by rfl

/-- `zLatticeToEuclidean` maps `0` to `0`. -/
@[simp] theorem zLatticeToEuclidean_zero (d : ℕ) : zLatticeToEuclidean d 0 = 0 := by ext i; simp

/-- Squared Euclidean norm of `zLatticeToEuclidean d x`. -/
theorem norm_zLatticeToEuclidean_sq (d : ℕ) (x : Fin d → ℤ) :
    ‖zLatticeToEuclidean d x‖ ^ 2 = ∑ i : Fin d, (x i : ℝ) ^ 2 := by
  rw [zLatticeToEuclidean_def, PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]

/-- `zLatticeToEuclidean d` is injective. -/
theorem zLatticeToEuclidean_injective (d : ℕ) : Function.Injective (zLatticeToEuclidean d) := by
  intro x y hxy; ext i
  exact Int.cast_injective (congrFun (congrArg WithLp.ofLp hxy) i)

/-- Lebesgue volume of the unit ball in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def unitBallVolume (d : ℕ) : ℝ :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal

/-- Definitional expansion of `unitBallVolume`. -/
theorem unitBallVolume_def (d : ℕ) :
    unitBallVolume d = (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by rfl

/-- The unit ball in `EuclideanSpace ℝ (Fin d)` has strictly positive finite Lebesgue volume. -/
theorem unitBallVolume_pos (d : ℕ) : 0 < unitBallVolume d :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne

/-- Radius of the origin-centered Euclidean ball in `ℝ^d` of Lebesgue volume `v` (`0` for `v ≤ 0`).
-/
noncomputable def originBallRadius (d : ℕ) (v : ℝ) : ℝ :=
  if v ≤ 0 then 0 else (v / unitBallVolume d) ^ (1 / (d : ℝ))

/-- Definitional expansion of `originBallRadius`. -/
theorem originBallRadius_def (d : ℕ) (v : ℝ) :
    originBallRadius d v = if v ≤ 0 then 0 else (v / unitBallVolume d) ^ (1 / (d : ℝ)) := by rfl

/-- `originBallRadius d v` vanishes when `v ≤ 0`. -/
theorem originBallRadius_of_nonpos {d : ℕ} {v : ℝ} (hv : v ≤ 0) : originBallRadius d v = 0 := by
  simp [originBallRadius, hv]

/-- `originBallRadius d v` for `0 < v`. -/
theorem originBallRadius_of_pos {d : ℕ} {v : ℝ} (hv : 0 < v) :
    originBallRadius d v = (v / unitBallVolume d) ^ (1 / (d : ℝ)) := by
  rw [originBallRadius, ite_eq_right_iff.mpr (fun h ↦ absurd hv (not_lt.mpr h))]

/-- `originBallRadius d v` is strictly positive whenever `0 < v`. -/
theorem originBallRadius_pos {d : ℕ} {v : ℝ} (hv : 0 < v) : 0 < originBallRadius d v := by
  rw [originBallRadius_of_pos hv]
  exact Real.rpow_pos_of_pos (div_pos hv (unitBallVolume_pos d)) _

/-- Origin-centered open Euclidean ball in `ℝ^d` of Lebesgue volume `v` (`∅` for `v ≤ 0`). -/
noncomputable def originBallOfVolume (d : ℕ) (v : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  if v ≤ 0 then ∅ else Metric.ball 0 (originBallRadius d v)

/-- Definitional expansion of `originBallOfVolume`. -/
theorem originBallOfVolume_def (d : ℕ) (v : ℝ) :
    originBallOfVolume d v = if v ≤ 0 then ∅ else Metric.ball 0 (originBallRadius d v) := by rfl

/-- `originBallOfVolume d v` is empty when `v ≤ 0`. -/
theorem originBallOfVolume_of_nonpos {d : ℕ} {v : ℝ} (hv : v ≤ 0) :
    originBallOfVolume d v = ∅ := by simp [originBallOfVolume, hv]

/-- `originBallOfVolume d v` for `0 < v` is the open ball of radius `originBallRadius d v`. -/
theorem originBallOfVolume_of_pos {d : ℕ} {v : ℝ} (hv : 0 < v) :
    originBallOfVolume d v = Metric.ball 0 (originBallRadius d v) := by
  rw [originBallOfVolume, ite_eq_right_iff.mpr (fun h ↦ absurd hv (not_lt.mpr h))]

/-- Every `originBallOfVolume d v` is an open subset of `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_originBallOfVolume (d : ℕ) (v : ℝ) : IsOpen (originBallOfVolume d v) := by
  by_cases hv : v ≤ 0
  · simp [originBallOfVolume_of_nonpos hv]
  · rw [originBallOfVolume_of_pos (not_le.mp hv)]; exact Metric.isOpen_ball

/-- In dimension `d ≥ 1` and for `0 ≤ v`, `originBallOfVolume d v` has Lebesgue measure
`ENNReal.ofReal v`. -/
theorem volume_originBallOfVolume (d : ℕ) [NeZero d] {v : ℝ} (hv : 0 ≤ v) :
    volume (originBallOfVolume d v) = ENNReal.ofReal v := by
  rcases eq_or_lt_of_le hv with rfl | hvpos
  · simp [originBallOfVolume_of_nonpos le_rfl]
  · rw [originBallOfVolume_of_pos hvpos,
      MeasureTheory.Measure.addHaar_ball_of_pos volume 0 (originBallRadius_pos hvpos),
      finrank_euclideanSpace_fin, originBallRadius_of_pos hvpos]
    have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    have hdiv_nn : 0 ≤ v / unitBallVolume d := div_nonneg hv (unitBallVolume_pos d).le
    have hpow : ((v / unitBallVolume d) ^ (1 / (d : ℝ))) ^ d = v / unitBallVolume d := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hdiv_nn, one_div_mul_cancel hd, Real.rpow_one]
    have hball1 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) =
        ENNReal.ofReal (unitBallVolume d) :=
      (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
    rw [hpow, hball1, ← ENNReal.ofReal_mul hdiv_nn,
      div_mul_cancel₀ v (unitBallVolume_pos d).ne']

/-- Real-valued Lebesgue volume of `originBallOfVolume d v` for `d ≥ 1` and `0 ≤ v`. -/
theorem volumeReal_originBallOfVolume (d : ℕ) [NeZero d] {v : ℝ} (hv : 0 ≤ v) :
    volume.real (originBallOfVolume d v) = v := by
  rw [Measure.real_def, volume_originBallOfVolume d hv, ENNReal.toReal_ofReal hv]

/-! ### 3. Spherical limit shape and macroscopic uniformity -/

/-- Predicate expressing that `ζ_a > 0` is the point-source ARW aggregate density on `ℤ^d` at
sleep rate `lam`: for every `ε > 0`, with probability tending to `1` as `n → ∞`, `visitedSet d n ω`
contains all lattice points in `originBallOfVolume d ((1 - ε) n / ζ_a)` and is contained in
`originBallOfVolume d ((1 + ε) n / ζ_a)`. -/
def IsAggregateDensity (d : ℕ) (lam ζ_a : ℝ) : Prop :=
  0 < ζ_a ∧ ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ ↦ (arwStackMeasure (latticeNeighbors d) lam).real
      {ω | (∀ x : Fin d → ℤ,
          zLatticeToEuclidean d x ∈ originBallOfVolume d ((1 - ε) * (n : ℝ) / ζ_a) →
            x ∈ visitedSet d n ω) ∧
        (∀ x : Fin d → ℤ,
          x ∈ visitedSet d n ω →
            zLatticeToEuclidean d x ∈ originBallOfVolume d ((1 + ε) * (n : ℝ) / ζ_a))})
      atTop (𝓝 1)

/-- Existence of a positive point-source aggregate density `ζ_a` for `ARW(ℤ^d, lam)`. -/
def PointSourceAggregateDensityProp (d : ℕ) (lam : ℝ) : Prop :=
  ∃ ζ_a : ℝ, IsAggregateDensity d lam ζ_a

private lemma measurableSet_sandwichEvent (d n : ℕ) (v₁ v₂ : ℝ) :
    MeasurableSet {ω : ARWStack (Fin d → ℤ) |
      (∀ x : Fin d → ℤ,
        zLatticeToEuclidean d x ∈ originBallOfVolume d v₁ → x ∈ visitedSet d n ω) ∧
      (∀ x : Fin d → ℤ,
        x ∈ visitedSet d n ω → zLatticeToEuclidean d x ∈ originBallOfVolume d v₂)} := by
  classical
  have heq₁ : {ω : ARWStack (Fin d → ℤ) |
      ∀ x, zLatticeToEuclidean d x ∈ originBallOfVolume d v₁ → x ∈ visitedSet d n ω} =
      ⋂ x : Fin d → ℤ, if zLatticeToEuclidean d x ∈ originBallOfVolume d v₁ then
        {ω | x ∈ visitedSet d n ω} else Set.univ := by
    ext ω; simp only [Set.mem_ofPred_eq, mem_iInter]; refine forall_congr' fun x ↦ ?_
    by_cases hx : zLatticeToEuclidean d x ∈ originBallOfVolume d v₁ <;> simp [hx]
  have heq₂ : {ω : ARWStack (Fin d → ℤ) |
      ∀ x, x ∈ visitedSet d n ω → zLatticeToEuclidean d x ∈ originBallOfVolume d v₂} =
      ⋂ x : Fin d → ℤ, if zLatticeToEuclidean d x ∈ originBallOfVolume d v₂ then
        Set.univ else {ω | x ∈ visitedSet d n ω}ᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, mem_iInter]; refine forall_congr' fun x ↦ ?_
    by_cases hx : zLatticeToEuclidean d x ∈ originBallOfVolume d v₂ <;> simp [hx]
  refine MeasurableSet.inter (heq₁ ▸ MeasurableSet.iInter fun x ↦ ?_)
    (heq₂ ▸ MeasurableSet.iInter fun x ↦ ?_)
  · by_cases hx : zLatticeToEuclidean d x ∈ originBallOfVolume d v₁
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim]; exact measurableSet_mem_visitedSet d n x
    · rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim]; exact MeasurableSet.univ
  · by_cases hx : zLatticeToEuclidean d x ∈ originBallOfVolume d v₂
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim]; exact MeasurableSet.univ
    · rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
      exact (measurableSet_mem_visitedSet d n x).compl

private lemma norm_zLatticeToEuclidean_single (d : ℕ) (i : Fin d) (m : ℕ) :
    ‖zLatticeToEuclidean d (Pi.single i (m : ℤ))‖ = (m : ℝ) := by
  have hsq : ‖zLatticeToEuclidean d (Pi.single i (m : ℤ))‖ ^ 2 = (m : ℝ) ^ 2 := by
    rw [norm_zLatticeToEuclidean_sq, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  nlinarith [norm_nonneg (zLatticeToEuclidean d (Pi.single i (m : ℤ))),
    Nat.cast_nonneg (α := ℝ) m]

private lemma le_of_isAggregateDensity {d : ℕ} [NeZero d] {lam ζ₁ ζ₂ : ℝ}
    (h₁ : IsAggregateDensity d lam ζ₁) (h₂ : IsAggregateDensity d lam ζ₂) : ζ₁ ≤ ζ₂ := by
  by_contra hlt; replace hlt : ζ₂ < ζ₁ := not_le.mp hlt
  have hζ₂ : 0 < ζ₂ := h₂.1; have hζ₁ : 0 < ζ₁ := h₁.1
  let ε : ℝ := (ζ₁ - ζ₂) / (2 * (ζ₁ + ζ₂))
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hlt) (by linarith)
  have h1mε : 0 < 1 - ε := by
    have : ε < 1 := (div_lt_one (by linarith)).mpr (by linarith); linarith
  have hratio : (1 + ε) / ζ₁ < (1 - ε) / ζ₂ := by
    rw [div_lt_div_iff₀ hζ₁ hζ₂]
    have hsum : 2 * (ζ₁ + ζ₂) ≠ 0 := by linarith
    have hid : (1 - ε) * ζ₁ - (1 + ε) * ζ₂ = (ζ₁ - ζ₂) / 2 := by
      dsimp [ε]; field_simp [hsum]; ring
    linarith
  have hd_pos : 0 < (1 / (d : ℝ)) := one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  let c₁ : ℝ := ((1 - ε) / ζ₂ / unitBallVolume d) ^ (1 / (d : ℝ))
  let c₂ : ℝ := ((1 + ε) / ζ₁ / unitBallVolume d) ^ (1 / (d : ℝ))
  have hc₂_pos : 0 < c₂ :=
    Real.rpow_pos_of_pos (div_pos (div_pos (by linarith) hζ₁) (unitBallVolume_pos d)) _
  have hc_lt : c₂ < c₁ := Real.rpow_lt_rpow
    (div_nonneg (div_nonneg (by linarith) hζ₁.le) (unitBallVolume_pos d).le)
    (div_lt_div_of_pos_right hratio (unitBallVolume_pos d)) hd_pos
  have hpow_atTop : Tendsto (fun k : ℕ ↦ k ^ d) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_self_pow (NeZero.ne d) k) tendsto_id
  have hev₁ := ((h₂.2 ε hε_pos).comp hpow_atTop).eventually
    (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))
  have hev₂ := ((h₁.2 ε hε_pos).comp hpow_atTop).eventually
    (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))
  have hev_k : ∀ᶠ k : ℕ in atTop, 1 ≤ k ∧ 1 < (c₁ - c₂) * (k : ℝ) := by
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / (c₁ - c₂))
    refine eventually_atTop.mpr ⟨max 1 K, fun k hk ↦ ⟨le_of_max_le_left hk, ?_⟩⟩
    have hk_gt : 1 / (c₁ - c₂) < (k : ℝ) :=
      lt_of_lt_of_le hK (Nat.cast_le.mpr (le_of_max_le_right hk))
    rwa [div_lt_iff₀ (sub_pos.mpr hc_lt), mul_comm] at hk_gt
  obtain ⟨k, ⟨hk1, hgap⟩, hp₁, hp₂⟩ := (hev_k.and (hev₁.and hev₂)).exists
  dsimp only [Function.comp_def] at hp₁ hp₂
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  set E₁ := {ω : ARWStack (Fin d → ℤ) |
    (∀ x, zLatticeToEuclidean d x ∈ originBallOfVolume d ((1 - ε) * ((k ^ d : ℕ) : ℝ) / ζ₂) →
      x ∈ visitedSet d (k ^ d) ω) ∧
    (∀ x, x ∈ visitedSet d (k ^ d) ω →
      zLatticeToEuclidean d x ∈ originBallOfVolume d ((1 + ε) * ((k ^ d : ℕ) : ℝ) / ζ₂))}
  set E₂ := {ω : ARWStack (Fin d → ℤ) |
    (∀ x, zLatticeToEuclidean d x ∈ originBallOfVolume d ((1 - ε) * ((k ^ d : ℕ) : ℝ) / ζ₁) →
      x ∈ visitedSet d (k ^ d) ω) ∧
    (∀ x, x ∈ visitedSet d (k ^ d) ω →
      zLatticeToEuclidean d x ∈ originBallOfVolume d ((1 + ε) * ((k ^ d : ℕ) : ℝ) / ζ₁))}
  have hne : (E₁ ∩ E₂).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have hm₂ := measurableSet_sandwichEvent d (k ^ d)
      ((1 - ε) * ((k ^ d : ℕ) : ℝ) / ζ₁) ((1 + ε) * ((k ^ d : ℕ) : ℝ) / ζ₁)
    have hunion := measureReal_union (μ := arwStackMeasure (latticeNeighbors d) lam)
      (disjoint_iff_inter_eq_empty.mpr hemp) hm₂
    have hle1 : (arwStackMeasure (latticeNeighbors d) lam).real (E₁ ∪ E₂) ≤ 1 := by simp
    linarith
  rcases hne with ⟨ω, hω₁, hω₂⟩
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hkd_pos : 0 < ((k ^ d : ℕ) : ℝ) := by positivity
  have hk_rpow : (((k ^ d : ℕ) : ℝ)) ^ (1 / (d : ℝ)) = (k : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (k : ℝ) d,
      ← Real.rpow_mul hk_pos.le, mul_one_div_cancel hd_ne, Real.rpow_one]
  have hv₁_pos : 0 < (1 - ε) * ((k ^ d : ℕ) : ℝ) / ζ₂ := div_pos (mul_pos h1mε hkd_pos) hζ₂
  have hv₂_pos : 0 < (1 + ε) * ((k ^ d : ℕ) : ℝ) / ζ₁ := div_pos (mul_pos (by linarith) hkd_pos) hζ₁
  have hR₁ : originBallRadius d ((1 - ε) * ((k ^ d : ℕ) : ℝ) / ζ₂) = c₁ * (k : ℝ) := by
    rw [originBallRadius_of_pos hv₁_pos, show (1 - ε) * ((k ^ d : ℕ) : ℝ) / ζ₂ / unitBallVolume d =
      ((1 - ε) / ζ₂ / unitBallVolume d) * ((k ^ d : ℕ) : ℝ) by ring,
      Real.mul_rpow (div_nonneg (div_nonneg h1mε.le hζ₂.le) (unitBallVolume_pos d).le) hkd_pos.le,
      hk_rpow]
  have hR₂ : originBallRadius d ((1 + ε) * ((k ^ d : ℕ) : ℝ) / ζ₁) = c₂ * (k : ℝ) := by
    rw [originBallRadius_of_pos hv₂_pos, show (1 + ε) * ((k ^ d : ℕ) : ℝ) / ζ₁ / unitBallVolume d =
      ((1 + ε) / ζ₁ / unitBallVolume d) * ((k ^ d : ℕ) : ℝ) by ring,
      Real.mul_rpow (div_nonneg (div_nonneg (by linarith) hζ₁.le) (unitBallVolume_pos d).le)
        hkd_pos.le, hk_rpow]
  let m : ℕ := Nat.floor (c₂ * (k : ℝ)) + 1
  let x₀ : Fin d → ℤ := Pi.single (0 : Fin d) (m : ℤ)
  have hm_gt : c₂ * (k : ℝ) < (m : ℝ) := by
    dsimp [m]; push_cast; exact Nat.lt_floor_add_one (c₂ * (k : ℝ))
  have hm_lt : (m : ℝ) < c₁ * (k : ℝ) := by
    have hfl := Nat.floor_le (mul_pos hc₂_pos hk_pos).le; dsimp [m]; push_cast; linarith
  have hx_in : zLatticeToEuclidean d x₀ ∈
      originBallOfVolume d ((1 - ε) * ((k ^ d : ℕ) : ℝ) / ζ₂) := by
    rw [originBallOfVolume_of_pos hv₁_pos, Metric.mem_ball, dist_zero_right,
      norm_zLatticeToEuclidean_single d 0 m, hR₁]; exact hm_lt
  have hx_out : zLatticeToEuclidean d x₀ ∉
      originBallOfVolume d ((1 + ε) * ((k ^ d : ℕ) : ℝ) / ζ₁) := by
    rw [originBallOfVolume_of_pos hv₂_pos, Metric.mem_ball, dist_zero_right,
      norm_zLatticeToEuclidean_single d 0 m, hR₂, not_lt]; exact hm_gt.le
  exact hx_out (hω₂.2 x₀ (hω₁.1 x₀ hx_in))

/-- **Uniqueness of the point-source aggregate density**: in dimension `d ≥ 1`, at most one real
number `ζ_a` can satisfy `IsAggregateDensity d lam ζ_a`. -/
theorem IsAggregateDensity.unique {d : ℕ} [NeZero d] {lam ζ₁ ζ₂ : ℝ}
    (h₁ : IsAggregateDensity d lam ζ₁) (h₂ : IsAggregateDensity d lam ζ₂) : ζ₁ = ζ₂ :=
  le_antisymm (le_of_isAggregateDensity h₁ h₂) (le_of_isAggregateDensity h₂ h₁)

/-- Rescaled point-source ARW aggregate `a_n(x) = 1_{Stab(n δ₀)(⌊n^{1/d} x⌋) = s}` on `ℝ^d`. -/
noncomputable def rescaledAggregate (d n : ℕ) (ω : ARWStack (Fin d → ℤ))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if terminalSleepInd d (pointSourceInit d n) ω
      (fun i ↦ Int.floor ((n : ℝ) ^ (1 / (d : ℝ)) * x.ofLp i)) = 1 then 1 else 0

/-- Definitional expansion of `rescaledAggregate`. -/
theorem rescaledAggregate_def (d n : ℕ) (ω : ARWStack (Fin d → ℤ))
    (x : EuclideanSpace ℝ (Fin d)) :
    rescaledAggregate d n ω x =
      if terminalSleepInd d (pointSourceInit d n) ω
          (fun i ↦ Int.floor ((n : ℝ) ^ (1 / (d : ℝ)) * x.ofLp i)) = 1 then 1 else 0 := by rfl

/-- Sequential weak-$*$ convergence against bounded continuous test functions on `ℝ^d` with respect
to Lebesgue measure. -/
def WeakStarTendsto (d : ℕ) (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ φ : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
    Tendsto (fun n : ℕ ↦ ∫ x, f n x * φ x ∂volume) atTop (𝓝 (∫ x, g x * φ x ∂volume))

/-- Definitional expansion of `WeakStarTendsto`. -/
theorem weakStarTendsto_def (d : ℕ) (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    WeakStarTendsto d f g = ∀ φ : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
      Tendsto (fun n : ℕ ↦ ∫ x, f n x * φ x ∂volume) atTop (𝓝 (∫ x, g x * φ x ∂volume)) := by rfl

/-- Almost-sure weak-$*$ convergence of `rescaledAggregate d n ω` to `ζ_a 1_B`, where `B` is the
origin-centered Euclidean ball of volume `1 / ζ_a`. -/
def HasUniformRescaledAggregate (d : ℕ) (lam ζ_a : ℝ) : Prop :=
  0 < ζ_a ∧ ∀ᵐ ω ∂arwStackMeasure (latticeNeighbors d) lam,
    WeakStarTendsto d (fun n ↦ rescaledAggregate d n ω)
      ((originBallOfVolume d (1 / ζ_a)).indicator fun _ ↦ ζ_a)

/-- Existence of an aggregate density `ζ_a` for which `rescaledAggregate d n ω` converges weak-$*$
almost surely to `ζ_a 1_B`. -/
def UniformAggregateScalingProp (d : ℕ) (lam : ℝ) : Prop :=
  ∃ ζ_a : ℝ, IsAggregateDensity d lam ζ_a ∧ HasUniformRescaledAggregate d lam ζ_a

/-- `UniformAggregateScalingProp` directly entails `PointSourceAggregateDensityProp`. -/
theorem UniformAggregateScalingProp.to_pointSourceAggregateDensityProp {d : ℕ} {lam : ℝ}
    (h : UniformAggregateScalingProp d lam) : PointSourceAggregateDensityProp d lam :=
  let ⟨ζ_a, hagg, _⟩ := h; ⟨ζ_a, hagg⟩

/-- **Uniqueness of the uniform macroscopic scaling density**: in dimension `d ≥ 1`, at most one
`ζ_a` can satisfy `HasUniformRescaledAggregate d lam ζ_a`. -/
theorem HasUniformRescaledAggregate.unique {d : ℕ} [NeZero d] {lam ζ₁ ζ₂ : ℝ}
    (h₁ : HasUniformRescaledAggregate d lam ζ₁) (h₂ : HasUniformRescaledAggregate d lam ζ₂) :
    ζ₁ = ζ₂ := by
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  obtain ⟨ω, hω₁, hω₂⟩ := (h₁.2.and h₂.2).exists
  let r : ℝ := min (originBallRadius d (1 / ζ₁)) (originBallRadius d (1 / ζ₂))
  have hr_pos : 0 < r :=
    lt_min (originBallRadius_pos (one_div_pos.mpr h₁.1))
      (originBallRadius_pos (one_div_pos.mpr h₂.1))
  let φ₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max 0 (r - ‖x‖)
  have hφ₀_cont : Continuous φ₀ := continuous_const.max (continuous_const.sub continuous_norm)
  have hφ₀_nonneg : ∀ x, 0 ≤ φ₀ x := fun _ ↦ le_max_left 0 _
  have hφ₀_bound : ∀ x, ‖φ₀ x‖ ≤ r := fun x ↦ by
    rw [Real.norm_of_nonneg (hφ₀_nonneg x)]; exact max_le hr_pos.le (sub_le_self r (norm_nonneg x))
  let φ : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup φ₀ hφ₀_cont r hφ₀_bound
  have hφ_apply : ∀ x, φ x = max 0 (r - ‖x‖) := fun _ ↦ rfl
  have hind_eq : ∀ {ζ : ℝ} (hζ : 0 < ζ) (hsub : r ≤ originBallRadius d (1 / ζ))
      (x : EuclideanSpace ℝ (Fin d)),
      (originBallOfVolume d (1 / ζ)).indicator (fun _ ↦ ζ) x * φ x = ζ * φ x := by
    intro ζ hζ hsub x; rw [originBallOfVolume_of_pos (one_div_pos.mpr hζ)]
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (originBallRadius d (1 / ζ))
    · rw [Set.indicator_of_mem hx]
    · have hrx : r ≤ ‖x‖ := hsub.trans (by simpa [Metric.mem_ball, dist_zero_right] using hx)
      have hφ0 : φ x = 0 := by rw [hφ_apply]; exact max_eq_left (sub_nonpos.mpr hrx)
      rw [Set.indicator_of_notMem hx, zero_mul, hφ0, mul_zero]
  have hint_eq := tendsto_nhds_unique (hω₁ φ) (hω₂ φ)
  simp_rw [hind_eq h₁.1 (min_le_left _ _), hind_eq h₂.1 (min_le_right _ _),
    integral_const_mul] at hint_eq
  have hφ_int : Integrable (fun x ↦ φ x) volume := by
    have hdom : Integrable ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r).indicator
        (fun _ ↦ r)) volume :=
      (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
    refine hdom.mono' φ.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    have hφx_nn : 0 ≤ φ x := hφ₀_nonneg x
    rw [Real.norm_of_nonneg hφx_nn, hφ_apply]
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r
    · rw [Set.indicator_of_mem hx]; exact max_le hr_pos.le (sub_le_self r (norm_nonneg x))
    · rw [Set.indicator_of_notMem hx]
      exact max_le le_rfl (sub_nonpos.mpr (by simpa [Metric.mem_ball, dist_zero_right] using hx))
  have hφ_pos : 0 < ∫ x, φ x ∂volume := by
    have hr2 : 0 < r / 2 := half_pos hr_pos
    have hlow : ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / 2), (r / 2) ∂volume ≤
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / 2), φ x ∂volume := by
      refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hφ_int.integrableOn
        measurableSet_ball fun x hx ↦ ?_
      rw [Metric.mem_ball, dist_zero_right] at hx; rw [hφ_apply]
      exact le_max_of_le_right (by linarith)
    have hsub := setIntegral_le_integral hφ_int (Filter.Eventually.of_forall hφ₀_nonneg)
      (s := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / 2))
    have hconst_pos : 0 <
        ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / 2), (r / 2) ∂volume := by
      rw [setIntegral_const, smul_eq_mul]
      exact mul_pos (ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hr2).ne'
        measure_ball_lt_top.ne) hr2
    exact lt_of_lt_of_le hconst_pos (hlow.trans hsub)
  exact mul_right_cancel₀ hφ_pos.ne' hint_eq

/-! ### 4. Microscopic limit and Kolmogorov's extension theorem -/

private lemma measurable_sleepConfigMap (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ) :
    Measurable (fun (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) ↦
      decide (terminalSleepInd d η₀ ω x = 1)) := by
  refine Measurable.of_eval fun x ↦ ?_
  have hm : Measurable (fun ω : ARWStack (Fin d → ℤ) ↦ terminalSleepInd d η₀ ω x) :=
    (measurable_terminalSleepInd (d := d) x).comp (measurable_const.prodMk measurable_id)
  exact (measurable_of_countable (fun k : ℕ ↦ decide (k = 1))).comp hm

private lemma isProbabilityMeasure_map_of_measurable {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure X) [IsProbabilityMeasure μ] {f : X → Y} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Law `α_n` on `(Fin d → ℤ) → Bool` of the point-source ARW aggregate `Stab(n δ₀)`. -/
noncomputable def pointSourceAggregateLaw (d : ℕ) (lam : ℝ) (n : ℕ) :
    Measure ((Fin d → ℤ) → Bool) :=
  (arwStackMeasure (latticeNeighbors d) lam).map
    (fun ω x ↦ decide (terminalSleepInd d (pointSourceInit d n) ω x = 1))

/-- Definitional expansion of `pointSourceAggregateLaw`. -/
theorem pointSourceAggregateLaw_def (d : ℕ) (lam : ℝ) (n : ℕ) :
    pointSourceAggregateLaw d lam n =
      (arwStackMeasure (latticeNeighbors d) lam).map
        (fun ω x ↦ decide (terminalSleepInd d (pointSourceInit d n) ω x = 1)) := by rfl

/-- In dimension `d ≥ 1`, `pointSourceAggregateLaw d lam n` is a probability measure. -/
theorem isProbabilityMeasure_pointSourceAggregateLaw (d : ℕ) [NeZero d] (lam : ℝ) (n : ℕ) :
    IsProbabilityMeasure (pointSourceAggregateLaw d lam n) := by
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  rw [pointSourceAggregateLaw_def]
  exact isProbabilityMeasure_map_of_measurable _ (measurable_sleepConfigMap d (pointSourceInit d n))

/-- Finite-window marginal `μ|_V` on `V → Bool` of a configuration measure `μ`. -/
noncomputable def configMarginal {d : ℕ} (μ : Measure ((Fin d → ℤ) → Bool))
    (V : Finset (Fin d → ℤ)) : Measure (V → Bool) :=
  μ.map V.restrict

/-- Definitional expansion of `configMarginal`. -/
theorem configMarginal_def {d : ℕ} (μ : Measure ((Fin d → ℤ) → Bool)) (V : Finset (Fin d → ℤ)) :
    configMarginal μ V = μ.map V.restrict := by rfl

/-- Every finite-window marginal of a probability measure on `(Fin d → ℤ) → Bool` is a probability
measure. -/
instance instIsProbabilityMeasureConfigMarginal {d : ℕ} (μ : Measure ((Fin d → ℤ) → Bool))
    [IsProbabilityMeasure μ] (V : Finset (Fin d → ℤ)) :
    IsProbabilityMeasure (configMarginal μ V) := by
  rw [configMarginal_def]
  exact isProbabilityMeasure_map_of_measurable μ (Finset.measurable_restrict V)

/-- Cylinderwise convergence of all finite-window marginals of `pointSourceAggregateLaw d lam n`
as `n → ∞`. -/
def PointSourceMicroscopicLimitProp (d : ℕ) (lam : ℝ) : Prop :=
  ∀ (V : Finset (Fin d → ℤ)) (ξ : V → Bool),
    ∃ p : ℝ, Tendsto (fun n : ℕ ↦ (configMarginal (pointSourceAggregateLaw d lam n) V).real {ξ})
      atTop (𝓝 p)

/-- Predicate stating that `α` is a probability measure on `(Fin d → ℤ) → Bool` whose finite-window
marginals equal the `n → ∞` limits of `pointSourceAggregateLaw d lam n`. -/
def IsPointSourceMicroscopicLimit (d : ℕ) (lam : ℝ) (α : Measure ((Fin d → ℤ) → Bool)) : Prop :=
  IsProbabilityMeasure α ∧
    ∀ (V : Finset (Fin d → ℤ)) (ξ : V → Bool),
      Tendsto (fun n : ℕ ↦ (configMarginal (pointSourceAggregateLaw d lam n) V).real {ξ})
        atTop (𝓝 ((configMarginal α V).real {ξ}))

private lemma measure_eq_of_forall_singleton_finite {X : Type*} [Finite X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {μ ν : Measure X} (h : ∀ x : X, μ {x} = ν {x}) : μ = ν := by
  ext S _; have hS : S = ⋃ x ∈ S.toFinite.toFinset, ({x} : Set X) := by ext x; simp
  rw [hS,
    measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ MeasurableSet.of_discrete),
    measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ MeasurableSet.of_discrete)]
  exact Finset.sum_congr rfl fun x _ ↦ h x

private lemma measureReal_sum_univ_eq_one {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    (∑ x : X, μ.real {x}) = 1 := by
  have huniv : (Set.univ : Set X) = ⋃ x ∈ (Finset.univ : Finset X), ({x} : Set X) := by ext x; simp
  have hmeas : μ Set.univ = ∑ x ∈ (Finset.univ : Finset X), μ {x} := by
    rw [huniv, measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ MeasurableSet.of_discrete)]
  rw [measure_univ] at hmeas; simp_rw [Measure.real_def]
  rw [← ENNReal.toReal_sum (fun x _ ↦ measure_ne_top μ {x}), ← hmeas, ENNReal.toReal_one]

private lemma tendsto_sum_finset {ι κ : Type*} {l : Filter κ} (s : Finset ι)
    {f : ι → κ → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma finset_sum_measure_apply {ι X : Type*} [MeasurableSpace X] (s : Finset ι)
    (m : ι → Measure X) (A : Set X) : (∑ i ∈ s, m i) A = ∑ i ∈ s, m i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- **Uniqueness of the point-source microscopic limit measure**: any two probability measures on
`(Fin d → ℤ) → Bool` satisfying `IsPointSourceMicroscopicLimit d lam` coincide. -/
theorem IsPointSourceMicroscopicLimit.unique {d : ℕ} {lam : ℝ}
    {α₁ α₂ : Measure ((Fin d → ℤ) → Bool)}
    (h₁ : IsPointSourceMicroscopicLimit d lam α₁) (h₂ : IsPointSourceMicroscopicLimit d lam α₂) :
    α₁ = α₂ := by
  have _ : IsProbabilityMeasure α₁ := h₁.1; have _ : IsProbabilityMeasure α₂ := h₂.1
  let P : ∀ V : Finset (Fin d → ℤ), Measure (∀ _ : V, Bool) := fun V ↦ configMarginal α₁ V
  have hP_lim₁ : IsProjectiveLimit (α := fun _ : Fin d → ℤ ↦ Bool) α₁ P :=
    fun V ↦ (configMarginal_def α₁ V).symm
  have hP_lim₂ : IsProjectiveLimit (α := fun _ : Fin d → ℤ ↦ Bool) α₂ P := by
    intro V; rw [← configMarginal_def]
    refine measure_eq_of_forall_singleton_finite fun ξ ↦ ?_
    have hreal := tendsto_nhds_unique (h₂.2 V ξ) (h₁.2 V ξ)
    change configMarginal α₂ V {ξ} = configMarginal α₁ V {ξ}
    rw [← ENNReal.ofReal_toReal (measure_ne_top (configMarginal α₂ V) {ξ}),
      ← ENNReal.ofReal_toReal (measure_ne_top (configMarginal α₁ V) {ξ})]
    exact congrArg ENNReal.ofReal hreal
  exact hP_lim₁.unique hP_lim₂

/-- **Kolmogorov's extension theorem for the ARW microscopic limit**: in dimension `d ≥ 1`,
cylinderwise marginal convergence `PointSourceMicroscopicLimitProp d lam` holds if and only if
there exists a unique probability measure `α` on `(Fin d → ℤ) → Bool` satisfying
`IsPointSourceMicroscopicLimit d lam α`. -/
theorem existsUnique_pointSourceMicroscopicLimit (d : ℕ) [NeZero d] (lam : ℝ) :
    PointSourceMicroscopicLimitProp d lam ↔
      ∃! α : Measure ((Fin d → ℤ) → Bool), IsPointSourceMicroscopicLimit d lam α := by
  constructor
  · intro hmicro; choose p hp using hmicro
    have hprob_n := isProbabilityMeasure_pointSourceAggregateLaw d lam
    have hp_nonneg : ∀ V ξ, 0 ≤ p V ξ := fun V ξ ↦
      ge_of_tendsto' (hp V ξ) fun _ ↦ measureReal_nonneg
    have hp_sum : ∀ V : Finset (Fin d → ℤ), (∑ ξ : V → Bool, p V ξ) = 1 := by
      intro V
      have hsum_tend := tendsto_sum_finset (Finset.univ : Finset (V → Bool)) fun ξ _ ↦ hp V ξ
      have hconst : (fun n : ℕ ↦ ∑ ξ : V → Bool,
          (configMarginal (pointSourceAggregateLaw d lam n) V).real {ξ}) = fun _ ↦ (1 : ℝ) := by
        ext n; have _ := hprob_n n
        exact measureReal_sum_univ_eq_one (configMarginal (pointSourceAggregateLaw d lam n) V)
      rw [hconst] at hsum_tend; exact tendsto_nhds_unique hsum_tend tendsto_const_nhds
    let P : ∀ V : Finset (Fin d → ℤ), Measure (∀ _ : V, Bool) :=
      fun V ↦ ∑ ξ : V → Bool, ENNReal.ofReal (p V ξ) • Measure.dirac ξ
    have hP_apply : ∀ (V : Finset (Fin d → ℤ)) (ξ : V → Bool),
        P V {ξ} = ENNReal.ofReal (p V ξ) := by
      intro V ξ
      change (∑ η : V → Bool, ENNReal.ofReal (p V η) • Measure.dirac η) {ξ} = _
      rw [finset_sum_measure_apply, Finset.sum_eq_single ξ]
      · rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]; simp
      · intro η _ hηξ
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete,
          Set.indicator_of_notMem (by simpa using hηξ), mul_zero]
      · intro hξ; exact (hξ (Finset.mem_univ ξ)).elim
    have hP_prob : ∀ V : Finset (Fin d → ℤ), IsProbabilityMeasure (P V) := by
      intro V; refine ⟨?_⟩
      change (∑ η : V → Bool, ENNReal.ofReal (p V η) • Measure.dirac η) Set.univ = 1
      rw [finset_sum_measure_apply]
      have hterm : ∀ η : V → Bool,
          (ENNReal.ofReal (p V η) • Measure.dirac η) Set.univ = ENNReal.ofReal (p V η) := fun η ↦ by
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
          Set.indicator_univ, Pi.one_apply, mul_one]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun ξ _ ↦ hp_nonneg V ξ), hp_sum V, ENNReal.ofReal_one]
    have hP_proj : IsProjectiveMeasureFamily (α := fun _ : Fin d → ℤ ↦ Bool) P := by
      intro I J hJI
      refine (measure_eq_of_forall_singleton_finite fun ξ ↦ ?_).symm
      change ((P I).map (Finset.restrict₂ (π := fun _ : Fin d → ℤ ↦ Bool) hJI)) {ξ} = P J {ξ}
      rw [hP_apply J ξ, Measure.map_apply
        (Finset.measurable_restrict₂ (X := fun _ : Fin d → ℤ ↦ Bool) hJI)
        MeasurableSet.of_discrete]
      have hpre : (Finset.restrict₂ (π := fun _ : Fin d → ℤ ↦ Bool) hJI ⁻¹'
          ({ξ} : Set (J → Bool))) =
          ⋃ η ∈ (Finset.univ.filter fun η : I → Bool ↦
            Finset.restrict₂ (π := fun _ : Fin d → ℤ ↦ Bool) hJI η = ξ),
            ({η} : Set (I → Bool)) := by ext η; simp
      rw [hpre, measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun _ _ ↦ MeasurableSet.of_discrete)]
      simp_rw [hP_apply I, ← ENNReal.ofReal_sum_of_nonneg (fun η _ ↦ hp_nonneg I η)]; congr 1
      have hmarg_n : ∀ n : ℕ,
          (configMarginal (pointSourceAggregateLaw d lam n) J).real {ξ} =
            ∑ η ∈ Finset.univ.filter (fun η : I → Bool ↦
              Finset.restrict₂ (π := fun _ : Fin d → ℤ ↦ Bool) hJI η = ξ),
              (configMarginal (pointSourceAggregateLaw d lam n) I).real {η} := by
        intro n; have _ := hprob_n n
        have hcomp : configMarginal (pointSourceAggregateLaw d lam n) J =
            (configMarginal (pointSourceAggregateLaw d lam n) I).map
              (Finset.restrict₂ (π := fun _ : Fin d → ℤ ↦ Bool) hJI) := by
          rw [configMarginal_def, configMarginal_def,
            Measure.map_map (Finset.measurable_restrict₂ hJI) (Finset.measurable_restrict I)]; rfl
        rw [hcomp, Measure.real_def, Measure.map_apply
          (Finset.measurable_restrict₂ (X := fun _ : Fin d → ℤ ↦ Bool) hJI)
          MeasurableSet.of_discrete, hpre, measure_biUnion_finset
          (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne) (fun _ _ ↦ MeasurableSet.of_discrete),
          ENNReal.toReal_sum (fun η _ ↦ measure_ne_top _ {η})]; rfl
      have hsum_tend := tendsto_sum_finset
        (Finset.univ.filter fun η : I → Bool ↦
          Finset.restrict₂ (π := fun _ : Fin d → ℤ ↦ Bool) hJI η = ξ) fun η _ ↦ hp I η
      rw [← funext hmarg_n] at hsum_tend
      exact (tendsto_nhds_unique (hp J ξ) hsum_tend).symm
    let α : Measure ((Fin d → ℤ) → Bool) :=
      MeasureTheory.projectiveLimitExtension (α := fun _ : Fin d → ℤ ↦ Bool) P hP_proj
    have hα_prob : IsProbabilityMeasure α :=
      MeasureTheory.instIsProbabilityMeasureProjectiveLimit
        (α := fun _ : Fin d → ℤ ↦ Bool) P hP_proj
    have hα_lim : IsPointSourceMicroscopicLimit d lam α := by
      refine ⟨hα_prob, fun V ξ ↦ ?_⟩
      have hmarg : (configMarginal α V).real {ξ} = p V ξ := by
        rw [configMarginal_def,
          MeasureTheory.map_restrict_projectiveLimit (α := fun _ : Fin d → ℤ ↦ Bool) P hP_proj V,
          Measure.real_def, hP_apply V ξ, ENNReal.toReal_ofReal (hp_nonneg V ξ)]
      rw [hmarg]; exact hp V ξ
    exact ⟨α, hα_lim, fun α' hα' ↦ hα'.unique hα_lim⟩
  · rintro ⟨α, hα, _⟩ V ξ; exact ⟨(configMarginal α V).real {ξ}, hα.2 V ξ⟩

/-! ### 5. Translation invariance and bulk site density -/

/-- Existence of a translation-invariant point-source microscopic limit `α` on `(Fin d → ℤ) → Bool`.
-/
def PointSourceTranslationInvarianceProp (d : ℕ) (lam : ℝ) : Prop :=
  ∃ α : Measure ((Fin d → ℤ) → Bool),
    IsPointSourceMicroscopicLimit d lam α ∧ IsLatticeShiftInvariant d α

/-- Asymptotic site density `ζ` of `η : (Fin d → ℤ) → Bool` along `ℓ^∞` boxes `[-N, N]^d`. -/
def HasAsymptoticSiteDensity (d : ℕ) (η : (Fin d → ℤ) → Bool) (ζ : ℝ) : Prop :=
  Tendsto (fun N : ℕ ↦
    (((latticeBox d N).filter (fun x ↦ η x = true)).card : ℝ) / ((latticeBox d N).card : ℝ))
    atTop (𝓝 ζ)

/-- Definitional expansion of `HasAsymptoticSiteDensity`. -/
theorem hasAsymptoticSiteDensity_def (d : ℕ) (η : (Fin d → ℤ) → Bool) (ζ : ℝ) :
    HasAsymptoticSiteDensity d η ζ =
      Tendsto (fun N : ℕ ↦
        (((latticeBox d N).filter (fun x ↦ η x = true)).card : ℝ) / ((latticeBox d N).card : ℝ))
        atTop (𝓝 ζ) := by rfl

/-- The point-source microscopic limit `α` is supported on configurations of asymptotic site
density `ζ_a`. -/
def PointSourceBulkDensityProp (d : ℕ) (lam : ℝ) : Prop :=
  ∃ (ζ_a : ℝ) (α : Measure ((Fin d → ℤ) → Bool)),
    IsAggregateDensity d lam ζ_a ∧ IsPointSourceMicroscopicLimit d lam α ∧
      ∀ᵐ η ∂α, HasAsymptoticSiteDensity d η ζ_a

/-- If a translation-invariant probability measure `α` on `(Fin d → ℤ) → Bool` is almost surely
supported on configurations of asymptotic site density `ζ`, then `α.real {η | η 0 = true} = ζ`. -/
theorem origin_sleepProb_eq_of_shiftInvariant_of_ae_density {d : ℕ}
    {α : Measure ((Fin d → ℤ) → Bool)} {ζ : ℝ}
    [IsProbabilityMeasure α] (hinv : IsLatticeShiftInvariant d α)
    (hdens : ∀ᵐ η ∂α, HasAsymptoticSiteDensity d η ζ) :
    α.real {η | η 0 = true} = ζ := by
  let boxAvg : ℕ → ((Fin d → ℤ) → Bool) → ℝ := fun N η ↦
    (((latticeBox d N).filter (fun x ↦ η x = true)).card : ℝ) / ((latticeBox d N).card : ℝ)
  have hmeas_site : ∀ x : Fin d → ℤ, MeasurableSet {η : (Fin d → ℤ) → Bool | η x = true} :=
    fun x ↦ measurableSet_eq_fun (measurable_pi_apply x) measurable_const
  have hsite_prob : ∀ x : Fin d → ℤ, α.real {η | η x = true} = α.real {η | η 0 = true} := by
    intro x; have hmp := (isLatticeShiftInvariant_iff d).mp hinv x
    have hpre : latticeShift x ⁻¹' {η : (Fin d → ℤ) → Bool | η 0 = true} =
        {η : (Fin d → ℤ) → Bool | η x = true} := by ext η; simp [latticeShift_apply]
    rw [Measure.real_def, Measure.real_def, ← hpre,
      hmp.measure_preimage (hmeas_site 0).nullMeasurableSet]
  have hbox_eq : ∀ (N : ℕ) (η : (Fin d → ℤ) → Bool), boxAvg N η =
      (∑ x ∈ latticeBox d N,
        ({ξ : (Fin d → ℤ) → Bool | ξ x = true}).indicator (fun _ ↦ (1 : ℝ)) η) /
        ((latticeBox d N).card : ℝ) := by
    intro N η; dsimp [boxAvg]; congr 1; rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; by_cases hx : η x = true <;> simp [hx]
  have hmeas_box : ∀ N : ℕ, AEStronglyMeasurable (boxAvg N) α := fun N ↦ by
    rw [funext (hbox_eq N)]
    exact ((Finset.measurable_sum (latticeBox d N) fun x _ ↦
      measurable_const.indicator (hmeas_site x)).div_const _).aestronglyMeasurable
  have hbound : ∀ N : ℕ, ∀ᵐ η ∂α, ‖boxAvg N η‖ ≤ 1 := fun N ↦ Filter.Eventually.of_forall fun η ↦ by
    have h0 : 0 ≤ boxAvg N η := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [Real.norm_of_nonneg h0]; dsimp [boxAvg]
    exact (div_le_one (Nat.cast_pos.mpr (latticeBox_nonempty d N).card_pos)).mpr
      (Nat.cast_le.mpr (Finset.card_filter_le _ _))
  have hint_sum : ∀ (s : Finset (Fin d → ℤ)),
      ∫ η, (∑ x ∈ s,
        ({ξ : (Fin d → ℤ) → Bool | ξ x = true}).indicator (fun _ ↦ (1 : ℝ)) η) ∂α =
        ∑ x ∈ s, ∫ η,
          ({ξ : (Fin d → ℤ) → Bool | ξ x = true}).indicator (fun _ ↦ (1 : ℝ)) η ∂α := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha iht =>
      have ht_int : Integrable (fun η ↦ ∑ x ∈ t,
          ({ξ : (Fin d → ℤ) → Bool | ξ x = true}).indicator (fun _ ↦ (1 : ℝ)) η) α := by
        clear ha iht; induction t using Finset.induction_on with
        | empty => simp
        | insert b u hb ihu =>
          simp only [Finset.sum_insert hb]
          exact ((integrable_indicator_iff (hmeas_site b)).mpr
            (integrableOn_const (measure_ne_top α _))).add ihu
      simp only [Finset.sum_insert ha]
      rw [integral_add ((integrable_indicator_iff (hmeas_site a)).mpr
        (integrableOn_const (measure_ne_top α _))) ht_int, iht]
  have hint_N : ∀ N : ℕ, ∫ η, boxAvg N η ∂α = α.real {η | η 0 = true} := by
    intro N; simp_rw [hbox_eq N, integral_div]; rw [hint_sum (latticeBox d N)]
    have hterm : ∀ x ∈ latticeBox d N,
        ∫ η, ({ξ : (Fin d → ℤ) → Bool | ξ x = true}).indicator (fun _ ↦ (1 : ℝ)) η ∂α =
          α.real {η | η 0 = true} := fun x _ ↦ by
      rw [integral_indicator (hmeas_site x), setIntegral_const, smul_eq_mul, mul_one, hsite_prob x]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (latticeBox_nonempty d N).card_pos.ne')
  have htend := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hmeas_box
    (integrable_const 1) hbound hdens
  have huniv_real : α.real Set.univ = 1 := by simp [Measure.real_def, measure_univ]
  simp only [hint_N, integral_const, huniv_real, smul_eq_mul, one_mul] at htend
  exact tendsto_nhds_unique tendsto_const_nhds htend

/-- Combining translation invariance and almost-sure asymptotic density `ζ_a` in dimension `d ≥ 1`
uniquely pins down `α.real {η | η 0 = true} = ζ_a`. -/
theorem pointSource_origin_sleepProb_eq_aggregateDensity {d : ℕ} [NeZero d] {lam ζ_a : ℝ}
    {α : Measure ((Fin d → ℤ) → Bool)}
    (htrans : PointSourceTranslationInvarianceProp d lam) (hbulk : PointSourceBulkDensityProp d lam)
    (hζ : IsAggregateDensity d lam ζ_a) (hα : IsPointSourceMicroscopicLimit d lam α) :
    α.real {η | η 0 = true} = ζ_a := by
  rcases htrans with ⟨α₁, hα₁, hinv₁⟩
  rcases hbulk with ⟨ζ₂, α₂, hζ₂, hα₂, hdens₂⟩
  have heq₁ : α = α₁ := hα.unique hα₁; have heq₂ : α = α₂ := hα.unique hα₂
  have hζeq : ζ_a = ζ₂ := hζ.unique hζ₂; have _ : IsProbabilityMeasure α := hα.1
  exact origin_sleepProb_eq_of_shiftInvariant_of_ae_density
    (heq₁ ▸ hinv₁) (hζeq ▸ heq₂ ▸ hdens₂)

/-! ### 6. Multiple sources, quadrature domains, and universal microstructure -/

/-- Admissible continuum source domain `A ⊂ ℝ^d`: a bounded open set with null boundary. -/
def IsAdmissibleSourceDomain (d : ℕ) (A : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsOpen A ∧ Bornology.IsBounded A ∧ volume (closure A \ A) = 0

/-- Definitional expansion of `IsAdmissibleSourceDomain`. -/
theorem isAdmissibleSourceDomain_def (d : ℕ) (A : Set (EuclideanSpace ℝ (Fin d))) :
    IsAdmissibleSourceDomain d A =
      (IsOpen A ∧ Bornology.IsBounded A ∧ volume (closure A \ A) = 0) := by rfl

/-- Every open Euclidean ball in dimension `d ≥ 1` is an admissible source domain. -/
theorem isAdmissibleSourceDomain_ball (d : ℕ) [NeZero d]
    (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    IsAdmissibleSourceDomain d (Metric.ball c r) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨0, WithLp.toLp 2 (fun _ ↦ 1), fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) (0 : Fin d); norm_num at h0⟩
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, ?_⟩
  rcases le_or_gt r 0 with hr | hr
  · simp [Metric.ball_eq_empty.mpr hr]
  · rw [← Metric.isOpen_ball.frontier_eq, frontier_ball c hr.ne']
    exact MeasureTheory.Measure.addHaar_sphere volume c r

/-- Initial lattice particle configuration `1_{A ∩ ε ℤ^d}` placing `1` active particle at each
`z ∈ ℤ^d` with `ε z ∈ A` and `0` elsewhere. -/
noncomputable def multiSourceInit (d : ℕ) (A : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    (Fin d → ℤ) → ℕ :=
  fun z ↦ A.indicator (fun _ ↦ 1) (ε • zLatticeToEuclidean d z)

/-- Definitional expansion of `multiSourceInit`. -/
theorem multiSourceInit_def (d : ℕ) (A : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    multiSourceInit d A ε = fun z ↦ A.indicator (fun _ ↦ 1) (ε • zLatticeToEuclidean d z) := by
  rfl

/-- `multiSourceInit d A ε z = 1` when `ε • zLatticeToEuclidean d z ∈ A`. -/
theorem multiSourceInit_apply_of_mem {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    {z : Fin d → ℤ} (hz : ε • zLatticeToEuclidean d z ∈ A) :
    multiSourceInit d A ε z = 1 := Set.indicator_of_mem hz _

/-- `multiSourceInit d A ε z = 0` when `ε • zLatticeToEuclidean d z ∉ A`. -/
theorem multiSourceInit_apply_of_notMem {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    {z : Fin d → ℤ} (hz : ε • zLatticeToEuclidean d z ∉ A) :
    multiSourceInit d A ε z = 0 := Set.indicator_of_notMem hz _

/-- For any bounded set `A ⊂ ℝ^d` and mesh `ε > 0`, `multiSourceInit d A ε` has finite support. -/
theorem finite_support_multiSourceInit {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    (hA : Bornology.IsBounded A) (hε : 0 < ε) :
    (Function.support (multiSourceInit d A ε)).Finite := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hA
  let N : ℕ := Nat.ceil (max 0 (R / ε))
  refine (latticeBox d N).finite_toSet.subset fun z hz ↦ ?_
  rw [Function.mem_support, multiSourceInit_def] at hz
  have hzA : ε • zLatticeToEuclidean d z ∈ A := Set.mem_of_indicator_ne_zero hz
  have hnorm_smul : ‖ε • zLatticeToEuclidean d z‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hzA
  rw [norm_smul, Real.norm_of_nonneg hε.le] at hnorm_smul
  have hnorm_le : ‖zLatticeToEuclidean d z‖ ≤ (N : ℝ) :=
    ((le_div_iff₀' hε).mpr hnorm_smul).trans ((le_max_right 0 (R / ε)).trans (Nat.le_ceil _))
  rw [Finset.mem_coe, mem_latticeBox_iff_forall_abs]; intro i
  have hsq : (z i : ℝ) ^ 2 ≤ ‖zLatticeToEuclidean d z‖ ^ 2 := by
    rw [norm_zLatticeToEuclidean_sq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j : ℝ)) (Finset.mem_univ i)
  have hcoord : |(z i : ℝ)| ≤ ‖zLatticeToEuclidean d z‖ := by
    nlinarith [abs_nonneg (z i : ℝ), norm_nonneg (zLatticeToEuclidean d z), sq_abs (z i : ℝ)]
  exact_mod_cast hcoord.trans hnorm_le

/-- Continuum-rescaled multiple-source sleeper configuration `Stab(1_{A ∩ ε ℤ^d})(⌊x / ε⌋)`. -/
noncomputable def rescaledMultiSourceAggregate (d : ℕ) (A : Set (EuclideanSpace ℝ (Fin d)))
    (ε : ℝ) (ω : ARWStack (Fin d → ℤ)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if terminalSleepInd d (multiSourceInit d A ε) ω
      (fun i ↦ Int.floor (x.ofLp i / ε)) = 1 then 1 else 0

/-- Definitional expansion of `rescaledMultiSourceAggregate`. -/
theorem rescaledMultiSourceAggregate_def (d : ℕ) (A : Set (EuclideanSpace ℝ (Fin d)))
    (ε : ℝ) (ω : ARWStack (Fin d → ℤ)) (x : EuclideanSpace ℝ (Fin d)) :
    rescaledMultiSourceAggregate d A ε ω x =
      if terminalSleepInd d (multiSourceInit d A ε) ω
          (fun i ↦ Int.floor (x.ofLp i / ε)) = 1 then 1 else 0 := by rfl

/-- Superharmonic quadrature domain predicate: `A_star` is a bounded open subset of `ℝ^d`
satisfying `ζ_a ∫_{A_star} u ≤ ∫_A u` for all Lebesgue-integrable continuous superharmonic `u`. -/
def IsQuadratureDomain (d : ℕ) (A : Set (EuclideanSpace ℝ (Fin d))) (ζ_a : ℝ)
    (A_star : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsOpen A_star ∧ Bornology.IsBounded A_star ∧
    ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
      IntegrableOn u A_star volume → TauCeti.SubharmonicOn (-u) A_star →
        ζ_a * ∫ x in A_star, u x ∂volume ≤ ∫ x in A, u x ∂volume

/-- Definitional expansion of `IsQuadratureDomain`. -/
theorem isQuadratureDomain_def (d : ℕ) (A : Set (EuclideanSpace ℝ (Fin d))) (ζ_a : ℝ)
    (A_star : Set (EuclideanSpace ℝ (Fin d))) :
    IsQuadratureDomain d A ζ_a A_star =
      (IsOpen A_star ∧ Bornology.IsBounded A_star ∧
        ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
          IntegrableOn u A_star volume → TauCeti.SubharmonicOn (-u) A_star →
            ζ_a * ∫ x in A_star, u x ∂volume ≤ ∫ x in A, u x ∂volume) := by rfl

/-- **Mass conservation for quadrature domains**: testing against constant harmonic functions `1`
and `-1` yields `(volume A).toReal = ζ_a * (volume A_star).toReal`. -/
theorem volume_eq_of_isQuadratureDomain {d : ℕ} {A A_star : Set (EuclideanSpace ℝ (Fin d))}
    {ζ_a : ℝ} (hQ : IsQuadratureDomain d A ζ_a A_star) :
    (volume A).toReal = ζ_a * (volume A_star).toReal := by
  rcases hQ with ⟨_, hAstar_bdd, hineq⟩
  have hfin : volume A_star ≠ ⊤ := hAstar_bdd.measure_lt_top.ne
  have h1 : ζ_a * (volume A_star).toReal ≤ (volume A).toReal := by
    have hi := hineq (fun _ ↦ 1) (integrableOn_const hfin)
      (InnerProductSpace.harmonicOnNhd_const (-1 : ℝ)).subharmonicOn
    simpa [Measure.real_def] using hi
  have h2 : (volume A).toReal ≤ ζ_a * (volume A_star).toReal := by
    have hsub : TauCeti.SubharmonicOn (-(fun _ : EuclideanSpace ℝ (Fin d) ↦ (-1 : ℝ))) A_star := by
      rw [show -(fun _ : EuclideanSpace ℝ (Fin d) ↦ (-1 : ℝ)) = fun _ ↦ (1 : ℝ) by ext; simp]
      exact (InnerProductSpace.harmonicOnNhd_const (1 : ℝ)).subharmonicOn
    have hi := hineq (fun _ ↦ -1) (integrableOn_const hfin) hsub
    simp only [integral_const, Measure.restrict_apply_univ, smul_eq_mul, mul_neg,
      Measure.real_def] at hi; linarith
  exact le_antisymm h2 h1

/-- Exact `ℝ≥0∞`-valued Lebesgue measure identity `volume A = ENNReal.ofReal (ζ_a * vol(A_star))`
for any bounded set `A` with quadrature domain `A_star`. -/
theorem volume_of_isQuadratureDomain {d : ℕ} {A A_star : Set (EuclideanSpace ℝ (Fin d))}
    {ζ_a : ℝ} (hA : Bornology.IsBounded A) (hQ : IsQuadratureDomain d A ζ_a A_star) :
    volume A = ENNReal.ofReal (ζ_a * (volume A_star).toReal) := by
  rw [← volume_eq_of_isQuadratureDomain hQ, ENNReal.ofReal_toReal hA.measure_lt_top.ne]

/-- Every bounded measurable source set `A` is contained up to Lebesgue measure zero inside any of
its quadrature domains `A_star` (`volume (A \ A_star) = 0`). -/
theorem volume_sdiff_eq_zero_of_isQuadratureDomain {d : ℕ}
    {A A_star : Set (EuclideanSpace ℝ (Fin d))} {ζ_a : ℝ}
    (hAm : MeasurableSet A) (hAb : Bornology.IsBounded A)
    (hQ : IsQuadratureDomain d A ζ_a A_star) :
    volume (A \ A_star) = 0 := by
  rcases hQ with ⟨hOpen, _, hineq⟩
  set S : Set (EuclideanSpace ℝ (Fin d)) := A \ A_star
  have hSm : MeasurableSet S := hAm.diff hOpen.measurableSet
  have hSfin : volume S ≠ ⊤ := (hAb.subset Set.sdiff_subset).measure_lt_top.ne
  let u : EuclideanSpace ℝ (Fin d) → ℝ := S.indicator (fun _ ↦ (-1 : ℝ))
  have hu0 : EqOn u 0 A_star := fun x hx ↦
    Set.indicator_of_notMem (fun (hs : x ∈ S) ↦ hs.2 hx) _
  have hu_int : IntegrableOn u A_star volume :=
    (integrableOn_congr_fun hu0 hOpen.measurableSet).mpr integrableOn_zero
  have hu_sub : TauCeti.SubharmonicOn (-u) A_star :=
    (InnerProductSpace.harmonicOnNhd_const (0 : ℝ)).subharmonicOn.congr hOpen
      fun x hx ↦ by simp [hu0 hx]
  have hi := hineq u hu_int hu_sub
  have hint_star : ∫ x in A_star, u x ∂volume = 0 := by
    rw [setIntegral_congr_fun hOpen.measurableSet hu0]; simp
  have hint_A : ∫ x in A, u x ∂volume = -(volume S).toReal := by
    have hind : A.indicator u = u := by
      ext x; by_cases hx : x ∈ A
      · simp [hx]
      · simp [hx, u, show x ∉ S from fun (hs : x ∈ S) ↦ hx hs.1]
    rw [← integral_indicator hAm, hind, integral_indicator hSm, setIntegral_const, smul_eq_mul,
      mul_neg_one, Measure.real_def]
  rw [hint_star, mul_zero, hint_A] at hi
  have hreal0 : (volume S).toReal = 0 := le_antisymm (by linarith) ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff (volume S)).mp hreal0).resolve_right hSfin

/-- Any quadrature domain `A_star` for `originBallOfVolume d v` (`d ≥ 1`, `0 ≤ v`, `0 < ζ_a`) has
Lebesgue volume `v / ζ_a`. -/
theorem volume_quadratureDomain_originBallOfVolume {d : ℕ} [NeZero d]
    {A_star : Set (EuclideanSpace ℝ (Fin d))} {v ζ_a : ℝ} (hv : 0 ≤ v) (hζ : 0 < ζ_a)
    (hQ : IsQuadratureDomain d (originBallOfVolume d v) ζ_a A_star) :
    (volume A_star).toReal = v / ζ_a := by
  have hvol := volume_eq_of_isQuadratureDomain hQ
  rw [← Measure.real_def, volumeReal_originBallOfVolume d hv] at hvol
  exact eq_div_of_mul_eq hζ.ne' (by linarith)

/-- At unit density `ζ_a = 1`, every bounded open set `A` is a quadrature domain for itself. -/
theorem isQuadratureDomain_self {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen A) (hbdd : Bornology.IsBounded A) : IsQuadratureDomain d A 1 A :=
  ⟨hopen, hbdd, fun _ _ _ ↦ by simp⟩

/-- Weak-$*$ convergence in probability (`TendstoInMeasure`) of random fields on `ℝ^d`. -/
def WeakStarTendstoInMeasure (d : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ι : Type*} (l : Filter ι) (f : ι → Ω → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ φ : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
    TendstoInMeasure μ (fun i ω ↦ ∫ x, f i ω x * φ x ∂volume) l
      (fun _ ↦ ∫ x, g x * φ x ∂volume)

/-- Essential uniqueness up to Lebesgue null sets preserves the weak-$*$ target `ζ_a 1_{A_star}`. -/
theorem weakStarTendstoInMeasure_indicator_congr_ae {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {ι : Type*} (l : Filter ι)
    (f : ι → Ω → EuclideanSpace ℝ (Fin d) → ℝ) {U A_star : Set (EuclideanSpace ℝ (Fin d))}
    (ζ_a : ℝ) (hae : U =ᵐ[volume] A_star) :
    WeakStarTendstoInMeasure d μ l f (U.indicator fun _ ↦ ζ_a) ↔
      WeakStarTendstoInMeasure d μ l f (A_star.indicator fun _ ↦ ζ_a) := by
  refine forall_congr' fun φ ↦ ?_
  have hint : ∫ x, U.indicator (fun _ ↦ ζ_a) x * φ x ∂volume =
      ∫ x, A_star.indicator (fun _ ↦ ζ_a) x * φ x ∂volume := by
    refine integral_congr_ae ?_; filter_upwards [hae] with x hx
    have hmem : x ∈ U ↔ x ∈ A_star := by simpa [eq_iff_iff] using hx
    by_cases h : x ∈ A_star <;> simp [hmem, h]
  rw [hint]

/-- Per-domain quadrature scaling limit for an admissible source domain `A` at density `ζ_a`. -/
def HasQuadratureScalingLimit (d : ℕ) (lam : ℝ) (A : Set (EuclideanSpace ℝ (Fin d)))
    (ζ_a : ℝ) (A_star : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsQuadratureDomain d A ζ_a A_star ∧
    (∀ U : Set (EuclideanSpace ℝ (Fin d)), IsQuadratureDomain d A ζ_a U → U =ᵐ[volume] A_star) ∧
    WeakStarTendstoInMeasure d (arwStackMeasure (latticeNeighbors d) lam) (𝓝[>] (0 : ℝ))
      (fun ε ω ↦ rescaledMultiSourceAggregate d A ε ω) (A_star.indicator fun _ ↦ ζ_a)

/-- Existence of an aggregate density `ζ_a` such that every admissible source domain `A ⊂ ℝ^d`
admits an essentially unique quadrature domain `A_star` governing the weak-$*$ scaling limit in
probability as `ε → 0⁺`. -/
def MultipleSourceQuadratureProp (d : ℕ) (lam : ℝ) : Prop :=
  ∃ ζ_a : ℝ, IsAggregateDensity d lam ζ_a ∧
    ∀ A : Set (EuclideanSpace ℝ (Fin d)), IsAdmissibleSourceDomain d A →
      ∃ A_star : Set (EuclideanSpace ℝ (Fin d)), HasQuadratureScalingLimit d lam A ζ_a A_star

/-- Law on `(Fin d → ℤ) → Bool` of the sleeper configuration stabilized from `multiSourceInit`. -/
noncomputable def multiSourceAggregateLaw (d : ℕ) (A : Set (EuclideanSpace ℝ (Fin d)))
    (lam ε : ℝ) : Measure ((Fin d → ℤ) → Bool) :=
  (arwStackMeasure (latticeNeighbors d) lam).map
    (fun ω x ↦ decide (terminalSleepInd d (multiSourceInit d A ε) ω x = 1))

/-- Definitional expansion of `multiSourceAggregateLaw`. -/
theorem multiSourceAggregateLaw_def (d : ℕ) (A : Set (EuclideanSpace ℝ (Fin d))) (lam ε : ℝ) :
    multiSourceAggregateLaw d A lam ε =
      (arwStackMeasure (latticeNeighbors d) lam).map
        (fun ω x ↦ decide (terminalSleepInd d (multiSourceInit d A ε) ω x = 1)) := by rfl

/-- In dimension `d ≥ 1`, `multiSourceAggregateLaw d A lam ε` is a probability measure. -/
theorem isProbabilityMeasure_multiSourceAggregateLaw (d : ℕ) [NeZero d]
    (A : Set (EuclideanSpace ℝ (Fin d))) (lam ε : ℝ) :
    IsProbabilityMeasure (multiSourceAggregateLaw d A lam ε) := by
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  rw [multiSourceAggregateLaw_def]
  exact isProbabilityMeasure_map_of_measurable _
    (measurable_sleepConfigMap d (multiSourceInit d A ε))

/-- Identification of the finite-window marginal probability of `multiSourceAggregateLaw` with the
corresponding event probability on `ARWStack (Fin d → ℤ)`. -/
theorem configMarginal_multiSourceAggregateLaw_real_singleton (d : ℕ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (lam ε : ℝ) (V : Finset (Fin d → ℤ)) (η : V → Bool) :
    (configMarginal (multiSourceAggregateLaw d A lam ε) V).real {η} =
      (arwStackMeasure (latticeNeighbors d) lam).real
        {ω | (fun v : V ↦ decide (terminalSleepInd d (multiSourceInit d A ε) ω v.1 = 1)) = η} := by
  rw [configMarginal_def, multiSourceAggregateLaw_def,
    Measure.map_map (Finset.measurable_restrict V)
      (measurable_sleepConfigMap d (multiSourceInit d A ε)),
    Measure.real_def, Measure.real_def,
    Measure.map_apply ((Finset.measurable_restrict V).comp
      (measurable_sleepConfigMap d (multiSourceInit d A ε))) MeasurableSet.of_discrete]; rfl

/-- Per-domain microscopic convergence near the origin as `ε → 0⁺`. -/
def HasMultiSourceMicrostructureLimit (d : ℕ) (lam : ℝ) (A : Set (EuclideanSpace ℝ (Fin d)))
    (α : Measure ((Fin d → ℤ) → Bool)) : Prop :=
  ∀ (V : Finset (Fin d → ℤ)) (η : V → Bool),
    Tendsto (fun ε : ℝ ↦ (arwStackMeasure (latticeNeighbors d) lam).real
      {ω | (fun v : V ↦ decide (terminalSleepInd d (multiSourceInit d A ε) ω v.1 = 1)) = η})
      (𝓝[>] (0 : ℝ)) (𝓝 ((configMarginal α V).real {η}))

/-- Universal bulk microstructure property: whenever `A` is an admissible source domain whose
quadrature domain `A_star` contains `0`, the finite-window marginals of `Stab(1_{A ∩ ε ℤ^d})` on
`ε V` converge as `ε → 0⁺` to those of the universal point-source microscopic limit `α`. -/
def MultipleSourceMicrostructureProp (d : ℕ) (lam : ℝ) : Prop :=
  ∃ (ζ_a : ℝ) (α : Measure ((Fin d → ℤ) → Bool)),
    IsAggregateDensity d lam ζ_a ∧ IsPointSourceMicroscopicLimit d lam α ∧
      ∀ (A A_star : Set (EuclideanSpace ℝ (Fin d))),
        IsAdmissibleSourceDomain d A → IsQuadratureDomain d A ζ_a A_star →
        (0 : EuclideanSpace ℝ (Fin d)) ∈ A_star → HasMultiSourceMicrostructureLimit d lam A α

/-- Joint intended-domain non-vacuity witness in dimension `d = 2` (`ℤ^2` and `ℝ^2`). -/
theorem exists_d2_pointAndMultipleSources_witness :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 2))),
      0 < unitBallVolume 2 ∧ volume (originBallOfVolume 2 1) = 1 ∧
      IsAdmissibleSourceDomain 2 A ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ A ∧
      (Function.support (multiSourceInit 2 A (1 / 4))).Finite ∧
      IsQuadratureDomain 2 A 1 A ∧
      IsProbabilityMeasure (pointSourceAggregateLaw 2 1 10) ∧
      ∀ ω : ARWStack (Fin 2 → ℤ),
        visitedSet 2 0 ω = ∅ ∧ (0 : Fin 2 → ℤ) ∈ visitedSet 2 10 ω := by
  refine ⟨originBallOfVolume 2 1, unitBallVolume_pos 2, ?_, ?_, ?_, ?_, ?_,
    isProbabilityMeasure_pointSourceAggregateLaw 2 1 10,
    fun ω ↦ ⟨visitedSet_zero_particles 2 ω, zero_mem_visitedSet (by decide) ω⟩⟩
  · simpa using volume_originBallOfVolume 2 (zero_le_one' ℝ)
  · rw [originBallOfVolume_of_pos zero_lt_one]
    exact isAdmissibleSourceDomain_ball 2 0 (originBallRadius 2 1)
  · rw [originBallOfVolume_of_pos zero_lt_one]
    exact Metric.mem_ball_self (originBallRadius_pos zero_lt_one)
  · rw [originBallOfVolume_of_pos zero_lt_one]
    exact finite_support_multiSourceInit Metric.isBounded_ball (by norm_num)
  · rw [originBallOfVolume_of_pos zero_lt_one]
    exact isQuadratureDomain_self Metric.isOpen_ball Metric.isBounded_ball

end Papers.arxiv_2306_01698
