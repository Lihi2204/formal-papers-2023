module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangzhou Cai, Dominik Kwietniak, Jian Li,
   Habibeh Pourmand, "On the properties of the mean orbital pseudo-metric", arXiv:2303.11487v1,
   https://arxiv.org/abs/2303.11487v1, DOI: https://doi.org/10.1016/j.jde.2022.02.019. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.OccupationWeakConvergence
public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment

/-!
# $1$-Wasserstein Bridge for Empirical Occupation Measures

This module develops the real-valued $1$-Wasserstein metric
`Papers.arxiv_2303_11487.wassersteinOneDist` on probability measures, proves the finite
Birkhoff--von Neumann permutation-matching identity for empirical occupation measures, and
establishes weak* compatibility and uniform equivalence between the $1$-Wasserstein metric and the
Lévy--Prokhorov metric on compact metric Borel spaces under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_11487.wassersteinOneDist`,
  `Papers.arxiv_2303_11487.wassersteinOneDist_def`,
  `Papers.arxiv_2303_11487.wassersteinOneDist_nonneg`,
  `Papers.arxiv_2303_11487.wassersteinOneDist_self_of_measurable_edist`,
  `Papers.arxiv_2303_11487.wassersteinOneDist_self`,
  `Papers.arxiv_2303_11487.wassersteinOneDist_comm`,
  `Papers.arxiv_2303_11487.wassersteinEDist_one_le_diam`,
  `Papers.arxiv_2303_11487.wassersteinEDist_one_lt_top_of_boundedSpace`,
  `Papers.arxiv_2303_11487.wassersteinEDist_one_ne_top_of_boundedSpace`,
  `Papers.arxiv_2303_11487.ofReal_wassersteinOneDist_of_boundedSpace`,
  `Papers.arxiv_2303_11487.wassersteinOneDist_le_diam`,
  `Papers.arxiv_2303_11487.wassersteinOneDist_triangle_of_ne_top`,
  `Papers.arxiv_2303_11487.wassersteinOneDist_triangle`:
  real-valued $1$-Wasserstein metric and diameter finiteness on bounded spaces.
- `Papers.arxiv_2303_11487.wassersteinEDist_one_uniformProbMeasure_eq_iInf_perm`,
  `Papers.arxiv_2303_11487.occupationMeasure_eq_finiteProbMeasure`,
  `Papers.arxiv_2303_11487.wassersteinOneDist_occupationMeasure_eq_sInf_perm`,
  `Papers.arxiv_2303_11487.wassersteinOneDist_occupationMeasure_le_perm`,
  `Papers.arxiv_2303_11487.exists_perm_wassersteinOneDist_occupationMeasure_eq`:
  Birkhoff--von Neumann permutation-matching formula for $W_1$ between empirical occupation
  measures.
- `Papers.arxiv_2303_11487.tendsto_levyProkhorovDist_zero_iff_tendsto_probabilityMeasure`,
  `Papers.arxiv_2303_11487.exists_levyProkhorovDist_lt_of_wassersteinOneDist_lt`,
  `Papers.arxiv_2303_11487.tendsto_wassersteinOneDist_zero_iff_tendsto_probabilityMeasure`,
  `Papers.arxiv_2303_11487.wassersteinOneDist_eq_zero_iff`,
  `Papers.arxiv_2303_11487.continuous_wassersteinOneDist`,
  `Papers.arxiv_2303_11487.exists_wassersteinOneDist_lt_of_levyProkhorovDist_lt`:
  weak* compatibility, continuity, separation, and uniform equivalence of $W_1$ and the
  Lévy--Prokhorov metric on compact metric Borel spaces.

## Source correspondence

- `main.tex` (`arXiv:2303.11487v1`):
  - `\label{lem:En=Wasser}`, `\label{eq:En=Wasser}`:
    `Papers.arxiv_2303_11487.wassersteinEDist_one_uniformProbMeasure_eq_iInf_perm`,
    `Papers.arxiv_2303_11487.occupationMeasure_eq_finiteProbMeasure`,
    `Papers.arxiv_2303_11487.wassersteinOneDist_occupationMeasure_eq_sInf_perm`.
  - `\label{fn}`, `\label{cor:En-Wasser}`:
    `Papers.arxiv_2303_11487.tendsto_wassersteinOneDist_zero_iff_tendsto_probabilityMeasure`,
    `Papers.arxiv_2303_11487.continuous_wassersteinOneDist`,
    `Papers.arxiv_2303_11487.exists_wassersteinOneDist_lt_of_levyProkhorovDist_lt`,
    `Papers.arxiv_2303_11487.exists_levyProkhorovDist_lt_of_wassersteinOneDist_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_11487

open Filter MeasureTheory Topology
open scoped BoundedContinuousFunction ENNReal NNReal

/-! ### 1. Real-valued $1$-Wasserstein distance -/

section WassersteinOneDist

/-- The real-valued $1$-Wasserstein distance between two measures, defined as the `ENNReal.toReal`
truncation of `TauCeti.wassersteinEDist 1`. On bounded metric spaces with probability measures the
extended distance is finite (see `wassersteinEDist_one_lt_top_of_boundedSpace`), so no information
is lost in passing to `ℝ`. -/
noncomputable def wassersteinOneDist {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    (μ ν : Measure X) : ℝ :=
  (TauCeti.wassersteinEDist 1 μ ν).toReal

/-- Definitional equation for `wassersteinOneDist`. -/
theorem wassersteinOneDist_def {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    (μ ν : Measure X) :
    wassersteinOneDist μ ν = (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  rfl

/-- `wassersteinOneDist` is nonnegative. -/
theorem wassersteinOneDist_nonneg {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    (μ ν : Measure X) :
    0 ≤ wassersteinOneDist μ ν :=
  ENNReal.toReal_nonneg

/-- `wassersteinOneDist` vanishes on the diagonal when the extended distance is jointly
measurable. -/
theorem wassersteinOneDist_self_of_measurable_edist {X : Type*} [MeasurableSpace X]
    [PseudoEMetricSpace X] (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (μ : Measure X) :
    wassersteinOneDist μ μ = 0 := by
  rw [wassersteinOneDist_def, TauCeti.wassersteinEDist_self_of_measurable_edist hd,
    ENNReal.toReal_zero]

/-- `wassersteinOneDist` vanishes on the diagonal when equality is measurable. -/
@[simp, grind =]
theorem wassersteinOneDist_self {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    [MeasurableEq X] (μ : Measure X) :
    wassersteinOneDist μ μ = 0 := by
  rw [wassersteinOneDist_def, TauCeti.wassersteinEDist_self, ENNReal.toReal_zero]

/-- Symmetry of `wassersteinOneDist` on second-countable extended pseudometric spaces with
measurable open sets. -/
theorem wassersteinOneDist_comm {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] (μ ν : Measure X) :
    wassersteinOneDist μ ν = wassersteinOneDist ν μ := by
  rw [wassersteinOneDist_def, wassersteinOneDist_def,
    TauCeti.wassersteinEDist_comm measurable_edist]

/-- On a bounded second-countable pseudometric space with measurable open sets, the extended
$1$-Wasserstein distance between any two probability measures is bounded above by the diameter of
the space. -/
theorem wassersteinEDist_one_le_diam {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    [BoundedSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal (Metric.diam (Set.univ : Set X)) := by
  refine (TauCeti.wassersteinEDist_le (TauCeti.isCoupling_prod μ ν) 1).trans ?_
  have hle := eLpNorm_le_of_ae_eNorm_bound (p := 1) (μ := μ.prod ν)
    (C := ENNReal.ofReal (Metric.diam (Set.univ : Set X)))
    measurable_edist.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ by
      simpa only [eNorm_eq_self, edist_dist] using
        ENNReal.ofReal_le_ofReal
          (Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.2 inferInstance)
            (Set.mem_univ z.1) (Set.mem_univ z.2)))
  simpa only [measure_univ, ENNReal.toReal_one, inv_one, ENNReal.one_rpow, smul_eq_mul,
    mul_one] using hle

/-- On a bounded second-countable pseudometric space with measurable open sets, the extended
$1$-Wasserstein distance between any two probability measures is strictly finite. -/
theorem wassersteinEDist_one_lt_top_of_boundedSpace {X : Type*} [MeasurableSpace X]
    [PseudoMetricSpace X] [BoundedSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist 1 μ ν < ⊤ :=
  (wassersteinEDist_one_le_diam μ ν).trans_lt ENNReal.ofReal_lt_top

/-- On a bounded second-countable pseudometric space with measurable open sets, the extended
$1$-Wasserstein distance between any two probability measures is not `⊤`. -/
theorem wassersteinEDist_one_ne_top_of_boundedSpace {X : Type*} [MeasurableSpace X]
    [PseudoMetricSpace X] [BoundedSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist 1 μ ν ≠ ⊤ :=
  (wassersteinEDist_one_lt_top_of_boundedSpace μ ν).ne

/-- On a bounded second-countable pseudometric space with measurable open sets, converting
`wassersteinOneDist` back to `ℝ≥0∞` recovers `TauCeti.wassersteinEDist 1` for probability
measures. -/
theorem ofReal_wassersteinOneDist_of_boundedSpace {X : Type*} [MeasurableSpace X]
    [PseudoMetricSpace X] [BoundedSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ENNReal.ofReal (wassersteinOneDist μ ν) = TauCeti.wassersteinEDist 1 μ ν := by
  rw [wassersteinOneDist_def,
    ENNReal.ofReal_toReal (wassersteinEDist_one_ne_top_of_boundedSpace μ ν)]

/-- On a bounded second-countable pseudometric space with measurable open sets,
`wassersteinOneDist` between probability measures is at most `Metric.diam Set.univ`. -/
theorem wassersteinOneDist_le_diam {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    [BoundedSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinOneDist μ ν ≤ Metric.diam (Set.univ : Set X) := by
  rw [wassersteinOneDist_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (wassersteinEDist_one_le_diam μ ν)).trans_eq
    (ENNReal.toReal_ofReal Metric.diam_nonneg)

/-- Triangle inequality for `wassersteinOneDist` on standard Borel spaces when the two
intermediate extended distances are finite. -/
theorem wassersteinOneDist_triangle_of_ne_top {X : Type*} [MeasurableSpace X]
    [PseudoEMetricSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    [StandardBorelSpace X] {μ ν ρ : Measure X} [IsFiniteMeasure ν]
    (hμν : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤) (hνρ : TauCeti.wassersteinEDist 1 ν ρ ≠ ⊤) :
    wassersteinOneDist μ ρ ≤ wassersteinOneDist μ ν + wassersteinOneDist ν ρ := by
  rw [wassersteinOneDist_def, wassersteinOneDist_def, wassersteinOneDist_def,
    ← ENNReal.toReal_add hμν hνρ]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hμν, hνρ⟩)
    (TauCeti.wassersteinEDist_triangle measurable_edist le_rfl μ ν ρ)

/-- Triangle inequality for `wassersteinOneDist` between probability measures on a bounded
second-countable standard Borel pseudometric space (in particular, any compact metric Borel
space). -/
theorem wassersteinOneDist_triangle {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    [BoundedSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] [StandardBorelSpace X]
    (μ ν ρ : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] :
    wassersteinOneDist μ ρ ≤ wassersteinOneDist μ ν + wassersteinOneDist ν ρ :=
  wassersteinOneDist_triangle_of_ne_top
    (wassersteinEDist_one_ne_top_of_boundedSpace μ ν)
    (wassersteinEDist_one_ne_top_of_boundedSpace ν ρ)

end WassersteinOneDist

/-! ### 2. Birkhoff--von Neumann $W_1$ Empirical Matching Identity -/

section BirkhoffMatching

/-- **Finite Birkhoff--von Neumann $W_1$ empirical matching identity**: for `0 < n` and finite
tuples `x, y : Fin n → X`, the extended $1$-Wasserstein distance between the uniform probability
measures supported on `x` and `y` equals the infimum over permutations `σ : Equiv.Perm (Fin n)` of
the average displacement `(n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, edist (x i) (y (σ i))`. -/
theorem wassersteinEDist_one_uniformProbMeasure_eq_iInf_perm {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [PseudoMetricSpace X] {n : ℕ} (hn : 0 < n) (x y : Fin n → X) :
    TauCeti.wassersteinEDist 1
        (finiteProbMeasure x (fun _ ↦ (n : ℝ)⁻¹))
        (finiteProbMeasure y (fun _ ↦ (n : ℝ)⁻¹)) =
      ⨅ σ : Equiv.Perm (Fin n), (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, edist (x i) (y (σ i)) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let w : Fin n → ℝ := fun _ ↦ (n : ℝ)⁻¹
  have hw : IsWeightVec w := by
    refine ⟨fun _ ↦ by positivity, ?_⟩
    simp [w, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
  refine le_antisymm (le_iInf fun σ ↦ ?_) ?_
  · let W : Fin n → Fin n → ℝ := fun i j ↦ if σ i = j then (n : ℝ)⁻¹ else 0
    have hW : IsDiscreteCoupling w w W := by
      refine ⟨fun i j ↦ by dsimp [W]; split_ifs <;> positivity,
        fun i ↦ by simp [W, w], fun j ↦ ?_⟩
      simp only [W, w]
      rw [Finset.sum_eq_single (σ.symm j) (fun i _ hi ↦ by
        simp [show σ i ≠ j from fun h ↦ hi ((Equiv.symm_apply_eq σ).2 h.symm).symm])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp
    have hle := wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
      one_ne_zero ENNReal.one_ne_top x y hW
    simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hle
    refine hle.trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (σ i) (fun j _ hj ↦ by simp [W, hj.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [W, ENNReal.ofReal_inv_of_pos hn_pos]
  · obtain ⟨W, hW, hWeq⟩ := exists_isDiscreteCoupling_wassersteinEDist_rpow_eq
      one_ne_zero ENNReal.one_ne_top x y hw hw
    simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hWeq
    rw [hWeq]
    let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (n : ℝ) * W i j
    have hM : M ∈ doublyStochastic ℝ (Fin n) := by
      rw [mem_doublyStochastic_iff_sum]
      exact ⟨fun i j ↦ mul_nonneg hn_pos.le (hW.nonneg i j),
        fun i ↦ by simp [M, ← Finset.mul_sum, hW.sum_snd i, w, mul_inv_cancel₀ hn_pos.ne'],
        fun j ↦ by simp [M, ← Finset.mul_sum, hW.sum_fst j, w, mul_inv_cancel₀ hn_pos.ne']⟩
    obtain ⟨c, hc_nonneg, hc_sum, hc_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
    have hW_eq : ∀ i j, W i j = ∑ σ : Equiv.Perm (Fin n),
        c σ * (if σ i = j then (n : ℝ)⁻¹ else 0) := fun i j ↦ by
      have hij := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ (n : ℝ)⁻¹ * A i j) hc_eq.symm
      simp only [M, Matrix.of_apply, inv_mul_cancel_left₀ hn_pos.ne',
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, PEquiv.toMatrix_apply,
        Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Finset.mul_sum] at hij
      rw [hij]
      exact Finset.sum_congr rfl fun σ _ ↦ by split_ifs <;> ring
    have hterm : ∀ i j, ENNReal.ofReal (W i j) * edist (x i) (y j) =
        ∑ σ : Equiv.Perm (Fin n), ENNReal.ofReal (c σ) *
          ((n : ℝ≥0∞)⁻¹ * (if σ i = j then edist (x i) (y j) else 0)) := fun i j ↦ by
      rw [hW_eq i j, ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦
        mul_nonneg (hc_nonneg σ) (by split_ifs <;> positivity)), Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      split_ifs
      · rw [ENNReal.ofReal_mul (hc_nonneg σ), ENNReal.ofReal_inv_of_pos hn_pos,
          ENNReal.ofReal_natCast, mul_assoc]
      · simp
    have hdecomp :
        (∑ i : Fin n, ∑ j : Fin n, ENNReal.ofReal (W i j) * edist (x i) (y j)) =
          ∑ σ : Equiv.Perm (Fin n),
            ENNReal.ofReal (c σ) * ((n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, edist (x i) (y (σ i))) := by
      simp_rw [hterm]
      trans ∑ i : Fin n, ∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n,
          ENNReal.ofReal (c σ) * ((n : ℝ≥0∞)⁻¹ * (if σ i = j then edist (x i) (y j) else 0))
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single (σ i) (fun j _ hj ↦ by simp [hj.symm])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp
    rw [hdecomp]
    calc
      ⨅ τ : Equiv.Perm (Fin n), (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, edist (x i) (y (τ i))
          = (∑ σ : Equiv.Perm (Fin n), ENNReal.ofReal (c σ)) *
              ⨅ τ : Equiv.Perm (Fin n), (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, edist (x i) (y (τ i)) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ hc_nonneg σ), hc_sum,
              ENNReal.ofReal_one, one_mul]
      _ = ∑ σ : Equiv.Perm (Fin n), ENNReal.ofReal (c σ) *
            ⨅ τ : Equiv.Perm (Fin n), (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, edist (x i) (y (τ i)) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ σ : Equiv.Perm (Fin n),
            ENNReal.ofReal (c σ) * ((n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, edist (x i) (y (σ i))) :=
          Finset.sum_le_sum fun σ _ ↦ mul_le_mul_right (iInf_le _ σ) _

/-- For positive horizon `0 < n`, the empirical occupation measure
`MeasureTheory.occupationMeasure` coincides with the uniform `MeasureTheory.finiteProbMeasure` on
the first `n` trajectory points. -/
theorem occupationMeasure_eq_finiteProbMeasure {X : Type*} [MeasurableSpace X]
    (y : ℕ → X) {n : ℕ} (hn : 0 < n) :
    occupationMeasure y n = finiteProbMeasure (fun i : Fin n ↦ y i.1) (fun _ ↦ (n : ℝ)⁻¹) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [occupationMeasure_def, finiteProbMeasure_def, ENNReal.ofReal_inv_of_pos hn_pos,
    ENNReal.ofReal_natCast, ← Finset.smul_sum,
    Fin.sum_univ_eq_sum_range (fun t ↦ Measure.dirac (y t))]

/-- **Real-valued Birkhoff--von Neumann $W_1$ identity for empirical occupation measures**: for
`0 < n` and any two trajectories `x, y : ℕ → X`, the real $1$-Wasserstein distance between
`occupationMeasure x n` and `occupationMeasure y n` equals the infimum over permutations
`σ : Equiv.Perm (Fin n)` of `(n : ℝ)⁻¹ * ∑ k : Fin n, dist (x k.1) (y (σ k).1)`. -/
theorem wassersteinOneDist_occupationMeasure_eq_sInf_perm {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [PseudoMetricSpace X] {n : ℕ} (hn : 0 < n) (x y : ℕ → X) :
    wassersteinOneDist (occupationMeasure x n) (occupationMeasure y n) =
      sInf (Set.range fun σ : Equiv.Perm (Fin n) ↦
        (n : ℝ)⁻¹ * ∑ k : Fin n, dist (x k.1) (y (σ k).1)) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let f : Equiv.Perm (Fin n) → ℝ := fun σ ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, dist (x k.1) (y (σ k).1)
  have hf_nonneg : ∀ σ, 0 ≤ f σ := fun σ ↦
    mul_nonneg (inv_nonneg.2 hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
  have hf_ofReal : ∀ σ, (n : ℝ≥0∞)⁻¹ * ∑ k : Fin n, edist (x k.1) (y (σ k).1) =
      ENNReal.ofReal (f σ) := fun σ ↦ by
    simp_rw [edist_dist]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ dist_nonneg),
      ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_inv_of_pos hn_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hn_pos.le)]
  obtain ⟨σ₀, _, hσ₀⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have hInf_real : sInf (Set.range f) = f σ₀ := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨f σ₀, by rintro _ ⟨σ, rfl⟩; exact hσ₀ σ (Finset.mem_univ σ)⟩ ⟨σ₀, rfl⟩
    · exact le_csInf ⟨f σ₀, ⟨σ₀, rfl⟩⟩ (by rintro _ ⟨σ, rfl⟩; exact hσ₀ σ (Finset.mem_univ σ))
  have hInf_enn : (⨅ σ : Equiv.Perm (Fin n), ENNReal.ofReal (f σ)) = ENNReal.ofReal (f σ₀) :=
    le_antisymm (iInf_le _ σ₀)
      (le_iInf fun σ ↦ ENNReal.ofReal_le_ofReal (hσ₀ σ (Finset.mem_univ σ)))
  rw [wassersteinOneDist_def, occupationMeasure_eq_finiteProbMeasure x hn,
    occupationMeasure_eq_finiteProbMeasure y hn,
    wassersteinEDist_one_uniformProbMeasure_eq_iInf_perm hn]
  simp_rw [hf_ofReal]
  rw [hInf_enn, ENNReal.toReal_ofReal (hf_nonneg σ₀), hInf_real]

/-- Upper bound for `wassersteinOneDist (occupationMeasure x n) (occupationMeasure y n)` by the
average mismatch cost of any permutation `σ : Equiv.Perm (Fin n)`. -/
theorem wassersteinOneDist_occupationMeasure_le_perm {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [PseudoMetricSpace X] {n : ℕ} (hn : 0 < n) (x y : ℕ → X)
    (σ : Equiv.Perm (Fin n)) :
    wassersteinOneDist (occupationMeasure x n) (occupationMeasure y n) ≤
      (n : ℝ)⁻¹ * ∑ k : Fin n, dist (x k.1) (y (σ k).1) := by
  rw [wassersteinOneDist_occupationMeasure_eq_sInf_perm hn x y]
  refine csInf_le ⟨0, ?_⟩ ⟨σ, rfl⟩
  rintro _ ⟨τ, rfl⟩
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)

/-- Attainment of `wassersteinOneDist (occupationMeasure x n) (occupationMeasure y n)` by an
optimal permutation `σ : Equiv.Perm (Fin n)`. -/
theorem exists_perm_wassersteinOneDist_occupationMeasure_eq {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [PseudoMetricSpace X] {n : ℕ} (hn : 0 < n) (x y : ℕ → X) :
    ∃ σ : Equiv.Perm (Fin n),
      wassersteinOneDist (occupationMeasure x n) (occupationMeasure y n) =
        (n : ℝ)⁻¹ * ∑ k : Fin n, dist (x k.1) (y (σ k).1) := by
  classical
  let f : Equiv.Perm (Fin n) → ℝ := fun σ ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, dist (x k.1) (y (σ k).1)
  obtain ⟨σ₀, _, hσ₀⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨σ₀, ?_⟩
  rw [wassersteinOneDist_occupationMeasure_eq_sInf_perm hn x y]
  exact le_antisymm
    (csInf_le ⟨f σ₀, by rintro _ ⟨σ, rfl⟩; exact hσ₀ σ (Finset.mem_univ σ)⟩ ⟨σ₀, rfl⟩)
    (le_csInf ⟨f σ₀, ⟨σ₀, rfl⟩⟩ (by rintro _ ⟨σ, rfl⟩; exact hσ₀ σ (Finset.mem_univ σ)))

end BirkhoffMatching

/-! ### 3. Weak* Compatibility and Uniform Equivalence of $W_1$ and Lévy--Prokhorov -/

section WeakStarEquivalence

/-- On a separable pseudometric space with measurable open sets, convergence to `0` in the
Lévy--Prokhorov distance characterizes weak convergence in `ProbabilityMeasure X`. -/
theorem tendsto_levyProkhorovDist_zero_iff_tendsto_probabilityMeasure {X : Type*}
    [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    {ι : Type*} {L : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X} :
    Tendsto (fun i ↦ levyProkhorovDist (μs i : Measure X) (μ : Measure X)) L (𝓝 0) ↔
      Tendsto μs L (𝓝 μ) := by
  have heq : (fun i ↦ levyProkhorovDist (μs i : Measure X) (μ : Measure X)) =
      fun i ↦ dist (LevyProkhorov.probabilityMeasureHomeomorph (μs i))
        (LevyProkhorov.probabilityMeasureHomeomorph μ) := by
    ext i
    exact (LevyProkhorov.dist_probabilityMeasure_def _ _).symm
  rw [heq, ← tendsto_iff_dist_tendsto_zero,
    LevyProkhorov.probabilityMeasureHomeomorph.isInducing.tendsto_nhds_iff]
  rfl

/-- Uniform domination of the Lévy--Prokhorov distance by the real $1$-Wasserstein distance on
probability measures over a bounded second-countable pseudometric space with measurable open sets.
-/
theorem exists_levyProkhorovDist_lt_of_wassersteinOneDist_lt {X : Type*} [PseudoMetricSpace X]
    [BoundedSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ μ ν : ProbabilityMeasure X,
      wassersteinOneDist (μ : Measure X) (ν : Measure X) < δ →
        levyProkhorovDist (μ : Measure X) (ν : Measure X) < ε := by
  refine ⟨(ε / 2) ^ 2, sq_pos_of_pos (half_pos hε), fun μ ν hμν ↦ ?_⟩
  have hW : TauCeti.wassersteinEDist 1 (μ : Measure X) (ν : Measure X) <
      ENNReal.ofReal (ε / 2) * ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_mul (half_pos hε).le,
      ← ofReal_wassersteinOneDist_of_boundedSpace (μ : Measure X) (ν : Measure X),
      ENNReal.ofReal_lt_ofReal_iff (mul_pos (half_pos hε) (half_pos hε))]
    simpa only [pow_two] using hμν
  have hLP := TauCeti.levyProkhorovEDist_le_of_wassersteinEDist_lt_mul_self
    measurable_edist le_rfl hW
  rw [levyProkhorovDist]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hLP).trans_lt <| by
    simpa only [ENNReal.toReal_ofReal (half_pos hε).le] using half_lt_self hε

section CompactMetric

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- On a compact metric Borel space, convergence to `0` in `wassersteinOneDist` is equivalent to
weak convergence in `ProbabilityMeasure X`. -/
theorem tendsto_wassersteinOneDist_zero_iff_tendsto_probabilityMeasure {ι : Type*} {L : Filter ι}
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X} :
    Tendsto (fun i ↦ wassersteinOneDist (μs i : Measure X) (μ : Measure X)) L (𝓝 0) ↔
      Tendsto μs L (𝓝 μ) := by
  constructor
  · intro h
    rw [← tendsto_levyProkhorovDist_zero_iff_tendsto_probabilityMeasure]
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδ_imp⟩ := exists_levyProkhorovDist_lt_of_wassersteinOneDist_lt (X := X) hε
    filter_upwards [h.eventually (Iio_mem_nhds hδ)] with i hi
    rw [Real.dist_eq, sub_zero, levyProkhorovDist, abs_of_nonneg ENNReal.toReal_nonneg]
    exact hδ_imp (μs i) μ hi
  · intro h
    rcases isEmpty_or_nonempty X with hEmpty | hNonempty
    · exfalso
      have h0 : (μ : Measure X) Set.univ = 0 := by
        rw [Set.univ_eq_empty_iff.2 hEmpty, measure_empty]
      exact one_ne_zero (measure_univ.symm.trans h0)
    · obtain ⟨x₀⟩ := hNonempty
      let f : X →ᵇ ℝ :=
        BoundedContinuousFunction.mkOfCompact ⟨fun y ↦ dist x₀ y, by fun_prop⟩
      have h_int : Tendsto (fun i ↦ ∫ y, dist x₀ y ∂(μs i : Measure X)) L
          (𝓝 (∫ y, dist x₀ y ∂(μ : Measure X))) :=
        ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h f
      have h_lint : ∀ ν : ProbabilityMeasure X,
          ∫⁻ y, edist x₀ y ^ (1 : ℝ≥0∞).toReal ∂(ν : Measure X) =
            ENNReal.ofReal (∫ y, dist x₀ y ∂(ν : Measure X)) := fun ν ↦ by
        simp only [ENNReal.toReal_one, ENNReal.rpow_one, edist_dist]
        exact (ofReal_integral_eq_lintegral_ofReal (f.integrable (ν : Measure X))
          (Filter.Eventually.of_forall fun _ ↦ dist_nonneg)).symm
      have hμ_fin : ∫⁻ y, edist x₀ y ^ (1 : ℝ≥0∞).toReal ∂(μ : Measure X) ≠ ⊤ := by
        rw [h_lint μ]
        exact ENNReal.ofReal_ne_top
      have h_lim : Tendsto
          (fun i ↦ ∫⁻ y, edist x₀ y ^ (1 : ℝ≥0∞).toReal ∂(μs i : Measure X)) L
          (𝓝 (∫⁻ y, edist x₀ y ^ (1 : ℝ≥0∞).toReal ∂(μ : Measure X))) := by
        simp_rw [h_lint]
        exact (ENNReal.continuous_ofReal.tendsto _).comp h_int
      have hE :=
        TauCeti.tendsto_wassersteinEDist_of_tendsto_probabilityMeasure_of_tendsto_lintegral
          one_ne_zero ENNReal.one_ne_top h x₀ hμ_fin h_lim
      have htoReal : Tendsto ENNReal.toReal (𝓝 (0 : ℝ≥0∞)) (𝓝 (0 : ℝ)) := by
        simpa only [ENNReal.toReal_zero] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto
      exact htoReal.comp hE

/-- On a compact metric Borel space, two probability measures have zero $1$-Wasserstein distance
if and only if they are equal. -/
theorem wassersteinOneDist_eq_zero_iff (μ ν : ProbabilityMeasure X) :
    wassersteinOneDist (μ : Measure X) (ν : Measure X) = 0 ↔ μ = ν := by
  constructor
  · intro h
    have hLP0 : levyProkhorovDist (μ : Measure X) (ν : Measure X) = 0 := by
      refine le_antisymm ?_ ENNReal.toReal_nonneg
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      obtain ⟨δ, hδ, hδ_imp⟩ := exists_levyProkhorovDist_lt_of_wassersteinOneDist_lt (X := X) hε
      exact (hδ_imp μ ν (h.trans_lt hδ)).le
    have hdist : dist (LevyProkhorov.ofMeasure μ) (LevyProkhorov.ofMeasure ν) = 0 := by
      rw [LevyProkhorov.dist_probabilityMeasure_def]
      exact hLP0
    exact congrArg LevyProkhorov.toMeasure (eq_of_dist_eq_zero hdist)
  · rintro rfl
    exact wassersteinOneDist_self _

/-- Joint continuity of `wassersteinOneDist` on `ProbabilityMeasure X × ProbabilityMeasure X` for
a compact metric Borel space `X`. -/
theorem continuous_wassersteinOneDist :
    Continuous (fun p : ProbabilityMeasure X × ProbabilityMeasure X ↦
      wassersteinOneDist (p.1 : Measure X) (p.2 : Measure X)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨μ, ν⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h1 : Tendsto (fun q : ProbabilityMeasure X × ProbabilityMeasure X ↦
      wassersteinOneDist (q.1 : Measure X) (μ : Measure X)) (𝓝 (μ, ν)) (𝓝 0) :=
    tendsto_wassersteinOneDist_zero_iff_tendsto_probabilityMeasure.2 continuous_fst.continuousAt
  have h2 : Tendsto (fun q : ProbabilityMeasure X × ProbabilityMeasure X ↦
      wassersteinOneDist (q.2 : Measure X) (ν : Measure X)) (𝓝 (μ, ν)) (𝓝 0) :=
    tendsto_wassersteinOneDist_zero_iff_tendsto_probabilityMeasure.2 continuous_snd.continuousAt
  filter_upwards [h1.eventually (Iio_mem_nhds (half_pos hε)),
    h2.eventually (Iio_mem_nhds (half_pos hε))] with q hq1 hq2
  have hup : wassersteinOneDist (q.1 : Measure X) (q.2 : Measure X) -
      wassersteinOneDist (μ : Measure X) (ν : Measure X) ≤
      wassersteinOneDist (q.1 : Measure X) (μ : Measure X) +
        wassersteinOneDist (q.2 : Measure X) (ν : Measure X) := by
    have ht1 := wassersteinOneDist_triangle (q.1 : Measure X) (μ : Measure X) (q.2 : Measure X)
    have ht2 := wassersteinOneDist_triangle (μ : Measure X) (ν : Measure X) (q.2 : Measure X)
    rw [wassersteinOneDist_comm (ν : Measure X) (q.2 : Measure X)] at ht2
    linarith
  have hlo : wassersteinOneDist (μ : Measure X) (ν : Measure X) -
      wassersteinOneDist (q.1 : Measure X) (q.2 : Measure X) ≤
      wassersteinOneDist (q.1 : Measure X) (μ : Measure X) +
        wassersteinOneDist (q.2 : Measure X) (ν : Measure X) := by
    have ht1 := wassersteinOneDist_triangle (μ : Measure X) (q.1 : Measure X) (ν : Measure X)
    have ht2 := wassersteinOneDist_triangle (q.1 : Measure X) (q.2 : Measure X) (ν : Measure X)
    rw [wassersteinOneDist_comm (μ : Measure X) (q.1 : Measure X)] at ht1
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Uniform domination of the real $1$-Wasserstein distance by the Lévy--Prokhorov distance on
probability measures over a compact metric Borel space. -/
theorem exists_wassersteinOneDist_lt_of_levyProkhorovDist_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ μ ν : ProbabilityMeasure X,
      levyProkhorovDist (μ : Measure X) (ν : Measure X) < δ →
        wassersteinOneDist (μ : Measure X) (ν : Measure X) < ε := by
  let _ : CompactSpace (LevyProkhorov (ProbabilityMeasure X)) :=
    LevyProkhorov.probabilityMeasureHomeomorph.compactSpace
  let g : LevyProkhorov (ProbabilityMeasure X) × LevyProkhorov (ProbabilityMeasure X) → ℝ :=
    fun p ↦ wassersteinOneDist (p.1.toMeasure : Measure X) (p.2.toMeasure : Measure X)
  have hg_cont : Continuous g :=
    continuous_wassersteinOneDist.comp
      (LevyProkhorov.continuous_toMeasure_probabilityMeasure.prodMap
        LevyProkhorov.continuous_toMeasure_probabilityMeasure)
  obtain ⟨δ, hδ, huc⟩ :=
    Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous hg_cont) ε hε
  refine ⟨δ, hδ, fun μ ν hLP ↦ ?_⟩
  have hdist : dist (LevyProkhorov.ofMeasure μ, LevyProkhorov.ofMeasure ν)
      (LevyProkhorov.ofMeasure ν, LevyProkhorov.ofMeasure ν) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg,
      LevyProkhorov.dist_probabilityMeasure_def]
    exact hLP
  have hval := huc hdist
  simpa only [g, Real.dist_eq, wassersteinOneDist_self, sub_zero,
    abs_of_nonneg (wassersteinOneDist_nonneg _ _)] using hval

end CompactMetric

end WeakStarEquivalence

end Papers.arxiv_2303_11487

end
