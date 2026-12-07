module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "HWI
   inequalities in discrete spaces via couplings", arXiv:2312.01368,
   https://arxiv.org/abs/2312.01368, DOI: https://doi.org/10.1214/24-ecp595. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Discrete Torus Measure, Fisher Information, and Modified Transport Cost

This module formalizes the basic objects on the discrete torus `ℤ / Nℤ` (`ZMod N`, `[NeZero N]`)
from Section 4.1 of Courtade–Fathi (`arXiv:2312.01368`, lines 244–254): the uniform probability
measure `μ`, relative entropy `H(ν | μ)`, discrete Fisher information `I(ν | μ)`, the cycle graph
distance `d`, and the modified Wasserstein transport cost `W_c(ν, μ)^2` together with its two-sided
comparison bounds against `W_1` and `W_2^2`.

## Main declarations

* `Papers.arxiv_2312_01368.torusUniformMeasure`,
  `Papers.arxiv_2312_01368.isProbabilityMeasure_torusUniformMeasure`,
  `Papers.arxiv_2312_01368.torusUniformMeasure_apply_singleton`,
  `Papers.arxiv_2312_01368.torusUniformMeasure_real_singleton`,
  `Papers.arxiv_2312_01368.toReal_klDiv_torusUniformMeasure`: uniform probability measure on
  `ZMod N` and explicit finite-sum formula for `H(ν | μ)`.
* `Papers.arxiv_2312_01368.torusFisherInfo`,
  `Papers.arxiv_2312_01368.torusFisherInfo_nonneg`,
  `Papers.arxiv_2312_01368.torusFisherInfo_eq_zero_iff`: discrete Fisher information `I(ν | μ)`
  for simple random walk on `ZMod N`, its nonnegativity, and characterization of zeros.
* `Papers.arxiv_2312_01368.torusDist`,
  `Papers.arxiv_2312_01368.torusRealDist`,
  `Papers.arxiv_2312_01368.torusDist_comm`,
  `Papers.arxiv_2312_01368.torusDist_eq_zero_iff`,
  `Papers.arxiv_2312_01368.torusDist_le_half`,
  `Papers.arxiv_2312_01368.torusDist_le`,
  `Papers.arxiv_2312_01368.torusDist_triangle`,
  `Papers.arxiv_2312_01368.torusDist_eq_one_iff_cycleGraph_adj`,
  `Papers.arxiv_2312_01368.instMetricSpaceZModTorus`: cycle graph metric on `ZMod N`, its
  identification with `SimpleGraph.cycleGraph N` adjacency, and scoped `MetricSpace (ZMod N)`.
* `Papers.arxiv_2312_01368.torusTransportCostSq`,
  `Papers.arxiv_2312_01368.torusWc`,
  `Papers.arxiv_2312_01368.torusTransportCostSq_nonneg`,
  `Papers.arxiv_2312_01368.torusTransportCostSq_le_integral_of_isCoupling`,
  `Papers.arxiv_2312_01368.wassersteinEDist_one_le_torusTransportCostSq`,
  `Papers.arxiv_2312_01368.wassersteinEDist_two_sq_le_torusTransportCostSq`,
  `Papers.arxiv_2312_01368.torusTransportCostSq_le_two_mul_wassersteinEDist_two_sq`,
  `Papers.arxiv_2312_01368.torusTransportCostSq_le_add_one_mul_wassersteinEDist_one`,
  `Papers.arxiv_2312_01368.torusTransportCostSq_eq_zero_iff`: modified transport cost `W_c^2`
  and the comparison chain `max(W_1, W_2^2) ≤ W_c^2 ≤ min(2 W_2^2, (N + 1) W_1)`.

## Source correspondence

* `main.tex` (Section 4.1, lines 244–254):
  - Lines 244–245 (uniform measure `μ` and `H(ν | μ)`):
    `Papers.arxiv_2312_01368.torusUniformMeasure`,
    `Papers.arxiv_2312_01368.toReal_klDiv_torusUniformMeasure`.
  - Lines 246–248 (discrete Fisher information `I(ν | μ)`):
    `Papers.arxiv_2312_01368.torusFisherInfo`,
    `Papers.arxiv_2312_01368.torusFisherInfo_nonneg`,
    `Papers.arxiv_2312_01368.torusFisherInfo_eq_zero_iff`.
  - Lines 250–252 (cycle graph distance `d` and modified transport cost `W_c(ν, μ)^2`):
    `Papers.arxiv_2312_01368.torusDist`,
    `Papers.arxiv_2312_01368.torusRealDist`,
    `Papers.arxiv_2312_01368.torusDist_eq_one_iff_cycleGraph_adj`,
    `Papers.arxiv_2312_01368.instMetricSpaceZModTorus`,
    `Papers.arxiv_2312_01368.torusTransportCostSq`,
    `Papers.arxiv_2312_01368.torusWc`.
  - Line 253 (`max(W_1, W_2^2) ≤ W_c^2 ≤ min(2 W_2^2, (N + 1) W_1)`):
    `Papers.arxiv_2312_01368.wassersteinEDist_one_le_torusTransportCostSq`,
    `Papers.arxiv_2312_01368.wassersteinEDist_two_sq_le_torusTransportCostSq`,
    `Papers.arxiv_2312_01368.torusTransportCostSq_le_two_mul_wassersteinEDist_two_sq`,
    `Papers.arxiv_2312_01368.torusTransportCostSq_le_add_one_mul_wassersteinEDist_one`.
-/

public section

namespace Papers.arxiv_2312_01368

open MeasureTheory Set
open scoped ENNReal NNReal

section UniformAndEntropy

/-- The uniform probability measure `μ` on the discrete torus `ZMod N` (`[NeZero N]`), assigning
mass `1 / N` to every point. -/
@[expose] noncomputable def torusUniformMeasure (N : ℕ) : Measure (ZMod N) :=
  Measure.count.withDensity fun _ ↦ ENNReal.ofReal ((N : ℝ)⁻¹)

/-- The mass assigned to each singleton `{x}` by `torusUniformMeasure N`. -/
@[simp]
theorem torusUniformMeasure_apply_singleton (N : ℕ) (x : ZMod N) :
    torusUniformMeasure N {x} = ENNReal.ofReal ((N : ℝ)⁻¹) := by
  rw [torusUniformMeasure, withDensity_apply, lintegral_singleton _ x,
    Measure.count_singleton', mul_one]
  all_goals exact MeasurableSpace.measurableSet_top

/-- The real-valued mass assigned to each singleton `{x}` by `torusUniformMeasure N`. -/
@[simp]
theorem torusUniformMeasure_real_singleton (N : ℕ) (x : ZMod N) :
    (torusUniformMeasure N).real {x} = (N : ℝ)⁻¹ := by
  rw [Measure.real, torusUniformMeasure_apply_singleton,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg N))]

/-- `torusUniformMeasure N` is a probability measure on `ZMod N` when `[NeZero N]`. -/
instance instIsProbabilityMeasureTorusUniformMeasure (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (torusUniformMeasure N) where
  measure_univ := by
    have hsum : (∑ _x : ZMod N, ENNReal.ofReal ((N : ℝ)⁻¹)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)), ENNReal.ofReal_one]
    rw [← Finset.coe_univ, ← sum_measure_singleton (s := Finset.univ)]
    simpa only [torusUniformMeasure_apply_singleton] using hsum

/-- Explicit statement that `torusUniformMeasure N` is a probability measure. -/
theorem isProbabilityMeasure_torusUniformMeasure (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (torusUniformMeasure N) :=
  inferInstance

/-- The finite-sum formula `H(ν | μ) = ∑_{x ∈ ℤ/Nℤ} ν(x)(log ν(x) + log N)` for the Kullback–Leibler
divergence of a probability measure `ν` relative to the uniform measure `μ` on `ZMod N`. -/
theorem toReal_klDiv_torusUniformMeasure (N : ℕ) [NeZero N] (ν : Measure (ZMod N))
    [IsProbabilityMeasure ν] :
    (InformationTheory.klDiv ν (torusUniformMeasure N)).toReal =
      ∑ x : ZMod N, ν.real {x} * (Real.log (ν.real {x}) + Real.log N) := by
  have hμ_pos : ∀ x : ZMod N, torusUniformMeasure N {x} ≠ 0 := by
    intro x
    rw [torusUniformMeasure_apply_singleton]
    exact (ENNReal.ofReal_pos.mpr
      (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N)))).ne'
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hμ_pos]
  have h_term : ∀ x : ZMod N,
      ν.real {x} * Real.log (ν.real {x} / (torusUniformMeasure N).real {x}) =
        ν.real {x} * (Real.log (ν.real {x}) + Real.log N) := by
    intro x
    rw [torusUniformMeasure_real_singleton, div_inv_eq_mul]
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := ν) (s := {x})) with hx0 | hxpos
    · simp [← hx0]
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
      rw [Real.log_mul hxpos.ne' hNpos.ne']
  simp_rw [h_term]
  have huniv_μ : (torusUniformMeasure N).real univ = 1 := probReal_univ
  have huniv_ν : ν.real univ = 1 := probReal_univ
  rw [huniv_μ, huniv_ν, add_sub_cancel_right]
  refine ENNReal.toReal_ofReal ?_
  have hnonneg_kl :
      0 ≤ ∑ x : ZMod N, ν.real {x} * Real.log (ν.real {x} / (torusUniformMeasure N).real {x}) := by
    have h1 : ∀ x : ZMod N,
        0 ≤ (torusUniformMeasure N).real {x} *
          InformationTheory.klFun (ν.real {x} / (torusUniformMeasure N).real {x}) := by
      intro x
      exact mul_nonneg measureReal_nonneg
        (InformationTheory.klFun_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg))
    have h2 : ∀ x : ZMod N,
        (torusUniformMeasure N).real {x} *
            InformationTheory.klFun (ν.real {x} / (torusUniformMeasure N).real {x}) =
          ν.real {x} * Real.log (ν.real {x} / (torusUniformMeasure N).real {x}) +
            (torusUniformMeasure N).real {x} - ν.real {x} := by
      intro x
      rw [torusUniformMeasure_real_singleton, InformationTheory.klFun]
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      field_simp [hNne]
    have hsum := Finset.sum_nonneg (s := Finset.univ) fun x _ ↦ h1 x
    simp_rw [h2, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
    have hsum_ν : ∑ x : ZMod N, ν.real {x} = 1 := by
      simp only [Measure.real, ← ENNReal.toReal_sum (fun x _ ↦ measure_ne_top ν {x}),
        sum_measure_singleton, Finset.coe_univ, measure_univ, ENNReal.toReal_one]
    have hsum_μ : ∑ x : ZMod N, (torusUniformMeasure N).real {x} = 1 := by
      simp only [Measure.real,
        ← ENNReal.toReal_sum (fun x _ ↦ measure_ne_top (torusUniformMeasure N) {x}),
        sum_measure_singleton, Finset.coe_univ, measure_univ, ENNReal.toReal_one]
    linarith
  simpa only [h_term] using hnonneg_kl

end UniformAndEntropy

section FisherInformation

/-- The discrete Fisher information `I(ν | μ)` of a measure `ν` along the simple random walk on
`ZMod N` (`[NeZero N]`). -/
@[expose] noncomputable def torusFisherInfo (N : ℕ) [NeZero N] (ν : Measure (ZMod N)) : ℝ :=
  ∑ x : ZMod N,
    (Real.log (ν.real {x + 1}) - Real.log (ν.real {x})) * (ν.real {x + 1} - ν.real {x})

/-- Definitional unfolding lemma for `torusFisherInfo`. -/
theorem torusFisherInfo_def (N : ℕ) [NeZero N] (ν : Measure (ZMod N)) :
    torusFisherInfo N ν =
      ∑ x : ZMod N,
        (Real.log (ν.real {x + 1}) - Real.log (ν.real {x})) * (ν.real {x + 1} - ν.real {x}) :=
  rfl

private theorem log_sub_mul_sub_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (Real.log a - Real.log b) * (a - b) := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (Real.log_le_log ha hlt.le)) (sub_nonpos.mpr hlt.le)
  · simp
  · exact mul_nonneg
      (sub_nonneg.mpr (Real.log_le_log hb hgt.le)) (sub_nonneg.mpr hgt.le)

/-- Nonnegativity of the discrete Fisher information on `ZMod N` for strictly positive measures. -/
theorem torusFisherInfo_nonneg (N : ℕ) [NeZero N] (ν : Measure (ZMod N))
    (hν : ∀ x : ZMod N, 0 < ν.real {x}) : 0 ≤ torusFisherInfo N ν := by
  rw [torusFisherInfo_def]
  exact Finset.sum_nonneg fun x _ ↦ log_sub_mul_sub_nonneg (hν (x + 1)) (hν x)

/-- For a strictly positive probability measure `ν` on `ZMod N` (`[NeZero N]`), the discrete Fisher
information `I(ν | μ)` vanishes if and only if `ν` is the uniform measure `μ`. -/
theorem torusFisherInfo_eq_zero_iff (N : ℕ) [NeZero N] (ν : Measure (ZMod N))
    [IsProbabilityMeasure ν] (hν : ∀ x : ZMod N, 0 < ν.real {x}) :
    torusFisherInfo N ν = 0 ↔ ν = torusUniformMeasure N := by
  refine ⟨fun hI ↦ ?_, fun hEq ↦ ?_⟩
  · rw [torusFisherInfo_def, Finset.sum_eq_zero_iff_of_nonneg
      (fun x _ ↦ log_sub_mul_sub_nonneg (hν (x + 1)) (hν x))] at hI
    have hstep : ∀ x : ZMod N, ν.real {x + 1} = ν.real {x} := by
      intro x
      have hx := hI x (Finset.mem_univ x)
      rcases mul_eq_zero.mp hx with hlog | hval
      · exact Real.log_injOn_pos (hν (x + 1)) (hν x) (sub_eq_zero.mp hlog)
      · exact sub_eq_zero.mp hval
    have hnat : ∀ k : ℕ, ν.real {(k : ZMod N)} = ν.real {0} := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, hstep (k : ZMod N), ih]
    have hconst : ∀ x : ZMod N, ν.real {x} = ν.real {0} := by
      intro x
      simpa only [ZMod.natCast_zmod_val] using hnat x.val
    have hsum1 : ∑ x : ZMod N, ν.real {x} = 1 := by
      simp only [Measure.real, ← ENNReal.toReal_sum (fun x _ ↦ measure_ne_top ν {x}),
        sum_measure_singleton, Finset.coe_univ, measure_univ, ENNReal.toReal_one]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum1
    have h0 : ν.real {0} = (N : ℝ)⁻¹ :=
      eq_inv_of_mul_eq_one_right (mul_comm (N : ℝ) (ν.real {0}) ▸ hsum1)
    refine Measure.ext_iff_singleton.mpr fun x ↦ ?_
    have hreal : ν.real {x} = (torusUniformMeasure N).real {x} := by
      rw [hconst x, h0, torusUniformMeasure_real_singleton]
    have h1 : ENNReal.ofReal (ν.real {x}) =
        ENNReal.ofReal ((torusUniformMeasure N).real {x}) :=
      congrArg ENNReal.ofReal hreal
    simp only [Measure.real] at h1
    rwa [ENNReal.ofReal_toReal (measure_ne_top ν {x}),
      ENNReal.ofReal_toReal (measure_ne_top (torusUniformMeasure N) {x})] at h1
  · subst hEq
    rw [torusFisherInfo_def]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp

/-- Extended-nonnegative discrete Fisher information `I(ν | μ)` along the simple random walk on
`ZMod N` (`[NeZero N]`), equal to `ENNReal.ofReal (torusFisherInfo N ν)` when `ν` has full
support and `⊤` otherwise. -/
@[expose] noncomputable def torusFisherInfoENNReal (N : ℕ) [NeZero N]
    (ν : Measure (ZMod N)) : ℝ≥0∞ := by
  classical
  exact if ∀ x : ZMod N, 0 < ν.real {x} then ENNReal.ofReal (torusFisherInfo N ν) else ⊤

/-- Definitional unfolding lemma for `torusFisherInfoENNReal`. -/
theorem torusFisherInfoENNReal_def (N : ℕ) [NeZero N] (ν : Measure (ZMod N)) :
    torusFisherInfoENNReal N ν =
      by
        classical
        exact if ∀ x : ZMod N, 0 < ν.real {x} then
          ENNReal.ofReal (torusFisherInfo N ν)
        else ⊤ := rfl

/-- On strictly positive measures, `torusFisherInfoENNReal` equals
`ENNReal.ofReal (torusFisherInfo N ν)`. -/
theorem torusFisherInfoENNReal_of_pos (N : ℕ) [NeZero N] (ν : Measure (ZMod N))
    (hν : ∀ x : ZMod N, 0 < ν.real {x}) :
    torusFisherInfoENNReal N ν = ENNReal.ofReal (torusFisherInfo N ν) := by
  classical
  rw [torusFisherInfoENNReal_def]
  simp [hν]

/-- `torusFisherInfoENNReal N ν = ⊤` if and only if `ν` does not have full support. -/
theorem torusFisherInfoENNReal_eq_top_iff (N : ℕ) [NeZero N] (ν : Measure (ZMod N)) :
    torusFisherInfoENNReal N ν = ⊤ ↔ ∃ x : ZMod N, ¬ 0 < ν.real {x} := by
  classical
  rw [torusFisherInfoENNReal_def]
  by_cases h : ∀ x : ZMod N, 0 < ν.real {x}
  · simp [h]
  · simp only [h, ↓reduceIte, true_iff]
    exact not_forall.mp h

/-- The uniform measure on `ZMod N` has zero extended-nonnegative discrete Fisher information. -/
@[simp]
theorem torusFisherInfoENNReal_uniform (N : ℕ) [NeZero N] :
    torusFisherInfoENNReal N (torusUniformMeasure N) = 0 := by
  have hpos : ∀ x : ZMod N, 0 < (torusUniformMeasure N).real {x} := fun x ↦ by
    rw [torusUniformMeasure_real_singleton]
    exact inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  rw [torusFisherInfoENNReal_of_pos N _ hpos, (torusFisherInfo_eq_zero_iff N _ hpos).mpr rfl,
    ENNReal.ofReal_zero]

end FisherInformation

section CycleGraphMetric

/-- The cycle graph distance `d(x, y) = min((x - y).val, N - (x - y).val)` on `ZMod N`. -/
@[expose] def torusDist (N : ℕ) (x y : ZMod N) : ℕ :=
  min (x - y).val (N - (x - y).val)

/-- Real-valued cycle graph distance on `ZMod N`. -/
@[expose] def torusRealDist (N : ℕ) (x y : ZMod N) : ℝ :=
  (torusDist N x y : ℝ)

/-- Definitional unfolding lemma for `torusRealDist`. -/
theorem torusRealDist_def (N : ℕ) (x y : ZMod N) :
    torusRealDist N x y = (torusDist N x y : ℝ) :=
  rfl

/-- Distance from a vertex to itself is zero. -/
@[simp]
theorem torusDist_self (N : ℕ) (x : ZMod N) : torusDist N x x = 0 := by
  simp [torusDist]

/-- Symmetry of the cycle graph distance on `ZMod N`. -/
theorem torusDist_comm (N : ℕ) (x y : ZMod N) : torusDist N x y = torusDist N y x := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [torusDist]
  · have : NeZero N := ⟨hN⟩
    have hyx : y - x = -(x - y) := (neg_sub x y).symm
    simp only [torusDist, hyx]
    rcases eq_or_ne (x - y) 0 with h0 | hne
    · simp [h0]
    · have : NeZero (x - y) := ⟨hne⟩
      have hneg : (-(x - y)).val = N - (x - y).val := ZMod.val_neg_of_ne_zero (x - y)
      have hlt : (x - y).val < N := ZMod.val_lt (x - y)
      rw [hneg]
      omega

/-- Identity of indiscernibles for `torusDist` when `[NeZero N]`. -/
@[simp]
theorem torusDist_eq_zero_iff (N : ℕ) [NeZero N] (x y : ZMod N) :
    torusDist N x y = 0 ↔ x = y := by
  have hlt : (x - y).val < N := ZMod.val_lt (x - y)
  simp only [torusDist, Nat.min_eq_zero_iff]
  constructor
  · rintro (h1 | h2)
    · exact sub_eq_zero.mp ((ZMod.val_eq_zero (x - y)).mp h1)
    · omega
  · rintro rfl
    simp

/-- Upper bound `d(x, y) ≤ N / 2` on the `N`-cycle. -/
theorem torusDist_le_half (N : ℕ) (x y : ZMod N) : torusDist N x y ≤ N / 2 := by
  simp only [torusDist]
  omega

/-- Upper bound `d(x, y) ≤ N` on the `N`-cycle. -/
theorem torusDist_le (N : ℕ) (x y : ZMod N) : torusDist N x y ≤ N := by
  simp only [torusDist]
  omega

/-- Triangle inequality for the cycle graph distance on `ZMod N`. -/
theorem torusDist_triangle (N : ℕ) (x y z : ZMod N) :
    torusDist N x z ≤ torusDist N x y + torusDist N y z := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [torusDist]
  · have : NeZero N := ⟨hN⟩
    have hxz : x - z = (x - y) + (y - z) := by ring
    have hu : (x - y).val < N := ZMod.val_lt (x - y)
    have hv : (y - z).val < N := ZMod.val_lt (y - z)
    simp only [torusDist, hxz, ZMod.val_add]
    generalize (x - y).val = a at hu ⊢
    generalize (y - z).val = b at hv ⊢
    by_cases hab : a + b < N
    · rw [Nat.mod_eq_of_lt hab]
      omega
    · have hab2 : a + b - N < N := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hab2]
      omega

/-- For `3 ≤ N`, `torusDist N x y = 1` holds if and only if the canonical representatives of `x`
and `y` in `Fin N` are adjacent in `SimpleGraph.cycleGraph N`. -/
theorem torusDist_eq_one_iff_cycleGraph_adj (N : ℕ) [NeZero N] (hN : 3 ≤ N) (x y : ZMod N) :
    torusDist N x y = 1 ↔
      (SimpleGraph.cycleGraph N).Adj ((ZMod.finEquiv N).symm x) ((ZMod.finEquiv N).symm y) := by
  rw [SimpleGraph.cycleGraph_adj']
  have hsub1 :
      (((ZMod.finEquiv N).symm x - (ZMod.finEquiv N).symm y : Fin N) : ℕ) = (x - y).val := by
    rw [← map_sub (ZMod.finEquiv N).symm x y, ZMod.finEquiv_symm_apply_val]
  have hsub2 :
      (((ZMod.finEquiv N).symm y - (ZMod.finEquiv N).symm x : Fin N) : ℕ) = (y - x).val := by
    rw [← map_sub (ZMod.finEquiv N).symm y x, ZMod.finEquiv_symm_apply_val]
  rw [hsub1, hsub2]
  have hlt : (x - y).val < N := ZMod.val_lt (x - y)
  have hyx : (y - x).val = (-(x - y)).val := by rw [neg_sub]
  simp only [torusDist, hyx]
  rcases eq_or_ne (x - y) 0 with h0 | hne
  · simp [h0]
  · have : NeZero (x - y) := ⟨hne⟩
    rw [ZMod.val_neg_of_ne_zero (x - y)]
    omega

/-- Scoped metric space structure on `ZMod N` (`[NeZero N]`) induced by the cycle graph distance
`torusDist N`. -/
scoped instance instMetricSpaceZModTorus (N : ℕ) [NeZero N] : MetricSpace (ZMod N) where
  dist x y := (torusDist N x y : ℝ)
  dist_self x := by simp
  dist_comm x y := by exact_mod_cast torusDist_comm N x y
  dist_triangle x y z := by exact_mod_cast torusDist_triangle N x y z
  eq_of_dist_eq_zero {x y} h := by
    exact (torusDist_eq_zero_iff N x y).mp (Nat.cast_eq_zero.mp h)

/-- `dist x y` under `instMetricSpaceZModTorus` agrees with `(torusDist N x y : ℝ)`. -/
@[simp]
theorem torusDist_zmod_eq (N : ℕ) [NeZero N] (x y : ZMod N) :
    dist x y = (torusDist N x y : ℝ) :=
  rfl

/-- `edist x y` under `instMetricSpaceZModTorus` agrees with `ENNReal.ofReal (torusDist N x y : ℝ)`.
-/
@[simp]
theorem torusEdist_zmod_eq (N : ℕ) [NeZero N] (x y : ZMod N) :
    edist x y = ENNReal.ofReal (torusDist N x y : ℝ) := by
  rw [edist_dist, torusDist_zmod_eq]

end CycleGraphMetric

section ModifiedTransportCost

/-- The squared modified Wasserstein transport cost `W_c(ν, μ)^2 = inf_π ∫ (d(x, y) + d(x, y)^2) dπ`
over couplings `π` of `ν` and `μ` on `ZMod N`. -/
@[expose] noncomputable def torusTransportCostSq (N : ℕ) (ν μ : Measure (ZMod N)) : ℝ :=
  ⨅ π : {π : Measure (ZMod N × ZMod N) // TauCeti.IsCoupling π ν μ},
    ∫ z : ZMod N × ZMod N, ((torusDist N z.1 z.2 : ℝ) + (torusDist N z.1 z.2 : ℝ) ^ 2) ∂π.1

/-- The modified Wasserstein transport distance `W_c(ν, μ) = √(W_c(ν, μ)^2)` on `ZMod N`. -/
@[expose] noncomputable def torusWc (N : ℕ) (ν μ : Measure (ZMod N)) : ℝ :=
  Real.sqrt (torusTransportCostSq N ν μ)

/-- Definitional unfolding lemma for `torusTransportCostSq`. -/
theorem torusTransportCostSq_def (N : ℕ) (ν μ : Measure (ZMod N)) :
    torusTransportCostSq N ν μ =
      ⨅ π : {π : Measure (ZMod N × ZMod N) // TauCeti.IsCoupling π ν μ},
        ∫ z : ZMod N × ZMod N, ((torusDist N z.1 z.2 : ℝ) + (torusDist N z.1 z.2 : ℝ) ^ 2) ∂π.1 :=
  rfl

/-- Definitional unfolding lemma for `torusWc`. -/
theorem torusWc_def (N : ℕ) (ν μ : Measure (ZMod N)) :
    torusWc N ν μ = Real.sqrt (torusTransportCostSq N ν μ) :=
  rfl

private theorem torusCost_integrand_nonneg (N : ℕ) (z : ZMod N × ZMod N) :
    0 ≤ (torusDist N z.1 z.2 : ℝ) + (torusDist N z.1 z.2 : ℝ) ^ 2 :=
  add_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- `W_c(ν, μ)^2` is always nonnegative. -/
theorem torusTransportCostSq_nonneg (N : ℕ) (ν μ : Measure (ZMod N)) :
    0 ≤ torusTransportCostSq N ν μ := by
  rw [torusTransportCostSq_def]
  refine Real.iInf_nonneg fun π ↦ ?_
  exact integral_nonneg (torusCost_integrand_nonneg N)

/-- `W_c(ν, μ)` is always nonnegative. -/
theorem torusWc_nonneg (N : ℕ) (ν μ : Measure (ZMod N)) :
    0 ≤ torusWc N ν μ :=
  Real.sqrt_nonneg _

/-- `W_c(ν, μ)^2` recovers `torusTransportCostSq N ν μ`. -/
theorem torusWc_sq (N : ℕ) (ν μ : Measure (ZMod N)) :
    torusWc N ν μ ^ 2 = torusTransportCostSq N ν μ :=
  Real.sq_sqrt (torusTransportCostSq_nonneg N ν μ)

/-- Any coupling `π` of `ν` and `μ` bounds `W_c(ν, μ)^2` from above by its expected cost. -/
theorem torusTransportCostSq_le_integral_of_isCoupling {N : ℕ}
    {ν μ : Measure (ZMod N)} {π : Measure (ZMod N × ZMod N)} (hπ : TauCeti.IsCoupling π ν μ) :
    torusTransportCostSq N ν μ ≤
      ∫ z : ZMod N × ZMod N, ((torusDist N z.1 z.2 : ℝ) + (torusDist N z.1 z.2 : ℝ) ^ 2) ∂π := by
  have hbdd : BddBelow
      (Set.range fun σ : {σ : Measure (ZMod N × ZMod N) // TauCeti.IsCoupling σ ν μ} ↦
        ∫ z : ZMod N × ZMod N,
          ((torusDist N z.1 z.2 : ℝ) + (torusDist N z.1 z.2 : ℝ) ^ 2) ∂σ.1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨σ, rfl⟩
    exact integral_nonneg (torusCost_integrand_nonneg N)
  exact ciInf_le hbdd ⟨π, hπ⟩

private theorem toReal_eLpNorm_one_edist_eq_integral {N : ℕ} [NeZero N]
    {π : Measure (ZMod N × ZMod N)} [IsFiniteMeasure π] :
    (eLpNorm (fun z : ZMod N × ZMod N ↦ edist z.1 z.2) 1 π).toReal =
      ∫ z : ZMod N × ZMod N, (torusDist N z.1 z.2 : ℝ) ∂π := by
  rw [eLpNorm_one_eq_lintegral_eNorm Measurable.of_discrete.aestronglyMeasurable]
  simp only [eNorm_eq_self, torusEdist_zmod_eq]
  have hint : Integrable (fun z : ZMod N × ZMod N ↦ (torusDist N z.1 z.2 : ℝ)) π :=
    Integrable.of_finite
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ Nat.cast_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Nat.cast_nonneg _)]

private theorem toReal_eLpNorm_two_edist_sq_eq_integral {N : ℕ} [NeZero N]
    {π : Measure (ZMod N × ZMod N)} [IsFiniteMeasure π] :
    (eLpNorm (fun z : ZMod N × ZMod N ↦ edist z.1 z.2) 2 π).toReal ^ 2 =
      ∫ z : ZMod N × ZMod N, (torusDist N z.1 z.2 : ℝ) ^ 2 ∂π := by
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hp : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  have hpow1 : ((1 : ℝ) / 2 * (2 : ℕ)) = 1 := by norm_num
  have hlhs : eLpNorm (fun z : ZMod N × ZMod N ↦ edist z.1 z.2) 2 π ^ (2 : ℕ) =
      ∫⁻ z : ZMod N × ZMod N, (torusDist N z.1 z.2 : ℝ≥0∞) ^ 2 ∂π := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp Measurable.of_discrete.aestronglyMeasurable,
      h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, hpow1, ENNReal.rpow_one]
    refine lintegral_congr fun z ↦ ?_
    simp only [eNorm_eq_self, torusEdist_zmod_eq, ENNReal.ofReal_natCast,
      ← ENNReal.rpow_natCast, Nat.cast_ofNat]
  rw [← ENNReal.toReal_pow, hlhs]
  have hint : Integrable (fun z : ZMod N × ZMod N ↦ (torusDist N z.1 z.2 : ℝ) ^ 2) π :=
    Integrable.of_finite
  have hcast : (fun z : ZMod N × ZMod N ↦ (torusDist N z.1 z.2 : ℝ≥0∞) ^ 2) =
      (fun z : ZMod N × ZMod N ↦ ENNReal.ofReal ((torusDist N z.1 z.2 : ℝ) ^ 2)) := by
    ext z
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [hcast, ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- Lower bound `W_1(ν, μ) ≤ W_c(ν, μ)^2` on the discrete torus (`main.tex` line 253). -/
theorem wassersteinEDist_one_le_torusTransportCostSq (N : ℕ) [NeZero N]
    (ν μ : Measure (ZMod N)) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    (TauCeti.wassersteinEDist 1 ν μ).toReal ≤ torusTransportCostSq N ν μ := by
  have : Nonempty {π : Measure (ZMod N × ZMod N) // TauCeti.IsCoupling π ν μ} :=
    ⟨⟨ν.prod μ, TauCeti.isCoupling_prod ν μ⟩⟩
  rw [torusTransportCostSq_def]
  refine le_ciInf fun ⟨π, hπ⟩ ↦ ?_
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hW : TauCeti.wassersteinEDist 1 ν μ ≤
      eLpNorm (fun z : ZMod N × ZMod N ↦ edist z.1 z.2) 1 π :=
    TauCeti.wassersteinEDist_le hπ 1
  have hW_ne_top : eLpNorm (fun z : ZMod N × ZMod N ↦ edist z.1 z.2) 1 π ≠ ∞ := by
    rw [eLpNorm_one_eq_lintegral_eNorm Measurable.of_discrete.aestronglyMeasurable]
    simp only [eNorm_eq_self, torusEdist_zmod_eq]
    have hint : Integrable (fun z : ZMod N × ZMod N ↦ (torusDist N z.1 z.2 : ℝ)) π :=
      Integrable.of_finite
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ Nat.cast_nonneg _)]
    exact ENNReal.ofReal_ne_top
  calc
    (TauCeti.wassersteinEDist 1 ν μ).toReal ≤
        (eLpNorm (fun z : ZMod N × ZMod N ↦ edist z.1 z.2) 1 π).toReal :=
      ENNReal.toReal_mono hW_ne_top hW
    _ = ∫ z : ZMod N × ZMod N, (torusDist N z.1 z.2 : ℝ) ∂π :=
      toReal_eLpNorm_one_edist_eq_integral
    _ ≤ ∫ z : ZMod N × ZMod N,
          ((torusDist N z.1 z.2 : ℝ) + (torusDist N z.1 z.2 : ℝ) ^ 2) ∂π :=
      integral_mono Integrable.of_finite Integrable.of_finite fun z ↦
        le_add_of_nonneg_right (sq_nonneg _)

/-- Lower bound `W_2(ν, μ)^2 ≤ W_c(ν, μ)^2` on the discrete torus (`main.tex` line 253). -/
theorem wassersteinEDist_two_sq_le_torusTransportCostSq (N : ℕ) [NeZero N]
    (ν μ : Measure (ZMod N)) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    (TauCeti.wassersteinEDist 2 ν μ).toReal ^ 2 ≤ torusTransportCostSq N ν μ := by
  have : Nonempty {π : Measure (ZMod N × ZMod N) // TauCeti.IsCoupling π ν μ} :=
    ⟨⟨ν.prod μ, TauCeti.isCoupling_prod ν μ⟩⟩
  rw [torusTransportCostSq_def]
  refine le_ciInf fun ⟨π, hπ⟩ ↦ ?_
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hW : TauCeti.wassersteinEDist 2 ν μ ≤
      eLpNorm (fun z : ZMod N × ZMod N ↦ edist z.1 z.2) 2 π :=
    TauCeti.wassersteinEDist_le hπ 2
  have hW_ne_top : eLpNorm (fun z : ZMod N × ZMod N ↦ edist z.1 z.2) 2 π ≠ ∞ := by
    have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have hp : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
    have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    refine ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (f := fun z : ZMod N × ZMod N ↦ edist z.1 z.2) hp0 hp
      Measurable.of_discrete.aestronglyMeasurable).mpr ?_).ne
    rw [h2]
    have hcast : (fun z : ZMod N × ZMod N ↦ ‖edist z.1 z.2‖ₑ ^ (2 : ℝ)) =
        (fun z : ZMod N × ZMod N ↦ ENNReal.ofReal ((torusDist N z.1 z.2 : ℝ) ^ 2)) := by
      ext z
      rw [eNorm_eq_self, torusEdist_zmod_eq, ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ← ENNReal.rpow_natCast, Nat.cast_ofNat]
    have hint : Integrable (fun z : ZMod N × ZMod N ↦ (torusDist N z.1 z.2 : ℝ) ^ 2) π :=
      Integrable.of_finite
    rw [hcast, ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hmono : (TauCeti.wassersteinEDist 2 ν μ).toReal ≤
      (eLpNorm (fun z : ZMod N × ZMod N ↦ edist z.1 z.2) 2 π).toReal :=
    ENNReal.toReal_mono hW_ne_top hW
  calc
    (TauCeti.wassersteinEDist 2 ν μ).toReal ^ 2 ≤
        (eLpNorm (fun z : ZMod N × ZMod N ↦ edist z.1 z.2) 2 π).toReal ^ 2 :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg hmono 2
    _ = ∫ z : ZMod N × ZMod N, (torusDist N z.1 z.2 : ℝ) ^ 2 ∂π :=
      toReal_eLpNorm_two_edist_sq_eq_integral
    _ ≤ ∫ z : ZMod N × ZMod N,
          ((torusDist N z.1 z.2 : ℝ) + (torusDist N z.1 z.2 : ℝ) ^ 2) ∂π :=
      integral_mono Integrable.of_finite Integrable.of_finite fun z ↦
        le_add_of_nonneg_left (Nat.cast_nonneg _)

/-- Upper bound `W_c(ν, μ)^2 ≤ 2 W_2(ν, μ)^2` on the discrete torus (`main.tex` line 253). -/
theorem torusTransportCostSq_le_two_mul_wassersteinEDist_two_sq (N : ℕ) [NeZero N]
    (ν μ : Measure (ZMod N)) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    torusTransportCostSq N ν μ ≤ 2 * (TauCeti.wassersteinEDist 2 ν μ).toReal ^ 2 := by
  obtain ⟨π, hπ, hopt⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    (p := 2) (by norm_num) (by norm_num) ν μ ⟨ν.prod μ, TauCeti.isCoupling_prod ν μ⟩
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hpt : ∀ z : ZMod N × ZMod N,
      (torusDist N z.1 z.2 : ℝ) + (torusDist N z.1 z.2 : ℝ) ^ 2 ≤
        2 * (torusDist N z.1 z.2 : ℝ) ^ 2 := by
    intro z
    have hnat : torusDist N z.1 z.2 ≤ torusDist N z.1 z.2 ^ 2 := by
      rcases torusDist N z.1 z.2 with _ | k <;> nlinarith
    have hreal : (torusDist N z.1 z.2 : ℝ) ≤ (torusDist N z.1 z.2 : ℝ) ^ 2 := by
      exact_mod_cast hnat
    linarith
  calc
    torusTransportCostSq N ν μ ≤
        ∫ z : ZMod N × ZMod N, ((torusDist N z.1 z.2 : ℝ) + (torusDist N z.1 z.2 : ℝ) ^ 2) ∂π :=
      torusTransportCostSq_le_integral_of_isCoupling hπ
    _ ≤ ∫ z : ZMod N × ZMod N, 2 * (torusDist N z.1 z.2 : ℝ) ^ 2 ∂π :=
      integral_mono Integrable.of_finite Integrable.of_finite hpt
    _ = 2 * ∫ z : ZMod N × ZMod N, (torusDist N z.1 z.2 : ℝ) ^ 2 ∂π :=
      MeasureTheory.integral_const_mul 2 _
    _ = 2 * (eLpNorm (fun z : ZMod N × ZMod N ↦ edist z.1 z.2) 2 π).toReal ^ 2 := by
      rw [toReal_eLpNorm_two_edist_sq_eq_integral]
    _ = 2 * (TauCeti.wassersteinEDist 2 ν μ).toReal ^ 2 := by
      rw [hopt]

/-- Upper bound `W_c(ν, μ)^2 ≤ (N + 1) W_1(ν, μ)` on the discrete torus (`main.tex` line 253). -/
theorem torusTransportCostSq_le_add_one_mul_wassersteinEDist_one (N : ℕ) [NeZero N]
    (ν μ : Measure (ZMod N)) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    torusTransportCostSq N ν μ ≤ ((N : ℝ) + 1) * (TauCeti.wassersteinEDist 1 ν μ).toReal := by
  obtain ⟨π, hπ, hopt⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    (p := 1) one_ne_zero ENNReal.one_ne_top ν μ ⟨ν.prod μ, TauCeti.isCoupling_prod ν μ⟩
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hpt : ∀ z : ZMod N × ZMod N,
      (torusDist N z.1 z.2 : ℝ) + (torusDist N z.1 z.2 : ℝ) ^ 2 ≤
        ((N : ℝ) + 1) * (torusDist N z.1 z.2 : ℝ) := by
    intro z
    have hle : (torusDist N z.1 z.2 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast torusDist_le N z.1 z.2
    have hnn : 0 ≤ (torusDist N z.1 z.2 : ℝ) := Nat.cast_nonneg _
    nlinarith
  calc
    torusTransportCostSq N ν μ ≤
        ∫ z : ZMod N × ZMod N, ((torusDist N z.1 z.2 : ℝ) + (torusDist N z.1 z.2 : ℝ) ^ 2) ∂π :=
      torusTransportCostSq_le_integral_of_isCoupling hπ
    _ ≤ ∫ z : ZMod N × ZMod N, ((N : ℝ) + 1) * (torusDist N z.1 z.2 : ℝ) ∂π :=
      integral_mono Integrable.of_finite Integrable.of_finite hpt
    _ = ((N : ℝ) + 1) * ∫ z : ZMod N × ZMod N, (torusDist N z.1 z.2 : ℝ) ∂π :=
      MeasureTheory.integral_const_mul ((N : ℝ) + 1) _
    _ = ((N : ℝ) + 1) * (eLpNorm (fun z : ZMod N × ZMod N ↦ edist z.1 z.2) 1 π).toReal := by
      rw [toReal_eLpNorm_one_edist_eq_integral]
    _ = ((N : ℝ) + 1) * (TauCeti.wassersteinEDist 1 ν μ).toReal := by
      rw [hopt]

/-- Separation of probability measures by the modified transport cost: `W_c(ν, μ)^2 = 0` if and
only if `ν = μ`. -/
theorem torusTransportCostSq_eq_zero_iff (N : ℕ) [NeZero N]
    (ν μ : Measure (ZMod N)) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    torusTransportCostSq N ν μ = 0 ↔ ν = μ := by
  refine ⟨fun h0 ↦ ?_, fun hEq ↦ ?_⟩
  · have hW1_le : (TauCeti.wassersteinEDist 1 ν μ).toReal ≤ 0 :=
      h0 ▸ wassersteinEDist_one_le_torusTransportCostSq N ν μ
    have hW1_toReal : (TauCeti.wassersteinEDist 1 ν μ).toReal = 0 :=
      le_antisymm hW1_le ENNReal.toReal_nonneg
    have hW1_ne_top : TauCeti.wassersteinEDist 1 ν μ ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (TauCeti.wassersteinEDist_le (TauCeti.isCoupling_prod ν μ) 1)
      rw [eLpNorm_one_eq_lintegral_eNorm Measurable.of_discrete.aestronglyMeasurable]
      simp only [eNorm_eq_self, torusEdist_zmod_eq]
      have hint : Integrable (fun z : ZMod N × ZMod N ↦ (torusDist N z.1 z.2 : ℝ)) (ν.prod μ) :=
        Integrable.of_finite
      rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ Nat.cast_nonneg _)]
      exact ENNReal.ofReal_ne_top
    have hW1_zero : TauCeti.wassersteinEDist 1 ν μ = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hW1_toReal |>.resolve_right hW1_ne_top
    exact (TauCeti.wassersteinEDist_eq_zero_iff one_ne_zero ENNReal.one_ne_top ν μ).mp hW1_zero
  · subst hEq
    refine le_antisymm ?_ (torusTransportCostSq_nonneg N ν ν)
    have hae : (fun z : ZMod N × ZMod N ↦
        (torusDist N z.1 z.2 : ℝ) + (torusDist N z.1 z.2 : ℝ) ^ 2) =ᵐ[ν.diagonalCoupling] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      have hset : {z : ZMod N × ZMod N |
          ¬((torusDist N z.1 z.2 : ℝ) + (torusDist N z.1 z.2 : ℝ) ^ 2 =
            (0 : ZMod N × ZMod N → ℝ) z)} =
          {z : ZMod N × ZMod N | z.1 ≠ z.2} := by
        ext z
        simp only [mem_ofPred_eq, Pi.zero_apply, ne_eq]
        constructor
        · intro hne heq
          apply hne
          simp [heq]
        · intro hne heq
          apply hne
          have h0 : (torusDist N z.1 z.2 : ℝ) = 0 := by
            have hnn1 : 0 ≤ (torusDist N z.1 z.2 : ℝ) := Nat.cast_nonneg _
            have hnn2 : 0 ≤ (torusDist N z.1 z.2 : ℝ) ^ 2 := sq_nonneg _
            linarith
          exact (torusDist_eq_zero_iff N z.1 z.2).mp (Nat.cast_eq_zero.mp h0)
      rw [hset, Measure.diagonalCoupling_apply ν MeasurableSet.of_discrete]
      simp
    calc
      torusTransportCostSq N ν ν ≤
          ∫ z : ZMod N × ZMod N, ((torusDist N z.1 z.2 : ℝ) + (torusDist N z.1 z.2 : ℝ) ^ 2)
            ∂ν.diagonalCoupling :=
        torusTransportCostSq_le_integral_of_isCoupling (Measure.isCoupling_diagonalCoupling ν)
      _ = ∫ _z : ZMod N × ZMod N, (0 : ℝ) ∂ν.diagonalCoupling :=
        integral_congr_ae hae
      _ = 0 := integral_zero _ _

end ModifiedTransportCost

end Papers.arxiv_2312_01368
