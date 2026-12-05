module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Bridges, William Craig, "On the
   distribution of the norm of partitions", arXiv:2308.00123, https://arxiv.org/abs/2308.00123,
   DOI: https://doi.org/10.1007/s11139-024-00969-5. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2308_00123/README.md.
-/

public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2308_00123.Defs
public import Papers.arxiv_2308_00123.GeneratingSeries

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Counterexamples for Compiled-Source Discrepancies

Provides explicit compiling counterexamples on genuine carriers for two mathematical
discrepancies in Bridges and Craig (`arXiv:2308.00123`):

1. **Remark 1.3(2) (`main.tex`, line 208)**:
   - `normMoment_two_values` and `normMoment_two_reversed_variance_lt_zero`: at `n = 2`,
     `E_2(N) = 3 / 2` and `E_2(N^2) = 5 / 2`, so `E_2(N)^2 - E_2(N^2) = -1 / 4 < 0` (the reversed
     expression `E_n(N)^2 - E_n(N^2) ≥ 0` already fails for every `n ≥ 2`).
   - `counterexampleLaw` and `counterexampleLaw_nontrivial_limit`: constructs a genuine sequence
     of `ProbabilityMeasure ℝ` distributions supported on `[0, ∞)` satisfying both
     `(∫ x, x)^2 - ∫ x, x^2 → -∞` (and `< 0` for all `n`) and `(∫ x, x)^2 / ∫ x, x^2 → 0`,
     while converging weakly to the non-trivial two-point law `(1/2) δ₁ + (1/2) δ₂` on `[0, ∞)`.
     This shows why the method-of-moments / `L²`-boundedness condition (`Distribution.lean`) is
     needed to deduce non-convergence from second-moment ratio blowup.
2. **Proof of Theorem 1.2 (`main.tex`, line 237)**:
   - `outerRadius_mem_ball_inv_sqrt_two`, `outerRadius_notMem_poleSet`,
     `outerRadius_annihilates_two_and_four`, and
     `tendsto_norm_momentEulerProd_outerRadius_atTop`: for every `ℓ ≥ 2`, the point
     `q = 2 ^ (-ℓ / 2)` lies strictly inside `|q| < 2 ^ (-1 / 2)`, lies outside `poleSet ℓ`,
     annihilates both the `k = 2` and `k = 4` Euler factors, and satisfies
     `‖momentEulerProd ℓ q‖ → ∞` as `q → (2 ^ (-ℓ / 2))⁻`. Thus `|q| < 2 ^ (-1 / 2)` contains
     additional singularities beyond `poleSet ℓ` when `ℓ ≥ 2` (repaired sharply by
     `outerRadius ℓ = 2 ^ (-ℓ / 2)` in `GeneratingSeries.lean`).

All results in this module hold under standard Lean axioms.

## Main declarations

- `normMoment_two_values`, `normMoment_two_reversed_variance_lt_zero`.
- `counterexampleLaw`, `counterexampleLimitLaw`, `counterexampleLaw_nonneg`,
  `counterexampleLaw_moment_ratio_tendsto_zero`, `counterexampleLaw_reversed_var_neg`,
  `counterexampleLaw_tendsto`, `counterexampleLimitLaw_nontrivial`.
- `outerRadius_mem_ball_inv_sqrt_two`, `outerRadius_notMem_poleSet`,
  `outerRadius_annihilates_two_and_four`, `tendsto_norm_momentEulerProd_outerRadius_atTop`,
  `momentEulerProd_two_pole_in_inv_sqrt_two_ball`.

## Source correspondence

Source: `main.tex` (`arXiv:2308.00123`):
- Remark 1.3(2) (line 208): `normMoment_two_reversed_variance_lt_zero`,
  `counterexampleLaw_nontrivial_limit`.
- Proof of Theorem 1.2 (line 237): `momentEulerProd_two_pole_in_inv_sqrt_two_ball`.

## Formalization Notes

Documents and supplies counterexamples for the two discrepancies listed in
`README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2308_00123

/-! ### Counterexamples for Remark 1.3(2): variance sign and missing `L²` hypothesis -/

private def partitionTwoAlt : (2 : ℕ).Partition where
  parts := {1, 1}
  parts_pos {i} hi := by
    rcases Multiset.mem_cons.mp hi with rfl | hi'
    · decide
    · rw [Multiset.mem_singleton.mp hi']
      decide
  parts_sum := by
    rw [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]

private lemma partitionTwo_eq_indiscrete_or_alt (p : (2 : ℕ).Partition) :
    p = Nat.Partition.indiscrete 2 ∨ p = partitionTwoAlt := by
  have hsub : ∀ i ∈ p.parts, i = 1 ∨ i = 2 := fun i hi ↦ by
    have hpos := p.parts_pos hi
    have hle := Nat.Partition.le_of_mem_parts hi
    omega
  by_cases h2 : 2 ∈ p.parts
  · left
    apply Nat.Partition.ext
    rw [Nat.Partition.indiscrete_parts (by decide)]
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem h2
    have hsum0 : s.sum = 0 := by
      have := congrArg Multiset.sum hs
      rw [p.parts_sum, Multiset.sum_cons] at this
      omega
    have hs0 : s = 0 := Multiset.eq_zero_of_forall_notMem fun a ha ↦ by
      have hmem : a ∈ p.parts := hs ▸ Multiset.mem_cons_of_mem ha
      have hpos := p.parts_pos hmem
      have hle := Multiset.le_sum_of_mem ha
      omega
    rw [hs, hs0]
    rfl
  · right
    apply Nat.Partition.ext
    have h1 : ∀ i ∈ p.parts, i = 1 := fun i hi ↦ by
      rcases hsub i hi with rfl | rfl
      · rfl
      · exact absurd hi h2
    have hrep : p.parts = Multiset.replicate p.parts.card 1 := Multiset.eq_replicate_card.mpr h1
    have hcard : p.parts.card = 2 := by
      have hsum := p.parts_sum
      rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
      exact hsum
    rw [hrep, hcard, Multiset.replicate_succ, Multiset.replicate_one]
    rfl

private lemma partitionTwo_indiscrete_ne_alt : Nat.Partition.indiscrete 2 ≠ partitionTwoAlt := by
  intro h
  have hc := congrArg (fun p : (2 : ℕ).Partition ↦ p.parts.count 2) h
  rw [Nat.Partition.indiscrete_parts (by decide)] at hc
  simp [partitionTwoAlt] at hc

/-- Explicit evaluation of the first two moments at `n = 2`: `E_2(N) = 3 / 2` and
`E_2(N^2) = 5 / 2`. -/
theorem normMoment_two_values : normMoment 2 1 = 3 / 2 ∧ normMoment 2 2 = 5 / 2 := by
  have huniv : (Finset.univ : Finset (2 : ℕ).Partition) =
      {Nat.Partition.indiscrete 2, partitionTwoAlt} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact partitionTwo_eq_indiscrete_or_alt p
  have hn_ind : partitionNorm (Nat.Partition.indiscrete 2) = 2 :=
    partitionNorm_indiscrete (by decide)
  have hn_alt : partitionNorm partitionTwoAlt = 1 := by
    rw [partitionNorm_def, partitionTwoAlt]
    simp
  rw [normMoment_eq_div, normMoment_eq_div, huniv,
    Finset.sum_pair partitionTwo_indiscrete_ne_alt, Finset.sum_pair partitionTwo_indiscrete_ne_alt,
    hn_ind, hn_alt, partitionCount_two]
  norm_num

/-- At `n = 2`, the reversed variance expression `E_2(N)^2 - E_2(N^2)` equals `-1 / 4 < 0`. -/
theorem normMoment_two_reversed_variance_lt_zero :
    (normMoment 2 1) ^ 2 - normMoment 2 2 = -(1 / 4 : ℝ) ∧
      (normMoment 2 1) ^ 2 - normMoment 2 2 < 0 := by
  obtain ⟨h1, h2⟩ := normMoment_two_values
  rw [h1, h2]
  constructor <;> norm_num

private noncomputable def counterexampleWeights (n : ℕ) : Fin 3 → ℝ≥0
  | 0 => (1 - 1 / ((n : ℝ≥0) + 2)) / 2
  | 1 => (1 - 1 / ((n : ℝ≥0) + 2)) / 2
  | 2 => 1 / ((n : ℝ≥0) + 2)

private lemma counterexampleWeights_sum_eq_one (n : ℕ) :
    ∑ i : Fin 3, (counterexampleWeights n i : ℝ≥0∞) = 1 := by
  have hn_le : (1 / ((n : ℝ≥0) + 2) : ℝ≥0) ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2)
  have hr :
      ((1 - 1 / ((n : ℝ≥0) + 2)) / 2 : ℝ≥0) + ((1 - 1 / ((n : ℝ≥0) + 2)) / 2 : ℝ≥0) +
          (1 / ((n : ℝ≥0) + 2) : ℝ≥0) = 1 := by
    apply NNReal.coe_injective
    push_cast [NNReal.coe_sub hn_le]
    ring
  rw [Fin.sum_univ_three]
  change ((counterexampleWeights n 0 + counterexampleWeights n 1 +
      counterexampleWeights n 2 : ℝ≥0) : ℝ≥0∞) = 1
  rw [counterexampleWeights, counterexampleWeights, counterexampleWeights, hr, ENNReal.coe_one]

private noncomputable def counterexampleIndexPMF (n : ℕ) : PMF (Fin 3) :=
  PMF.ofFintype (fun i ↦ (counterexampleWeights n i : ℝ≥0∞)) (counterexampleWeights_sum_eq_one n)

private def counterexampleVal (n : ℕ) : Fin 3 → ℝ
  | 0 => 1
  | 1 => 2
  | 2 => (n : ℝ) + 2

private noncomputable def counterexamplePMF (n : ℕ) : PMF ℝ :=
  (counterexampleIndexPMF n).map (counterexampleVal n)

/-- Sequence of genuine probability distributions
`(1 - 1/(n+2)) * (δ₁/2 + δ₂/2) + (1/(n+2)) * δ_{n+2}` supported on `[0, ∞)`. -/
noncomputable def counterexampleLaw (n : ℕ) : ProbabilityMeasure ℝ :=
  (counterexamplePMF n).toMeasure.toProbabilityMeasure

/-- Limiting non-trivial probability distribution `(1/2) * δ₁ + (1/2) * δ₂` on `[0, ∞)`. -/
noncomputable def counterexampleLimitLaw : ProbabilityMeasure ℝ :=
  ((PMF.ofFintype (fun i : Fin 3 ↦ match i with | 0 => (1 / 2 : ℝ≥0∞) | 1 => 1 / 2 | 2 => 0)
    (by
      rw [Fin.sum_univ_three]
      simpa using ENNReal.add_halves (1 : ℝ≥0∞))).map
    (counterexampleVal 0)).toMeasure.toProbabilityMeasure

private lemma counterexampleLaw_integral {n : ℕ} {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x : ℝ, f x ∂(counterexampleLaw n : Measure ℝ) =
      ((1 - 1 / ((n : ℝ) + 2)) / 2) * f 1 + ((1 - 1 / ((n : ℝ) + 2)) / 2) * f 2 +
        (1 / ((n : ℝ) + 2)) * f ((n : ℝ) + 2) := by
  let _ : MeasurableSpace (Fin 3) := ⊤
  have _ : DiscreteMeasurableSpace (Fin 3) := ⟨fun _ ↦ trivial⟩
  have hm : Measurable (counterexampleVal n) := Measurable.of_discrete
  rw [counterexampleLaw, Measure.coe_toProbabilityMeasure, counterexamplePMF,
    ← PMF.toMeasure_map _ _ hm,
    MeasureTheory.integral_map hm.aemeasurable hf.aestronglyMeasurable,
    PMF.integral_eq_sum]
  rw [Fin.sum_univ_three]
  have hn_le : (1 / ((n : ℝ≥0) + 2) : ℝ≥0) ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2)
  simp only [counterexampleIndexPMF, PMF.ofFintype_apply, counterexampleWeights,
    counterexampleVal, smul_eq_mul, ENNReal.coe_toReal]
  push_cast [NNReal.coe_sub hn_le]
  rfl

private lemma counterexampleLimitLaw_integral {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x : ℝ, f x ∂(counterexampleLimitLaw : Measure ℝ) = (1 / 2 : ℝ) * f 1 + (1 / 2 : ℝ) * f 2 := by
  let _ : MeasurableSpace (Fin 3) := ⊤
  have _ : DiscreteMeasurableSpace (Fin 3) := ⟨fun _ ↦ trivial⟩
  have hm : Measurable (counterexampleVal 0) := Measurable.of_discrete
  let pLim : PMF (Fin 3) :=
    PMF.ofFintype (fun i : Fin 3 ↦ match i with | 0 => (1 / 2 : ℝ≥0∞) | 1 => 1 / 2 | 2 => 0)
      (by
        rw [Fin.sum_univ_three]
        simpa using ENNReal.add_halves (1 : ℝ≥0∞))
  change ∫ x : ℝ, f x ∂((pLim.map (counterexampleVal 0)).toMeasure.toProbabilityMeasure :
    Measure ℝ) = (1 / 2 : ℝ) * f 1 + (1 / 2 : ℝ) * f 2
  rw [Measure.coe_toProbabilityMeasure, ← PMF.toMeasure_map _ _ hm,
    MeasureTheory.integral_map hm.aemeasurable hf.aestronglyMeasurable,
    PMF.integral_eq_sum]
  rw [Fin.sum_univ_three]
  simp [pLim, PMF.ofFintype_apply, counterexampleVal, smul_eq_mul]

/-- Every `counterexampleLaw n` is supported on `[0, ∞)`. -/
theorem counterexampleLaw_nonneg (n : ℕ) :
    (counterexampleLaw n : Measure ℝ) (Set.Iio 0) = 0 := by
  let _ : MeasurableSpace (Fin 3) := ⊤
  have _ : DiscreteMeasurableSpace (Fin 3) := ⟨fun _ ↦ trivial⟩
  have hm : Measurable (counterexampleVal n) := Measurable.of_discrete
  rw [counterexampleLaw, Measure.coe_toProbabilityMeasure, counterexamplePMF,
    ← PMF.toMeasure_map _ _ hm, Measure.map_apply hm measurableSet_Iio]
  have hempty : counterexampleVal n ⁻¹' Set.Iio 0 = ∅ := by
    ext i
    fin_cases i <;> simp only [counterexampleVal, Set.mem_preimage, Set.mem_Iio,
      Set.mem_empty_iff_false, iff_false, not_lt] <;> positivity
  rw [hempty, measure_empty]

private lemma counterexampleLaw_first_moment (n : ℕ) :
    ∫ x : ℝ, x ∂(counterexampleLaw n : Measure ℝ) = 5 / 2 - 3 / (2 * ((n : ℝ) + 2)) := by
  rw [counterexampleLaw_integral (f := fun x ↦ x) continuous_id]
  have hn0 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hn0]
  ring

private lemma counterexampleLaw_second_moment (n : ℕ) :
    ∫ x : ℝ, x ^ 2 ∂(counterexampleLaw n : Measure ℝ) =
      (n : ℝ) + 9 / 2 - 5 / (2 * ((n : ℝ) + 2)) := by
  rw [counterexampleLaw_integral (f := fun x ↦ x ^ 2) (continuous_pow 2)]
  have hn0 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hn0]
  ring

/-- Every `counterexampleLaw n` has `(E[X])^2 - E[X^2] < 0` (and in fact tending to `-∞`). -/
theorem counterexampleLaw_reversed_var_neg (n : ℕ) :
    (∫ x : ℝ, x ∂(counterexampleLaw n : Measure ℝ)) ^ 2 -
        ∫ x : ℝ, x ^ 2 ∂(counterexampleLaw n : Measure ℝ) < 0 := by
  rw [counterexampleLaw_first_moment, counterexampleLaw_second_moment]
  have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have h1 : 5 / 2 - 3 / (2 * ((n : ℝ) + 2)) ≤ 5 / 2 := by
    have : 0 ≤ 3 / (2 * ((n : ℝ) + 2)) := by positivity
    linarith
  have h2 : 0 ≤ 5 / 2 - 3 / (2 * ((n : ℝ) + 2)) := by
    have : 3 / (2 * ((n : ℝ) + 2)) ≤ 3 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hsq : (5 / 2 - 3 / (2 * ((n : ℝ) + 2))) ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by nlinarith
  have h5 : 5 / (2 * ((n : ℝ) + 2)) ≤ 5 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  by_cases hn3 : n < 4
  · interval_cases n <;> norm_num
  · have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
    linarith

/-- The moment ratio `(E[X])^2 / E[X^2]` for `counterexampleLaw n` tends to `0` as `n → ∞`. -/
theorem counterexampleLaw_moment_ratio_tendsto_zero :
    Tendsto (fun n : ℕ ↦ (∫ x : ℝ, x ∂(counterexampleLaw n : Measure ℝ)) ^ 2 /
        ∫ x : ℝ, x ^ 2 ∂(counterexampleLaw n : Measure ℝ))
      atTop (nhds 0) := by
  have hm1 : Tendsto (fun n : ℕ ↦ ∫ x : ℝ, x ∂(counterexampleLaw n : Measure ℝ))
      atTop (nhds (5 / 2)) := by
    have hinv : Tendsto (fun n : ℕ ↦ 3 / (2 * ((n : ℝ) + 2))) atTop (nhds 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).const_mul_atTop
        (by norm_num : (0 : ℝ) < 2)
    simpa [counterexampleLaw_first_moment] using (tendsto_const_nhds (x := (5 / 2 : ℝ))).sub hinv
  have hm2 : Tendsto (fun n : ℕ ↦ ∫ x : ℝ, x ^ 2 ∂(counterexampleLaw n : Measure ℝ))
      atTop atTop := by
    have hinv : Tendsto (fun n : ℕ ↦ 5 / (2 * ((n : ℝ) + 2))) atTop (nhds 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).const_mul_atTop
        (by norm_num : (0 : ℝ) < 2)
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 9 / 2) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
    have hsub := hnat.atTop_add hinv.neg
    refine hsub.congr fun n ↦ ?_
    rw [counterexampleLaw_second_moment]
    ring
  simpa using (hm1.pow 2).div_atTop hm2

/-- `counterexampleLaw n` converges weakly in `ProbabilityMeasure ℝ` to `counterexampleLimitLaw`.
-/
theorem counterexampleLaw_tendsto :
    Tendsto counterexampleLaw atTop (nhds counterexampleLimitLaw) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [counterexampleLimitLaw_integral f.continuous]
  have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have h1 : Tendsto (fun n : ℕ ↦ ((1 - 1 / ((n : ℝ) + 2)) / 2) * f 1) atTop
      (nhds ((1 / 2 : ℝ) * f 1)) := by
    simpa using ((((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).div_const 2).mul_const (f 1))
  have h2 : Tendsto (fun n : ℕ ↦ ((1 - 1 / ((n : ℝ) + 2)) / 2) * f 2) atTop
      (nhds ((1 / 2 : ℝ) * f 2)) := by
    simpa using ((((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).div_const 2).mul_const (f 2))
  have h3 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 2)) * f ((n : ℝ) + 2)) atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hnorm : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 2)) * ‖f‖) atTop (nhds 0) := by
      simpa using hinv.mul_const ‖f‖
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (by positivity)
  have hsum := (h1.add h2).add h3
  rw [add_zero] at hsum
  refine hsum.congr fun n ↦ ?_
  exact (counterexampleLaw_integral f.continuous).symm

/-- `counterexampleLimitLaw` is not a Dirac point mass at any `c : ℝ`. -/
theorem counterexampleLimitLaw_nontrivial :
    ¬ ∃ c : ℝ, counterexampleLimitLaw = MeasureTheory.diracProba c := by
  rintro ⟨c, hc⟩
  let _ : MeasurableSpace (Fin 3) := ⊤
  have _ : DiscreteMeasurableSpace (Fin 3) := ⟨fun _ ↦ trivial⟩
  have hm : Measurable (counterexampleVal 0) := Measurable.of_discrete
  let pLim : PMF (Fin 3) :=
    PMF.ofFintype (fun i : Fin 3 ↦ match i with | 0 => (1 / 2 : ℝ≥0∞) | 1 => 1 / 2 | 2 => 0)
      (by
        rw [Fin.sum_univ_three]
        simpa using ENNReal.add_halves (1 : ℝ≥0∞))
  have hval : (counterexampleLimitLaw : Measure ℝ) {1} = 1 / 2 := by
    change ((pLim.map (counterexampleVal 0)).toMeasure.toProbabilityMeasure : Measure ℝ) {1} = 1 / 2
    rw [Measure.coe_toProbabilityMeasure, ← PMF.toMeasure_map _ _ hm,
      Measure.map_apply hm (measurableSet_singleton 1)]
    have hpre : counterexampleVal 0 ⁻¹' ({1} : Set ℝ) = ({0} : Set (Fin 3)) := by
      ext i
      fin_cases i <;> simp [counterexampleVal]
    rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0)]
    simp [pLim, PMF.ofFintype_apply]
  have hdirac : (MeasureTheory.diracProba c : Measure ℝ) {1} = Set.indicator {1} 1 c :=
    MeasureTheory.diracProba_toMeasure_apply c {1}
  have heq := congrArg (fun μ : ProbabilityMeasure ℝ ↦ (μ : Measure ℝ) {1}) hc
  rw [hval, hdirac] at heq
  by_cases h1 : c ∈ ({1} : Set ℝ)
  · rw [Set.indicator_of_mem h1] at heq
    norm_num at heq
  · rw [Set.indicator_of_notMem h1] at heq
    norm_num at heq

/-- Bundled counterexample for Remark 1.3(2): `counterexampleLaw` lives on `[0, ∞)`, satisfies both
`(E[X])^2 - E[X^2] < 0` and `(E[X])^2 / E[X^2] → 0`, yet converges weakly to the non-trivial law
`counterexampleLimitLaw`. -/
theorem counterexampleLaw_nontrivial_limit :
    (∀ n : ℕ, (counterexampleLaw n : Measure ℝ) (Set.Iio 0) = 0) ∧
      (∀ n : ℕ, (∫ x : ℝ, x ∂(counterexampleLaw n : Measure ℝ)) ^ 2 -
        ∫ x : ℝ, x ^ 2 ∂(counterexampleLaw n : Measure ℝ) < 0) ∧
      Tendsto (fun n : ℕ ↦ (∫ x : ℝ, x ∂(counterexampleLaw n : Measure ℝ)) ^ 2 /
        ∫ x : ℝ, x ^ 2 ∂(counterexampleLaw n : Measure ℝ)) atTop (nhds 0) ∧
      Tendsto counterexampleLaw atTop (nhds counterexampleLimitLaw) ∧
      (¬ ∃ c : ℝ, counterexampleLimitLaw = MeasureTheory.diracProba c) :=
  ⟨counterexampleLaw_nonneg, counterexampleLaw_reversed_var_neg,
    counterexampleLaw_moment_ratio_tendsto_zero, counterexampleLaw_tendsto,
    counterexampleLimitLaw_nontrivial⟩

/-! ### Counterexample for Proof of Theorem 1.2 (line 237): continuation disc radius -/

/-- For every `ℓ ≥ 2`, `outerRadius ℓ = 2 ^ (-ℓ / 2)` lies strictly inside the disc
`Metric.ball 0 (2 ^ (-1 / 2 : ℝ))`. -/
theorem outerRadius_mem_ball_inv_sqrt_two {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (outerRadius ℓ : ℂ) ∈ Metric.ball (0 : ℂ) ((2 : ℝ) ^ (-(1 / 2 : ℝ))) := by
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_of_nonneg (outerRadius_pos ℓ).le,
    outerRadius_def]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by
    have hℓr : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith)

/-- For every `ℓ ≥ 1`, `(outerRadius ℓ : ℂ)` does not belong to `poleSet ℓ`. -/
theorem outerRadius_notMem_poleSet {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (outerRadius ℓ : ℂ) ∉ poleSet ℓ := by
  intro hmem
  simp only [poleSet_def, Finset.mem_insert, Finset.mem_singleton] at hmem
  have hnorm : ‖(outerRadius ℓ : ℂ)‖ = poleRadius ℓ := by
    rcases hmem with h | h | h <;> rw [h, norm_polePoint]
  rw [Complex.norm_of_nonneg (outerRadius_pos ℓ).le] at hnorm
  exact (poleRadius_lt_outerRadius hℓ).ne hnorm.symm

/-- At `q = (outerRadius ℓ : ℂ)`, both the `k = 2` and `k = 4` Euler-product denominators vanish.
-/
theorem outerRadius_annihilates_two_and_four (ℓ : ℕ) :
    1 - (2 : ℂ) ^ ℓ * (outerRadius ℓ : ℂ) ^ 2 = 0 ∧
      1 - (4 : ℂ) ^ ℓ * (outerRadius ℓ : ℂ) ^ 4 = 0 := by
  have hr2 : (outerRadius ℓ) ^ 2 = ((2 : ℝ) ^ ℓ)⁻¹ := by
    rw [outerRadius_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show -((ℓ : ℝ) / 2) * ((2 : ℕ) : ℝ) = -(ℓ : ℝ) by push_cast; ring,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have h2 : (2 : ℂ) ^ ℓ * (outerRadius ℓ : ℂ) ^ 2 = 1 := by
    have h := congrArg Complex.ofReal (mul_inv_cancel₀ (pow_ne_zero ℓ (by norm_num : (2 : ℝ) ≠ 0)))
    simpa [← hr2] using h
  have h4 : (4 : ℂ) ^ ℓ * (outerRadius ℓ : ℂ) ^ 4 = 1 := by
    have hsq : (4 : ℂ) ^ ℓ * (outerRadius ℓ : ℂ) ^ 4 =
        ((2 : ℂ) ^ ℓ * (outerRadius ℓ : ℂ) ^ 2) ^ 2 := by
      rw [show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 ℓ, pow_mul]
      ring
    rw [hsq, h2, one_pow]
  exact ⟨sub_eq_zero.mpr h2.symm, sub_eq_zero.mpr h4.symm⟩

private lemma nonThreeFactor_real_ge_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : q < outerRadius ℓ) (k : NonThreePosNat) :
    1 ≤ (1 - (k.1 : ℝ) ^ ℓ * q ^ k.1)⁻¹ := by
  have hk0 : (0 : ℝ) < k.1 := by exact_mod_cast k.2.1
  have hq_pow : q ^ k.1 < (outerRadius ℓ) ^ k.1 :=
    pow_lt_pow_left₀ hq hq0 (by have := k.2.1; omega)
  have ho_pow : (outerRadius ℓ) ^ k.1 ≤ ((k.1 : ℝ) ^ ℓ)⁻¹ := by
    have h1 := pow_le_pow_left₀ (outerRadius_pos ℓ).le
      (outerRadius_le_pow_neg_div hℓ k.2.1 k.2.2) k.1
    have h2 : ((k.1 : ℝ) ^ (-((ℓ : ℝ) / k.1))) ^ k.1 = ((k.1 : ℝ) ^ ℓ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le,
        show -((ℓ : ℝ) / k.1) * ((k.1 : ℕ) : ℝ) = -(ℓ : ℝ) by field_simp,
        Real.rpow_neg hk0.le, Real.rpow_natCast]
    exact h1.trans_eq h2
  have hlt : (k.1 : ℝ) ^ ℓ * q ^ k.1 < 1 :=
    (mul_lt_mul_of_pos_left (hq_pow.trans_le ho_pow) (pow_pos hk0 ℓ)).trans_eq
      (mul_inv_cancel₀ (pow_ne_zero ℓ hk0.ne'))
  exact one_le_inv_iff₀.mpr ⟨by linarith, sub_le_self 1 (by positivity)⟩

private lemma real_single_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) {i₀ : ι} (hi₀ : i₀ ∈ s) : f i₀ ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hi₀ (Finset.notMem_empty _)
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hs1 : ∀ i ∈ s, 1 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hprod1 : 1 ≤ ∏ i ∈ s, f i :=
        Finset.prod_induction f (fun x ↦ 1 ≤ x) (fun x y hx hy ↦ by nlinarith) le_rfl hs1
      rcases Finset.mem_insert.mp hi₀ with rfl | hi
      · exact le_mul_of_one_le_right (zero_le_one.trans ha1) hprod1
      · exact (le_mul_of_one_le_left (zero_le_one.trans (hs1 i₀ hi)) ha1).trans
          (mul_le_mul_of_nonneg_left (ih hs1 hi) (zero_le_one.trans ha1))

/-- As `q → (outerRadius ℓ)⁻` along real `q < outerRadius ℓ`, `‖momentEulerProd ℓ q‖ → ∞`,
showing `q = 2 ^ (-ℓ / 2)` is a genuine pole of `momentEulerProd ℓ`. -/
theorem tendsto_norm_momentEulerProd_outerRadius_atTop {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Tendsto (fun q : ℝ ↦ ‖momentEulerProd ℓ (q : ℂ)‖) (𝓝[<] (outerRadius ℓ)) atTop := by
  have hinv_lim : Tendsto (fun q : ℝ ↦ (1 - (2 : ℝ) ^ ℓ * q ^ 2)⁻¹)
      (𝓝[<] (outerRadius ℓ)) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp ?_
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun q : ℝ ↦ 1 - (2 : ℝ) ^ ℓ * q ^ 2) :=
        continuous_const.sub (continuous_const.mul (continuous_pow 2))
      have h0 : 1 - (2 : ℝ) ^ ℓ * (outerRadius ℓ) ^ 2 = 0 := by
        have hc := (outerRadius_annihilates_two_and_four ℓ).1
        rw [← Complex.ofReal_inj]
        simpa using hc
      simpa [h0] using (hcont.tendsto (outerRadius ℓ)).mono_left nhdsWithin_le_nhds
    · have hIoo : Set.Ioo 0 (outerRadius ℓ) ∈ 𝓝[<] (outerRadius ℓ) :=
        Ioo_mem_nhdsLT (outerRadius_pos ℓ)
      filter_upwards [hIoo] with q hq
      have hq2 : q ^ 2 < (outerRadius ℓ) ^ 2 := pow_lt_pow_left₀ hq.2 hq.1.le (by decide)
      have ho2 : (outerRadius ℓ) ^ 2 = ((2 : ℝ) ^ ℓ)⁻¹ := by
        rw [outerRadius_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show -((ℓ : ℝ) / 2) * ((2 : ℕ) : ℝ) = -(ℓ : ℝ) by push_cast; ring,
          Real.rpow_neg (by norm_num), Real.rpow_natCast]
      have hlt : (2 : ℝ) ^ ℓ * q ^ 2 < 1 :=
        (mul_lt_mul_of_pos_left (hq2.trans_eq ho2) (by positivity)).trans_eq
          (mul_inv_cancel₀ (pow_ne_zero ℓ (by norm_num)))
      exact sub_pos.mpr hlt
  let C : ℝ := ((3 : ℝ) ^ ℓ * (outerRadius ℓ) ^ 3 - 1)⁻¹
  have h3_gt : 1 < (3 : ℝ) ^ ℓ * (outerRadius ℓ) ^ 3 := by
    have hp := poleRadius_lt_outerRadius hℓ
    have hp3 : (poleRadius ℓ) ^ 3 = ((3 : ℝ) ^ ℓ)⁻¹ := by
      rw [poleRadius_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show -((ℓ : ℝ) / 3) * ((3 : ℕ) : ℝ) = -(ℓ : ℝ) by push_cast; ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have hlt := pow_lt_pow_left₀ hp (poleRadius_pos ℓ).le (by decide : 3 ≠ 0)
    rw [hp3] at hlt
    calc
      (1 : ℝ) = (3 : ℝ) ^ ℓ * ((3 : ℝ) ^ ℓ)⁻¹ :=
        (mul_inv_cancel₀ (pow_ne_zero ℓ (by norm_num))).symm
      _ < (3 : ℝ) ^ ℓ * (outerRadius ℓ) ^ 3 := mul_lt_mul_of_pos_left hlt (by positivity)
  have hC_pos : 0 < C := inv_pos.mpr (sub_pos.mpr h3_gt)
  have hscaled : Tendsto (fun q : ℝ ↦ C * (1 - (2 : ℝ) ^ ℓ * q ^ 2)⁻¹)
      (𝓝[<] (outerRadius ℓ)) atTop :=
    hinv_lim.const_mul_atTop hC_pos
  refine tendsto_atTop_mono' _ ?_ hscaled
  have hIoo : Set.Ioo (poleRadius ℓ) (outerRadius ℓ) ∈ 𝓝[<] (outerRadius ℓ) :=
    Ioo_mem_nhdsLT (poleRadius_lt_outerRadius hℓ)
  filter_upwards [hIoo] with q hq
  have hq0 : 0 < q := (poleRadius_pos ℓ).trans hq.1
  have hq_ball : (q : ℂ) ∈ Metric.ball (0 : ℂ) (outerRadius ℓ) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_of_nonneg hq0.le]
    exact hq.2
  have hq_unit : (q : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_of_nonneg hq0.le]
    exact hq.2.trans (outerRadius_lt_one hℓ)
  rw [← momentGenFun_eq_momentEulerProd ℓ hq_unit, momentGenFun_def, norm_mul]
  have hmult_c : Multipliable (fun k : NonThreePosNat ↦ nonThreeEulerFactor ℓ k (q : ℂ)) :=
    multipliable_nonThreeEulerFactor hℓ hq_ball
  let f : NonThreePosNat → ℝ := fun k ↦ (1 - (k.1 : ℝ) ^ ℓ * q ^ k.1)⁻¹
  have hf_eq (k : NonThreePosNat) : nonThreeEulerFactor ℓ k (q : ℂ) = (f k : ℂ) := by
    rw [nonThreeEulerFactor_def]
    dsimp only [f]
    push_cast
    rfl
  have hprod_c := hmult_c.hasProd
  have hprod_r : HasProd f (nonThreeEulerProd ℓ (q : ℂ)).re := by
    rw [nonThreeEulerProd_def]
    have hre := (Complex.continuous_re.tendsto (∏' k : NonThreePosNat,
      nonThreeEulerFactor ℓ k (q : ℂ))).comp hprod_c
    refine hre.congr fun s ↦ ?_
    dsimp only [Function.comp_def]
    have hprod_cast : ∏ k ∈ s, nonThreeEulerFactor ℓ k (q : ℂ) =
        ((∏ k ∈ s, f k : ℝ) : ℂ) := by
      simp_rw [hf_eq]
      push_cast
      rfl
    rw [hprod_cast, Complex.ofReal_re]
  have h2_le : f ⟨2, by decide⟩ ≤ (nonThreeEulerProd ℓ (q : ℂ)).re := by
    have ht : Tendsto (fun s : Finset NonThreePosNat ↦ ∏ k ∈ s, f k) atTop
        (nhds (nonThreeEulerProd ℓ (q : ℂ)).re) := by
      simpa [HasProd, SummationFilter.unconditional_filter] using hprod_r
    refine ge_of_tendsto ht (Filter.eventually_atTop.mpr ⟨{⟨2, by decide⟩}, fun s hs ↦ ?_⟩)
    exact real_single_le_prod s f (fun k _ ↦ nonThreeFactor_real_ge_one hℓ hq0.le hq.2 k)
      (hs (Finset.mem_singleton_self _))
  have hnorm_nt : (1 - (2 : ℝ) ^ ℓ * q ^ 2)⁻¹ ≤ ‖nonThreeEulerProd ℓ (q : ℂ)‖ :=
    h2_le.trans (Complex.re_le_norm _)
  have h3q : 1 < (3 : ℝ) ^ ℓ * q ^ 3 := by
    have hp3 : (poleRadius ℓ) ^ 3 = ((3 : ℝ) ^ ℓ)⁻¹ := by
      rw [poleRadius_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show -((ℓ : ℝ) / 3) * ((3 : ℕ) : ℝ) = -(ℓ : ℝ) by push_cast; ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have hlt := pow_lt_pow_left₀ hq.1 (poleRadius_pos ℓ).le (by decide : 3 ≠ 0)
    rw [hp3] at hlt
    calc
      (1 : ℝ) = (3 : ℝ) ^ ℓ * ((3 : ℝ) ^ ℓ)⁻¹ :=
        (mul_inv_cancel₀ (pow_ne_zero ℓ (by norm_num))).symm
      _ < (3 : ℝ) ^ ℓ * q ^ 3 := mul_lt_mul_of_pos_left hlt (by positivity)
  have h3_le : (3 : ℝ) ^ ℓ * q ^ 3 - 1 ≤ (3 : ℝ) ^ ℓ * (outerRadius ℓ) ^ 3 - 1 := by
    have hqle : q ≤ outerRadius ℓ := hq.2.le
    gcongr
  have hC_le : C ≤ ‖(1 - (3 : ℂ) ^ ℓ * (q : ℂ) ^ 3)⁻¹‖ := by
    have heq : (1 - (3 : ℂ) ^ ℓ * (q : ℂ) ^ 3)⁻¹ =
        (((1 - (3 : ℝ) ^ ℓ * q ^ 3)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_neg (by linarith), neg_sub]
    exact inv_anti₀ (sub_pos.mpr h3q) h3_le
  have hnt_nonneg : 0 ≤ (1 - (2 : ℝ) ^ ℓ * q ^ 2)⁻¹ :=
    zero_le_one.trans (nonThreeFactor_real_ge_one hℓ hq0.le hq.2 ⟨2, by decide⟩)
  exact mul_le_mul hC_le hnorm_nt hnt_nonneg (norm_nonneg _)

/-- Bundled counterexample at `ℓ = 2` for line 237 of `main.tex`: `q = 2 ^ (-1)` lies strictly
inside `|q| < 2 ^ (-1 / 2)` and outside `poleSet 2`, annihilates `1 - 2 ^ 2 * q ^ 2` and
`1 - 4 ^ 2 * q ^ 4`, and `‖momentEulerProd 2 q‖ → ∞` as `q → (2 ^ (-1))⁻`. -/
theorem momentEulerProd_two_pole_in_inv_sqrt_two_ball :
    (outerRadius 2 : ℂ) ∈ Metric.ball (0 : ℂ) ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      (outerRadius 2 : ℂ) ∉ poleSet 2 ∧
      (1 - (2 : ℂ) ^ 2 * (outerRadius 2 : ℂ) ^ 2 = 0) ∧
      (1 - (4 : ℂ) ^ 2 * (outerRadius 2 : ℂ) ^ 4 = 0) ∧
      Tendsto (fun q : ℝ ↦ ‖momentEulerProd 2 (q : ℂ)‖) (𝓝[<] (outerRadius 2)) atTop :=
  ⟨outerRadius_mem_ball_inv_sqrt_two (by decide), outerRadius_notMem_poleSet (by decide),
    (outerRadius_annihilates_two_and_four 2).1, (outerRadius_annihilates_two_and_four 2).2,
    tendsto_norm_momentEulerProd_outerRadius_atTop (by decide)⟩

end Papers.arxiv_2308_00123
