module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiling Yue, Howard H. Yang, Meng Zhang,
   Nikolaos Pappas, "Age of Information Under Frame Slotted ALOHA-Based Status Updating
   Protocol", arXiv:2303.03895 (v1), https://arxiv.org/abs/2303.03895. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-!
# Conditional Age of Information Under Frame Slotted ALOHA

This module formalizes the conditional Age of Information (AoI) statistics and conditional
transmission power consumption for a discrete-time Frame Slotted ALOHA (FSA) status updating
protocol with frame size `F ≥ 1`, per-frame update probability `η ∈ (0, 1]`, and conditional
transmission success probability `μ ∈ (0, 1]`, under standard Lean axioms.

## Main results

- `conditionalAvgAoI`, `conditionalQuadAoI`: closed-form conditional average and quadratic AoI,
  slotted-ALOHA specializations (`F = 1`), and AM-GM lower bound.
- `integrable_shift_geometric_pow`, `integral_shift_geometric_one`, `integral_shift_geometric_sq`,
  `integral_shift_geometric_cube`: exact moments of the shifted geometric inter-success count.
- `slotUniformMeasure`, `integral_slotUniform_one`, `integral_slotUniform_sq`,
  `variance_slotUniform`: discrete uniform slot selection law on `{1, ..., F}` and its moments.
- `fsaInterUpdate`, `fsaReceptionTime`, `fsaLastUpdate`, `fsaAoI`: discrete-time renewal process
  and AoI sample path.
- `integral_fsaInterUpdate`, `integral_fsaInterUpdate_sq`, `integral_fsaInterUpdate_cube`:
  first three moments of the inter-update interval.
- `conditional_avg_aoi_ae_tendsto`, `conditional_quad_aoi_ae_tendsto`: almost-sure time-average
  and quadratic AoI limits via renewal-reward strong law of large numbers.
- `conditional_tx_power_eq`, `conditional_tx_power_ratio_eq`, `conditional_tx_power_ae_tendsto`:
  conditional transmission power consumption identity and almost-sure limit.
- `exists_fsa_renewal_process`: explicit product-space probability measure inhabiting all
  hypotheses of the conditional AoI and power consumption limit theorems simultaneously.
-/

public section

namespace Papers.arxiv_2303_03895

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Closed-form conditional AoI formulas -/

/-- Closed-form conditional average AoI under Frame Slotted ALOHA with frame size `F`, update
probability `η`, and conditional transmission success probability `μ`. -/
noncomputable def conditionalAvgAoI (F : ℕ) (η μ : ℝ) : ℝ :=
  ((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * (η * μ) + (F : ℝ) / (η * μ) + (1 - (F : ℝ)) / 2

/-- Definitional unfolding of `conditionalAvgAoI`. -/
theorem conditionalAvgAoI_def (F : ℕ) (η μ : ℝ) :
    conditionalAvgAoI F η μ =
      ((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * (η * μ) + (F : ℝ) / (η * μ) + (1 - (F : ℝ)) / 2 := by
  rfl

/-- Closed-form conditional average quadratic AoI under Frame Slotted ALOHA with frame size `F`,
update probability `η`, and conditional transmission success probability `μ`. -/
noncomputable def conditionalQuadAoI (F : ℕ) (η μ : ℝ) : ℝ :=
  2 * (F : ℝ) ^ 2 / (η * μ) ^ 2 - (F : ℝ) * (2 * (F : ℝ) - 1) / (η * μ) +
    ((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * (η * μ) + (F : ℝ) * ((F : ℝ) - 1) / 2

/-- Definitional unfolding of `conditionalQuadAoI`. -/
theorem conditionalQuadAoI_def (F : ℕ) (η μ : ℝ) :
    conditionalQuadAoI F η μ =
      2 * (F : ℝ) ^ 2 / (η * μ) ^ 2 - (F : ℝ) * (2 * (F : ℝ) - 1) / (η * μ) +
        ((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * (η * μ) + (F : ℝ) * ((F : ℝ) - 1) / 2 := by
  rfl

/-- Specialization of conditional average AoI to slotted ALOHA (`F = 1`). -/
theorem conditionalAvgAoI_one (η μ : ℝ) :
    conditionalAvgAoI 1 η μ = 1 / (η * μ) := by
  simp [conditionalAvgAoI]

/-- Specialization of conditional average quadratic AoI to slotted ALOHA (`F = 1`). -/
theorem conditionalQuadAoI_one {η μ : ℝ} (h : η * μ ≠ 0) :
    conditionalQuadAoI 1 η μ = (2 - η * μ) / (η * μ) ^ 2 := by
  have hη : η ≠ 0 := left_ne_zero_of_mul h
  have hμ : μ ≠ 0 := right_ne_zero_of_mul h
  simp only [conditionalQuadAoI, Nat.cast_one]
  field_simp [hη, hμ]
  ring

/-- AM-GM lower bound for the conditional average AoI as a function of frame size `F`. -/
theorem conditionalAvgAoI_ge_amgm {F : ℕ} (hF : 1 ≤ F) {η μ : ℝ} (hη : 0 < η) (hμ : 0 < μ) :
    conditionalAvgAoI F η μ ≥ 2 * Real.sqrt (((F : ℝ) ^ 2 - 1) / 12) + (1 - (F : ℝ)) / 2 := by
  have hF1 : (1 : ℝ) ≤ (F : ℝ) := by exact_mod_cast hF
  have hFpos : (0 : ℝ) < (F : ℝ) := by linarith
  have hp : 0 < η * μ := mul_pos hη hμ
  set a : ℝ := ((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ)) * (η * μ)
  set b : ℝ := (F : ℝ) / (η * μ)
  have ha : 0 ≤ a := mul_nonneg (div_nonneg (by nlinarith) (by positivity)) hp.le
  have hb : 0 ≤ b := div_nonneg hFpos.le hp.le
  have hab : a * b = ((F : ℝ) ^ 2 - 1) / 12 := by
    simp only [a, b]; field_simp [hFpos.ne', hp.ne']
  have hsq : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
  have hamgm : 2 * Real.sqrt (a * b) ≤ a + b := by
    rw [Real.sqrt_mul ha]
    have h1 := Real.sq_sqrt ha
    have h2 := Real.sq_sqrt hb
    nlinarith
  rw [hab] at hamgm
  rw [ge_iff_le, conditionalAvgAoI_def]
  linarith

/-! ### Moments of the shifted geometric distribution -/

/-- Per-frame successful update probability `η * μ` as an element of `unitInterval`. -/
noncomputable def fsaSuccessProb (η μ : ℝ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) : unitInterval :=
  ⟨η * μ, mul_nonneg hη0 hμ0, by nlinarith⟩

/-- Definitional value of `fsaSuccessProb`. -/
theorem fsaSuccessProb_coe (η μ : ℝ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    (fsaSuccessProb η μ hη0 hη1 hμ0 hμ1 : ℝ) = η * μ := by
  rfl

private lemma norm_one_sub_lt_one {p : unitInterval} (hp : p ≠ 0) :
    ‖(1 - (p : ℝ))‖ < 1 := by
  have hp0 : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (fun h ↦ hp (Subtype.ext h.symm))
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr p.2.2)]
  linarith

private lemma tsum_cube_mul_geometric_of_norm_lt_one {r : ℝ} (hr : ‖r‖ < 1) :
    ∑' n : ℕ, (n : ℝ) ^ 3 * r ^ n = r * (1 + 4 * r + r ^ 2) / (1 - r) ^ 4 := by
  have h1r : 1 - r ≠ 0 := by
    have habs : |r| < 1 := by simpa [Real.norm_eq_abs] using hr
    linarith [(abs_lt.mp habs).2]
  rw [tsum_pow_mul_geometric_of_norm_lt_one 3 hr]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  have hs0 : Nat.stirlingSecond 3 0 = 0 := by decide
  have hs1 : Nat.stirlingSecond 3 1 = 1 := by decide
  have hs2 : Nat.stirlingSecond 3 2 = 3 := by decide
  have hs3 : Nat.stirlingSecond 3 3 = 1 := by decide
  rw [hs0, hs1, hs2, hs3]
  norm_num [Nat.factorial]
  field_simp [h1r]
  ring

/-- Every polynomial moment of the shifted geometric variable `n ↦ n + 1` is integrable under
`ProbabilityTheory.geometricMeasure p` when `p ≠ 0`. -/
theorem integrable_shift_geometric_pow {p : unitInterval} (hp : p ≠ 0) (m : ℕ) :
    Integrable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ m) (ProbabilityTheory.geometricMeasure p) := by
  rw [integrable_geometricMeasure_iff hp]
  have hr : ‖(1 - (p : ℝ))‖ < 1 := norm_one_sub_lt_one hp
  have hsum : Summable (fun n : ℕ ↦ ∑ j ∈ Finset.range (m + 1),
      ((m.choose j : ℝ) * (p : ℝ)) * ((n : ℝ) ^ j * (1 - (p : ℝ)) ^ n)) :=
    summable_sum fun j _ ↦ (summable_pow_mul_geometric_of_norm_lt_one j hr).mul_left _
  refine hsum.congr fun n ↦ ?_
  rw [Real.norm_of_nonneg (by positivity), Nat.cast_add, Nat.cast_one, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [one_pow, mul_one]
  ring

/-- First moment of the shifted geometric distribution `X = G + 1`: `E[X] = 1 / p`. -/
theorem integral_shift_geometric_one {p : unitInterval} (hp : p ≠ 0) :
    ∫ n, ((n + 1 : ℕ) : ℝ) ∂ProbabilityTheory.geometricMeasure p = 1 / (p : ℝ) := by
  have hp0 : (p : ℝ) ≠ 0 := fun h ↦ hp (Subtype.ext h)
  have hr : ‖(1 - (p : ℝ))‖ < 1 := norm_one_sub_lt_one hp
  have h0 := (hasSum_geometric_of_norm_lt_one hr).summable
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable
  rw [integral_geometricMeasure hp]
  have hrew : (fun n : ℕ ↦ ((1 - (p : ℝ)) ^ n * (p : ℝ)) • ((n + 1 : ℕ) : ℝ)) =
      fun n : ℕ ↦ (p : ℝ) * ((n : ℝ) * (1 - (p : ℝ)) ^ n + (1 - (p : ℝ)) ^ n) := by
    ext n; simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
  rw [hrew, tsum_mul_left, h1.tsum_add h0,
    tsum_coe_mul_geometric_of_norm_lt_one hr, tsum_geometric_of_norm_lt_one hr,
    show 1 - (1 - (p : ℝ)) = (p : ℝ) by ring]
  field_simp [hp0]
  ring

/-- Second moment of the shifted geometric distribution `X = G + 1`: `E[X^2] = (2 - p) / p^2`. -/
theorem integral_shift_geometric_sq {p : unitInterval} (hp : p ≠ 0) :
    ∫ n, ((n + 1 : ℕ) : ℝ) ^ 2 ∂ProbabilityTheory.geometricMeasure p =
      (2 - (p : ℝ)) / (p : ℝ) ^ 2 := by
  have hp0 : (p : ℝ) ≠ 0 := fun h ↦ hp (Subtype.ext h)
  have hr : ‖(1 - (p : ℝ))‖ < 1 := norm_one_sub_lt_one hp
  have h0 := (hasSum_geometric_of_norm_lt_one hr).summable
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable
  have h2 := (hasSum_sq_mul_geometric_of_norm_lt_one hr).summable
  rw [integral_geometricMeasure hp]
  have hrew : (fun n : ℕ ↦ ((1 - (p : ℝ)) ^ n * (p : ℝ)) • (((n + 1 : ℕ) : ℝ) ^ 2)) =
      fun n : ℕ ↦ (p : ℝ) * ((n : ℝ) ^ 2 * (1 - (p : ℝ)) ^ n +
        (2 * ((n : ℝ) * (1 - (p : ℝ)) ^ n) + (1 - (p : ℝ)) ^ n)) := by
    ext n; simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
  rw [hrew, tsum_mul_left, h2.tsum_add ((h1.mul_left 2).add h0), (h1.mul_left 2).tsum_add h0,
    tsum_mul_left, tsum_sq_mul_geometric_of_norm_lt_one hr,
    tsum_coe_mul_geometric_of_norm_lt_one hr, tsum_geometric_of_norm_lt_one hr,
    show 1 - (1 - (p : ℝ)) = (p : ℝ) by ring]
  field_simp [hp0]
  ring

/-- Third moment of the shifted geometric distribution `X = G + 1`:
`E[X^3] = (p^2 - 6p + 6) / p^3`. -/
theorem integral_shift_geometric_cube {p : unitInterval} (hp : p ≠ 0) :
    ∫ n, ((n + 1 : ℕ) : ℝ) ^ 3 ∂ProbabilityTheory.geometricMeasure p =
      ((p : ℝ) ^ 2 - 6 * (p : ℝ) + 6) / (p : ℝ) ^ 3 := by
  have hp0 : (p : ℝ) ≠ 0 := fun h ↦ hp (Subtype.ext h)
  have hr : ‖(1 - (p : ℝ))‖ < 1 := norm_one_sub_lt_one hp
  have h0 := (hasSum_geometric_of_norm_lt_one hr).summable
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable
  have h2 := (hasSum_sq_mul_geometric_of_norm_lt_one hr).summable
  have h3 := summable_pow_mul_geometric_of_norm_lt_one 3 hr
  rw [integral_geometricMeasure hp]
  have hrew : (fun n : ℕ ↦ ((1 - (p : ℝ)) ^ n * (p : ℝ)) • (((n + 1 : ℕ) : ℝ) ^ 3)) =
      fun n : ℕ ↦ (p : ℝ) * ((n : ℝ) ^ 3 * (1 - (p : ℝ)) ^ n +
        (3 * ((n : ℝ) ^ 2 * (1 - (p : ℝ)) ^ n) +
          (3 * ((n : ℝ) * (1 - (p : ℝ)) ^ n) + (1 - (p : ℝ)) ^ n))) := by
    ext n; simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
  rw [hrew, tsum_mul_left, h3.tsum_add ((h2.mul_left 3).add ((h1.mul_left 3).add h0)),
    (h2.mul_left 3).tsum_add ((h1.mul_left 3).add h0), (h1.mul_left 3).tsum_add h0,
    tsum_mul_left, tsum_mul_left, tsum_cube_mul_geometric_of_norm_lt_one hr,
    tsum_sq_mul_geometric_of_norm_lt_one hr, tsum_coe_mul_geometric_of_norm_lt_one hr,
    tsum_geometric_of_norm_lt_one hr, show 1 - (1 - (p : ℝ)) = (p : ℝ) by ring]
  field_simp [hp0]
  ring

/-! ### Discrete uniform distribution on `{1, ..., F}` -/

/-- Discrete uniform probability measure on the frame slot indices `{1, ..., F}`. -/
noncomputable def slotUniformMeasure (F : ℕ) : Measure ℕ :=
  Measure.uniformOfFinset (Finset.Icc 1 F)

/-- Definitional unfolding of `slotUniformMeasure`. -/
theorem slotUniformMeasure_def (F : ℕ) :
    slotUniformMeasure F = Measure.uniformOfFinset (Finset.Icc 1 F) := by
  rfl

/-- For `F ≥ 1`, `slotUniformMeasure F` is a probability measure. -/
theorem isProbabilityMeasure_slotUniformMeasure {F : ℕ} (hF : 1 ≤ F) :
    IsProbabilityMeasure (slotUniformMeasure F) := by
  constructor
  rw [slotUniformMeasure, Measure.uniformOfFinset_apply]
  have hcard : (Finset.Icc 1 F).card = F := by simp
  have hFne : (F : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show F ≠ 0 by omega)
  simp [hcard, ENNReal.div_self hFne (ENNReal.natCast_ne_top F)]

private lemma ae_mem_Icc_slotUniformMeasure {F : ℕ} :
    ∀ᵐ n ∂slotUniformMeasure F, 1 ≤ n ∧ n ≤ F := by
  rw [ae_iff, slotUniformMeasure, Measure.uniformOfFinset_apply]
  simp

private lemma integrable_slotUniformMeasure {F : ℕ} (hF : 1 ≤ F) (f : ℕ → ℝ) :
    Integrable f (slotUniformMeasure F) := by
  rw [slotUniformMeasure, Measure.uniformOfFinset, integrable_finsetSum_measure]
  intro a _
  have hc : (((Finset.Icc 1 F).card : ℝ≥0∞)⁻¹) ≠ ⊤ := by
    rw [show (Finset.Icc 1 F).card = F by simp, ENNReal.inv_ne_top]
    exact_mod_cast (show F ≠ 0 by omega)
  exact (integrable_dirac (by simp)).smul_measure hc

private lemma integral_slotUniformMeasure {F : ℕ} (hF : 1 ≤ F) (f : ℕ → ℝ) :
    ∫ n, f n ∂slotUniformMeasure F = (∑ n ∈ Finset.Icc 1 F, f n) / (F : ℝ) := by
  have hcard : (Finset.Icc 1 F).card = F := by simp
  have hc : (((Finset.Icc 1 F).card : ℝ≥0∞)⁻¹) ≠ ⊤ := by
    rw [hcard, ENNReal.inv_ne_top]
    exact_mod_cast (show F ≠ 0 by omega)
  rw [slotUniformMeasure, Measure.uniformOfFinset,
    integral_finsetSum_measure fun a _ ↦ (integrable_dirac (by simp)).smul_measure hc]
  simp only [integral_smul_measure, integral_dirac, hcard, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul]

private lemma sum_Icc_id_real (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hset : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp), ih]; push_cast; ring

private lemma sum_Icc_sq_real (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hset : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp), ih]; push_cast; ring

/-- Mean of the discrete uniform slot index on `{1, ..., F}`: `E[N] = (F + 1) / 2`. -/
theorem integral_slotUniform_one {F : ℕ} (hF : 1 ≤ F) :
    ∫ n, (n : ℝ) ∂slotUniformMeasure F = ((F : ℝ) + 1) / 2 := by
  have hFne : (F : ℝ) ≠ 0 := by exact_mod_cast (show F ≠ 0 by omega)
  rw [integral_slotUniformMeasure hF, sum_Icc_id_real]
  field_simp [hFne]

/-- Second moment of the discrete uniform slot index on `{1, ..., F}`:
`E[N^2] = (F + 1)(2F + 1) / 6`. -/
theorem integral_slotUniform_sq {F : ℕ} (hF : 1 ≤ F) :
    ∫ n, (n : ℝ) ^ 2 ∂slotUniformMeasure F = ((F : ℝ) + 1) * (2 * (F : ℝ) + 1) / 6 := by
  have hFne : (F : ℝ) ≠ 0 := by exact_mod_cast (show F ≠ 0 by omega)
  rw [integral_slotUniformMeasure hF, sum_Icc_sq_real]
  field_simp [hFne]

/-- Variance of the discrete uniform slot index on `{1, ..., F}`:
`Var(N) = (F^2 - 1) / 12`. -/
theorem variance_slotUniform {F : ℕ} (hF : 1 ≤ F) :
    (∫ n, (n : ℝ) ^ 2 ∂slotUniformMeasure F) - (∫ n, (n : ℝ) ∂slotUniformMeasure F) ^ 2 =
      ((F : ℝ) ^ 2 - 1) / 12 := by
  rw [integral_slotUniform_sq hF, integral_slotUniform_one hF]
  ring

/-! ### Discrete-time FSA renewal process and AoI sample path -/

/-- Inter-update interval (in time slots) between the `w`-th and `(w + 1)`-th successful packet
receptions, given skipped frame counts `G` and slot indices `N` in `{1, ..., F}`. -/
def fsaInterUpdate (F : ℕ) (G N : ℕ → ℕ) (w : ℕ) : ℕ :=
  F * (G (w + 1) + 1) + N (w + 1) - N w

/-- Definitional unfolding of `fsaInterUpdate`. -/
theorem fsaInterUpdate_def (F : ℕ) (G N : ℕ → ℕ) (w : ℕ) :
    fsaInterUpdate F G N w = F * (G (w + 1) + 1) + N (w + 1) - N w := by
  rfl

/-- Every inter-update interval is strictly positive when slot indices lie in `{1, ..., F}`. -/
theorem fsaInterUpdate_pos {F : ℕ} {G N : ℕ → ℕ} {w : ℕ}
    (hNw : N w ≤ F) (hNsucc : 1 ≤ N (w + 1)) :
    1 ≤ fsaInterUpdate F G N w := by
  rw [fsaInterUpdate_def]
  have hmul : F ≤ F * (G (w + 1) + 1) := Nat.le_mul_of_pos_right F (Nat.succ_pos _)
  omega

/-- Exact real-valued casting of `fsaInterUpdate` without natural-number underflow. -/
theorem fsaInterUpdate_cast_real {F : ℕ} {G N : ℕ → ℕ} {w : ℕ} (hNw : N w ≤ F) :
    (fsaInterUpdate F G N w : ℝ) =
      (F : ℝ) * ((G (w + 1) + 1 : ℕ) : ℝ) + (N (w + 1) : ℝ) - (N w : ℝ) := by
  have hle : N w ≤ F * (G (w + 1) + 1) + N (w + 1) := by
    have hmul : F ≤ F * (G (w + 1) + 1) := Nat.le_mul_of_pos_right F (Nat.succ_pos _)
    omega
  rw [fsaInterUpdate_def, Nat.cast_sub hle]
  push_cast
  ring

/-- Time slot of the `w`-th successful packet reception (`T_0 = N_0`, `T_{w+1} = T_w + I_w`). -/
def fsaReceptionTime (F : ℕ) (G N : ℕ → ℕ) : ℕ → ℕ
  | 0 => N 0
  | w + 1 => fsaReceptionTime F G N w + fsaInterUpdate F G N w

/-- Initial reception time equals the initial slot index `N 0`. -/
@[simp]
theorem fsaReceptionTime_zero (F : ℕ) (G N : ℕ → ℕ) :
    fsaReceptionTime F G N 0 = N 0 := by
  rfl

/-- Recursive step for reception times. -/
@[simp]
theorem fsaReceptionTime_succ (F : ℕ) (G N : ℕ → ℕ) (w : ℕ) :
    fsaReceptionTime F G N (w + 1) = fsaReceptionTime F G N w + fsaInterUpdate F G N w := by
  rfl

/-- Most recent reception time strictly before slot `t` (or `0` before the first reception). -/
def fsaLastUpdate (F : ℕ) (G N : ℕ → ℕ) (t : ℕ) : ℕ :=
  ((Finset.range t).filter (fun w ↦ fsaReceptionTime F G N w < t)).sup
    (fsaReceptionTime F G N)

/-- Definitional unfolding of `fsaLastUpdate`. -/
theorem fsaLastUpdate_def (F : ℕ) (G N : ℕ → ℕ) (t : ℕ) :
    fsaLastUpdate F G N t =
      ((Finset.range t).filter (fun w ↦ fsaReceptionTime F G N w < t)).sup
        (fsaReceptionTime F G N) := by
  rfl

/-- Discrete-time Age of Information sample path `Δ_0(t) = t - G_0(t)`. -/
def fsaAoI (F : ℕ) (G N : ℕ → ℕ) (t : ℕ) : ℕ :=
  t - fsaLastUpdate F G N t

/-- Definitional unfolding of `fsaAoI`. -/
theorem fsaAoI_def (F : ℕ) (G N : ℕ → ℕ) (t : ℕ) :
    fsaAoI F G N t = t - fsaLastUpdate F G N t := by
  rfl

private lemma fsaReceptionTime_eq_add_sum (F : ℕ) (G N : ℕ → ℕ) (W : ℕ) :
    fsaReceptionTime F G N W = N 0 + ∑ w ∈ Finset.range W, fsaInterUpdate F G N w := by
  induction W with
  | zero => simp
  | succ w ih => rw [fsaReceptionTime_succ, ih, Finset.sum_range_succ, add_assoc]

private lemma strictMono_fsaReceptionTime {F : ℕ} {G N : ℕ → ℕ}
    (hN : ∀ w, 1 ≤ N w ∧ N w ≤ F) :
    StrictMono (fsaReceptionTime F G N) := by
  refine strictMono_nat_of_lt_succ fun w ↦ ?_
  have hpos := fsaInterUpdate_pos (G := G) (hN w).2 (hN (w + 1)).1
  rw [fsaReceptionTime_succ]; omega

private lemma lt_fsaReceptionTime {F : ℕ} {G N : ℕ → ℕ}
    (hN : ∀ w, 1 ≤ N w ∧ N w ≤ F) (w : ℕ) :
    w < fsaReceptionTime F G N w := by
  induction w with
  | zero => exact (hN 0).1
  | succ w ih =>
    have hpos := fsaInterUpdate_pos (G := G) (hN w).2 (hN (w + 1)).1
    rw [fsaReceptionTime_succ]; omega

/-- Inside renewal cycle `w` (`T_w < t ≤ T_{w+1}`), the AoI equals `t - T_w`. -/
theorem fsaAoI_eq_sub_of_mem_Ioc {F : ℕ} {G N : ℕ → ℕ}
    (hN : ∀ w, 1 ≤ N w ∧ N w ≤ F) {w t : ℕ}
    (ht : t ∈ Finset.Ioc (fsaReceptionTime F G N w) (fsaReceptionTime F G N (w + 1))) :
    fsaAoI F G N t = t - fsaReceptionTime F G N w := by
  rw [Finset.mem_Ioc] at ht
  have hmono := strictMono_fsaReceptionTime (G := G) hN
  have hlast : fsaLastUpdate F G N t = fsaReceptionTime F G N w := by
    apply le_antisymm
    · refine Finset.sup_le fun k hk ↦ ?_
      rw [Finset.mem_filter] at hk
      exact hmono.monotone (Nat.lt_succ_iff.mp (hmono.lt_iff_lt.mp (lt_of_lt_of_le hk.2 ht.2)))
    · refine Finset.le_sup (f := fsaReceptionTime F G N) ?_
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_trans (lt_fsaReceptionTime hN w) ht.1, ht.1⟩
  rw [fsaAoI_def, hlast]

private lemma sum_Ioc_sub_eq_sum_Icc (a d : ℕ) (φ : ℕ → ℝ) :
    ∑ t ∈ Finset.Ioc a (a + d), φ (t - a) = ∑ k ∈ Finset.Icc 1 d, φ k := by
  refine Finset.sum_nbij (fun t ↦ t - a) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro t ht; rw [Finset.mem_Ioc] at ht; rw [Finset.mem_Icc]; omega
  · intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_coe, Finset.mem_Ioc] at ht₁ ht₂
    dsimp only at heq
    omega
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_Icc] at hk
    refine ⟨a + k, ?_, by dsimp only; omega⟩
    rw [Finset.mem_coe, Finset.mem_Ioc]; omega

/-- Exact AoI area over renewal cycle `w`: `∑_{t ∈ (T_w, T_{w+1}]} Δ_0(t) = I_w (I_w + 1) / 2`. -/
theorem sum_fsaAoI_cycle {F : ℕ} {G N : ℕ → ℕ} (hN : ∀ w, 1 ≤ N w ∧ N w ≤ F) (w : ℕ) :
    ∑ t ∈ Finset.Ioc (fsaReceptionTime F G N w) (fsaReceptionTime F G N (w + 1)),
        (fsaAoI F G N t : ℝ) =
      (fsaInterUpdate F G N w : ℝ) * ((fsaInterUpdate F G N w : ℝ) + 1) / 2 := by
  have hcongr :
      ∑ t ∈ Finset.Ioc (fsaReceptionTime F G N w) (fsaReceptionTime F G N (w + 1)),
          (fsaAoI F G N t : ℝ) =
        ∑ t ∈ Finset.Ioc (fsaReceptionTime F G N w) (fsaReceptionTime F G N (w + 1)),
          ((t - fsaReceptionTime F G N w : ℕ) : ℝ) :=
    Finset.sum_congr rfl fun t ht ↦ by rw [fsaAoI_eq_sub_of_mem_Ioc hN ht]
  rw [hcongr, fsaReceptionTime_succ, sum_Ioc_sub_eq_sum_Icc _ _ (fun k ↦ (k : ℝ)),
    sum_Icc_id_real]

/-- Exact quadratic AoI sum over renewal cycle `w`:
`∑_{t ∈ (T_w, T_{w+1}]} Δ_0(t)^2 = I_w (I_w + 1) (2 I_w + 1) / 6`. -/
theorem sum_fsaAoI_sq_cycle {F : ℕ} {G N : ℕ → ℕ} (hN : ∀ w, 1 ≤ N w ∧ N w ≤ F) (w : ℕ) :
    ∑ t ∈ Finset.Ioc (fsaReceptionTime F G N w) (fsaReceptionTime F G N (w + 1)),
        (fsaAoI F G N t : ℝ) ^ 2 =
      (fsaInterUpdate F G N w : ℝ) * ((fsaInterUpdate F G N w : ℝ) + 1) *
        (2 * (fsaInterUpdate F G N w : ℝ) + 1) / 6 := by
  have hcongr :
      ∑ t ∈ Finset.Ioc (fsaReceptionTime F G N w) (fsaReceptionTime F G N (w + 1)),
          (fsaAoI F G N t : ℝ) ^ 2 =
        ∑ t ∈ Finset.Ioc (fsaReceptionTime F G N w) (fsaReceptionTime F G N (w + 1)),
          ((t - fsaReceptionTime F G N w : ℕ) : ℝ) ^ 2 :=
    Finset.sum_congr rfl fun t ht ↦ by rw [fsaAoI_eq_sub_of_mem_Ioc hN ht]
  rw [hcongr, fsaReceptionTime_succ, sum_Ioc_sub_eq_sum_Icc _ _ (fun k ↦ (k : ℝ) ^ 2),
    sum_Icc_sq_real]

private lemma sum_Icc_fsaReceptionTime {F : ℕ} {G N : ℕ → ℕ}
    (hN : ∀ w, 1 ≤ N w ∧ N w ≤ F) (f : ℕ → ℝ) (W : ℕ) :
    ∑ t ∈ Finset.Icc 1 (fsaReceptionTime F G N W), f t =
      (∑ t ∈ Finset.Icc 1 (fsaReceptionTime F G N 0), f t) +
        ∑ w ∈ Finset.range W,
          ∑ t ∈ Finset.Ioc (fsaReceptionTime F G N w) (fsaReceptionTime F G N (w + 1)), f t := by
  induction W with
  | zero => simp
  | succ w ih =>
    have hmono := strictMono_fsaReceptionTime (G := G) hN
    have h0le : 1 ≤ fsaReceptionTime F G N w :=
      le_trans (hN 0).1 (hmono.monotone (Nat.zero_le w))
    have hle : fsaReceptionTime F G N w ≤ fsaReceptionTime F G N (w + 1) :=
      (hmono (Nat.lt_succ_self w)).le
    have hdisj : Disjoint (Finset.Icc 1 (fsaReceptionTime F G N w))
        (Finset.Ioc (fsaReceptionTime F G N w) (fsaReceptionTime F G N (w + 1))) := by
      rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_Icc] at h1
      rw [Finset.mem_Ioc] at h2; omega
    have hunion : Finset.Icc 1 (fsaReceptionTime F G N (w + 1)) =
        Finset.Icc 1 (fsaReceptionTime F G N w) ∪
          Finset.Ioc (fsaReceptionTime F G N w) (fsaReceptionTime F G N (w + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    rw [hunion, Finset.sum_union hdisj, ih, Finset.sum_range_succ, add_assoc]

/-! ### Exact moments of the inter-update interval -/

private noncomputable abbrev fsaStepLaw (F : ℕ) (p : unitInterval) : Measure (ℕ × ℕ) :=
  (ProbabilityTheory.geometricMeasure p).prod (slotUniformMeasure F)

private noncomputable abbrev fsaPairLaw (F : ℕ) (p : unitInterval) :
    Measure ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (fsaStepLaw F p).prod (fsaStepLaw F p)

private def pairInterUpdate (F : ℕ) (z : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  F * (z.2.1 + 1) + z.2.2 - z.1.2

private def pairInterUpdateReal (F : ℕ) (z : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
  (F : ℝ) * ((z.2.1 + 1 : ℕ) : ℝ) + (z.2.2 : ℝ) - (z.1.2 : ℝ)

private lemma ae_slot_pairLaw {F : ℕ} (hF : 1 ≤ F) {p : unitInterval} :
    ∀ᵐ z ∂fsaPairLaw F p, (1 ≤ z.1.2 ∧ z.1.2 ≤ F) ∧ (1 ≤ z.2.2 ∧ z.2.2 ≤ F) := by
  have : IsProbabilityMeasure (slotUniformMeasure F) :=
    isProbabilityMeasure_slotUniformMeasure hF
  have hstep : ∀ᵐ x ∂fsaStepLaw F p, 1 ≤ x.2 ∧ x.2 ≤ F := by
    have hmp := measurePreserving_snd
      (μ := ProbabilityTheory.geometricMeasure p) (ν := slotUniformMeasure F)
    exact (hmp.hasLaw.ae_iff (by fun_prop)).mpr ae_mem_Icc_slotUniformMeasure
  have h1 : ∀ᵐ z ∂fsaPairLaw F p, 1 ≤ z.1.2 ∧ z.1.2 ≤ F :=
    ((measurePreserving_fst (μ := fsaStepLaw F p) (ν := fsaStepLaw F p)).hasLaw.ae_iff
      (by fun_prop)).mpr hstep
  have h2 : ∀ᵐ z ∂fsaPairLaw F p, 1 ≤ z.2.2 ∧ z.2.2 ≤ F :=
    ((measurePreserving_snd (μ := fsaStepLaw F p) (ν := fsaStepLaw F p)).hasLaw.ae_iff
      (by fun_prop)).mpr hstep
  filter_upwards [h1, h2] with z hz1 hz2
  exact ⟨hz1, hz2⟩

private lemma pairInterUpdate_ae_eq {F : ℕ} (hF : 1 ≤ F) {p : unitInterval} :
    (fun z ↦ (pairInterUpdate F z : ℝ)) =ᵐ[fsaPairLaw F p] pairInterUpdateReal F := by
  filter_upwards [ae_slot_pairLaw (F := F) hF (p := p)] with z hz
  have hmul : F ≤ F * (z.2.1 + 1) := Nat.le_mul_of_pos_right F (Nat.succ_pos _)
  have hle : z.1.2 ≤ F * (z.2.1 + 1) + z.2.2 := by omega
  rw [pairInterUpdate, pairInterUpdateReal, Nat.cast_sub hle]
  push_cast
  ring

private lemma integrable_monomial_pair {F : ℕ} (hF : 1 ≤ F) {p : unitInterval} (hp : p ≠ 0)
    (a b c : ℕ) :
    Integrable
      (fun z : (ℕ × ℕ) × (ℕ × ℕ) ↦
        ((z.2.1 + 1 : ℕ) : ℝ) ^ a * (z.2.2 : ℝ) ^ b * (z.1.2 : ℝ) ^ c)
      (fsaPairLaw F p) := by
  have : IsProbabilityMeasure (slotUniformMeasure F) :=
    isProbabilityMeasure_slotUniformMeasure hF
  have h1 : Integrable (fun x : ℕ × ℕ ↦ (1 : ℝ) * (x.2 : ℝ) ^ c) (fsaStepLaw F p) :=
    (integrable_const (μ := ProbabilityTheory.geometricMeasure p) (1 : ℝ)).mul_prod
      (integrable_slotUniformMeasure hF fun n : ℕ ↦ (n : ℝ) ^ c)
  have h2 : Integrable (fun x : ℕ × ℕ ↦ ((x.1 + 1 : ℕ) : ℝ) ^ a * (x.2 : ℝ) ^ b)
      (fsaStepLaw F p) :=
    (integrable_shift_geometric_pow hp a).mul_prod
      (integrable_slotUniformMeasure hF fun n : ℕ ↦ (n : ℝ) ^ b)
  exact (h1.mul_prod h2).congr (Filter.Eventually.of_forall fun z ↦ by ring)

private lemma integral_monomial_pair {F : ℕ} (hF : 1 ≤ F) {p : unitInterval} (a b c : ℕ) :
    ∫ z : (ℕ × ℕ) × (ℕ × ℕ),
        ((z.2.1 + 1 : ℕ) : ℝ) ^ a * (z.2.2 : ℝ) ^ b * (z.1.2 : ℝ) ^ c ∂fsaPairLaw F p =
      (∫ g, ((g + 1 : ℕ) : ℝ) ^ a ∂ProbabilityTheory.geometricMeasure p) *
        (∫ n, (n : ℝ) ^ b ∂slotUniformMeasure F) *
        (∫ n, (n : ℝ) ^ c ∂slotUniformMeasure F) := by
  have : IsProbabilityMeasure (slotUniformMeasure F) :=
    isProbabilityMeasure_slotUniformMeasure hF
  have hrew : (fun z : (ℕ × ℕ) × (ℕ × ℕ) ↦
      ((z.2.1 + 1 : ℕ) : ℝ) ^ a * (z.2.2 : ℝ) ^ b * (z.1.2 : ℝ) ^ c) =
      fun z ↦ ((1 : ℝ) * (z.1.2 : ℝ) ^ c) *
        (((z.2.1 + 1 : ℕ) : ℝ) ^ a * (z.2.2 : ℝ) ^ b) := by
    ext z; ring
  rw [hrew,
    integral_prod_mul (μ := fsaStepLaw F p) (ν := fsaStepLaw F p)
      (fun x : ℕ × ℕ ↦ (1 : ℝ) * (x.2 : ℝ) ^ c)
      (fun y : ℕ × ℕ ↦ ((y.1 + 1 : ℕ) : ℝ) ^ a * (y.2 : ℝ) ^ b),
    integral_prod_mul (μ := ProbabilityTheory.geometricMeasure p) (ν := slotUniformMeasure F)
      (fun _ : ℕ ↦ (1 : ℝ)) (fun n : ℕ ↦ (n : ℝ) ^ c),
    integral_prod_mul (μ := ProbabilityTheory.geometricMeasure p) (ν := slotUniformMeasure F)
      (fun g : ℕ ↦ ((g + 1 : ℕ) : ℝ) ^ a) (fun n : ℕ ↦ (n : ℝ) ^ b)]
  simp only [integral_const, probReal_univ, one_smul]
  ring

private lemma integrable_pairInterUpdate_pow {F : ℕ} (hF : 1 ≤ F) {p : unitInterval} (hp : p ≠ 0)
    (m : ℕ) :
    Integrable (fun z ↦ (pairInterUpdate F z : ℝ) ^ m) (fsaPairLaw F p) := by
  have : IsProbabilityMeasure (slotUniformMeasure F) :=
    isProbabilityMeasure_slotUniformMeasure hF
  have hdom : Integrable
      (fun z : (ℕ × ℕ) × (ℕ × ℕ) ↦ (2 * (F : ℝ)) ^ m * ((z.2.1 + 1 : ℕ) : ℝ) ^ m)
      (fsaPairLaw F p) := by
    have hm := (integrable_monomial_pair hF hp m 0 0).const_mul ((2 * (F : ℝ)) ^ m)
    exact hm.congr (Filter.Eventually.of_forall fun z ↦ by simp)
  refine hdom.mono' (measurable_of_countable _).aestronglyMeasurable ?_
  filter_upwards [ae_slot_pairLaw (F := F) hF (p := p)] with z hz
  rw [Real.norm_of_nonneg (by positivity)]
  have hle : (pairInterUpdate F z : ℝ) ≤ (2 * (F : ℝ)) * ((z.2.1 + 1 : ℕ) : ℝ) := by
    have hnat : pairInterUpdate F z ≤ 2 * F * (z.2.1 + 1) := by
      rw [pairInterUpdate]
      have h1 : z.2.2 ≤ F * (z.2.1 + 1) :=
        le_trans hz.2.2 (Nat.le_mul_of_pos_right F (Nat.succ_pos _))
      have h2 : 2 * F * (z.2.1 + 1) = F * (z.2.1 + 1) + F * (z.2.1 + 1) := by ring
      omega
    exact_mod_cast hnat
  calc (pairInterUpdate F z : ℝ) ^ m
      ≤ ((2 * (F : ℝ)) * ((z.2.1 + 1 : ℕ) : ℝ)) ^ m :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hle m
    _ = (2 * (F : ℝ)) ^ m * ((z.2.1 + 1 : ℕ) : ℝ) ^ m := mul_pow _ _ m

private lemma int_add {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x + g x) μ :=
  hf.add hg

private lemma int_sub {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x - g x) μ :=
  hf.sub hg

private lemma hasLaw_consecutive_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℕ} (hF : 1 ≤ F) {p : unitInterval} {G N : ℕ → Ω → ℕ}
    (hIndep : iIndepFun (fun w ω ↦ (G w ω, N w ω)) P)
    (hLaw : ∀ w, HasLaw (fun ω ↦ (G w ω, N w ω)) (fsaStepLaw F p) P) (w : ℕ) :
    HasLaw (fun ω ↦ ((G w ω, N w ω), (G (w + 1) ω, N (w + 1) ω))) (fsaPairLaw F p) P := by
  have : IsProbabilityMeasure (slotUniformMeasure F) :=
    isProbabilityMeasure_slotUniformMeasure hF
  exact (hIndep.indepFun (Nat.ne_of_lt (Nat.lt_succ_self w))).hasLaw_prod (hLaw w) (hLaw (w + 1))

private lemma integral_pairInterUpdate_one {F : ℕ} (hF : 1 ≤ F) {p : unitInterval} (hp : p ≠ 0) :
    ∫ z, (pairInterUpdate F z : ℝ) ∂fsaPairLaw F p = (F : ℝ) / (p : ℝ) := by
  have : IsProbabilityMeasure (slotUniformMeasure F) :=
    isProbabilityMeasure_slotUniformMeasure hF
  rw [integral_congr_ae (pairInterUpdate_ae_eq hF)]
  have hM := fun a b c ↦ integrable_monomial_pair hF hp a b c
  have hI := fun a b c ↦ integral_monomial_pair hF (p := p) a b c
  have hrew : ∀ z, pairInterUpdateReal F z =
      (F : ℝ) * (((z.2.1 + 1 : ℕ) : ℝ) ^ 1 * (z.2.2 : ℝ) ^ 0 * (z.1.2 : ℝ) ^ 0) +
        ((z.2.1 + 1 : ℕ) : ℝ) ^ 0 * (z.2.2 : ℝ) ^ 1 * (z.1.2 : ℝ) ^ 0 -
        ((z.2.1 + 1 : ℕ) : ℝ) ^ 0 * (z.2.2 : ℝ) ^ 0 * (z.1.2 : ℝ) ^ 1 :=
    fun z ↦ by simp [pairInterUpdateReal]
  simp_rw [hrew]
  rw [integral_sub (int_add ((hM 1 0 0).const_mul _) (hM 0 1 0)) (hM 0 0 1),
    integral_add ((hM 1 0 0).const_mul _) (hM 0 1 0), integral_const_mul,
    hI 1 0 0, hI 0 1 0, hI 0 0 1]
  simp only [pow_zero, pow_one, integral_const, probReal_univ, one_smul,
    integral_shift_geometric_one hp]
  ring

private lemma integral_pairInterUpdate_sq {F : ℕ} (hF : 1 ≤ F) {p : unitInterval} (hp : p ≠ 0) :
    ∫ z, (pairInterUpdate F z : ℝ) ^ 2 ∂fsaPairLaw F p =
      (F : ℝ) ^ 2 * (2 - (p : ℝ)) / (p : ℝ) ^ 2 + ((F : ℝ) ^ 2 - 1) / 6 := by
  have : IsProbabilityMeasure (slotUniformMeasure F) :=
    isProbabilityMeasure_slotUniformMeasure hF
  have hae : (fun z ↦ (pairInterUpdate F z : ℝ) ^ 2) =ᵐ[fsaPairLaw F p]
      (fun z ↦ (pairInterUpdateReal F z) ^ 2) := by
    filter_upwards [pairInterUpdate_ae_eq (F := F) hF (p := p)] with z hz; rw [hz]
  rw [integral_congr_ae hae]
  have hM := fun a b c ↦ integrable_monomial_pair hF hp a b c
  have hI := fun a b c ↦ integral_monomial_pair hF (p := p) a b c
  have hrew : ∀ z, pairInterUpdateReal F z ^ 2 =
      (F : ℝ) ^ 2 * (((z.2.1 + 1 : ℕ) : ℝ) ^ 2 * (z.2.2 : ℝ) ^ 0 * (z.1.2 : ℝ) ^ 0) +
      (2 * (F : ℝ)) * (((z.2.1 + 1 : ℕ) : ℝ) ^ 1 * (z.2.2 : ℝ) ^ 1 * (z.1.2 : ℝ) ^ 0) -
      (2 * (F : ℝ)) * (((z.2.1 + 1 : ℕ) : ℝ) ^ 1 * (z.2.2 : ℝ) ^ 0 * (z.1.2 : ℝ) ^ 1) +
      ((z.2.1 + 1 : ℕ) : ℝ) ^ 0 * (z.2.2 : ℝ) ^ 2 * (z.1.2 : ℝ) ^ 0 -
      (2 : ℝ) * (((z.2.1 + 1 : ℕ) : ℝ) ^ 0 * (z.2.2 : ℝ) ^ 1 * (z.1.2 : ℝ) ^ 1) +
      ((z.2.1 + 1 : ℕ) : ℝ) ^ 0 * (z.2.2 : ℝ) ^ 0 * (z.1.2 : ℝ) ^ 2 := by
    intro z; simp only [pairInterUpdateReal, pow_zero, pow_one, one_mul, mul_one]; ring
  simp_rw [hrew]
  have h1 := int_add ((hM 2 0 0).const_mul ((F : ℝ) ^ 2)) ((hM 1 1 0).const_mul (2 * (F : ℝ)))
  have h2 := int_sub h1 ((hM 1 0 1).const_mul (2 * (F : ℝ)))
  have h3 := int_add h2 (hM 0 2 0)
  have h4 := int_sub h3 ((hM 0 1 1).const_mul 2)
  rw [integral_add h4 (hM 0 0 2), integral_sub h3 ((hM 0 1 1).const_mul 2),
    integral_add h2 (hM 0 2 0), integral_sub h1 ((hM 1 0 1).const_mul _),
    integral_add ((hM 2 0 0).const_mul _) ((hM 1 1 0).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hI 2 0 0, hI 1 1 0, hI 1 0 1, hI 0 2 0, hI 0 1 1, hI 0 0 2]
  simp only [pow_zero, pow_one, integral_const, probReal_univ, one_smul,
    integral_shift_geometric_sq hp, integral_slotUniform_sq hF, integral_slotUniform_one hF]
  ring

private lemma integral_pairInterUpdate_cube {F : ℕ} (hF : 1 ≤ F) {p : unitInterval} (hp : p ≠ 0) :
    ∫ z, (pairInterUpdate F z : ℝ) ^ 3 ∂fsaPairLaw F p =
      (F : ℝ) ^ 3 * ((p : ℝ) ^ 2 - 6 * (p : ℝ) + 6) / (p : ℝ) ^ 3 +
        (F : ℝ) * ((F : ℝ) ^ 2 - 1) / (2 * (p : ℝ)) := by
  have : IsProbabilityMeasure (slotUniformMeasure F) :=
    isProbabilityMeasure_slotUniformMeasure hF
  have hae : (fun z ↦ (pairInterUpdate F z : ℝ) ^ 3) =ᵐ[fsaPairLaw F p]
      (fun z ↦ (pairInterUpdateReal F z) ^ 3) := by
    filter_upwards [pairInterUpdate_ae_eq (F := F) hF (p := p)] with z hz; rw [hz]
  rw [integral_congr_ae hae]
  have hM := fun a b c ↦ integrable_monomial_pair hF hp a b c
  have hI := fun a b c ↦ integral_monomial_pair hF (p := p) a b c
  have hrew : ∀ z, pairInterUpdateReal F z ^ 3 =
      (F : ℝ) ^ 3 * (((z.2.1 + 1 : ℕ) : ℝ) ^ 3 * (z.2.2 : ℝ) ^ 0 * (z.1.2 : ℝ) ^ 0) +
      (3 * (F : ℝ) ^ 2) * (((z.2.1 + 1 : ℕ) : ℝ) ^ 2 * (z.2.2 : ℝ) ^ 1 * (z.1.2 : ℝ) ^ 0) -
      (3 * (F : ℝ) ^ 2) * (((z.2.1 + 1 : ℕ) : ℝ) ^ 2 * (z.2.2 : ℝ) ^ 0 * (z.1.2 : ℝ) ^ 1) +
      (3 * (F : ℝ)) * (((z.2.1 + 1 : ℕ) : ℝ) ^ 1 * (z.2.2 : ℝ) ^ 2 * (z.1.2 : ℝ) ^ 0) -
      (6 * (F : ℝ)) * (((z.2.1 + 1 : ℕ) : ℝ) ^ 1 * (z.2.2 : ℝ) ^ 1 * (z.1.2 : ℝ) ^ 1) +
      (3 * (F : ℝ)) * (((z.2.1 + 1 : ℕ) : ℝ) ^ 1 * (z.2.2 : ℝ) ^ 0 * (z.1.2 : ℝ) ^ 2) +
      ((z.2.1 + 1 : ℕ) : ℝ) ^ 0 * (z.2.2 : ℝ) ^ 3 * (z.1.2 : ℝ) ^ 0 -
      (3 : ℝ) * (((z.2.1 + 1 : ℕ) : ℝ) ^ 0 * (z.2.2 : ℝ) ^ 2 * (z.1.2 : ℝ) ^ 1) +
      (3 : ℝ) * (((z.2.1 + 1 : ℕ) : ℝ) ^ 0 * (z.2.2 : ℝ) ^ 1 * (z.1.2 : ℝ) ^ 2) -
      ((z.2.1 + 1 : ℕ) : ℝ) ^ 0 * (z.2.2 : ℝ) ^ 0 * (z.1.2 : ℝ) ^ 3 := by
    intro z; simp only [pairInterUpdateReal, pow_zero, pow_one, one_mul, mul_one]; ring
  simp_rw [hrew]
  have h1 := int_add ((hM 3 0 0).const_mul ((F : ℝ) ^ 3)) ((hM 2 1 0).const_mul (3 * (F : ℝ) ^ 2))
  have h2 := int_sub h1 ((hM 2 0 1).const_mul (3 * (F : ℝ) ^ 2))
  have h3 := int_add h2 ((hM 1 2 0).const_mul (3 * (F : ℝ)))
  have h4 := int_sub h3 ((hM 1 1 1).const_mul (6 * (F : ℝ)))
  have h5 := int_add h4 ((hM 1 0 2).const_mul (3 * (F : ℝ)))
  have h6 := int_add h5 (hM 0 3 0)
  have h7 := int_sub h6 ((hM 0 2 1).const_mul 3)
  have h8 := int_add h7 ((hM 0 1 2).const_mul 3)
  rw [integral_sub h8 (hM 0 0 3), integral_add h7 ((hM 0 1 2).const_mul 3),
    integral_sub h6 ((hM 0 2 1).const_mul 3), integral_add h5 (hM 0 3 0),
    integral_add h4 ((hM 1 0 2).const_mul _), integral_sub h3 ((hM 1 1 1).const_mul _),
    integral_add h2 ((hM 1 2 0).const_mul _), integral_sub h1 ((hM 2 0 1).const_mul _),
    integral_add ((hM 3 0 0).const_mul _) ((hM 2 1 0).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hI 3 0 0, hI 2 1 0, hI 2 0 1, hI 1 2 0, hI 1 1 1, hI 1 0 2, hI 0 3 0,
    hI 0 2 1, hI 0 1 2, hI 0 0 3]
  simp only [pow_zero, pow_one, integral_const, probReal_univ, one_smul,
    integral_shift_geometric_cube hp, integral_shift_geometric_one hp,
    integral_slotUniform_sq hF, integral_slotUniform_one hF]
  ring

/-- First moment of the inter-update interval: `E[I_w] = F / (η μ)`. -/
theorem integral_fsaInterUpdate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℕ} (hF : 1 ≤ F) {η μ : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) {G N : ℕ → Ω → ℕ}
    (hIndep : iIndepFun (fun w ω ↦ (G w ω, N w ω)) P)
    (hLaw : ∀ w, HasLaw (fun ω ↦ (G w ω, N w ω))
      ((ProbabilityTheory.geometricMeasure (fsaSuccessProb η μ hη0.le hη1 hμ0.le hμ1)).prod
        (slotUniformMeasure F)) P) (w : ℕ) :
    ∫ ω, (fsaInterUpdate F (fun k ↦ G k ω) (fun k ↦ N k ω) w : ℝ) ∂P = (F : ℝ) / (η * μ) := by
  have hp : fsaSuccessProb η μ hη0.le hη1 hμ0.le hμ1 ≠ 0 :=
    fun h ↦ (mul_pos hη0 hμ0).ne' (congrArg Subtype.val h)
  have hcomp := (hasLaw_consecutive_pair hF hIndep hLaw w).integral_comp
    (f := fun z ↦ (pairInterUpdate F z : ℝ)) (measurable_of_countable _).aestronglyMeasurable
  simpa [Function.comp_def, fsaInterUpdate, pairInterUpdate, fsaSuccessProb] using
    hcomp.trans (integral_pairInterUpdate_one hF hp)

/-- Second moment of the inter-update interval:
`E[I_w^2] = F^2 (2 - η μ) / (η μ)^2 + (F^2 - 1) / 6`. -/
theorem integral_fsaInterUpdate_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℕ} (hF : 1 ≤ F) {η μ : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) {G N : ℕ → Ω → ℕ}
    (hIndep : iIndepFun (fun w ω ↦ (G w ω, N w ω)) P)
    (hLaw : ∀ w, HasLaw (fun ω ↦ (G w ω, N w ω))
      ((ProbabilityTheory.geometricMeasure (fsaSuccessProb η μ hη0.le hη1 hμ0.le hμ1)).prod
        (slotUniformMeasure F)) P) (w : ℕ) :
    ∫ ω, (fsaInterUpdate F (fun k ↦ G k ω) (fun k ↦ N k ω) w : ℝ) ^ 2 ∂P =
      (F : ℝ) ^ 2 * (2 - η * μ) / (η * μ) ^ 2 + ((F : ℝ) ^ 2 - 1) / 6 := by
  have hp : fsaSuccessProb η μ hη0.le hη1 hμ0.le hμ1 ≠ 0 :=
    fun h ↦ (mul_pos hη0 hμ0).ne' (congrArg Subtype.val h)
  have hcomp := (hasLaw_consecutive_pair hF hIndep hLaw w).integral_comp
    (f := fun z ↦ (pairInterUpdate F z : ℝ) ^ 2) (measurable_of_countable _).aestronglyMeasurable
  simpa [Function.comp_def, fsaInterUpdate, pairInterUpdate, fsaSuccessProb] using
    hcomp.trans (integral_pairInterUpdate_sq hF hp)

/-- Third moment of the inter-update interval:
`E[I_w^3] = F^3 ((η μ)^2 - 6 η μ + 6) / (η μ)^3 + F (F^2 - 1) / (2 η μ)`. -/
theorem integral_fsaInterUpdate_cube {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℕ} (hF : 1 ≤ F) {η μ : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) {G N : ℕ → Ω → ℕ}
    (hIndep : iIndepFun (fun w ω ↦ (G w ω, N w ω)) P)
    (hLaw : ∀ w, HasLaw (fun ω ↦ (G w ω, N w ω))
      ((ProbabilityTheory.geometricMeasure (fsaSuccessProb η μ hη0.le hη1 hμ0.le hμ1)).prod
        (slotUniformMeasure F)) P) (w : ℕ) :
    ∫ ω, (fsaInterUpdate F (fun k ↦ G k ω) (fun k ↦ N k ω) w : ℝ) ^ 3 ∂P =
      (F : ℝ) ^ 3 * ((η * μ) ^ 2 - 6 * (η * μ) + 6) / (η * μ) ^ 3 +
        (F : ℝ) * ((F : ℝ) ^ 2 - 1) / (2 * (η * μ)) := by
  have hp : fsaSuccessProb η μ hη0.le hη1 hμ0.le hμ1 ≠ 0 :=
    fun h ↦ (mul_pos hη0 hμ0).ne' (congrArg Subtype.val h)
  have hcomp := (hasLaw_consecutive_pair hF hIndep hLaw w).integral_comp
    (f := fun z ↦ (pairInterUpdate F z : ℝ) ^ 3) (measurable_of_countable _).aestronglyMeasurable
  simpa [Function.comp_def, fsaInterUpdate, pairInterUpdate, fsaSuccessProb] using
    hcomp.trans (integral_pairInterUpdate_cube hF hp)

/-! ### Renewal-reward strong law of large numbers -/

private lemma sum_range_two_mul (a : ℕ → ℝ) (m : ℕ) :
    ∑ w ∈ Finset.range (2 * m), a w =
      (∑ k ∈ Finset.range m, a (2 * k)) + ∑ k ∈ Finset.range m, a (2 * k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

private lemma tendsto_inv_nat_zero :
    Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_cesaro_of_even_odd {a : ℕ → ℝ} {L : ℝ}
    (heven : Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range m, a (2 * k)) / (m : ℝ)) atTop (𝓝 L))
    (hodd : Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range m, a (2 * k + 1)) / (m : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun W : ℕ ↦ (∑ w ∈ Finset.range W, a w) / (W : ℝ)) atTop (𝓝 L) := by
  have h2m : Tendsto (fun m : ℕ ↦ (∑ w ∈ Finset.range (2 * m), a w) / ((2 * m : ℕ) : ℝ))
      atTop (𝓝 L) := by
    have hlim := (heven.add hodd).div_const 2
    rw [show (L + L) / 2 = L by ring] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    rw [sum_range_two_mul]; push_cast; field_simp [hm0]
  have h2m1 : Tendsto (fun m : ℕ ↦ (∑ w ∈ Finset.range (2 * m + 1), a w) / ((2 * m + 1 : ℕ) : ℝ))
      atTop (𝓝 L) := by
    have hcoeff1 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ))
        atTop (𝓝 (1 / 2 : ℝ)) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ)).add tendsto_inv_nat_zero).div
        (tendsto_const_nhds (x := (2 : ℝ)).add tendsto_inv_nat_zero) (by norm_num)
      rw [show (1 + (0 : ℝ)) / (2 + 0) = 1 / 2 by norm_num] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      simp only [Pi.div_apply]; push_cast; field_simp [hm0]
    have hcoeff2 : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((2 * m + 1 : ℕ) : ℝ))
        atTop (𝓝 (1 / 2 : ℝ)) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).div
        (tendsto_const_nhds (x := (2 : ℝ)).add tendsto_inv_nat_zero) (by norm_num)
      rw [show (1 : ℝ) / (2 + 0) = 1 / 2 by norm_num] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      simp only [Pi.div_apply]; push_cast; field_simp [hm0]
    have hlim := (hcoeff1.mul (heven.comp (tendsto_add_atTop_nat 1))).add (hcoeff2.mul hodd)
    rw [show (1 / 2 : ℝ) * L + 1 / 2 * L = L by ring] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    simp only [Function.comp_apply]
    rw [Finset.sum_range_succ (n := 2 * m), sum_range_two_mul, Finset.sum_range_succ (n := m)]
    field_simp [hm0, hm1]
    ring
  rw [Metric.tendsto_atTop] at h2m h2m1 ⊢
  intro ε hε
  obtain ⟨N1, hN1⟩ := h2m ε hε
  obtain ⟨N2, hN2⟩ := h2m1 ε hε
  refine ⟨2 * max N1 N2, fun W hW ↦ ?_⟩
  rcases Nat.even_or_odd' W with ⟨m, rfl | rfl⟩
  · exact hN1 m (by omega)
  · exact hN2 m (by omega)

private lemma slln_pairInterUpdate_fn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℕ} (hF : 1 ≤ F) {p : unitInterval} {G N : ℕ → Ω → ℕ}
    (hIndep : iIndepFun (fun w ω ↦ (G w ω, N w ω)) P)
    (hLaw : ∀ w, HasLaw (fun ω ↦ (G w ω, N w ω)) (fsaStepLaw F p) P)
    (φ : ℕ → ℝ) (hint : Integrable (fun z ↦ φ (pairInterUpdate F z)) (fsaPairLaw F p)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun W : ℕ ↦
        (∑ w ∈ Finset.range W, φ (fsaInterUpdate F (fun k ↦ G k ω) (fun k ↦ N k ω) w)) / (W : ℝ))
      atTop (𝓝 (∫ z, φ (pairInterUpdate F z) ∂fsaPairLaw F p)) := by
  let g : (ℕ × ℕ) × (ℕ × ℕ) → ℝ := fun z ↦ φ (pairInterUpdate F z)
  have hg : Measurable g := measurable_of_countable g
  let Y : ℕ → Ω → ℝ := fun w ω ↦ φ (fsaInterUpdate F (fun k ↦ G k ω) (fun k ↦ N k ω) w)
  have hYlaw : ∀ w, HasLaw (Y w) ((fsaPairLaw F p).map g) P := fun w ↦ by
    simpa [Y, g, fsaInterUpdate, pairInterUpdate] using
      (hasLaw_map (P := fsaPairLaw F p) hg.aemeasurable).fun_comp
        (hasLaw_consecutive_pair hF hIndep hLaw w)
  have hYint : ∀ w, Integrable (Y w) P := fun w ↦
    (hasLaw_consecutive_pair hF hIndep hLaw w).integrable_fun_comp hint
  have hYexp : ∀ w, P[Y w] = ∫ z, φ (pairInterUpdate F z) ∂fsaPairLaw F p := fun w ↦ by
    simpa [Y, g, Function.comp_def, fsaInterUpdate, pairInterUpdate] using
      (hasLaw_consecutive_pair hF hIndep hLaw w).integral_comp hg.aestronglyMeasurable
  have heven : ∀ᵐ ω ∂P, Tendsto
      (fun m : ℕ ↦ (∑ k ∈ Finset.range m, Y (2 * k) ω) / (m : ℝ)) atTop (𝓝 (P[Y 0])) := by
    refine strong_law_ae_real (fun k ↦ Y (2 * k)) (hYint 0) ?_ fun k ↦
      ⟨(hYlaw (2 * k)).aemeasurable, (hYlaw 0).aemeasurable,
        (hYlaw (2 * k)).map_eq.trans (hYlaw 0).map_eq.symm⟩
    intro k l hkl
    exact (hIndep.indepFun_prodMk_prodMk₀ (fun w ↦ (hLaw w).aemeasurable)
      (2 * k) (2 * k + 1) (2 * l) (2 * l + 1)
      (by omega) (by omega) (by omega) (by omega)).comp hg hg
  have hodd : ∀ᵐ ω ∂P, Tendsto
      (fun m : ℕ ↦ (∑ k ∈ Finset.range m, Y (2 * k + 1) ω) / (m : ℝ)) atTop (𝓝 (P[Y 1])) := by
    refine strong_law_ae_real (fun k ↦ Y (2 * k + 1)) (hYint 1) ?_ fun k ↦
      ⟨(hYlaw (2 * k + 1)).aemeasurable, (hYlaw 1).aemeasurable,
        (hYlaw (2 * k + 1)).map_eq.trans (hYlaw 1).map_eq.symm⟩
    intro k l hkl
    exact (hIndep.indepFun_prodMk_prodMk₀ (fun w ↦ (hLaw w).aemeasurable)
      (2 * k + 1) (2 * k + 2) (2 * l + 1) (2 * l + 2)
      (by omega) (by omega) (by omega) (by omega)).comp hg hg
  rw [hYexp 0] at heven; rw [hYexp 1] at hodd
  filter_upwards [heven, hodd] with ω hωe hωo
  exact tendsto_cesaro_of_even_odd hωe hωo

private lemma renewal_reward_tendsto {F : ℕ} {G N : ℕ → ℕ}
    (hN : ∀ w, 1 ≤ N w ∧ N w ≤ F) {f : ℕ → ℝ} (hf_nonneg : ∀ t, 0 ≤ f t)
    {μI μR : ℝ} (hμI : 0 < μI)
    (hI : Tendsto (fun W : ℕ ↦ (∑ w ∈ Finset.range W, (fsaInterUpdate F G N w : ℝ)) / (W : ℝ))
      atTop (𝓝 μI))
    (hR : Tendsto (fun W : ℕ ↦
      (∑ w ∈ Finset.range W, ∑ t ∈ Finset.Ioc
        (fsaReceptionTime F G N w) (fsaReceptionTime F G N (w + 1)), f t) / (W : ℝ))
      atTop (𝓝 μR)) :
    Tendsto (fun T : ℕ ↦ (∑ t ∈ Finset.Icc 1 T, f t) / (T : ℝ)) atTop (𝓝 (μR / μI)) := by
  let T : ℕ → ℕ := fsaReceptionTime F G N
  let S : ℕ → ℝ := fun n ↦ ∑ t ∈ Finset.Icc 1 n, f t
  have hmono : StrictMono T := strictMono_fsaReceptionTime hN
  have hSmono : Monotone S := fun _ _ hmn ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn)
      fun _ _ _ ↦ hf_nonneg _
  have hSnonneg : ∀ n, 0 ≤ S n := fun n ↦ Finset.sum_nonneg fun _ _ ↦ hf_nonneg _
  have hTW : Tendsto (fun W : ℕ ↦ (T W : ℝ) / (W : ℝ)) atTop (𝓝 μI) := by
    simpa [zero_add] using ((tendsto_const_div_atTop_nhds_zero_nat (N 0 : ℝ)).add hI).congr
      fun W ↦ by simp only [T, fsaReceptionTime_eq_add_sum, Nat.cast_add, Nat.cast_sum, add_div]
  have hSTW : Tendsto (fun W : ℕ ↦ S (T W) / (W : ℝ)) atTop (𝓝 μR) := by
    simpa [zero_add] using ((tendsto_const_div_atTop_nhds_zero_nat (S (T 0))).add hR).congr
      fun W ↦ by simp only [S, T, sum_Icc_fsaReceptionTime hN f W, add_div]
  have hratio : Tendsto (fun W : ℕ ↦ ((W + 1 : ℕ) : ℝ) / (W : ℝ)) atTop (𝓝 1) := by
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).add tendsto_inv_nat_zero
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with W hW
    have hW0 : (W : ℝ) ≠ 0 := by exact_mod_cast (show W ≠ 0 by omega)
    push_cast; field_simp [hW0]
  have hTW1 : Tendsto (fun W : ℕ ↦ (T (W + 1) : ℝ) / (W : ℝ)) atTop (𝓝 μI) := by
    have hmul := hratio.mul (hTW.comp (tendsto_add_atTop_nat 1))
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with W _
    have hW1 : ((W + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero W
    simp only [Function.comp_apply]; field_simp [hW1]
  have hSTW1 : Tendsto (fun W : ℕ ↦ S (T (W + 1)) / (W : ℝ)) atTop (𝓝 μR) := by
    have hmul := hratio.mul (hSTW.comp (tendsto_add_atTop_nat 1))
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with W _
    have hW1 : ((W + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero W
    simp only [Function.comp_apply]; field_simp [hW1]
  have hlow : Tendsto (fun W : ℕ ↦ S (T W) / (T (W + 1) : ℝ)) atTop (𝓝 (μR / μI)) := by
    refine (hSTW.div hTW1 hμI.ne').congr' ?_
    filter_upwards [eventually_ge_atTop 1] with W hW
    simp only [Pi.div_apply]
    exact div_div_div_cancel_right₀ (by exact_mod_cast (show W ≠ 0 by omega)) _ _
  have hupp : Tendsto (fun W : ℕ ↦ S (T (W + 1)) / (T W : ℝ)) atTop (𝓝 (μR / μI)) := by
    refine (hSTW1.div hTW hμI.ne').congr' ?_
    filter_upwards [eventually_ge_atTop 1] with W hW
    simp only [Pi.div_apply]
    exact div_div_div_cancel_right₀ (by exact_mod_cast (show W ≠ 0 by omega)) _ _
  let Widx : ℕ → ℕ := fun t ↦ ((Finset.range (t + 1)).filter (fun w ↦ T w ≤ t)).sup id
  have hW_tendsto : Tendsto Widx atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨T M, fun t ht ↦ Finset.le_sup (f := id) ?_⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (le_trans (hmono.id_le M) ht), ht⟩
  have hW_le : ∀ t, T 0 ≤ t → T (Widx t) ≤ t := by
    intro t ht
    have hne : ((Finset.range (t + 1)).filter (fun w ↦ T w ≤ t)).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos t), ht⟩⟩
    obtain ⟨w, hw, hmax⟩ := Finset.exists_mem_eq_sup _ hne id
    rw [show Widx t = w from hmax]
    exact (Finset.mem_filter.mp hw).2
  have hW_lt : ∀ t, t < T (Widx t + 1) := by
    intro t
    by_contra h
    push Not at h
    have hmem : Widx t + 1 ∈ (Finset.range (t + 1)).filter (fun w ↦ T w ≤ t) := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (le_trans (hmono.id_le (Widx t + 1)) h), h⟩
    have hle : Widx t + 1 ≤ Widx t := Finset.le_sup (f := id) hmem
    omega
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hlow.comp hW_tendsto) (hupp.comp hW_tendsto) ?_ ?_
  · filter_upwards [eventually_ge_atTop (T 0)] with t ht
    have hTWle := hW_le t ht
    have htlt := (hW_lt t).le
    have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast le_trans (hN 0).1 ht
    calc S (T (Widx t)) / (T (Widx t + 1) : ℝ)
        ≤ S (T (Widx t)) / (t : ℝ) :=
          div_le_div_of_nonneg_left (hSnonneg _) htpos (by exact_mod_cast htlt)
      _ ≤ S t / (t : ℝ) := div_le_div_of_nonneg_right (hSmono hTWle) htpos.le
  · filter_upwards [eventually_ge_atTop (T 0)] with t ht
    have hTWle := hW_le t ht
    have htlt := (hW_lt t).le
    have hTWpos : (0 : ℝ) < (T (Widx t) : ℝ) := by
      exact_mod_cast le_trans (hN 0).1 (hmono.monotone (Nat.zero_le _))
    have htpos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le hTWpos (by exact_mod_cast hTWle)
    calc S t / (t : ℝ)
        ≤ S (T (Widx t + 1)) / (t : ℝ) := div_le_div_of_nonneg_right (hSmono htlt) htpos.le
      _ ≤ S (T (Widx t + 1)) / (T (Widx t) : ℝ) :=
          div_le_div_of_nonneg_left (hSnonneg _) hTWpos (by exact_mod_cast hTWle)

private lemma ae_slot_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : ℕ} (hF : 1 ≤ F) {p : unitInterval} {G N : ℕ → Ω → ℕ}
    (hLaw : ∀ w, HasLaw (fun ω ↦ (G w ω, N w ω)) (fsaStepLaw F p) P) :
    ∀ᵐ ω ∂P, ∀ w, 1 ≤ N w ω ∧ N w ω ≤ F := by
  have : IsProbabilityMeasure (slotUniformMeasure F) :=
    isProbabilityMeasure_slotUniformMeasure hF
  rw [ae_all_iff]
  intro w
  have hNw : HasLaw (fun ω ↦ N w ω) (slotUniformMeasure F) P :=
    (measurePreserving_snd (μ := ProbabilityTheory.geometricMeasure p)
      (ν := slotUniformMeasure F)).fun_comp_hasLaw (hLaw w)
  exact (hNw.ae_iff (by fun_prop)).mpr ae_mem_Icc_slotUniformMeasure

private lemma fsa_cycle_reward_ae_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℕ} (hF : 1 ≤ F) {p : unitInterval} (hp : p ≠ 0)
    {G N : ℕ → Ω → ℕ}
    (hIndep : iIndepFun (fun w ω ↦ (G w ω, N w ω)) P)
    (hLaw : ∀ w, HasLaw (fun ω ↦ (G w ω, N w ω)) (fsaStepLaw F p) P)
    {f : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℝ} (hf_nonneg : ∀ g n t, 0 ≤ f g n t)
    {φ : ℕ → ℝ} (hφ_int : Integrable (fun z ↦ φ (pairInterUpdate F z)) (fsaPairLaw F p))
    (hcycle : ∀ g n, (∀ w, 1 ≤ n w ∧ n w ≤ F) → ∀ w,
      ∑ t ∈ Finset.Ioc (fsaReceptionTime F g n w) (fsaReceptionTime F g n (w + 1)), f g n t =
        φ (fsaInterUpdate F g n w)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun T : ℕ ↦
        (∑ t ∈ Finset.Icc 1 T, f (fun k ↦ G k ω) (fun k ↦ N k ω) t) / (T : ℝ))
      atTop (𝓝 ((∫ z, φ (pairInterUpdate F z) ∂fsaPairLaw F p) / ((F : ℝ) / (p : ℝ)))) := by
  have hIint : Integrable (fun z ↦ (pairInterUpdate F z : ℝ)) (fsaPairLaw F p) := by
    simpa using integrable_pairInterUpdate_pow hF hp 1
  have hSLLN_I := slln_pairInterUpdate_fn hF hIndep hLaw (fun k ↦ (k : ℝ)) hIint
  rw [integral_pairInterUpdate_one hF hp] at hSLLN_I
  have hSLLN_R := slln_pairInterUpdate_fn hF hIndep hLaw φ hφ_int
  have hppos : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (fun h ↦ hp (Subtype.ext h.symm))
  have hμIpos : 0 < (F : ℝ) / (p : ℝ) := div_pos (by exact_mod_cast hF) hppos
  filter_upwards [ae_slot_bounds hF hLaw, hSLLN_I, hSLLN_R] with ω hNω hIω hRω
  refine renewal_reward_tendsto hNω (hf_nonneg _ _) hμIpos hIω ?_
  refine hRω.congr fun W ↦ ?_
  congr 1
  exact Finset.sum_congr rfl fun w _ ↦ (hcycle _ _ hNω w).symm

/-- Almost-sure convergence of the time-average AoI under Frame Slotted ALOHA to the closed-form
conditional average AoI `conditionalAvgAoI F η μ`. -/
theorem conditional_avg_aoi_ae_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℕ} (hF : 1 ≤ F) {η μ : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) {G N : ℕ → Ω → ℕ}
    (hIndep : iIndepFun (fun w ω ↦ (G w ω, N w ω)) P)
    (hLaw : ∀ w, HasLaw (fun ω ↦ (G w ω, N w ω))
      ((ProbabilityTheory.geometricMeasure (fsaSuccessProb η μ hη0.le hη1 hμ0.le hμ1)).prod
        (slotUniformMeasure F)) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun T : ℕ ↦
        (∑ t ∈ Finset.Icc 1 T, (fsaAoI F (fun w ↦ G w ω) (fun w ↦ N w ω) t : ℝ)) / (T : ℝ))
      atTop (𝓝 (conditionalAvgAoI F η μ)) := by
  let p := fsaSuccessProb η μ hη0.le hη1 hμ0.le hμ1
  have hp : p ≠ 0 := fun h ↦ (mul_pos hη0 hμ0).ne' (congrArg Subtype.val h)
  have hFne : (F : ℝ) ≠ 0 := by exact_mod_cast (show F ≠ 0 by omega)
  have hpne : (p : ℝ) ≠ 0 := (mul_pos hη0 hμ0).ne'
  have hIint : Integrable (fun z ↦ (pairInterUpdate F z : ℝ)) (fsaPairLaw F p) := by
    simpa using integrable_pairInterUpdate_pow hF hp 1
  have hI2int := integrable_pairInterUpdate_pow hF hp 2
  have hrew : (fun z ↦ (pairInterUpdate F z : ℝ) * ((pairInterUpdate F z : ℝ) + 1) / 2) =
      fun z ↦ ((pairInterUpdate F z : ℝ) ^ 2 + (pairInterUpdate F z : ℝ)) / 2 := by
    ext z; ring
  have hAint : Integrable
      (fun z ↦ (pairInterUpdate F z : ℝ) * ((pairInterUpdate F z : ℝ) + 1) / 2)
      (fsaPairLaw F p) := by
    rw [hrew]; exact (hI2int.add hIint).div_const 2
  have hlim := fsa_cycle_reward_ae_tendsto hF hp hIndep hLaw
    (f := fun g n t ↦ (fsaAoI F g n t : ℝ)) (fun _ _ _ ↦ Nat.cast_nonneg _)
    (φ := fun k ↦ (k : ℝ) * ((k : ℝ) + 1) / 2)
    hAint (fun g _ hN w ↦ sum_fsaAoI_cycle (G := g) hN w)
  have htarget :
      (∫ z, (pairInterUpdate F z : ℝ) * ((pairInterUpdate F z : ℝ) + 1) / 2 ∂fsaPairLaw F p) /
        ((F : ℝ) / (p : ℝ)) = conditionalAvgAoI F η μ := by
    rw [hrew, integral_div, integral_add hI2int hIint,
      integral_pairInterUpdate_sq hF hp, integral_pairInterUpdate_one hF hp,
      conditionalAvgAoI_def]
    change (((F : ℝ) ^ 2 * (2 - η * μ) / (η * μ) ^ 2 + ((F : ℝ) ^ 2 - 1) / 6 +
      (F : ℝ) / (η * μ)) / 2) / ((F : ℝ) / (η * μ)) = _
    field_simp [hFne, hpne]
    ring
  rwa [htarget] at hlim

/-- Almost-sure convergence of the time-average quadratic AoI under Frame Slotted ALOHA to the
closed-form conditional quadratic AoI `conditionalQuadAoI F η μ`. -/
theorem conditional_quad_aoi_ae_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℕ} (hF : 1 ≤ F) {η μ : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) {G N : ℕ → Ω → ℕ}
    (hIndep : iIndepFun (fun w ω ↦ (G w ω, N w ω)) P)
    (hLaw : ∀ w, HasLaw (fun ω ↦ (G w ω, N w ω))
      ((ProbabilityTheory.geometricMeasure (fsaSuccessProb η μ hη0.le hη1 hμ0.le hμ1)).prod
        (slotUniformMeasure F)) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun T : ℕ ↦
        (∑ t ∈ Finset.Icc 1 T, (fsaAoI F (fun w ↦ G w ω) (fun w ↦ N w ω) t : ℝ) ^ 2) / (T : ℝ))
      atTop (𝓝 (conditionalQuadAoI F η μ)) := by
  let p := fsaSuccessProb η μ hη0.le hη1 hμ0.le hμ1
  have hp : p ≠ 0 := fun h ↦ (mul_pos hη0 hμ0).ne' (congrArg Subtype.val h)
  have hFne : (F : ℝ) ≠ 0 := by exact_mod_cast (show F ≠ 0 by omega)
  have hpne : (p : ℝ) ≠ 0 := (mul_pos hη0 hμ0).ne'
  have hIint : Integrable (fun z ↦ (pairInterUpdate F z : ℝ)) (fsaPairLaw F p) := by
    simpa using integrable_pairInterUpdate_pow hF hp 1
  have hI2int := integrable_pairInterUpdate_pow hF hp 2
  have hI3int := integrable_pairInterUpdate_pow hF hp 3
  have hrew : (fun z ↦ (pairInterUpdate F z : ℝ) * ((pairInterUpdate F z : ℝ) + 1) *
        (2 * (pairInterUpdate F z : ℝ) + 1) / 6) =
      fun z ↦ (2 * (pairInterUpdate F z : ℝ) ^ 3 +
        3 * (pairInterUpdate F z : ℝ) ^ 2 + (pairInterUpdate F z : ℝ)) / 6 := by
    ext z; ring
  have hQint : Integrable (fun z ↦ (pairInterUpdate F z : ℝ) * ((pairInterUpdate F z : ℝ) + 1) *
        (2 * (pairInterUpdate F z : ℝ) + 1) / 6) (fsaPairLaw F p) := by
    rw [hrew]
    exact (int_add (int_add (hI3int.const_mul 2) (hI2int.const_mul 3)) hIint).div_const 6
  have hlim := fsa_cycle_reward_ae_tendsto hF hp hIndep hLaw
    (f := fun g n t ↦ (fsaAoI F g n t : ℝ) ^ 2) (fun _ _ _ ↦ sq_nonneg _)
    (φ := fun k ↦ (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6)
    hQint (fun g _ hN w ↦ sum_fsaAoI_sq_cycle (G := g) hN w)
  have htarget :
      (∫ z, (pairInterUpdate F z : ℝ) * ((pairInterUpdate F z : ℝ) + 1) *
        (2 * (pairInterUpdate F z : ℝ) + 1) / 6 ∂fsaPairLaw F p) /
        ((F : ℝ) / (p : ℝ)) = conditionalQuadAoI F η μ := by
    rw [hrew, integral_div,
      integral_add (int_add (hI3int.const_mul 2) (hI2int.const_mul 3)) hIint,
      integral_add (hI3int.const_mul 2) (hI2int.const_mul 3),
      integral_const_mul, integral_const_mul, integral_pairInterUpdate_cube hF hp,
      integral_pairInterUpdate_sq hF hp, integral_pairInterUpdate_one hF hp,
      conditionalQuadAoI_def]
    change ((2 * ((F : ℝ) ^ 3 * ((η * μ) ^ 2 - 6 * (η * μ) + 6) / (η * μ) ^ 3 +
        (F : ℝ) * ((F : ℝ) ^ 2 - 1) / (2 * (η * μ))) +
      3 * ((F : ℝ) ^ 2 * (2 - η * μ) / (η * μ) ^ 2 + ((F : ℝ) ^ 2 - 1) / 6) +
      (F : ℝ) / (η * μ)) / 6) / ((F : ℝ) / (η * μ)) = _
    field_simp [hFne, hpne]
    ring
  rwa [htarget] at hlim

/-! ### Conditional transmission power consumption -/

/-- Algebraic renewal-reward identity for conditional transmission power consumption when
`η * μ < 1`. -/
theorem conditional_tx_power_eq {F : ℕ} (hF : 1 ≤ F) {η μ : ℝ}
    (hη0 : 0 < η) (hμ0 : 0 < μ) (hημ : η * μ < 1) (P_tx : ℝ) :
    ((η * (1 - μ) / (1 - η * μ)) * (1 / (η * μ) - 1) + 1) / ((F : ℝ) / (η * μ)) * P_tx =
      η * P_tx / (F : ℝ) := by
  have hFne : (F : ℝ) ≠ 0 := by exact_mod_cast (show F ≠ 0 by omega)
  have h1 : 1 - η * μ ≠ 0 := (sub_pos.mpr hημ).ne'
  field_simp [hFne, hη0.ne', hμ0.ne', h1]
  ring

/-- General ratio identity `(P_tx / μ) / (F / (η μ)) = η P_tx / F` covering also `η * μ = 1`. -/
theorem conditional_tx_power_ratio_eq {F : ℕ} (hF : 1 ≤ F) {η μ : ℝ}
    (hη0 : 0 < η) (hμ0 : 0 < μ) (P_tx : ℝ) :
    (P_tx / μ) / ((F : ℝ) / (η * μ)) = η * P_tx / (F : ℝ) := by
  have hFne : (F : ℝ) ≠ 0 := by exact_mod_cast (show F ≠ 0 by omega)
  field_simp [hFne, hη0.ne', hμ0.ne']

/-- Conditional probability `P(U | S̄)` that a source transmitted given that a frame did not
produce a successful reception (defined as `0` when `η * μ = 1`). -/
noncomputable def fsaFailedTxProb (η μ : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hμ1 : μ ≤ 1) :
    unitInterval :=
  ⟨if η * μ < 1 then η * (1 - μ) / (1 - η * μ) else 0, by
    split_ifs with h
    · refine ⟨div_nonneg (mul_nonneg hη0 (sub_nonneg.mpr hμ1)) (sub_pos.mpr h).le, ?_⟩
      rw [div_le_one (sub_pos.mpr h)]
      linarith
    · exact ⟨le_rfl, zero_le_one⟩⟩

/-- Definitional unfolding of the value of `fsaFailedTxProb`. -/
theorem fsaFailedTxProb_coe (η μ : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hμ1 : μ ≤ 1) :
    (fsaFailedTxProb η μ hη0 hη1 hμ1 : ℝ) =
      if η * μ < 1 then η * (1 - μ) / (1 - η * μ) else 0 := by
  rfl

/-- Energy consumed during renewal cycle `w`: one successful transmission plus any failed
transmissions across the `G (w + 1)` preceding non-success frames. -/
def fsaCycleEnergy (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (P_tx : ℝ) (w : ℕ) : ℝ :=
  ((1 + ∑ j ∈ Finset.range (G (w + 1)), B (w + 1) j : ℕ) : ℝ) * P_tx

/-- Definitional unfolding of `fsaCycleEnergy`. -/
theorem fsaCycleEnergy_def (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (P_tx : ℝ) (w : ℕ) :
    fsaCycleEnergy G B P_tx w =
      ((1 + ∑ j ∈ Finset.range (G (w + 1)), B (w + 1) j : ℕ) : ℝ) * P_tx := by
  rfl

private noncomputable abbrev fsaFailedSeqLaw (q : unitInterval) : Measure (ℕ → ℕ) :=
  Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure (1 : ℕ) 0 q)

private lemma measurable_failedTxCount :
    Measurable (fun x : ℕ × (ℕ → ℕ) ↦ ∑ j ∈ Finset.range x.1, (x.2 j : ℝ)) := by
  refine measurable_from_prod_countable_right fun g ↦ ?_
  refine Finset.measurable_sum (Finset.range g) (f := fun j (b : ℕ → ℕ) ↦ (b j : ℝ)) fun j _ ↦ ?_
  exact (measurable_from_top (f := fun n : ℕ ↦ (n : ℝ))).comp (measurable_pi_apply j)

private lemma ae_le_one_failedSeqLaw (q : unitInterval) :
    ∀ᵐ b ∂fsaFailedSeqLaw q, ∀ j, b j ≤ 1 := by
  rw [ae_all_iff]
  intro j
  have hlaw := (measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ bernoulliMeasure (1 : ℕ) 0 q) j).hasLaw
  refine (hlaw.ae_iff (p := fun k : ℕ ↦ k ≤ 1) (measurable_of_countable _)).mpr ?_
  rw [ae_iff]
  exact bernoulliMeasure_apply_of_notMem_of_notMem q MeasurableSet.of_discrete
    (by simp) (by simp)

private lemma integrable_failedTxCount {p : unitInterval} (hp : p ≠ 0) (q : unitInterval) :
    Integrable (fun x : ℕ × (ℕ → ℕ) ↦ ∑ j ∈ Finset.range x.1, (x.2 j : ℝ))
      ((ProbabilityTheory.geometricMeasure p).prod (fsaFailedSeqLaw q)) := by
  have hshift : Integrable (fun g : ℕ ↦ ((g + 1 : ℕ) : ℝ))
      (ProbabilityTheory.geometricMeasure p) := by
    simpa using integrable_shift_geometric_pow hp 1
  have hdom : Integrable (fun x : ℕ × (ℕ → ℕ) ↦ ((x.1 + 1 : ℕ) : ℝ) * (1 : ℝ))
      ((ProbabilityTheory.geometricMeasure p).prod (fsaFailedSeqLaw q)) :=
    hshift.mul_prod (integrable_const (μ := fsaFailedSeqLaw q) (1 : ℝ))
  have hae : ∀ᵐ x ∂((ProbabilityTheory.geometricMeasure p).prod (fsaFailedSeqLaw q)),
      ‖∑ j ∈ Finset.range x.1, (x.2 j : ℝ)‖ ≤ ((x.1 + 1 : ℕ) : ℝ) * 1 := by
    have hmp := measurePreserving_snd
      (μ := ProbabilityTheory.geometricMeasure p) (ν := fsaFailedSeqLaw q)
    have hb : ∀ᵐ x ∂((ProbabilityTheory.geometricMeasure p).prod (fsaFailedSeqLaw q)),
        ∀ j, x.2 j ≤ 1 := by
      rw [ae_all_iff]
      intro j
      have h1 : ∀ᵐ b ∂fsaFailedSeqLaw q, b j ≤ 1 := by
        filter_upwards [ae_le_one_failedSeqLaw q] with b hb; exact hb j
      exact (hmp.hasLaw.ae_iff (p := fun b : ℕ → ℕ ↦ b j ≤ 1)
        ((measurable_of_countable (f := fun k : ℕ ↦ k ≤ 1)).comp (measurable_pi_apply j))).mpr h1
    filter_upwards [hb] with x hx
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _), mul_one]
    calc ∑ j ∈ Finset.range x.1, (x.2 j : ℝ)
        ≤ ∑ _j ∈ Finset.range x.1, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ by exact_mod_cast hx j
      _ = (x.1 : ℝ) := by simp
      _ ≤ ((x.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ x.1
  exact hdom.mono' measurable_failedTxCount.aestronglyMeasurable hae

private lemma integral_failedTxCount {p : unitInterval} (hp : p ≠ 0) (q : unitInterval) :
    ∫ x : ℕ × (ℕ → ℕ), (∑ j ∈ Finset.range x.1, (x.2 j : ℝ))
      ∂((ProbabilityTheory.geometricMeasure p).prod (fsaFailedSeqLaw q)) =
      (q : ℝ) * (1 / (p : ℝ) - 1) := by
  rw [integral_prod _ (integrable_failedTxCount hp q)]
  have hinner : ∀ g : ℕ,
      ∫ b, (∑ j ∈ Finset.range g, (b j : ℝ)) ∂fsaFailedSeqLaw q = (g : ℝ) * (q : ℝ) := by
    intro g
    have hint_j : ∀ j ∈ Finset.range g,
        Integrable (fun b : ℕ → ℕ ↦ (b j : ℝ)) (fsaFailedSeqLaw q) := fun j _ ↦
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ bernoulliMeasure (1 : ℕ) 0 q) j).hasLaw
        |>.integrable_fun_comp (integrable_bernoulliMeasure (1 : ℕ) 0 q (fun k ↦ (k : ℝ)))
    rw [integral_finsetSum _ hint_j]
    have hterm : ∀ j ∈ Finset.range g,
        ∫ b, (b j : ℝ) ∂fsaFailedSeqLaw q = (q : ℝ) := fun j _ ↦ by
      have hcomp := (measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ bernoulliMeasure (1 : ℕ) 0 q) j).hasLaw.integral_comp
        (f := fun k : ℕ ↦ (k : ℝ)) (measurable_of_countable _).aestronglyMeasurable
      simpa [Function.comp_def, integral_bernoulliMeasure] using hcomp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp_rw [hinner]
  rw [integral_mul_const]
  have hGint : Integrable (fun g : ℕ ↦ ((g + 1 : ℕ) : ℝ))
      (ProbabilityTheory.geometricMeasure p) := by
    simpa using integrable_shift_geometric_pow hp 1
  have hG : ∫ g : ℕ, (g : ℝ) ∂ProbabilityTheory.geometricMeasure p = 1 / (p : ℝ) - 1 := by
    have hrew : (fun g : ℕ ↦ (g : ℝ)) = fun g ↦ ((g + 1 : ℕ) : ℝ) - 1 := by
      ext g; push_cast; ring
    rw [hrew, integral_sub hGint (integrable_const 1), integral_shift_geometric_one hp]
    simp
  rw [hG, mul_comm]

private lemma hasLaw_GB_of_full {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : ℕ} (hF : 1 ≤ F) {p q : unitInterval} {G N : ℕ → Ω → ℕ} {B : ℕ → ℕ → Ω → ℕ}
    (hLaw : ∀ w, HasLaw (fun ω ↦ ((G w ω, N w ω), fun j ↦ B w j ω))
      ((fsaStepLaw F p).prod (fsaFailedSeqLaw q)) P) (w : ℕ) :
    HasLaw (fun ω ↦ (G w ω, fun j ↦ B w j ω))
      ((ProbabilityTheory.geometricMeasure p).prod (fsaFailedSeqLaw q)) P := by
  have : IsProbabilityMeasure (slotUniformMeasure F) :=
    isProbabilityMeasure_slotUniformMeasure hF
  have hmp : MeasurePreserving (Prod.map Prod.fst id)
      ((fsaStepLaw F p).prod (fsaFailedSeqLaw q))
      ((ProbabilityTheory.geometricMeasure p).prod (fsaFailedSeqLaw q)) :=
    MeasurePreserving.prod measurePreserving_fst (MeasurePreserving.id _)
  exact hmp.fun_comp_hasLaw (hLaw w)

/-- Expected energy consumed per renewal cycle equals `P_tx / μ`. -/
theorem integral_fsaCycleEnergy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : ℕ} (hF : 1 ≤ F) {η μ : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (P_tx : ℝ)
    {G N : ℕ → Ω → ℕ} {B : ℕ → ℕ → Ω → ℕ}
    (hLaw : ∀ w, HasLaw (fun ω ↦ ((G w ω, N w ω), fun j ↦ B w j ω))
      (((ProbabilityTheory.geometricMeasure (fsaSuccessProb η μ hη0.le hη1 hμ0.le hμ1)).prod
        (slotUniformMeasure F)).prod
        (Measure.infinitePi (fun _ : ℕ ↦
          bernoulliMeasure (1 : ℕ) 0 (fsaFailedTxProb η μ hη0.le hη1 hμ1)))) P) (w : ℕ) :
    ∫ ω, fsaCycleEnergy (fun k ↦ G k ω) (fun k j ↦ B k j ω) P_tx w ∂P = P_tx / μ := by
  let p := fsaSuccessProb η μ hη0.le hη1 hμ0.le hμ1
  let q := fsaFailedTxProb η μ hη0.le hη1 hμ1
  have hp : p ≠ 0 := fun h ↦ (mul_pos hη0 hμ0).ne' (congrArg Subtype.val h)
  have hmeas : Measurable (fun x : ℕ × (ℕ → ℕ) ↦
      ((1 : ℝ) + ∑ j ∈ Finset.range x.1, (x.2 j : ℝ)) * P_tx) :=
    (measurable_const.add measurable_failedTxCount).mul measurable_const
  have hcomp := (hasLaw_GB_of_full hF hLaw (w + 1)).integral_comp hmeas.aestronglyMeasurable
  have hrew : (fun ω ↦ fsaCycleEnergy (fun k ↦ G k ω) (fun k j ↦ B k j ω) P_tx w) =
      (fun x : ℕ × (ℕ → ℕ) ↦ ((1 : ℝ) + ∑ j ∈ Finset.range x.1, (x.2 j : ℝ)) * P_tx) ∘
        (fun ω ↦ (G (w + 1) ω, fun j ↦ B (w + 1) j ω)) := by
    ext ω; simp [fsaCycleEnergy]
  rw [hrew, hcomp, integral_mul_const,
    integral_add (integrable_const 1) (integrable_failedTxCount hp q),
    integral_failedTxCount hp q]
  simp only [integral_const, probReal_univ, one_smul]
  by_cases hlt : η * μ < 1
  · have hq : (q : ℝ) = η * (1 - μ) / (1 - η * μ) := by simp [q, fsaFailedTxProb_coe, hlt]
    have h1 : 1 - η * μ ≠ 0 := (sub_pos.mpr hlt).ne'
    rw [hq]
    change (1 + η * (1 - μ) / (1 - η * μ) * (1 / (η * μ) - 1)) * P_tx = P_tx / μ
    field_simp [hη0.ne', hμ0.ne', h1]
    ring
  · have hημ1 : η * μ = 1 := le_antisymm (by nlinarith) (le_of_not_gt hlt)
    have hμeq : μ = 1 := by nlinarith
    change (1 + (q : ℝ) * (1 / (η * μ) - 1)) * P_tx = P_tx / μ
    rw [hημ1, hμeq]
    norm_num

/-- Almost-sure convergence of the renewal-reward ratio of cycle transmission energy to cycle
length, yielding the conditional transmission power consumption `η P_tx / F`. -/
theorem conditional_tx_power_ae_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℕ} (hF : 1 ≤ F) {η μ : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (P_tx : ℝ)
    {G N : ℕ → Ω → ℕ} {B : ℕ → ℕ → Ω → ℕ}
    (hIndep : iIndepFun (fun w ω ↦ ((G w ω, N w ω), fun j ↦ B w j ω)) P)
    (hLaw : ∀ w, HasLaw (fun ω ↦ ((G w ω, N w ω), fun j ↦ B w j ω))
      (((ProbabilityTheory.geometricMeasure (fsaSuccessProb η μ hη0.le hη1 hμ0.le hμ1)).prod
        (slotUniformMeasure F)).prod
        (Measure.infinitePi (fun _ : ℕ ↦
          bernoulliMeasure (1 : ℕ) 0 (fsaFailedTxProb η μ hη0.le hη1 hμ1)))) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun W : ℕ ↦
        (∑ w ∈ Finset.range W, fsaCycleEnergy (fun k ↦ G k ω) (fun k j ↦ B k j ω) P_tx w) /
          (∑ w ∈ Finset.range W, (fsaInterUpdate F (fun k ↦ G k ω) (fun k ↦ N k ω) w : ℝ)))
      atTop (𝓝 (η * P_tx / (F : ℝ))) := by
  have : IsProbabilityMeasure (slotUniformMeasure F) :=
    isProbabilityMeasure_slotUniformMeasure hF
  let p := fsaSuccessProb η μ hη0.le hη1 hμ0.le hμ1
  let q := fsaFailedTxProb η μ hη0.le hη1 hμ1
  have hp : p ≠ 0 := fun h ↦ (mul_pos hη0 hμ0).ne' (congrArg Subtype.val h)
  have hGN_indep : iIndepFun (fun w ω ↦ (G w ω, N w ω)) P :=
    hIndep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hGN_law : ∀ w, HasLaw (fun ω ↦ (G w ω, N w ω)) (fsaStepLaw F p) P :=
    fun w ↦ MeasurePreserving.fun_comp_hasLaw measurePreserving_fst (hLaw w)
  have hIint : Integrable (fun z ↦ (pairInterUpdate F z : ℝ)) (fsaPairLaw F p) := by
    simpa using integrable_pairInterUpdate_pow hF hp 1
  have hSLLN_I := slln_pairInterUpdate_fn hF hGN_indep hGN_law (fun k ↦ (k : ℝ)) hIint
  rw [integral_pairInterUpdate_one hF hp] at hSLLN_I
  let Efun : (ℕ × ℕ) × (ℕ → ℕ) → ℝ :=
    fun z ↦ ((1 : ℝ) + ∑ j ∈ Finset.range z.1.1, (z.2 j : ℝ)) * P_tx
  have hEmeas : Measurable Efun :=
    (measurable_const.add
      (measurable_failedTxCount.comp (measurable_fst.fst.prodMk measurable_snd))).mul
      measurable_const
  let E : ℕ → Ω → ℝ := fun w ω ↦ fsaCycleEnergy (fun k ↦ G k ω) (fun k j ↦ B k j ω) P_tx w
  have hE_eq : ∀ w ω, E w ω = Efun ((G (w + 1) ω, N (w + 1) ω), fun j ↦ B (w + 1) j ω) :=
    fun w ω ↦ by simp [E, Efun, fsaCycleEnergy]
  have hE_int : Integrable (E 0) P := by
    have hint0 : Integrable (fun x : ℕ × (ℕ → ℕ) ↦
        ((1 : ℝ) + ∑ j ∈ Finset.range x.1, (x.2 j : ℝ)) * P_tx)
        ((ProbabilityTheory.geometricMeasure p).prod (fsaFailedSeqLaw q)) :=
      ((integrable_const 1).add (integrable_failedTxCount hp q)).mul_const P_tx
    simpa [E, fsaCycleEnergy] using (hasLaw_GB_of_full hF hLaw 1).integrable_fun_comp hint0
  have hSLLN_E : ∀ᵐ ω ∂P, Tendsto
      (fun W : ℕ ↦ (∑ w ∈ Finset.range W, E w ω) / (W : ℝ)) atTop (𝓝 (P[E 0])) := by
    refine strong_law_ae_real E hE_int ?_ ?_
    · intro k l hkl
      have hcomp := (hIndep.indepFun (show k + 1 ≠ l + 1 by omega)).comp hEmeas hEmeas
      simpa [Function.comp_def, ← hE_eq] using hcomp
    · intro k
      have hmap := hasLaw_map (P := (fsaStepLaw F p).prod (fsaFailedSeqLaw q)) hEmeas.aemeasurable
      have hk : HasLaw (E k) (((fsaStepLaw F p).prod (fsaFailedSeqLaw q)).map Efun) P := by
        simpa [← hE_eq] using hmap.fun_comp (hLaw (k + 1))
      have h0 : HasLaw (E 0) (((fsaStepLaw F p).prod (fsaFailedSeqLaw q)).map Efun) P := by
        simpa [← hE_eq] using hmap.fun_comp (hLaw 1)
      exact ⟨hk.aemeasurable, h0.aemeasurable, hk.map_eq.trans h0.map_eq.symm⟩
  rw [integral_fsaCycleEnergy hF hη0 hη1 hμ0 hμ1 P_tx hLaw 0] at hSLLN_E
  filter_upwards [hSLLN_E, hSLLN_I] with ω hEω hIω
  have hμI_ne : (F : ℝ) / (p : ℝ) ≠ 0 :=
    (div_pos (by exact_mod_cast hF) (mul_pos hη0 hμ0)).ne'
  have hdiv := hEω.div hIω hμI_ne
  rw [show (P_tx / μ) / ((F : ℝ) / (p : ℝ)) = η * P_tx / (F : ℝ) from
    conditional_tx_power_ratio_eq hF hη0 hμ0 P_tx] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with W hW
  simp only [Pi.div_apply]
  exact div_div_div_cancel_right₀ (by exact_mod_cast (show W ≠ 0 by omega)) _ _

/-! ### Intended-domain non-vacuity witness -/

/-- Explicit intended-domain witness constructing a canonical product probability space inhabiting
all hypotheses of the conditional AoI and transmission power limit theorems simultaneously for
every valid frame size `F ≥ 1` and probabilities `η, μ ∈ (0, 1]`. -/
theorem exists_fsa_renewal_process {F : ℕ} (hF : 1 ≤ F) {η μ : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (G N : ℕ → Ω → ℕ) (B : ℕ → ℕ → Ω → ℕ),
      IsProbabilityMeasure P ∧
      iIndepFun (fun w ω ↦ (G w ω, N w ω)) P ∧
      (∀ w, HasLaw (fun ω ↦ (G w ω, N w ω))
        ((ProbabilityTheory.geometricMeasure (fsaSuccessProb η μ hη0.le hη1 hμ0.le hμ1)).prod
          (slotUniformMeasure F)) P) ∧
      iIndepFun (fun w ω ↦ ((G w ω, N w ω), fun j ↦ B w j ω)) P ∧
      (∀ w, HasLaw (fun ω ↦ ((G w ω, N w ω), fun j ↦ B w j ω))
        (((ProbabilityTheory.geometricMeasure (fsaSuccessProb η μ hη0.le hη1 hμ0.le hμ1)).prod
          (slotUniformMeasure F)).prod
          (Measure.infinitePi (fun _ : ℕ ↦
            bernoulliMeasure (1 : ℕ) 0 (fsaFailedTxProb η μ hη0.le hη1 hμ1)))) P) := by
  have : IsProbabilityMeasure (slotUniformMeasure F) :=
    isProbabilityMeasure_slotUniformMeasure hF
  let p := fsaSuccessProb η μ hη0.le hη1 hμ0.le hμ1
  let q := fsaFailedTxProb η μ hη0.le hη1 hμ1
  let μStep : Measure ((ℕ × ℕ) × (ℕ → ℕ)) := (fsaStepLaw F p).prod (fsaFailedSeqLaw q)
  let P : Measure (ℕ → (ℕ × ℕ) × (ℕ → ℕ)) := Measure.infinitePi (fun _ : ℕ ↦ μStep)
  have hIndepFull : iIndepFun (fun (w : ℕ) (ω : ℕ → (ℕ × ℕ) × (ℕ → ℕ)) ↦ ω w) P :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hLawFull : ∀ w, HasLaw (fun (ω : ℕ → (ℕ × ℕ) × (ℕ → ℕ)) ↦ ω w) μStep P :=
    fun w ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μStep) w).hasLaw
  refine ⟨ℕ → (ℕ × ℕ) × (ℕ → ℕ), inferInstance, P,
    fun w ω ↦ (ω w).1.1, fun w ω ↦ (ω w).1.2, fun w j ω ↦ (ω w).2 j,
    inferInstance, hIndepFull.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst),
    fun w ↦ MeasurePreserving.fun_comp_hasLaw measurePreserving_fst (hLawFull w),
    ?_, ?_⟩
  · simpa using hIndepFull
  · simpa using hLawFull

end Papers.arxiv_2303_03895
