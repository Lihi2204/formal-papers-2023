module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake A. Soloff, Rina Foygel Barber, Rebecca
   Willett, "Bagging Provides Assumption-free Stability", arXiv:2301.12600 (v1),
   https://arxiv.org/abs/2301.12600. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2301_12600.BoundedStability
public import «Papers».arxiv_2301_12600.ResamplingSchemes

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Data.Finset.Powerset

/-!
# Subbagging Stability Guarantees and Tightness Lower Bound

Formalizes the average-case stability guarantees for subbagging and the hypergeometric lower bound
proving tightness of the stability rate from Jake A. Soloff, Rina Foygel Barber, and Rebecca
Willett, *"Bagging Provides Assumption-free Stability"*, `arXiv:2301.12600v1`.

## Main declarations

- `Papers.arxiv_2301_12600.subbagging_derand_averageCaseStable`,
  `Papers.arxiv_2301_12600.subbagging_generic_averageCaseStable`,
  `Papers.arxiv_2301_12600.subbagging_generic_averageCaseStable_of_bags_ge`: specialization of
  bounded-output stability to subbagging for derandomized and finite-`B` generic bagging.
- `Papers.arxiv_2301_12600.sharpAlg`,
  `Papers.arxiv_2301_12600.sharpDataset`,
  `Papers.arxiv_2301_12600.derandBagging_sharpAlg_sub_loo_eq`,
  `Papers.arxiv_2301_12600.not_isDerandBaggingAverageCaseStable_sharpAlg`,
  `Papers.arxiv_2301_12600.not_isDerandBaggingAverageCaseStable_sharpAlg_condResampling`,
  `Papers.arxiv_2301_12600.exists_alg_not_subbagging_averageCaseStable`: threshold base
  algorithm `A♯` and exact hypergeometric tightness lower bound.

## Source correspondence

- `src/body.tex` (`\label{thm:informal}`, `\label{thm:lower}`).
- `src/appendix.tex` (Proof of `\label{thm:lower}`, lines 84–144).
-/

public section

namespace Papers.arxiv_2301_12600

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Nat

attribute [local instance] listDiscreteMeasurableSpace

local instance instMeasurableSingletonClassListTightness {α : Type*} :
    MeasurableSingletonClass (List α) :=
  ⟨fun _ ↦ trivial⟩

section SubbaggingStability

variable {𝒳 : Type*} {𝒴 : Type*}

/-- Derandomized subbagging with `1 ≤ m < n` is average-case `(ε, δ)`-stable for any `[0, 1]`-
bounded seed-measurable base algorithm whenever `δ * ε ^ 2 ≥ m / (4 * (n - 1) * (n - m))`. -/
theorem subbagging_derand_averageCaseStable {A : LearningAlg 𝒳 𝒴}
    (hAb : IsBoundedAlg A) (hAm : IsSeedMeasurable A)
    {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hcond : (m : ℝ) / (4 * ((n : ℝ) - 1) * ((n : ℝ) - (m : ℝ))) ≤ δ * ε ^ 2) :
    IsDerandBaggingAverageCaseStable A
      (subbaggingResampling n m hmn.le)
      (subbaggingResampling (n - 1) m (Nat.le_pred_of_lt hmn)) ε δ := by
  have hn1 : 1 < n := lt_of_le_of_lt hm1 hmn
  have hsym := isSymmetricResampling_subbaggingResampling hmn.le
  have hnd := isNondegenerateResampling_subbaggingResampling hm1 hmn
  have hstab := derandBagging_isDerandBaggingAverageCaseStable hAb hAm hsym hnd hε
    ((subbagging_stability_lhs_eq hn1 hmn).trans_le hcond)
  rwa [condResampling_subbaggingResampling hmn hsym hnd.nat_pos hnd.inclusionProb_lt_one] at hstab

/-- Finite-`B` generic subbagging (`1 ≤ B`, `1 ≤ m < n`) is average-case
`(ε + √((2 / B) * log(4 / δ')), δ + δ')`-stable whenever
`δ * ε ^ 2 ≥ m / (4 * (n - 1) * (n - m))` and `0 < δ'`. -/
theorem subbagging_generic_averageCaseStable {A : LearningAlg 𝒳 𝒴}
    (hAb : IsBoundedAlg A) (hAm : IsSeedMeasurable A)
    {n m B : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) (hB : 1 ≤ B)
    {ε δ δ' : ℝ} (hε : 0 ≤ ε) (hδ' : 0 < δ')
    (hcond : (m : ℝ) / (4 * ((n : ℝ) - 1) * ((n : ℝ) - (m : ℝ))) ≤ δ * ε ^ 2) :
    IsBaggingAverageCaseStable A
      (subbaggingResampling n m hmn.le)
      (subbaggingResampling (n - 1) m (Nat.le_pred_of_lt hmn)) B
      (ε + Real.sqrt ((2 / (B : ℝ)) * Real.log (4 / δ'))) (δ + δ') :=
  genericBagging_isBaggingAverageCaseStable_of_derand hAb hAm hB _ _ hδ'
    (subbagging_derand_averageCaseStable hAb hAm hm1 hmn hε hcond)

/-- For any `[0, 1]`-bounded seed-measurable base algorithm `A`, `1 ≤ m < n`, `ε > 0`, `δ > 0`
satisfying `δ * ε ^ 2 ≥ m / (4 * (n - 1) * (n - m))` (`= (1 / (4 * (n - 1))) * (p / (1 - p))`
with `p = m / n`), and `B ≥ 1` with `B ≥ (2 / ε ^ 2) * log (4 / δ)`, finite-`B` subbagging
achieves `(2 * ε, 2 * δ)` average-case stability. -/
theorem subbagging_generic_averageCaseStable_of_bags_ge {A : LearningAlg 𝒳 𝒴}
    (hAb : IsBoundedAlg A) (hAm : IsSeedMeasurable A)
    {n m B : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) (hB1 : 1 ≤ B)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hcond : (m : ℝ) / (4 * ((n : ℝ) - 1) * ((n : ℝ) - (m : ℝ))) ≤ δ * ε ^ 2)
    (hB : (2 / ε ^ 2) * Real.log (4 / δ) ≤ (B : ℝ)) :
    IsBaggingAverageCaseStable A
      (subbaggingResampling n m hmn.le)
      (subbaggingResampling (n - 1) m (Nat.le_pred_of_lt hmn)) B
      (2 * ε) (2 * δ) := by
  have hbase := subbagging_generic_averageCaseStable hAb hAm hm1 hmn hB1 hε.le hδ hcond
  have hsqrt_le : Real.sqrt ((2 / (B : ℝ)) * Real.log (4 / δ)) ≤ ε := by
    have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB1
    by_cases hlog : Real.log (4 / δ) ≤ 0
    · rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog)]
      exact hε.le
    · push Not at hlog
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
      have hmul : 2 * Real.log (4 / δ) ≤ (B : ℝ) * ε ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right hB hε2.le
        have h2 : (2 / ε ^ 2) * Real.log (4 / δ) * ε ^ 2 = 2 * Real.log (4 / δ) := by
          field_simp [hε2.ne']
        linarith
      have hdiv : (2 / (B : ℝ)) * Real.log (4 / δ) ≤ ε ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hBpos]; linarith
      exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq hε.le)
  rw [isBaggingAverageCaseStable_iff] at hbase ⊢
  intro D x
  refine le_trans ?_ ((hbase D x).trans_eq (by ring))
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  refine measureReal_mono fun ω hω ↦ ?_
  change 2 * ε < _ at hω
  change ε + Real.sqrt ((2 / (B : ℝ)) * Real.log (4 / δ)) < _
  linarith

end SubbaggingStability

section TightnessLowerBound

variable {𝒳 : Type*} {𝒴 : Type*}

/-- Threshold base algorithm `A♯` for the subbagging tightness lower bound: given a marked
covariate `x₁ : 𝒳`, parameters `(n, K)`, and a training bag `D` of size `k`, `sharpAlg x₁ n K`
outputs `1` if strictly more than `k * K / n` bag covariates equal `x₁`, and `0` otherwise. -/
noncomputable def sharpAlg (x₁ : 𝒳) (n K : ℕ) : LearningAlg 𝒳 𝒴 :=
  fun {k} D _ξ _x ↦ by
    classical
    exact if k * K < n * #(Finset.univ.filter fun j : Fin k ↦ (D j).1 = x₁) then (1 : ℝ) else 0

/-- Definitional equality for `sharpAlg`. -/
theorem sharpAlg_def (x₁ : 𝒳) (n K : ℕ) {k : ℕ} (D : Fin k → 𝒳 × 𝒴) (ξ : ℝ) (x : 𝒳) :
    sharpAlg (𝒴 := 𝒴) x₁ n K D ξ x = by
      classical
      exact if k * K < n * #(Finset.univ.filter fun j : Fin k ↦ (D j).1 = x₁) then 1 else 0 := by
  unfold sharpAlg; rfl

/-- `sharpAlg` outputs values in `{0, 1} ⊆ [0, 1]`. -/
theorem isBoundedAlg_sharpAlg (x₁ : 𝒳) (n K : ℕ) :
    IsBoundedAlg (sharpAlg (𝒴 := 𝒴) x₁ n K) := by
  rw [isBoundedAlg_iff]
  intro k D ξ x
  rw [sharpAlg_def]
  classical
  split_ifs <;> norm_num

/-- `sharpAlg` ignores the auxiliary seed `ξ` and is therefore seed-measurable. -/
theorem isSeedMeasurable_sharpAlg (x₁ : 𝒳) (n K : ℕ) :
    IsSeedMeasurable (sharpAlg (𝒴 := 𝒴) x₁ n K) := by
  rw [isSeedMeasurable_iff]
  intro k D x
  have hconst : (fun ξ : ℝ ↦ sharpAlg (𝒴 := 𝒴) x₁ n K D ξ x) =
      fun _ ↦ sharpAlg (𝒴 := 𝒴) x₁ n K D 0 x := by ext ξ; simp [sharpAlg_def]
  rw [hconst]
  exact measurable_const

/-- `derandCondExp` of `sharpAlg` equals its deterministic `{0, 1}` prediction. -/
@[simp]
theorem derandCondExp_sharpAlg (x₁ : 𝒳) (n K : ℕ) {k : ℕ} (D : Fin k → 𝒳 × 𝒴) (x : 𝒳) :
    derandCondExp (A := sharpAlg (𝒴 := 𝒴) x₁ n K) D x =
      sharpAlg (𝒴 := 𝒴) x₁ n K D 0 x := by
  rw [derandCondExp_def]
  have hconst : (fun ξ : ℝ ↦ sharpAlg (𝒴 := 𝒴) x₁ n K D ξ x) =
      fun _ ↦ sharpAlg (𝒴 := 𝒴) x₁ n K D 0 x := by ext ξ; simp [sharpAlg_def]
  rw [hconst, integral_const, probReal_univ, one_smul]

/-- Adversarial dataset `D = ((x_i, y_0))_{i=1}^n` with `x_i = x₁` for `i < K` and `x_i = x₀`
for `i ≥ K`. -/
def sharpDataset (x₀ x₁ : 𝒳) (y₀ : 𝒴) (n K : ℕ) : Fin n → 𝒳 × 𝒴 :=
  fun i ↦ (if i.1 < K then x₁ else x₀, y₀)

/-- Pointwise evaluation of `sharpDataset`. -/
@[simp]
theorem sharpDataset_apply (x₀ x₁ : 𝒳) (y₀ : 𝒴) (n K : ℕ) (i : Fin n) :
    sharpDataset x₀ x₁ y₀ n K i = (if i.1 < K then x₁ else x₀, y₀) := by
  unfold sharpDataset; rfl

private lemma sharpAlg_bagDataset_sharpDataset {x₀ x₁ : 𝒳} (hne : x₀ ≠ x₁) (y₀ : 𝒴)
    {n K : ℕ} (r : List (Fin n)) (x : 𝒳) :
    sharpAlg (𝒴 := 𝒴) x₁ n K (bagDataset (sharpDataset x₀ x₁ y₀ n K) r) 0 x =
      if r.length * K < n * (r.countP fun i ↦ decide (i.1 < K)) then (1 : ℝ) else 0 := by
  classical
  rw [sharpAlg_def]
  have hpred : ∀ j : Fin r.length,
      ((bagDataset (sharpDataset x₀ x₁ y₀ n K) r j).1 = x₁) ↔ r[j.1].1 < K := fun j ↦ by
    rw [bagDataset_apply, sharpDataset_apply]; split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
    · exact ⟨fun heq ↦ absurd heq hne, fun hlt ↦ absurd hlt h⟩
  suffices hcard : #(Finset.univ.filter fun j : Fin r.length ↦ r[j.1].1 < K) =
      r.countP (fun i : Fin n ↦ decide (i.1 < K)) by simp_rw [hpred, hcard]
  clear hpred
  induction r with
  | nil => simp
  | cons a l ih =>
    rw [List.countP_cons, ← ih]
    have hlen : (a :: l).length = l.length + 1 := List.length_cons
    have heq : #(Finset.univ.filter fun j : Fin (a :: l).length ↦ (a :: l)[j.1].1 < K) =
        #(Finset.univ.filter fun j : Fin (l.length + 1) ↦ (a :: l)[j.1].1 < K) :=
      Finset.card_bij (fun j _ ↦ Fin.cast hlen j)
        (fun _ hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h ↦ Fin.cast_injective _ h)
        (fun j hj ↦ ⟨Fin.cast hlen.symm j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, by simp⟩)
    rw [heq, Fin.card_filter_univ_succ]
    by_cases ha : a.1 < K <;> simp [ha, Nat.add_comm]

private lemma sharp_param_bounds {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 1 / 2) :
    let K := 1 + ⌊(n : ℝ) * δ⌋₊
    let h := (m * K) / n
    1 ≤ K ∧ K ≤ n - 1 ∧ h < m ∧
      h = ⌊((m : ℝ) / (n : ℝ)) * (1 + (⌊(n : ℝ) * δ⌋₊ : ℝ))⌋₊ := by
  dsimp only; set f := ⌊(n : ℝ) * δ⌋₊; set K := 1 + f
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hf_nat : 2 * f < n := by
    exact_mod_cast (by nlinarith [Nat.floor_le (show 0 ≤ (n : ℝ) * δ by positivity)] :
      2 * (f : ℝ) < n)
  refine ⟨by omega, by omega, (Nat.div_lt_iff_lt_mul (by omega)).mpr
    (Nat.mul_lt_mul_of_pos_left (by omega : K < n) hm1), ?_⟩
  rw [show ((m : ℝ) / (n : ℝ)) * (1 + (f : ℝ)) = ((m * K : ℕ) : ℝ) / (n : ℝ) by
      dsimp only [K]; push_cast; ring]
  symm; rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ hnR, div_lt_iff₀ hnR]
  refine ⟨by exact_mod_cast Nat.div_mul_le_self (m * K) n, by exact_mod_cast (by
    have := Nat.div_add_mod (m * K) n; have := Nat.mod_lt (m * K) (show 0 < n by omega)
    nlinarith : m * K < ((m * K) / n + 1) * n)⟩

private lemma hypergeometric_step_identity {n m K : ℕ}
    (hm1 : 1 ≤ m) (hmn : m < n) (hK1 : 1 ≤ K) (hKn1 : K ≤ n - 1) :
    let h := (m * K) / n
    ((m : ℝ) * (1 - (K : ℝ) / (n : ℝ)) / ((n : ℝ) - 1)) *
        (TauCeti.Probability.hypergeometricMeasure (n - 2) (K - 1) (m - 1)).real {h} =
      (((m : ℝ) - (h : ℝ)) / (n : ℝ)) *
        (TauCeti.Probability.hypergeometricMeasure (n - 1) (K - 1) m).real {h} := by
  dsimp only; set h := (m * K) / n
  have hh_lt : h < m :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (Nat.mul_lt_mul_of_pos_left (by omega : K < n) hm1)
  rw [TauCeti.Probability.hypergeometricMeasure_real_singleton (by omega : K - 1 ≤ n - 2) h,
    ite_eq_left (by omega : h ≤ m - 1),
    TauCeti.Probability.hypergeometricMeasure_real_singleton (by omega : K - 1 ≤ n - 1) h,
    ite_eq_left hh_lt.le, show n - 2 - (K - 1) = n - K - 1 by omega,
    show m - 1 - h = m - h - 1 by omega, show n - 1 - (K - 1) = n - K by omega]
  have hbin1R : ((n : ℝ) - K) * ((n - K - 1).choose (m - h - 1) : ℝ) =
      ((m : ℝ) - h) * ((n - K).choose (m - h) : ℝ) := by
    rw [← Nat.cast_sub (by omega : K ≤ n), ← Nat.cast_sub hh_lt.le]
    exact_mod_cast (by simpa [Nat.descFactorial_one, Nat.mul_comm] using
      (Nat.descFactorial_mul_choose (m := 1) (by omega : 1 ≤ m - h) (n - K)).symm :
      (n - K) * (n - K - 1).choose (m - h - 1) = (m - h) * (n - K).choose (m - h))
  have hbin2R : ((n : ℝ) - 1) * ((n - 2).choose (m - 1) : ℝ) =
      (m : ℝ) * ((n - 1).choose m : ℝ) := by
    rw [← show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by rw [Nat.cast_sub (by omega)]; norm_num]
    exact_mod_cast (by
      have h0 := (Nat.descFactorial_mul_choose (m := 1) hm1 (n - 1)).symm
      rw [show n - 1 - 1 = n - 2 by omega] at h0
      simpa [Nat.descFactorial_one, Nat.mul_comm] using h0 :
      (n - 1) * (n - 2).choose (m - 1) = m * (n - 1).choose m)
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1R : (n : ℝ) - 1 ≠ 0 := by have : (1 : ℝ) < n := Nat.one_lt_cast.mpr (by omega); linarith
  have hc1 : ((n - 2).choose (m - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega : m - 1 ≤ n - 2))
  have hc2 : ((n - 1).choose m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega : m ≤ n - 1))
  rw [show (1 - (K : ℝ) / n) = ((n : ℝ) - K) / n by field_simp [hnR]]
  field_simp [hnR, hn1R, hc1, hc2]
  linear_combination ((m : ℝ) * ((K - 1).choose h : ℝ) * ((n - 1).choose m : ℝ)) * hbin1R -
    (((K - 1).choose h : ℝ) * ((m : ℝ) - h) * ((n - K).choose (m - h) : ℝ)) * hbin2R

private lemma subbagging_prob_mem_notMem_countP {n m K : ℕ}
    (hm1 : 1 ≤ m) (hmn : m < n) (hK1 : 1 ≤ K)
    {i j : Fin n} (hiK : i.1 < K) (hjK : ¬ j.1 < K) :
    let h := (m * K) / n
    (subbaggingResampling n m hmn.le).toMeasure.real {r : List (Fin n) |
        i ∈ r ∧ j ∉ r ∧ (r.countP fun idx ↦ decide (idx.1 < K)) = h + 1} =
      ((m : ℝ) * ((n : ℝ) - (m : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1))) *
        (TauCeti.Probability.hypergeometricMeasure (n - 2) (K - 1) (m - 1)).real {h} := by
  classical
  dsimp only; set Q := subbaggingResampling n m hmn.le; set h := (m * K) / n
  have hn1 : 1 < n := lt_of_le_of_lt hm1 hmn
  have hn0 : 0 < n := lt_trans Nat.zero_lt_one hn1
  have hij : i ≠ j := fun heq ↦ hjK (heq ▸ hiK)
  have hh_le : h ≤ m - 1 := by
    have : h < m :=
      (Nat.div_lt_iff_lt_mul hn0).mpr (Nat.mul_lt_mul_of_pos_left (by omega : K < n) hm1)
    omega
  let S_good : Set (Finset (Fin n)) :=
    {u : Finset (Fin n) | i ∈ u ∧ j ∉ u ∧ #(u.filter fun idx ↦ idx.1 < K) = h + 1}
  have hae_set :
      ({r : List (Fin n) | i ∈ r ∧ j ∉ r ∧
        (r.countP fun idx ↦ decide (idx.1 < K)) = h + 1} : Set (List (Fin n))).indicator
          (1 : List (Fin n) → ℝ) =ᵐ[Q.toMeasure]
      (List.toFinset ⁻¹' S_good).indicator (1 : List (Fin n) → ℝ) := by
    refine ae_iff_of_countable.mpr fun r hr ↦ ?_
    have hnodup :=
      (mem_subbaggingSupport.mp (mem_subbaggingSupport_of_toMeasure_singleton_ne_zero hr)).2
    have hcnt : (r.countP fun idx ↦ decide (idx.1 < K)) =
        #(r.toFinset.filter fun idx ↦ idx.1 < K) := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnodup.filter _),
        show (r.filter fun idx ↦ decide (idx.1 < K)).toFinset =
          r.toFinset.filter (fun idx ↦ idx.1 < K) by ext idx; simp]
    simp [Set.indicator_apply, S_good, hcnt]
  rw [← integral_indicator_one .of_discrete, integral_congr_ae hae_set,
    integral_indicator_one .of_discrete, Measure.real_def,
    ← Measure.map_apply (measurable_of_countable _) .of_discrete,
    subbaggingResampling_map_toFinset hmn.le,
    ← uniformOn_inter_self ((Finset.univ : Finset (Fin n)).powersetCard m).finite_toSet,
    show (((Finset.univ : Finset (Fin n)).powersetCard m) : Set (Finset (Fin n))) ∩ S_good =
        ((((Finset.univ : Finset (Fin n)).powersetCard m).filter
          (fun u ↦ i ∈ u ∧ j ∉ u ∧ #(u.filter fun idx ↦ idx.1 < K) = h + 1)) :
          Set (Finset (Fin n))) by ext u; simp [S_good],
    uniformOn_apply_finset, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let pop : Finset (Fin n) := (Finset.univ.erase i).erase j
  let mark : Finset (Fin n) := pop.filter (fun idx ↦ idx.1 < K)
  have hcard_pop : #pop = n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
  have hcard_mark : #mark = K - 1 := by
    have hmark_eq : mark = (Finset.univ.filter (fun idx : Fin n ↦ idx.1 < K)).erase i := by
      ext idx
      simp only [mark, pop, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        true_and, and_true]
      exact ⟨fun ⟨⟨_, hne_i⟩, hlt⟩ ↦ ⟨hne_i, hlt⟩,
        fun ⟨hne_i, hlt⟩ ↦ ⟨⟨fun hEq ↦ hjK (hEq ▸ hlt), hne_i⟩, hlt⟩⟩
    rw [hmark_eq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiK⟩),
      card_filter_lt_fin (by omega : K ≤ n)]
  have hcount_good :
      #(((Finset.univ : Finset (Fin n)).powersetCard m).filter
        (fun u ↦ i ∈ u ∧ j ∉ u ∧ #(u.filter fun idx ↦ idx.1 < K) = h + 1)) =
      (K - 1).choose h * (n - K - 1).choose (m - 1 - h) := by
    have hbij :
        #(((Finset.univ : Finset (Fin n)).powersetCard m).filter
          (fun u ↦ i ∈ u ∧ j ∉ u ∧ #(u.filter fun idx ↦ idx.1 < K) = h + 1)) =
        #((pop.powersetCard (m - 1)).filter (fun w ↦ #(w ∩ mark) = h)) := by
      refine Finset.card_bij (fun u _ ↦ u.erase i) ?_
        (fun _ hu₁ _ hu₂ hEq ↦ by
          rw [← Finset.insert_erase (Finset.mem_filter.mp hu₁).2.1,
            ← Finset.insert_erase (Finset.mem_filter.mp hu₂).2.1, hEq]) ?_
      · intro u hu
        obtain ⟨hu_card, hi_u, hj_u, hflt⟩ :=
          (Finset.mem_filter.mp hu).imp_left Finset.mem_powersetCard.mp
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun idx hidx ↦ ?_,
          by rw [Finset.card_erase_of_mem hi_u, hu_card.2]⟩, ?_⟩
        · obtain ⟨hne_i, hmem_u⟩ := Finset.mem_erase.mp hidx
          exact Finset.mem_erase.mpr ⟨fun hEq ↦ hj_u (hEq ▸ hmem_u),
            Finset.mem_erase.mpr ⟨hne_i, Finset.mem_univ _⟩⟩
        · have hinter : u.erase i ∩ mark = (u.filter fun idx ↦ idx.1 < K).erase i := by
            ext idx
            simp only [Finset.mem_inter, Finset.mem_erase, mark, pop, Finset.mem_filter,
              Finset.mem_univ, and_true]
            exact ⟨fun ⟨⟨hne_i, hmem_u⟩, _, hlt⟩ ↦ ⟨hne_i, hmem_u, hlt⟩,
              fun ⟨hne_i, hmem_u, hlt⟩ ↦
                ⟨⟨hne_i, hmem_u⟩, ⟨fun hEq ↦ hj_u (hEq ▸ hmem_u), hne_i⟩, hlt⟩⟩
          rw [hinter, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hi_u, hiK⟩),
            hflt, Nat.add_sub_cancel]
      · intro w hw
        obtain ⟨⟨hw_sub, hw_card⟩, hw_mark⟩ :=
          (Finset.mem_filter.mp hw).imp_left Finset.mem_powersetCard.mp
        have hi_not_w : i ∉ w := fun hiw ↦ by have := hw_sub hiw; simp [pop] at this
        have hj_not_w : j ∉ w := fun hjw ↦ by have := hw_sub hjw; simp [pop] at this
        refine ⟨insert i w, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hi_not_w, hw_card]; omega⟩,
          Finset.mem_insert_self i w, by simp [hij.symm, hj_not_w], ?_⟩,
          Finset.erase_insert hi_not_w⟩
        have hflt_ins : (insert i w).filter (fun idx ↦ idx.1 < K) = insert i (w ∩ mark) := by
          ext idx; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_inter, mark]
          exact ⟨fun ⟨h1, hlt⟩ ↦ h1.elim Or.inl fun hw' ↦ Or.inr ⟨hw', hw_sub hw', hlt⟩,
            fun h1 ↦ h1.elim (fun hEq ↦ ⟨Or.inl hEq, hEq ▸ hiK⟩)
              fun ⟨hw', _, hlt⟩ ↦ ⟨Or.inr hw', hlt⟩⟩
        rw [hflt_ins,
          Finset.card_insert_of_notMem (fun hmem ↦ hi_not_w (Finset.mem_inter.mp hmem).1), hw_mark]
    rw [hbij, Finset.card_filter_powersetCard_card_inter pop mark hh_le,
      Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.filter_subset _ _), hcard_pop, hcard_mark,
      show n - 2 - (K - 1) = n - K - 1 by omega]
  rw [hcount_good, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_mul,
    TauCeti.Probability.hypergeometricMeasure_real_singleton (by omega : K - 1 ≤ n - 2) h,
    ite_eq_left hh_le, show n - 2 - (K - 1) = n - K - 1 by omega]
  have hbin_n : n * (n - 1) * (n - 2).choose (m - 1) = m * (n - m) * n.choose m := by
    have h1' : n * (n - 1).choose (m - 1) = m * n.choose m := by
      simpa [Nat.descFactorial_one, Nat.mul_comm] using
        (Nat.descFactorial_mul_choose (m := 1) hm1 n).symm
    have h2' : (n - 1) * (n - 2).choose (n - m - 1) = (n - m) * (n - 1).choose (n - m) := by
      have h0 := (Nat.descFactorial_mul_choose (m := 1) (by omega : 1 ≤ n - m) (n - 1)).symm
      rw [show n - 1 - 1 = n - 2 by omega] at h0
      simpa [Nat.descFactorial_one, Nat.mul_comm] using h0
    have hsym1 : (n - 1).choose (m - 1) = (n - 1).choose (n - m) := by
      rw [← show n - 1 - (m - 1) = n - m by omega]
      exact (Nat.choose_symm (by omega : m - 1 ≤ n - 1)).symm
    have hsym2 : (n - 2).choose (m - 1) = (n - 2).choose (n - m - 1) := by
      rw [← show n - 2 - (m - 1) = n - m - 1 by omega]
      exact (Nat.choose_symm (by omega : m - 1 ≤ n - 2)).symm
    calc n * (n - 1) * (n - 2).choose (m - 1)
        = n * ((n - 1) * (n - 2).choose (n - m - 1)) := by rw [hsym2]; ring
      _ = (n - m) * (n * (n - 1).choose (m - 1)) := by rw [h2', ← hsym1]; ring
      _ = m * (n - m) * n.choose m := by rw [h1']; ring
  have hbin_nR : (n : ℝ) * ((n : ℝ) - 1) * ((n - 2).choose (m - 1) : ℝ) =
      (m : ℝ) * ((n : ℝ) - m) * (n.choose m : ℝ) := by
    rw [← show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by rw [Nat.cast_sub (by omega)]; norm_num,
      ← Nat.cast_sub hmn.le]; exact_mod_cast hbin_n
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  have hn1R : (n : ℝ) - 1 ≠ 0 := by have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn1; linarith
  have hc_nm : (n.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hmn.le)
  have hc_n2 : ((n - 2).choose (m - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega : m - 1 ≤ n - 2))
  field_simp [hnR, hn1R, hc_nm, hc_n2]
  linear_combination (((K - 1).choose h : ℝ) * ((n - K - 1).choose (m - 1 - h) : ℝ)) * hbin_nR

/-- Exact leave-one-out perturbation formula for `sharpAlg` on `sharpDataset` at any active index
`i` (`i.1 < K`):
`ŷ - ŷ^{\setminus i} = ((m - ⌊mK/n⌋) / n) * P(H = ⌊mK/n⌋)` for
`H ~ HyperGeometric(n - 1, K - 1, m)`. -/
theorem derandBagging_sharpAlg_sub_loo_eq {x₀ x₁ : 𝒳} (hne : x₀ ≠ x₁) (y₀ : 𝒴)
    {n m K : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) (hK1 : 1 ≤ K) (hKn1 : K ≤ n - 1)
    (x : 𝒳) {i : Fin n} (hiK : i.1 < K) :
    derandBagging (A := sharpAlg (𝒴 := 𝒴) x₁ n K)
        (subbaggingResampling n m hmn.le) (sharpDataset x₀ x₁ y₀ n K) x -
      derandBagging (A := sharpAlg (𝒴 := 𝒴) x₁ n K)
        (subbaggingResampling (n - 1) m (Nat.le_pred_of_lt hmn))
        (looDataset (sharpDataset x₀ x₁ y₀ n K) i) x =
      (((m : ℝ) - (((m * K) / n : ℕ) : ℝ)) / (n : ℝ)) *
        (TauCeti.Probability.hypergeometricMeasure (n - 1) (K - 1) m).real {(m * K) / n} := by
  classical
  set Q := subbaggingResampling n m hmn.le
  set D := sharpDataset x₀ x₁ y₀ n K
  set h := (m * K) / n
  have hn1 : 1 < n := lt_of_le_of_lt hm1 hmn
  have hn0 : 0 < n := lt_trans Nat.zero_lt_one hn1
  have hsym := isSymmetricResampling_subbaggingResampling hmn.le
  have hp1 := (isNondegenerateResampling_subbaggingResampling hm1 hmn).inclusionProb_lt_one
  have hAb := isBoundedAlg_sharpAlg (𝒴 := 𝒴) x₁ n K
  have hAm := isSeedMeasurable_sharpAlg (𝒴 := 𝒴) x₁ n K
  have hInt := integrable_derandCondExp hAb hAm Q D x
  rw [← condResampling_subbaggingResampling hmn hsym hn0 hp1]
  let j : Fin n := ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩
  have hjK : ¬ j.1 < K := by dsimp [j]; omega
  set ybar := derandBagging (A := sharpAlg (𝒴 := 𝒴) x₁ n K) Q D x
  set yloo := derandBagging (A := sharpAlg (𝒴 := 𝒴) x₁ n K)
    (condResampling Q hsym hn0 hp1) (looDataset D i) x
  set yr : List (Fin n) → ℝ :=
    fun r ↦ derandCondExp (A := sharpAlg (𝒴 := 𝒴) x₁ n K) (bagDataset D r) x
  have hyr_mem : ∀ r : List (Fin n), yr r ∈ Set.Icc (0 : ℝ) 1 := fun r ↦
    derandCondExp_mem_Icc hAb hAm (bagDataset D r) x
  have hyr_eq : ∀ r ∈ subbaggingSupport n m,
      yr r = if h < (r.countP fun idx ↦ decide (idx.1 < K)) then (1 : ℝ) else 0 := fun r hr ↦ by
    dsimp only [yr, D, h]
    rw [derandCondExp_sharpAlg, sharpAlg_bagDataset_sharpDataset hne y₀ r x,
      (mem_subbaggingSupport.mp hr).1]
    have hlt_iff : (m * K < n * (r.countP fun idx ↦ decide (idx.1 < K))) ↔
        (m * K) / n < (r.countP fun idx ↦ decide (idx.1 < K)) :=
      ⟨fun hlt ↦ Nat.div_lt_of_lt_mul (by linarith), fun hlt ↦ by
        have := Nat.div_add_mod (m * K) n; have := Nat.mod_lt (m * K) hn0
        have := Nat.mul_le_mul_right n hlt; nlinarith⟩
    simp [hlt_iff]
  set Iin : Fin n → ℝ := fun k ↦ ∫ r, yr r * (if k ∈ r then (1 : ℝ) else 0) ∂Q.toMeasure
  have hIin_int : ∀ P : List (Fin n) → Prop, [DecidablePred P] →
      Integrable (fun r ↦ yr r * (if P r then (1 : ℝ) else 0)) Q.toMeasure := fun P _ ↦
    Integrable.of_mem_Icc 0 1 (measurable_of_countable _).aemeasurable (ae_of_all _ fun r ↦ by
      have hr := hyr_mem r; split_ifs
      · rwa [mul_one]
      · simp)
  have hconv := derandBagging_eq_p_mul_add_one_sub_p hsym hn0 hp1 D x i hInt
  have hIin_eq : ∀ k₁ k₂ : Fin n, (k₁.1 < K ↔ k₂.1 < K) → Iin k₁ = Iin k₂ := fun k₁ k₂ hkiff ↦ by
    let σ := Equiv.swap k₁ k₂
    have hmapQ : Q.toMeasure.map (List.map σ) = Q.toMeasure := by
      rw [PMF.toMeasure_map (List.map σ) Q (measurable_of_countable _), hsym.map_list_perm σ]
    have hσ_lt : ∀ idx : Fin n, (σ idx).1 < K ↔ idx.1 < K := fun idx ↦ by
      dsimp only [σ]
      by_cases h1 : idx = k₁
      · subst h1; simp [hkiff]
      · by_cases h2 : idx = k₂
        · subst h2; simp [hkiff.symm]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hae : (fun r : List (Fin n) ↦ yr (r.map σ) * (if k₂ ∈ r.map σ then (1 : ℝ) else 0)) =ᵐ[
        Q.toMeasure] (fun r ↦ yr r * (if k₁ ∈ r then (1 : ℝ) else 0)) := by
      refine ae_iff_of_countable.mpr fun r hr ↦ ?_; dsimp only
      have hr_supp := mem_subbaggingSupport_of_toMeasure_singleton_ne_zero hr
      have hcnt_σ : (r.map σ).countP (fun idx ↦ decide (idx.1 < K)) =
          r.countP (fun idx ↦ decide (idx.1 < K)) := by
        rw [List.countP_map]
        exact List.countP_congr fun idx _ ↦ by simp [Function.comp_apply, hσ_lt idx]
      rw [hyr_eq (r.map σ) ((map_perm_mem_subbaggingSupport σ r).mpr hr_supp), hyr_eq r hr_supp,
        hcnt_σ]
      have hmem : k₂ ∈ r.map σ ↔ k₁ ∈ r := by
        rw [List.mem_map]
        exact ⟨fun ⟨_, hu, huEq⟩ ↦
          (σ.injective (huEq.trans (Equiv.swap_apply_left k₁ k₂).symm)) ▸ hu,
          fun hk1 ↦ ⟨k₁, hk1, Equiv.swap_apply_left k₁ k₂⟩⟩
      simp [hmem]
    calc Iin k₁
        = ∫ r, yr (r.map σ) * (if k₂ ∈ r.map σ then (1 : ℝ) else 0) ∂Q.toMeasure :=
          (integral_congr_ae hae).symm
      _ = ∫ r, yr r * (if k₂ ∈ r then (1 : ℝ) else 0) ∂(Q.toMeasure.map (List.map σ)) :=
          (integral_map (f := fun r : List (Fin n) ↦ yr r * (if k₂ ∈ r then (1 : ℝ) else 0))
            (measurable_of_countable _).aemeasurable
            (measurable_of_countable _).aestronglyMeasurable).symm
      _ = Iin k₂ := by dsimp only [Iin]; rw [hmapQ]
  have hsum_Iin : ∑ k : Fin n, Iin k = (m : ℝ) * ybar := by
    dsimp only [Iin]
    rw [← integral_finsetSum _ fun k _ ↦ hIin_int (fun r ↦ k ∈ r)]
    have hae : (fun r : List (Fin n) ↦ ∑ k : Fin n, yr r * (if k ∈ r then (1 : ℝ) else 0)) =ᵐ[
        Q.toMeasure] (fun r ↦ (m : ℝ) * yr r) := by
      refine ae_iff_of_countable.mpr fun r hr ↦ ?_; dsimp only
      obtain ⟨hlen, hnodup⟩ :=
        mem_subbaggingSupport.mp (mem_subbaggingSupport_of_toMeasure_singleton_ne_zero hr)
      rw [← Finset.mul_sum, Finset.sum_boole, show (Finset.univ.filter fun k : Fin n ↦ k ∈ r) =
          r.toFinset by ext k; simp, List.toFinset_card_of_nodup hnodup, hlen, mul_comm]
    rw [integral_congr_ae hae, integral_const_mul,
      show ybar = ∫ r, yr r ∂Q.toMeasure from
        derandBagging_eq_integral (sharpAlg (𝒴 := 𝒴) x₁ n K) Q D x hInt]
  have hsum_split : ∑ k : Fin n, Iin k = (K : ℝ) * Iin i + ((n : ℝ) - K) * Iin j := by
    let S_act : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ k.1 < K)
    let S_inact : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ ¬ k.1 < K)
    have hunion : (Finset.univ : Finset (Fin n)) = S_act ∪ S_inact := by
      ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        S_act, S_inact, true_iff]; exact em (k.1 < K)
    have hdisj : Disjoint S_act S_inact := Finset.disjoint_left.mpr fun _ hk1 hk2 ↦
      (Finset.mem_filter.mp hk2).2 (Finset.mem_filter.mp hk1).2
    have hcard_act : #S_act = K := card_filter_lt_fin (by omega)
    have hcard_inact : #S_inact = n - K := by
      have := Finset.card_union_of_disjoint hdisj
      rw [← hunion, Finset.card_univ, Fintype.card_fin, hcard_act] at this; omega
    rw [hunion, Finset.sum_union hdisj,
      Finset.sum_congr rfl fun k hk ↦
        hIin_eq k i ⟨fun _ ↦ hiK, fun _ ↦ (Finset.mem_filter.mp hk).2⟩,
      Finset.sum_congr rfl fun k hk ↦
        hIin_eq k j ⟨fun hk' ↦ absurd hk' (Finset.mem_filter.mp hk).2, fun h' ↦ absurd h' hjK⟩,
      Finset.sum_const, Finset.sum_const, hcard_act, hcard_inact, nsmul_eq_mul, nsmul_eq_mul,
      Nat.cast_sub (by omega)]
  have hdiff_event : Iin i - Iin j =
      Q.toMeasure.real {r : List (Fin n) |
        i ∈ r ∧ j ∉ r ∧ (r.countP fun idx ↦ decide (idx.1 < K)) = h + 1} := by
    let τ := Equiv.swap i j
    have hmapτ : Q.toMeasure.map (List.map τ) = Q.toMeasure := by
      rw [PMF.toMeasure_map (List.map τ) Q (measurable_of_countable _), hsym.map_list_perm τ]
    have hdiff_sub : Iin i - Iin j =
        (∫ r, yr r * (if i ∈ r ∧ j ∉ r then (1 : ℝ) else 0) ∂Q.toMeasure) -
          ∫ r, yr r * (if j ∈ r ∧ i ∉ r then (1 : ℝ) else 0) ∂Q.toMeasure := by
      dsimp only [Iin]
      rw [← integral_sub (hIin_int (fun r ↦ i ∈ r)) (hIin_int (fun r ↦ j ∈ r)),
        ← integral_sub (hIin_int (fun r ↦ i ∈ r ∧ j ∉ r)) (hIin_int (fun r ↦ j ∈ r ∧ i ∉ r))]
      exact integral_congr_ae (ae_of_all _ fun r ↦ by
        by_cases hi_r : i ∈ r <;> by_cases hj_r : j ∈ r <;> simp [hi_r, hj_r])
    have hswap_j : ∫ r, yr r * (if j ∈ r ∧ i ∉ r then (1 : ℝ) else 0) ∂Q.toMeasure =
        ∫ r, yr (r.map τ) * (if j ∈ r.map τ ∧ i ∉ r.map τ then (1 : ℝ) else 0) ∂Q.toMeasure :=
      calc ∫ r, yr r * (if j ∈ r ∧ i ∉ r then (1 : ℝ) else 0) ∂Q.toMeasure
          = ∫ r, yr r * (if j ∈ r ∧ i ∉ r then (1 : ℝ) else 0)
              ∂(Q.toMeasure.map (List.map τ)) := by rw [hmapτ]
        _ = ∫ r, yr (r.map τ) * (if j ∈ r.map τ ∧ i ∉ r.map τ then (1 : ℝ) else 0) ∂Q.toMeasure :=
            integral_map
              (f := fun r : List (Fin n) ↦ yr r * (if j ∈ r ∧ i ∉ r then (1 : ℝ) else 0))
              (measurable_of_countable _).aemeasurable
              (measurable_of_countable _).aestronglyMeasurable
    have hint2' : Integrable
        (fun r ↦ yr (r.map τ) * (if j ∈ r.map τ ∧ i ∉ r.map τ then (1 : ℝ) else 0)) Q.toMeasure :=
      Integrable.of_mem_Icc 0 1 (measurable_of_countable _).aemeasurable (ae_of_all _ fun r ↦ by
        have hr := hyr_mem (r.map τ); split_ifs
        · rwa [mul_one]
        · simp)
    rw [hdiff_sub, hswap_j, ← integral_sub (hIin_int (fun r ↦ i ∈ r ∧ j ∉ r)) hint2']
    have hae_diff : (fun r : List (Fin n) ↦
        yr r * (if i ∈ r ∧ j ∉ r then (1 : ℝ) else 0) -
          yr (r.map τ) * (if j ∈ r.map τ ∧ i ∉ r.map τ then (1 : ℝ) else 0)) =ᵐ[Q.toMeasure]
        {r : List (Fin n) |
          i ∈ r ∧ j ∉ r ∧ (r.countP fun idx ↦ decide (idx.1 < K)) = h + 1}.indicator
          (fun _ ↦ (1 : ℝ)) := by
      refine ae_iff_of_countable.mpr fun r hr ↦ ?_; dsimp only
      have hr_supp := mem_subbaggingSupport_of_toMeasure_singleton_ne_zero hr
      have hnodup := (mem_subbaggingSupport.mp hr_supp).2
      have hmem_τ : (j ∈ r.map τ ∧ i ∉ r.map τ) ↔ (i ∈ r ∧ j ∉ r) := by
        simp only [List.mem_map]
        exact ⟨fun ⟨⟨_, hu, huEq⟩, hni⟩ ↦
            ⟨(τ.injective (huEq.trans (Equiv.swap_apply_left i j).symm)) ▸ hu,
              fun hjr ↦ hni ⟨j, hjr, Equiv.swap_apply_right i j⟩⟩,
          fun ⟨hir, hjr⟩ ↦ ⟨⟨i, hir, Equiv.swap_apply_left i j⟩, fun ⟨_, hu, huEq⟩ ↦
            hjr ((τ.injective (huEq.trans (Equiv.swap_apply_right i j).symm)) ▸ hu)⟩⟩
      rw [hyr_eq r hr_supp, hyr_eq (r.map τ) ((map_perm_mem_subbaggingSupport τ r).mpr hr_supp)]
      simp only [hmem_τ]
      by_cases hij_r : i ∈ r ∧ j ∉ r
      · obtain ⟨hir, hjnr⟩ := hij_r
        have hcnt_map : ((r.map τ).countP fun idx ↦ decide (idx.1 < K)) + 1 =
            (r.countP fun idx ↦ decide (idx.1 < K)) := by
          rw [List.countP_map, List.countP_eq_length_filter, List.countP_eq_length_filter,
            ← List.toFinset_card_of_nodup (hnodup.filter _),
            ← List.toFinset_card_of_nodup (hnodup.filter _)]
          have hfinset_eq : (r.filter fun idx ↦ decide (idx.1 < K)).toFinset =
              insert i (r.filter fun idx ↦ decide ((τ idx).1 < K)).toFinset := by
            ext u; simp only [List.mem_toFinset, List.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hur, huK⟩
              by_cases hui : u = i
              · exact Or.inl hui
              · refine Or.inr ⟨hur, ?_⟩
                rw [decide_eq_true_eq] at huK ⊢
                simpa [τ, Equiv.swap_apply_of_ne_of_ne hui (fun hEq : u = j ↦ hjnr (hEq ▸ hur))]
                  using huK
            · rintro (rfl | ⟨hur, huτK⟩)
              · exact ⟨hir, decide_eq_true hiK⟩
              · refine ⟨hur, ?_⟩; rw [decide_eq_true_eq] at huτK ⊢
                by_cases hui : u = i
                · subst hui; exact hiK
                · have huj : u ≠ j := fun hEq ↦ hjnr (hEq ▸ hur)
                  rwa [Equiv.swap_apply_of_ne_of_ne hui huj] at huτK
          rw [hfinset_eq, Finset.card_insert_of_notMem (by simp [τ, hjK])]; rfl
        have hir' : i ∈ r ∧ j ∉ r := ⟨hir, hjnr⟩
        set c := r.countP fun idx ↦ decide (idx.1 < K) with hc_def
        set c' := (r.map τ).countP fun idx ↦ decide (idx.1 < K)
        rw [ite_eq_left hir', mul_one, mul_one, Set.indicator_apply]
        by_cases hc : c = h + 1
        · rw [ite_eq_left (by omega : h < c), ite_eq_right (by omega : ¬ h < c'),
            ite_eq_left (show r ∈ {r : List (Fin n) |
              i ∈ r ∧ j ∉ r ∧ (r.countP fun idx ↦ decide (idx.1 < K)) = h + 1}
              from ⟨hir, hjnr, hc_def ▸ hc⟩)]
          norm_num
        · rw [ite_eq_right (show r ∉ {r : List (Fin n) |
              i ∈ r ∧ j ∉ r ∧ (r.countP fun idx ↦ decide (idx.1 < K)) = h + 1}
              from fun hm ↦ hc (hc_def.symm ▸ hm.2.2))]
          by_cases hc1 : h < c
          · rw [ite_eq_left hc1, ite_eq_left (by omega : h < c'), sub_self]
          · rw [ite_eq_right hc1, ite_eq_right (by omega : ¬ h < c'), sub_self]
      · rw [ite_eq_right hij_r, mul_zero, mul_zero, sub_self, Set.indicator_apply,
          ite_eq_right (show r ∉ {r | i ∈ r ∧ j ∉ r ∧ _} from fun hm ↦ hij_r ⟨hm.1, hm.2.1⟩)]
    rw [integral_congr_ae hae_diff, integral_indicator .of_discrete,
      setIntegral_const, smul_eq_mul, mul_one]
  have hp_eq : inclusionProb Q = (m : ℝ) / n := inclusionProb_subbaggingResampling hmn.le hn0
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  have hn1R : (n : ℝ) - 1 ≠ 0 := by have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn1; linarith
  have hnmR : (n : ℝ) - m ≠ 0 := by have : (m : ℝ) < n := Nat.cast_lt.mpr hmn; linarith
  have hconv' : (1 - inclusionProb Q) * (ybar - yloo) = Iin i - inclusionProb Q * ybar := by
    change (1 - inclusionProb Q) * yloo + Iin i = ybar at hconv; linarith
  have hy_diff : ybar - yloo =
      ((m : ℝ) * (1 - (K : ℝ) / (n : ℝ)) / ((n : ℝ) - 1)) *
        (TauCeti.Probability.hypergeometricMeasure (n - 2) (K - 1) (m - 1)).real {h} := by
    have hstep1 : ((n : ℝ) - m) * (ybar - yloo) = ((n : ℝ) - K) * (Iin i - Iin j) := by
      have hm_conv := congrArg ((n : ℝ) * ·) hconv'
      rw [hp_eq] at hm_conv
      have hlhs : (n : ℝ) * ((1 - (m : ℝ) / n) * (ybar - yloo)) =
          ((n : ℝ) - m) * (ybar - yloo) := by field_simp [hnR]
      have hrhs : (n : ℝ) * (Iin i - (m : ℝ) / n * ybar) = (n : ℝ) * Iin i - (m : ℝ) * ybar := by
        field_simp [hnR]
      linarith [hsum_Iin, hsum_split]
    rw [hdiff_event, subbagging_prob_mem_notMem_countP hm1 hmn hK1 hiK hjK] at hstep1
    rw [show 1 - (K : ℝ) / n = ((n : ℝ) - K) / n by field_simp [hnR]]
    apply mul_left_cancel₀ hnmR; rw [hstep1]
    change ((n : ℝ) - K) * ((m : ℝ) * ((n : ℝ) - m) / ((n : ℝ) * ((n : ℝ) - 1)) *
        (TauCeti.Probability.hypergeometricMeasure (n - 2) (K - 1) (m - 1)).real {h}) = _
    field_simp [hnR, hn1R]
  exact hy_diff.trans (hypergeometric_step_identity hm1 hmn hK1 hKn1)

/-- Tightness of the subbagging stability bound: for any `[Nontrivial 𝒳]`, `[Nonempty 𝒴]`,
`1 ≤ m < n`, and `δ ∈ (0, 1 / 2)`, there is a single `[0, 1]`-bounded seed-measurable base
algorithm (`sharpAlg`) for which derandomized subbagging fails to be `(ε, δ)`-stable for every
`ε < (1 - δ - n⁻¹) * (m / n) * P(H = ⌊(m / n) * (1 + ⌊n * δ⌋)⌋)` with
`H ~ HyperGeometric(n - 1, ⌊n * δ⌋, m)`. -/
theorem not_isDerandBaggingAverageCaseStable_sharpAlg [Nontrivial 𝒳] [Nonempty 𝒴]
    {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 1 / 2) :
    ∃ x₁ : 𝒳,
      IsBoundedAlg (sharpAlg (𝒴 := 𝒴) x₁ n (1 + ⌊(n : ℝ) * δ⌋₊)) ∧
      IsSeedMeasurable (sharpAlg (𝒴 := 𝒴) x₁ n (1 + ⌊(n : ℝ) * δ⌋₊)) ∧
      ∀ ⦃ε : ℝ⦄,
        ε < (1 - δ - (n : ℝ)⁻¹) * ((m : ℝ) / (n : ℝ)) *
          (TauCeti.Probability.hypergeometricMeasure (n - 1) ⌊(n : ℝ) * δ⌋₊ m).real
            {⌊((m : ℝ) / (n : ℝ)) * (1 + (⌊(n : ℝ) * δ⌋₊ : ℝ))⌋₊} →
        ¬ IsDerandBaggingAverageCaseStable
            (sharpAlg (𝒴 := 𝒴) x₁ n (1 + ⌊(n : ℝ) * δ⌋₊))
            (subbaggingResampling n m hmn.le)
            (subbaggingResampling (n - 1) m (Nat.le_pred_of_lt hmn)) ε δ := by
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne 𝒳
  obtain ⟨y₀⟩ := ‹Nonempty 𝒴›
  set f := ⌊(n : ℝ) * δ⌋₊; set K := 1 + f; set h := (m * K) / n
  obtain ⟨hK1, hKn1, _, hfloor_eq⟩ := sharp_param_bounds hm1 hmn hδ0 hδ2
  refine ⟨x₁, isBoundedAlg_sharpAlg x₁ n K, isSeedMeasurable_sharpAlg x₁ n K, fun ε hε ↦ ?_⟩
  rw [isDerandBaggingAverageCaseStable_iff]; push Not
  refine ⟨sharpDataset x₀ x₁ y₀ n K, x₀, ?_⟩
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hm_sub_h : (1 - δ - (n : ℝ)⁻¹) * ((m : ℝ) / (n : ℝ)) ≤ ((m : ℝ) - (h : ℝ)) / (n : ℝ) := by
    have hh_le : (h : ℝ) ≤ (m : ℝ) * (K : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hnR]; exact_mod_cast Nat.div_mul_le_self (m * K) n
    have hK_le : (K : ℝ) ≤ 1 + (n : ℝ) * δ := by
      dsimp only [K]; push_cast; linarith [Nat.floor_le (mul_nonneg hnR.le hδ0.le)]
    have h1 : (m : ℝ) * (K : ℝ) / (n : ℝ) ≤ (m : ℝ) * (δ + (n : ℝ)⁻¹) :=
      (by gcongr : (m : ℝ) * (K : ℝ) / (n : ℝ) ≤ (m : ℝ) * (1 + (n : ℝ) * δ) / (n : ℝ)).trans_eq
        (by field_simp [hnR.ne']; ring)
    have h2 : (1 - δ - (n : ℝ)⁻¹) * (m : ℝ) ≤ (m : ℝ) - (h : ℝ) := by linarith
    exact (by ring : (1 - δ - (n : ℝ)⁻¹) * ((m : ℝ) / (n : ℝ)) =
      ((1 - δ - (n : ℝ)⁻¹) * (m : ℝ)) / (n : ℝ)).trans_le (by gcongr)
  have hpert_gt : ∀ i : Fin n, i.1 < K →
      ε < |derandBagging (A := sharpAlg (𝒴 := 𝒴) x₁ n K)
            (subbaggingResampling n m hmn.le) (sharpDataset x₀ x₁ y₀ n K) x₀ -
          derandBagging (A := sharpAlg (𝒴 := 𝒴) x₁ n K)
            (subbaggingResampling (n - 1) m (Nat.le_pred_of_lt hmn))
            (looDataset (sharpDataset x₀ x₁ y₀ n K) i) x₀| := fun i hiK ↦ by
    have hdiff := derandBagging_sharpAlg_sub_loo_eq (𝒴 := 𝒴) hne y₀ hm1 hmn hK1 hKn1 x₀ hiK
    rw [show K - 1 = f by dsimp [K]; omega] at hdiff
    rw [← hfloor_eq] at hε
    exact ((hε.trans_le (mul_le_mul_of_nonneg_right hm_sub_h measureReal_nonneg)).trans_eq
      hdiff.symm).trans_le (le_abs_self _)
  let S_act : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.1 < K)
  have hsum_ge : (K : ℝ) ≤ ∑ i : Fin n,
      (if ε < |derandBagging (A := sharpAlg (𝒴 := 𝒴) x₁ n K)
          (subbaggingResampling n m hmn.le) (sharpDataset x₀ x₁ y₀ n K) x₀ -
        derandBagging (A := sharpAlg (𝒴 := 𝒴) x₁ n K)
          (subbaggingResampling (n - 1) m (Nat.le_pred_of_lt hmn))
          (looDataset (sharpDataset x₀ x₁ y₀ n K) i) x₀|
        then (1 : ℝ) else 0) :=
    calc (K : ℝ) = ∑ _i ∈ S_act, (1 : ℝ) := by
            rw [Finset.sum_const, card_filter_lt_fin (by omega), nsmul_eq_mul, mul_one]
      _ = ∑ i ∈ S_act, _ := Finset.sum_congr rfl fun i hi ↦
            (ite_eq_left (hpert_gt i (Finset.mem_filter.mp hi).2)).symm
      _ ≤ ∑ i ∈ Finset.univ, _ := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by split_ifs <;> norm_num
  have hK_gt : δ < (n : ℝ)⁻¹ * (K : ℝ) := by
    rw [lt_inv_mul_iff₀ hnR]
    have : (n : ℝ) * δ < (K : ℝ) := by
      dsimp only [K, f]; push_cast; linarith [Nat.lt_floor_add_one ((n : ℝ) * δ)]
    linarith
  exact hK_gt.trans_le (mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hnR.le))

/-- `condResampling` form of the tightness lower bound, stated directly against
`condResampling (subbaggingResampling n m hmn.le) ...`. -/
theorem not_isDerandBaggingAverageCaseStable_sharpAlg_condResampling
    [Nontrivial 𝒳] [Nonempty 𝒴]
    {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 1 / 2) :
    ∃ x₁ : 𝒳,
      IsBoundedAlg (sharpAlg (𝒴 := 𝒴) x₁ n (1 + ⌊(n : ℝ) * δ⌋₊)) ∧
      IsSeedMeasurable (sharpAlg (𝒴 := 𝒴) x₁ n (1 + ⌊(n : ℝ) * δ⌋₊)) ∧
      ∀ ⦃ε : ℝ⦄,
        ε < (1 - δ - (n : ℝ)⁻¹) * ((m : ℝ) / (n : ℝ)) *
          (TauCeti.Probability.hypergeometricMeasure (n - 1) ⌊(n : ℝ) * δ⌋₊ m).real
            {⌊((m : ℝ) / (n : ℝ)) * (1 + (⌊(n : ℝ) * δ⌋₊ : ℝ))⌋₊} →
        ¬ IsDerandBaggingAverageCaseStable
            (sharpAlg (𝒴 := 𝒴) x₁ n (1 + ⌊(n : ℝ) * δ⌋₊))
            (subbaggingResampling n m hmn.le)
            (condResampling (subbaggingResampling n m hmn.le)
              (isSymmetricResampling_subbaggingResampling hmn.le)
              (lt_of_le_of_lt (Nat.zero_le m) hmn)
              (isNondegenerateResampling_subbaggingResampling hm1 hmn).inclusionProb_lt_one)
            ε δ := by
  simp_rw [condResampling_subbaggingResampling hmn]
  exact not_isDerandBaggingAverageCaseStable_sharpAlg hm1 hmn hδ0 hδ2

/-- Existential formulation of the subbagging tightness theorem: there exists a single
`[0, 1]`-bounded seed-measurable learning algorithm `A : LearningAlg 𝒳 𝒴` whose derandomized
subbagged predictor fails `(ε, δ)`-stability for every
`ε < (1 - δ - n⁻¹) * (m / n) * P(H = ⌊(m / n) * (1 + ⌊n * δ⌋)⌋)`. -/
theorem exists_alg_not_subbagging_averageCaseStable [Nontrivial 𝒳] [Nonempty 𝒴]
    {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 1 / 2) :
    ∃ A : LearningAlg 𝒳 𝒴,
      IsBoundedAlg A ∧ IsSeedMeasurable A ∧
      ∀ ⦃ε : ℝ⦄,
        ε < (1 - δ - (n : ℝ)⁻¹) * ((m : ℝ) / (n : ℝ)) *
          (TauCeti.Probability.hypergeometricMeasure (n - 1) ⌊(n : ℝ) * δ⌋₊ m).real
            {⌊((m : ℝ) / (n : ℝ)) * (1 + (⌊(n : ℝ) * δ⌋₊ : ℝ))⌋₊} →
        ¬ IsDerandBaggingAverageCaseStable A
            (subbaggingResampling n m hmn.le)
            (condResampling (subbaggingResampling n m hmn.le)
              (isSymmetricResampling_subbaggingResampling hmn.le)
              (lt_of_le_of_lt (Nat.zero_le m) hmn)
              (isNondegenerateResampling_subbaggingResampling hm1 hmn).inclusionProb_lt_one)
            ε δ := by
  obtain ⟨x₁, hAb, hAm, hnot⟩ :=
    not_isDerandBaggingAverageCaseStable_sharpAlg_condResampling (𝒳 := 𝒳) (𝒴 := 𝒴)
      hm1 hmn hδ0 hδ2
  exact ⟨sharpAlg x₁ n (1 + ⌊(n : ℝ) * δ⌋₊), hAb, hAm, hnot⟩

end TightnessLowerBound

end Papers.arxiv_2301_12600
