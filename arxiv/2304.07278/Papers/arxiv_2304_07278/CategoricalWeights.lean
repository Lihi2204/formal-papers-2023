module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Yuling Yan, Yuxin Chen, Jianqing
   Fan, "Minimax-Optimal Reward-Agnostic Exploration in Reinforcement Learning",
   arXiv:2304.07278, https://arxiv.org/abs/2304.07278, DOI:
   https://doi.org/10.1287/moor.2024.0538. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.Bennett
public import PaperLib.Probability.Concentration.EmpiricalBernstein
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import PaperLib.Probability.Concentration.SubGamma
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.Bernstein
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Categorical Weights, Weighted Mean/Variance, and Single-Function Empirical Bernstein

Standard-axiom categorical weight definitions and single-function empirical Bernstein & variance
concentration bounds for model-based offline RL (`analysis.tex`
and `analysis_free.tex`).

## Main declarations

- `Papers.arxiv_2304_07278.empiricalCatWeight`
- `Papers.arxiv_2304_07278.weightMean`
- `Papers.arxiv_2304_07278.weightVariance`
- `Papers.arxiv_2304_07278.iIndepFun.measureReal_weightVariance_gt_le_of_ge_one`
- `Papers.arxiv_2304_07278.iIndepFun.measureReal_weightVariance_gt_le`
- `Papers.arxiv_2304_07278.iIndepFun.measureReal_abs_weightMean_sub_gt_empiricalBernstein_le`

## Source correspondence

- `offline-algorithm.tex`: eq. (33), eq. (52):
  `empiricalCatWeight`, `weightMean`, `weightVariance`.
- `analysis.tex`: Lemma `\label{lem:model-based-offline-prior}`
  (ll. 98–129): `measureReal_weightVariance_gt_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2304_07278

/-! ### 1. Empirical categorical kernel, weighted mean, and weighted variance -/

section CategoricalWeights

variable {S : Type*}

/-- Empirical categorical probability weight assigned to state `s'` by a sample `x : Fin m → S`,
totalized to `0` when `m = 0`. -/
def empiricalCatWeight {m : ℕ} [DecidableEq S] (x : Fin m → S) (s' : S) : ℝ :=
  if m = 0 then 0 else (∑ i : Fin m, if x i = s' then (1 : ℝ) else 0) / (m : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2304_07278.empiricalCatWeight`. -/
theorem empiricalCatWeight_def {m : ℕ} [DecidableEq S] (x : Fin m → S) (s' : S) :
    empiricalCatWeight x s' =
      if m = 0 then 0 else (∑ i : Fin m, if x i = s' then (1 : ℝ) else 0) / (m : ℝ) := rfl

@[simp, grind =]
theorem empiricalCatWeight_zero [DecidableEq S] (x : Fin 0 → S) (s' : S) :
    empiricalCatWeight x s' = 0 := by
  simp [empiricalCatWeight_def]

/-- Weighted expectation `∑ s' : S, w s' * V s'` over a finite state space `S`. -/
def weightMean [Fintype S] (w : S → ℝ) (V : S → ℝ) : ℝ :=
  ∑ s' : S, w s' * V s'

/-- Definitional unfolding of `Papers.arxiv_2304_07278.weightMean`. -/
theorem weightMean_def [Fintype S] (w : S → ℝ) (V : S → ℝ) :
    weightMean w V = ∑ s' : S, w s' * V s' := rfl

/-- Weighted variance `∑ s' : S, w s' * (V s' - weightMean w V) ^ 2` over a finite state space
`S`. -/
def weightVariance [Fintype S] (w : S → ℝ) (V : S → ℝ) : ℝ :=
  ∑ s' : S, w s' * (V s' - weightMean w V) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2304_07278.weightVariance`. -/
theorem weightVariance_def [Fintype S] (w : S → ℝ) (V : S → ℝ) :
    weightVariance w V = ∑ s' : S, w s' * (V s' - weightMean w V) ^ 2 := rfl

@[simp, grind =]
theorem weightMean_zero_left [Fintype S] (V : S → ℝ) :
    weightMean (fun _ ↦ (0 : ℝ)) V = 0 := by
  simp [weightMean_def]

@[simp, grind =]
theorem weightVariance_zero_left [Fintype S] (V : S → ℝ) :
    weightVariance (fun _ ↦ (0 : ℝ)) V = 0 := by
  simp [weightVariance_def]

@[simp, grind =]
theorem weightMean_empiricalCatWeight_zero [Fintype S] [DecidableEq S]
    (x : Fin 0 → S) (V : S → ℝ) :
    weightMean (empiricalCatWeight x) V = 0 := by
  simp [weightMean_def]

@[simp, grind =]
theorem weightVariance_empiricalCatWeight_zero [Fintype S] [DecidableEq S]
    (x : Fin 0 → S) (V : S → ℝ) :
    weightVariance (empiricalCatWeight x) V = 0 := by
  simp [weightVariance_def]

/-- Every empirical categorical weight is nonnegative. -/
theorem empiricalCatWeight_nonneg {m : ℕ} [DecidableEq S] (x : Fin m → S) (s' : S) :
    0 ≤ empiricalCatWeight x s' := by
  rw [empiricalCatWeight_def]
  split_ifs
  · exact le_rfl
  · refine div_nonneg (Finset.sum_nonneg fun _ _ ↦ ?_) (Nat.cast_nonneg _)
    split_ifs <;> norm_num

/-- Over a finite state space `S`, empirical categorical weights sum to `1` whenever `1 ≤ m`. -/
@[simp, grind =]
theorem sum_empiricalCatWeight [Fintype S] [DecidableEq S] {m : ℕ} (hm : 1 ≤ m)
    (x : Fin m → S) :
    ∑ s' : S, empiricalCatWeight x s' = 1 := by
  have hm0 : m ≠ 0 := by omega
  have hmr : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  simp_rw [empiricalCatWeight_def]
  simp only [hm0, ↓reduceIte]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp [hmr]

/-- For `1 ≤ m`, `weightMean (empiricalCatWeight x) V` equals `sampleMean (V ∘ x)`. -/
@[simp, grind =]
theorem weightMean_empiricalCatWeight [Fintype S] [DecidableEq S] {m : ℕ} (hm : 1 ≤ m)
    (x : Fin m → S) (V : S → ℝ) :
    weightMean (empiricalCatWeight x) V = sampleMean (V ∘ x) := by
  have hm0 : m ≠ 0 := by omega
  rw [weightMean_def, sampleMean_apply, Fintype.card_fin]
  simp_rw [empiricalCatWeight_def]
  simp only [hm0, ↓reduceIte, div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- For `1 ≤ m`, weighted sums against `empiricalCatWeight x` compute sample averages of arbitrary
functions `f : S → ℝ`. -/
theorem sum_empiricalCatWeight_mul [Fintype S] [DecidableEq S] {m : ℕ} (hm : 1 ≤ m)
    (x : Fin m → S) (f : S → ℝ) :
    ∑ s' : S, empiricalCatWeight x s' * f s' = (∑ i : Fin m, f (x i)) / (m : ℝ) := by
  simpa [weightMean_def, sampleMean_apply] using weightMean_empiricalCatWeight hm x f

/-- For `1 ≤ m`, `weightVariance (empiricalCatWeight x) V` equals the population-normalized
empirical variance `(∑ i : Fin m, (V (x i) - sampleMean (V ∘ x)) ^ 2) / m`. -/
theorem weightVariance_empiricalCatWeight [Fintype S] [DecidableEq S] {m : ℕ} (hm : 1 ≤ m)
    (x : Fin m → S) (V : S → ℝ) :
    weightVariance (empiricalCatWeight x) V =
      (∑ i : Fin m, (V (x i) - sampleMean (V ∘ x)) ^ 2) / (m : ℝ) := by
  rw [weightVariance_def, weightMean_empiricalCatWeight hm x V]
  exact sum_empiricalCatWeight_mul hm x (fun s' ↦ (V s' - sampleMean (V ∘ x)) ^ 2)

/-- For `2 ≤ m`, `unbiasedSampleVariance (V ∘ x)` equals `(m / (m - 1)) * weightVariance`. -/
theorem unbiasedSampleVariance_eq_div_mul_weightVariance [Fintype S] [DecidableEq S]
    {m : ℕ} (hm : 2 ≤ m) (x : Fin m → S) (V : S → ℝ) :
    unbiasedSampleVariance (V ∘ x) =
      ((m : ℝ) / ((m : ℝ) - 1)) * weightVariance (empiricalCatWeight x) V := by
  have hm1 : 1 ≤ m := by omega
  have hmr : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [unbiasedSampleVariance_def, Fintype.card_fin, weightVariance_empiricalCatWeight hm1 x V]
  simp only [Function.comp_apply]
  field_simp [hmr]

/-- For `2 ≤ m`, `unbiasedSampleVariance (V ∘ x) ≤ 2 * weightVariance (empiricalCatWeight x) V`. -/
theorem unbiasedSampleVariance_le_two_mul_weightVariance [Fintype S] [DecidableEq S]
    {m : ℕ} (hm : 2 ≤ m) (x : Fin m → S) (V : S → ℝ) :
    unbiasedSampleVariance (V ∘ x) ≤ 2 * weightVariance (empiricalCatWeight x) V := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hvar_nn : 0 ≤ weightVariance (empiricalCatWeight x) V := by
    rw [weightVariance_def]
    exact Finset.sum_nonneg fun s' _ ↦
      mul_nonneg (empiricalCatWeight_nonneg x s') (sq_nonneg _)
  have hcoef : (m : ℝ) / ((m : ℝ) - 1) ≤ 2 := by
    rw [div_le_iff₀ hm1_pos]
    linarith
  rw [unbiasedSampleVariance_eq_div_mul_weightVariance hm x V]
  exact mul_le_mul_of_nonneg_right hcoef hvar_nn

section ProbabilityWeightProps

variable [Fintype S] {w w' : S → ℝ}

/-- Weighted variance is nonnegative whenever all weights are nonnegative. -/
theorem weightVariance_nonneg (hw : ∀ s', 0 ≤ w s') (V : S → ℝ) : 0 ≤ weightVariance w V :=
  Finset.sum_nonneg fun s' _ ↦ mul_nonneg (hw s') (sq_nonneg _)

/-- Every constant function has zero weighted variance. -/
@[simp]
theorem weightVariance_const (w : S → ℝ) (c : ℝ) (hw_sum : ∑ s' : S, w s' = 1) :
    weightVariance w (fun _ ↦ c) = 0 := by
  have hmean : weightMean w (fun _ ↦ c) = c := by
    rw [weightMean_def, ← Finset.sum_mul, hw_sum, one_mul]
  simp [weightVariance_def, hmean]

/-- Affine transformation law for `weightMean` when weights sum to `1`. -/
theorem weightMean_affine (hw_sum : ∑ s' : S, w s' = 1) (V : S → ℝ) (c d : ℝ) :
    weightMean w (fun s ↦ c * V s + d) = c * weightMean w V + d := by
  rw [weightMean_def, weightMean_def]
  simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm _ c]
  rw [← Finset.mul_sum, ← Finset.sum_mul, hw_sum, one_mul]

/-- Affine transformation law for `weightVariance` when weights sum to `1`. -/
theorem weightVariance_affine (hw_sum : ∑ s' : S, w s' = 1) (V : S → ℝ) (c d : ℝ) :
    weightVariance w (fun s ↦ c * V s + d) = c ^ 2 * weightVariance w V := by
  rw [weightVariance_def, weightMean_affine hw_sum V c d, weightVariance_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  ring

/-- Exact parallel-axis identity for weighted variance:
`∑ s', w s' * (V s' - μ₀) ^ 2 = weightVariance w V + (weightMean w V - μ₀) ^ 2`. -/
theorem sum_mul_sq_sub_eq_weightVariance_add (hw_sum : ∑ s' : S, w s' = 1)
    (V : S → ℝ) (μ₀ : ℝ) :
    ∑ s' : S, w s' * (V s' - μ₀) ^ 2 = weightVariance w V + (weightMean w V - μ₀) ^ 2 := by
  set μ : ℝ := weightMean w V
  have hcross : ∑ s' : S, w s' * (V s' - μ) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← weightMean_def, ← Finset.sum_mul, hw_sum, one_mul, sub_self]
  have hexp : ∀ s' : S, w s' * (V s' - μ₀) ^ 2 =
      w s' * (V s' - μ) ^ 2 + 2 * (μ - μ₀) * (w s' * (V s' - μ)) +
        w s' * (μ - μ₀) ^ 2 := fun s' ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero,
    ← Finset.sum_mul]
  rw [hw_sum, one_mul, ← weightVariance_def]

/-- For any reference scalar `μ₀`, `weightVariance w V ≤ ∑ s', w s' * (V s' - μ₀) ^ 2`. -/
theorem weightVariance_le_second_moment_sub (hw_sum : ∑ s' : S, w s' = 1)
    (V : S → ℝ) (μ₀ : ℝ) :
    weightVariance w V ≤ ∑ s' : S, w s' * (V s' - μ₀) ^ 2 := by
  rw [sum_mul_sq_sub_eq_weightVariance_add hw_sum V μ₀]
  linarith [sq_nonneg (weightMean w V - μ₀)]

/-- Linearity of `weightMean` under pointwise addition. -/
theorem weightMean_add (w V W : S → ℝ) :
    weightMean w (V + W) = weightMean w V + weightMean w W := by
  simp [weightMean_def, mul_add, Finset.sum_add_distrib]

/-- Young/Cauchy variance inequality: for any `η > 0`,
`weightVariance w (V + W) ≤ (1 + η) * weightVariance w V + (1 + 1 / η) * weightVariance w W`. -/
theorem weightVariance_add_le_young (hw : ∀ s', 0 ≤ w s') (V W : S → ℝ) {η : ℝ} (hη : 0 < η) :
    weightVariance w (V + W) ≤
      (1 + η) * weightVariance w V + (1 + 1 / η) * weightVariance w W := by
  rw [weightVariance_def, weightMean_add, weightVariance_def, weightVariance_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s' _ ↦ ?_
  set a : ℝ := V s' - weightMean w V
  set b : ℝ := W s' - weightMean w W
  have hpt : (a + b) ^ 2 ≤ (1 + η) * a ^ 2 + (1 + 1 / η) * b ^ 2 := by
    have hsq : 0 ≤ (√η * a - b / √η) ^ 2 := sq_nonneg _
    have hsqrt_ne : √η ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
    have hsq_eta : √η ^ 2 = η := Real.sq_sqrt hη.le
    have hdiv_sq : (b / √η) ^ 2 = (1 / η) * b ^ 2 := by
      rw [div_pow, hsq_eta]; ring
    have hcross : 2 * (√η * a) * (b / √η) = 2 * a * b := by
      field_simp [hsqrt_ne]
    have hexp : (√η * a - b / √η) ^ 2 =
        (1 + η) * a ^ 2 + (1 + 1 / η) * b ^ 2 - (a + b) ^ 2 := by
      calc (√η * a - b / √η) ^ 2
          = (√η ^ 2) * a ^ 2 - 2 * (√η * a) * (b / √η) + (b / √η) ^ 2 := by ring
        _ = η * a ^ 2 - 2 * a * b + (1 / η) * b ^ 2 := by rw [hsq_eta, hcross, hdiv_sq]
        _ = (1 + η) * a ^ 2 + (1 + 1 / η) * b ^ 2 - (a + b) ^ 2 := by ring
    linarith
  have hsum_eq : (V + W) s' - (weightMean w V + weightMean w W) = a + b := by
    dsimp only [a, b, Pi.add_apply]; ring
  rw [hsum_eq]
  calc w s' * (a + b) ^ 2
      ≤ w s' * ((1 + η) * a ^ 2 + (1 + 1 / η) * b ^ 2) := mul_le_mul_of_nonneg_left hpt (hw s')
    _ = (1 + η) * (w s' * a ^ 2) + (1 + 1 / η) * (w s' * b ^ 2) := by ring

/-- Factor-2 variance inequality
`weightVariance w (V + W) ≤ 2 * weightVariance w V + 2 * weightVariance w W`. -/
theorem weightVariance_add_le (hw : ∀ s', 0 ≤ w s') (V W : S → ℝ) :
    weightVariance w (V + W) ≤ 2 * weightVariance w V + 2 * weightVariance w W := by
  have hy := weightVariance_add_le_young hw V W zero_lt_one
  norm_num at hy
  exact hy

/-- Boundedness of `weightMean`: if `a ≤ V s' ≤ b` everywhere, then `a ≤ weightMean w V ≤ b`. -/
theorem weightMean_mem_Icc (hw : ∀ s', 0 ≤ w s') (hw_sum : ∑ s' : S, w s' = 1)
    {V : S → ℝ} {a b : ℝ} (hV : ∀ s', a ≤ V s' ∧ V s' ≤ b) :
    a ≤ weightMean w V ∧ weightMean w V ≤ b := by
  constructor
  · calc a = ∑ s' : S, w s' * a := by rw [← Finset.sum_mul, hw_sum, one_mul]
      _ ≤ ∑ s' : S, w s' * V s' :=
          Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hV s').1 (hw s')
  · calc ∑ s' : S, w s' * V s' ≤ ∑ s' : S, w s' * b :=
          Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hV s').2 (hw s')
      _ = b := by rw [← Finset.sum_mul, hw_sum, one_mul]

/-- Popoviciu's bound for `weightVariance`: if `a ≤ V s' ≤ b`, then
`weightVariance w V ≤ (b - a) ^ 2 / 4`. -/
theorem weightVariance_le_sq_div_four (hw : ∀ s', 0 ≤ w s') (hw_sum : ∑ s' : S, w s' = 1)
    {V : S → ℝ} {a b : ℝ} (hV : ∀ s', a ≤ V s' ∧ V s' ≤ b) :
    weightVariance w V ≤ (b - a) ^ 2 / 4 := by
  refine (weightVariance_le_second_moment_sub hw_sum V ((a + b) / 2)).trans ?_
  calc ∑ s' : S, w s' * (V s' - (a + b) / 2) ^ 2
      ≤ ∑ s' : S, w s' * ((b - a) ^ 2 / 4) := by
        refine Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left ?_ (hw s')
        have habs : |V s' - (a + b) / 2| ≤ (b - a) / 2 :=
          abs_le.mpr ⟨by linarith [(hV s').1], by linarith [(hV s').2]⟩
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [sq_abs] at hsq
        linarith
    _ = (b - a) ^ 2 / 4 := by rw [← Finset.sum_mul, hw_sum, one_mul]

/-- Difference of weighted means of a bounded function satisfies
`|weightMean w V - weightMean w' V| ≤ b - a`. -/
theorem abs_weightMean_sub_le (hw : ∀ s', 0 ≤ w s') (hw_sum : ∑ s' : S, w s' = 1)
    (hw' : ∀ s', 0 ≤ w' s') (hw'_sum : ∑ s' : S, w' s' = 1)
    {V : S → ℝ} {a b : ℝ} (hV : ∀ s', a ≤ V s' ∧ V s' ≤ b) :
    |weightMean w V - weightMean w' V| ≤ b - a := by
  have hm1 := weightMean_mem_Icc hw hw_sum hV
  have hm2 := weightMean_mem_Icc hw' hw'_sum hV
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For `‖V‖_∞ ≤ ε`, `|weightMean w V - weightMean w' V| ≤ 2 * ε`. -/
theorem abs_weightMean_sub_le_two_mul (hw : ∀ s', 0 ≤ w s') (hw_sum : ∑ s' : S, w s' = 1)
    (hw' : ∀ s', 0 ≤ w' s') (hw'_sum : ∑ s' : S, w' s' = 1)
    {V : S → ℝ} {ε : ℝ} (hV : ∀ s', |V s'| ≤ ε) :
    |weightMean w V - weightMean w' V| ≤ 2 * ε := by
  have hmem : ∀ s', -ε ≤ V s' ∧ V s' ≤ ε := fun s' ↦ abs_le.mp (hV s')
  exact (abs_weightMean_sub_le hw hw_sum hw' hw'_sum hmem).trans_eq (by ring)

end ProbabilityWeightProps

end CategoricalWeights

/-! ### 2. Single-function categorical empirical Bernstein & variance concentration -/

section SingleCategoricalConcentration

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  [MeasurableSingletonClass S] {μ : Measure Ω}

/-- If `μ.map X = p.toMeasure`, then `μ.real {ω | X ω = s'} = (p s').toReal` for all `s' : S`. -/
theorem measureReal_eq_pmf_toReal_of_map_eq {X : Ω → S}
    (hX : Measurable X) {p : PMF S} (hmap : μ.map X = p.toMeasure) (s' : S) :
    μ.real {ω | X ω = s'} = (p s').toReal := by
  have hpre : {ω | X ω = s'} = X ⁻¹' {s'} := rfl
  rw [measureReal_def, hpre, ← Measure.map_apply hX (measurableSet_singleton s'), hmap,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s')]

/-- Two measurable maps with matching categorical singleton probabilities are identically
distributed on a discrete finite state space `S`. -/
theorem identDistrib_of_measureReal_eq_pmf [Finite S] [IsProbabilityMeasure μ] {X Y : Ω → S}
    (hX : Measurable X) (hY : Measurable Y) {p : PMF S}
    (hpX : ∀ s' : S, μ.real {ω | X ω = s'} = (p s').toReal)
    (hpY : ∀ s' : S, μ.real {ω | Y ω = s'} = (p s').toReal) :
    IdentDistrib X Y μ μ := by
  classical
  have : Fintype S := Fintype.ofFinite S
  refine ⟨hX.aemeasurable, hY.aemeasurable, ?_⟩
  ext A _hA
  have hs : A = ⋃ s' ∈ (Finset.univ.filter (· ∈ A)), ({s'} : Set S) := by
    ext s'; simp
  have hd : PairwiseDisjoint (Finset.univ.filter (· ∈ A) : Set S) fun s' ↦ ({s'} : Set S) := by
    intro a _ b _ hab
    simp [hab]
  have hd_pre : ∀ (Z : Ω → S), PairwiseDisjoint (Finset.univ.filter (· ∈ A) : Set S)
      fun s' ↦ Z ⁻¹' ({s'} : Set S) := fun Z a ha b hb hab ↦ (hd ha hb hab).preimage Z
  rw [Measure.map_apply hX (MeasurableSet.of_discrete),
    Measure.map_apply hY (MeasurableSet.of_discrete)]
  have hsum : ∀ (Z : Ω → S), Measurable Z →
      μ (Z ⁻¹' A) = ∑ s' ∈ Finset.univ.filter (· ∈ A), μ (Z ⁻¹' {s'}) := fun Z hZ ↦ by
    have hpre : Z ⁻¹' A = ⋃ s' ∈ Finset.univ.filter (· ∈ A), Z ⁻¹' ({s'} : Set S) := by
      rw [← preimage_iUnion₂, ← hs]
    rw [hpre]
    exact measure_biUnion_finset (hd_pre Z) fun s' _ ↦ hZ (measurableSet_singleton s')
  rw [hsum X hX, hsum Y hY]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  have heq : μ.real {ω | X ω = s'} = μ.real {ω | Y ω = s'} := by rw [hpX s', hpY s']
  rwa [measureReal_eq_measureReal_iff] at heq

/-- Integral of `f ∘ X` against a categorical law `p` equals
`weightMean (fun s' ↦ (p s').toReal) f`. -/
lemma prob_weightMean_eq_integral [Fintype S] [IsProbabilityMeasure μ] {X : Ω → S}
    (hX : Measurable X) {p : PMF S} (hp : ∀ s' : S, μ.real {ω | X ω = s'} = (p s').toReal)
    (f : S → ℝ) :
    ∫ ω, f (X ω) ∂μ = weightMean (fun s' ↦ (p s').toReal) f := by
  classical
  have hf_eq : (fun ω ↦ f (X ω)) =
      fun ω ↦ ∑ s' : S, f s' * (X ⁻¹' {s'}).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hint_s : ∀ s' : S,
      Integrable (fun ω ↦ f s' * (X ⁻¹' {s'}).indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
    fun s' ↦ ((integrable_const (1 : ℝ)).indicator (hX (measurableSet_singleton s'))).const_mul _
  rw [hf_eq, integral_finsetSum Finset.univ fun s' _ ↦ hint_s s', weightMean_def]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [integral_const_mul, integral_indicator (hX (measurableSet_singleton s')),
    setIntegral_const, smul_eq_mul, mul_one]
  change f s' * μ.real {ω | X ω = s'} = (p s').toReal * f s'
  rw [hp s', mul_comm]

private lemma weightVariance_pmf_eq_integral [Fintype S] [IsProbabilityMeasure μ] {X : Ω → S}
    (hX : Measurable X) {p : PMF S} (hp : ∀ s' : S, μ.real {ω | X ω = s'} = (p s').toReal)
    (V : S → ℝ) :
    ∫ ω, (V (X ω) - weightMean (fun s' ↦ (p s').toReal) V) ^ 2 ∂μ =
      weightVariance (fun s' ↦ (p s').toReal) V := by
  rw [weightVariance_def]
  exact prob_weightMean_eq_integral hX hp
    (fun s' ↦ (V s' - weightMean (fun s ↦ (p s).toReal) V) ^ 2)

private lemma memLp_comp_discrete [Finite S] [IsProbabilityMeasure μ] {X : Ω → S}
    (hX : Measurable X) (f : S → ℝ) : MemLp (fun ω ↦ f (X ω)) 2 μ := by
  have : Fintype S := Fintype.ofFinite S
  have hmeas : Measurable (fun ω ↦ f (X ω)) := Measurable.of_discrete.comp hX
  set B : ℝ := ∑ s' : S, |f s'|
  refine MemLp.of_bound hmeas.aestronglyMeasurable B (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun s' _ ↦ abs_nonneg (f s')) (Finset.mem_univ (X ω))

private lemma hasDerivAt_bennettRate_loc {u : ℝ} (hu : -1 < u) :
    HasDerivAt bennettRate (Real.log (1 + u)) u := by
  have h1u : 0 < 1 + u := by linarith
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := (hasDerivAt_id u).const_add 1
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + u)) u :=
    h1.log h1u.ne'
  have hmul : HasDerivAt (fun x : ℝ ↦ (1 + x) * Real.log (1 + x))
      (1 * Real.log (1 + u) + (1 + u) * (1 / (1 + u))) u := h1.mul hlog
  have hsub := hmul.sub (hasDerivAt_id u)
  have hsub' : HasDerivAt bennettRate (1 * Real.log (1 + u) + (1 + u) * (1 / (1 + u)) - 1) u := by
    refine hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    exact bennettRate_def x
  refine hsub'.congr_deriv ?_
  field_simp [h1u.ne']
  ring

/-- Sharp Bennett rate inversion lemma: `x^2 / 2 ≤ bennettRate (x + x^2 / 6)` for `0 ≤ x`. -/
theorem sq_div_two_le_bennettRate_add_sq_div_six {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 / 2 ≤ bennettRate (x + x ^ 2 / 6) := by
  let u : ℝ → ℝ := fun y ↦ y + y ^ 2 / 6
  let F₂ : ℝ → ℝ := fun y ↦ (1 / 3 : ℝ) * Real.log (1 + u y) + (1 + y / 3) ^ 2 / (1 + u y) - 1
  let F₁ : ℝ → ℝ := fun y ↦ (1 + y / 3) * Real.log (1 + u y) - y
  let F₀ : ℝ → ℝ := fun y ↦ bennettRate (u y) - y ^ 2 / 2
  have hu_pos : ∀ y : ℝ, 0 ≤ y → 0 < 1 + u y := fun y hy ↦ by dsimp only [u]; positivity
  have hu_deriv : ∀ y : ℝ, HasDerivAt u (1 + y / 3) y := fun y ↦ by
    have hy2 : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 6) (y / 3) y := by
      have hsq := HasDerivAt.mul (hasDerivAt_id y) (hasDerivAt_id y)
      convert hsq.div_const 6 using 1
      · ext z; simp only [Pi.mul_apply, id_eq]; ring
      · simp only [id_eq]; ring
    exact ((hasDerivAt_id y).add hy2).congr_deriv (by ring)
  have h1u_deriv : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ 1 + u z) (1 + y / 3) y := fun y ↦
    ((hasDerivAt_const y (1 : ℝ)).add (hu_deriv y)).congr_deriv (by ring)
  have hlog_deriv : ∀ y : ℝ, 0 ≤ y →
      HasDerivAt (fun z : ℝ ↦ Real.log (1 + u z)) ((1 + y / 3) / (1 + u y)) y := fun y hy ↦
    ((h1u_deriv y).log (hu_pos y hy).ne').congr_deriv (by ring)
  have hF2_deriv : ∀ y : ℝ, 0 ≤ y →
      HasDerivAt F₂ ((1 + y / 3) * (y / 3 + y ^ 2 / 18) / (1 + u y) ^ 2) y := fun y hy ↦ by
    have h1y : HasDerivAt (fun z : ℝ ↦ (1 + z / 3) ^ 2) (2 * (1 + y / 3) * (1 / 3)) y := by
      have hl : HasDerivAt (fun z : ℝ ↦ 1 + z / 3) (1 / 3) y :=
        ((hasDerivAt_const y (1 : ℝ)).add ((hasDerivAt_id y).div_const 3)).congr_deriv (by ring)
      exact ((hl.mul hl).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
        dsimp only [Pi.mul_apply]; ring)).congr_deriv (by ring)
    have hq := h1y.div (h1u_deriv y) (hu_pos y hy).ne'
    have hlog := (hlog_deriv y hy).const_mul (1 / 3 : ℝ)
    have hsub := (hlog.add hq).sub (hasDerivAt_const y (1 : ℝ))
    refine hsub.congr_deriv ?_
    have h1u_ne : 1 + u y ≠ 0 := (hu_pos y hy).ne'
    dsimp only [u]
    field_simp [h1u_ne]
    ring
  have hF2_cont : ContinuousOn F₂ (Ici 0) := fun y (hy : 0 ≤ y) ↦
    (hF2_deriv y hy).continuousAt.continuousWithinAt
  have hF2_mono : MonotoneOn F₂ (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hF2_cont (fun y hy ↦ ?_) ?_
    · rw [interior_Ici] at hy
      exact (hF2_deriv y hy.le).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro y (hy : 0 < y)
      rw [(hF2_deriv y hy.le).deriv]
      positivity
  have hF2_nn : ∀ y : ℝ, 0 ≤ y → 0 ≤ F₂ y := fun y hy ↦ by
    have h0 : F₂ 0 = 0 := by dsimp [F₂, u]; norm_num
    have hm := hF2_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hy hy
    rwa [h0] at hm
  have hF1_deriv : ∀ y : ℝ, 0 ≤ y → HasDerivAt F₁ (F₂ y) y := fun y hy ↦ by
    have hl : HasDerivAt (fun z : ℝ ↦ 1 + z / 3) (1 / 3) y :=
      ((hasDerivAt_const y (1 : ℝ)).add ((hasDerivAt_id y).div_const 3)).congr_deriv (by ring)
    have hm := (hl.mul (hlog_deriv y hy)).sub (hasDerivAt_id y)
    refine hm.congr_deriv ?_
    dsimp only [F₂]
    ring
  have hF1_cont : ContinuousOn F₁ (Ici 0) := fun y (hy : 0 ≤ y) ↦
    (hF1_deriv y hy).continuousAt.continuousWithinAt
  have hF1_mono : MonotoneOn F₁ (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hF1_cont (fun y hy ↦ ?_) ?_
    · rw [interior_Ici] at hy
      exact (hF1_deriv y hy.le).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro y (hy : 0 < y)
      rw [(hF1_deriv y hy.le).deriv]
      exact hF2_nn y hy.le
  have hF1_nn : ∀ y : ℝ, 0 ≤ y → 0 ≤ F₁ y := fun y hy ↦ by
    have h0 : F₁ 0 = 0 := by dsimp [F₁, u]; norm_num
    have hm := hF1_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hy hy
    rwa [h0] at hm
  have hF0_deriv : ∀ y : ℝ, 0 ≤ y → HasDerivAt F₀ (F₁ y) y := fun y hy ↦ by
    have hb : HasDerivAt (fun z : ℝ ↦ bennettRate (u z))
        (Real.log (1 + u y) * (1 + y / 3)) y := by
      have hu0 : -1 < u y := by dsimp only [u]; linarith [sq_nonneg y]
      exact (hasDerivAt_bennettRate_loc hu0).comp y (hu_deriv y)
    have hy2 : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) y y := by
      have hsq := HasDerivAt.mul (hasDerivAt_id y) (hasDerivAt_id y)
      convert hsq.div_const 2 using 1
      · ext z; simp only [Pi.mul_apply, id_eq]; ring
      · simp only [id_eq]; ring
    refine (hb.sub hy2).congr_deriv ?_
    dsimp only [F₁]
    ring
  have hF0_cont : ContinuousOn F₀ (Ici 0) := fun y (hy : 0 ≤ y) ↦
    (hF0_deriv y hy).continuousAt.continuousWithinAt
  have hF0_mono : MonotoneOn F₀ (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hF0_cont (fun y hy ↦ ?_) ?_
    · rw [interior_Ici] at hy
      exact (hF0_deriv y hy.le).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro y (hy : 0 < y)
      rw [(hF0_deriv y hy.le).deriv]
      exact hF1_nn y hy.le
  have h0 : F₀ 0 = 0 := by dsimp [F₀, u]; norm_num
  have hm := hF0_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  rw [h0] at hm
  dsimp only [F₀, u] at hm
  linarith

/-- **Single-function empirical variance upper-tail concentration (general `c ≥ 1`)**:
for i.i.d. categorical variables `(X i)_{i : Fin m}` (`1 ≤ m`) with law `p : PMF S`, any function
`V : S → [0, H]`, and any `c ≥ 1`, `t ≥ 0`:
`μ.real {ω | (1 + c) * Var_p(V) + (1 / (2 * c) + 1 / 3) * H^2 * t / m < Var_{P̂}(V)} ≤ exp (-t)`.
-/
theorem iIndepFun.measureReal_weightVariance_gt_le_of_ge_one [Fintype S] [DecidableEq S]
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 1 ≤ m) {p : PMF S} {X : Fin m → Ω → S}
    (hX_meas : ∀ i : Fin m, Measurable (X i)) (h_indep : iIndepFun X μ)
    (hp : ∀ i : Fin m, ∀ s' : S, μ.real {ω | X i ω = s'} = (p s').toReal)
    {H : ℝ} (hH : 0 ≤ H) {V : S → ℝ} (hV : ∀ s', 0 ≤ V s' ∧ V s' ≤ H)
    {c t : ℝ} (hc : 1 ≤ c) (ht : 0 ≤ t) :
    μ.real {ω | (1 + c) * weightVariance (fun s' ↦ (p s').toReal) V +
        (1 / (2 * c) + 1 / 3) * H ^ 2 * t / (m : ℝ) <
          weightVariance (empiricalCatWeight (fun i ↦ X i ω)) V} ≤ Real.exp (-t) := by
  set pw : S → ℝ := fun s' ↦ (p s').toReal
  have hpw_nn : ∀ s', 0 ≤ pw s' := fun _ ↦ ENNReal.toReal_nonneg
  have hpw_sum : ∑ s' : S, pw s' = 1 := PMF.sum_toReal_eq_one p
  set μP : ℝ := weightMean pw V
  set σ2 : ℝ := weightVariance pw V
  have hμP_mem : 0 ≤ μP ∧ μP ≤ H := weightMean_mem_Icc hpw_nn hpw_sum hV
  have hσ2_nn : 0 ≤ σ2 := weightVariance_nonneg hpw_nn V
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < c := by linarith
  have hσ2_le : σ2 ≤ H ^ 2 := by
    calc σ2 ≤ (H - 0) ^ 2 / 4 := weightVariance_le_sq_div_four hpw_nn hpw_sum hV
      _ ≤ H ^ 2 := by nlinarith
  rcases hσ2_nn.eq_or_lt with hσ2_zero | hσ2_pos
  · have hae_const : ∀ i : Fin m, ∀ᵐ ω ∂μ, V (X i ω) = μP := fun i ↦ by
      have hint_eq : ∫ ω, (V (X i ω) - μP) ^ 2 ∂μ = 0 := by
        rw [weightVariance_pmf_eq_integral (hX_meas i) (hp i) V]
        exact hσ2_zero.symm
      have hsq_zero : (fun ω ↦ (V (X i ω) - μP) ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _)
          (memLp_comp_discrete (hX_meas i) (fun s' ↦ V s' - μP)).integrable_sq).mp hint_eq
      exact hsq_zero.mono fun ω hω ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
    have hae_all : ∀ᵐ ω ∂μ, ∀ i : Fin m, V (X i ω) = μP :=
      (ae_all_iff (ι := Fin m)).mpr hae_const
    have hnull : μ.real {ω | (1 + c) * σ2 + (1 / (2 * c) + 1 / 3) * H ^ 2 * t / (m : ℝ) <
        weightVariance (empiricalCatWeight (fun i ↦ X i ω)) V} = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae_all)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      intro hconst
      have hvar_zero : weightVariance (empiricalCatWeight (fun i ↦ X i ω)) V = 0 := by
        refine le_antisymm ?_ (weightVariance_nonneg (fun s' ↦ empiricalCatWeight_nonneg _ s') V)
        refine (weightVariance_le_second_moment_sub
          (sum_empiricalCatWeight hm _) V μP).trans_eq ?_
        rw [sum_empiricalCatWeight_mul hm _ (fun s' ↦ (V s' - μP) ^ 2)]
        simp [hconst]
      have hrhs_nn : 0 ≤ (1 + c) * σ2 + (1 / (2 * c) + 1 / 3) * H ^ 2 * t / (m : ℝ) := by
        positivity
      linarith
    rw [hnull]
    exact Real.exp_nonneg _
  have hH_pos : 0 < H := by
    by_contra hHle
    push Not at hHle
    have hH0 : H = 0 := le_antisymm hHle hH
    rw [hH0] at hσ2_le
    linarith
  let Y : Fin m → Ω → ℝ := fun i ω ↦ (V (X i ω) - μP) ^ 2 - σ2
  have hY_indep : iIndepFun Y μ :=
    h_indep.comp (fun _ s' ↦ (V s' - μP) ^ 2 - σ2) (fun _ ↦ Measurable.of_discrete)
  have hY_mem : ∀ i : Fin m, MemLp (Y i) 2 μ := fun i ↦
    memLp_comp_discrete (hX_meas i) (fun s' ↦ (V s' - μP) ^ 2 - σ2)
  have hY_mean : ∀ i : Fin m, μ[Y i] = 0 := fun i ↦ by
    change ∫ ω, ((V (X i ω) - μP) ^ 2 - σ2) ∂μ = 0
    rw [integral_sub (memLp_comp_discrete (hX_meas i) (fun s' ↦ V s' - μP)).integrable_sq
      (integrable_const σ2), weightVariance_pmf_eq_integral (hX_meas i) (hp i) V, integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hV_diff : ∀ s' : S, (V s' - μP) ^ 2 ≤ H ^ 2 := fun s' ↦ by
    have habs : |V s' - μP| ≤ H := abs_le.mpr ⟨by linarith [(hV s').1, hμP_mem.2],
      by linarith [(hV s').2, hμP_mem.1]⟩
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hY_le : ∀ i : Fin m, ∀ᵐ ω ∂μ, Y i ω ≤ H ^ 2 := fun i ↦ ae_of_all _ fun ω ↦ by
    dsimp only [Y]; linarith [hV_diff (X i ω)]
  have hY_var_le : ∀ i : Fin m, ∫ ω, Y i ω ^ 2 ∂μ ≤ H ^ 2 * σ2 := fun i ↦ by
    have h4_L2 : MemLp (fun ω ↦ (V (X i ω) - μP) ^ 2) 2 μ :=
      memLp_comp_discrete (hX_meas i) (fun s' ↦ (V s' - μP) ^ 2)
    have h4_int : Integrable (fun ω ↦ (V (X i ω) - μP) ^ 4) μ := by
      convert h4_L2.integrable_sq using 2
      ring
    have h2_int : Integrable (fun ω ↦ (V (X i ω) - μP) ^ 2) μ :=
      (memLp_comp_discrete (hX_meas i) (fun s' ↦ V s' - μP)).integrable_sq
    have h4_le : ∫ ω, (V (X i ω) - μP) ^ 4 ∂μ ≤ H ^ 2 * σ2 := by
      have hpt : ∀ ω, (V (X i ω) - μP) ^ 4 ≤ H ^ 2 * (V (X i ω) - μP) ^ 2 := fun ω ↦ by
        calc (V (X i ω) - μP) ^ 4
            = (V (X i ω) - μP) ^ 2 * (V (X i ω) - μP) ^ 2 := by ring
          _ ≤ H ^ 2 * (V (X i ω) - μP) ^ 2 :=
              mul_le_mul_of_nonneg_right (hV_diff (X i ω)) (sq_nonneg _)
      calc ∫ ω, (V (X i ω) - μP) ^ 4 ∂μ
          ≤ ∫ ω, H ^ 2 * (V (X i ω) - μP) ^ 2 ∂μ := integral_mono h4_int (h2_int.const_mul _) hpt
        _ = H ^ 2 * σ2 := by
            rw [integral_const_mul, weightVariance_pmf_eq_integral (hX_meas i) (hp i) V]
    have h_sub_int : Integrable (fun ω ↦ (V (X i ω) - μP) ^ 4 - 2 * σ2 * (V (X i ω) - μP) ^ 2) μ :=
      h4_int.sub (h2_int.const_mul _)
    have hY_eq_int : ∫ ω, Y i ω ^ 2 ∂μ =
        (∫ ω, (V (X i ω) - μP) ^ 4 ∂μ) - σ2 ^ 2 := by
      calc ∫ ω, Y i ω ^ 2 ∂μ
          = ∫ ω, (((V (X i ω) - μP) ^ 4 - 2 * σ2 * (V (X i ω) - μP) ^ 2) + σ2 ^ 2) ∂μ := by
              refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
              dsimp only [Y]; ring
        _ = (∫ ω, ((V (X i ω) - μP) ^ 4 - 2 * σ2 * (V (X i ω) - μP) ^ 2) ∂μ) +
              ∫ _ω, σ2 ^ 2 ∂μ :=
            integral_add h_sub_int (integrable_const _)
        _ = ((∫ ω, (V (X i ω) - μP) ^ 4 ∂μ) - ∫ ω, 2 * σ2 * (V (X i ω) - μP) ^ 2 ∂μ) +
              σ2 ^ 2 := by
            rw [integral_sub h4_int (h2_int.const_mul _), integral_const, probReal_univ,
              smul_eq_mul, one_mul]
        _ = (∫ ω, (V (X i ω) - μP) ^ 4 ∂μ) - 2 * σ2 * σ2 + σ2 ^ 2 := by
            rw [integral_const_mul, weightVariance_pmf_eq_integral (hX_meas i) (hp i) V]
        _ = (∫ ω, (V (X i ω) - μP) ^ 4 ∂μ) - σ2 ^ 2 := by ring
    linarith [sq_nonneg σ2]
  set vsum : ℝ := ∑ i : Fin m, ∫ ω, Y i ω ^ 2 ∂μ
  have hvsum_le : vsum ≤ (m : ℝ) * H ^ 2 * σ2 := by
    calc vsum ≤ ∑ _i : Fin m, (H ^ 2 * σ2) := Finset.sum_le_sum fun i _ ↦ hY_var_le i
      _ = (m : ℝ) * H ^ 2 * σ2 := by simp; ring
  have hvsum_nn : 0 ≤ vsum := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
  set ε : ℝ := (m : ℝ) * (√(2 * H ^ 2 * σ2 * t / (m : ℝ)) + H ^ 2 * t / (3 * (m : ℝ)))
  have hε_nn : 0 ≤ ε := by dsimp [ε]; positivity
  have hsub : {ω | (1 + c) * σ2 + (1 / (2 * c) + 1 / 3) * H ^ 2 * t / (m : ℝ) <
        weightVariance (empiricalCatWeight (fun i ↦ X i ω)) V} ⊆
      {ω | ε ≤ ∑ i : Fin m, Y i ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hvar_le : weightVariance (empiricalCatWeight (fun i ↦ X i ω)) V ≤
        (∑ i : Fin m, (V (X i ω) - μP) ^ 2) / (m : ℝ) := by
      refine (weightVariance_le_second_moment_sub
        (sum_empiricalCatWeight hm _) V μP).trans_eq ?_
      exact sum_empiricalCatWeight_mul hm (fun i ↦ X i ω) (fun s' ↦ (V s' - μP) ^ 2)
    have hsqrt_le : √(2 * H ^ 2 * σ2 * t / (m : ℝ)) ≤ c * σ2 + H ^ 2 * t / (2 * c * (m : ℝ)) := by
      have hsq : 0 ≤ (√(2 * c * σ2) - √(H ^ 2 * t / (c * (m : ℝ)))) ^ 2 := sq_nonneg _
      have hprod : √(2 * c * σ2) * √(H ^ 2 * t / (c * (m : ℝ))) =
          √(2 * H ^ 2 * σ2 * t / (m : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp [hc_pos.ne', hm_pos.ne']
      have hsq_exp : (√(2 * c * σ2) - √(H ^ 2 * t / (c * (m : ℝ)))) ^ 2 =
          (2 * c * σ2) + (H ^ 2 * t / (c * (m : ℝ))) -
            2 * (√(2 * c * σ2) * √(H ^ 2 * t / (c * (m : ℝ)))) := by
        rw [sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        ring
      have hhalf : H ^ 2 * t / (c * (m : ℝ)) = 2 * (H ^ 2 * t / (2 * c * (m : ℝ))) := by ring
      linarith
    have hbound : σ2 + ε / (m : ℝ) ≤
        (1 + c) * σ2 + (1 / (2 * c) + 1 / 3) * H ^ 2 * t / (m : ℝ) := by
      have hε_div : ε / (m : ℝ) = √(2 * H ^ 2 * σ2 * t / (m : ℝ)) + H ^ 2 * t / (3 * (m : ℝ)) := by
        dsimp only [ε]; field_simp [hm_pos.ne']
      rw [hε_div]
      have hpart : H ^ 2 * t / (2 * c * (m : ℝ)) + H ^ 2 * t / (3 * (m : ℝ)) =
          (1 / (2 * c) + 1 / 3) * H ^ 2 * t / (m : ℝ) := by
        field_simp [hc_pos.ne', hm_pos.ne']
      linarith
    have hsum_eq : ∑ i : Fin m, Y i ω = (∑ i : Fin m, (V (X i ω) - μP) ^ 2) - (m : ℝ) * σ2 := by
      dsimp only [Y]; simp [Finset.sum_sub_distrib]
    rw [hsum_eq]
    have h1 : σ2 + ε / (m : ℝ) < (∑ i : Fin m, (V (X i ω) - μP) ^ 2) / (m : ℝ) := by linarith
    have h2 : (m : ℝ) * (σ2 + ε / (m : ℝ)) < ∑ i : Fin m, (V (X i ω) - μP) ^ 2 := by
      rwa [lt_div_iff₀' hm_pos] at h1
    have h3 : (m : ℝ) * (σ2 + ε / (m : ℝ)) = (m : ℝ) * σ2 + ε := by
      field_simp [hm_pos.ne']
    linarith
  refine (measureReal_mono hsub).trans ?_
  rcases hvsum_nn.eq_or_lt with hvsum_zero | hvsum_pos
  · rcases ht.eq_or_lt with rfl | ht_pos
    · simp [measureReal_le_one]
    · have hε_pos : 0 < ε := by dsimp [ε]; positivity
      rw [hY_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
        (s := Finset.univ) (fun i _ ↦ hY_mem i) hvsum_zero.symm hε_pos]
      exact Real.exp_nonneg _
  · refine (hY_indep.measureReal_sum_ge_le_exp_bennettRate (s := Finset.univ)
      (fun i _ ↦ hY_mem i) (fun i _ ↦ hY_mean i) (fun i _ ↦ hY_le i)
      (sq_pos_of_pos hH_pos) hvsum_pos hε_nn).trans (Real.exp_le_exp.mpr ?_)
    have h_v_mono : ∀ {v₁ v₂ : ℝ}, 0 < v₁ → v₁ ≤ v₂ →
        (v₂ / (H ^ 2) ^ 2) * bennettRate (H ^ 2 * ε / v₂) ≤
          (v₁ / (H ^ 2) ^ 2) * bennettRate (H ^ 2 * ε / v₁) := by
      intro v₁ v₂ hv₁ h12
      have hv₂ : 0 < v₂ := hv₁.trans_le h12
      set b : ℝ := H ^ 2
      have hb_pos : 0 < b := sq_pos_of_pos hH_pos
      rcases hε_nn.eq_or_lt with hε0 | hε_pos
      · simp [← hε0]
      · have h_div_mono : ∀ {a₁ a₂ : ℝ}, 0 < a₁ → a₁ ≤ a₂ →
            bennettRate a₁ / a₁ ≤ bennettRate a₂ / a₂ := by
          intro a₁ a₂ ha₁ ha12
          let G : ℝ → ℝ := fun r ↦ bennettRate r / r
          have hG_deriv : ∀ r : ℝ, 0 < r →
              HasDerivAt G ((r - Real.log (1 + r)) / r ^ 2) r := fun r hr ↦ by
            have hbr := hasDerivAt_bennettRate_loc (u := r) (by linarith)
            have hq := hbr.div (hasDerivAt_id r) hr.ne'
            refine hq.congr_deriv ?_
            rw [bennettRate_def]
            simp only [id_eq]
            field_simp [hr.ne']
            ring
          have hG_cont : ContinuousOn G (Ici a₁) := fun r hr ↦
            (hG_deriv r (ha₁.trans_le hr)).continuousAt.continuousWithinAt
          have hG_mono : MonotoneOn G (Ici a₁) := by
            refine monotoneOn_of_deriv_nonneg (convex_Ici a₁) hG_cont (fun r hr ↦ ?_) ?_
            · rw [interior_Ici] at hr
              exact (hG_deriv r (ha₁.trans hr)).differentiableAt.differentiableWithinAt
            · rw [interior_Ici]
              intro r hr
              have hr_pos : 0 < r := ha₁.trans hr
              rw [(hG_deriv r hr_pos).deriv]
              have hlog : Real.log (1 + r) ≤ r := by
                linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + r)]
              exact div_nonneg (by linarith) (sq_nonneg r)
          exact hG_mono (le_rfl : a₁ ∈ Ici a₁) ha12 ha12
        set u₁ : ℝ := b * ε / v₁
        set u₂ : ℝ := b * ε / v₂
        have hu₂ : 0 < u₂ := by dsimp [u₂]; positivity
        have hu21 : u₂ ≤ u₁ := div_le_div_of_nonneg_left (by positivity) hv₁ h12
        have hdm := h_div_mono hu₂ hu21
        have heq₁ : (v₁ / b ^ 2) * bennettRate u₁ = (ε / b) * (bennettRate u₁ / u₁) := by
          dsimp only [u₁]; field_simp [hb_pos.ne', hv₁.ne', hε_pos.ne']
        have heq₂ : (v₂ / b ^ 2) * bennettRate u₂ = (ε / b) * (bennettRate u₂ / u₂) := by
          dsimp only [u₂]; field_simp [hb_pos.ne', hv₂.ne', hε_pos.ne']
        rw [heq₁, heq₂]
        exact mul_le_mul_of_nonneg_left hdm (by positivity)
    set v_ub : ℝ := (m : ℝ) * H ^ 2 * σ2
    have hv_ub_pos : 0 < v_ub := by dsimp [v_ub]; positivity
    have hstep_v := h_v_mono hvsum_pos hvsum_le
    have hstep_neg : -(vsum / (H ^ 2) ^ 2) * bennettRate (H ^ 2 * ε / vsum) ≤
        -(v_ub / (H ^ 2) ^ 2) * bennettRate (H ^ 2 * ε / v_ub) := by
      rw [neg_mul, neg_mul, neg_le_neg_iff]
      exact hstep_v
    refine hstep_neg.trans ?_
    rw [neg_mul, neg_le_neg_iff]
    set x : ℝ := √(2 * H ^ 2 * t / ((m : ℝ) * σ2))
    have hx_nn : 0 ≤ x := Real.sqrt_nonneg _
    have hx_sq : x ^ 2 / 2 = H ^ 2 * t / ((m : ℝ) * σ2) := by
      rw [Real.sq_sqrt (by positivity)]; ring
    have harg : H ^ 2 * ε / v_ub = x + x ^ 2 / 6 := by
      dsimp only [ε, v_ub]
      have h_lhs : H ^ 2 * ((m : ℝ) * (√(2 * H ^ 2 * σ2 * t / (m : ℝ)) +
            H ^ 2 * t / (3 * (m : ℝ)))) / ((m : ℝ) * H ^ 2 * σ2) =
          √(2 * H ^ 2 * σ2 * t / (m : ℝ)) / σ2 + H ^ 2 * t / (3 * (m : ℝ) * σ2) := by
        field_simp [hH_pos.ne', hm_pos.ne', hσ2_pos.ne']
      have hx_eq : √(2 * H ^ 2 * σ2 * t / (m : ℝ)) / σ2 = x := by
        rw [← Real.sqrt_sq hσ2_pos.le, ← Real.sqrt_div (by positivity)]
        congr 1
        field_simp [hσ2_pos.ne', hm_pos.ne']
        rw [Real.sqrt_sq hσ2_pos.le]
      have h3_eq : H ^ 2 * t / (3 * (m : ℝ) * σ2) = x ^ 2 / 6 := by
        rw [show H ^ 2 * t / (3 * (m : ℝ) * σ2) = (H ^ 2 * t / ((m : ℝ) * σ2)) / 3 by ring,
          ← hx_sq]
        ring
      rw [h_lhs, hx_eq, h3_eq]
    have hcoef : (v_ub / (H ^ 2) ^ 2) * (x ^ 2 / 2) = t := by
      dsimp only [v_ub]
      rw [hx_sq]
      field_simp [hH_pos.ne', hm_pos.ne', hσ2_pos.ne']
    rw [harg]
    calc t = (v_ub / (H ^ 2) ^ 2) * (x ^ 2 / 2) := hcoef.symm
      _ ≤ (v_ub / (H ^ 2) ^ 2) * bennettRate (x + x ^ 2 / 6) :=
          mul_le_mul_of_nonneg_left (sq_div_two_le_bennettRate_add_sq_div_six hx_nn) (by positivity)

/-- **Single-function empirical variance upper-tail concentration (`c = 1` specialization)**:
`μ.real {ω | 2 * Var_p(V) + (5 / 6) * H^2 * t / m < Var_{P̂}(V)} ≤ exp (-t)`. -/
theorem iIndepFun.measureReal_weightVariance_gt_le [Fintype S] [DecidableEq S]
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 1 ≤ m) {p : PMF S} {X : Fin m → Ω → S}
    (hX_meas : ∀ i : Fin m, Measurable (X i)) (h_indep : iIndepFun X μ)
    (hp : ∀ i : Fin m, ∀ s' : S, μ.real {ω | X i ω = s'} = (p s').toReal)
    {H : ℝ} (hH : 0 ≤ H) {V : S → ℝ} (hV : ∀ s', 0 ≤ V s' ∧ V s' ≤ H)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 2 * weightVariance (fun s' ↦ (p s').toReal) V +
        (5 / 6) * H ^ 2 * t / (m : ℝ) <
          weightVariance (empiricalCatWeight (fun i ↦ X i ω)) V} ≤ Real.exp (-t) := by
  have h := iIndepFun.measureReal_weightVariance_gt_le_of_ge_one hm hX_meas h_indep hp hH hV
    (c := 1) le_rfl ht
  norm_num at h ⊢
  exact h

/-- **Single-function categorical empirical Bernstein inequality** (valid for ALL `1 ≤ m`):
for i.i.d. categorical variables `(X i)_{i : Fin m}` with law `p : PMF S`, `0 ≤ V s' ≤ H`,
and `0 < δ' ≤ 1`:
`μ.real {ω | √(4 * Var_{P̂}(V) * log (4 / δ') / m) + 5 * H * log (4 / δ') / m < |P̂ V - P V|} ≤ δ'`.
-/
theorem iIndepFun.measureReal_abs_weightMean_sub_gt_empiricalBernstein_le [Fintype S]
    [DecidableEq S] [IsProbabilityMeasure μ] {m : ℕ} (hm : 1 ≤ m) {p : PMF S}
    {X : Fin m → Ω → S} (hX_meas : ∀ i : Fin m, Measurable (X i)) (h_indep : iIndepFun X μ)
    (hp : ∀ i : Fin m, ∀ s' : S, μ.real {ω | X i ω = s'} = (p s').toReal)
    {H : ℝ} (hH : 0 ≤ H) {V : S → ℝ} (hV : ∀ s', 0 ≤ V s' ∧ V s' ≤ H)
    {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1) :
    μ.real {ω | √(4 * weightVariance (empiricalCatWeight (fun i ↦ X i ω)) V *
          Real.log (4 / δ') / (m : ℝ)) + 5 * H * Real.log (4 / δ') / (m : ℝ) <
        |weightMean (empiricalCatWeight (fun i ↦ X i ω)) V -
          weightMean (fun s' ↦ (p s').toReal) V|} ≤ δ' := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog_ge_one : 1 ≤ Real.log (4 / δ') := by
    have h4 : (4 : ℝ) ≤ 4 / δ' := (le_div_iff₀ hδ0).mpr (by linarith)
    have hlog4 : (1.38 : ℝ) < Real.log (4 : ℝ) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      linarith [Real.log_two_gt_d9]
    have hlog_mono := Real.log_le_log (by norm_num : (0 : ℝ) < 4) h4
    linarith
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hsub_empty : {ω | √(4 * weightVariance (empiricalCatWeight (fun i ↦ X i ω)) V *
          Real.log (4 / δ') / ((1 : ℕ) : ℝ)) + 5 * H * Real.log (4 / δ') / ((1 : ℕ) : ℝ) <
        |weightMean (empiricalCatWeight (fun i ↦ X i ω)) V -
          weightMean (fun s' ↦ (p s').toReal) V|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, Nat.cast_one,
        div_one]
      have hdet : |weightMean (empiricalCatWeight (fun i ↦ X i ω)) V -
          weightMean (fun s' ↦ (p s').toReal) V| ≤ H := by
        have hab := abs_weightMean_sub_le
          (fun s' ↦ empiricalCatWeight_nonneg (fun i ↦ X i ω) s')
          (sum_empiricalCatWeight hm (fun i ↦ X i ω))
          (fun _ ↦ ENNReal.toReal_nonneg) (PMF.sum_toReal_eq_one p) hV
        linarith
      have hsqrt_nn : 0 ≤ √(4 * weightVariance (empiricalCatWeight (fun i ↦ X i ω)) V *
          Real.log (4 / δ')) := Real.sqrt_nonneg _
      have h5H : H ≤ 5 * H * Real.log (4 / δ') := by nlinarith
      linarith
    rw [hsub_empty, measureReal_empty]
    exact hδ0.le
  · have hm2' : 2 ≤ m := hm2
    let Y : Fin m → Ω → ℝ := fun i ω ↦ V (X i ω)
    have hY_indep : iIndepFun Y μ :=
      h_indep.comp (fun _ s' ↦ V s') (fun _ ↦ Measurable.of_discrete)
    let i₀ : Fin m := ⟨0, by omega⟩
    have hY_ident : ∀ i : Fin m, IdentDistrib (Y i) (Y i₀) μ μ := fun i ↦
      (identDistrib_of_measureReal_eq_pmf (hX_meas i) (hX_meas i₀) (hp i) (hp i₀)).comp
        Measurable.of_discrete
    have hY_mem : ∀ᵐ ω ∂μ, Y i₀ ω ∈ Icc (0 : ℝ) H := ae_of_all _ fun ω ↦ hV (X i₀ ω)
    have heb := measureReal_abs_sampleMean_sub_integral_gt_empiricalBernstein_le
      (by simpa using hm2') i₀ hH hδ0 hδ1 hY_indep hY_ident hY_mem
    refine (measureReal_mono fun ω hω ↦ ?_).trans heb
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [Fintype.card_fin]
    have hmean_emp : sampleMean (fun i ↦ Y i ω) =
        weightMean (empiricalCatWeight (fun i ↦ X i ω)) V :=
      (weightMean_empiricalCatWeight hm (fun i ↦ X i ω) V).symm
    have hmean_pop : ∫ y, Y i₀ y ∂μ = weightMean (fun s' ↦ (p s').toReal) V :=
      prob_weightMean_eq_integral (hX_meas i₀) (hp i₀) V
    have hvar_le : unbiasedSampleVariance (fun i ↦ Y i ω) ≤
        2 * weightVariance (empiricalCatWeight (fun i ↦ X i ω)) V :=
      unbiasedSampleVariance_le_two_mul_weightVariance hm2' (fun i ↦ X i ω) V
    have hm2_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2'
    have hcoef_le : 7 * (H - 0) * Real.log (4 / δ') / (3 * ((m : ℝ) - 1)) ≤
        5 * H * Real.log (4 / δ') / (m : ℝ) := by
      have hnum_nn : 0 ≤ H * Real.log (4 / δ') := mul_nonneg hH (by linarith)
      have hfrac : 7 / (3 * ((m : ℝ) - 1)) ≤ 5 / (m : ℝ) := by
        rw [div_le_div_iff₀ (by linarith) hm_pos]
        linarith
      calc 7 * (H - 0) * Real.log (4 / δ') / (3 * ((m : ℝ) - 1))
          = (7 / (3 * ((m : ℝ) - 1))) * (H * Real.log (4 / δ')) := by ring
        _ ≤ (5 / (m : ℝ)) * (H * Real.log (4 / δ')) :=
            mul_le_mul_of_nonneg_right hfrac hnum_nn
        _ = 5 * H * Real.log (4 / δ') / (m : ℝ) := by ring
    have hsqrt_le : √(2 * unbiasedSampleVariance (fun i ↦ Y i ω) * Real.log (4 / δ') / (m : ℝ)) ≤
        √(4 * weightVariance (empiricalCatWeight (fun i ↦ X i ω)) V *
          Real.log (4 / δ') / (m : ℝ)) := by
      refine Real.sqrt_le_sqrt ?_
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hm_pos.le
    rw [hmean_emp, hmean_pop]
    linarith

end SingleCategoricalConcentration

end Papers.arxiv_2304_07278
