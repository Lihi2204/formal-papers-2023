module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred Kume, Tomonari Sei, Andrew T. A.
   Wood, "A branch cut approach to the probability density and distribution functions of a
   linear combination of central and non-central Chi-square random variables", arXiv:2305.07434
   (v1), https://arxiv.org/abs/2305.07434. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07434.ComplexBinghamApplications
public import Papers.arxiv_2305_07434.DifferenceChiSquares

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Exponential-Difference Corollary and Printed Disproofs (`§4`)

Formalizes the exponential-difference Corollary of Section 4 of `arXiv:2305.07434v1`
(`Univariate_integral_reduced.tex:1375-1391`), giving closed-form expressions for both the
density `f_{X - Y}(z)` and the tail probabilities `P(X - Y > z)` (`z ≥ 0`) and
`P(X - Y ≤ z) = P(X - Y < z)` (`z ≤ 0`) when all components are central chi-squared random
variables with `n_i = n'_j = 2` and distinct positive rates:

* `chiSquaredDiffPDFReal_exp_diff_eq_of_nonneg` (`z ≥ 0`) and
  `chiSquaredDiffPDFReal_exp_diff_eq_of_nonpos` (`z ≤ 0`).
* `chiSquaredDiffMeasure_Ioi_exp_diff_eq` (`z ≥ 0`) and
  `chiSquaredDiffMeasure_Iic_exp_diff_eq_of_nonpos` (`z ≤ 0`).
* Concrete standing-hypothesis disproofs `diff_exp_corollary_printed_disproof` refuting both
  printed Corollary formulas (`L1381`, `L1388`), under both 0-based `(-1)^i` and 1-based
  `(-1)^{i+1}` conventions, and both as printed (`θ'_k - θ_i`) and after fixing `θ'_k - θ_i`
  to `θ'_k + θ_i`.

## Main declarations

* `Papers.«arxiv-2305.07434».chiSquaredDiffPDFReal_exp_diff_eq_of_nonneg`,
  `Papers.«arxiv-2305.07434».chiSquaredDiffPDFReal_exp_diff_eq_of_nonpos`
* `Papers.«arxiv-2305.07434».chiSquaredDiffMeasure_Ioi_exp_diff_eq`,
  `Papers.«arxiv-2305.07434».chiSquaredDiffMeasure_Iic_exp_diff_eq_of_nonpos`
* `Papers.«arxiv-2305.07434».diff_exp_corollary_printed_disproof`

## Source correspondence

* `Univariate_integral_reduced.tex:1375-1391` (Corollary to `Theorem:diff`).

## Formalization notes

* `Univariate_integral_reduced.tex:1381, 1388` both contain an extraneous alternating sign
  `(-1)^i` (which cancels against the sign of the denominator differences only under coalescence,
  not for distinct `θ_i`) and write `θ'_k - θ_i` instead of `θ'_k + θ_i` in the denominator.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Metric Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_07434

/-! ### 1. Repaired Exponential-Difference PDF and Tail Probabilities -/

section ExpDiffCorollary

/-- Closed-form probability density of the difference `X - Y` of two independent linear
combinations of exponential random variables (`n_i = n'_j = 2`, `γ = 0`) at `z ≥ 0`
(`Univariate_integral_reduced.tex:1380-1381`, repaired). -/
theorem chiSquaredDiffPDFReal_exp_diff_eq_of_nonneg {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [Fintype κ] [Nonempty κ]
    {θ₁ : ι → ℝ} (hθ₁ : ∀ i, 0 < θ₁ i) (hinj₁ : Function.Injective θ₁)
    {θ₂ : κ → ℝ} (hθ₂ : ∀ j, 0 < θ₂ j) {z : ℝ} (hz : 0 ≤ z) :
    chiSquaredDiffPDFReal θ₁ (fun _ ↦ 2) 0 θ₂ (fun _ ↦ 2) 0 z =
      (∏ i : ι, θ₁ i) * (∏ j : κ, θ₂ j) *
        ∑ i : ι, Real.exp (-(θ₁ i * z)) /
          ((∏ k ∈ Finset.univ.erase i, (θ₁ k - θ₁ i)) * ∏ j : κ, (θ₂ j + θ₁ i)) := by
  have hn₂ : ∀ j : κ, 0 < (2 : ℕ) := fun _ ↦ by norm_num
  have hterm_int : ∀ i : ι,
      IntegrableOn (fun y : ℝ ↦ (Real.exp (-(θ₁ i * z)) /
          ∏ k ∈ Finset.univ.erase i, (θ₁ k - θ₁ i)) *
        (Real.exp (-(θ₁ i * y)) * chiSquaredLinCombPDFReal θ₂ (fun _ ↦ 2) 0 y)) (Ioi 0) :=
    fun i ↦ by
      have hbase : Integrable (fun y : ℝ ↦
          Real.exp (-(θ₁ i * y)) * chiSquaredLinCombPDFReal θ₂ (fun _ ↦ 2) 0 y) := by
        simpa only [neg_mul] using integrable_exp_neg_mul_chiSquaredLinCombPDFReal hθ₂ hn₂ 0
          (fun j ↦ (neg_lt_zero.mpr (hθ₂ j)).trans (hθ₁ i))
      exact (hbase.const_mul _).integrableOn
  have hcongr : EqOn (fun y : ℝ ↦
        chiSquaredLinCombPDFReal θ₁ (fun _ ↦ 2) 0 (z + y) *
          chiSquaredLinCombPDFReal θ₂ (fun _ ↦ 2) 0 y)
      (fun y : ℝ ↦ (∏ i : ι, θ₁ i) * ∑ i : ι,
        (Real.exp (-(θ₁ i * z)) / ∏ k ∈ Finset.univ.erase i, (θ₁ k - θ₁ i)) *
          (Real.exp (-(θ₁ i * y)) * chiSquaredLinCombPDFReal θ₂ (fun _ ↦ 2) 0 y))
      (Ioi 0) := fun y hy ↦ by
    have hy0 : 0 < y := mem_Ioi.mp hy
    dsimp only
    rw [chiSquaredLinCombPDFReal_exp_sum_eq hθ₁ hinj₁ (by linarith : 0 < z + y),
      Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show -(θ₁ i * (z + y)) = -(θ₁ i * z) + -(θ₁ i * y) by ring, Real.exp_add]
    ring
  rw [chiSquaredDiffPDFReal_def, max_eq_left (neg_nonpos.mpr hz),
    setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
  have hterm_eval : ∀ i : ι,
      ∫ y in Ioi (0 : ℝ), (Real.exp (-(θ₁ i * z)) /
          ∏ k ∈ Finset.univ.erase i, (θ₁ k - θ₁ i)) *
        (Real.exp (-(θ₁ i * y)) * chiSquaredLinCombPDFReal θ₂ (fun _ ↦ 2) 0 y) =
      (∏ j : κ, θ₂ j) * (Real.exp (-(θ₁ i * z)) /
        ((∏ k ∈ Finset.univ.erase i, (θ₁ k - θ₁ i)) * ∏ j : κ, (θ₂ j + θ₁ i))) := fun i ↦ by
    rw [integral_const_mul, show (fun a : ℝ ↦ Real.exp (-(θ₁ i * a)) *
        chiSquaredLinCombPDFReal θ₂ (fun _ ↦ 2) 0 a) =
        fun s : ℝ ↦ Real.exp (-θ₁ i * s) * chiSquaredLinCombPDFReal θ₂ (fun _ ↦ 2) 0 s from
      funext fun s ↦ by rw [neg_mul],
      integral_Ioi_exp_neg_mul_chiSquaredLinCombPDFReal hθ₂ hn₂ 0
        (fun j ↦ (neg_lt_zero.mpr (hθ₂ j)).trans (hθ₁ i))]
    have hprod_eval : (∏ j : κ, (θ₂ j / (θ₂ j + θ₁ i)) ^ (((2 : ℕ) : ℝ) / 2) *
          Real.exp ((0 : κ → ℝ) j ^ 2 / (4 * θ₂ j) * (θ₂ j / (θ₂ j + θ₁ i) - 1))) =
        (∏ j : κ, θ₂ j) / ∏ j : κ, (θ₂ j + θ₁ i) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      norm_num
    rw [hprod_eval]
    ring
  simp_rw [hterm_eval, ← Finset.mul_sum]
  ring

/-- Closed-form probability density of `X - Y` at `z ≤ 0` in the exponential-difference case
(`n_i = n'_j = 2`, `γ = 0`) by reflection `f_{X - Y}(z) = f_{Y - X}(-z)`. -/
theorem chiSquaredDiffPDFReal_exp_diff_eq_of_nonpos {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] [DecidableEq κ]
    {θ₁ : ι → ℝ} (hθ₁ : ∀ i, 0 < θ₁ i)
    {θ₂ : κ → ℝ} (hθ₂ : ∀ j, 0 < θ₂ j) (hinj₂ : Function.Injective θ₂)
    {z : ℝ} (hz : z ≤ 0) :
    chiSquaredDiffPDFReal θ₁ (fun _ ↦ 2) 0 θ₂ (fun _ ↦ 2) 0 z =
      (∏ j : κ, θ₂ j) * (∏ i : ι, θ₁ i) *
        ∑ j : κ, Real.exp (θ₂ j * z) /
          ((∏ k ∈ Finset.univ.erase j, (θ₂ k - θ₂ j)) * ∏ i : ι, (θ₁ i + θ₂ j)) := by
  rw [chiSquaredDiffPDFReal_neg,
    chiSquaredDiffPDFReal_exp_diff_eq_of_nonneg hθ₂ hinj₂ hθ₁ (neg_nonneg.mpr hz)]
  simp_rw [mul_neg, neg_neg]

/-- Closed-form right-tail probability `P(X - Y > z)` for `z ≥ 0` in the exponential-difference
case (`n_i = n'_j = 2`, `γ = 0`) (`Univariate_integral_reduced.tex:1385-1388`, repaired). -/
theorem chiSquaredDiffMeasure_Ioi_exp_diff_eq {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [Fintype κ] [Nonempty κ]
    {θ₁ : ι → ℝ} (hθ₁ : ∀ i, 0 < θ₁ i) (hinj₁ : Function.Injective θ₁)
    {θ₂ : κ → ℝ} (hθ₂ : ∀ j, 0 < θ₂ j) {z : ℝ} (hz : 0 ≤ z) :
    (chiSquaredDiffMeasure θ₁ (fun _ ↦ (2 : ℝ)) 0 θ₂ (fun _ ↦ (2 : ℝ)) 0 (Ioi z)).toReal =
      (∏ i : ι, θ₁ i) * (∏ j : κ, θ₂ j) *
        ∑ i : ι, Real.exp (-(θ₁ i * z)) /
          (θ₁ i * (∏ k ∈ Finset.univ.erase i, (θ₁ k - θ₁ i)) * ∏ j : κ, (θ₂ j + θ₁ i)) := by
  have hn₁ : ∀ i : ι, 0 < (2 : ℕ) := fun _ ↦ by norm_num
  have hn₂ : ∀ j : κ, 0 < (2 : ℕ) := fun _ ↦ by norm_num
  let l₁ : ι → ℝ≥0 :=
    fun i ↦ ⟨(0 : ι → ℝ) i ^ 2 / (2 * θ₁ i), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ₁ i)).le⟩
  let l₂ : κ → ℝ≥0 :=
    fun j ↦ ⟨(0 : κ → ℝ) j ^ 2 / (2 * θ₂ j), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ₂ j)).le⟩
  have hl₁ : l₁ = 0 := by ext i; change (0 : ι → ℝ) i ^ 2 / (2 * θ₁ i) = 0; simp
  have hl₂ : l₂ = 0 := by ext j; change (0 : κ → ℝ) j ^ 2 / (2 * θ₂ j) = 0; simp
  have hdens := chiSquaredDiffMeasure_eq_withDensity hθ₁ hn₁ 0 hθ₂ hn₂ 0
  rw [show (fun i : ι ↦ ((2 : ℕ) : ℝ)) = fun _ ↦ (2 : ℝ) from rfl,
    show (fun j : κ ↦ ((2 : ℕ) : ℝ)) = fun _ ↦ (2 : ℝ) from rfl,
    show (fun i : ι ↦ (⟨(0 : ι → ℝ) i ^ 2 / (2 * θ₁ i), _⟩ : ℝ≥0)) = l₁ from rfl,
    show (fun j : κ ↦ (⟨(0 : κ → ℝ) j ^ 2 / (2 * θ₂ j), _⟩ : ℝ≥0)) = l₂ from rfl,
    hl₁, hl₂] at hdens
  let g : ℝ → ℝ := fun u ↦ (∏ i : ι, θ₁ i) * (∏ j : κ, θ₂ j) *
    ∑ i : ι, Real.exp (-(θ₁ i * u)) /
      ((∏ k ∈ Finset.univ.erase i, (θ₁ k - θ₁ i)) * ∏ j : κ, (θ₂ j + θ₁ i))
  have hcongr : ∀ u ∈ Ioi z,
      ENNReal.ofReal (chiSquaredDiffPDFReal θ₁ (fun _ ↦ 2) 0 θ₂ (fun _ ↦ 2) 0 u) =
        ENNReal.ofReal (g u) := fun u hu ↦ by
    rw [chiSquaredDiffPDFReal_exp_diff_eq_of_nonneg hθ₁ hinj₁ hθ₂ (hz.trans (mem_Ioi.mp hu).le)]
  have hterm_int : ∀ i : ι, IntegrableOn (fun u : ℝ ↦ Real.exp (-(θ₁ i * u)) /
      ((∏ k ∈ Finset.univ.erase i, (θ₁ k - θ₁ i)) * ∏ j : κ, (θ₂ j + θ₁ i))) (Ioi z) := fun i ↦ by
    rw [show (fun u : ℝ ↦ Real.exp (-(θ₁ i * u)) /
          ((∏ k ∈ Finset.univ.erase i, (θ₁ k - θ₁ i)) * ∏ j : κ, (θ₂ j + θ₁ i))) =
        fun u : ℝ ↦ ((∏ k ∈ Finset.univ.erase i, (θ₁ k - θ₁ i)) *
          ∏ j : κ, (θ₂ j + θ₁ i))⁻¹ * Real.exp (-(θ₁ i) * u) from funext fun u ↦ by
      rw [div_eq_mul_inv, mul_comm, neg_mul]]
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (hθ₁ i)) z).const_mul _
  have hg_int : IntegrableOn g (Ioi z) :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i).const_mul _
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi z)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    change 0 ≤ g u
    dsimp only [g]
    rw [← chiSquaredDiffPDFReal_exp_diff_eq_of_nonneg hθ₁ hinj₁ hθ₂ (hz.trans (mem_Ioi.mp hu).le)]
    exact chiSquaredDiffPDFReal_nonneg _ _ _ _ _ _ _
  have hmeas_val :
      (chiSquaredDiffMeasure θ₁ (fun _ ↦ (2 : ℝ)) 0 θ₂ (fun _ ↦ (2 : ℝ)) 0 (Ioi z)) =
        ENNReal.ofReal (∫ u in Ioi z, g u) := by
    rw [hdens, withDensity_apply _ measurableSet_Ioi,
      setLIntegral_congr_fun measurableSet_Ioi hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hg_int hnn]
  have hint_nn : 0 ≤ ∫ u in Ioi z, g u := by
    refine setIntegral_nonneg measurableSet_Ioi fun u hu ↦ ?_
    dsimp only [g]
    rw [← chiSquaredDiffPDFReal_exp_diff_eq_of_nonneg hθ₁ hinj₁ hθ₂ (hz.trans (mem_Ioi.mp hu).le)]
    exact chiSquaredDiffPDFReal_nonneg _ _ _ _ _ _ _
  rw [hmeas_val, ENNReal.toReal_ofReal hint_nn]
  dsimp only [g]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun u : ℝ ↦ Real.exp (-(θ₁ i * u)) /
        ((∏ k ∈ Finset.univ.erase i, (θ₁ k - θ₁ i)) * ∏ j : κ, (θ₂ j + θ₁ i))) =
      fun u : ℝ ↦ ((∏ k ∈ Finset.univ.erase i, (θ₁ k - θ₁ i)) *
        ∏ j : κ, (θ₂ j + θ₁ i))⁻¹ * Real.exp (-(θ₁ i) * u) from funext fun u ↦ by
    rw [div_eq_mul_inv, mul_comm, neg_mul],
    integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (hθ₁ i)) z]
  have hθi : θ₁ i ≠ 0 := (hθ₁ i).ne'
  rw [neg_mul, div_neg, neg_div, neg_neg]
  ring

/-- Closed-form left-tail probability `P(X - Y ≤ z) = P(X - Y < z)` for `z ≤ 0` in the
exponential-difference case (`n_i = n'_j = 2`, `γ = 0`). -/
theorem chiSquaredDiffMeasure_Iic_exp_diff_eq_of_nonpos {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] [DecidableEq κ]
    {θ₁ : ι → ℝ} (hθ₁ : ∀ i, 0 < θ₁ i)
    {θ₂ : κ → ℝ} (hθ₂ : ∀ j, 0 < θ₂ j) (hinj₂ : Function.Injective θ₂)
    {z : ℝ} (hz : z ≤ 0) :
    (chiSquaredDiffMeasure θ₁ (fun _ ↦ (2 : ℝ)) 0 θ₂ (fun _ ↦ (2 : ℝ)) 0 (Iic z)).toReal =
      (∏ j : κ, θ₂ j) * (∏ i : ι, θ₁ i) *
        ∑ j : κ, Real.exp (θ₂ j * z) /
          (θ₂ j * (∏ k ∈ Finset.univ.erase j, (θ₂ k - θ₂ j)) * ∏ i : ι, (θ₁ i + θ₂ j)) := by
  have hn₁ : ∀ i : ι, 0 < (2 : ℕ) := fun _ ↦ by norm_num
  have hn₂ : ∀ j : κ, 0 < (2 : ℕ) := fun _ ↦ by norm_num
  let l₁ : ι → ℝ≥0 :=
    fun i ↦ ⟨(0 : ι → ℝ) i ^ 2 / (2 * θ₁ i), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ₁ i)).le⟩
  let l₂ : κ → ℝ≥0 :=
    fun j ↦ ⟨(0 : κ → ℝ) j ^ 2 / (2 * θ₂ j), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ₂ j)).le⟩
  have hl₁ : l₁ = 0 := by ext i; change (0 : ι → ℝ) i ^ 2 / (2 * θ₁ i) = 0; simp
  have hl₂ : l₂ = 0 := by ext j; change (0 : κ → ℝ) j ^ 2 / (2 * θ₂ j) = 0; simp
  have hno := chiSquaredDiffMeasure_Iio_eq_Iic hθ₁ hn₁ 0 hθ₂ hn₂ 0 z
  rw [show (fun i : ι ↦ ((2 : ℕ) : ℝ)) = fun _ ↦ (2 : ℝ) from rfl,
    show (fun j : κ ↦ ((2 : ℕ) : ℝ)) = fun _ ↦ (2 : ℝ) from rfl,
    show (fun i : ι ↦ (⟨(0 : ι → ℝ) i ^ 2 / (2 * θ₁ i), _⟩ : ℝ≥0)) = l₁ from rfl,
    show (fun j : κ ↦ (⟨(0 : κ → ℝ) j ^ 2 / (2 * θ₂ j), _⟩ : ℝ≥0)) = l₂ from rfl,
    hl₁, hl₂] at hno
  rw [← hno]
  have hmap : chiSquaredDiffMeasure θ₁ (fun _ ↦ (2 : ℝ)) 0 θ₂ (fun _ ↦ (2 : ℝ)) 0 (Iio z) =
      chiSquaredDiffMeasure θ₂ (fun _ ↦ (2 : ℝ)) 0 θ₁ (fun _ ↦ (2 : ℝ)) 0 (Ioi (-z)) := by
    let μ₁ := chiSquaredLinCombMeasure θ₁ (fun _ ↦ (2 : ℝ)) 0
    let μ₂ := chiSquaredLinCombMeasure θ₂ (fun _ ↦ (2 : ℝ)) 0
    have : IsProbabilityMeasure μ₁ :=
      isProbabilityMeasure_chiSquaredLinCombMeasure _ (fun _ ↦ by norm_num) _
    have : IsProbabilityMeasure μ₂ :=
      isProbabilityMeasure_chiSquaredLinCombMeasure _ (fun _ ↦ by norm_num) _
    have hm_sub : Measurable fun p : ℝ × ℝ ↦ p.1 - p.2 := measurable_fst.sub measurable_snd
    rw [chiSquaredDiffMeasure_def, chiSquaredDiffMeasure_def,
      Measure.map_apply hm_sub measurableSet_Iio,
      Measure.map_apply hm_sub measurableSet_Ioi,
      show chiSquaredLinCombMeasure θ₁ (fun _ ↦ (2 : ℝ)) 0 = μ₁ from rfl,
      show chiSquaredLinCombMeasure θ₂ (fun _ ↦ (2 : ℝ)) 0 = μ₂ from rfl,
      ← Measure.prod_swap (μ := μ₂) (ν := μ₁),
      Measure.map_apply measurable_swap (measurableSet_Iio.preimage hm_sub)]
    congr 1
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Prod.swap_prod_mk, Set.mem_Iio, Set.mem_Ioi]
    constructor <;> intro h <;> linarith
  rw [hmap, chiSquaredDiffMeasure_Ioi_exp_diff_eq hθ₂ hinj₂ hθ₁ (neg_nonneg.mpr hz)]
  simp_rw [mul_neg, neg_neg]

end ExpDiffCorollary

/-! ### 2. Concrete Disproofs of Printed Corollary Formulas (`L1381`, `L1388`) -/

section ExpDiffDisproofs

/-- Concrete standing-hypothesis disproof of both printed exponential-difference Corollary formulas
(`Univariate_integral_reduced.tex:1381, 1388`):
1. At `θ₁ = ![1]`, `θ₂ = ![2]`, `z = 0`, both the printed PDF (`L1381`) and printed right tail
   (`L1388`) evaluate to `2` (under 0-based `(-1)^i`) or `-2` (under 1-based `(-1)^(i+1)`),
   refuting the true value `2 / 3` due to the wrong sign `θ'_k - θ_i` instead of `θ'_k + θ_i`.
2. Even after correcting `θ'_k - θ_i` to `θ'_k + θ_i`, at `θ₁ = ![1, 3]`, `θ₂ = ![2]`, `z = 1`,
   both 0-based `(-1)^i` and 1-based `(-1)^(i+1)` still disagree with the true PDF and right-tail
   probability (`e⁻¹ - (3 / 5) e⁻³` and `e⁻¹ - (1 / 5) e⁻³`). -/
theorem diff_exp_corollary_printed_disproof :
    (let θ₁ : Fin 1 → ℝ := ![1]
     let θ₂ : Fin 1 → ℝ := ![2]
     let z : ℝ := 0
     (∀ i, 0 < θ₁ i) ∧ Function.Injective θ₁ ∧ (∀ j, 0 < θ₂ j) ∧ 0 ≤ z ∧
       (∀ s : ℕ → ℝ, s 0 = 1 ∨ s 0 = -1 →
         chiSquaredDiffPDFReal θ₁ (fun _ ↦ 2) 0 θ₂ (fun _ ↦ 2) 0 z ≠
           (∏ i : Fin 1, θ₁ i) * (∏ j : Fin 1, θ₂ j) *
             ∑ i : Fin 1, s (i : ℕ) * (Real.exp (-(θ₁ i * z)) /
               ((∏ k ∈ Finset.univ.erase i, (θ₁ k - θ₁ i)) * ∏ j : Fin 1, (θ₂ j - θ₁ i)))) ∧
       (∀ s : ℕ → ℝ, s 0 = 1 ∨ s 0 = -1 →
         (chiSquaredDiffMeasure θ₁ (fun _ ↦ (2 : ℝ)) 0 θ₂ (fun _ ↦ (2 : ℝ)) 0
             (Ioi z)).toReal ≠
           (∏ i : Fin 1, θ₁ i) * (∏ j : Fin 1, θ₂ j) *
             ∑ i : Fin 1, s (i : ℕ) * (Real.exp (-(θ₁ i * z)) /
               (θ₁ i * (∏ k ∈ Finset.univ.erase i, (θ₁ k - θ₁ i)) *
                 ∏ j : Fin 1, (θ₂ j - θ₁ i))))) ∧
    (let θ₁ : Fin 2 → ℝ := ![1, 3]
     let θ₂ : Fin 1 → ℝ := ![2]
     let z : ℝ := 1
     (∀ i, 0 < θ₁ i) ∧ Function.Injective θ₁ ∧ (∀ j, 0 < θ₂ j) ∧ 0 ≤ z ∧
       (chiSquaredDiffPDFReal θ₁ (fun _ ↦ 2) 0 θ₂ (fun _ ↦ 2) 0 z ≠
         (∏ i : Fin 2, θ₁ i) * (∏ j : Fin 1, θ₂ j) *
           ∑ i : Fin 2, (-1 : ℝ) ^ (i : ℕ) * (Real.exp (-(θ₁ i * z)) /
             ((∏ k ∈ Finset.univ.erase i, (θ₁ k - θ₁ i)) * ∏ j : Fin 1, (θ₂ j + θ₁ i)))) ∧
       (chiSquaredDiffPDFReal θ₁ (fun _ ↦ 2) 0 θ₂ (fun _ ↦ 2) 0 z ≠
         (∏ i : Fin 2, θ₁ i) * (∏ j : Fin 1, θ₂ j) *
           ∑ i : Fin 2, (-1 : ℝ) ^ ((i : ℕ) + 1) * (Real.exp (-(θ₁ i * z)) /
             ((∏ k ∈ Finset.univ.erase i, (θ₁ k - θ₁ i)) * ∏ j : Fin 1, (θ₂ j + θ₁ i)))) ∧
       ((chiSquaredDiffMeasure θ₁ (fun _ ↦ (2 : ℝ)) 0 θ₂ (fun _ ↦ (2 : ℝ)) 0
           (Ioi z)).toReal ≠
         (∏ i : Fin 2, θ₁ i) * (∏ j : Fin 1, θ₂ j) *
           ∑ i : Fin 2, (-1 : ℝ) ^ (i : ℕ) * (Real.exp (-(θ₁ i * z)) /
             (θ₁ i * (∏ k ∈ Finset.univ.erase i, (θ₁ k - θ₁ i)) *
               ∏ j : Fin 1, (θ₂ j + θ₁ i)))) ∧
       ((chiSquaredDiffMeasure θ₁ (fun _ ↦ (2 : ℝ)) 0 θ₂ (fun _ ↦ (2 : ℝ)) 0
           (Ioi z)).toReal ≠
         (∏ i : Fin 2, θ₁ i) * (∏ j : Fin 1, θ₂ j) *
           ∑ i : Fin 2, (-1 : ℝ) ^ ((i : ℕ) + 1) * (Real.exp (-(θ₁ i * z)) /
             (θ₁ i * (∏ k ∈ Finset.univ.erase i, (θ₁ k - θ₁ i)) *
               ∏ j : Fin 1, (θ₂ j + θ₁ i))))) := by
  refine ⟨?_, ?_⟩
  · intro θ₁ θ₂ z
    have hθ₁ : ∀ i, 0 < θ₁ i := fun i ↦ by fin_cases i; dsimp [θ₁]; norm_num
    have hinj₁ : Function.Injective θ₁ := fun i j _ ↦ Subsingleton.elim i j
    have hθ₂ : ∀ j, 0 < θ₂ j := fun j ↦ by fin_cases j; dsimp [θ₂]; norm_num
    refine ⟨hθ₁, hinj₁, hθ₂, le_rfl, ?_, ?_⟩
    · intro s hs hEq
      rw [chiSquaredDiffPDFReal_exp_diff_eq_of_nonneg hθ₁ hinj₁ hθ₂ le_rfl] at hEq
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
        Finset.sum_singleton, Finset.erase_singleton, Finset.prod_empty, Fin.val_zero, θ₁, θ₂, z,
        Matrix.cons_val_zero] at hEq
      rcases hs with h0 | h0 <;> rw [h0] at hEq <;> norm_num at hEq
    · intro s hs hEq
      rw [chiSquaredDiffMeasure_Ioi_exp_diff_eq hθ₁ hinj₁ hθ₂ le_rfl] at hEq
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
        Finset.sum_singleton, Finset.erase_singleton, Finset.prod_empty, Fin.val_zero, θ₁, θ₂, z,
        Matrix.cons_val_zero] at hEq
      rcases hs with h0 | h0 <;> rw [h0] at hEq <;> norm_num at hEq
  · intro θ₁ θ₂ z
    have hθ₁ : ∀ i, 0 < θ₁ i := fun i ↦ by fin_cases i <;> dsimp [θ₁] <;> norm_num
    have hinj₁ : Function.Injective θ₁ := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [θ₁] at hij ⊢
    have hθ₂ : ∀ j, 0 < θ₂ j := fun j ↦ by fin_cases j; dsimp [θ₂]; norm_num
    have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    have hexp1 : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
    have hexp3 : 0 < Real.exp (-3 : ℝ) := Real.exp_pos _
    refine ⟨hθ₁, hinj₁, hθ₂, zero_le_one, ?_, ?_, ?_, ?_⟩
    · intro hEq
      rw [chiSquaredDiffPDFReal_exp_diff_eq_of_nonneg hθ₁ hinj₁ hθ₂ zero_le_one] at hEq
      simp only [Fin.prod_univ_two, Fin.prod_univ_one, Fin.sum_univ_two, he0, he1,
        Finset.prod_singleton, Fin.val_zero, Fin.val_one, θ₁, θ₂, z, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hEq
      norm_num at hEq
      linarith
    · intro hEq
      rw [chiSquaredDiffPDFReal_exp_diff_eq_of_nonneg hθ₁ hinj₁ hθ₂ zero_le_one] at hEq
      simp only [Fin.prod_univ_two, Fin.prod_univ_one, Fin.sum_univ_two, he0, he1,
        Finset.prod_singleton, Fin.val_zero, Fin.val_one, θ₁, θ₂, z, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hEq
      norm_num at hEq
      linarith
    · intro hEq
      rw [chiSquaredDiffMeasure_Ioi_exp_diff_eq hθ₁ hinj₁ hθ₂ zero_le_one] at hEq
      simp only [Fin.prod_univ_two, Fin.prod_univ_one, Fin.sum_univ_two, he0, he1,
        Finset.prod_singleton, Fin.val_zero, Fin.val_one, θ₁, θ₂, z, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hEq
      norm_num at hEq
      linarith
    · intro hEq
      rw [chiSquaredDiffMeasure_Ioi_exp_diff_eq hθ₁ hinj₁ hθ₂ zero_le_one] at hEq
      simp only [Fin.prod_univ_two, Fin.prod_univ_one, Fin.sum_univ_two, he0, he1,
        Finset.prod_singleton, Fin.val_zero, Fin.val_one, θ₁, θ₂, z, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hEq
      norm_num at hEq
      linarith

end ExpDiffDisproofs

end Papers.arxiv_2305_07434
