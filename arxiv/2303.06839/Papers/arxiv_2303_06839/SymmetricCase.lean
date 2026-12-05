module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Narayanaswamy Balakrishnan,
   Raul Matsushita, "A closed-form expression for the variance of truncated distribution and its
   uses", arXiv:2303.06839 (v1), https://arxiv.org/abs/2303.06839. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06839.GeneralMoments
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Symmetric Truncation of Skewing Functions and Variance Factorization

This module formalizes the symmetric skewing-function specialization (Section 2.2, Proposition
2.10) from Roberto Vila, Narayanaswamy Balakrishnan, and Raul Matsushita, *"A closed-form
expression for the variance of truncated distribution and its uses"* (`arXiv:2303.06839v1`), under
standard Lean axioms.

For a Stieltjes skewing function `G` (satisfying `0 ≤ G x` and `G (-x) = 1 - G x`) symmetrically
truncated to `(-ℓ, ℓ]`, we prove that the mean vanishes, $I_G(0; -\ell, \ell) =
\ell^2 (C(\ell) - 1/2)$, $\mathrm{Var}(X) = \ell^2 H(\ell)$, and $1 / 2 \le C(\ell) \le G(\ell)$,
together with a concrete intended-domain witness on the standard Gaussian distribution.

## Main declarations

* `Papers.arxiv_2303_06839.integral_id_truncatedMeasure_symm_eq_zero`:
  vanishing of the mean for symmetrically truncated skewing functions.
* `Papers.arxiv_2303_06839.shiftedCdfLinearIntegral_symm_eq`:
  the identity $I_G(0; -\ell, \ell) = \ell^2 (C(\ell) - 1 / 2)$.
* `Papers.arxiv_2303_06839.variance_truncatedMeasure_symm_eq`:
  the variance factorization $\mathrm{Var}(X) = \ell^2 H(\ell)$.
* `Papers.arxiv_2303_06839.half_le_skewingConstC`,
  `Papers.arxiv_2303_06839.skewingConstC_le`,
  `Papers.arxiv_2303_06839.skewingConstC_mem_Icc`:
  the bounds $1 / 2 \le C(\ell) \le G(\ell)$.
* `Papers.arxiv_2303_06839.instIsSkewingFunctionCdfGaussianRealZeroOne`,
  `Papers.arxiv_2303_06839.exists_stdNormal_truncatedMeasure_witness`:
  skewing-function instance and intended-domain non-vacuity witness for the standard Gaussian law.

## Source correspondence

* Proposition 2.10 ↔ `integral_id_truncatedMeasure_symm_eq_zero`,
  `shiftedCdfLinearIntegral_symm_eq`, `variance_truncatedMeasure_symm_eq`,
  `half_le_skewingConstC`, `skewingConstC_le`, `skewingConstC_mem_Icc`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_06839

private theorem integral_id_zero_to (ℓ : ℝ) : ∫ y in (0 : ℝ)..ℓ, y = ℓ ^ 2 / 2 := by
  simp

/-- For a Stieltjes skewing function `G` and `0 < ℓ`, the mean of the symmetrically truncated
distribution on `(-ℓ, ℓ]` is zero. -/
theorem integral_id_truncatedMeasure_symm_eq_zero (G : StieltjesFunction ℝ)
    [IsSkewingFunction G] {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ x, x ∂truncatedMeasure G (-ℓ) ℓ = 0 := by
  have h1 := integral_sub_pow_truncatedMeasure_of_le G 0 (by linarith : -ℓ ≤ ℓ) one_pos
  simp only [sub_zero, pow_one, Nat.cast_one, one_mul, shiftedCdfNatIntegral_apply,
    Nat.sub_self, pow_zero, add_zero] at h1
  have h_int : ∫ y in (-ℓ)..ℓ, G y = ℓ := by
    have hint1 : IntervalIntegrable G volume (-ℓ) 0 := G.mono.intervalIntegrable
    have hint2 : IntervalIntegrable G volume 0 ℓ := G.mono.intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hneg : ∫ y in (-ℓ)..0, G y = ∫ y in (0 : ℝ)..ℓ, (1 - G y) := by
      have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := ℓ) (f := G)
      rw [neg_zero] at hcomp
      rw [← hcomp]
      exact intervalIntegral.integral_congr fun y _ ↦ IsSkewingFunction.neg_eq (G := G) y
    rw [hneg, ← intervalIntegral.integral_add (intervalIntegrable_const.sub hint2) hint2]
    simp
  rw [h1, h_int, IsSkewingFunction.neg_eq (G := G) ℓ]
  ring

/-- For a Stieltjes skewing function `G` and `ℓ ≠ 0`,
$I_G(0; -\ell, \ell) = \ell^2 (C(\ell) - 1/2)$. -/
theorem shiftedCdfLinearIntegral_symm_eq (G : StieltjesFunction ℝ) [IsSkewingFunction G]
    {ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    shiftedCdfLinearIntegral G 0 (-ℓ) ℓ = ℓ ^ 2 * (skewingConstC G ℓ - 1 / 2) := by
  have hint1 : IntervalIntegrable (fun y : ℝ ↦ y * G y) volume (-ℓ) 0 := by
    simpa using intervalIntegrable_pow_mul_shifted G 0 (-ℓ) 0 2
  have hint2 : IntervalIntegrable (fun y : ℝ ↦ y * G y) volume 0 ℓ := by
    simpa using intervalIntegrable_pow_mul_shifted G 0 0 ℓ 2
  rw [shiftedCdfLinearIntegral_apply]
  simp only [add_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hneg : ∫ y in (-ℓ)..0, y * G y =
      (∫ y in (0 : ℝ)..ℓ, y * G y) - ∫ y in (0 : ℝ)..ℓ, y := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := ℓ)
      (f := fun y : ℝ ↦ y * G y)
    rw [neg_zero] at hcomp
    rw [← hcomp]
    have hcongr : ∫ y in (0 : ℝ)..ℓ, -y * G (-y) = ∫ y in (0 : ℝ)..ℓ, (y * G y - y) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [IsSkewingFunction.neg_eq (G := G) y]
      ring
    rw [hcongr, intervalIntegral.integral_sub hint2
      (continuous_id'.intervalIntegrable 0 ℓ)]
  rw [hneg, integral_id_zero_to ℓ, skewingConstC_apply]
  have hℓ2 : ℓ ^ 2 ≠ 0 := pow_ne_zero 2 hℓ
  field_simp [hℓ2]
  ring

/-- For a Stieltjes skewing function `G` with `0 < ℓ` and `1 / 2 < G ℓ`, the variance of the
symmetrically truncated distribution on `(-ℓ, ℓ]` is $\ell^2 H(\ell)$ (Proposition 2.10). -/
theorem variance_truncatedMeasure_symm_eq (G : StieltjesFunction ℝ) [IsSkewingFunction G]
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hG : 1 / 2 < G ℓ) :
    Var[id; truncatedMeasure G (-ℓ) ℓ] = ℓ ^ 2 * varianceRatioH G ℓ := by
  rw [variance_truncatedMeasure_eq G (by linarith : -ℓ < ℓ),
    integral_id_truncatedMeasure_symm_eq_zero G hℓ]
  simp only [sub_zero]
  rw [shiftedCdfLinearIntegral_symm_eq G hℓ.ne', IsSkewingFunction.neg_eq (G := G) ℓ,
    varianceRatioH_apply]
  have hdenom : 2 * G ℓ - 1 ≠ 0 := by linarith
  calc
    (ℓ ^ 2 * G ℓ - (-ℓ) ^ 2 * (1 - G ℓ) - 2 * (ℓ ^ 2 * (skewingConstC G ℓ - 1 / 2))) /
        (G ℓ - (1 - G ℓ)) =
      (ℓ ^ 2 * (2 * G ℓ - 1) - ℓ ^ 2 * (2 * skewingConstC G ℓ - 1)) / (2 * G ℓ - 1) := by ring
    _ = ℓ ^ 2 * ((2 * G ℓ - 1) / (2 * G ℓ - 1) -
          (2 * skewingConstC G ℓ - 1) / (2 * G ℓ - 1)) := by ring
    _ = ℓ ^ 2 * (1 - (2 * skewingConstC G ℓ - 1) / (2 * G ℓ - 1)) := by
      rw [div_self hdenom]

/-- For a Stieltjes skewing function `G` and `0 < ℓ`, $1 / 2 \le C(\ell)$. -/
theorem half_le_skewingConstC (G : StieltjesFunction ℝ) [IsSkewingFunction G] {ℓ : ℝ}
    (hℓ : 0 < ℓ) : 1 / 2 ≤ skewingConstC G ℓ := by
  have hint2 : IntervalIntegrable (fun y : ℝ ↦ y * G y) volume 0 ℓ := by
    simpa using intervalIntegrable_pow_mul_shifted G 0 0 ℓ 2
  have hle : ∀ y ∈ Set.Icc 0 ℓ, y * (1 / 2 : ℝ) ≤ y * G y := by
    intro y hy
    have hG0 : (1 / 2 : ℝ) ≤ G y := by
      rw [← IsSkewingFunction.apply_zero (G := G)]
      exact G.mono hy.1
    exact mul_le_mul_of_nonneg_left hG0 hy.1
  have hint := intervalIntegral.integral_mono_on hℓ.le
    ((continuous_id'.intervalIntegrable 0 ℓ).mul_const (1 / 2)) hint2 hle
  rw [intervalIntegral.integral_mul_const, integral_id_zero_to ℓ] at hint
  rw [skewingConstC_apply]
  have hpos : 0 < 2 / ℓ ^ 2 := by positivity
  calc
    (1 / 2 : ℝ) = (2 / ℓ ^ 2) * (ℓ ^ 2 / 2 * (1 / 2)) := by
      field_simp [hℓ.ne']
    _ ≤ (2 / ℓ ^ 2) * ∫ y in (0 : ℝ)..ℓ, y * G y :=
      mul_le_mul_of_nonneg_left hint hpos.le

/-- For a Stieltjes function `G` and `0 < ℓ`, $C(\ell) \le G(\ell)$. -/
theorem skewingConstC_le (G : StieltjesFunction ℝ) {ℓ : ℝ}
    (hℓ : 0 < ℓ) : skewingConstC G ℓ ≤ G ℓ := by
  have hint2 : IntervalIntegrable (fun y : ℝ ↦ y * G y) volume 0 ℓ := by
    simpa using intervalIntegrable_pow_mul_shifted G 0 0 ℓ 2
  have hle : ∀ y ∈ Set.Icc 0 ℓ, y * G y ≤ y * G ℓ := by
    intro y hy
    exact mul_le_mul_of_nonneg_left (G.mono hy.2) hy.1
  have hint := intervalIntegral.integral_mono_on hℓ.le hint2
    ((continuous_id'.intervalIntegrable 0 ℓ).mul_const (G ℓ)) hle
  rw [intervalIntegral.integral_mul_const, integral_id_zero_to ℓ] at hint
  rw [skewingConstC_apply]
  have hpos : 0 < 2 / ℓ ^ 2 := by positivity
  calc
    (2 / ℓ ^ 2) * ∫ y in (0 : ℝ)..ℓ, y * G y ≤
        (2 / ℓ ^ 2) * ((ℓ ^ 2 / 2) * G ℓ) :=
      mul_le_mul_of_nonneg_left hint hpos.le
    _ = G ℓ := by
      field_simp [hℓ.ne']

/-- For a Stieltjes skewing function `G` and `0 < ℓ`, $C(\ell) \in [1/2, G(\ell)]$. -/
theorem skewingConstC_mem_Icc (G : StieltjesFunction ℝ) [IsSkewingFunction G] {ℓ : ℝ}
    (hℓ : 0 < ℓ) : skewingConstC G ℓ ∈ Set.Icc (1 / 2) (G ℓ) :=
  ⟨half_le_skewingConstC G hℓ, skewingConstC_le G hℓ⟩

/-! ### Intended-domain non-vacuity witness: standard Gaussian truncation -/

/-- The cumulative distribution function of the standard Gaussian law `gaussianReal 0 1` is a
skewing function. -/
instance instIsSkewingFunctionCdfGaussianRealZeroOne :
    IsSkewingFunction (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) where
  nonneg := ProbabilityTheory.cdf_nonneg (ProbabilityTheory.gaussianReal 0 1)
  neg_eq := TauCeti.Probability.cdf_gaussianReal_zero_one_neg

/-- Concrete intended-domain witness: the standard Gaussian cumulative distribution function
`Φ = cdf (gaussianReal 0 1)` truncated to `(-1, 1]` jointly satisfies the hypotheses and
conclusions of the moment identity, partial moment bounds, lower moment bound, variance formula,
and symmetric skewing-function variance representation. -/
theorem exists_stdNormal_truncatedMeasure_witness :
    let Φ : StieltjesFunction ℝ := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
    IsSkewingFunction Φ ∧
      Φ (-1) < Φ 1 ∧
      (1 / 2 : ℝ) < Φ 1 ∧
      IsProbabilityMeasure (truncatedMeasure Φ (-1) 1) ∧
      ∫ x, x ∂truncatedMeasure Φ (-1) 1 = 0 ∧
      Var[id; truncatedMeasure Φ (-1) 1] = varianceRatioH Φ 1 ∧
      skewingConstC Φ 1 ∈ Set.Icc (1 / 2) (Φ 1) := by
  dsimp only
  have hmono := TauCeti.Probability.strictMono_cdf_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have hlt : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-1) <
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1 :=
    hmono (by norm_num : (-1 : ℝ) < 1)
  have hhalf : (1 / 2 : ℝ) < ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1 := by
    have h0 : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 0 = 1 / 2 :=
      TauCeti.Probability.cdf_gaussianReal_self 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
    rw [← h0]
    exact hmono zero_lt_one
  refine ⟨inferInstance, hlt, hhalf, isProbabilityMeasure_truncatedMeasure hlt,
    integral_id_truncatedMeasure_symm_eq_zero _ zero_lt_one, ?_,
    skewingConstC_mem_Icc _ zero_lt_one⟩
  simpa using variance_truncatedMeasure_symm_eq
    (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) zero_lt_one hhalf

end Papers.arxiv_2303_06839
