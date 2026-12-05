module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Taariq Mowzer, "Convergence in
   distribution of the Bernstein-Durrmeyer kernel and pointwise convergence of a generalised
   operator for functions of bounded variation", arXiv:2303.11061,
   https://arxiv.org/abs/2303.11061, DOI: https://doi.org/10.1016/j.jat.2024.106086. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.Durrmeyer.Bernstein
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Bernstein-Durrmeyer and Lupaş Beta Operators

This module formalizes the Gamma-extended Bernstein basis `p_{n,k}` on `[0, 1]` (extended by zero
outside `[0, 1]`), transparent aliases for the canonical Bernstein-Durrmeyer kernel `K_n` and
operator `M_n`, the weighted Bernstein-Durrmeyer operator `M_{n,w}`, and the Lupaş Beta operator
`L_n`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_11061.bernsteinBasis`: Gamma-extended basis `p_{n,k}`, with `_def`,
  `_apply`, `bernsteinBasis_eq_zero_of_notMem_Icc`,
  `bernsteinBasis_natCast_eq_eval_bernsteinPolynomial`, `bernsteinBasis_natCast_eq_indicator`,
  `_nonneg`, `_eq_inv_succ_mul_betaPDFReal`, `measurable_bernsteinBasis`.
* `Papers.arxiv_2303_11061.bernsteinDurrmeyerKernel`: abbreviation for
  `Polynomial.bernsteinDurrmeyerKernel`, with `integral_bernsteinDurrmeyerKernel_eq_one`.
* `Papers.arxiv_2303_11061.bernsteinDurrmeyerOp`: abbreviation for
  `Polynomial.bernsteinDurrmeyer`.
* `Papers.arxiv_2303_11061.weightedBernsteinDurrmeyerOp`: operator `M_{n,w}`, with `_def`,
  `_apply`, `weightedBernsteinDurrmeyerOp_one_eq`.
* `Papers.arxiv_2303_11061.lupasBetaOp`: Lupaş Beta operator `L_n`, with `_def`, `_apply`,
  `_eq_integral_betaMeasure`, `_eq_expectation`, `weightedBernsteinDurrmeyerOp_eq_sum_lupasBetaOp`,
  `weightedBernsteinDurrmeyerOp_zero_eq_lupasBetaOp`,
  `integral_eval_bernsteinPolynomial_mul_pos_of_bv`, `lupasBetaOp_pos_of_bv`.

## Source correspondence

* `Manuscript.tex`, Section 1: `p_{n,k}`, `K_n`, `M_n`, and
  `M_{n,w}`.
* `Manuscript.tex`, Section 2: Gamma extension of `p_{n,k}`.
* `Manuscript.tex`, Section 4: Lupaş Beta operator `L_n`,
  expectation identity, `M_{n,w}` representation, and denominator positivity.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_11061

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

private lemma choose_mul_fac_real {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk

private lemma choose_mul_beta_nat_eq_inv_succ {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℝ) * ProbabilityTheory.beta ((k : ℝ) + 1) (((n - k : ℕ) : ℝ) + 1) =
      ((n : ℝ) + 1)⁻¹ := by
  rw [ProbabilityTheory.beta]
  have hsum : ((k : ℝ) + 1) + (((n - k : ℕ) : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]; ring
  rw [hsum, Real.Gamma_nat_eq_factorial k, Real.Gamma_nat_eq_factorial (n - k),
    Real.Gamma_nat_eq_factorial (n + 1), Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  have hn_fac : (n.factorial : ℝ) ≠ 0 := by positivity
  calc
    (n.choose k : ℝ) * ((k.factorial : ℝ) * ((n - k).factorial : ℝ) /
        (((n : ℝ) + 1) * (n.factorial : ℝ)))
        = (n.factorial : ℝ) / (((n : ℝ) + 1) * (n.factorial : ℝ)) := by
      rw [← choose_mul_fac_real hk]; ring
    _ = ((n : ℝ) + 1)⁻¹ := by rw [div_mul_eq_div_div, div_right_comm, div_self hn_fac, one_div]

/-! ### Gamma-extended Bernstein basis -/

/-- Gamma-extended Bernstein basis `p_{n,k}(t)` for real index `k`, extended by `0` outside
`[0, 1]`. -/
noncomputable def bernsteinBasis (n : ℕ) (k t : ℝ) : ℝ :=
  if t ∈ Set.Icc (0 : ℝ) 1 then
    (Real.Gamma ((n : ℝ) + 1) / (Real.Gamma (k + 1) * Real.Gamma ((n : ℝ) - k + 1))) *
      t ^ k * (1 - t) ^ ((n : ℝ) - k)
  else 0

/-- Function-level unfolding of `bernsteinBasis`. -/
theorem bernsteinBasis_def (n : ℕ) (k : ℝ) :
    bernsteinBasis n k = fun t ↦ if t ∈ Set.Icc (0 : ℝ) 1 then
      (Real.Gamma ((n : ℝ) + 1) / (Real.Gamma (k + 1) * Real.Gamma ((n : ℝ) - k + 1))) *
        t ^ k * (1 - t) ^ ((n : ℝ) - k) else 0 := by rfl

@[simp, grind =]
theorem bernsteinBasis_apply (n : ℕ) (k t : ℝ) :
    bernsteinBasis n k t = if t ∈ Set.Icc (0 : ℝ) 1 then
      (Real.Gamma ((n : ℝ) + 1) / (Real.Gamma (k + 1) * Real.Gamma ((n : ℝ) - k + 1))) *
        t ^ k * (1 - t) ^ ((n : ℝ) - k) else 0 := by rfl

/-- Outside `[0, 1]`, `bernsteinBasis n k t` vanishes. -/
theorem bernsteinBasis_eq_zero_of_notMem_Icc (n : ℕ) (k : ℝ) {t : ℝ}
    (ht : t ∉ Set.Icc (0 : ℝ) 1) : bernsteinBasis n k t = 0 := by
  rw [bernsteinBasis_apply, ite_eq_right_iff.mpr fun h ↦ absurd h ht]

/-- At natural indices `k ≤ n` and `t ∈ [0, 1]`, `bernsteinBasis n (k : ℝ) t` coincides with
`(bernsteinPolynomial ℝ n k).eval t`. -/
theorem bernsteinBasis_natCast_eq_eval_bernsteinPolynomial {n k : ℕ} (hk : k ≤ n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    bernsteinBasis n (k : ℝ) t = (bernsteinPolynomial ℝ n k).eval t := by
  rw [bernsteinBasis_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  have hnk : (n : ℝ) - (k : ℝ) = ((n - k : ℕ) : ℝ) := (Nat.cast_sub hk).symm
  have hcoeff : Real.Gamma ((n : ℝ) + 1) /
      (Real.Gamma ((k : ℝ) + 1) * Real.Gamma ((n : ℝ) - (k : ℝ) + 1)) = (n.choose k : ℝ) := by
    rw [Real.Gamma_nat_eq_factorial n, Real.Gamma_nat_eq_factorial k, hnk,
      Real.Gamma_nat_eq_factorial (n - k), ← choose_mul_fac_real hk, mul_assoc]
    exact mul_div_cancel_right₀ (n.choose k : ℝ) (by positivity)
  rw [hcoeff, hnk, Real.rpow_natCast, Real.rpow_natCast]
  simp [bernsteinPolynomial, mul_assoc]

/-- At natural indices `k ≤ n`, `bernsteinBasis n (k : ℝ)` equals the `[0, 1]` indicator of
`(bernsteinPolynomial ℝ n k).eval`. -/
theorem bernsteinBasis_natCast_eq_indicator {n k : ℕ} (hk : k ≤ n) (t : ℝ) :
    bernsteinBasis n (k : ℝ) t =
      (Set.Icc (0 : ℝ) 1).indicator (fun s ↦ (bernsteinPolynomial ℝ n k).eval s) t := by
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · rw [bernsteinBasis_natCast_eq_eval_bernsteinPolynomial hk ht, Set.indicator_of_mem ht]
  · rw [bernsteinBasis_eq_zero_of_notMem_Icc n (k : ℝ) ht, Set.indicator_of_notMem ht]

/-- For `0 ≤ k ≤ n`, `bernsteinBasis n k t` is nonnegative. -/
theorem bernsteinBasis_nonneg {n : ℕ} {k : ℝ} (hk0 : 0 ≤ k) (hkn : k ≤ n) (t : ℝ) :
    0 ≤ bernsteinBasis n k t := by
  rw [bernsteinBasis_apply]; split_ifs with ht
  · have hgn := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)
    have hgk := Real.Gamma_pos_of_pos (by linarith : 0 < k + 1)
    have hgnk := Real.Gamma_pos_of_pos (by linarith : 0 < (n : ℝ) - k + 1)
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg ht.1 _))
      (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)
  · exact le_rfl

/-- On `(0, 1)`, multiplying `bernsteinBasis n k` by `n + 1` yields the beta density
`betaPDFReal (k + 1) (n - k + 1)`. -/
theorem bernsteinBasis_eq_inv_succ_mul_betaPDFReal {n : ℕ} {k t : ℝ} (hk0 : -1 < k)
    (hkn : k < (n : ℝ) + 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ((n : ℝ) + 1) * bernsteinBasis n k t =
      ProbabilityTheory.betaPDFReal (k + 1) ((n : ℝ) - k + 1) t := by
  rw [bernsteinBasis_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Set.Ioo_subset_Icc_self ht) h,
    ProbabilityTheory.betaPDFReal, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht.1, ht.2⟩ h,
    ProbabilityTheory.beta]
  have hsum : (k + 1) + ((n : ℝ) - k + 1) = ((n : ℝ) + 1) + 1 := by ring
  have hgk : Real.Gamma (k + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hgnk : Real.Gamma ((n : ℝ) - k + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [hsum, Real.Gamma_add_one (s := (n : ℝ) + 1) (by positivity), add_sub_cancel_right,
    add_sub_cancel_right]; field_simp

/-- `bernsteinBasis n k` is measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_bernsteinBasis (n : ℕ) (k : ℝ) : Measurable (bernsteinBasis n k) := by
  rw [bernsteinBasis_def]; exact Measurable.ite measurableSet_Icc (by fun_prop) measurable_const

/-! ### Bernstein-Durrmeyer kernel and classical operator -/

/-- Transparent alias for the canonical Bernstein-Durrmeyer kernel `K_n(x, t)`. -/
public noncomputable abbrev bernsteinDurrmeyerKernel := Polynomial.bernsteinDurrmeyerKernel

/-- Transparent alias for the canonical Bernstein-Durrmeyer operator `M_n`. -/
public noncomputable abbrev bernsteinDurrmeyerOp := Polynomial.bernsteinDurrmeyer

/-- For `x ∈ [0, 1]`, the Lebesgue integral of `(Set.Icc 0 1).indicator (K_n x)` over `ℝ` is
`1`. -/
theorem integral_bernsteinDurrmeyerKernel_eq_one {n : ℕ} {x : ℝ} (_hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ t, (Set.Icc (0 : ℝ) 1).indicator (Polynomial.bernsteinDurrmeyerKernel n x) t = 1 := by
  rw [MeasureTheory.integral_indicator measurableSet_Icc,
    Polynomial.integral_bernsteinDurrmeyerKernel_right]

/-! ### Weighted Bernstein-Durrmeyer operator and Lupaş Beta operator -/

/-- The weighted Bernstein-Durrmeyer operator `M_{n,w}(f)(x)`. -/
noncomputable def weightedBernsteinDurrmeyerOp (n : ℕ) (w f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n k).eval x *
    ((∫ t in (0 : ℝ)..1, f t * (bernsteinPolynomial ℝ n k).eval t * w t) /
      (∫ t in (0 : ℝ)..1, (bernsteinPolynomial ℝ n k).eval t * w t))

/-- Function-level unfolding of `weightedBernsteinDurrmeyerOp`. -/
theorem weightedBernsteinDurrmeyerOp_def (n : ℕ) (w f : ℝ → ℝ) :
    weightedBernsteinDurrmeyerOp n w f = fun x ↦ ∑ k ∈ Finset.range (n + 1),
      (bernsteinPolynomial ℝ n k).eval x *
        ((∫ t in (0 : ℝ)..1, f t * (bernsteinPolynomial ℝ n k).eval t * w t) /
          (∫ t in (0 : ℝ)..1, (bernsteinPolynomial ℝ n k).eval t * w t)) := by rfl

@[simp, grind =]
theorem weightedBernsteinDurrmeyerOp_apply (n : ℕ) (w f : ℝ → ℝ) (x : ℝ) :
    weightedBernsteinDurrmeyerOp n w f x = ∑ k ∈ Finset.range (n + 1),
      (bernsteinPolynomial ℝ n k).eval x *
        ((∫ t in (0 : ℝ)..1, f t * (bernsteinPolynomial ℝ n k).eval t * w t) /
          (∫ t in (0 : ℝ)..1, (bernsteinPolynomial ℝ n k).eval t * w t)) := by rfl

/-- When `w = 1` and `f` is interval integrable on `[0, 1]`, the weighted Bernstein-Durrmeyer
operator reduces to the classical Bernstein-Durrmeyer operator. -/
theorem weightedBernsteinDurrmeyerOp_one_eq {n : ℕ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume 0 1) (x : ℝ) :
    weightedBernsteinDurrmeyerOp n (fun _ ↦ 1) f x = Polynomial.bernsteinDurrmeyer n f x := by
  have hint : ∀ k ∈ Finset.range (n + 1), IntervalIntegrable
      (fun t ↦ f t * (((n : ℝ) + 1) *
        ((bernsteinPolynomial ℝ n k).eval x * (bernsteinPolynomial ℝ n k).eval t)))
      MeasureTheory.volume 0 1 := fun k _ ↦ hf.mul_continuousOn
    (continuous_const.mul (continuous_const.mul
      (bernsteinPolynomial ℝ n k).continuous)).continuousOn
  rw [weightedBernsteinDurrmeyerOp_apply, Polynomial.bernsteinDurrmeyer_eq_intervalIntegral]
  have hterm : ∀ k ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n k).eval x *
      ((∫ t in (0 : ℝ)..1, f t * (bernsteinPolynomial ℝ n k).eval t * 1) /
        (∫ t in (0 : ℝ)..1, (bernsteinPolynomial ℝ n k).eval t * 1)) =
      ∫ t in (0 : ℝ)..1, f t * (((n : ℝ) + 1) *
        ((bernsteinPolynomial ℝ n k).eval x * (bernsteinPolynomial ℝ n k).eval t)) := by
    intro k hk
    simp only [mul_one, Polynomial.integral_eval_bernsteinPolynomial n k
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), one_div, div_inv_eq_mul]
    rw [mul_comm _ ((n : ℝ) + 1), ← mul_assoc, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum hint]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Polynomial.bernsteinDurrmeyerKernel_apply, ← Finset.mul_sum, ← Finset.mul_sum]

/-- The Lupaş Beta operator `L_n(f)(y)`. -/
noncomputable def lupasBetaOp (n : ℕ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, f θ * (θ ^ ((n : ℝ) * y) * (1 - θ) ^ ((n : ℝ) * (1 - y)) /
    ProbabilityTheory.beta ((n : ℝ) * y + 1) ((n : ℝ) * (1 - y) + 1))

/-- Function-level unfolding of `lupasBetaOp`. -/
theorem lupasBetaOp_def (n : ℕ) (f : ℝ → ℝ) :
    lupasBetaOp n f = fun y ↦ ∫ θ in (0 : ℝ)..1, f θ * (θ ^ ((n : ℝ) * y) *
      (1 - θ) ^ ((n : ℝ) * (1 - y)) /
        ProbabilityTheory.beta ((n : ℝ) * y + 1) ((n : ℝ) * (1 - y) + 1)) := by rfl

@[simp, grind =]
theorem lupasBetaOp_apply (n : ℕ) (f : ℝ → ℝ) (y : ℝ) :
    lupasBetaOp n f y = ∫ θ in (0 : ℝ)..1, f θ * (θ ^ ((n : ℝ) * y) *
      (1 - θ) ^ ((n : ℝ) * (1 - y)) /
        ProbabilityTheory.beta ((n : ℝ) * y + 1) ((n : ℝ) * (1 - y) + 1)) := by rfl

/-- For `y ∈ [0, 1]`, `lupasBetaOp n f y` is the integral of `f` against
`betaMeasure (n * y + 1) (n * (1 - y) + 1)`. -/
theorem lupasBetaOp_eq_integral_betaMeasure {n : ℕ} (f : ℝ → ℝ) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    lupasBetaOp n f y =
      ∫ θ, f θ ∂(ProbabilityTheory.betaMeasure ((n : ℝ) * y + 1) ((n : ℝ) * (1 - y) + 1)) := by
  have ha : 0 < (n : ℝ) * y + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg n) hy.1) one_pos
  have hb : 0 < (n : ℝ) * (1 - y) + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hy.2)) one_pos
  rw [TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul ha hb f]
  simp only [smul_eq_mul]
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, lupasBetaOp_apply]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [add_sub_cancel_right]; ring

/-- Probabilistic representation of the Lupaş Beta operator: if `B` has distribution
`Beta(n * y + 1, n * (1 - y) + 1)` under `P`, `y ∈ [0, 1]`, and `f` is interval integrable on
`[0, 1]`, then `L_n(f)(y) = E[f(B)]`. -/
theorem lupasBetaOp_eq_expectation {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {n : ℕ} {f : ℝ → ℝ} {y : ℝ} {B : Ω → ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hf : IntervalIntegrable f MeasureTheory.volume 0 1)
    (hB : ProbabilityTheory.HasLaw B
      (ProbabilityTheory.betaMeasure ((n : ℝ) * y + 1) ((n : ℝ) * (1 - y) + 1)) P) :
    lupasBetaOp n f y = ∫ ω, f (B ω) ∂P := by
  have haesm_ioo : AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have haesm_ioc : AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      hf.1.aestronglyMeasurable
    rwa [MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
  have haesm_beta : AEStronglyMeasurable f
      (ProbabilityTheory.betaMeasure ((n : ℝ) * y + 1) ((n : ℝ) * (1 - y) + 1)) := by
    rw [TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo]
    exact haesm_ioo.mono_ac (MeasureTheory.withDensity_absolutelyContinuous _ _)
  rw [lupasBetaOp_eq_integral_betaMeasure f hy, ← hB.integral_comp haesm_beta, Function.comp_def]

private lemma lupasBetaOp_div_nat_eq {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (g : ℝ → ℝ) :
    lupasBetaOp n g ((k : ℝ) / n) =
      ((n : ℝ) + 1) * ∫ t in (0 : ℝ)..1, (bernsteinPolynomial ℝ n k).eval t * g t := by
  have hny : (n : ℝ) * ((k : ℝ) / n) = (k : ℝ) :=
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
  have hn1y : (n : ℝ) * (1 - (k : ℝ) / n) = ((n - k : ℕ) : ℝ) := by
    rw [mul_sub, mul_one, hny, Nat.cast_sub hk]
  have hinv_beta : (ProbabilityTheory.beta ((k : ℝ) + 1) (((n - k : ℕ) : ℝ) + 1))⁻¹ =
      ((n : ℝ) + 1) * (n.choose k : ℝ) := by
    refine inv_eq_of_mul_eq_one_right ?_
    calc ProbabilityTheory.beta ((k : ℝ) + 1) (((n - k : ℕ) : ℝ) + 1) *
          (((n : ℝ) + 1) * (n.choose k : ℝ))
        = ((n : ℝ) + 1) * ((n.choose k : ℝ) *
            ProbabilityTheory.beta ((k : ℝ) + 1) (((n - k : ℕ) : ℝ) + 1)) := by ring
      _ = 1 := by rw [choose_mul_beta_nat_eq_inv_succ hk, mul_inv_cancel₀ (by positivity)]
  rw [lupasBetaOp_apply, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [hny, hn1y, Real.rpow_natCast, Real.rpow_natCast, div_eq_mul_inv, hinv_beta]
  simp [bernsteinPolynomial]; ring

private lemma lupasBetaOp_zero_eq (g : ℝ → ℝ) :
    lupasBetaOp 0 g 0 = ∫ t in (0 : ℝ)..1, (bernsteinPolynomial ℝ 0 0).eval t * g t := by
  have hbeta11 : ProbabilityTheory.beta 1 1 = 1 := by
    rw [ProbabilityTheory.beta]; norm_num [Real.Gamma_one, Real.Gamma_two]
  rw [lupasBetaOp_apply]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp [bernsteinPolynomial, hbeta11]

/-- For `1 ≤ n`, the weighted Bernstein-Durrmeyer operator is expressed in terms of ratios of Lupaş
Beta operators at the nodes `k / n`. -/
theorem weightedBernsteinDurrmeyerOp_eq_sum_lupasBetaOp {n : ℕ} (hn : 1 ≤ n) (w f : ℝ → ℝ)
    (x : ℝ) :
    weightedBernsteinDurrmeyerOp n w f x =
      ∑ k ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n k).eval x *
        (lupasBetaOp n (fun t ↦ f t * w t) ((k : ℝ) / n) / lupasBetaOp n w ((k : ℝ) / n)) := by
  rw [weightedBernsteinDurrmeyerOp_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [lupasBetaOp_div_nat_eq hn hkn (fun t ↦ f t * w t), lupasBetaOp_div_nat_eq hn hkn w,
    mul_div_mul_left _ _ (by positivity)]
  congr 2; exact intervalIntegral.integral_congr fun t _ ↦ by ring

/-- Degree-zero specialization expressing `weightedBernsteinDurrmeyerOp 0 w f x` in terms of
`lupasBetaOp 0`. -/
theorem weightedBernsteinDurrmeyerOp_zero_eq_lupasBetaOp (w f : ℝ → ℝ) (x : ℝ) :
    weightedBernsteinDurrmeyerOp 0 w f x = (bernsteinPolynomial ℝ 0 0).eval x *
      (lupasBetaOp 0 (fun t ↦ f t * w t) 0 / lupasBetaOp 0 w 0) := by
  rw [weightedBernsteinDurrmeyerOp_apply, Finset.sum_range_one, lupasBetaOp_zero_eq,
    lupasBetaOp_zero_eq]
  congr 2; exact intervalIntegral.integral_congr fun t _ ↦ by ring

private lemma integral_eval_bernsteinPolynomial_mul_pos_of_subinterval {n k : ℕ} (hk : k ≤ n)
    {w : ℝ → ℝ} (hw_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_int : IntervalIntegrable w MeasureTheory.volume 0 1)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (hw_pos : ∀ t ∈ Set.Ioo a b, 0 < w t) :
    0 < ∫ t in (0 : ℝ)..1, (bernsteinPolynomial ℝ n k).eval t * w t := by
  have hint : IntervalIntegrable (fun t ↦ (bernsteinPolynomial ℝ n k).eval t * w t)
      MeasureTheory.volume 0 1 :=
    (hw_int.mul_continuousOn (bernsteinPolynomial ℝ n k).continuous.continuousOn).congr
      fun _ _ ↦ mul_comm _ _
  have hint_ab : IntervalIntegrable (fun t ↦ (bernsteinPolynomial ℝ n k).eval t * w t)
      MeasureTheory.volume a b := hint.mono_set (Set.uIcc_subset_uIcc
    (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨ha0, hab.le.trans hb1⟩)
    (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨ha0.trans hab.le, hb1⟩))
  have hpos_ab : ∀ t ∈ Set.Ioo a b, 0 < (bernsteinPolynomial ℝ n k).eval t * w t := fun t ht ↦
    mul_pos (Polynomial.bernsteinPolynomial_eval_pos hk (ha0.trans_lt ht.1)
      (ht.2.trans_le hb1)) (hw_pos t ht)
  have hnonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 1)]
      fun t ↦ (bernsteinPolynomial ℝ n k).eval t * w t := by
    rw [EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun t ht ↦
      mul_nonneg (Polynomial.bernsteinPolynomial_eval_nonneg ht.1.le ht.2)
        (hw_nonneg t (Set.Ioc_subset_Icc_self ht))
  exact (intervalIntegral.intervalIntegral_pos_of_pos_on hint_ab hpos_ab hab).trans_le
    (intervalIntegral.integral_mono_interval ha0 hab.le hb1 hnonneg hint)

/-- If `w` is nonnegative and of bounded variation on `[0, 1]`, interval integrable on `[0, 1]`,
and has a nonzero left or right limit at some `x ∈ (0, 1)`, then
`∫_0^1 (bernsteinPolynomial ℝ n k).eval t * w t dt > 0` for all `k ≤ n`. -/
theorem integral_eval_bernsteinPolynomial_mul_pos_of_bv {w : ℝ → ℝ}
    (hw_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_bv : BoundedVariationOn w (Set.Icc (0 : ℝ) 1))
    (hw_int : IntervalIntegrable w MeasureTheory.volume 0 1)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hlim : Function.leftLim w x ≠ 0 ∨ Function.rightLim w x ≠ 0)
    {n k : ℕ} (hk : k ≤ n) :
    0 < ∫ t in (0 : ℝ)..1, (bernsteinPolynomial ℝ n k).eval t * w t := by
  rcases hlim with hl | hr
  · have hnhds : 𝓝[Set.Icc (0 : ℝ) 1 ∩ Set.Iio x] x = 𝓝[<] x := by
      rw [Set.inter_comm]; exact nhdsWithin_inter_of_mem'
        (mem_of_superset (Ioo_mem_nhdsLT hx.1) fun t ht ↦ ⟨ht.1.le, (ht.2.trans hx.2).le⟩)
    have htend : Tendsto w (𝓝[<] x) (𝓝 (Function.leftLim w x)) :=
      tendsto_leftLim_of_tendsto (hnhds ▸ hw_bv.exists_tendsto_left x)
    have hge : 0 ≤ Function.leftLim w x := ge_of_tendsto htend <|
      mem_of_superset (Ioo_mem_nhdsLT hx.1) fun t ht ↦ hw_nonneg t ⟨ht.1.le, (ht.2.trans hx.2).le⟩
    obtain ⟨a, hax, ha⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
      (htend.eventually (Ioi_mem_nhds (lt_of_le_of_ne hge (Ne.symm hl))))
    exact integral_eval_bernsteinPolynomial_mul_pos_of_subinterval hk hw_nonneg hw_int
      (le_max_left 0 a) (max_lt hx.1 hax) hx.2.le fun t ht ↦
        ha ⟨(le_max_right 0 a).trans_lt ht.1, ht.2⟩
  · have hnhds : 𝓝[Set.Icc (0 : ℝ) 1 ∩ Set.Ioi x] x = 𝓝[>] x := by
      rw [Set.inter_comm]; exact nhdsWithin_inter_of_mem'
        (mem_of_superset (Ioo_mem_nhdsGT hx.2) fun t ht ↦ ⟨(hx.1.trans ht.1).le, ht.2.le⟩)
    have htend : Tendsto w (𝓝[>] x) (𝓝 (Function.rightLim w x)) :=
      tendsto_rightLim_of_tendsto (hnhds ▸ hw_bv.exists_tendsto_right x)
    have hge : 0 ≤ Function.rightLim w x := ge_of_tendsto htend <|
      mem_of_superset (Ioo_mem_nhdsGT hx.2) fun t ht ↦ hw_nonneg t ⟨(hx.1.trans ht.1).le, ht.2.le⟩
    obtain ⟨b, hxb, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (htend.eventually (Ioi_mem_nhds (lt_of_le_of_ne hge (Ne.symm hr))))
    exact integral_eval_bernsteinPolynomial_mul_pos_of_subinterval hk hw_nonneg hw_int hx.1.le
      (lt_min hx.2 hxb) (min_le_left 1 b) fun t ht ↦ hb ⟨ht.1, ht.2.trans_le (min_le_right 1 b)⟩

/-- Under the same bounded-variation and nonvanishing one-sided limit hypotheses on `w`, the Lupaş
Beta operator values `L_n(w)(k / n)` are strictly positive for `1 ≤ n` and `k ≤ n`. -/
theorem lupasBetaOp_pos_of_bv {w : ℝ → ℝ}
    (hw_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_bv : BoundedVariationOn w (Set.Icc (0 : ℝ) 1))
    (hw_int : IntervalIntegrable w MeasureTheory.volume 0 1)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hlim : Function.leftLim w x ≠ 0 ∨ Function.rightLim w x ≠ 0)
    {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) : 0 < lupasBetaOp n w ((k : ℝ) / n) := by
  rw [lupasBetaOp_div_nat_eq hn hk w]
  exact mul_pos (by positivity)
    (integral_eval_bernsteinPolynomial_mul_pos_of_bv hw_nonneg hw_bv hw_int hx hlim hk)

end Papers.arxiv_2303_11061
