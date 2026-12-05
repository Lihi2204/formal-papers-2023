module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago M. P. de Abreu, Ricardo Miranda
   Martins, "Sharp estimates for the number of limit cycles in discontinuous generalized
   Li\'enard equations", arXiv:2307.09599, https://arxiv.org/abs/2307.09599. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2307_09599.Defs

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# First-Order Averaged Polynomial and Descartes' Rule Realization

Evaluation of the trigonometric integrals $I(f, r)$ and $J(g, r)$, explicit polynomial
representation `averagedPoly f g` of the first-order averaged function $F_0(r)$ for $r > 0$,
Descartes' rule of signs upper bound $\lfloor n/2 \rfloor + \lfloor m/2 \rfloor + 1$ on positive
roots, and sharp converse realization with simple positive roots.

## Main declarations

* `Papers.«arxiv-2307.09599».integral_cos_odd_mul_sin_sq`,
  `Papers.«arxiv-2307.09599».evenCosSinSqCoeff`,
  `Papers.«arxiv-2307.09599».evenCosSinSqCoeff_pos`,
  `Papers.«arxiv-2307.09599».integral_cos_even_mul_sin_sq`,
  `Papers.«arxiv-2307.09599».integral_cos_pow_mul_sin_zero_pi`,
  `Papers.«arxiv-2307.09599».integral_cos_odd_mul_sin_zero_pi`,
  `Papers.«arxiv-2307.09599».integral_cos_even_mul_sin_zero_pi`: exact trigonometric moment
  formulas over $[0, 2\pi]$ and $[0, \pi]$.
* `Papers.«arxiv-2307.09599».averagedFunc_eq_odd_add_even`,
  `Papers.«arxiv-2307.09599».oddPolarIntegral_eq_sum`,
  `Papers.«arxiv-2307.09599».evenPolarIntegral_eq_sum`,
  `Papers.«arxiv-2307.09599».averagedPoly`,
  `Papers.«arxiv-2307.09599».averagedFunc_eq_eval_averagedPoly`,
  `Papers.«arxiv-2307.09599».hasDerivAt_averagedFunc`: splitting $F_0(r) = \frac{1}{2\pi}(I + 2J)$
  and equivalence with the polynomial `averagedPoly f g` for $r > 0$.
* `Papers.«arxiv-2307.09599».descartes_pos_roots_le_signVariations`,
  `Papers.«arxiv-2307.09599».signVariations_le_card_support_sub_one`,
  `Papers.«arxiv-2307.09599».card_pos_roots_averagedPoly_le`,
  `Papers.«arxiv-2307.09599».exists_sparse_poly_exact_pos_roots`,
  `Papers.«arxiv-2307.09599».exists_polys_exact_simple_pos_roots_averagedFunc`: Descartes' rule of
  signs bound and sharp realization of $\lfloor n/2 \rfloor + \lfloor m/2 \rfloor + 1$ simple
  positive roots for $F_0(r)$.
* `Papers.«arxiv-2307.09599».erratum_evenPolarIntegral_sign_counterexample`,
  `Papers.«arxiv-2307.09599».erratum_oddPolarIntegral_index_counterexample`: verified
  counterexamples documenting the intermediate formula errata in `main.tex:246, 254-257, 291, 301`.

## Source correspondence

* `main.tex` (`arXiv:2307.09599`):
  - `\label{theodescartes}` (`main.tex:182-184`): `descartes_pos_roots_le_signVariations`,
    `signVariations_le_card_support_sub_one`, `exists_sparse_poly_exact_pos_roots`.
  - Section 3 (`main.tex:221-260`, `289-301`): `integral_cos_odd_mul_sin_sq`,
    `evenCosSinSqCoeff`, `evenCosSinSqCoeff_pos`, `integral_cos_even_mul_sin_sq`,
    `integral_cos_pow_mul_sin_zero_pi`, `integral_cos_odd_mul_sin_zero_pi`,
    `integral_cos_even_mul_sin_zero_pi`, `averagedFunc_eq_odd_add_even`,
    `oddPolarIntegral_eq_sum`, `evenPolarIntegral_eq_sum`, `averagedPoly`,
    `averagedFunc_eq_eval_averagedPoly`, `hasDerivAt_averagedFunc`,
    `card_pos_roots_averagedPoly_le`, `exists_polys_exact_simple_pos_roots_averagedFunc`,
    `erratum_evenPolarIntegral_sign_counterexample`,
    `erratum_oddPolarIntegral_index_counterexample`.

-/

public section

noncomputable section

open MeasureTheory Polynomial Real Set

namespace Papers.arxiv_2307_09599

/-! ### 1. Trigonometric Moment Formulas -/

/-- For every $k \in \mathbb{N}$, $\int_0^{2\pi} \cos^{2k+1}\theta \sin^2\theta\,d\theta = 0$. -/
theorem integral_cos_odd_mul_sin_sq (k : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ (2 * k + 1) * Real.sin θ ^ 2 = 0 := by
  have hcomm :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ (2 * k + 1) * Real.sin θ ^ 2) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2 * Real.cos θ ^ (2 * k + 1) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    ring
  rw [hcomm, integral_sin_pow_mul_cos_pow_odd 2 k, Real.sin_two_pi, Real.sin_zero,
    intervalIntegral.integral_same]

/-- Normalized even trigonometric moment
$\alpha_k = \frac{1}{\pi} \int_0^{2\pi} \cos^{2k}\theta \sin^2\theta\,d\theta$. -/
def evenCosSinSqCoeff (k : ℕ) : ℝ :=
  (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ (2 * k) * Real.sin θ ^ 2

/-- Each normalized even trigonometric moment $\alpha_k$ is strictly positive. -/
theorem evenCosSinSqCoeff_pos (k : ℕ) : 0 < evenCosSinSqCoeff k := by
  rw [evenCosSinSqCoeff]
  refine mul_pos (one_div_pos.mpr Real.pi_pos) ?_
  refine intervalIntegral.integral_pos (by linarith [Real.pi_pos]) (by fun_prop)
    (fun θ _ ↦ mul_nonneg (Even.pow_nonneg (even_two_mul k) _) (sq_nonneg _))
    ⟨Real.pi / 4, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  positivity

/-- For every $k \in \mathbb{N}$,
$\int_0^{2\pi} \cos^{2k}\theta \sin^2\theta\,d\theta = \pi \alpha_k$. -/
theorem integral_cos_even_mul_sin_sq (k : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ (2 * k) * Real.sin θ ^ 2 =
      Real.pi * evenCosSinSqCoeff k := by
  rw [evenCosSinSqCoeff, ← mul_assoc, mul_one_div_cancel Real.pi_ne_zero, one_mul]

/-- For every $j \in \mathbb{N}$,
$\int_0^\pi \cos^j\theta \sin\theta\,d\theta = \frac{1 - (-1)^{j+1}}{j + 1}$. -/
theorem integral_cos_pow_mul_sin_zero_pi (j : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ j * Real.sin θ =
      (1 - (-1 : ℝ) ^ (j + 1)) / (j + 1) := by
  have hcomm :
      (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ j * Real.sin θ) =
        ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (2 * 0 + 1) * Real.cos θ ^ j := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    ring
  rw [hcomm, integral_sin_pow_odd_mul_cos_pow 0 j, Real.cos_pi, Real.cos_zero]
  simp only [pow_zero, mul_one, integral_pow, one_pow]

/-- For every $j \in \mathbb{N}$,
$\int_0^\pi \cos^{2j+1}\theta \sin\theta\,d\theta = 0$. -/
theorem integral_cos_odd_mul_sin_zero_pi (j : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * j + 1) * Real.sin θ = 0 := by
  rw [integral_cos_pow_mul_sin_zero_pi]
  have hpow : (-1 : ℝ) ^ (2 * j + 1 + 1) = 1 := Even.neg_one_pow ⟨j + 1, by omega⟩
  rw [hpow]
  norm_num

/-- For every $j \in \mathbb{N}$,
$\int_0^\pi \cos^{2j}\theta \sin\theta\,d\theta = \frac{2}{2j + 1}$. -/
theorem integral_cos_even_mul_sin_zero_pi (j : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * j) * Real.sin θ = 2 / (2 * j + 1) := by
  rw [integral_cos_pow_mul_sin_zero_pi]
  have hpow : (-1 : ℝ) ^ (2 * j + 1) = -1 := Odd.neg_one_pow ⟨j, rfl⟩
  rw [hpow]
  push_cast
  ring

/-! ### 2. Splitting and Polynomial Formula for `averagedFunc` -/

private lemma measurable_sign_mul_sin (r : ℝ) :
    Measurable fun θ : ℝ ↦ Real.sign (r * Real.sin θ) := by
  have hlin : Measurable fun θ : ℝ ↦ r * Real.sin θ :=
    measurable_const.mul Real.measurable_sin
  have heq :
      (fun θ : ℝ ↦ Real.sign (r * Real.sin θ)) =
        fun θ ↦ if r * Real.sin θ < 0 then -1 else if 0 < r * Real.sin θ then 1 else 0 := by
    ext θ
    rcases lt_trichotomy (r * Real.sin θ) 0 with h | h | h
    · rw [Real.sign_of_neg h]
      simp [h]
    · rw [h, Real.sign_zero]
      simp
    · rw [Real.sign_of_pos h]
      simp [h, not_lt_of_gt h]
  rw [heq]
  exact Measurable.ite (measurableSet_lt hlin measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const hlin) measurable_const measurable_const)

private lemma intervalIntegrable_sign_part (g : ℝ[X]) (r a b : ℝ) :
    IntervalIntegrable
      (fun θ ↦ Real.sin θ * Real.sign (r * Real.sin θ) * g.eval (r * Real.cos θ))
      volume a b := by
  have hcont_g : Continuous fun θ : ℝ ↦ g.eval (r * Real.cos θ) :=
    g.continuous.comp (continuous_const.mul Real.continuous_cos)
  have hmeas :
      Measurable fun θ : ℝ ↦
        Real.sin θ * Real.sign (r * Real.sin θ) * g.eval (r * Real.cos θ) :=
    (Real.measurable_sin.mul (measurable_sign_mul_sin r)).mul hcont_g.measurable
  have hIntOn :
      IntegrableOn
        (fun θ ↦ Real.sin θ * Real.sign (r * Real.sin θ) * g.eval (r * Real.cos θ))
        (Set.uIcc a b) volume := by
    refine (hcont_g.norm.integrableOn_uIcc (μ := volume)).mono' hmeas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun θ ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    have hs1 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    have hs2 : |Real.sign (r * Real.sin θ)| ≤ 1 := by
      rcases lt_trichotomy (r * Real.sin θ) 0 with h | h | h
      · rw [Real.sign_of_neg h, abs_neg, abs_one]
      · rw [h, Real.sign_zero, abs_zero]; exact zero_le_one
      · rw [Real.sign_of_pos h, abs_one]
    calc
      |Real.sin θ| * |Real.sign (r * Real.sin θ)| * |g.eval (r * Real.cos θ)|
          ≤ 1 * 1 * |g.eval (r * Real.cos θ)| := by gcongr
      _ = |g.eval (r * Real.cos θ)| := by ring
  exact hIntOn.intervalIntegrable

private lemma integral_sign_part_zero_pi {g : ℝ[X]} {r : ℝ} (hr : 0 < r) :
    (∫ θ in (0 : ℝ)..Real.pi,
        Real.sin θ * Real.sign (r * Real.sin θ) * g.eval (r * Real.cos θ)) =
      evenPolarIntegral g r := by
  rw [evenPolarIntegral_def]
  refine intervalIntegral.integral_congr_ae ?_
  have hfin : ({0, Real.pi} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) :=
    compl_mem_ae_iff.mpr ((Set.toFinite ({0, Real.pi} : Set ℝ)).measure_zero volume)
  filter_upwards [hfin] with θ hne hθ
  rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
  have hpi : θ ≠ Real.pi := fun h ↦ hne (by simp [h])
  have hpos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (lt_of_le_of_ne hθ.2 hpi)
  rw [Real.sign_of_pos (mul_pos hr hpos), mul_one]

private lemma integral_sign_part_pi_two_pi {g : ℝ[X]} {r : ℝ} (hr : 0 < r) :
    (∫ θ in Real.pi..(2 * Real.pi),
        Real.sin θ * Real.sign (r * Real.sin θ) * g.eval (r * Real.cos θ)) =
      evenPolarIntegral g r := by
  have h1 :
      (∫ θ in Real.pi..(2 * Real.pi),
          Real.sin θ * Real.sign (r * Real.sin θ) * g.eval (r * Real.cos θ)) =
        ∫ θ in Real.pi..(2 * Real.pi), -(Real.sin θ * g.eval (r * Real.cos θ)) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hfin : ({Real.pi, 2 * Real.pi} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) :=
      compl_mem_ae_iff.mpr ((Set.toFinite ({Real.pi, 2 * Real.pi} : Set ℝ)).measure_zero volume)
    filter_upwards [hfin] with θ hne hθ
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
    have h2pi : θ ≠ 2 * Real.pi := fun h ↦ hne (by simp [h])
    have hlt2pi : θ < 2 * Real.pi := lt_of_le_of_ne hθ.2 h2pi
    have hneg : Real.sin θ < 0 := by
      have hpos : 0 < Real.sin (θ - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith)
      have hsub : Real.sin (θ - Real.pi) = -Real.sin θ := by
        rw [sub_eq_add_neg, Real.sin_add, Real.sin_neg, Real.cos_neg, Real.sin_pi, Real.cos_pi]
        ring
      linarith
    rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hr hneg)]
    ring
  rw [h1, evenPolarIntegral_def]
  have hrefl :=
    intervalIntegral.integral_comp_sub_left
      (fun θ ↦ -(Real.sin θ * g.eval (r * Real.cos θ))) (2 * Real.pi)
      (a := 0) (b := Real.pi)
  have hsimp :
      (∫ φ in (0 : ℝ)..Real.pi,
          -(Real.sin (2 * Real.pi - φ) * g.eval (r * Real.cos (2 * Real.pi - φ)))) =
        ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * g.eval (r * Real.cos φ) := by
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    rw [Real.sin_two_pi_sub, Real.cos_two_pi_sub]
    ring
  have hpi2 : 2 * Real.pi - Real.pi = Real.pi := by ring
  have hpi0 : 2 * Real.pi - 0 = 2 * Real.pi := by ring
  rw [hsimp, hpi2, hpi0] at hrefl
  exact hrefl.symm

/-- For $r > 0$, the averaged function splits as $F_0(r) = \frac{1}{2\pi}(I(f, r) + 2 J(g, r))$. -/
theorem averagedFunc_eq_odd_add_even {f g : ℝ[X]} {r : ℝ} (hr : 0 < r) :
    averagedFunc f g r =
      (1 / (2 * Real.pi)) * (oddPolarIntegral f r + 2 * evenPolarIntegral g r) := by
  rw [averagedFunc_def]
  congr 1
  have hsplit :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), firstOrderAvgIntegrand f g r θ) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), f.eval (r * Real.cos θ) * r * Real.sin θ ^ 2) +
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Real.sin θ * Real.sign (r * Real.sin θ) * g.eval (r * Real.cos θ) := by
    have hfun :
        (fun θ ↦ firstOrderAvgIntegrand f g r θ) =
          (fun θ ↦ f.eval (r * Real.cos θ) * r * Real.sin θ ^ 2) +
            (fun θ ↦ Real.sin θ * Real.sign (r * Real.sin θ) * g.eval (r * Real.cos θ)) := by
      ext θ
      simp only [Pi.add_apply, firstOrderAvgIntegrand_apply, polarPerturbation_apply]
      ring
    rw [hfun]
    refine intervalIntegral.integral_add ?_ (intervalIntegrable_sign_part g r 0 (2 * Real.pi))
    have hcont_f : Continuous fun θ : ℝ ↦ f.eval (r * Real.cos θ) * r * Real.sin θ ^ 2 :=
      ((f.continuous.comp (continuous_const.mul Real.continuous_cos)).mul continuous_const).mul
        (Real.continuous_sin.pow 2)
    exact hcont_f.intervalIntegrable _ _
  have h2 :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.sin θ * Real.sign (r * Real.sin θ) * g.eval (r * Real.cos θ)) =
        (∫ θ in (0 : ℝ)..Real.pi,
            Real.sin θ * Real.sign (r * Real.sin θ) * g.eval (r * Real.cos θ)) +
          ∫ θ in Real.pi..(2 * Real.pi),
            Real.sin θ * Real.sign (r * Real.sin θ) * g.eval (r * Real.cos θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sign_part g r 0 Real.pi)
      (intervalIntegrable_sign_part g r Real.pi (2 * Real.pi))).symm
  rw [hsplit, h2, ← oddPolarIntegral_def, integral_sign_part_zero_pi hr,
    integral_sign_part_pi_two_pi hr]
  ring

private lemma finset_sum_range_even_odd (N : ℕ) (h : ℕ → ℝ) (hodd : ∀ k : ℕ, h (2 * k + 1) = 0) :
    (∑ k ∈ Finset.range (N + 1), h k) = ∑ i ∈ Finset.range (N / 2 + 1), h (2 * i) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (fun k ↦ k % 2 = 0)]
  have hodd_sum : (∑ k ∈ (Finset.range (N + 1)).filter (fun k ↦ ¬k % 2 = 0), h k) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp only [Finset.mem_filter] at hk
    have hk_eq : k = 2 * (k / 2) + 1 := by omega
    rw [hk_eq]
    exact hodd (k / 2)
  rw [hodd_sum, add_zero]
  symm
  refine Finset.sum_bij (fun i _ ↦ 2 * i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  · intro i₁ _ i₂ _ h12
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨k / 2, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _
    rfl

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, p i).coeff k = ∑ i ∈ s, (p i).coeff k := by
  simp

/-- Polynomial expansion of the first constituent integral
$I(f, r) = \sum_{i=0}^{\lfloor \deg f / 2 \rfloor} \pi a_{2i} \alpha_i r^{2i+1}$. -/
theorem oddPolarIntegral_eq_sum (f : ℝ[X]) (r : ℝ) :
    oddPolarIntegral f r =
      ∑ i ∈ Finset.range (f.natDegree / 2 + 1),
        Real.pi * f.coeff (2 * i) * evenCosSinSqCoeff i * r ^ (2 * i + 1) := by
  rw [oddPolarIntegral_def]
  have hexp :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), f.eval (r * Real.cos θ) * r * Real.sin θ ^ 2) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∑ k ∈ Finset.range (f.natDegree + 1),
            f.coeff k * r ^ (k + 1) * (Real.cos θ ^ k * Real.sin θ ^ 2) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow]
    ring
  rw [hexp, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul]
    rw [finset_sum_range_even_odd f.natDegree]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_cos_even_mul_sin_sq]
      ring
    · intro k
      rw [integral_cos_odd_mul_sin_sq, mul_zero]
  · intro k _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Polynomial expansion of the second constituent integral
$J(g, r) = \sum_{j=0}^{\lfloor \deg g / 2 \rfloor} \frac{2 b_{2j}}{2j + 1} r^{2j}$. -/
theorem evenPolarIntegral_eq_sum (g : ℝ[X]) (r : ℝ) :
    evenPolarIntegral g r =
      ∑ j ∈ Finset.range (g.natDegree / 2 + 1),
        (2 * g.coeff (2 * j) / (2 * j + 1)) * r ^ (2 * j) := by
  rw [evenPolarIntegral_def]
  have hexp :
      (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * g.eval (r * Real.cos θ)) =
        ∫ θ in (0 : ℝ)..Real.pi,
          ∑ k ∈ Finset.range (g.natDegree + 1),
            g.coeff k * r ^ k * (Real.cos θ ^ k * Real.sin θ) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow]
    ring
  rw [hexp, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul]
    rw [finset_sum_range_even_odd g.natDegree]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_cos_even_mul_sin_zero_pi]
      ring
    · intro k
      rw [integral_cos_odd_mul_sin_zero_pi, mul_zero]
  · intro k _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Disproof of the negative sign in `main.tex:254-257` for $J(g, r)$: taking $g(x) = 1$
($m = 0$, $b_0 = 1$) and $r = 1$ gives $J(1, 1) = 2 \neq -2$. -/
theorem erratum_evenPolarIntegral_sign_counterexample :
    evenPolarIntegral (1 : ℝ[X]) 1 = 2 ∧
      evenPolarIntegral (1 : ℝ[X]) 1 ≠
        ∑ j ∈ Finset.range ((1 : ℝ[X]).natDegree / 2 + 1),
          (-2 * (1 : ℝ[X]).coeff (2 * j) / (2 * j + 1)) * (1 : ℝ) ^ (2 * j) := by
  have heq : evenPolarIntegral (1 : ℝ[X]) 1 = 2 := by
    rw [evenPolarIntegral_eq_sum]
    simp
  refine ⟨heq, ?_⟩
  rw [heq]
  norm_num

/-- Disproof of the $\alpha_{2i}$ subscript in `main.tex:246` for $I(f, r)$: for $f(x) = x^2$
($n = 2$, $a_2 = 1$, $a_0 = 0$) and $r = 1$, $I(x^2, 1) = \pi \alpha_1 = \pi / 4 \neq \pi \alpha_2$
(since $\alpha_2 = 1/8$). -/
theorem erratum_oddPolarIntegral_index_counterexample :
    evenCosSinSqCoeff 1 = 1 / 4 ∧
      evenCosSinSqCoeff 2 = 1 / 8 ∧
      oddPolarIntegral (Polynomial.X ^ 2 : ℝ[X]) 1 = Real.pi * evenCosSinSqCoeff 1 ∧
      oddPolarIntegral (Polynomial.X ^ 2 : ℝ[X]) 1 ≠
        ∑ i ∈ Finset.range ((Polynomial.X ^ 2 : ℝ[X]).natDegree / 2 + 1),
          Real.pi * (Polynomial.X ^ 2 : ℝ[X]).coeff (2 * i) *
            evenCosSinSqCoeff (2 * i) * (1 : ℝ) ^ (2 * i + 1) := by
  have h1 : evenCosSinSqCoeff 1 = 1 / 4 := by
    rw [evenCosSinSqCoeff]
    have hcomm :
        (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ (2 * 1) * Real.sin θ ^ 2) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2 * Real.cos θ ^ 2 :=
      intervalIntegral.integral_congr fun θ _ ↦ by ring
    rw [hcomm, integral_sin_sq_mul_cos_sq]
    have hsin : Real.sin (4 * (2 * Real.pi)) = 0 := by
      have : 4 * (2 * Real.pi) = ((8 : ℕ) : ℝ) * Real.pi := by push_cast; ring
      rw [this, Real.sin_nat_mul_pi]
    simp [hsin]
    field_simp [Real.pi_ne_zero]
    ring
  have h2 : evenCosSinSqCoeff 2 = 1 / 8 := by
    rw [evenCosSinSqCoeff]
    have hc2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 = Real.pi := by
      rw [integral_cos_sq]
      simp
    have hc4 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 4 = 3 * Real.pi / 4 := by
      have h4 := integral_cos_pow (n := 2) (a := (0 : ℝ)) (b := 2 * Real.pi)
      simp only [Real.cos_zero, Real.cos_two_pi, Real.sin_zero, Real.sin_two_pi,
        mul_zero, sub_self, zero_div, zero_add] at h4
      rw [hc2] at h4
      norm_num at h4 ⊢
      linarith
    have hc6 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 6 = 5 * Real.pi / 8 := by
      have h6 := integral_cos_pow (n := 4) (a := (0 : ℝ)) (b := 2 * Real.pi)
      simp only [Real.cos_zero, Real.cos_two_pi, Real.sin_zero, Real.sin_two_pi,
        mul_zero, sub_self, zero_div, zero_add] at h6
      rw [hc4] at h6
      norm_num at h6 ⊢
      linarith
    have hsplit :
        (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ (2 * 2) * Real.sin θ ^ 2) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ ^ 4 - Real.cos θ ^ 6) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [Real.sin_sq]
      ring
    rw [hsplit, intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), hc4, hc6]
    field_simp [Real.pi_ne_zero]
    ring
  have hodd : oddPolarIntegral (Polynomial.X ^ 2 : ℝ[X]) 1 = Real.pi * evenCosSinSqCoeff 1 := by
    rw [oddPolarIntegral_eq_sum]
    have hdeg : (Polynomial.X ^ 2 : ℝ[X]).natDegree = 2 := Polynomial.natDegree_X_pow 2
    rw [hdeg]
    norm_num [Finset.sum_range_succ, Polynomial.coeff_X_pow]
  refine ⟨h1, h2, hodd, ?_⟩
  have hdeg : (Polynomial.X ^ 2 : ℝ[X]).natDegree = 2 := Polynomial.natDegree_X_pow 2
  rw [hodd, hdeg]
  norm_num [Finset.sum_range_succ, Polynomial.coeff_X_pow]
  rw [h1, h2]
  intro hcontra
  have hpi := Real.pi_pos
  nlinarith

/-- Polynomial $P_{f,g}(r)$ representing the first-order averaged function $F_0(r)$ on $r > 0$. -/
def averagedPoly (f g : ℝ[X]) : ℝ[X] :=
  Polynomial.C (1 / (2 * Real.pi)) *
    ((∑ i ∈ Finset.range (f.natDegree / 2 + 1),
        Polynomial.monomial (2 * i + 1) (Real.pi * f.coeff (2 * i) * evenCosSinSqCoeff i)) +
      Polynomial.C 2 *
        (∑ j ∈ Finset.range (g.natDegree / 2 + 1),
          Polynomial.monomial (2 * j) (2 * g.coeff (2 * j) / (2 * j + 1))))

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) (r : ℝ) :
    (∑ i ∈ s, p i).eval r = ∑ i ∈ s, (p i).eval r := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

/-- For every $r > 0$, $F_0(r)$ agrees with `(averagedPoly f g).eval r`. -/
theorem averagedFunc_eq_eval_averagedPoly {f g : ℝ[X]} {r : ℝ} (hr : 0 < r) :
    averagedFunc f g r = (averagedPoly f g).eval r := by
  rw [averagedFunc_eq_odd_add_even hr, oddPolarIntegral_eq_sum, evenPolarIntegral_eq_sum,
    averagedPoly]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, eval_finset_sum,
    Polynomial.eval_monomial]

/-- For every $r > 0$, `averagedFunc f g` is differentiable at $r$ with derivative
`(averagedPoly f g).derivative.eval r`. -/
theorem hasDerivAt_averagedFunc {f g : ℝ[X]} {r : ℝ} (hr : 0 < r) :
    HasDerivAt (averagedFunc f g) ((averagedPoly f g).derivative.eval r) r := by
  refine ((averagedPoly f g).hasDerivAt r).congr_of_eventuallyEq ?_
  filter_upwards [Filter.eventuallyEq_of_mem (Ioi_mem_nhds hr)
    fun x hx ↦ averagedFunc_eq_eval_averagedPoly hx] with x hx
  exact hx

/-! ### 3. Descartes' Rule of Signs and Converse Realization -/

/-- Descartes' rule of signs: the number of positive real roots of $p \in \mathbb{R}[X]$ (counted
with multiplicity) is bounded above by `p.signVariations`. -/
theorem descartes_pos_roots_le_signVariations (p : ℝ[X]) :
    p.roots.countP (0 < ·) ≤ p.signVariations :=
  p.roots_countP_pos_le_signVariations

/-- Any nonzero polynomial $p \in \mathbb{R}[X]$ has at most `p.support.card - 1` sign variations
in its coefficient sequence. -/
theorem signVariations_le_card_support_sub_one {p : ℝ[X]} (hp : p ≠ 0) :
    p.signVariations ≤ p.support.card - 1 := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases hpe : p.eraseLead = 0
    · have hmon : p = Polynomial.monomial p.natDegree p.leadingCoeff := by
        have hsub := Polynomial.self_sub_monomial_natDegree_leadingCoeff p
        rw [hpe] at hsub
        exact sub_eq_zero.mp hsub
      rw [hmon, Polynomial.signVariations_monomial]
      exact Nat.zero_le _
    · have hdeg_ne : p.natDegree ≠ 0 := by
        intro hd0
        apply hpe
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.eraseLead_C]
      have hdeg_lt : p.eraseLead.natDegree < n := by
        have hle := Polynomial.eraseLead_natDegree_le p
        omega
      have hih : p.eraseLead.signVariations ≤ p.eraseLead.support.card - 1 :=
        ih p.eraseLead.natDegree hdeg_lt hpe rfl
      have hsupp : p.support = insert p.natDegree p.eraseLead.support := by
        ext k
        simp only [Polynomial.mem_support_iff, Finset.mem_insert]
        by_cases hk : k = p.natDegree
        · subst hk
          simp [Polynomial.leadingCoeff_ne_zero.mpr hp]
        · simp [hk, Polynomial.eraseLead_coeff_of_ne k hk]
      have hnotmem : p.natDegree ∉ p.eraseLead.support := by
        simp [Polynomial.mem_support_iff, Polynomial.eraseLead_coeff]
      have hcard_pos : 1 ≤ p.eraseLead.support.card :=
        Finset.one_le_card.mpr (Polynomial.support_nonempty.mpr hpe)
      have hcard : p.support.card = p.eraseLead.support.card + 1 := by
        rw [hsupp, Finset.card_insert_of_notMem hnotmem]
      have hstep := Polynomial.signVariations_le_eraseLead_succ p
      omega

/-- The averaged polynomial `averagedPoly f g` has at most $\lfloor \deg f / 2 \rfloor +
\lfloor \deg g / 2 \rfloor + 1$ positive real roots counted with multiplicity. -/
theorem card_pos_roots_averagedPoly_le (f g : ℝ[X]) :
    (averagedPoly f g).roots.countP (0 < ·) ≤ f.natDegree / 2 + g.natDegree / 2 + 1 := by
  by_cases hp : averagedPoly f g = 0
  · simp [hp]
  · have h1 := descartes_pos_roots_le_signVariations (averagedPoly f g)
    have h2 := signVariations_le_card_support_sub_one hp
    have hsupp :
        (averagedPoly f g).support ⊆
          (Finset.range (f.natDegree / 2 + 1)).image (fun i ↦ 2 * i + 1) ∪
            (Finset.range (g.natDegree / 2 + 1)).image (fun j ↦ 2 * j) := by
      intro k hk
      rw [Polynomial.mem_support_iff, averagedPoly] at hk
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, coeff_finset_sum,
        Polynomial.coeff_monomial, Finsupp.single_apply] at hk
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
      by_contra hnot
      push Not at hnot
      apply hk
      have hs1 :
          (∑ i ∈ Finset.range (f.natDegree / 2 + 1),
              if 2 * i + 1 = k then Real.pi * f.coeff (2 * i) * evenCosSinSqCoeff i else 0) =
            0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        exact ite_eq_right_iff.mpr fun heq ↦ absurd heq (hnot.1 i (Finset.mem_range.mp hi))
      have hs2 :
          (∑ j ∈ Finset.range (g.natDegree / 2 + 1),
              if 2 * j = k then 2 * g.coeff (2 * j) / (2 * j + 1) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        exact ite_eq_right_iff.mpr fun heq ↦ absurd heq (hnot.2 j (Finset.mem_range.mp hj))
      rw [hs1, hs2, mul_zero, add_zero, mul_zero]
    have hcard :
        (averagedPoly f g).support.card ≤ (f.natDegree / 2 + 1) + (g.natDegree / 2 + 1) := by
      calc
        (averagedPoly f g).support.card
            ≤ ((Finset.range (f.natDegree / 2 + 1)).image (fun i ↦ 2 * i + 1) ∪
                (Finset.range (g.natDegree / 2 + 1)).image (fun j ↦ 2 * j)).card :=
              Finset.card_le_card hsupp
        _ ≤ ((Finset.range (f.natDegree / 2 + 1)).image (fun i ↦ 2 * i + 1)).card +
              ((Finset.range (g.natDegree / 2 + 1)).image (fun j ↦ 2 * j)).card :=
              Finset.card_union_le _ _
        _ ≤ (Finset.range (f.natDegree / 2 + 1)).card +
              (Finset.range (g.natDegree / 2 + 1)).card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = (f.natDegree / 2 + 1) + (g.natDegree / 2 + 1) := by simp
    omega

private def sparseGapProd {r : ℕ} (e : Fin r → ℕ) (S : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k,
    if hj : j + 1 < r then
      S ^ ((2 * j + 1) * (e ⟨j + 1, hj⟩ - e ⟨j, Nat.lt_of_succ_lt hj⟩))
    else 1

private lemma sparseGapProd_pos {r : ℕ} (e : Fin r → ℕ) {S : ℝ} (hS : 0 < S) (k : ℕ) :
    0 < sparseGapProd e S k := by
  unfold sparseGapProd
  refine Finset.prod_pos fun j _ ↦ ?_
  split_ifs
  · exact pow_pos hS _
  · exact zero_lt_one

private lemma sparseGapProd_succ {r : ℕ} (e : Fin r → ℕ) (S : ℝ) {j : ℕ} (hj : j + 1 < r) :
    sparseGapProd e S (j + 1) =
      sparseGapProd e S j *
        S ^ ((2 * j + 1) * (e ⟨j + 1, hj⟩ - e ⟨j, Nat.lt_of_succ_lt hj⟩)) := by
  unfold sparseGapProd
  rw [Finset.prod_range_succ]
  simp only [hj, ↓reduceDIte]

private lemma sparseTerm_step_right {r : ℕ} {e : Fin r → ℕ} (he : StrictMono e) {S : ℝ}
    (hS : 1 ≤ S) (m : Fin r) {j : ℕ} (hj : j + 1 < r) (hjm : j < m.1) :
    (sparseGapProd e S j)⁻¹ * (S ^ (2 * m.1)) ^ (e ⟨j, Nat.lt_of_succ_lt hj⟩) ≤
      (sparseGapProd e S (j + 1))⁻¹ * (S ^ (2 * m.1)) ^ (e ⟨j + 1, hj⟩) / S := by
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS
  have hgp_pos : 0 < sparseGapProd e S j := sparseGapProd_pos e hS_pos j
  have hd_pos : 1 ≤ e ⟨j + 1, hj⟩ - e ⟨j, Nat.lt_of_succ_lt hj⟩ := by
    have hlt : e ⟨j, Nat.lt_of_succ_lt hj⟩ < e ⟨j + 1, hj⟩ :=
      he (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
    omega
  rw [sparseGapProd_succ e S hj]
  generalize hd_def : e ⟨j + 1, hj⟩ - e ⟨j, Nat.lt_of_succ_lt hj⟩ = d at hd_pos ⊢
  have he_eq : e ⟨j + 1, hj⟩ = e ⟨j, Nat.lt_of_succ_lt hj⟩ + d := by omega
  have hexp_ge : 1 ≤ (2 * m.1 - (2 * j + 1)) * d :=
    Nat.mul_pos (by omega) hd_pos
  have hpow_ge : S ≤ S ^ ((2 * m.1 - (2 * j + 1)) * d) := by
    conv_lhs => rw [← pow_one S]
    exact pow_le_pow_right₀ hS hexp_ge
  rw [mul_inv, he_eq, pow_add, ← pow_mul, ← pow_mul]
  have hsplit :
      2 * m.1 * d = (2 * j + 1) * d + (2 * m.1 - (2 * j + 1)) * d := by
    have h1 : 2 * j + 1 ≤ 2 * m.1 := by omega
    zify [h1]
    ring
  rw [hsplit, pow_add]
  have hcancel :
      (sparseGapProd e S j)⁻¹ * (S ^ ((2 * j + 1) * d))⁻¹ *
          (S ^ (2 * m.1 * e ⟨j, Nat.lt_of_succ_lt hj⟩) *
            (S ^ ((2 * j + 1) * d) * S ^ ((2 * m.1 - (2 * j + 1)) * d))) =
        (sparseGapProd e S j)⁻¹ * S ^ (2 * m.1 * e ⟨j, Nat.lt_of_succ_lt hj⟩) *
          S ^ ((2 * m.1 - (2 * j + 1)) * d) := by
    field_simp [hgp_pos.ne', (pow_pos hS_pos _).ne']
  rw [hcancel, le_div_iff₀ hS_pos]
  calc
    (sparseGapProd e S j)⁻¹ * S ^ (2 * m.1 * e ⟨j, Nat.lt_of_succ_lt hj⟩) * S
        ≤ (sparseGapProd e S j)⁻¹ * S ^ (2 * m.1 * e ⟨j, Nat.lt_of_succ_lt hj⟩) *
            S ^ ((2 * m.1 - (2 * j + 1)) * d) := by
          gcongr

private lemma sparseTerm_step_left {r : ℕ} {e : Fin r → ℕ} (he : StrictMono e) {S : ℝ}
    (hS : 1 ≤ S) (m : Fin r) {j : ℕ} (hj : j + 1 < r) (hmj : m.1 ≤ j) :
    (sparseGapProd e S (j + 1))⁻¹ * (S ^ (2 * m.1)) ^ (e ⟨j + 1, hj⟩) ≤
      (sparseGapProd e S j)⁻¹ * (S ^ (2 * m.1)) ^ (e ⟨j, Nat.lt_of_succ_lt hj⟩) / S := by
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS
  have hgp_pos : 0 < sparseGapProd e S j := sparseGapProd_pos e hS_pos j
  have hd_pos : 1 ≤ e ⟨j + 1, hj⟩ - e ⟨j, Nat.lt_of_succ_lt hj⟩ := by
    have hlt : e ⟨j, Nat.lt_of_succ_lt hj⟩ < e ⟨j + 1, hj⟩ :=
      he (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
    omega
  rw [sparseGapProd_succ e S hj]
  generalize hd_def : e ⟨j + 1, hj⟩ - e ⟨j, Nat.lt_of_succ_lt hj⟩ = d at hd_pos ⊢
  have he_eq : e ⟨j + 1, hj⟩ = e ⟨j, Nat.lt_of_succ_lt hj⟩ + d := by omega
  have hexp_ge : 1 ≤ ((2 * j + 1) - 2 * m.1) * d :=
    Nat.mul_pos (by omega) hd_pos
  have hpow_ge : S ≤ S ^ (((2 * j + 1) - 2 * m.1) * d) := by
    conv_lhs => rw [← pow_one S]
    exact pow_le_pow_right₀ hS hexp_ge
  rw [mul_inv, he_eq, pow_add, ← pow_mul, ← pow_mul]
  have hsplit :
      (2 * j + 1) * d = 2 * m.1 * d + ((2 * j + 1) - 2 * m.1) * d := by
    have h1 : 2 * m.1 ≤ 2 * j + 1 := by omega
    zify [h1]
    ring
  rw [hsplit, pow_add]
  have hcancel :
      (sparseGapProd e S j)⁻¹ *
          (S ^ (2 * m.1 * d) * S ^ (((2 * j + 1) - 2 * m.1) * d))⁻¹ *
          (S ^ (2 * m.1 * e ⟨j, Nat.lt_of_succ_lt hj⟩) * S ^ (2 * m.1 * d)) =
        (sparseGapProd e S j)⁻¹ * S ^ (2 * m.1 * e ⟨j, Nat.lt_of_succ_lt hj⟩) /
          S ^ (((2 * j + 1) - 2 * m.1) * d) := by
    field_simp [hgp_pos.ne', (pow_pos hS_pos _).ne']
  rw [hcancel]
  exact div_le_div_of_nonneg_left
    (mul_nonneg (inv_nonneg.mpr hgp_pos.le) (pow_nonneg hS_pos.le _)) hS_pos hpow_ge

private lemma sparseTerm_le_div_S {r : ℕ} {e : Fin r → ℕ} (he : StrictMono e) {S : ℝ}
    (hS : 1 ≤ S) (k m : Fin r) (hkm : k ≠ m) :
    (sparseGapProd e S k.1)⁻¹ * (S ^ (2 * m.1)) ^ (e k) ≤
      ((sparseGapProd e S m.1)⁻¹ * (S ^ (2 * m.1)) ^ (e m)) / S := by
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS
  have hne : k.1 ≠ m.1 := Fin.val_ne_of_ne hkm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hind :
        ∀ (j : ℕ) (hj : j ≤ m.1),
          (sparseGapProd e S j)⁻¹ * (S ^ (2 * m.1)) ^ (e ⟨j, lt_of_le_of_lt hj m.2⟩) ≤
            (sparseGapProd e S m.1)⁻¹ * (S ^ (2 * m.1)) ^ (e m) := by
      intro j hj
      induction hdiff : m.1 - j generalizing j with
      | zero =>
        have hjm : j = m.1 := by omega
        subst hjm
        exact le_rfl
      | succ d ih =>
        have hj1 : j + 1 ≤ m.1 := by omega
        have hstep :=
          sparseTerm_step_right he hS m (lt_of_le_of_lt hj1 m.2) (by omega)
        have hrest := ih (j + 1) hj1 (by omega)
        have hnonneg :
            0 ≤ (sparseGapProd e S (j + 1))⁻¹ *
              (S ^ (2 * m.1)) ^ (e ⟨j + 1, lt_of_le_of_lt hj1 m.2⟩) :=
          mul_nonneg (inv_nonneg.mpr (sparseGapProd_pos e hS_pos _).le)
            (pow_nonneg (pow_nonneg hS_pos.le _) _)
        calc
          (sparseGapProd e S j)⁻¹ * (S ^ (2 * m.1)) ^ (e ⟨j, lt_of_le_of_lt hj m.2⟩)
              ≤ (sparseGapProd e S (j + 1))⁻¹ *
                  (S ^ (2 * m.1)) ^ (e ⟨j + 1, lt_of_le_of_lt hj1 m.2⟩) / S := hstep
          _ ≤ (sparseGapProd e S (j + 1))⁻¹ *
                (S ^ (2 * m.1)) ^ (e ⟨j + 1, lt_of_le_of_lt hj1 m.2⟩) :=
              div_le_self hnonneg hS
          _ ≤ (sparseGapProd e S m.1)⁻¹ * (S ^ (2 * m.1)) ^ (e m) := hrest
    calc
      (sparseGapProd e S k.1)⁻¹ * (S ^ (2 * m.1)) ^ (e k)
          ≤ (sparseGapProd e S (k.1 + 1))⁻¹ *
              (S ^ (2 * m.1)) ^ (e ⟨k.1 + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hlt) m.2⟩) / S :=
            sparseTerm_step_right he hS m (lt_of_le_of_lt (Nat.succ_le_of_lt hlt) m.2) hlt
      _ ≤ ((sparseGapProd e S m.1)⁻¹ * (S ^ (2 * m.1)) ^ (e m)) / S :=
            div_le_div_of_nonneg_right (hind (k.1 + 1) (Nat.succ_le_of_lt hlt)) hS_pos.le
  · have hind :
        ∀ (j : ℕ) (hjm : m.1 ≤ j) (hjr : j < r),
          (sparseGapProd e S j)⁻¹ * (S ^ (2 * m.1)) ^ (e ⟨j, hjr⟩) ≤
            (sparseGapProd e S m.1)⁻¹ * (S ^ (2 * m.1)) ^ (e m) := by
      intro j hjm hjr
      induction hdiff : j - m.1 generalizing j with
      | zero =>
        have hjm' : j = m.1 := by omega
        subst hjm'
        exact le_rfl
      | succ d ih =>
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        have hstep := sparseTerm_step_left he hS m hjr (by omega)
        have hrest := ih j' (by omega) (Nat.lt_of_succ_lt hjr) (by omega)
        have hnonneg :
            0 ≤ (sparseGapProd e S j')⁻¹ *
              (S ^ (2 * m.1)) ^ (e ⟨j', Nat.lt_of_succ_lt hjr⟩) :=
          mul_nonneg (inv_nonneg.mpr (sparseGapProd_pos e hS_pos _).le)
            (pow_nonneg (pow_nonneg hS_pos.le _) _)
        calc
          (sparseGapProd e S (j' + 1))⁻¹ * (S ^ (2 * m.1)) ^ (e ⟨j' + 1, hjr⟩)
              ≤ (sparseGapProd e S j')⁻¹ *
                  (S ^ (2 * m.1)) ^ (e ⟨j', Nat.lt_of_succ_lt hjr⟩) / S := hstep
          _ ≤ (sparseGapProd e S j')⁻¹ *
                (S ^ (2 * m.1)) ^ (e ⟨j', Nat.lt_of_succ_lt hjr⟩) :=
              div_le_self hnonneg hS
          _ ≤ (sparseGapProd e S m.1)⁻¹ * (S ^ (2 * m.1)) ^ (e m) := hrest
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k.1 ≠ 0)
    have hk1 : k' + 1 < r := by omega
    have hk_eq : k = ⟨k' + 1, hk1⟩ := Fin.ext (by omega)
    calc
      (sparseGapProd e S k.1)⁻¹ * (S ^ (2 * m.1)) ^ (e k)
          = (sparseGapProd e S (k' + 1))⁻¹ * (S ^ (2 * m.1)) ^ (e ⟨k' + 1, hk1⟩) := by
            rw [hk_eq]
      _ ≤ (sparseGapProd e S k')⁻¹ *
            (S ^ (2 * m.1)) ^ (e ⟨k', Nat.lt_of_succ_lt hk1⟩) / S :=
            sparseTerm_step_left he hS m hk1 (by omega)
      _ ≤ ((sparseGapProd e S m.1)⁻¹ * (S ^ (2 * m.1)) ^ (e m)) / S :=
            div_le_div_of_nonneg_right
              (hind k' (by omega) (Nat.lt_of_succ_lt hk1)) hS_pos.le

private lemma roots_countP_pos_ge_of_strictMono_roots {p : ℝ[X]} {m : ℕ}
    (ρ : Fin m → ℝ) (hρ_mono : StrictMono ρ) (hρ_pos : ∀ s, 0 < ρ s)
    (hρ_root : ∀ s, p.eval (ρ s) = 0) :
    ∑ s : Fin m, p.rootMultiplicity (ρ s) ≤ p.roots.countP (0 < ·) := by
  have hcount_sum :
      (∑ s : Fin m, Multiset.replicate (p.rootMultiplicity (ρ s)) (ρ s)).countP (0 < ·) =
        ∑ s : Fin m, p.rootMultiplicity (ρ s) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Multiset.countP_add,
        ih (fun i ↦ ρ i.castSucc) (fun _ _ h ↦ hρ_mono (Fin.castSucc_lt_castSucc_iff.mpr h))
          (fun i ↦ hρ_pos i.castSucc) (fun i ↦ hρ_root i.castSucc)]
      congr 1
      rw [Multiset.countP_eq_card_filter,
        Multiset.filter_eq_self.mpr fun y hy ↦ by
          rw [Multiset.mem_replicate] at hy
          rw [hy.2]
          exact hρ_pos _,
        Multiset.card_replicate]
  have hle :
      (∑ s : Fin m, Multiset.replicate (p.rootMultiplicity (ρ s)) (ρ s)) ≤ p.roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Polynomial.count_roots, Multiset.count_sum']
    by_cases ha : ∃ s : Fin m, ρ s = a
    · obtain ⟨s₀, rfl⟩ := ha
      rw [Finset.sum_eq_single s₀]
      · simp
      · intro s _ hs
        have hne : ρ s ≠ ρ s₀ := hρ_mono.injective.ne hs
        simp [Multiset.count_replicate, hne]
      · intro hs
        exact absurd (Finset.mem_univ s₀) hs
    · push Not at ha
      have hsum0 :
          (∑ s : Fin m, Multiset.count a (Multiset.replicate (p.rootMultiplicity (ρ s)) (ρ s))) =
            0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        simp [Multiset.count_replicate, ha s]
      rw [hsum0]
      exact Nat.zero_le _
  have hcount_le :
      (∑ s : Fin m, Multiset.replicate (p.rootMultiplicity (ρ s)) (ρ s)).countP (0 < ·) ≤
        p.roots.countP (0 < ·) := by
    simp only [Multiset.countP_eq_card_filter]
    exact Multiset.card_le_card (Multiset.filter_le_filter _ hle)
  rw [← hcount_sum]
  exact hcount_le

/-- Converse part of Descartes' rule of signs (`\label{theodescartes}`): for any strictly
increasing tuple of $r \ge 1$ exponents $e_0 < e_1 < \dots < e_{r-1}$, there exist nonzero
coefficients $c_0, \dots, c_{r-1} \in \mathbb{R}$ such that $\sum_{k=0}^{r-1} c_k x^{e_k}$ has
exact count $r - 1$ of positive real roots, all simple. -/
theorem exists_sparse_poly_exact_pos_roots {r : ℕ} (hr : 1 ≤ r) (e : Fin r → ℕ)
    (he : StrictMono e) :
    ∃ c : Fin r → ℝ,
      (∀ k, c k ≠ 0) ∧
        ∃ ρ : Fin (r - 1) → ℝ,
          StrictMono ρ ∧
            (∀ s, 0 < ρ s) ∧
            (∀ s, (∑ k : Fin r, Polynomial.monomial (e k) (c k)).eval (ρ s) = 0) ∧
            (∀ s, (∑ k : Fin r, Polynomial.monomial (e k) (c k)).derivative.eval (ρ s) ≠ 0) ∧
            (∑ k : Fin r, Polynomial.monomial (e k) (c k)).roots.countP (0 < ·) = r - 1 := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · refine ⟨fun _ ↦ 1, fun _ ↦ one_ne_zero, Fin.elim0, fun s ↦ Fin.elim0 s,
      fun s ↦ Fin.elim0 s, fun s ↦ Fin.elim0 s, fun s ↦ Fin.elim0 s, ?_⟩
    simp only [Nat.sub_self, Fin.sum_univ_one,
      Polynomial.roots_monomial (one_ne_zero : (1 : ℝ) ≠ 0), Multiset.countP_nsmul,
      mul_eq_zero]
    right
    simp [Multiset.countP_eq_card_filter]
  · set S : ℝ := 2 * (r : ℝ) + 2
    have hS_pos : 0 < S := by positivity
    have hS_ge1 : 1 ≤ S := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      linarith
    have hS_gt1 : 1 < S := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      linarith
    let c : Fin r → ℝ := fun k ↦ (-1 : ℝ) ^ (r - 1 - k.1) * (sparseGapProd e S k.1)⁻¹
    let P : ℝ[X] := ∑ k : Fin r, Polynomial.monomial (e k) (c k)
    have hc_ne : ∀ k, c k ≠ 0 := by
      intro k
      exact mul_ne_zero (pow_ne_zero _ (by norm_num))
        (inv_ne_zero (sparseGapProd_pos e hS_pos k.1).ne')
    have hP_ne : P ≠ 0 := by
      intro h0
      have hk0 : Fin r := ⟨0, hr⟩
      have hcoeff := congrArg (fun q : ℝ[X] ↦ q.coeff (e hk0)) h0
      simp only [P, coeff_finset_sum, Polynomial.coeff_monomial, Finsupp.single_apply,
        Polynomial.coeff_zero] at hcoeff
      rw [Finset.sum_eq_single hk0] at hcoeff
      · simp [hc_ne hk0] at hcoeff
      · intro k _ hne
        exact ite_eq_right_iff.mpr fun heq ↦ absurd (he.injective heq) hne
      · intro hmem
        exact absurd (Finset.mem_univ hk0) hmem
    have hP_card : P.roots.countP (0 < ·) ≤ r - 1 := by
      have h1 := descartes_pos_roots_le_signVariations P
      have h2 := signVariations_le_card_support_sub_one hP_ne
      have hsupp : P.support ⊆ Finset.univ.image e := by
        intro d hd
        rw [Polynomial.mem_support_iff] at hd
        simp only [P, coeff_finset_sum, Polynomial.coeff_monomial] at hd
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        by_contra hnot
        push Not at hnot
        apply hd
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [hnot k]
      have hscard : P.support.card ≤ r := by
        calc
          P.support.card ≤ (Finset.univ.image e).card := Finset.card_le_card hsupp
          _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
          _ = r := by simp
      omega
    let x : Fin r → ℝ := fun m ↦ S ^ (2 * m.1)
    have hx_mono : StrictMono x := by
      intro m₁ m₂ hlt
      exact pow_lt_pow_right₀ hS_gt1 (by omega)
    have hx_pos : ∀ m, 0 < x m := fun m ↦ pow_pos hS_pos _
    have hsign_at : ∀ m : Fin r, 0 < (-1 : ℝ) ^ (r - 1 - m.1) * P.eval (x m) := by
      intro m
      set T : Fin r → ℝ := fun k ↦ (sparseGapProd e S k.1)⁻¹ * (x m) ^ (e k)
      have hTm_pos : 0 < T m :=
        mul_pos (inv_pos.mpr (sparseGapProd_pos e hS_pos m.1)) (pow_pos (hx_pos m) _)
      have heval :
          P.eval (x m) =
            c m * (x m) ^ (e m) + ∑ k ∈ Finset.univ.erase m, c k * (x m) ^ (e k) := by
        simp only [P, ← Polynomial.coe_evalRingHom, map_sum]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
        simp [Polynomial.eval_monomial]
      have hsplit_sum :
          (-1 : ℝ) ^ (r - 1 - m.1) * P.eval (x m) =
            T m +
              ∑ k ∈ Finset.univ.erase m,
                (-1 : ℝ) ^ ((r - 1 - m.1) + (r - 1 - k.1)) * T k := by
        rw [heval, mul_add, Finset.mul_sum]
        congr 1
        · dsimp [c, T]
          have hsq : (-1 : ℝ) ^ (r - 1 - m.1) * (-1 : ℝ) ^ (r - 1 - m.1) = 1 := by
            rw [← pow_add]
            exact Even.neg_one_pow ⟨r - 1 - m.1, by omega⟩
          calc
            (-1 : ℝ) ^ (r - 1 - m.1) *
                ((-1 : ℝ) ^ (r - 1 - m.1) * (sparseGapProd e S m.1)⁻¹ * (x m) ^ (e m))
                = ((-1 : ℝ) ^ (r - 1 - m.1) * (-1 : ℝ) ^ (r - 1 - m.1)) *
                    ((sparseGapProd e S m.1)⁻¹ * (x m) ^ (e m)) := by ring
            _ = (sparseGapProd e S m.1)⁻¹ * (x m) ^ (e m) := by rw [hsq, one_mul]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp [c, T]
          rw [pow_add]
          ring
      have htail :
          |∑ k ∈ Finset.univ.erase m, (-1 : ℝ) ^ ((r - 1 - m.1) + (r - 1 - k.1)) * T k| ≤
            T m / 2 := by
        calc
          |∑ k ∈ Finset.univ.erase m, (-1 : ℝ) ^ ((r - 1 - m.1) + (r - 1 - k.1)) * T k|
              ≤ ∑ k ∈ Finset.univ.erase m,
                  |(-1 : ℝ) ^ ((r - 1 - m.1) + (r - 1 - k.1)) * T k| :=
                Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k ∈ Finset.univ.erase m, T k := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                  abs_of_pos (mul_pos (inv_pos.mpr (sparseGapProd_pos e hS_pos k.1))
                    (pow_pos (hx_pos m) _))]
          _ ≤ ∑ _k ∈ Finset.univ.erase m, (T m / S) := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                exact sparseTerm_le_div_S he hS_ge1 k m (Finset.ne_of_mem_erase hk)
          _ ≤ (r : ℝ) * (T m / S) := by
                rw [Finset.sum_const, nsmul_eq_mul]
                have hcard_le : ((Finset.univ.erase m).card : ℝ) ≤ (r : ℝ) := by
                  have : (Finset.univ.erase m).card ≤ r := by
                    calc
                      (Finset.univ.erase m).card ≤ (Finset.univ : Finset (Fin r)).card :=
                        Finset.card_erase_le
                      _ = r := by simp
                  exact_mod_cast this
                exact mul_le_mul_of_nonneg_right hcard_le (div_nonneg hTm_pos.le hS_pos.le)
          _ ≤ T m / 2 := by
                rw [mul_div_assoc', div_le_div_iff₀ hS_pos (by norm_num)]
                have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
                dsimp [S]
                nlinarith
      rw [hsplit_sum]
      have habs := neg_abs_le
        (∑ k ∈ Finset.univ.erase m, (-1 : ℝ) ^ ((r - 1 - m.1) + (r - 1 - k.1)) * T k)
      linarith
    have hex_root :
        ∀ s : Fin (r - 1),
          ∃ z ∈ Set.Ioo (x ⟨s.1, by omega⟩) (x ⟨s.1 + 1, by omega⟩), P.eval z = 0 := by
      intro s
      let m₀ : Fin r := ⟨s.1, by omega⟩
      let m₁ : Fin r := ⟨s.1 + 1, by omega⟩
      have hlt_x : x m₀ < x m₁ := hx_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self s.1))
      have hs0 := hsign_at m₀
      have hs1 := hsign_at m₁
      have hexp : r - 1 - m₀.1 = (r - 1 - m₁.1) + 1 := by
        dsimp [m₀, m₁]
        omega
      rw [hexp, pow_succ] at hs0
      rcases lt_trichotomy (P.eval (x m₁)) 0 with hneg1 | hzero1 | hpos1
      · have hneg_pow : (-1 : ℝ) ^ (r - 1 - m₁.1) < 0 := by nlinarith
        have hpos0 : 0 < P.eval (x m₀) := by nlinarith
        obtain ⟨z, hz_icc, hz_eq⟩ :=
          intermediate_value_Icc' hlt_x.le P.continuousOn ⟨hneg1.le, hpos0.le⟩
        refine ⟨z, ⟨?_, ?_⟩, hz_eq⟩
        · refine lt_of_le_of_ne hz_icc.1 ?_
          intro hzeq
          rw [← hzeq] at hz_eq
          linarith
        · refine lt_of_le_of_ne hz_icc.2 ?_
          intro hzeq
          rw [hzeq] at hz_eq
          linarith
      · exfalso
        rw [hzero1, mul_zero] at hs1
        exact lt_irrefl 0 hs1
      · have hpos_pow : 0 < (-1 : ℝ) ^ (r - 1 - m₁.1) := by nlinarith
        have hneg0 : P.eval (x m₀) < 0 := by nlinarith
        obtain ⟨z, hz_icc, hz_eq⟩ :=
          intermediate_value_Icc hlt_x.le P.continuousOn ⟨hneg0.le, hpos1.le⟩
        refine ⟨z, ⟨?_, ?_⟩, hz_eq⟩
        · refine lt_of_le_of_ne hz_icc.1 ?_
          intro hzeq
          rw [← hzeq] at hz_eq
          linarith
        · refine lt_of_le_of_ne hz_icc.2 ?_
          intro hzeq
          rw [hzeq] at hz_eq
          linarith
    choose ρ hρ_mem hρ_eq using hex_root
    have hρ_mono : StrictMono ρ := by
      intro s₁ s₂ hlt
      calc
        ρ s₁ < x ⟨s₁.1 + 1, by omega⟩ := (hρ_mem s₁).2
        _ ≤ x ⟨s₂.1, by omega⟩ := hx_mono.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hlt))
        _ < ρ s₂ := (hρ_mem s₂).1
    have hρ_pos : ∀ s, 0 < ρ s := fun s ↦ lt_trans (hx_pos _) (hρ_mem s).1
    have hmult_ge : ∀ s, 1 ≤ P.rootMultiplicity (ρ s) := fun s ↦
      (Polynomial.rootMultiplicity_pos hP_ne).mpr (hρ_eq s)
    have hsum_le :
        (∑ s : Fin (r - 1), P.rootMultiplicity (ρ s)) ≤ r - 1 :=
      le_trans (roots_countP_pos_ge_of_strictMono_roots ρ hρ_mono hρ_pos hρ_eq) hP_card
    have hmult_eq : ∀ s : Fin (r - 1), P.rootMultiplicity (ρ s) = 1 := by
      intro s
      by_contra hne1
      have hge2 : 2 ≤ P.rootMultiplicity (ρ s) := by
        have := hmult_ge s
        omega
      have hsum_ge :
          r ≤ ∑ t : Fin (r - 1), P.rootMultiplicity (ρ t) := by
        have hsub :
            P.rootMultiplicity (ρ s) + (∑ t ∈ Finset.univ.erase s, 1) ≤
              ∑ t : Fin (r - 1), P.rootMultiplicity (ρ t) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
          exact Nat.add_le_add_left (Finset.sum_le_sum fun t _ ↦ hmult_ge t) _
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsub
        omega
      omega
    have hcount_eq : P.roots.countP (0 < ·) = r - 1 := by
      have hge :
          r - 1 ≤ ∑ s : Fin (r - 1), P.rootMultiplicity (ρ s) := by
        simp [hmult_eq]
      exact le_antisymm hP_card
        (le_trans hge (roots_countP_pos_ge_of_strictMono_roots ρ hρ_mono hρ_pos hρ_eq))
    have hderiv_ne : ∀ s : Fin (r - 1), P.derivative.eval (ρ s) ≠ 0 := by
      intro s hderiv0
      have hgt1 : 1 < P.rootMultiplicity (ρ s) :=
        (Polynomial.one_lt_rootMultiplicity_iff_isRoot hP_ne).mpr ⟨hρ_eq s, hderiv0⟩
      have h1 := hmult_eq s
      omega
    exact ⟨c, hc_ne, ρ, hρ_mono, hρ_pos, hρ_eq, hderiv_ne, hcount_eq⟩

private lemma natDegree_eq_of_coeff_top {p : ℝ[X]} {n : ℕ} (htop : p.coeff n ≠ 0)
    (habove : ∀ d : ℕ, n < d → p.coeff d = 0) :
    p.natDegree = n := by
  refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero htop)
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  exact habove

/-- Sharpness of the upper bound: for every $n \ge 1$ and $m \ge 1$, there exist polynomials
$f, g \in \mathbb{R}[X]$ with $\deg f = n$ and $\deg g = m$ such that $F_0(r)$ has
$N = \lfloor n/2 \rfloor + \lfloor m/2 \rfloor + 1$ simple positive roots. -/
theorem exists_polys_exact_simple_pos_roots_averagedFunc {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ f g : ℝ[X],
      f.natDegree = n ∧
        g.natDegree = m ∧
        ∃ (N : ℕ) (r : Fin N → ℝ),
          N = n / 2 + m / 2 + 1 ∧
            StrictMono r ∧
            (∀ k, 0 < r k) ∧
            (∀ k, averagedFunc f g (r k) = 0) ∧
            (∀ k, HasDerivAt (averagedFunc f g) ((averagedPoly f g).derivative.eval (r k)) (r k)) ∧
            (∀ k, (averagedPoly f g).derivative.eval (r k) ≠ 0) ∧
            (averagedPoly f g).roots.countP (0 < ·) = N := by
  set S_odd : Finset ℕ := (Finset.range (n / 2 + 1)).image (fun i ↦ 2 * i + 1)
  set S_even : Finset ℕ := (Finset.range (m / 2 + 1)).image (fun j ↦ 2 * j)
  set S_exp : Finset ℕ := S_odd ∪ S_even
  have hdisj : Disjoint S_odd S_even := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    simp only [S_odd, S_even, Finset.mem_image] at hd1 hd2
    obtain ⟨i, _, rfl⟩ := hd1
    obtain ⟨j, _, heq⟩ := hd2
    omega
  have hcard_odd : S_odd.card = n / 2 + 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]
  have hcard_even : S_even.card = m / 2 + 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]
  set r_cnt : ℕ := n / 2 + m / 2 + 2
  have hcard_exp : S_exp.card = r_cnt := by
    rw [Finset.card_union_of_disjoint hdisj, hcard_odd, hcard_even]
    dsimp [r_cnt]
    omega
  let iso : Fin r_cnt ≃o S_exp := S_exp.orderIsoOfFin hcard_exp
  let e : Fin r_cnt → ℕ := fun k ↦ (iso k).1
  have he_mono : StrictMono e := (Subtype.strictMono_coe _).comp iso.strictMono
  have hr_pos : 1 ≤ r_cnt := by
    dsimp [r_cnt]
    omega
  obtain ⟨c, hc_ne, ρ, hρ_mono, hρ_pos, hρ_eq, hρ_deriv, hρ_count⟩ :=
    exists_sparse_poly_exact_pos_roots hr_pos e he_mono
  let target : ℕ → ℝ := fun d ↦ if hd : d ∈ S_exp then c (iso.symm ⟨d, hd⟩) else 0
  have htarget_ne : ∀ {d : ℕ}, d ∈ S_exp → target d ≠ 0 := by
    intro d hd
    dsimp [target]
    simp only [hd, ↓reduceDIte]
    exact hc_ne _
  let f : ℝ[X] :=
    ∑ d ∈ Finset.range (n + 1),
      Polynomial.monomial d
        (if d % 2 = 0 then (2 * target (d + 1)) / evenCosSinSqCoeff (d / 2)
        else if d = n then 1 else 0)
  let g : ℝ[X] :=
    ∑ d ∈ Finset.range (m + 1),
      Polynomial.monomial d
        (if d % 2 = 0 then target d * Real.pi * ((d : ℝ) + 1) / 2
        else if d = m then 1 else 0)
  have hf_coeff :
      ∀ d : ℕ,
        f.coeff d =
          if d ≤ n then
            (if d % 2 = 0 then (2 * target (d + 1)) / evenCosSinSqCoeff (d / 2)
            else if d = n then 1 else 0)
          else 0 := by
    intro d
    simp only [f, coeff_finset_sum, Polynomial.coeff_monomial]
    by_cases hdn : d ≤ n
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdn h, Finset.sum_eq_single d]
      · simp
      · intro k _ hkd
        simp [hkd]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdn]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [show k ≠ d by omega]
  have hg_coeff :
      ∀ d : ℕ,
        g.coeff d =
          if d ≤ m then
            (if d % 2 = 0 then target d * Real.pi * ((d : ℝ) + 1) / 2
            else if d = m then 1 else 0)
          else 0 := by
    intro d
    simp only [g, coeff_finset_sum, Polynomial.coeff_monomial]
    by_cases hdm : d ≤ m
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdm h, Finset.sum_eq_single d]
      · simp
      · intro k _ hkd
        simp [hkd]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdm]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [show k ≠ d by omega]
  have hf_deg : f.natDegree = n := by
    refine natDegree_eq_of_coeff_top ?_
      (fun d hd ↦ by rw [hf_coeff, ite_eq_right_iff.mpr (by omega)])
    rw [hf_coeff, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
    by_cases heven : n % 2 = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd heven h)]
      have hmem : n + 1 ∈ S_exp := by
        apply Finset.mem_union_left
        simp only [S_odd, Finset.mem_image, Finset.mem_range]
        exact ⟨n / 2, by omega, by omega⟩
      exact div_ne_zero (mul_ne_zero two_ne_zero (htarget_ne hmem))
        (evenCosSinSqCoeff_pos _).ne'
    · simp [heven]
  have hg_deg : g.natDegree = m := by
    refine natDegree_eq_of_coeff_top ?_
      (fun d hd ↦ by rw [hg_coeff, ite_eq_right_iff.mpr (by omega)])
    rw [hg_coeff, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
    by_cases heven : m % 2 = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd heven h)]
      have hmem : m ∈ S_exp := by
        apply Finset.mem_union_right
        simp only [S_even, Finset.mem_image, Finset.mem_range]
        exact ⟨m / 2, by omega, by omega⟩
      have hden : ((m : ℝ) + 1) ≠ 0 := by positivity
      exact div_ne_zero
        (mul_ne_zero (mul_ne_zero (htarget_ne hmem) Real.pi_ne_zero) hden) two_ne_zero
    · simp [heven]
  have havg_eq : averagedPoly f g = ∑ k : Fin r_cnt, Polynomial.monomial (e k) (c k) := by
    rw [averagedPoly, hf_deg, hg_deg]
    have hsum1 :
        (∑ i ∈ Finset.range (n / 2 + 1),
            Polynomial.monomial (2 * i + 1) (Real.pi * f.coeff (2 * i) * evenCosSinSqCoeff i)) =
          ∑ d ∈ S_odd, Polynomial.monomial d (2 * Real.pi * target d) := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < n / 2 + 1 := Finset.mem_range.mp hi
      rw [hf_coeff, ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
      have hdiv2 : (2 * i) / 2 = i := by omega
      rw [hdiv2]
      have hα := (evenCosSinSqCoeff_pos i).ne'
      congr 1
      field_simp [hα]
    have hsum2 :
        (∑ j ∈ Finset.range (m / 2 + 1),
            Polynomial.monomial (2 * j) (2 * g.coeff (2 * j) / (2 * j + 1))) =
          ∑ d ∈ S_even, Polynomial.monomial d (Real.pi * target d) := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < m / 2 + 1 := Finset.mem_range.mp hj
      rw [hg_coeff, ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
      have hden : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      congr 1
      field_simp [hden]
    have hfull :
        Polynomial.C (1 / (2 * Real.pi)) *
            ((∑ d ∈ S_odd, Polynomial.monomial d (2 * Real.pi * target d)) +
              Polynomial.C 2 * (∑ d ∈ S_even, Polynomial.monomial d (Real.pi * target d))) =
          ∑ d ∈ S_exp, Polynomial.monomial d (target d) := by
      rw [mul_add, ← mul_assoc, ← Polynomial.C_mul, Finset.mul_sum, Finset.mul_sum]
      have hodd_part :
          (∑ d ∈ S_odd, Polynomial.C (1 / (2 * Real.pi)) *
              Polynomial.monomial d (2 * Real.pi * target d)) =
            ∑ d ∈ S_odd, Polynomial.monomial d (target d) := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Polynomial.C_mul_monomial]
        congr 1
        field_simp [Real.pi_ne_zero]
      have heven_part :
          (∑ d ∈ S_even, Polynomial.C (1 / (2 * Real.pi) * 2) *
              Polynomial.monomial d (Real.pi * target d)) =
            ∑ d ∈ S_even, Polynomial.monomial d (target d) := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Polynomial.C_mul_monomial]
        congr 1
        field_simp [Real.pi_ne_zero]
      rw [hodd_part, heven_part, ← Finset.sum_union hdisj]
    rw [hsum1, hsum2, hfull]
    refine Finset.sum_bij (fun (d : ℕ) (hd : d ∈ S_exp) ↦ iso.symm ⟨d, hd⟩) ?_ ?_ ?_ ?_
    · intro d hd
      exact Finset.mem_univ _
    · intro d₁ hd₁ d₂ hd₂ heq
      have hsub := congrArg (fun k ↦ (iso k).1) heq
      simpa using hsub
    · intro k _
      refine ⟨(iso k).1, (iso k).2, ?_⟩
      simp
    · intro d hd
      dsimp [e, target]
      simp [hd]
  refine ⟨f, g, hf_deg, hg_deg, r_cnt - 1, ρ, rfl, hρ_mono, hρ_pos,
    fun s ↦ ?_, fun s ↦ hasDerivAt_averagedFunc (hρ_pos s), fun s ↦ ?_, ?_⟩
  · rw [averagedFunc_eq_eval_averagedPoly (hρ_pos s), havg_eq]
    exact hρ_eq s
  · rw [havg_eq]
    exact hρ_deriv s
  · rw [havg_eq]
    exact hρ_count

end Papers.arxiv_2307_09599
