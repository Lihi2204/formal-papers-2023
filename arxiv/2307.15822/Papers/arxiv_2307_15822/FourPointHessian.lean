module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doug Hardin, Nathaniel Tenpas, "Universally
   Optimal Periodic Configurations in the Plane", arXiv:2307.15822v4,
   https://arxiv.org/abs/2307.15822, DOI: https://doi.org/10.19086/da.144978. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15822.FourPointGridBounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Four-Point Smoothness Helpers, Hessian Counterexample (`a = 40`), and Sharp Negativity

Establishes the partial-derivative identities and numerical enclosures for `tildeFA2` and
`g4Large`, refutes universal Hessian determinant negativity of `tildeFA2 a` on `[-1, 1]²` at
`a = 40`, and proves five-term Hessian determinant negativity of `tildeFA2 a - g4Linearized a c d`
throughout `[-1, 0) × [1 / 2, 1]` for all `21 ≤ a` (Section 4.1.2 and Appendix D.3 of Hardin and
Tenpas, *Universally Optimal Periodic Configurations in the Plane*, `arXiv:2307.15822v4`), under
standard Lean axioms:

* Shared smoothness and derivative helpers `contDiff_tildeFA2`, `tildeFA2_second_partials`,
  `hasDerivAt_g4Large_fst`, `hasDerivAt_g4Large_snd`, `deriv_tildeFA2_sub_g4Large_fst`,
  `deriv_tildeFA2_sub_g4Large_fst_large`, `mixed_deriv_tildeFA2_sub_g4Large`, and rational
  enclosures `pi_rat_enclosure`, `sqrt3_rat_enclosure`, `exp_neg_seven_fourths_enclosure`,
  `exp_neg_21_div_2_lt_eps`.
* Genuine-carrier counterexample `hessianDet_tildeFA2_pos_counterexample` refuting negativity of
  `hessianDet (tildeFA2 a)` on `[-1, 1]²` at `a = 40`, `(cos(π / 6), cos(7π / 12))`.
* Sharp five-term negativity proof `hessianDet_tildeFA2_sub_g4Linearized_neg` on
  `[-1, 0) × [1 / 2, 1]` for all `21 ≤ a`.
-/

public section

namespace Papers.arxiv_2307_15822

open Set
open scoped Pointwise

/-! ### 1. Smoothness, Partial-Derivative Helpers, and Numerical Enclosures -/

/-- Smoothness (`ContDiff ℝ ⊤`) of `tildeFA2 a` for `0 < a`. -/
theorem contDiff_tildeFA2 {a : ℝ} (ha : 0 < a) : ContDiff ℝ ⊤ (tildeFA2 a) := by
  have heq : tildeFA2 a = fun p : ℝ × ℝ ↦
      f1Large a p.1 * f2Large a p.2 + f1Large a (-p.1) * f2Large a (-p.2) :=
    funext fun p ↦ (tildeFA2_eq_potA2Large ha p).trans (potA2Large_def a p)
  rw [heq]
  exact (((contDiff_f1Large ha).comp contDiff_fst).mul
      ((contDiff_f2Large ha).comp contDiff_snd)).add
    (((contDiff_f1Large ha).comp contDiff_fst.neg).mul
      ((contDiff_f2Large ha).comp contDiff_snd.neg))

/-- Pure and mixed second partial derivatives of `tildeFA2 a` in terms of `f1Large` and `f2Large`.
-/
theorem tildeFA2_second_partials {a : ℝ} (ha : 0 < a) (p : ℝ × ℝ) :
    iteratedDeriv 2 (fun s₁ ↦ tildeFA2 a (s₁, p.2)) p.1 =
      iteratedDeriv 2 (f1Large a) p.1 * f2Large a p.2 +
        iteratedDeriv 2 (f1Large a) (-p.1) * f2Large a (-p.2) ∧
    iteratedDeriv 2 (fun s₂ ↦ tildeFA2 a (p.1, s₂)) p.2 =
      f1Large a p.1 * iteratedDeriv 2 (f2Large a) p.2 +
        f1Large a (-p.1) * iteratedDeriv 2 (f2Large a) (-p.2) ∧
    deriv (fun s₂ ↦ deriv (fun s₁ ↦ tildeFA2 a (s₁, s₂)) p.1) p.2 =
      deriv (f1Large a) p.1 * deriv (f2Large a) p.2 +
        deriv (f1Large a) (-p.1) * deriv (f2Large a) (-p.2) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := iteratedDeriv_tildeFA2_eq ha 2 0 p.1 p.2
    simpa only [iteratedDeriv_zero, add_zero, even_two.neg_one_pow, one_mul] using h
  · have h := iteratedDeriv_tildeFA2_eq ha 0 2 p.1 p.2
    simpa only [iteratedDeriv_zero, zero_add, even_two.neg_one_pow, one_mul] using h
  · have heq : ∀ s₂, (fun s₁ ↦ tildeFA2 a (s₁, s₂)) = fun s₁ ↦ potA2Large a (s₁, s₂) :=
      fun s₂ ↦ funext fun s₁ ↦ tildeFA2_eq_potA2Large ha (s₁, s₂)
    simp_rw [heq]; exact mixed_deriv_potA2Large ha p.1 p.2

/-- First partial derivative `HasDerivAt` for `s₁ ↦ g4Large a (s₁, t₂)`. -/
theorem hasDerivAt_g4Large_fst (a t₁ t₂ : ℝ) :
    HasDerivAt (fun s₁ ↦ g4Large a (s₁, t₂))
      (deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1 * t₂) t₁ := by
  set b₁ := deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1
  have h : HasDerivAt (fun s₁ : ℝ ↦ tildeFA2 a (-1, 1) + b₁ * t₂ * (s₁ + t₂))
      (b₁ * t₂) t₁ :=
    ((hasDerivAt_const t₁ (tildeFA2 a (-1, 1))).add
      (((hasDerivAt_id t₁).add (hasDerivAt_const t₁ t₂)).const_mul (b₁ * t₂))).congr_deriv
      (by ring)
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s₁ ↦ by
    simp only [g4Large_def]; dsimp only [b₁])

/-- Second partial derivative `HasDerivAt` for `s₂ ↦ g4Large a (t₁, s₂)`. -/
theorem hasDerivAt_g4Large_snd (a t₁ t₂ : ℝ) :
    HasDerivAt (fun s₂ ↦ g4Large a (t₁, s₂))
      (deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1 * (t₁ + 2 * t₂)) t₂ := by
  set b₁ := deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1
  have h1 := (((hasDerivAt_id t₂).const_mul t₁).add (hasDerivAt_pow 2 t₂)).const_mul b₁
  have h2 : HasDerivAt (fun s₂ : ℝ ↦ tildeFA2 a (-1, 1) + b₁ * (t₁ * s₂ + s₂ ^ 2))
      (b₁ * (t₁ + 2 * t₂)) t₂ :=
    ((hasDerivAt_const t₂ (tildeFA2 a (-1, 1))).add h1).congr_deriv (by ring)
  exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s₂ ↦ by
    simp only [g4Large_def]; dsimp only [b₁]; ring)

/-- First `t₁`-partial derivative of `tildeFA2 a - g4Large a`. -/
theorem deriv_tildeFA2_sub_g4Large_fst {a : ℝ} (ha : 0 < a) (t₁ t₂ : ℝ) :
    deriv (fun s₁ ↦ tildeFA2 a (s₁, t₂) - g4Large a (s₁, t₂)) t₁ =
      deriv (fun s₁ ↦ tildeFA2 a (s₁, t₂)) t₁ -
        deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1 * t₂ := by
  have hdF : DifferentiableAt ℝ (fun s₁ ↦ tildeFA2 a (s₁, t₂)) t₁ :=
    ((contDiff_tildeFA2 ha).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t₁
  exact (hdF.hasDerivAt.sub (hasDerivAt_g4Large_fst a t₁ t₂)).deriv

/-- Expanded form of `∂₁(tildeFA2 a - g4Large a)` in terms of `f1Large` and `f2Large`. -/
theorem deriv_tildeFA2_sub_g4Large_fst_large {a : ℝ} (ha : 0 < a) (t₁ t₂ : ℝ) :
    deriv (fun s₁ ↦ tildeFA2 a (s₁, t₂) - g4Large a (s₁, t₂)) t₁ =
      deriv (f1Large a) t₁ * f2Large a t₂ - deriv (f1Large a) (-t₁) * f2Large a (-t₂) -
        deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1 * t₂ := by
  rw [deriv_tildeFA2_sub_g4Large_fst ha,
    funext fun s₁ ↦ tildeFA2_eq_potA2Large ha (s₁, t₂), deriv_potA2Large_fst ha]

/-- Mixed partial derivative `∂₂ ∂₁ (tildeFA2 a - g4Large a)`. -/
theorem mixed_deriv_tildeFA2_sub_g4Large {a : ℝ} (ha : 0 < a) (t₁ t₂ : ℝ) :
    deriv (fun s₂ ↦ deriv (fun s₁ ↦ tildeFA2 a (s₁, s₂) - g4Large a (s₁, s₂)) t₁) t₂ =
      deriv (fun s₂ ↦ deriv (fun s₁ ↦ tildeFA2 a (s₁, s₂)) t₁) t₂ -
        deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1 := by
  rw [funext fun s₂ ↦ deriv_tildeFA2_sub_g4Large_fst ha t₁ s₂]
  have hd1 : DifferentiableAt ℝ (fun s₂ ↦ deriv (fun s₁ ↦ tildeFA2 a (s₁, s₂)) t₁) t₂ := by
    rw [funext fun s₂ ↦ show deriv (fun s₁ ↦ tildeFA2 a (s₁, s₂)) t₁ =
        deriv (f1Large a) t₁ * f2Large a s₂ - deriv (f1Large a) (-t₁) * f2Large a (-s₂) by
      rw [funext fun s₁ ↦ tildeFA2_eq_potA2Large ha (s₁, s₂), deriv_potA2Large_fst ha]]
    exact (((contDiff_f2Large ha).differentiable (by simp) t₂).const_mul _).sub
      ((((contDiff_f2Large ha).differentiable (by simp) (-t₂)).comp t₂
        differentiable_neg.differentiableAt).const_mul _)
  have hd2 : HasDerivAt (fun s₂ : ℝ ↦ deriv (fun u ↦ tildeFA2 a (-1, u)) 1 * s₂)
      (deriv (fun u ↦ tildeFA2 a (-1, u)) 1) t₂ :=
    ((hasDerivAt_id t₂).const_mul _).congr_deriv (by ring)
  exact (hd1.hasDerivAt.sub hd2).deriv

/-- Four-digit rational enclosures for `π` and `π²`. -/
theorem pi_rat_enclosure :
    (31415 / 10000 : ℝ) < Real.pi ∧ Real.pi < (31416 / 10000 : ℝ) ∧
      (9869 / 1000 : ℝ) < Real.pi ^ 2 ∧ Real.pi ^ 2 < (9870 / 1000 : ℝ) := by
  have h1 : (31415 / 10000 : ℝ) < Real.pi := lt_of_eq_of_lt (by norm_num) Real.pi_gt_d4
  have h2 : Real.pi < (31416 / 10000 : ℝ) := lt_of_lt_of_eq Real.pi_lt_d4 (by norm_num)
  exact ⟨h1, h2, lt_trans (by norm_num) (pow_lt_pow_left₀ h1 (by norm_num) two_ne_zero),
    lt_trans (pow_lt_pow_left₀ h2 Real.pi_pos.le two_ne_zero) (by norm_num)⟩

/-- Five-digit rational enclosure for `√3`. -/
theorem sqrt3_rat_enclosure :
    (173205 / 100000 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < (173206 / 100000 : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 173205 / 100000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 173206 / 100000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma exp_rat_upper_five {x u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hu : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 * 6 / 600 < u) :
    Real.exp x < u := by
  have hb := Real.exp_bound' hx0 hx1 (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
  norm_num at hb; linarith

/-- Rational enclosure `(25 / 144, 18 / 100)` for `exp (-7 / 4)`. -/
theorem exp_neg_seven_fourths_enclosure :
    (25 / 144 : ℝ) < Real.exp (-(7 / 4 : ℝ)) ∧ Real.exp (-(7 / 4 : ℝ)) < (18 / 100 : ℝ) := by
  refine ⟨?_, ?_⟩
  · have h78 : Real.exp (7 / 8) < 12 / 5 :=
      exp_rat_upper_five (by norm_num) (by norm_num) (by norm_num)
    have hsq : Real.exp (7 / 4) < 144 / 25 := by
      rw [show (7 / 4 : ℝ) = (2 : ℕ) * (7 / 8 : ℝ) by norm_num, Real.exp_nat_mul]
      exact lt_of_lt_of_eq (pow_lt_pow_left₀ h78 (Real.exp_pos _).le two_ne_zero) (by norm_num)
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    exact lt_of_lt_of_eq hsq (by norm_num)
  · have hge : (100 / 18 : ℝ) < Real.exp (7 / 4) := by
      have h := Real.sum_le_exp_of_nonneg (x := (7 / 4 : ℝ)) (by norm_num) 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
      norm_num at h; linarith
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    exact lt_of_eq_of_lt (by norm_num) hge

private lemma exp_neg_five_thirds_enclosure :
    (185 / 1000 : ℝ) < Real.exp (-(5 / 3 : ℝ)) ∧ Real.exp (-(5 / 3 : ℝ)) < (190 / 1000 : ℝ) := by
  refine ⟨?_, ?_⟩
  · have h56 : Real.exp (5 / 6) < 231 / 100 :=
      exp_rat_upper_five (by norm_num) (by norm_num) (by norm_num)
    have hsq : Real.exp (5 / 3) < 1000 / 185 := by
      rw [show (5 / 3 : ℝ) = (2 : ℕ) * (5 / 6 : ℝ) by norm_num, Real.exp_nat_mul]
      exact lt_trans (pow_lt_pow_left₀ h56 (Real.exp_pos _).le two_ne_zero) (by norm_num)
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    exact lt_of_lt_of_eq hsq (by norm_num)
  · have h56 : (2297 / 1000 : ℝ) ≤ Real.exp (5 / 6) := by
      have h := Real.sum_le_exp_of_nonneg (x := (5 / 6 : ℝ)) (by norm_num) 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
      norm_num at h; linarith
    have hsq : (1000 / 190 : ℝ) < Real.exp (5 / 3) := by
      rw [show (5 / 3 : ℝ) = (2 : ℕ) * (5 / 6 : ℝ) by norm_num, Real.exp_nat_mul]
      exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) h56 2)
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    exact lt_of_eq_of_lt (by norm_num) hsq

/-- Bound `exp (-21 / 2) < epsLarge`. -/
theorem exp_neg_21_div_2_lt_eps : Real.exp (-(21 / 2 : ℝ)) < epsLarge := by
  have hpow : (1000 : ℝ) < Real.exp (21 / 2) := by
    rw [show (21 / 2 : ℝ) = (10 : ℕ) * (21 / 20 : ℝ) by norm_num, Real.exp_nat_mul]
    have h1 : (205 / 100 : ℝ) ≤ Real.exp (21 / 20) :=
      le_trans (by norm_num) (Real.add_one_le_exp (21 / 20))
    exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 10)
  rw [epsLarge_def, Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos _) (by norm_num)]
  exact hpow

/-! ### 2. Four-Point Hessian Counterexample (`a = 40`) and Sharp Negativity (`a ≥ 21`) -/

private lemma iteratedDeriv_two_f1Large_ge_zero_term {b : ℝ} (hb : 40 ≤ b) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hu_mem : Real.arccos t / (2 * Real.pi) ∈ Icc (1 / 12 : ℝ) (5 / 12))
    (hcot_bd : |Real.cot (2 * Real.pi * (Real.arccos t / (2 * Real.pi)))| ≤ 2)
    (h0_nn : 0 ≤ -(1 / 2 : ℝ) +
      Real.pi * Real.cot (2 * Real.pi * (Real.arccos t / (2 * Real.pi))) *
        (Real.arccos t / (2 * Real.pi)) +
      b * (Real.arccos t / (2 * Real.pi)) ^ 2) :
    (b / (Real.pi ^ 2 * Real.sin (2 * Real.pi * (Real.arccos t / (2 * Real.pi))) ^ 2)) *
        Real.exp (-b * (Real.arccos t / (2 * Real.pi)) ^ 2) *
        (-(1 / 2 : ℝ) +
          Real.pi * Real.cot (2 * Real.pi * (Real.arccos t / (2 * Real.pi))) *
            (Real.arccos t / (2 * Real.pi)) +
          b * (Real.arccos t / (2 * Real.pi)) ^ 2) ≤
      iteratedDeriv 2 (f1Large b) t := by
  set u := Real.arccos t / (2 * Real.pi)
  have ha0 : 0 < b / 3 := by linarith
  have htsum := iteratedDeriv_two_f2Large_eq_gaussian_tsum ha0 ht
  dsimp only at htsum
  rw [f2Large_eq_f1Large_fun, show 3 * (b / 3) = b by ring] at htsum
  rw [htsum]
  set c := Real.cot (2 * Real.pi * u)
  let w : ℤ → ℝ := fun n ↦
    (-(1 / 2 : ℝ) + Real.pi * c * ((n : ℝ) + u) + b * ((n : ℝ) + u) ^ 2) *
      Real.exp (-b * ((n : ℝ) + u) ^ 2)
  have hw_sum : Summable w := by
    have hs : Real.sqrt (1 / (2 * b)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hm : ∀ k : ℕ, Summable fun n : ℤ ↦ (n : ℝ) ^ k * Real.exp (-b * ((n : ℝ) + u) ^ 2) :=
      fun k ↦ (Real.summable_pow_mul_exp_neg_sub_sq k (-u) hs).congr fun n ↦ by
        rw [sub_neg_eq_add, Real.sq_sqrt (by positivity)]
        congr 2; field_simp [(by linarith : b ≠ 0)]
    have hs0 : Summable fun n : ℤ ↦ Real.exp (-b * ((n : ℝ) + u) ^ 2) :=
      (hm 0).congr fun n ↦ by rw [pow_zero, one_mul]
    have hs1 : Summable fun n : ℤ ↦ ((n : ℝ) + u) * Real.exp (-b * ((n : ℝ) + u) ^ 2) :=
      ((hm 1).add (hs0.mul_left u)).congr fun n ↦ by rw [pow_one]; ring
    have hs2 : Summable fun n : ℤ ↦ ((n : ℝ) + u) ^ 2 * Real.exp (-b * ((n : ℝ) + u) ^ 2) :=
      (((hm 2).add ((hm 1).mul_left (2 * u))).add (hs0.mul_left (u ^ 2))).congr fun n ↦ by
        rw [pow_one]; ring
    exact (((hs0.mul_left (-(1 / 2 : ℝ))).add (hs1.mul_left (Real.pi * c))).add
      (hs2.mul_left b)).congr fun n ↦ by dsimp only [w]; ring
  have hpi_lt4 : Real.pi < 4 := lt_trans pi_rat_enclosure.2.1 (by norm_num)
  have hw_nn : ∀ n : ℤ, 0 ≤ w n := fun n ↦ by
    dsimp only [w]
    refine mul_nonneg ?_ (Real.exp_pos _).le
    rcases eq_or_ne n 0 with rfl | hn0
    · simpa using h0_nn
    · have hy_ge : 1 / 2 ≤ |(n : ℝ) + u| := by
        rcases lt_or_gt_of_ne hn0 with hn_neg | hn_pos
        · have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn_neg
          rw [abs_of_neg (by linarith [hu_mem.2])]; linarith [hu_mem.2]
        · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
          rw [abs_of_pos (by linarith [hu_mem.1])]; linarith [hu_mem.1]
      have habs_lin : |Real.pi * c * ((n : ℝ) + u)| ≤ 8 * |(n : ℝ) + u| := by
        rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
        exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg c]) (abs_nonneg _)
      have hlin_ge : -(8 * |(n : ℝ) + u|) ≤ Real.pi * c * ((n : ℝ) + u) :=
        neg_le_of_abs_le habs_lin
      have hsq_ge : 20 * |(n : ℝ) + u| ≤ b * ((n : ℝ) + u) ^ 2 := by
        rw [← sq_abs]
        have h1 : (1 / 2 : ℝ) * |(n : ℝ) + u| ≤ |(n : ℝ) + u| ^ 2 := by nlinarith
        nlinarith
      linarith
  have h0_le : w 0 ≤ ∑' n : ℤ, w n := hw_sum.le_tsum 0 fun n _ ↦ hw_nn n
  have htsum_eq :
      (∑' n : ℤ, (-(1 / 2 : ℝ) + Real.pi * c * ((n : ℝ) + u) +
          b * ((n : ℝ) + u) ^ 2) * Real.exp (-3 * (b / 3) * ((n : ℝ) + u) ^ 2)) =
        ∑' n : ℤ, w n :=
    tsum_congr fun n ↦ by dsimp only [w]; congr 1; congr 1; ring
  have hw0 : w 0 = Real.exp (-b * u ^ 2) * (-(1 / 2 : ℝ) + Real.pi * c * u + b * u ^ 2) := by
    dsimp only [w]; simp only [Int.cast_zero, zero_add]; ring
  change b / (Real.pi ^ 2 * Real.sin (2 * Real.pi * u) ^ 2) * Real.exp (-b * u ^ 2) *
      (-(1 / 2) + Real.pi * c * u + b * u ^ 2) ≤
    b / (Real.pi ^ 2 * Real.sin (2 * Real.pi * u) ^ 2) *
      ∑' n : ℤ, (-(1 / 2 : ℝ) + Real.pi * c * ((n : ℝ) + u) +
        b * ((n : ℝ) + u) ^ 2) * Real.exp (-3 * (b / 3) * ((n : ℝ) + u) ^ 2)
  rw [htsum_eq, mul_assoc, ← hw0]
  exact mul_le_mul_of_nonneg_left h0_le (by positivity)

private lemma trig_five_seven_twelfths :
    0 < Real.sin (5 * Real.pi / 12) ∧
      Real.sin (5 * Real.pi / 12) ^ 2 = (2 + Real.sqrt 3) / 4 ∧
      Real.sin (7 * Real.pi / 12) = Real.sin (5 * Real.pi / 12) ∧
      Real.cot (7 * Real.pi / 12) = Real.sqrt 3 - 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h512 : 5 * Real.pi / 12 = Real.pi / 4 + Real.pi / 6 := by ring
  have h712 : 7 * Real.pi / 12 = Real.pi - 5 * Real.pi / 12 := by ring
  have hsin5 : Real.sin (5 * Real.pi / 12) = Real.sqrt 2 * (Real.sqrt 3 + 1) / 4 := by
    rw [h512, Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_six, Real.cos_pi_div_four,
      Real.sin_pi_div_six]; ring
  have hcos5 : Real.cos (5 * Real.pi / 12) = Real.sqrt 2 * (Real.sqrt 3 - 1) / 4 := by
    rw [h512, Real.cos_add, Real.cos_pi_div_four, Real.cos_pi_div_six, Real.sin_pi_div_four,
      Real.sin_pi_div_six]; ring
  have hsin5_pos : 0 < Real.sin (5 * Real.pi / 12) := by rw [hsin5]; positivity
  refine ⟨hsin5_pos, ?_, by rw [h712, Real.sin_pi_sub], ?_⟩
  · rw [hsin5, div_pow, mul_pow, hs2]
    linear_combination (1 / 8 : ℝ) * hs3
  · rw [h712, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub,
      div_eq_iff hsin5_pos.ne', hcos5, hsin5]
    linear_combination -(Real.sqrt 2 / 4) * hs3

/-- **Errata Counterexample to Negativity of `hessianDet (tildeFA2 a)` on `[-1, 1]²`**:
Section 4.1.2 omits the mixed cross terms when expanding `det(H_{F̃})` and asserts
`hessianDet (tildeFA2 a) < 0` on `[-1, 1]²`; at `a = 40` and
`p = (cos(π / 6), cos(7π / 12)) ∈ [-1, 1]²`, `0 < hessianDet (tildeFA2 40) p`. -/
theorem hessianDet_tildeFA2_pos_counterexample :
    let p : ℝ × ℝ := (Real.cos (Real.pi / 6), Real.cos (7 * Real.pi / 12))
    p ∈ rectSet (-1) 1 (-1) 1 ∧ 0 < hessianDet (tildeFA2 40) p := by
  dsimp only
  set t₁ := Real.cos (Real.pi / 6)
  set t₂ := Real.cos (7 * Real.pi / 12)
  have ht₁_mem : t₁ ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have ht₂_mem : t₂ ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  refine ⟨⟨ht₁_mem, ht₂_mem⟩, ?_⟩
  obtain ⟨hpi_lo, hpi_hi, -, -⟩ := pi_rat_enclosure
  obtain ⟨hs3_lo, hs3_hi⟩ := sqrt3_rat_enclosure
  obtain ⟨hr_lo, hr_hi⟩ := exp_neg_five_thirds_enclosure
  obtain ⟨hsin5_pos, hsin5_sq, hsin7_eq, hcot7_eq⟩ := trig_five_seven_twelfths
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hpi_s3_lo : 54412 / 10000 < Real.pi * Real.sqrt 3 := by nlinarith [hpi_lo, hs3_lo]
  have hpi_s3_hi : Real.pi * Real.sqrt 3 < 54415 / 10000 := by nlinarith [hpi_hi, hs3_hi]
  have ht₁_oo : t₁ ∈ Ioo (-1 : ℝ) 1 := by
    dsimp [t₁]; rw [Real.cos_pi_div_six]; exact ⟨by linarith, by linarith⟩
  have hnt₁_oo : -t₁ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht₁_oo.2], by linarith [ht₁_oo.1]⟩
  have ht₂_oo : t₂ ∈ Ioo (-1 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · rw [← Real.cos_pi]; exact Real.strictAntiOn_cos ⟨by positivity, by linarith⟩
        ⟨by positivity, le_rfl⟩ (by linarith [Real.pi_pos])
    · rw [← Real.cos_zero]; exact Real.strictAntiOn_cos ⟨le_rfl, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith⟩ (by positivity)
  have hnt₂_oo : -t₂ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht₂_oo.2], by linarith [ht₂_oo.1]⟩
  have hx1 : Real.arccos t₁ / (2 * Real.pi) = 1 / 12 := by
    dsimp [t₁]; rw [Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    field_simp [Real.pi_ne_zero]; ring
  have hx2 : Real.arccos (-t₁) / (2 * Real.pi) = 5 / 12 := by
    rw [Real.arccos_neg]; dsimp [t₁]
    rw [Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    field_simp [Real.pi_ne_zero]; ring
  have hu1 : Real.arccos t₂ / (2 * Real.pi) = 7 / 24 := by
    dsimp [t₂]; rw [Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    field_simp [Real.pi_ne_zero]; ring
  have hu2 : Real.arccos (-t₂) / (2 * Real.pi) = 5 / 24 := by
    rw [Real.arccos_neg]; dsimp [t₂]
    rw [Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    field_simp [Real.pi_ne_zero]; ring
  have hcot_pi6 : Real.cot (Real.pi / 6) = Real.sqrt 3 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring
  have hcot_5pi6 : Real.cot (5 * Real.pi / 6) = -Real.sqrt 3 := by
    rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cot_eq_cos_div_sin,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring
  have hsin_5pi6 : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
    rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_six]
  have hA1_lb : Real.exp (-40 * (1 / 12 : ℝ) ^ 2) < f1Large 40 t₁ := by
    have h := (basicvalues (a := 40) (by norm_num) ht₁_mem).2.2.2.1
    rwa [hx1] at h
  have hA2_lb : Real.exp (-120 * (7 / 24 : ℝ) ^ 2) < f2Large 40 t₂ := by
    have h := (basicvalues (a := 120) (by norm_num) ht₂_mem).2.2.2.1
    rw [hu1, show -(120 : ℝ) * (7 / 24 : ℝ) ^ 2 = -120 * (7 / 24 : ℝ) ^ 2 by ring] at h
    rwa [f2Large_eq_f1Large, show (3 * 40 : ℝ) = 120 by norm_num]
  have hB2_lb : Real.exp (-120 * (5 / 24 : ℝ) ^ 2) < f2Large 40 (-t₂) := by
    have h := (basicvalues (a := 120) (by norm_num) ⟨hnt₂_oo.1.le, hnt₂_oo.2.le⟩).2.2.2.1
    rw [hu2, show -(120 : ℝ) * (5 / 24 : ℝ) ^ 2 = -120 * (5 / 24 : ℝ) ^ 2 by ring] at h
    rwa [f2Large_eq_f1Large, show (3 * 40 : ℝ) = 120 by norm_num]
  have hA1p_ub : deriv (f1Large 40) t₁ ≤
      (20 / 3 : ℝ) * Real.exp (-40 * (1 / 12 : ℝ) ^ 2) / Real.pi := by
    have h := (basicderivs (a := 40) (by norm_num) ht₁_oo).2
    rw [hx1, show 2 * Real.pi * (1 / 12 : ℝ) = Real.pi / 6 by ring, Real.sin_pi_div_six] at h
    exact le_trans h (le_of_eq (by field_simp [Real.pi_ne_zero]; ring))
  have hB1p_ub : deriv (f1Large 40) (-t₁) ≤
      (100 / 3 : ℝ) * Real.exp (-40 * (5 / 12 : ℝ) ^ 2) / Real.pi := by
    have h := (basicderivs (a := 40) (by norm_num) hnt₁_oo).2
    rw [hx2, show 2 * Real.pi * (5 / 12 : ℝ) = 5 * Real.pi / 6 by ring, hsin_5pi6] at h
    exact le_trans h (le_of_eq (by field_simp [Real.pi_ne_zero]; ring))
  have hA2p_ub : deriv (f2Large 40) t₂ ≤
      35 * Real.exp (-120 * (7 / 24 : ℝ) ^ 2) / (Real.pi * Real.sin (5 * Real.pi / 12)) := by
    have h := (basicderivs (a := 120) (by norm_num) ht₂_oo).2
    rw [hu1, show 2 * Real.pi * (7 / 24 : ℝ) = 7 * Real.pi / 12 by ring, hsin7_eq] at h
    rw [f2Large_eq_f1Large_fun, show (3 * 40 : ℝ) = 120 by norm_num]
    exact le_trans h (le_of_eq (by ring))
  have hB2p_ub : deriv (f2Large 40) (-t₂) ≤
      25 * Real.exp (-120 * (5 / 24 : ℝ) ^ 2) / (Real.pi * Real.sin (5 * Real.pi / 12)) := by
    have h := (basicderivs (a := 120) (by norm_num) hnt₂_oo).2
    rw [hu2, show 2 * Real.pi * (5 / 24 : ℝ) = 5 * Real.pi / 12 by ring] at h
    rw [f2Large_eq_f1Large_fun, show (3 * 40 : ℝ) = 120 by norm_num]
    exact le_trans h (le_of_eq (by ring))
  have hA1pp_lb : (36 / Real.pi ^ 2) * Real.exp (-40 * (1 / 12 : ℝ) ^ 2) ≤
      iteratedDeriv 2 (f1Large 40) t₁ := by
    have h := iteratedDeriv_two_f1Large_ge_zero_term (b := 40) le_rfl ht₁_oo
      (by rw [hx1]; exact ⟨le_rfl, by norm_num⟩)
      (by rw [hx1, show 2 * Real.pi * (1 / 12 : ℝ) = Real.pi / 6 by ring, hcot_pi6,
          abs_of_pos hs3_pos]; linarith)
      (by rw [hx1, show 2 * Real.pi * (1 / 12 : ℝ) = Real.pi / 6 by ring, hcot_pi6]; linarith)
    rw [hx1, show 2 * Real.pi * (1 / 12 : ℝ) = Real.pi / 6 by ring, Real.sin_pi_div_six,
      hcot_pi6] at h
    refine le_trans ?_ h
    rw [show 40 / (Real.pi ^ 2 * (1 / 2 : ℝ) ^ 2) * Real.exp (-40 * (1 / 12 : ℝ) ^ 2) *
        (-(1 / 2 : ℝ) + Real.pi * Real.sqrt 3 * (1 / 12) + 40 * (1 / 12 : ℝ) ^ 2) =
      (160 * (-(1 / 2 : ℝ) + Real.pi * Real.sqrt 3 / 12 + 5 / 18)) / Real.pi ^ 2 *
        Real.exp (-40 * (1 / 12 : ℝ) ^ 2) by field_simp [Real.pi_ne_zero]; ring]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) (by positivity)) (Real.exp_pos _).le
  have hB1pp_lb : (668 / Real.pi ^ 2) * Real.exp (-40 * (5 / 12 : ℝ) ^ 2) ≤
      iteratedDeriv 2 (f1Large 40) (-t₁) := by
    have h := iteratedDeriv_two_f1Large_ge_zero_term (b := 40) le_rfl hnt₁_oo
      (by rw [hx2]; exact ⟨by norm_num, le_rfl⟩)
      (by rw [hx2, show 2 * Real.pi * (5 / 12 : ℝ) = 5 * Real.pi / 6 by ring, hcot_5pi6,
          abs_neg, abs_of_pos hs3_pos]; linarith)
      (by rw [hx2, show 2 * Real.pi * (5 / 12 : ℝ) = 5 * Real.pi / 6 by ring, hcot_5pi6]
          linarith)
    rw [hx2, show 2 * Real.pi * (5 / 12 : ℝ) = 5 * Real.pi / 6 by ring, hsin_5pi6, hcot_5pi6] at h
    refine le_trans ?_ h
    rw [show 40 / (Real.pi ^ 2 * (1 / 2 : ℝ) ^ 2) * Real.exp (-40 * (5 / 12 : ℝ) ^ 2) *
        (-(1 / 2 : ℝ) + Real.pi * -Real.sqrt 3 * (5 / 12) + 40 * (5 / 12 : ℝ) ^ 2) =
      (160 * (-(1 / 2 : ℝ) - 5 * Real.pi * Real.sqrt 3 / 12 + 125 / 18)) / Real.pi ^ 2 *
        Real.exp (-40 * (5 / 12 : ℝ) ^ 2) by field_simp [Real.pi_ne_zero]; ring]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) (by positivity)) (Real.exp_pos _).le
  have hA2pp_lb : (4542 / (Real.pi ^ 2 * (2 + Real.sqrt 3))) *
      Real.exp (-120 * (7 / 24 : ℝ) ^ 2) ≤ iteratedDeriv 2 (f2Large 40) t₂ := by
    have h := iteratedDeriv_two_f1Large_ge_zero_term (b := 120) (by norm_num) ht₂_oo
      (by rw [hu1]; exact ⟨by norm_num, by norm_num⟩)
      (by rw [hu1, show 2 * Real.pi * (7 / 24 : ℝ) = 7 * Real.pi / 12 by ring, hcot7_eq, abs_le]
          exact ⟨by linarith, by linarith⟩)
      (by rw [hu1, show 2 * Real.pi * (7 / 24 : ℝ) = 7 * Real.pi / 12 by ring, hcot7_eq]
          linarith)
    rw [hu1, show 2 * Real.pi * (7 / 24 : ℝ) = 7 * Real.pi / 12 by ring, hsin7_eq, hsin5_sq,
      hcot7_eq] at h
    rw [f2Large_eq_f1Large_fun, show (3 * 40 : ℝ) = 120 by norm_num]
    refine le_trans ?_ h
    have hs3_2 : 2 + Real.sqrt 3 ≠ 0 := by positivity
    rw [show 120 / (Real.pi ^ 2 * ((2 + Real.sqrt 3) / 4)) * Real.exp (-120 * (7 / 24 : ℝ) ^ 2) *
        (-(1 / 2 : ℝ) + Real.pi * (Real.sqrt 3 - 2) * (7 / 24) + 120 * (7 / 24 : ℝ) ^ 2) =
      (480 * (-(1 / 2 : ℝ) + 7 * Real.pi * (Real.sqrt 3 - 2) / 24 + 245 / 24)) /
        (Real.pi ^ 2 * (2 + Real.sqrt 3)) * Real.exp (-120 * (7 / 24 : ℝ) ^ 2) by
      field_simp [Real.pi_ne_zero, hs3_2]; ring]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) (by positivity)) (Real.exp_pos _).le
  set E := Real.exp (-755 / 72 : ℝ)
  set r := Real.exp (-(5 / 3 : ℝ))
  have hE1 : Real.exp (-40 * (1 / 12 : ℝ) ^ 2) * Real.exp (-120 * (7 / 24 : ℝ) ^ 2) = E := by
    dsimp [E]; rw [← Real.exp_add]; congr 1; norm_num
  have hE2 : Real.exp (-40 * (5 / 12 : ℝ) ^ 2) * Real.exp (-120 * (5 / 24 : ℝ) ^ 2) = E * r := by
    dsimp [E, r]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
  obtain ⟨h11, h22, h12⟩ := tildeFA2_second_partials (a := 40) (by norm_num) (t₁, t₂)
  dsimp only at h11 h22 h12
  have hF11_gt : (36 + 668 * (185 / 1000 : ℝ)) * E / Real.pi ^ 2 <
      iteratedDeriv 2 (fun s₁ ↦ tildeFA2 40 (s₁, t₂)) t₁ := by
    rw [h11]
    have hp1 : 36 / Real.pi ^ 2 * E < iteratedDeriv 2 (f1Large 40) t₁ * f2Large 40 t₂ := by
      rw [← hE1, ← mul_assoc]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hA1pp_lb (Real.exp_pos _).le)
        (mul_lt_mul_of_pos_left hA2_lb (iteratedDeriv_f1Large_pos (by norm_num) 2 ht₁_mem))
    have hp2 : 668 / Real.pi ^ 2 * (E * r) <
        iteratedDeriv 2 (f1Large 40) (-t₁) * f2Large 40 (-t₂) := by
      rw [← hE2, ← mul_assoc]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hB1pp_lb (Real.exp_pos _).le)
        (mul_lt_mul_of_pos_left hB2_lb
          (iteratedDeriv_f1Large_pos (by norm_num) 2 ⟨hnt₁_oo.1.le, hnt₁_oo.2.le⟩))
    have hr_step : 668 * (185 / 1000 : ℝ) * E / Real.pi ^ 2 < 668 / Real.pi ^ 2 * (E * r) := by
      rw [show 668 * (185 / 1000 : ℝ) * E / Real.pi ^ 2 =
          (668 * E / Real.pi ^ 2) * (185 / 1000) by ring,
        show 668 / Real.pi ^ 2 * (E * r) = (668 * E / Real.pi ^ 2) * r by ring]
      exact mul_lt_mul_of_pos_left hr_lo (by dsimp [E]; positivity)
    linarith [show (36 + 668 * (185 / 1000 : ℝ)) * E / Real.pi ^ 2 =
      36 / Real.pi ^ 2 * E + 668 * (185 / 1000 : ℝ) * E / Real.pi ^ 2 by ring]
  have hF22_gt : 4542 * E / (Real.pi ^ 2 * (2 + Real.sqrt 3)) <
      iteratedDeriv 2 (fun s₂ ↦ tildeFA2 40 (t₁, s₂)) t₂ := by
    rw [h22]
    have hp1 : 4542 * E / (Real.pi ^ 2 * (2 + Real.sqrt 3)) <
        f1Large 40 t₁ * iteratedDeriv 2 (f2Large 40) t₂ := by
      have hrew : 4542 * E / (Real.pi ^ 2 * (2 + Real.sqrt 3)) =
          Real.exp (-40 * (1 / 12 : ℝ) ^ 2) *
            ((4542 / (Real.pi ^ 2 * (2 + Real.sqrt 3))) *
              Real.exp (-120 * (7 / 24 : ℝ) ^ 2)) := by
        rw [← hE1]; ring
      rw [hrew]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hA2pp_lb (Real.exp_pos _).le)
        (mul_lt_mul_of_pos_right hA1_lb (by
          rw [f2Large_eq_f1Large_fun]
          exact iteratedDeriv_f1Large_pos (by norm_num) 2 ht₂_mem))
    have hp2 : 0 < f1Large 40 (-t₁) * iteratedDeriv 2 (f2Large 40) (-t₂) :=
      mul_pos (f1Large_pos (by norm_num) hnt₁_oo.1.le)
        (by rw [f2Large_eq_f1Large_fun]
            exact iteratedDeriv_f1Large_pos (by norm_num) 2 ⟨hnt₂_oo.1.le, hnt₂_oo.2.le⟩)
    linarith
  have hF12_le : deriv (fun s₂ ↦ deriv (fun s₁ ↦ tildeFA2 40 (s₁, s₂)) t₁) t₂ ≤
      (700 + 2500 * (190 / 1000 : ℝ)) * E / (3 * Real.pi ^ 2 * Real.sin (5 * Real.pi / 12)) := by
    rw [h12]
    have hp1 : deriv (f1Large 40) t₁ * deriv (f2Large 40) t₂ ≤
        700 * E / (3 * Real.pi ^ 2 * Real.sin (5 * Real.pi / 12)) := by
      have hm := mul_le_mul hA1p_ub hA2p_ub
        (by rw [f2Large_eq_f1Large_fun]; exact (deriv_f1Large_pos (by norm_num) ht₂_mem).le)
        (by positivity)
      refine le_trans hm (le_of_eq ?_)
      rw [div_mul_div_comm, show (20 / 3 : ℝ) * Real.exp (-40 * (1 / 12 : ℝ) ^ 2) *
          (35 * Real.exp (-120 * (7 / 24 : ℝ) ^ 2)) = (700 / 3) * E by
          rw [← hE1]; ring]
      field_simp [Real.pi_ne_zero, hsin5_pos.ne']
    have hp2 : deriv (f1Large 40) (-t₁) * deriv (f2Large 40) (-t₂) ≤
        2500 * (E * r) / (3 * Real.pi ^ 2 * Real.sin (5 * Real.pi / 12)) := by
      have hm := mul_le_mul hB1p_ub hB2p_ub
        (by rw [f2Large_eq_f1Large_fun]
            exact (deriv_f1Large_pos (by norm_num) ⟨hnt₂_oo.1.le, hnt₂_oo.2.le⟩).le)
        (by positivity)
      refine le_trans hm (le_of_eq ?_)
      rw [div_mul_div_comm, show (100 / 3 : ℝ) * Real.exp (-40 * (5 / 12 : ℝ) ^ 2) *
          (25 * Real.exp (-120 * (5 / 24 : ℝ) ^ 2)) = (2500 / 3) * (E * r) by
          rw [← hE2]; ring]
      field_simp [Real.pi_ne_zero, hsin5_pos.ne']
    have hr_step : 2500 * (E * r) / (3 * Real.pi ^ 2 * Real.sin (5 * Real.pi / 12)) ≤
        2500 * (190 / 1000 : ℝ) * E / (3 * Real.pi ^ 2 * Real.sin (5 * Real.pi / 12)) :=
      div_le_div_of_nonneg_right
        (by rw [show 2500 * (E * r) = (2500 * E) * r by ring,
                show 2500 * (190 / 1000 : ℝ) * E = (2500 * E) * (190 / 1000) by ring]
            exact mul_le_mul_of_nonneg_left hr_hi.le (by dsimp [E]; positivity))
        (by positivity)
    linarith [show (700 + 2500 * (190 / 1000 : ℝ)) * E /
        (3 * Real.pi ^ 2 * Real.sin (5 * Real.pi / 12)) =
      700 * E / (3 * Real.pi ^ 2 * Real.sin (5 * Real.pi / 12)) +
        2500 * (190 / 1000 : ℝ) * E / (3 * Real.pi ^ 2 * Real.sin (5 * Real.pi / 12)) by ring]
  have hF12_nn : 0 ≤ deriv (fun s₂ ↦ deriv (fun s₁ ↦ tildeFA2 40 (s₁, s₂)) t₁) t₂ := by
    rw [h12]
    exact add_nonneg
      (mul_nonneg (deriv_f1Large_pos (by norm_num) ht₁_mem).le
        (by rw [f2Large_eq_f1Large_fun]; exact (deriv_f1Large_pos (by norm_num) ht₂_mem).le))
      (mul_nonneg (deriv_f1Large_pos (by norm_num) ⟨hnt₁_oo.1.le, hnt₁_oo.2.le⟩).le
        (by rw [f2Large_eq_f1Large_fun]
            exact (deriv_f1Large_pos (by norm_num) ⟨hnt₂_oo.1.le, hnt₂_oo.2.le⟩).le))
  rw [hessianDet_def]
  dsimp only
  have hprod_gt :
      ((36 + 668 * (185 / 1000 : ℝ)) * E / Real.pi ^ 2) *
        (4542 * E / (Real.pi ^ 2 * (2 + Real.sqrt 3))) <
      iteratedDeriv 2 (fun s₁ ↦ tildeFA2 40 (s₁, t₂)) t₁ *
        iteratedDeriv 2 (fun s₂ ↦ tildeFA2 40 (t₁, s₂)) t₂ :=
    mul_lt_mul'' hF11_gt hF22_gt (by dsimp [E]; positivity) (by dsimp [E]; positivity)
  have hsq_le :
      (deriv (fun s₂ ↦ deriv (fun s₁ ↦ tildeFA2 40 (s₁, s₂)) t₁) t₂) ^ 2 ≤
        4 * ((700 + 2500 * (190 / 1000 : ℝ)) ^ 2 / 9) * E ^ 2 /
          (Real.pi ^ 4 * (2 + Real.sqrt 3)) := by
    have h1 := pow_le_pow_left₀ hF12_nn hF12_le 2
    refine le_trans h1 (le_of_eq ?_)
    have hs3_2 : 2 + Real.sqrt 3 ≠ 0 := by positivity
    rw [div_pow, mul_pow, mul_pow, hsin5_sq]
    field_simp [Real.pi_ne_zero, hs3_2]; ring
  have hnum_gt :
      4 * ((700 + 2500 * (190 / 1000 : ℝ)) ^ 2 / 9) * E ^ 2 /
          (Real.pi ^ 4 * (2 + Real.sqrt 3)) <
      ((36 + 668 * (185 / 1000 : ℝ)) * E / Real.pi ^ 2) *
        (4542 * E / (Real.pi ^ 2 * (2 + Real.sqrt 3))) := by
    have hs3_2 : 2 + Real.sqrt 3 ≠ 0 := by positivity
    rw [show ((36 + 668 * (185 / 1000 : ℝ)) * E / Real.pi ^ 2) *
          (4542 * E / (Real.pi ^ 2 * (2 + Real.sqrt 3))) =
        ((36 + 668 * (185 / 1000 : ℝ)) * 4542) * E ^ 2 /
          (Real.pi ^ 4 * (2 + Real.sqrt 3)) by
        field_simp [Real.pi_ne_zero, hs3_2]]
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (by norm_num) (by dsimp [E]; positivity)) (by positivity)
  linarith

private lemma f1Large_mul_second_deriv_lt_sq_deriv {b : ℝ} (hb : 0 < b) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    f1Large b t * iteratedDeriv 2 (f1Large b) t < (deriv (f1Large b) t) ^ 2 := by
  have hc : 0 < Real.pi / b := div_pos Real.pi_pos hb
  have hlt := thetaTilde_mul_second_deriv_lt_sq_deriv hc ht
  have hs_pos : 0 < Real.sqrt (Real.pi / b) ^ 2 := sq_pos_of_pos (Real.sqrt_pos.mpr hc)
  have hm := mul_lt_mul_of_pos_left hlt hs_pos
  rw [f1Large_def, iteratedDeriv_f1Large, deriv_f1Large]
  linarith [show Real.sqrt (Real.pi / b) * thetaTilde (Real.pi / b) t *
      (Real.sqrt (Real.pi / b) * iteratedDeriv 2 (thetaTilde (Real.pi / b)) t) =
      Real.sqrt (Real.pi / b) ^ 2 *
        (thetaTilde (Real.pi / b) t * iteratedDeriv 2 (thetaTilde (Real.pi / b)) t) by ring,
    show (Real.sqrt (Real.pi / b) * deriv (thetaTilde (Real.pi / b)) t) ^ 2 =
      Real.sqrt (Real.pi / b) ^ 2 * deriv (thetaTilde (Real.pi / b)) t ^ 2 by ring]

private lemma strictAntiOn_logDeriv_f1Large {b : ℝ} (hb : 0 < b) :
    StrictAntiOn (fun s ↦ deriv (f1Large b) s / f1Large b s) (Icc (-1 : ℝ) 1) := by
  have hc : 0 < Real.pi / b := div_pos Real.pi_pos hb
  have hs_ne : Real.sqrt (Real.pi / b) ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  let g : ℝ → ℝ := fun s ↦ deriv (thetaTilde (Real.pi / b)) s / thetaTilde (Real.pi / b) s
  have heq : (fun s ↦ deriv (f1Large b) s / f1Large b s) = g := funext fun s ↦ by
    dsimp only [g]; rw [deriv_f1Large, f1Large_def, mul_div_mul_left _ _ hs_ne]
  rw [heq]
  have hcd_num :=
    ((contDiff_thetaTilde hc).of_le (le_top : ((⊤ : ℕ∞) : WithTop ℕ∞) ≤ ⊤)).iterate_deriv 1
  have hg_cont : ContinuousOn g (Icc (-1) 1) := fun s hs ↦
    (hcd_num.continuous.continuousAt.div (contDiff_thetaTilde hc).continuous.continuousAt
      (thetaTilde_pos hc hs.1).ne').continuousWithinAt
  exact strictAntiOn_of_deriv_neg (convex_Icc (-1) 1) hg_cont fun s hs ↦ by
    have h1 := neg_one_pow_mul_iteratedDeriv_logDeriv_thetaTilde_pos hc 1 (interior_subset hs)
    rw [pow_one, iteratedDeriv_one] at h1
    dsimp only [g]; linarith

private lemma linear_mul_exp_twelfth_antitone {a : ℝ} (ha : 21 ≤ a) :
    (1 / 2 + a / 3) * Real.exp (-a / 12) ≤ (15 / 2 : ℝ) * Real.exp (-(7 / 4 : ℝ)) := by
  let g : ℝ → ℝ := fun s ↦ -(1 / 2 + s / 3) * Real.exp (-s / 12)
  have hdg : ∀ s : ℝ, HasDerivAt g (((s / 36 - 7 / 24)) * Real.exp (-s / 12)) s := fun s ↦ by
    have hp : HasDerivAt (fun t : ℝ ↦ -(1 / 2 + t / 3)) (-1 / 3 : ℝ) s :=
      (((hasDerivAt_const s (1 / 2 : ℝ)).add ((hasDerivAt_id s).div_const 3)).neg).congr_deriv
        (by ring)
    have hlin : HasDerivAt (fun t : ℝ ↦ -t / 12) (-1 / 12 : ℝ) s :=
      (hasDerivAt_neg s).div_const 12
    exact (hp.mul hlin.exp).congr_deriv (by ring)
  have hm : MonotoneOn g (Ici 21) := monotoneOn_of_deriv_nonneg (convex_Ici 21)
    (fun s _ ↦ (hdg s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hdg s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
      rw [(hdg s).deriv]
      have hs21 : 21 ≤ s := interior_subset hs
      exact mul_nonneg (by linarith) (Real.exp_pos _).le
  have hle := hm le_rfl ha ha
  dsimp only [g] at hle
  rw [show (-21 / 12 : ℝ) = -(7 / 4 : ℝ) by norm_num,
    show -(1 / 2 + (21 : ℝ) / 3) = -(15 / 2 : ℝ) by norm_num] at hle
  linarith

/-- **Sharp Four-Point Hessian Negativity**: for all `21 ≤ a`, all `c, d : ℝ`, and every
`p ∈ [-1, 0) × [1 / 2, 1]`, `hessianDet (fun q ↦ tildeFA2 a q - g4Linearized a c d q) p < 0`. -/
theorem hessianDet_tildeFA2_sub_g4Linearized_neg {a : ℝ} (ha : 21 ≤ a) (c d : ℝ)
    {p : ℝ × ℝ} (hp1 : p.1 ∈ Set.Icc (-1 : ℝ) 0) (hp1_neg : p.1 < 0)
    (hp2 : p.2 ∈ Set.Icc (1 / 2 : ℝ) 1) :
    hessianDet (fun q ↦ tildeFA2 a q - g4Linearized a c d q) p < 0 := by
  have ha0 : 0 < a := by linarith
  have ha96 : 96 / 10 ≤ a := by linarith
  have h3a0 : 0 < 3 * a := by positivity
  set b₁ : ℝ := deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) 1
  have hlin_eq : ∀ q : ℝ × ℝ, g4Linearized a c d q =
      tildeFA2 a (-1, 1) + b₁ * q.2 ^ 2 + b₁ * (c * q.2 + d * q.1 - c * d) := fun q ↦ by
    rw [g4Linearized_def, g4Large_def]; dsimp only [b₁]; ring
  have hd_lin1 : ∀ s₁ s₂ : ℝ, HasDerivAt (fun u₁ ↦ g4Linearized a c d (u₁, s₂)) (b₁ * d) s₁ :=
    fun s₁ s₂ ↦ by
      have h1 := ((hasDerivAt_const s₁ (tildeFA2 a (-1, 1) + b₁ * s₂ ^ 2)).add
          ((((hasDerivAt_const s₁ (c * s₂)).add ((hasDerivAt_id s₁).const_mul d)).sub
            (hasDerivAt_const s₁ (c * d))).const_mul b₁)).congr_deriv
          (show 0 + b₁ * (0 + d * 1 - 0) = b₁ * d by ring)
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
        simp only [Pi.add_apply, Pi.sub_apply, id_eq]; rw [hlin_eq])
  have hd_lin2 : ∀ s₁ s₂ : ℝ,
      HasDerivAt (fun u₂ ↦ g4Linearized a c d (s₁, u₂)) (2 * b₁ * s₂ + b₁ * c) s₂ :=
    fun s₁ s₂ ↦ by
      have h1 := (((hasDerivAt_const s₂ (tildeFA2 a (-1, 1))).add
            ((hasDerivAt_pow 2 s₂).const_mul b₁)).add
          ((((hasDerivAt_id s₂).const_mul c).add
            (hasDerivAt_const s₂ (d * s₁ - c * d))).const_mul b₁)).congr_deriv
          (show 0 + b₁ * ((2 : ℕ) * s₂ ^ (2 - 1)) + b₁ * (c * 1 + 0) =
            2 * b₁ * s₂ + b₁ * c by norm_num; ring)
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
        simp only [Pi.add_apply, id_eq]; rw [hlin_eq]; ring)
  have hd11_eq : iteratedDeriv 2 (fun s₁ ↦ tildeFA2 a (s₁, p.2) - g4Linearized a c d (s₁, p.2))
      p.1 = iteratedDeriv 2 (fun s₁ ↦ tildeFA2 a (s₁, p.2)) p.1 := by
    have hc1 : ContDiffAt ℝ 2 (fun s₁ ↦ tildeFA2 a (s₁, p.2)) p.1 :=
      (((contDiff_tildeFA2 ha0).comp (contDiff_id.prodMk contDiff_const)).contDiffAt).of_le
        (by simp)
    have hc2 : ContDiffAt ℝ 2 (fun s₁ ↦ g4Linearized a c d (s₁, p.2)) p.1 := by
      simp only [hlin_eq]; fun_prop
    have hsub := iteratedDeriv_fun_sub hc1 hc2
    change iteratedDeriv 2 (fun s₁ ↦ tildeFA2 a (s₁, p.2) - g4Linearized a c d (s₁, p.2)) p.1 = _
      at hsub
    have h0 : iteratedDeriv 2 (fun s₁ ↦ g4Linearized a c d (s₁, p.2)) p.1 = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        funext fun u ↦ (hd_lin1 u p.2).deriv, deriv_const]
    rw [hsub, h0, sub_zero]
  have hd22_eq : iteratedDeriv 2 (fun s₂ ↦ tildeFA2 a (p.1, s₂) - g4Linearized a c d (p.1, s₂))
      p.2 = iteratedDeriv 2 (fun s₂ ↦ tildeFA2 a (p.1, s₂)) p.2 - 2 * b₁ := by
    have hc1 : ContDiffAt ℝ 2 (fun s₂ ↦ tildeFA2 a (p.1, s₂)) p.2 :=
      (((contDiff_tildeFA2 ha0).comp (contDiff_const.prodMk contDiff_id)).contDiffAt).of_le
        (by simp)
    have hc2 : ContDiffAt ℝ 2 (fun s₂ ↦ g4Linearized a c d (p.1, s₂)) p.2 := by
      simp only [hlin_eq]; fun_prop
    have hsub := iteratedDeriv_fun_sub hc1 hc2
    change iteratedDeriv 2 (fun s₂ ↦ tildeFA2 a (p.1, s₂) - g4Linearized a c d (p.1, s₂)) p.2 = _
      at hsub
    have h2b : iteratedDeriv 2 (fun s₂ ↦ g4Linearized a c d (p.1, s₂)) p.2 = 2 * b₁ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun u ↦ (hd_lin2 p.1 u).deriv]
      exact (((hasDerivAt_id p.2).const_mul (2 * b₁)).add (hasDerivAt_const p.2 (b₁ * c))
        |>.congr_deriv (by ring)).deriv
    rw [hsub, h2b]
  have hd12_eq : deriv (fun s₂ ↦ deriv
      (fun s₁ ↦ tildeFA2 a (s₁, s₂) - g4Linearized a c d (s₁, s₂)) p.1) p.2 =
      deriv (fun s₂ ↦ deriv (fun s₁ ↦ tildeFA2 a (s₁, s₂)) p.1) p.2 := by
    have hinner : ∀ s₂, deriv (fun s₁ ↦ tildeFA2 a (s₁, s₂) - g4Linearized a c d (s₁, s₂)) p.1 =
        deriv (fun s₁ ↦ tildeFA2 a (s₁, s₂)) p.1 - b₁ * d := fun s₂ ↦ by
      have hdF : DifferentiableAt ℝ (fun s₁ ↦ tildeFA2 a (s₁, s₂)) p.1 :=
        ((contDiff_tildeFA2 ha0).comp (contDiff_id.prodMk contDiff_const)).differentiable
          (by simp) p.1
      exact (hdF.hasDerivAt.sub (hd_lin1 p.1 s₂)).deriv
    rw [funext hinner, deriv_sub_const]
  obtain ⟨hF11, hF22, hF12⟩ := tildeFA2_second_partials ha0 p
  rw [hessianDet_def, hd11_eq, hd22_eq, hd12_eq, hF11, hF22, hF12]
  set A₁ := f1Large a p.1; set B₁ := f1Large a (-p.1)
  set A₂ := f2Large a p.2; set B₂ := f2Large a (-p.2)
  set A₁' := deriv (f1Large a) p.1; set B₁' := deriv (f1Large a) (-p.1)
  set A₂' := deriv (f2Large a) p.2; set B₂' := deriv (f2Large a) (-p.2)
  set A₁'' := iteratedDeriv 2 (f1Large a) p.1; set B₁'' := iteratedDeriv 2 (f1Large a) (-p.1)
  set A₂'' := iteratedDeriv 2 (f2Large a) p.2; set B₂'' := iteratedDeriv 2 (f2Large a) (-p.2)
  have hp1_all : p.1 ∈ Icc (-1 : ℝ) 1 := ⟨hp1.1, by linarith [hp1.2]⟩
  have hnp1_all : -p.1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hp1.2], by linarith [hp1.1]⟩
  have hp2_all : p.2 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hp2.1], hp2.2⟩
  have hnp2_all : -p.2 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hp2.2], by linarith [hp2.1]⟩
  have hA1_pos : 0 < A₁ := f1Large_pos ha0 hp1_all.1
  have hB1_pos : 0 < B₁ := f1Large_pos ha0 hnp1_all.1
  have hA2_pos : 0 < A₂ := f2Large_pos ha0 hp2_all.1
  have hB2_pos : 0 < B₂ := f2Large_pos ha0 hnp2_all.1
  have hA1p_pos : 0 < A₁' := deriv_f1Large_pos ha0 hp1_all
  have hB1p_pos : 0 < B₁' := deriv_f1Large_pos ha0 hnp1_all
  have hA2p_pos : 0 < A₂' := by
    dsimp [A₂']; rw [f2Large_eq_f1Large_fun]; exact deriv_f1Large_pos h3a0 hp2_all
  have hB2p_pos : 0 < B₂' := by
    dsimp [B₂']; rw [f2Large_eq_f1Large_fun]; exact deriv_f1Large_pos h3a0 hnp2_all
  have hA1pp_pos : 0 < A₁'' := iteratedDeriv_f1Large_pos ha0 2 hp1_all
  have hB1pp_pos : 0 < B₁'' := iteratedDeriv_f1Large_pos ha0 2 hnp1_all
  have hA2pp_pos : 0 < A₂'' := by
    dsimp [A₂'']; rw [f2Large_eq_f1Large_fun]; exact iteratedDeriv_f1Large_pos h3a0 2 hp2_all
  have hB2pp_pos : 0 < B₂'' := by
    dsimp [B₂'']; rw [f2Large_eq_f1Large_fun]; exact iteratedDeriv_f1Large_pos h3a0 2 hnp2_all
  have hlc_A1 : A₁ * A₁'' < A₁' ^ 2 := f1Large_mul_second_deriv_lt_sq_deriv ha0 hp1_all
  have hlc_B1 : B₁ * B₁'' < B₁' ^ 2 := f1Large_mul_second_deriv_lt_sq_deriv ha0 hnp1_all
  have hlc_A2 : A₂ * A₂'' < A₂' ^ 2 := by
    dsimp [A₂, A₂'', A₂']; rw [f2Large_eq_f1Large_fun]
    exact f1Large_mul_second_deriv_lt_sq_deriv h3a0 hp2_all
  have hlc_B2 : B₂ * B₂'' < B₂' ^ 2 := by
    dsimp [B₂, B₂'', B₂']; rw [f2Large_eq_f1Large_fun]
    exact f1Large_mul_second_deriv_lt_sq_deriv h3a0 hnp2_all
  have hterm1 : A₁'' * A₁ * A₂'' * A₂ - A₁' ^ 2 * A₂' ^ 2 < 0 := by
    have hm := mul_lt_mul'' hlc_A1 hlc_A2 (mul_pos hA1_pos hA1pp_pos).le
      (mul_pos hA2_pos hA2pp_pos).le
    linarith
  have hterm2 : B₁'' * B₁ * B₂'' * B₂ - B₁' ^ 2 * B₂' ^ 2 < 0 := by
    have hm := mul_lt_mul'' hlc_B1 hlc_B2 (mul_pos hB1_pos hB1pp_pos).le
      (mul_pos hB2_pos hB2pp_pos).le
    linarith
  have hB1_lt : B₁ < 1 + epsLarge := by
    have hm : StrictMonoOn (f1Large a) (Icc (-1) 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) (contDiff_f1Large ha0).continuous.continuousOn
        fun s hs ↦ deriv_f1Large_pos ha0 (interior_subset hs)
    exact lt_of_le_of_lt (hm.monotoneOn hnp1_all ⟨by norm_num, le_rfl⟩ hnp1_all.2)
      (f1Large_one_bounds ha96).2
  have hB2pp_le : B₂'' ≤ iteratedDeriv 2 (f2Large a) (-1 / 2) := by
    have hcd2 : Continuous (iteratedDeriv 2 (f2Large a)) := by
      rw [iteratedDeriv_eq_iterate]
      exact (((contDiff_f2Large ha0).of_le (le_top : ((⊤ : ℕ∞) : WithTop ℕ∞) ≤ ⊤)).iterate_deriv
        2).continuous
    have hm : StrictMonoOn (iteratedDeriv 2 (f2Large a)) (Icc (-1) 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hcd2.continuousOn fun s hs ↦ by
        rw [← iteratedDeriv_succ, f2Large_eq_f1Large_fun]
        exact iteratedDeriv_f1Large_pos h3a0 3 (interior_subset hs)
    exact hm.monotoneOn hnp2_all ⟨by norm_num, by norm_num⟩ (by linarith [hp2.1])
  obtain ⟨hbL_pos, hbL, -⟩ := b1FourLarge_bounds ha
  have hb₁_pos : 0 < b₁ := lt_trans hbL_pos hbL
  have hB1B2pp_lt : B₁ * B₂'' < 2 * b₁ := by
    have hd2_ub := (iteratedDeriv_two_f2Large_bounds ha96).2
    have h1 : B₂'' ≤ (4 * a / Real.pi ^ 2) * Real.exp (-a / 4) * (27 / 20 : ℝ) := by
      have hpos_pi : 0 < Real.pi / (3 * Real.sqrt 3) := by positivity
      have hexp_sp : Real.exp (-a / 3) = Real.exp (-a / 4) * Real.exp (-a / 12) := by
        rw [← Real.exp_add]; congr 1; ring
      have hlin_le : Real.exp (-a / 12) * (1 / 2 - Real.pi / (3 * Real.sqrt 3) + a / 3) ≤
          27 / 20 := by
        have hstep1 : Real.exp (-a / 12) * (1 / 2 - Real.pi / (3 * Real.sqrt 3) + a / 3) ≤
            (1 / 2 + a / 3) * Real.exp (-a / 12) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        exact le_trans hstep1 (le_trans (linear_mul_exp_twelfth_antitone ha)
          (by linarith [exp_neg_seven_fourths_enclosure.2]))
      calc B₂'' ≤ (4 * a / Real.pi ^ 2) * Real.exp (-a / 3) *
              (1 / 2 - Real.pi / (3 * Real.sqrt 3) + a / 3) := le_trans hB2pp_le hd2_ub
        _ = (4 * a / Real.pi ^ 2) * Real.exp (-a / 4) *
              (Real.exp (-a / 12) * (1 / 2 - Real.pi / (3 * Real.sqrt 3) + a / 3)) := by
            rw [hexp_sp]; ring
        _ ≤ (4 * a / Real.pi ^ 2) * Real.exp (-a / 4) * (27 / 20 : ℝ) :=
            mul_le_mul_of_nonneg_left hlin_le (by positivity)
    have hprod : B₁ * B₂'' <
        (1 + epsLarge) * ((4 * a / Real.pi ^ 2) * Real.exp (-a / 4) * (27 / 20 : ℝ)) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hB1_lt hB2pp_pos)
        (mul_le_mul_of_nonneg_left h1 (by rw [epsLarge_def]; positivity))
    have hcmp : (1 + epsLarge) * ((4 * a / Real.pi ^ 2) * Real.exp (-a / 4) * (27 / 20 : ℝ)) <
        2 * b1FourLargeLower a := by
      rw [b1FourLargeLower_def,
        show (1 + epsLarge) * ((4 * a / Real.pi ^ 2) * Real.exp (-a / 4) * (27 / 20 : ℝ)) =
          (a * Real.exp (-a / 4) / Real.pi ^ 2) * ((27 / 5 : ℝ) * (1 + epsLarge)) by ring,
        show 2 * (3 * (2 - 4 * epsLarge) * a * Real.exp (-a / 4) / (2 * Real.pi ^ 2)) =
          (a * Real.exp (-a / 4) / Real.pi ^ 2) * (3 * (2 - 4 * epsLarge)) by ring]
      exact mul_lt_mul_of_pos_left (by rw [epsLarge_def]; norm_num) (by positivity)
    exact lt_trans (lt_trans hprod hcmp) (mul_lt_mul_of_pos_left hbL two_pos)
  have hterm3 : A₁'' * A₂ * (B₁ * B₂'' - 2 * b₁) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hA1pp_pos hA2_pos) (by linarith)
  have hB1pp_A1 : B₁'' * A₁ < A₁' * B₁' := by
    have hanti := strictAntiOn_logDeriv_f1Large ha0 hp1_all hnp1_all (by linarith)
    dsimp only at hanti
    have hcross : B₁' * A₁ < A₁' * B₁ := (div_lt_div_iff₀ hB1_pos hA1_pos).mp hanti
    have h1 : B₁ * (B₁'' * A₁) < B₁' ^ 2 * A₁ := by
      have hm := mul_lt_mul_of_pos_right hlc_B1 hA1_pos
      linarith
    have h2 : B₁' ^ 2 * A₁ < B₁ * (A₁' * B₁') := by
      calc B₁' ^ 2 * A₁ = B₁' * (B₁' * A₁) := by ring
        _ < B₁' * (A₁' * B₁) := mul_lt_mul_of_pos_left hcross hB1p_pos
        _ = B₁ * (A₁' * B₁') := by ring
    exact lt_of_mul_lt_mul_left (lt_trans h1 h2) hB1_pos.le
  have hA2pp_B2 : A₂'' * B₂ < A₂' * B₂' := by
    have hanti := strictAntiOn_logDeriv_f1Large h3a0 hnp2_all hp2_all (by linarith [hp2.1])
    dsimp only at hanti
    simp only [← f2Large_eq_f1Large_fun] at hanti
    have hcross : A₂' * B₂ < B₂' * A₂ := (div_lt_div_iff₀ hA2_pos hB2_pos).mp hanti
    have h1 : A₂ * (A₂'' * B₂) < A₂' ^ 2 * B₂ := by
      have hm := mul_lt_mul_of_pos_right hlc_A2 hB2_pos
      linarith
    have h2 : A₂' ^ 2 * B₂ < A₂ * (A₂' * B₂') := by
      calc A₂' ^ 2 * B₂ = A₂' * (A₂' * B₂) := by ring
        _ < A₂' * (B₂' * A₂) := mul_lt_mul_of_pos_left hcross hA2p_pos
        _ = A₂ * (A₂' * B₂') := by ring
    exact lt_of_mul_lt_mul_left (lt_trans h1 h2) hA2_pos.le
  have hterm4 : B₁'' * B₂ * A₁ * A₂'' - 2 * A₁' * A₂' * B₁' * B₂' < 0 := by
    have hm := mul_lt_mul'' hB1pp_A1 hA2pp_B2 (mul_pos hB1pp_pos hA1_pos).le
      (mul_pos hA2pp_pos hB2_pos).le
    have hpos_p : 0 < A₁' * A₂' * B₁' * B₂' :=
      mul_pos (mul_pos (mul_pos hA1p_pos hA2p_pos) hB1p_pos) hB2p_pos
    linarith [show B₁'' * A₁ * (A₂'' * B₂) = B₁'' * B₂ * A₁ * A₂'' by ring,
      show A₁' * B₁' * (A₂' * B₂') = A₁' * A₂' * B₁' * B₂' by ring]
  have hterm5 : 0 < 2 * b₁ * B₁'' * B₂ :=
    mul_pos (mul_pos (mul_pos two_pos hb₁_pos) hB1pp_pos) hB2_pos
  have hident :
      (A₁'' * A₂ + B₁'' * B₂) * (A₁ * A₂'' + B₁ * B₂'' - 2 * b₁) -
        (A₁' * A₂' + B₁' * B₂') ^ 2 =
      (A₁'' * A₁ * A₂'' * A₂ - A₁' ^ 2 * A₂' ^ 2) +
        (B₁'' * B₁ * B₂'' * B₂ - B₁' ^ 2 * B₂' ^ 2) +
        A₁'' * A₂ * (B₁ * B₂'' - 2 * b₁) +
        (B₁'' * B₂ * A₁ * A₂'' - 2 * A₁' * A₂' * B₁' * B₂') -
        2 * b₁ * B₁'' * B₂ := by ring
  rw [hident]
  linarith

end Papers.arxiv_2307_15822
