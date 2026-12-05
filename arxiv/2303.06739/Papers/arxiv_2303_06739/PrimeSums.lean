/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Wenqiang Xu, Daodao Yang, "Extreme
   values of Dirichlet polynomials with multiplicative coefficients", arXiv:2303.06739 (v1),
   https://arxiv.org/abs/2303.06739. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.ChebyshevDyadic
public import PaperLib.NumberTheory.EulerProduct.HarmonicInterval

import Mathlib.NumberTheory.Chebyshev

/-!
# Quantitative Prime-Sum Bounds and Resonance Parameter Asymptotics

This module establishes quantitative bounds under standard Lean axioms for prime sums over the
real-endpoint prime interval `Nat.primesInRealIcc A B`, together with asymptotic limits and
dominance inequalities for the Xu–Yang resonance parameters
$\lambda(X) = \sqrt{\log X \cdot \log\log X}$ and $\alpha(X) = (\log \lambda(X))^{-3}$.

## Main declarations

- `Papers.arxiv_2303_06739.abs_sum_primesInRealIcc_one_div_mul_log_sub_le`: Abel summation bound
  for $\sum_{A \le p \le B} (p \log p)^{-1} - ((\log A)^{-1} - (\log B)^{-1})$ with explicit error
  $22 / (\log A)^2$ for $2 \le A \le B$.
- `Papers.arxiv_2303_06739.abs_sum_primesInRealIcc_one_div_sub_log_div_le`: interval prime
  reciprocal bound for $\sum_{A \le p \le B} p^{-1} - \log(\log B / \log A)$ with explicit error
  $31 / \log A$ for $2 \le A \le B$.
- `Papers.arxiv_2303_06739.sum_primesInRealIcc_inv_sq_mul_log_sq_le`: prime reciprocal
  square-logarithm tail bound $\sum_{A \le p \le B} (p^2 (\log p)^2)^{-1} \le 10 / (A (\log A)^3)$
  for $4 \le A \le B$.
- `Papers.arxiv_2303_06739.sum_primesInRealIcc_log_le`: Chebyshev prime-logarithm bound
  $\sum_{A \le p \le B} \log p \le (\log 4) B$ for $0 \le B$.
- `Papers.arxiv_2303_06739.tendsto_sqrt_log_mul_log_log_atTop`,
  `Papers.arxiv_2303_06739.tendsto_log_sqrt_log_mul_log_log_div`,
  `Papers.arxiv_2303_06739.tendsto_lambda_div_log_lambda_div_sqrt`,
  `Papers.arxiv_2303_06739.eventually_three_mul_lambda_mul_log_log_lt_log`,
  `Papers.arxiv_2303_06739.eventually_alpha_log_sub_primes_excess_ge`: asymptotic limits and
  eventual dominance inequalities for the Xu–Yang parameters $\lambda$ and $\alpha$.

## Source correspondence

`main.tex`:
- Resonator parameter definitions and Hough-style prime-sum estimates (`\label{lem: main}`, and
  surrounding parameter setup).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_06739

open Filter Finset MeasureTheory
open scoped Topology

/-! ### Prime-Interval Splitting and Endpoint Helpers -/

private lemma sum_primesInRealIcc_eq_sum_Ioc_filter_add {A B : ℝ} (hA0 : 0 ≤ A) (hAB : A ≤ B)
    (g : ℕ → ℝ) :
    ∑ p ∈ Nat.primesInRealIcc A B, g p =
      (∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime, g p) +
        if (⌊A⌋₊ : ℝ) = A ∧ ⌊A⌋₊.Prime then g ⌊A⌋₊ else 0 := by
  have hB0 : 0 ≤ B := hA0.trans hAB
  by_cases hA_eq : (⌊A⌋₊ : ℝ) = A ∧ ⌊A⌋₊.Prime
  · have hset : Nat.primesInRealIcc A B =
        insert ⌊A⌋₊ ((Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime) := by
      ext p
      simp only [Nat.mem_primesInRealIcc, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨hAp, hpB, hp⟩
        have hle : ⌊A⌋₊ ≤ p := by exact_mod_cast hA_eq.1.symm ▸ hAp
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨hlt, (Nat.le_floor_iff hB0).mpr hpB⟩, hp⟩
      · rintro (rfl | ⟨⟨hlt, hpB⟩, hp⟩)
        · exact ⟨hA_eq.1.ge, hA_eq.1.symm ▸ hAB, hA_eq.2⟩
        · exact ⟨(hA_eq.1.symm ▸ (Nat.cast_le.mpr hlt.le)),
            (Nat.le_floor_iff hB0).mp hpB, hp⟩
    have hnot : ⌊A⌋₊ ∉ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime := by
      simp only [Finset.mem_filter, Finset.mem_Ioc, lt_self_iff_false, false_and, not_false_eq_true]
    rw [hset, Finset.sum_insert hnot, ite_eq_left hA_eq, add_comm]
  · have hset : Nat.primesInRealIcc A B = (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime := by
      ext p
      simp only [Nat.mem_primesInRealIcc, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨hAp, hpB, hp⟩
        have hle : ⌊A⌋₊ ≤ p := Nat.cast_le.mp ((Nat.floor_le hA0).trans hAp)
        have hne : p ≠ ⌊A⌋₊ := by
          rintro rfl
          apply hA_eq
          exact ⟨le_antisymm (Nat.floor_le hA0) hAp, hp⟩
        exact ⟨⟨lt_of_le_of_ne hle hne.symm, (Nat.le_floor_iff hB0).mpr hpB⟩, hp⟩
      · rintro ⟨⟨hlt, hpB⟩, hp⟩
        have hAp : A ≤ (p : ℝ) :=
          (Nat.lt_floor_add_one A).le.trans (by exact_mod_cast Nat.succ_le_of_lt hlt)
        exact ⟨hAp, (Nat.le_floor_iff hB0).mp hpB, hp⟩
    rw [hset, ite_eq_right hA_eq, add_zero]

private lemma sdiff_filter_Icc_one_prime_eq_Ioc_filter (a b : ℕ) :
    (Finset.Icc 1 b).filter Nat.Prime \ (Finset.Icc 1 a).filter Nat.Prime =
      (Finset.Ioc a b).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨⟨_, hpb⟩, hp⟩, hna⟩
    refine ⟨⟨?_, hpb⟩, hp⟩
    by_contra! hpa
    exact hna ⟨⟨hp.one_le, hpa⟩, hp⟩
  · rintro ⟨⟨hap, hpb⟩, hp⟩
    exact ⟨⟨⟨hp.one_le, hpb⟩, hp⟩, fun ⟨⟨_, hpa⟩, _⟩ ↦ by omega⟩

private lemma log_lt_self_of_two_le {x : ℝ} (hx : 2 ≤ x) : Real.log x < x := by
  have hx0 : 0 < x := zero_lt_two.trans_le hx
  linarith [Real.log_le_sub_one_of_pos hx0]

/-! ### Quantitative Prime-Sum Bounds over `Nat.primesInRealIcc` -/

private lemma abel_primes_Ioc_integral_err_le {A B : ℝ} (hA : 2 ≤ A) (hAB : A ≤ B)
    (S : ℝ → ℝ) (w : ℝ → ℝ)
    (hS_eq : ∀ t : ℝ, S t = ∑ p ∈ Nat.primesLE ⌊t⌋₊, Real.log (p : ℝ) / (p : ℝ))
    (hw_def : ∀ t : ℝ, w t = 2 * (t⁻¹ / Real.log t ^ 3))
    (hf_deriv : ∀ t ∈ Set.Icc A B, HasDerivAt (fun u : ℝ ↦ (Real.log u ^ 2)⁻¹) (-w t) t)
    (hw_cont : ContinuousOn w (Set.Icc A B))
    (hint2 : IntegrableOn (fun t : ℝ ↦ (S t - Real.log t) * w t) (Set.Ioc A B)) :
    |∫ t in Set.Ioc A B, (S t - Real.log t) * w t| ≤ 7 / (Real.log A) ^ 2 := by
  have hw_int_Ioc : IntegrableOn (fun t : ℝ ↦ 7 * w t) (Set.Ioc A B) :=
    (hw_cont.const_mul 7).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h_abs_int : (∫ t in Set.Ioc A B, ‖(S t - Real.log t) * w t‖) ≤
      ∫ t in Set.Ioc A B, 7 * w t := by
    refine setIntegral_mono_on hint2.norm hw_int_Ioc measurableSet_Ioc fun t ht ↦ ?_
    have ht2 : 2 ≤ t := hA.trans ht.1.le
    have hwt_nn : 0 ≤ w t := by
      have ht0 : 0 < t := zero_lt_two.trans_le ht2
      have hlogt : 0 < Real.log t := Real.log_pos (one_lt_two.trans_le ht2)
      rw [hw_def]; positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hwt_nn, hS_eq]
    exact mul_le_mul_of_nonneg_right (EulerProduct.abs_sum_primesLE_log_div_sub_log_le ht2) hwt_nn
  have hw_eval : ∫ t in Set.Ioc A B, 7 * w t =
      7 * ((Real.log A ^ 2)⁻¹ - (Real.log B ^ 2)⁻¹) := by
    rw [← intervalIntegral.integral_of_le hAB, intervalIntegral.integral_const_mul]
    have h_ftc : ∫ t in A..B, w t = -(Real.log B ^ 2)⁻¹ - -(Real.log A ^ 2)⁻¹ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦ -(Real.log u ^ 2)⁻¹)
        (fun t ht ↦ ?_) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hAB).mpr
          (hw_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self))
      rw [Set.uIcc_of_le hAB] at ht
      have hd := (hf_deriv t ht).neg
      rwa [neg_neg] at hd
    linarith
  have h_sub_le : 7 * ((Real.log A ^ 2)⁻¹ - (Real.log B ^ 2)⁻¹) ≤ 7 / (Real.log A) ^ 2 := by
    have hnonneg : 0 ≤ (Real.log B ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
    rw [div_eq_mul_inv]; linarith
  calc |∫ t in Set.Ioc A B, (S t - Real.log t) * w t|
      = ‖∫ t in Set.Ioc A B, (S t - Real.log t) * w t‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in Set.Ioc A B, ‖(S t - Real.log t) * w t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioc A B, 7 * w t := h_abs_int
    _ = 7 * ((Real.log A ^ 2)⁻¹ - (Real.log B ^ 2)⁻¹) := hw_eval
    _ ≤ 7 / (Real.log A) ^ 2 := h_sub_le

private lemma abel_primes_Ioc_sub_log_le {A B : ℝ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    |∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime, ((p : ℝ) * Real.log (p : ℝ))⁻¹ -
      ((Real.log A)⁻¹ - (Real.log B)⁻¹)| ≤ 21 / (Real.log A) ^ 2 := by
  have hA0 : 0 < A := zero_lt_two.trans_le hA
  have hB : 2 ≤ B := hA.trans hAB
  have hlogA : 0 < Real.log A := Real.log_pos (one_lt_two.trans_le hA)
  have hlogB : 0 < Real.log B := Real.log_pos (one_lt_two.trans_le hB)
  have hlogAB : Real.log A ≤ Real.log B := Real.log_le_log hA0 hAB
  let c : ℕ → ℝ := fun n ↦ if n.Prime then Real.log (n : ℝ) / (n : ℝ) else 0
  let S : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k
  let f : ℝ → ℝ := fun t ↦ (Real.log t ^ 2)⁻¹
  let w : ℝ → ℝ := fun t ↦ 2 * (t⁻¹ / Real.log t ^ 3)
  have hS_eq (t : ℝ) : S t = ∑ p ∈ Nat.primesLE ⌊t⌋₊, Real.log (p : ℝ) / (p : ℝ) := by
    simp only [S, c, Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
  have hf_deriv : ∀ t ∈ Set.Icc A B, HasDerivAt f (-w t) t := by
    intro t ht
    have ht2 : 2 ≤ t := hA.trans ht.1
    have ht0 : 0 < t := zero_lt_two.trans_le ht2
    have hlogt : 0 < Real.log t := Real.log_pos (one_lt_two.trans_le ht2)
    have hsq : HasDerivAt (fun u : ℝ ↦ Real.log u ^ 2) (2 * Real.log t ^ 1 * t⁻¹) t :=
      (Real.hasDerivAt_log ht0.ne').pow 2
    refine (hsq.inv (pow_pos hlogt 2).ne').congr_deriv ?_
    have ht_ne : t ≠ 0 := ht0.ne'
    have hlog_ne : Real.log t ≠ 0 := hlogt.ne'
    simp only [w]; field_simp
  have hw_cont : ContinuousOn w (Set.Icc A B) := by
    refine continuousOn_const.mul (ContinuousOn.div
      (continuousOn_inv₀.mono fun t (ht : t ∈ Set.Icc A B) ↦
        (zero_lt_two.trans_le (hA.trans ht.1)).ne')
      ((Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc A B) ↦
        (zero_lt_two.trans_le (hA.trans ht.1)).ne').pow 3)
      fun t ht ↦ (pow_pos (Real.log_pos (one_lt_two.trans_le (hA.trans ht.1))) 3).ne')
  have hf_int : IntegrableOn (deriv f) (Set.Icc A B) :=
    hw_cont.neg.integrableOn_Icc.congr_fun
      (fun t ht ↦ by rw [Pi.neg_apply, (hf_deriv t ht).deriv]) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul c hA0.le hAB
    (fun t ht ↦ (hf_deriv t ht).differentiableAt) hf_int
  have hlhs_eq : ∑ k ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, f k * c k =
      ∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime, ((p : ℝ) * Real.log (p : ℝ))⁻¹ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [f, c]
    split_ifs with hk
    · have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne_zero
      have hlogk : Real.log (k : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hk.one_lt)).ne'
      field_simp
    · ring
  have hg1_cont : ContinuousOn (fun t : ℝ ↦ 2 * (t⁻¹ / Real.log t ^ 2)) (Set.Icc A B) :=
    continuousOn_const.mul (ContinuousOn.div
      (continuousOn_inv₀.mono fun t (ht : t ∈ Set.Icc A B) ↦
        (zero_lt_two.trans_le (hA.trans ht.1)).ne')
      ((Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc A B) ↦
        (zero_lt_two.trans_le (hA.trans ht.1)).ne').pow 2)
      fun t ht ↦ (pow_pos (Real.log_pos (one_lt_two.trans_le (hA.trans ht.1))) 2).ne')
  have hint1 : IntegrableOn (fun t : ℝ ↦ 2 * (t⁻¹ / Real.log t ^ 2)) (Set.Ioc A B) :=
    hg1_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint2 : IntegrableOn (fun t : ℝ ↦ (S t - Real.log t) * w t) (Set.Ioc A B) := by
    have hS_int : IntegrableOn (fun t : ℝ ↦ w t * S t) (Set.Icc A B) :=
      integrableOn_mul_sum_Icc c hA0.le hw_cont.integrableOn_Icc
    have hlog_int : IntegrableOn (fun t : ℝ ↦ w t * Real.log t) (Set.Icc A B) :=
      (hw_cont.mul (Real.continuousOn_log.mono fun t ht ↦
        (zero_lt_two.trans_le (hA.trans ht.1)).ne')).integrableOn_Icc
    refine ((hS_int.sub hlog_int).mono_set Set.Ioc_subset_Icc_self).congr_fun
      (fun t _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioc
  have hint_split : ∫ t in Set.Ioc A B, deriv f t * S t =
      -(∫ t in Set.Ioc A B, 2 * (t⁻¹ / Real.log t ^ 2)) -
        ∫ t in Set.Ioc A B, (S t - Real.log t) * w t := by
    have hcongr : ∫ t in Set.Ioc A B, deriv f t * S t =
        -∫ t in Set.Ioc A B,
          (2 * (t⁻¹ / Real.log t ^ 2) + (S t - Real.log t) * w t) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [(hf_deriv t (Set.Ioc_subset_Icc_self ht)).deriv]
      have ht_ne : t ≠ 0 := (zero_lt_two.trans_le (hA.trans ht.1.le)).ne'
      have hlogt_ne : Real.log t ≠ 0 :=
        (Real.log_pos (one_lt_two.trans_le (hA.trans ht.1.le))).ne'
      simp only [w]; field_simp; ring
    rw [hcongr, integral_add hint1 hint2]; ring
  have hint_main : ∫ t in Set.Ioc A B, 2 * (t⁻¹ / Real.log t ^ 2) =
      2 * ((Real.log A)⁻¹ - (Real.log B)⁻¹) := by
    rw [← intervalIntegral.integral_of_le hAB, intervalIntegral.integral_const_mul,
      integral_inv_div_log_sq (one_lt_two.trans_le hA) (one_lt_two.trans_le hB)]
  have h_identity : ∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime, ((p : ℝ) * Real.log (p : ℝ))⁻¹ -
      ((Real.log A)⁻¹ - (Real.log B)⁻¹) =
      f B * (S B - Real.log B) - f A * (S A - Real.log A) +
        ∫ t in Set.Ioc A B, (S t - Real.log t) * w t := by
    have hfB_log : f B * Real.log B = (Real.log B)⁻¹ := by simp only [f]; field_simp [hlogB.ne']
    have hfA_log : f A * Real.log A = (Real.log A)⁻¹ := by simp only [f]; field_simp [hlogA.ne']
    change ∑ k ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, f k * c k =
      f B * S B - f A * S A - ∫ t in Set.Ioc A B, deriv f t * S t at habel
    rw [hlhs_eq, hint_split, hint_main] at habel
    linarith [habel, hfB_log, hfA_log]
  have herr_B : |f B * (S B - Real.log B)| ≤ 7 / (Real.log A) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), hS_eq]
    have h1 := EulerProduct.abs_sum_primesLE_log_div_sub_log_le hB
    calc f B * |∑ p ∈ Nat.primesLE ⌊B⌋₊, Real.log (p : ℝ) / (p : ℝ) - Real.log B|
        ≤ (Real.log B ^ 2)⁻¹ * 7 := by gcongr
      _ ≤ (Real.log A ^ 2)⁻¹ * 7 := by gcongr
      _ = 7 / (Real.log A) ^ 2 := by ring
  have herr_A : |f A * (S A - Real.log A)| ≤ 7 / (Real.log A) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), hS_eq]
    have h1 := EulerProduct.abs_sum_primesLE_log_div_sub_log_le hA
    calc f A * |∑ p ∈ Nat.primesLE ⌊A⌋₊, Real.log (p : ℝ) / (p : ℝ) - Real.log A|
        ≤ (Real.log A ^ 2)⁻¹ * 7 := by gcongr
      _ = 7 / (Real.log A) ^ 2 := by ring
  have hint_err : |∫ t in Set.Ioc A B, (S t - Real.log t) * w t| ≤ 7 / (Real.log A) ^ 2 :=
    abel_primes_Ioc_integral_err_le hA hAB S w hS_eq (fun _ ↦ rfl) hf_deriv hw_cont hint2
  rw [h_identity]
  calc |f B * (S B - Real.log B) - f A * (S A - Real.log A) +
        ∫ t in Set.Ioc A B, (S t - Real.log t) * w t|
      ≤ |f B * (S B - Real.log B) - f A * (S A - Real.log A)| +
        |∫ t in Set.Ioc A B, (S t - Real.log t) * w t| := abs_add_le _ _
    _ ≤ (|f B * (S B - Real.log B)| + |f A * (S A - Real.log A)|) +
        |∫ t in Set.Ioc A B, (S t - Real.log t) * w t| := add_le_add (abs_sub _ _) le_rfl
    _ ≤ (7 / (Real.log A) ^ 2 + 7 / (Real.log A) ^ 2) + 7 / (Real.log A) ^ 2 := by gcongr
    _ = 21 / (Real.log A) ^ 2 := by ring

/-- Quantitative Abel summation estimate for $\sum_{A \le p \le B} (p \log p)^{-1}$: for all real
numbers $2 \le A \le B$,
$$\left|\sum_{p \in [A, B]} \frac{1}{p \log p}
    - \left(\frac{1}{\log A} - \frac{1}{\log B}\right)\right|
  \le \frac{22}{(\log A)^2}.$$ -/
theorem abs_sum_primesInRealIcc_one_div_mul_log_sub_le {A B : ℝ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    |∑ p ∈ Nat.primesInRealIcc A B, ((p : ℝ) * Real.log (p : ℝ))⁻¹ -
      ((Real.log A)⁻¹ - (Real.log B)⁻¹)| ≤ 22 / (Real.log A) ^ 2 := by
  have hA0 : 0 < A := zero_lt_two.trans_le hA
  have hlogA : 0 < Real.log A := Real.log_pos (one_lt_two.trans_le hA)
  have hextra :
      |(if (⌊A⌋₊ : ℝ) = A ∧ ⌊A⌋₊.Prime then ((⌊A⌋₊ : ℝ) * Real.log (⌊A⌋₊ : ℝ))⁻¹ else 0)| ≤
        1 / (Real.log A) ^ 2 := by
    split_ifs with hA_int
    · rw [hA_int.1, abs_of_nonneg (inv_nonneg.mpr (mul_nonneg hA0.le hlogA.le)), one_div]
      refine inv_anti₀ (sq_pos_of_pos hlogA) ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (log_lt_self_of_two_le hA).le hlogA.le
    · rw [abs_zero]; positivity
  rw [sum_primesInRealIcc_eq_sum_Ioc_filter_add hA0.le hAB]
  have hsplit_sum :
      ((∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime, ((p : ℝ) * Real.log (p : ℝ))⁻¹) +
          (if (⌊A⌋₊ : ℝ) = A ∧ ⌊A⌋₊.Prime then ((⌊A⌋₊ : ℝ) * Real.log (⌊A⌋₊ : ℝ))⁻¹ else 0)) -
        ((Real.log A)⁻¹ - (Real.log B)⁻¹) =
      (∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime, ((p : ℝ) * Real.log (p : ℝ))⁻¹ -
          ((Real.log A)⁻¹ - (Real.log B)⁻¹)) +
        (if (⌊A⌋₊ : ℝ) = A ∧ ⌊A⌋₊.Prime then ((⌊A⌋₊ : ℝ) * Real.log (⌊A⌋₊ : ℝ))⁻¹ else 0) := by
    ring
  rw [hsplit_sum]
  calc |∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime, ((p : ℝ) * Real.log (p : ℝ))⁻¹ -
          ((Real.log A)⁻¹ - (Real.log B)⁻¹) +
        (if (⌊A⌋₊ : ℝ) = A ∧ ⌊A⌋₊.Prime then ((⌊A⌋₊ : ℝ) * Real.log (⌊A⌋₊ : ℝ))⁻¹ else 0)|
      ≤ |∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime, ((p : ℝ) * Real.log (p : ℝ))⁻¹ -
          ((Real.log A)⁻¹ - (Real.log B)⁻¹)| +
        |if (⌊A⌋₊ : ℝ) = A ∧ ⌊A⌋₊.Prime then ((⌊A⌋₊ : ℝ) * Real.log (⌊A⌋₊ : ℝ))⁻¹ else 0| :=
          abs_add_le _ _
    _ ≤ 21 / (Real.log A) ^ 2 + 1 / (Real.log A) ^ 2 :=
        add_le_add (abel_primes_Ioc_sub_log_le hA hAB) hextra
    _ = 22 / (Real.log A) ^ 2 := by ring

/-- Quantitative interval prime reciprocal estimate over `Nat.primesInRealIcc`: for all real
numbers $2 \le A \le B$,
$$\left|\sum_{p \in [A, B]} \frac{1}{p} - \log\frac{\log B}{\log A}\right|
  \le \frac{31}{\log A}.$$ -/
theorem abs_sum_primesInRealIcc_one_div_sub_log_div_le {A B : ℝ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    |∑ p ∈ Nat.primesInRealIcc A B, (p : ℝ)⁻¹ - Real.log (Real.log B / Real.log A)| ≤
      31 / Real.log A := by
  have hA0 : 0 ≤ A := zero_le_two.trans hA
  have hlogA : 0 < Real.log A := Real.log_pos (one_lt_two.trans_le hA)
  have h_euler := EulerProduct.abs_sum_sdiff_prime_one_div_sub_log_div_le hA hAB
  rw [sdiff_filter_Icc_one_prime_eq_Ioc_filter] at h_euler
  have h_sum_eq : (∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime, (1 / (p : ℝ))) =
      ∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ :=
    Finset.sum_congr rfl fun _ _ ↦ one_div _
  rw [h_sum_eq] at h_euler
  have hextra : |(if (⌊A⌋₊ : ℝ) = A ∧ ⌊A⌋₊.Prime then (⌊A⌋₊ : ℝ)⁻¹ else 0)| ≤
      1 / Real.log A := by
    split_ifs with hA_int
    · rw [hA_int.1, abs_of_nonneg (inv_nonneg.mpr hA0), one_div]
      exact inv_anti₀ hlogA (log_lt_self_of_two_le hA).le
    · rw [abs_zero]
      positivity
  rw [sum_primesInRealIcc_eq_sum_Ioc_filter_add hA0 hAB]
  have hsplit : ((∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime, (p : ℝ)⁻¹) +
        (if (⌊A⌋₊ : ℝ) = A ∧ ⌊A⌋₊.Prime then (⌊A⌋₊ : ℝ)⁻¹ else 0)) -
      Real.log (Real.log B / Real.log A) =
      ((∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime, (p : ℝ)⁻¹) -
        Real.log (Real.log B / Real.log A)) +
      (if (⌊A⌋₊ : ℝ) = A ∧ ⌊A⌋₊.Prime then (⌊A⌋₊ : ℝ)⁻¹ else 0) := by ring
  rw [hsplit]
  calc |((∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime, (p : ℝ)⁻¹) -
          Real.log (Real.log B / Real.log A)) +
        (if (⌊A⌋₊ : ℝ) = A ∧ ⌊A⌋₊.Prime then (⌊A⌋₊ : ℝ)⁻¹ else 0)|
      ≤ |(∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime, (p : ℝ)⁻¹) -
          Real.log (Real.log B / Real.log A)| +
        |if (⌊A⌋₊ : ℝ) = A ∧ ⌊A⌋₊.Prime then (⌊A⌋₊ : ℝ)⁻¹ else 0| := abs_add_le _ _
    _ ≤ 30 / Real.log A + 1 / Real.log A := add_le_add h_euler hextra
    _ = 31 / Real.log A := by ring

/-- Quantitative prime reciprocal square-logarithm tail bound over `Nat.primesInRealIcc`: for all
real numbers $4 \le A \le B$,
$$\sum_{p \in [A, B]} \frac{1}{p^2 (\log p)^2} \le \frac{10}{A (\log A)^3}.$$ -/
theorem sum_primesInRealIcc_inv_sq_mul_log_sq_le {A B : ℝ} (hA : 4 ≤ A) (hAB : A ≤ B) :
    ∑ p ∈ Nat.primesInRealIcc A B, ((p : ℝ) ^ 2 * (Real.log (p : ℝ)) ^ 2)⁻¹ ≤
      10 / (A * (Real.log A) ^ 3) := by
  have hA0 : 0 < A := by linarith
  have hx : Real.exp 1 < A := Real.exp_one_lt_three.trans_le (by linarith)
  have hlogA : 0 < Real.log A := Real.log_pos (by linarith)
  have hIoc_step :
      (∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime,
          ((p : ℝ) ^ 2 * (Real.log (p : ℝ)) ^ 2)⁻¹) ≤
        (Real.log A ^ 2)⁻¹ *
          ∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime,
            (if p.Prime ∧ A < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    obtain ⟨hp_Ioc, hp_prime⟩ := Finset.mem_filter.mp hp
    have hfl_lt : ⌊A⌋₊ < p := (Finset.mem_Ioc.mp hp_Ioc).1
    have hAp : A < (p : ℝ) :=
      (Nat.lt_floor_add_one A).trans_le (by exact_mod_cast Nat.succ_le_of_lt hfl_lt)
    rw [ite_eq_left ⟨hp_prime, hAp⟩]
    have hlog_le : Real.log A ≤ Real.log (p : ℝ) := Real.log_le_log hA0 hAp.le
    have hp0 : (0 : ℝ) < (p : ℝ) := hA0.trans hAp
    rw [mul_one_div, div_eq_mul_inv, ← mul_inv]
    refine inv_anti₀ (mul_pos (sq_pos_of_pos hlogA) (sq_pos_of_pos hp0)) ?_
    rw [mul_comm (Real.log A ^ 2)]
    gcongr
  have hsum_tsum :
      (∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime,
          if p.Prime ∧ A < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) ≤
        ∑' p : ℕ, if p.Prime ∧ A < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0 :=
    (EulerProduct.summable_prime_gt_one_div_sq A).sum_le_tsum _
      fun _ _ ↦ by split_ifs <;> positivity
  have htail := hsum_tsum.trans (EulerProduct.tsum_prime_gt_one_div_sq_le hx)
  have hlog4_bound : 4 * Real.log 4 ≤ 9 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith [Real.log_two_lt_d9]
  have hIoc_bound :
      (∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime,
          ((p : ℝ) ^ 2 * (Real.log (p : ℝ)) ^ 2)⁻¹) ≤
        9 / (A * (Real.log A) ^ 3) := by
    calc (∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime,
            ((p : ℝ) ^ 2 * (Real.log (p : ℝ)) ^ 2)⁻¹)
        ≤ (Real.log A ^ 2)⁻¹ * (4 * Real.log 4 / (A * Real.log A)) :=
          hIoc_step.trans (mul_le_mul_of_nonneg_left htail (inv_nonneg.mpr (sq_nonneg _)))
      _ ≤ (Real.log A ^ 2)⁻¹ * (9 / (A * Real.log A)) := by gcongr
      _ = 9 / (A * (Real.log A) ^ 3) := by field_simp [hA0.ne', hlogA.ne']
  have hextra :
      (if (⌊A⌋₊ : ℝ) = A ∧ ⌊A⌋₊.Prime then
          ((⌊A⌋₊ : ℝ) ^ 2 * (Real.log (⌊A⌋₊ : ℝ)) ^ 2)⁻¹ else 0) ≤
        1 / (A * (Real.log A) ^ 3) := by
    split_ifs with hA_int
    · rw [hA_int.1, one_div]
      refine inv_anti₀ (mul_pos hA0 (pow_pos hlogA 3)) ?_
      have hlog_le_A : Real.log A ≤ A := (log_lt_self_of_two_le (by linarith)).le
      calc A * Real.log A ^ 3 = (A * Real.log A) * Real.log A ^ 2 := by ring
        _ ≤ (A * A) * Real.log A ^ 2 := by gcongr
        _ = A ^ 2 * Real.log A ^ 2 := by ring
    · positivity
  rw [sum_primesInRealIcc_eq_sum_Ioc_filter_add hA0.le hAB]
  calc (∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime,
          ((p : ℝ) ^ 2 * (Real.log (p : ℝ)) ^ 2)⁻¹) +
        (if (⌊A⌋₊ : ℝ) = A ∧ ⌊A⌋₊.Prime then
          ((⌊A⌋₊ : ℝ) ^ 2 * (Real.log (⌊A⌋₊ : ℝ)) ^ 2)⁻¹ else 0)
      ≤ 9 / (A * (Real.log A) ^ 3) + 1 / (A * (Real.log A) ^ 3) :=
        add_le_add hIoc_bound hextra
    _ = 10 / (A * (Real.log A) ^ 3) := by ring

/-- Chebyshev prime-logarithm upper bound over `Nat.primesInRealIcc`: for any real numbers
$A$ and $B \ge 0$,
$$\sum_{p \in [A, B]} \log p \le (\log 4) B.$$ -/
theorem sum_primesInRealIcc_log_le {A B : ℝ} (hB : 0 ≤ B) :
    ∑ p ∈ Nat.primesInRealIcc A B, Real.log (p : ℝ) ≤ Real.log 4 * B := by
  rw [Nat.primesInRealIcc_def]
  calc ∑ p ∈ Nat.primesInIcc ⌈A⌉₊ ⌊B⌋₊, Real.log (p : ℝ)
      ≤ ∑ p ∈ Nat.primesLE ⌊B⌋₊, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Nat.primesInIcc_subset_primesLE le_rfl)
          fun p _ _ ↦ Real.log_natCast_nonneg p
    _ = Chebyshev.theta B := (Chebyshev.theta_eq_sum_primesLE B).symm
    _ ≤ Real.log 4 * B := Chebyshev.theta_le_log4_mul_x hB

/-! ### Asymptotics for the Xu–Yang Parameters $\lambda$ and $\alpha$ -/

/-- The Xu–Yang resonance parameter $\lambda(X) = \sqrt{\log X \cdot \log\log X}$ tends to
$+\infty$ as $X \to \infty$. -/
theorem tendsto_sqrt_log_mul_log_log_atTop :
    Filter.Tendsto (fun X : ℝ ↦ Real.sqrt (Real.log X * Real.log (Real.log X)))
      Filter.atTop Filter.atTop := by
  have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hloglog : Tendsto (fun X : ℝ ↦ Real.log (Real.log X)) atTop atTop := hlog.comp hlog
  rw [tendsto_atTop_atTop]
  intro M
  obtain ⟨X₁, hX₁⟩ := tendsto_atTop_atTop.mp hlog (max M 0)
  obtain ⟨X₂, hX₂⟩ := tendsto_atTop_atTop.mp hloglog (max M 0)
  refine ⟨max X₁ X₂, fun X hX ↦ ?_⟩
  have h1 : max M 0 ≤ Real.log X := hX₁ X ((le_max_left X₁ X₂).trans hX)
  have h2 : max M 0 ≤ Real.log (Real.log X) := hX₂ X ((le_max_right X₁ X₂).trans hX)
  have hm0 : 0 ≤ max M 0 := le_max_right M 0
  have hprod : (max M 0) ^ 2 ≤ Real.log X * Real.log (Real.log X) := by
    rw [sq]
    exact mul_le_mul h1 h2 hm0 (hm0.trans h1)
  exact (le_max_left M 0).trans ((Real.sqrt_sq hm0).symm.trans_le (Real.sqrt_le_sqrt hprod))

private lemma eventually_log_pos_and_log_log_pos :
    ∀ᶠ X : ℝ in Filter.atTop,
      1 < Real.log X ∧ 1 < Real.log (Real.log X) ∧
        1 < Real.log (Real.sqrt (Real.log X * Real.log (Real.log X))) := by
  have h1 : ∀ᶠ X : ℝ in atTop, 1 < Real.log X :=
    (Real.tendsto_log_atTop.eventually_gt_atTop 1)
  have h2 : ∀ᶠ X : ℝ in atTop, 1 < Real.log (Real.log X) :=
    ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 1)
  have h3 : ∀ᶠ X : ℝ in atTop,
      1 < Real.log (Real.sqrt (Real.log X * Real.log (Real.log X))) :=
    (Real.tendsto_log_atTop.comp tendsto_sqrt_log_mul_log_log_atTop).eventually_gt_atTop 1
  filter_upwards [h1, h2, h3] with X hX1 hX2 hX3
  exact ⟨hX1, hX2, hX3⟩

/-- The logarithmic ratio $\log(\sqrt{\log X \cdot \log\log X}) / \log\log X$ converges to
$1 / 2$ as $X \to \infty$. -/
theorem tendsto_log_sqrt_log_mul_log_log_div :
    Filter.Tendsto
      (fun X : ℝ ↦
        Real.log (Real.sqrt (Real.log X * Real.log (Real.log X))) / Real.log (Real.log X))
      Filter.atTop (nhds (1 / 2)) := by
  have hloglog : Tendsto (fun X : ℝ ↦ Real.log (Real.log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have h_little : Tendsto (fun X : ℝ ↦ Real.log (Real.log (Real.log X)) / Real.log (Real.log X))
      atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hloglog
  have h_lim : Tendsto
      (fun X : ℝ ↦ (1 / 2 : ℝ) * (1 + Real.log (Real.log (Real.log X)) / Real.log (Real.log X)))
      atTop (nhds (1 / 2)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h_little).const_mul (1 / 2 : ℝ)
  refine h_lim.congr' ?_
  filter_upwards [eventually_log_pos_and_log_log_pos] with X ⟨hX1, hX2, _⟩
  have hu0 : 0 < Real.log X := zero_lt_one.trans hX1
  have hw0 : 0 < Real.log (Real.log X) := zero_lt_one.trans hX2
  rw [Real.log_sqrt (mul_nonneg hu0.le hw0.le), Real.log_mul hu0.ne' hw0.ne']
  field_simp [hw0.ne']

/-- The normalized ratio $(\lambda / \log \lambda) / \sqrt{\log X / \log\log X}$ converges to
$2$ as $X \to \infty$, where $\lambda = \sqrt{\log X \cdot \log\log X}$. -/
theorem tendsto_lambda_div_log_lambda_div_sqrt :
    Filter.Tendsto
      (fun X : ℝ ↦
        (Real.sqrt (Real.log X * Real.log (Real.log X)) /
            Real.log (Real.sqrt (Real.log X * Real.log (Real.log X)))) /
          Real.sqrt (Real.log X / Real.log (Real.log X)))
      Filter.atTop (nhds 2) := by
  have hinv : Tendsto
      (fun X : ℝ ↦
        (Real.log (Real.sqrt (Real.log X * Real.log (Real.log X))) / Real.log (Real.log X))⁻¹)
      atTop (nhds 2) := by
    simpa using tendsto_log_sqrt_log_mul_log_log_div.inv₀ (by norm_num)
  refine hinv.congr' ?_
  filter_upwards [eventually_log_pos_and_log_log_pos] with X ⟨hX1, hX2, hX3⟩
  have hu0 : 0 < Real.log X := zero_lt_one.trans hX1
  have hw0 : 0 < Real.log (Real.log X) := zero_lt_one.trans hX2
  have hl0 : 0 < Real.log (Real.sqrt (Real.log X * Real.log (Real.log X))) :=
    zero_lt_one.trans hX3
  rw [Real.sqrt_mul hu0.le, Real.sqrt_div hu0.le]
  have hsqw : Real.sqrt (Real.log (Real.log X)) ^ 2 = Real.log (Real.log X) :=
    Real.sq_sqrt hw0.le
  have hsq_u_ne : Real.sqrt (Real.log X) ≠ 0 := (Real.sqrt_pos.mpr hu0).ne'
  have hsq_w_ne : Real.sqrt (Real.log (Real.log X)) ≠ 0 := (Real.sqrt_pos.mpr hw0).ne'
  field_simp [hl0.ne', hw0.ne', hsq_u_ne, hsq_w_ne]
  rw [hsqw]

/-- For all sufficiently large $X$, $3 \lambda \log\log \lambda < \log X$, where
$\lambda = \sqrt{\log X \cdot \log\log X}$. -/
theorem eventually_three_mul_lambda_mul_log_log_lt_log :
    ∀ᶠ X : ℝ in Filter.atTop,
      3 * Real.sqrt (Real.log X * Real.log (Real.log X)) *
          Real.log (Real.log (Real.sqrt (Real.log X * Real.log (Real.log X)))) <
        Real.log X := by
  have hbound_log : ∀ᶠ u : ℝ in atTop, Real.log u ≤ (1 / 5 : ℝ) * u ^ (1 / 3 : ℝ) := by
    have h0 := (isLittleO_log_rpow_atTop (r := 1 / 3) (by norm_num)).bound
      (by norm_num : (0 : ℝ) < 1 / 5)
    filter_upwards [h0, eventually_gt_atTop (1 : ℝ)] with u hu hu1
    have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu1.le
    have hrpow0 : 0 ≤ u ^ (1 / 3 : ℝ) := Real.rpow_nonneg (zero_le_one.trans hu1.le) _
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_nonneg hrpow0] at hu
  filter_upwards [eventually_log_pos_and_log_log_pos,
    Real.tendsto_log_atTop.eventually hbound_log] with X ⟨hX1, hX2, hX3⟩ hlog_u
  set u := Real.log X
  set w := Real.log u
  set L := Real.sqrt (u * w)
  have hu0 : 0 < u := zero_lt_one.trans hX1
  have hw0 : 0 < w := zero_lt_one.trans hX2
  have hL_le_u : L ≤ u := by
    have hw_le_u : w ≤ u := (Real.log_le_sub_one_of_pos hu0).trans (by linarith)
    calc L = Real.sqrt (u * w) := rfl
      _ ≤ Real.sqrt (u * u) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hw_le_u hu0.le)
      _ = u := by rw [← sq, Real.sqrt_sq hu0.le]
  have hL1 : 1 < L := by
    by_contra! hle
    have : Real.log L ≤ 0 := Real.log_nonpos (Real.sqrt_nonneg _) hle
    linarith
  have hlogL_le_w : Real.log L ≤ w := Real.log_le_log (zero_lt_one.trans hL1) hL_le_u
  have hloglogL_le_w : Real.log (Real.log L) ≤ w := by
    have h1 : Real.log (Real.log L) ≤ Real.log w :=
      Real.log_le_log (zero_lt_one.trans hX3) hlogL_le_w
    have h2 : Real.log w ≤ w := (Real.log_le_sub_one_of_pos hw0).trans (by linarith)
    exact h1.trans h2
  have hw3 : w ^ 3 ≤ (1 / 125 : ℝ) * u := by
    have hcube := pow_le_pow_left₀ hw0.le hlog_u 3
    rw [mul_pow, ← Real.rpow_natCast (u ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_mul hu0.le] at hcube
    norm_num at hcube
    exact hcube
  have hsq_lt : (3 * L * Real.log (Real.log L)) ^ 2 < u ^ 2 := by
    have h_nn : 0 ≤ 3 * L * Real.log (Real.log L) := by
      have : 0 < Real.log (Real.log L) := Real.log_pos hX3
      positivity
    have hle1 : 3 * L * Real.log (Real.log L) ≤ 3 * L * w := by gcongr
    have hsq1 : (3 * L * Real.log (Real.log L)) ^ 2 ≤ (3 * L * w) ^ 2 :=
      pow_le_pow_left₀ h_nn hle1 2
    have hLsq : L ^ 2 = u * w := Real.sq_sqrt (mul_nonneg hu0.le hw0.le)
    calc (3 * L * Real.log (Real.log L)) ^ 2
        ≤ (3 * L * w) ^ 2 := hsq1
      _ = 9 * L ^ 2 * w ^ 2 := by ring
      _ = 9 * u * w ^ 3 := by rw [hLsq]; ring
      _ ≤ 9 * u * ((1 / 125 : ℝ) * u) := by gcongr
      _ = (9 / 125 : ℝ) * u ^ 2 := by ring
      _ < u ^ 2 := by nlinarith [sq_pos_of_pos hu0]
  exact lt_of_pow_lt_pow_left₀ 2 hu0.le hsq_lt

private lemma tendsto_prime_excess_err3 :
    Tendsto
      (fun X : ℝ ↦
        4 * Real.log (Real.sqrt (Real.log X * Real.log (Real.log X))) *
          Real.log (Real.log (Real.sqrt (Real.log X * Real.log (Real.log X)))) *
          Real.sqrt (Real.log (Real.log X) / Real.log X))
      atTop (nhds 0) := by
  have hlog_u_rpow : ∀ᶠ u : ℝ in atTop, Real.log u ≤ u ^ (1 / 6 : ℝ) := by
    have h0 := (isLittleO_log_rpow_atTop (r := 1 / 6) (by norm_num)).bound one_pos
    filter_upwards [h0, eventually_gt_atTop (1 : ℝ)] with u hu hu1
    have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu1.le
    have hrpow0 : 0 ≤ u ^ (1 / 6 : ℝ) := Real.rpow_nonneg (zero_le_one.trans hu1.le) _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_nonneg hrpow0,
      one_mul] at hu
    exact hu
  refine squeeze_zero' (g := fun X : ℝ ↦ 4 * (Real.log X) ^ (-(1 / 12 : ℝ))) ?_ ?_ ?_
  · filter_upwards [eventually_log_pos_and_log_log_pos] with X ⟨hX1, hX2, hX3⟩
    have hu0 : 0 < Real.log X := zero_lt_one.trans hX1
    have hw0 : 0 < Real.log (Real.log X) := zero_lt_one.trans hX2
    have hloglog0 : 0 < Real.log (Real.log (Real.sqrt (Real.log X * Real.log (Real.log X)))) :=
      Real.log_pos hX3
    positivity
  · filter_upwards [eventually_log_pos_and_log_log_pos,
      Real.tendsto_log_atTop.eventually hlog_u_rpow] with X ⟨hX1, hX2, hX3⟩ hlu
    set u := Real.log X; set w := Real.log u; set L := Real.sqrt (u * w); set ℓ := Real.log L
    have hu0 : 0 < u := zero_lt_one.trans hX1
    have hw0 : 0 < w := zero_lt_one.trans hX2
    have hl0 : 0 < ℓ := zero_lt_one.trans hX3
    have hL_le_u : L ≤ u := by
      have hw_le_u : w ≤ u := (Real.log_le_sub_one_of_pos hu0).trans (by linarith)
      calc L = Real.sqrt (u * w) := rfl
        _ ≤ Real.sqrt (u * u) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hw_le_u hu0.le)
        _ = u := by rw [← sq, Real.sqrt_sq hu0.le]
    have hl_le_w : ℓ ≤ w := Real.log_le_log (Real.sqrt_pos.mpr (mul_pos hu0 hw0)) hL_le_u
    have hlogl_le_w : Real.log ℓ ≤ w := (Real.log_le_sub_one_of_pos hl0).trans (by linarith)
    have hsq : Real.sqrt (w / u) ≤ Real.sqrt (u ^ (1 / 6 : ℝ) / u) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlu hu0.le)
    have hrpow_div : u ^ (1 / 6 : ℝ) / u = u ^ (-(5 / 6 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one u, ← Real.rpow_add hu0]; congr 1; norm_num
    have hsq_eq : Real.sqrt (u ^ (-(5 / 6 : ℝ))) = u ^ (-(5 / 12 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu0.le]; congr 1; norm_num
    have hw2 : w ^ 2 ≤ u ^ (1 / 3 : ℝ) := by
      calc w ^ 2 ≤ (u ^ (1 / 6 : ℝ)) ^ 2 := pow_le_pow_left₀ hw0.le hlu 2
        _ = u ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_natCast (u ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul hu0.le]; congr 1; norm_num
    calc 4 * ℓ * Real.log ℓ * Real.sqrt (w / u)
        ≤ 4 * w * w * u ^ (-(5 / 12 : ℝ)) := by
          rw [hrpow_div, hsq_eq] at hsq
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hl_le_w (by norm_num))
            hlogl_le_w (Real.log_pos hX3).le (by positivity)) hsq (Real.sqrt_nonneg _)
            (by positivity)
      _ = 4 * (w ^ 2 * u ^ (-(5 / 12 : ℝ))) := by ring
      _ ≤ 4 * (u ^ (1 / 3 : ℝ) * u ^ (-(5 / 12 : ℝ))) := by gcongr
      _ = 4 * u ^ (-(1 / 12 : ℝ)) := by rw [← Real.rpow_add hu0]; congr 2; norm_num
  · have h0 : Tendsto (fun X : ℝ ↦ (Real.log X) ^ (-(1 / 12 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp Real.tendsto_log_atTop
    simpa using h0.const_mul (4 : ℝ)

/-- For every real constant $C$, eventually as $X \to \infty$ the excess
$\alpha \log X - \alpha L^2 ((2 \log L)^{-1} - (\log L)^{-2} + 22 / (2 \log L)^2) -
\alpha^2 L^2 \log\log L - 4 \alpha L \log\log L$ dominates $C \cdot \log X / (\log\log X)^4$,
where $L = \sqrt{\log X \cdot \log\log X}$ and $\alpha = (\log L)^{-3}$. -/
theorem eventually_alpha_log_sub_primes_excess_ge (C : ℝ) :
    ∀ᶠ X : ℝ in Filter.atTop,
      let L := Real.sqrt (Real.log X * Real.log (Real.log X));
      let α := ((Real.log L) ^ 3)⁻¹;
      C * (Real.log X / (Real.log (Real.log X)) ^ 4) ≤
        α * Real.log X -
          α * L ^ 2 * ((2 * Real.log L)⁻¹ - ((Real.log L) ^ 2)⁻¹ + 22 / (2 * Real.log L) ^ 2) -
          α ^ 2 * L ^ 2 * Real.log (Real.log L) -
          4 * α * L * Real.log (Real.log L) := by
  have hw_div_l : Tendsto
      (fun X : ℝ ↦
        Real.log (Real.log X) / Real.log (Real.sqrt (Real.log X * Real.log (Real.log X))))
      atTop (nhds 2) := by
    simpa using tendsto_log_sqrt_log_mul_log_log_div.inv₀ (by norm_num)
  have hw_div_l_pow4 : Tendsto
      (fun X : ℝ ↦
        (Real.log (Real.log X) /
          Real.log (Real.sqrt (Real.log X * Real.log (Real.log X)))) ^ 4)
      atTop (nhds 16) := by
    simpa [show (2 : ℝ) ^ 4 = 16 by norm_num] using hw_div_l.pow 4
  have hl_atTop : Tendsto
      (fun X : ℝ ↦ Real.log (Real.sqrt (Real.log X * Real.log (Real.log X)))) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_sqrt_log_mul_log_log_atTop
  have hlogl_div_l : Tendsto
      (fun X : ℝ ↦
        Real.log (Real.log (Real.sqrt (Real.log X * Real.log (Real.log X)))) /
          Real.log (Real.sqrt (Real.log X * Real.log (Real.log X))))
      atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl_atTop
  have h_err2 : Tendsto
      (fun X : ℝ ↦
        (Real.log (Real.log X) / Real.log (Real.sqrt (Real.log X * Real.log (Real.log X)))) *
          (Real.log (Real.log (Real.sqrt (Real.log X * Real.log (Real.log X)))) /
            Real.log (Real.sqrt (Real.log X * Real.log (Real.log X)))))
      atTop (nhds 0) := by
    simpa using hw_div_l.mul hlogl_div_l
  have h_err3 := tendsto_prime_excess_err3
  have hz_atTop : Tendsto (fun X : ℝ ↦ Real.log (Real.log (Real.log X))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  have h_bracket : Tendsto
      (fun X : ℝ ↦
        Real.log (Real.log (Real.log X)) / 2 -
          (9 / 2) * (Real.log (Real.log X) /
            Real.log (Real.sqrt (Real.log X * Real.log (Real.log X)))) -
          (Real.log (Real.log X) / Real.log (Real.sqrt (Real.log X * Real.log (Real.log X)))) *
            (Real.log (Real.log (Real.sqrt (Real.log X * Real.log (Real.log X)))) /
              Real.log (Real.sqrt (Real.log X * Real.log (Real.log X)))) -
          4 * Real.log (Real.sqrt (Real.log X * Real.log (Real.log X))) *
            Real.log (Real.log (Real.sqrt (Real.log X * Real.log (Real.log X)))) *
            Real.sqrt (Real.log (Real.log X) / Real.log X))
      atTop atTop := by
    have h_sub_lim : Tendsto
        (fun X : ℝ ↦
          (9 / 2 : ℝ) * (Real.log (Real.log X) /
              Real.log (Real.sqrt (Real.log X * Real.log (Real.log X)))) +
            (Real.log (Real.log X) / Real.log (Real.sqrt (Real.log X * Real.log (Real.log X)))) *
              (Real.log (Real.log (Real.sqrt (Real.log X * Real.log (Real.log X)))) /
                Real.log (Real.sqrt (Real.log X * Real.log (Real.log X)))) +
            4 * Real.log (Real.sqrt (Real.log X * Real.log (Real.log X))) *
              Real.log (Real.log (Real.sqrt (Real.log X * Real.log (Real.log X)))) *
              Real.sqrt (Real.log (Real.log X) / Real.log X))
        atTop (𝓝 9) := by
      simpa using ((hw_div_l.const_mul (9 / 2 : ℝ)).add h_err2).add h_err3
    have hz_half : Tendsto (fun X : ℝ ↦ Real.log (Real.log (Real.log X)) / 2) atTop atTop := by
      simpa [div_eq_mul_inv] using hz_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
    refine (hz_half.atTop_add h_sub_lim.neg).congr fun X ↦ ?_
    ring
  have h_prod : Tendsto
      (fun X : ℝ ↦
        (Real.log (Real.log X) /
            Real.log (Real.sqrt (Real.log X * Real.log (Real.log X)))) ^ 4 *
          (Real.log (Real.log (Real.log X)) / 2 -
            (9 / 2) * (Real.log (Real.log X) /
              Real.log (Real.sqrt (Real.log X * Real.log (Real.log X)))) -
            (Real.log (Real.log X) / Real.log (Real.sqrt (Real.log X * Real.log (Real.log X)))) *
              (Real.log (Real.log (Real.sqrt (Real.log X * Real.log (Real.log X)))) /
                Real.log (Real.sqrt (Real.log X * Real.log (Real.log X)))) -
            4 * Real.log (Real.sqrt (Real.log X * Real.log (Real.log X))) *
              Real.log (Real.log (Real.sqrt (Real.log X * Real.log (Real.log X)))) *
              Real.sqrt (Real.log (Real.log X) / Real.log X)))
      atTop atTop :=
    hw_div_l_pow4.pos_mul_atTop (by norm_num) h_bracket
  filter_upwards [eventually_log_pos_and_log_log_pos, h_prod.eventually_ge_atTop C] with
    X ⟨hX1, hX2, hX3⟩ hC
  dsimp only
  set u := Real.log X
  set w := Real.log u
  set L := Real.sqrt (u * w)
  set ℓ := Real.log L
  set α := (ℓ ^ 3)⁻¹
  have hu0 : 0 < u := zero_lt_one.trans hX1
  have hw0 : 0 < w := zero_lt_one.trans hX2
  have hl0 : 0 < ℓ := zero_lt_one.trans hX3
  have hLsq : L ^ 2 = u * w := Real.sq_sqrt (mul_nonneg hu0.le hw0.le)
  have h2l : 2 * ℓ = w + Real.log w := by
    have : ℓ = (w + Real.log w) / 2 := by
      simp only [ℓ, L]
      rw [Real.log_sqrt (mul_nonneg hu0.le hw0.le), Real.log_mul hu0.ne' hw0.ne']
    linarith
  have hL_eq : L = u * Real.sqrt (w / u) := by
    have h1 : Real.sqrt (u * w) = Real.sqrt (u ^ 2 * (w / u)) := by
      congr 1; field_simp [hu0.ne']
    rw [show L = Real.sqrt (u * w) from rfl, h1, Real.sqrt_mul (sq_nonneg u),
      Real.sqrt_sq hu0.le]
  have h_id : (u / w ^ 4) * ((w / ℓ) ^ 4 *
      (Real.log w / 2 - (9 / 2) * (w / ℓ) - (w / ℓ) * (Real.log ℓ / ℓ) -
        4 * ℓ * Real.log ℓ * Real.sqrt (w / u))) =
      α * u - α * L ^ 2 * ((2 * ℓ)⁻¹ - (ℓ ^ 2)⁻¹ + 22 / (2 * ℓ) ^ 2) -
        α ^ 2 * L ^ 2 * Real.log ℓ - 4 * α * L * Real.log ℓ := by
    have hlogw : Real.log w = 2 * ℓ - w := by linarith
    rw [hLsq, hlogw, hL_eq]
    simp only [α]
    field_simp [hu0.ne', hw0.ne', hl0.ne']
    ring
  rw [← h_id, mul_comm C]
  exact mul_le_mul_of_nonneg_left hC (div_nonneg hu0.le (pow_nonneg hw0.le 4))

end Papers.arxiv_2303_06739
