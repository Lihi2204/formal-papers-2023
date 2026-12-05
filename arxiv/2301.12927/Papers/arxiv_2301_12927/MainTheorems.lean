module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Chandrasekran, G. Murugusundaramoorthy,
   D. J. Prabhakaran, "Univalent Functions with Non-Negative Coefficients involving Clausen's
   Hypergeometric Function", arXiv:2301.12927, https://arxiv.org/abs/2301.12927. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12927.Classes
public import Papers.arxiv_2301_12927.ClausenSummation
public import Papers.arxiv_2301_12927.CoeffCriteria
public import Papers.arxiv_2301_12927.ClausenMembership

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Main Convolution Theorems for `arxiv-2301.12927`

Formalizes the Clausen convolution membership criteria (Theorems 3 and 4), joint domain
witnesses, and boundary counterexamples from `main.tex`
(`arXiv:2301.12927`, lines 312–393) under standard Lean axioms.

## Main declarations

* `isLambdaUpperConvex_clausenConvOp`, `isLambdaUpperConvexNonneg_clausenConvOp`,
  `isLambdaUpperConvexNonneg_clausenConvOp_witness`, `not_theorem3_without_norm_lt_one`,
  `not_theorem3_at_nineTenths`, `not_theorem3_of_neg_half`: Theorem 3, joint witness, and
  counterexamples for `(A - B) * ‖τ‖ > 1`, `lam > (3 - 2 * α) / (2 * α - 1)`, and `a < 0`.
* `isLambdaUpperStarlike_clausenConvOp`, `isLambdaUpperStarlikeNonneg_clausenConvOp`,
  `isLambdaUpperStarlikeNonneg_clausenConvOp_witness`, `not_theorem4_without_norm_lt_one`,
  `not_theorem4_of_neg_half`: Theorem 4, joint witness, and counterexamples for
  `(A - B) * ‖τ‖ > 1` and `a < 0`.

## Source correspondence

* `main.tex` (`\label{chp2thm3eqn0}`, lines 312–353): Theorem 3.
* `main.tex` (`\label{chp2thm4eqn0}`, lines 355–392): Theorem 4.

## Formalization notes

See `Papers/arxiv_2301_12927/README.md` (`## Formalization Notes`):
* Theorems 3 and 4 require `(A - B) * ‖τ‖ < 1` (and `b ≠ 1`, `c ≠ 1` in Theorem 4) in addition
  to `0 < b`, `0 < c`, `c ≠ b`, `-1 ≤ B ≤ A ≤ 1`, real `0 < a < 1` for the
  non-negative-coefficient classes (`‖a‖ < 1` suffices for `IsLambdaUpperConvex` and
  `IsLambdaUpperStarlike`), and Lemma 1/2 `lam` bounds (`not_theorem3_at_nineTenths`).
-/

public section
noncomputable section

open Complex Filter Metric Set Topology
open scoped Nat Real

namespace Papers.arxiv_2301_12927

/-! ### Theorems 3 and 4 (`chp2thm3eqn0` and `chp2thm4eqn0`, `main.tex:312–392`) -/

private lemma hasSum_thm4_clausenCoeffR {x b c lam α : ℝ}
    (hx1 : x < 1) (hb : 0 < b) (hc : 0 < c) (hb1 : b ≠ 1) (hc1 : c ≠ 1) (hbc : c ≠ b) :
    HasSum (fun n : ℕ ↦
        (((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) / (n + 2 : ℝ)) *
          clausenCoeffR x b c (n + 1))
      ((((1 - α * lam) * b * c * Real.Gamma (1 - x) / (c - b) *
          (Real.Gamma b / Real.Gamma (1 - x + b) - Real.Gamma c / Real.Gamma (1 - x + c))) -
        (α * (1 - lam) * b * c / ((x - 1) * (b - 1) * (c - 1))) *
          (Real.Gamma (2 - x) / (c - b) *
            ((c - 1) * Real.Gamma b / Real.Gamma (1 - x + b) -
              (b - 1) * Real.Gamma c / Real.Gamma (1 - x + c)) - 1)) +
        (α - 1)) := by
  have h0 : HasSum (fun n : ℕ ↦ clausenCoeffR x b c n)
      ((b * c / (c - b)) * Real.Gamma (1 - x) *
        (Real.Gamma b / Real.Gamma (1 - x + b) - Real.Gamma c / Real.Gamma (1 - x + c))) := by
    refine (hasSum_clausenThreeTwo_one hx1 hb hc hbc).congr_fun fun n ↦ ?_
    rw [clausenCoeffR_def, ascPochhammer_eval_one_real n]
  have h4 : HasSum (fun n : ℕ ↦ clausenCoeffR x b c n / (n + 1 : ℝ))
      ((b * c / ((x - 1) * (b - 1) * (c - 1))) *
        (Real.Gamma (2 - x) / (c - b) *
          ((c - 1) * Real.Gamma b / Real.Gamma (1 - x + b) -
            (b - 1) * Real.Gamma c / Real.Gamma (1 - x + c)) - 1)) := by
    refine (hasSum_clausenWeighted_four (by linarith : x < 3) (by linarith : x ≠ 2)
      (by linarith : x ≠ 1) hb hc hb1 hc1 hbc).congr_fun fun n ↦ ?_
    rw [clausenCoeffR_def]
    rw [ascPochhammer_eval_one_real (n + 1), ascPochhammer_eval_one_real n, Nat.factorial_succ]
    push_cast
    have h4p := (ascPochhammer_pos n (b + 1) (by positivity)).ne'
    have h5p := (ascPochhammer_pos n (c + 1) (by positivity)).ne'
    have hfp : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [h4p, h5p, hfp, hn1]
  have h0_tail := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ clausenCoeffR x b c n) 1).mpr h0
  have h4_tail := (hasSum_nat_add_iff'
    (f := fun n : ℕ ↦ clausenCoeffR x b c n / (n + 1 : ℝ)) 1).mpr h4
  simp only [Finset.sum_range_one, clausenCoeffR_zero, Nat.cast_zero, zero_add, div_one]
    at h0_tail h4_tail
  have hs := (h0_tail.mul_left (1 - α * lam)).sub (h4_tail.mul_left (α * (1 - lam)))
  convert hs.congr_fun ?_ using 1
  · ring
  · intro n
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    push_cast; field_simp [hn2]; ring

/-- Sufficient condition for the Clausen convolution `clausenConvOp a (b : ℂ) (c : ℂ) f` to belong
to `IsLambdaUpperConvex lam α` for `f ∈ IsDixitPalClass τ A B` under `0 < b`, `0 < c`, `c ≠ b`,
`-1 ≤ B ≤ A ≤ 1`, and `(A - B) * ‖τ‖ < 1`. -/
theorem isLambdaUpperConvex_clausenConvOp {a : ℂ} (ha1 : ‖a‖ < 1)
    {b c lam α A B : ℝ} {τ : ℂ} {f : ℂ → ℂ}
    (hb : 0 < b) (hc : 0 < c) (hbc : c ≠ b) (hα : 1 < α) (hlam0 : 0 ≤ lam)
    (hlam_ub : lam ≤ (3 - 2 * α) / (2 * α - 1))
    (hB1 : -1 ≤ B) (hBA : B ≤ A) (hA1 : A ≤ 1)
    (hABτ : (A - B) * ‖τ‖ < 1) (hf : IsDixitPalClass τ A B f)
    (hineq : (b * c * Real.Gamma (1 - ‖a‖) / (c - b) *
      (((1 - α - b * (1 - α * lam)) * Real.Gamma b) / Real.Gamma (1 - ‖a‖ + b) -
        ((1 - α - c * (1 - α * lam)) * Real.Gamma c) / Real.Gamma (1 - ‖a‖ + c))) *
      ((A - B) * ‖τ‖ / (1 - (A - B) * ‖τ‖)) ≤ α - 1) :
    IsLambdaUpperConvex lam α (clausenConvOp a (b : ℂ) (c : ℂ) f) := by
  have hfn : IsNormalizedAnalytic f := (isDixitPalClass_iff.mp hf).1
  have hnr := nonResonantLower_succ_of_pos hb hc
  have hconv_n := isNormalizedAnalytic_clausenConvOp (a := a) hnr hfn
  have hw_pos : ∀ n : ℕ, 0 < (n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α :=
    starlike_weight_pos hα hlam0 hlam_ub
  have hterm_le : ∀ n : ℕ,
      (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
          ‖taylorCoeffZero (clausenConvOp a (b : ℂ) (c : ℂ) f) (n + 2)‖ ≤
        ((A - B) * ‖τ‖) *
          (((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * clausenCoeffR ‖a‖ b c (n + 1)) := by
    intro n
    rw [taylorCoeffZero_clausenConvOp_succ hnr hfn.differentiableOn (n + 1),
      ← taylorCoeffZero_shiftedClausen_succ hnr (n + 1), norm_mul]
    have hcoeff_le := norm_taylorCoeffZero_shiftedClausen_le a hb hc n
    have hdp_le : ‖taylorCoeffZero f (n + 2)‖ ≤ (A - B) * ‖τ‖ / (n + 2 : ℝ) := by
      simpa using norm_taylorCoeffZero_le_of_isDixitPalClass hB1 hBA hA1 hf
        (by omega : 2 ≤ n + 2)
    have hn2 : (n + 2 : ℝ) ≠ 0 := by positivity
    calc (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
          (‖taylorCoeffZero (shiftedClausen a (b : ℂ) (c : ℂ)) (n + 2)‖ *
            ‖taylorCoeffZero f (n + 2)‖)
        ≤ (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
            (clausenCoeffR ‖a‖ b c (n + 1) * ((A - B) * ‖τ‖ / (n + 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hcoeff_le hdp_le (norm_nonneg _)
              (clausenCoeffR_nonneg_of_nonneg (norm_nonneg a) hb hc (n + 1)))
            (mul_nonneg (by positivity) (hw_pos n).le)
      _ = ((A - B) * ‖τ‖) *
          (((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * clausenCoeffR ‖a‖ b c (n + 1)) := by
          field_simp [hn2]
  have hs_maj := (hasSum_starlike_clausenCoeffR (lam := lam) (α := α) ha1 hb hc hbc).mul_left
    ((A - B) * ‖τ‖)
  have hsum : Summable (fun n : ℕ ↦
      (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
        ‖taylorCoeffZero (clausenConvOp a (b : ℂ) (c : ℂ) f) (n + 2)‖) :=
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (mul_nonneg (by positivity) (hw_pos n).le) (norm_nonneg _))
      hterm_le hs_maj.summable
  have htsum_le : (∑' n : ℕ,
      (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
        ‖taylorCoeffZero (clausenConvOp a (b : ℂ) (c : ℂ) f) (n + 2)‖) ≤ α - 1 := by
    have h1 := Summable.tsum_le_tsum hterm_le hsum hs_maj.summable
    rw [hs_maj.tsum_eq] at h1
    have h1_ab : 0 < 1 - (A - B) * ‖τ‖ := sub_pos.mpr hABτ
    set S₁ : ℝ := b * c * Real.Gamma (1 - ‖a‖) / (c - b) *
      (((1 - α - b * (1 - α * lam)) * Real.Gamma b) / Real.Gamma (1 - ‖a‖ + b) -
        ((1 - α - c * (1 - α * lam)) * Real.Gamma c) / Real.Gamma (1 - ‖a‖ + c))
    have hineq' : S₁ * ((A - B) * ‖τ‖) ≤ (α - 1) * (1 - (A - B) * ‖τ‖) := by
      rw [← mul_div_assoc, div_le_iff₀ h1_ab] at hineq
      simpa [S₁] using hineq
    have hbound : ((A - B) * ‖τ‖) * (S₁ + (α - 1)) ≤ α - 1 := by linarith
    exact h1.trans hbound
  exact isLambdaUpperConvex_of_norm_summable_le hα hlam0 hlam_ub hconv_n hsum htsum_le

/-- Sufficient condition for `clausenConvOp (a : ℂ) (b : ℂ) (c : ℂ) f` to belong to
`IsLambdaUpperConvexNonneg lam α` for `f ∈ IsDixitPalClass τ A B ∩ IsNonnegCoeffAnalytic` under
`0 < a < 1`, `0 < b`, `0 < c`, `c ≠ b`, `-1 ≤ B ≤ A ≤ 1`, and `(A - B) * ‖τ‖ < 1`. -/
theorem isLambdaUpperConvexNonneg_clausenConvOp {a b c lam α A B : ℝ} {τ : ℂ} {f : ℂ → ℂ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hc : 0 < c) (hbc : c ≠ b) (hα : 1 < α)
    (hlam0 : 0 ≤ lam) (hlam_ub : lam ≤ (3 - 2 * α) / (2 * α - 1))
    (hB1 : -1 ≤ B) (hBA : B ≤ A) (hA1 : A ≤ 1)
    (hABτ : (A - B) * ‖τ‖ < 1) (hf : IsDixitPalClass τ A B f) (hfV : IsNonnegCoeffAnalytic f)
    (hineq : (b * c * Real.Gamma (1 - a) / (c - b) *
      (((1 - α - b * (1 - α * lam)) * Real.Gamma b) / Real.Gamma (1 - a + b) -
        ((1 - α - c * (1 - α * lam)) * Real.Gamma c) / Real.Gamma (1 - a + c))) *
      ((A - B) * ‖τ‖ / (1 - (A - B) * ‖τ‖)) ≤ α - 1) :
    IsLambdaUpperConvexNonneg lam α (clausenConvOp (a : ℂ) (b : ℂ) (c : ℂ) f) := by
  have hnorm_a : ‖(a : ℂ)‖ = a := by
    rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
  have hcv := isLambdaUpperConvex_clausenConvOp (by rwa [hnorm_a])
    hb hc hbc hα hlam0 hlam_ub hB1 hBA hA1 hABτ hf (by simpa only [hnorm_a] using hineq)
  have hsV := isNonnegCoeffAnalytic_shiftedClausen_of_pos ha0 hb hc
  refine isLambdaUpperConvexNonneg_iff.mpr ⟨hcv, ?_⟩
  rw [clausenConvOp_def]
  exact hsV.hadamardProd hfV

private lemma quad_dixitPal_and_nonneg {c A : ℝ} (hc : 0 ≤ c) (hA : 0 < A)
    {τ : ℂ} (hτ : τ ≠ 0) (h2c_eq : 2 * c = A * ‖τ‖) :
    let f : ℂ → ℂ := fun z ↦ z + (c : ℂ) * z ^ 2
    IsDixitPalClass τ A 0 f ∧ IsNonnegCoeffAnalytic f ∧
      ∀ m : ℕ, taylorCoeffZero f (m + 2) = if m = 0 then (c : ℂ) else 0 := by
  intro f
  have hdiff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    differentiableOn_id.add ((differentiableOn_const _).mul (differentiableOn_id.pow 2))
  have hdf : ∀ z : ℂ, deriv f z = 1 + 2 * (c : ℂ) * z := fun z ↦ by
    have hp : HasDerivAt (fun w : ℂ ↦ (c : ℂ) * w ^ 2) (2 * (c : ℂ) * z) z :=
      ((hasDerivAt_pow 2 z).const_mul (c : ℂ)).congr_deriv (by ring)
    exact ((hasDerivAt_id' z).fun_add hp).deriv
  have hnorm : IsNormalizedAnalytic f :=
    (isNormalizedAnalytic_iff).mpr ⟨hdiff, by simp [f], by simp [hdf 0]⟩
  let seq : ℕ → ℂ := fun n ↦ match n with | 0 => 0 | 1 => 1 | 2 => (c : ℂ) | _ => 0
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ seq n * z ^ n) (f z) :=
    fun z _ ↦ by
      have h3 : HasSum (fun n : ℕ ↦ seq n * z ^ n) (∑ n ∈ Finset.range 3, seq n * z ^ n) :=
        hasSum_sum_of_ne_finset_zero fun n hn ↦ by
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 :=
            ⟨n - 3, by rw [Finset.mem_range, not_lt] at hn; omega⟩
          simp [seq]
      simpa [Finset.sum_range_succ, seq, f] using h3
  have htc : ∀ n : ℕ, taylorCoeffZero f n = seq n := taylorCoeffZero_eq_of_hasSum_on_ball hsum
  have hv : IsNonnegCoeffAnalytic f := isNonnegCoeffAnalytic_iff.mpr ⟨hnorm, fun n hn ↦ by
    rw [htc n]
    rcases eq_or_lt_of_le hn with rfl | hgt
    · simp [seq, hc]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩; simp [seq]⟩
  have hdp : IsDixitPalClass τ A 0 f := isDixitPalClass_iff.mpr ⟨hnorm, fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hτp : 0 < ‖τ‖ := norm_pos_iff.mpr hτ
    rw [hdf z, add_sub_cancel_left, Complex.ofReal_zero, zero_mul, sub_zero, sub_zero,
      norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hA.le, Real.norm_of_nonneg hc,
      show (‖(2 : ℂ)‖ : ℝ) = 2 by norm_num, ← h2c_eq]
    have h2c_pos : 0 < 2 * c := h2c_eq ▸ mul_pos hA hτp
    nlinarith⟩
  exact ⟨hdp, hv, fun m ↦ by rw [htc (m + 2)]; cases m <;> simp [seq]⟩

/-- Joint non-degenerate witness for `isLambdaUpperConvexNonneg_clausenConvOp` at `a = 1/5`,
`b = 1`, `c = 2`, `lam = 1/10`, `α = 4/3`, `A = 1/2`, `B = 0`, `τ = 1/4`, `f(z) = z + (1/16) z^2`.
-/
theorem isLambdaUpperConvexNonneg_clausenConvOp_witness :
    let f : ℂ → ℂ := fun z ↦ z + (1 / 16 : ℂ) * z ^ 2
    IsDixitPalClass (1 / 4 : ℂ) (1 / 2) 0 f ∧ IsNonnegCoeffAnalytic f ∧
      IsLambdaUpperConvexNonneg (1 / 10) (4 / 3)
        (clausenConvOp ((1 / 5 : ℝ) : ℂ) ((1 : ℝ) : ℂ) ((2 : ℝ) : ℂ) f) := by
  intro f
  obtain ⟨hdp, hv, -⟩ := quad_dixitPal_and_nonneg (c := 1 / 16) (A := 1 / 2) (τ := (1 / 4 : ℂ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [norm_div, norm_one])
  have hf_eq : (fun z : ℂ ↦ z + (((1 / 16 : ℝ) : ℂ)) * z ^ 2) = f := by ext z; norm_num [f]
  rw [hf_eq] at hdp hv
  refine ⟨hdp, hv, isLambdaUpperConvexNonneg_clausenConvOp (a := 1 / 5) (b := 1) (c := 2)
    (lam := 1 / 10) (α := 4 / 3) (A := 1 / 2) (B := 0) (τ := (1 / 4 : ℂ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hdp hv ?_⟩
  have hG45 : 0 < Real.Gamma (4 / 5) := Real.Gamma_pos_of_pos (by norm_num)
  have hG95 : 0 < Real.Gamma (9 / 5) := Real.Gamma_pos_of_pos (by norm_num)
  have hG145 : Real.Gamma (14 / 5) = (9 / 5) * Real.Gamma (9 / 5) := by
    rw [show (14 / 5 : ℝ) = 9 / 5 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [show (1 - (1 / 5 : ℝ) : ℝ) = 4 / 5 by norm_num,
    show (4 / 5 + 1 : ℝ) = 9 / 5 by norm_num,
    show (4 / 5 + 2 : ℝ) = 14 / 5 by norm_num,
    Real.Gamma_one, Real.Gamma_two, hG145]
  have hsimp :
      ((1 - 4 / 3 - 1 * (1 - 4 / 3 * (1 / 10))) * 1) / Real.Gamma (9 / 5) -
        ((1 - 4 / 3 - 2 * (1 - 4 / 3 * (1 / 10))) * 1) / (9 / 5 * Real.Gamma (9 / 5)) =
      (-7 / 135) / Real.Gamma (9 / 5) := by
    field_simp [hG95.ne']; ring
  rw [hsimp]
  have hnonpos : (-7 / 135 : ℝ) / Real.Gamma (9 / 5) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num) hG95.le
  have hmul_nonpos : (1 * 2 * Real.Gamma (4 / 5) / (2 - 1) *
      ((-7 / 135 : ℝ) / Real.Gamma (9 / 5))) *
      ((1 / 2 - 0) * ‖(1 / 4 : ℂ)‖ / (1 - (1 / 2 - 0) * ‖(1 / 4 : ℂ)‖)) ≤ 0 := by
    refine mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnonpos) ?_
    norm_num
  linarith

/-- Counterexample showing `(A - B) * ‖τ‖ < 1` is indispensable for the upper-convexity
convolution criterion without division by zero: at `A = 1`, `B = 0`, `τ = 2`
(`(A - B) * ‖τ‖ = 2`), `a = 9/10`, `b = 10`, `c = 11`, `lam = 0`, `α = 11/10`, `f(z) = z + z^2`
lies in `IsDixitPalClass 2 1 0` and `IsNonnegCoeffAnalytic` and satisfies the Gamma inequality
with nonzero denominator `-1`, yet
`clausenConvOp (9/10) 10 11 f ∉ IsLambdaUpperConvexNonneg 0 (11/10)`. -/
theorem not_theorem3_without_norm_lt_one :
    let f : ℂ → ℂ := fun z ↦ z + z ^ 2
    let a : ℝ := 9 / 10
    let b : ℝ := 10
    let c : ℝ := 11
    let lam : ℝ := 0
    let α : ℝ := 11 / 10
    let A : ℝ := 1
    let B : ℝ := 0
    let τ : ℂ := 2
    IsDixitPalClass τ A B f ∧ IsNonnegCoeffAnalytic f ∧ (A - B) * ‖τ‖ = 2 ∧
      ((b * c * Real.Gamma (1 - a) / (c - b) *
        (((1 - α - b * (1 - α * lam)) * Real.Gamma b) / Real.Gamma (1 - a + b) -
          ((1 - α - c * (1 - α * lam)) * Real.Gamma c) / Real.Gamma (1 - a + c))) *
        ((A - B) * ‖τ‖ / (1 - (A - B) * ‖τ‖)) ≤ α - 1) ∧
      ¬ IsLambdaUpperConvexNonneg lam α (clausenConvOp (a : ℂ) (b : ℂ) (c : ℂ) f) := by
  intro f a b c lam α A B τ
  obtain ⟨hdp, hv, htc_f⟩ := quad_dixitPal_and_nonneg (c := 1) (A := 1) (τ := (2 : ℂ))
    zero_le_one zero_lt_one (by norm_num) (by norm_num)
  have hf_eq : (fun z : ℂ ↦ z + ((1 : ℝ) : ℂ) * z ^ 2) = f := by ext z; norm_num [f]
  rw [hf_eq] at hdp hv htc_f
  change IsDixitPalClass τ A B f at hdp
  have htc_f' : ∀ m : ℕ, taylorCoeffZero f (m + 2) = if m = 0 then (1 : ℂ) else 0 :=
    fun m ↦ by simpa using htc_f m
  have hnorm2 : (A - B) * ‖τ‖ = 2 := by norm_num [A, B, τ]
  have hineq : (b * c * Real.Gamma (1 - a) / (c - b) *
      (((1 - α - b * (1 - α * lam)) * Real.Gamma b) / Real.Gamma (1 - a + b) -
        ((1 - α - c * (1 - α * lam)) * Real.Gamma c) / Real.Gamma (1 - a + c))) *
      ((A - B) * ‖τ‖ / (1 - (A - B) * ‖τ‖)) ≤ α - 1 := by
    have hs := hasSum_starlike_clausenCoeffR (x := a) (b := b) (c := c) (lam := lam) (α := α)
      (by norm_num [a]) (by norm_num [b]) (by norm_num [c]) (by norm_num [b, c])
    have hw_nn : ∀ n : ℕ,
        0 ≤ ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * clausenCoeffR a b c (n + 1) :=
      fun n ↦ mul_nonneg
        (starlike_weight_pos (by norm_num [α]) (by norm_num [lam]) (by norm_num [lam, α]) n).le
        (clausenCoeffR_nonneg_of_nonneg (by norm_num [a]) (by norm_num [b]) (by norm_num [c])
          (n + 1))
    have h0_le := hs.summable.sum_le_tsum (Finset.range 1) fun n _ ↦ hw_nn n
    rw [hs.tsum_eq, Finset.sum_range_one] at h0_le
    have hC1 : clausenCoeffR a b c 1 = 3 / 4 := by
      rw [clausenCoeffR_def]; simp [ascPochhammer_one, a, b, c]; norm_num
    rw [hC1] at h0_le
    have hS_pos : 0 < b * c * Real.Gamma (1 - a) / (c - b) *
        (((1 - α - b * (1 - α * lam)) * Real.Gamma b) / Real.Gamma (1 - a + b) -
          ((1 - α - c * (1 - α * lam)) * Real.Gamma c) / Real.Gamma (1 - a + c)) := by
      norm_num [lam, α] at h0_le ⊢; linarith
    rw [hnorm2]
    exact (mul_nonpos_of_nonneg_of_nonpos hS_pos.le (by norm_num)).trans (by norm_num [α])
  refine ⟨hdp, hv, hnorm2, hineq, fun hcv ↦ ?_⟩
  have hsV := isNonnegCoeffAnalytic_shiftedClausen_of_pos (a := a) (b := b) (c := c)
    (by norm_num [a]) (by norm_num [b]) (by norm_num [c])
  have hconvV : IsNonnegCoeffAnalytic (clausenConvOp (a : ℂ) (b : ℂ) (c : ℂ) f) := by
    rw [clausenConvOp_def]; exact hsV.hadamardProd hv
  have hle := ((isLambdaUpperConvexNonneg_iff_summable_le (by norm_num : (1 : ℝ) < α)
    le_rfl (by norm_num [lam, α]) hconvV).mp hcv).2
  have hnr := nonResonantLower_succ_of_pos (b := b) (c := c) (by norm_num [b]) (by norm_num [c])
  have hterm : (fun n : ℕ ↦
      (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
        (taylorCoeffZero (clausenConvOp (a : ℂ) (b : ℂ) (c : ℂ) f) (n + 2)).re) =
      fun n : ℕ ↦ if n = 0 then (27 / 20 : ℝ) else 0 := by
    ext n
    rw [taylorCoeffZero_clausenConvOp_succ hnr hv.isNormalizedAnalytic.differentiableOn (n + 1),
      ← taylorCoeffZero_shiftedClausen_succ hnr (n + 1),
      taylorCoeffZero_shiftedClausen_ofReal a (by norm_num [b]) (by norm_num [c]) (n + 1),
      htc_f' n]
    cases n with
    | zero =>
      have hC1 : clausenCoeffR a b c 1 = 3 / 4 := by
        rw [clausenCoeffR_def]; simp [ascPochhammer_one, a, b, c]; norm_num
      rw [hC1]; norm_num [lam, α]
    | succ m => simp
  have hsingle : HasSum (fun n : ℕ ↦ if n = 0 then (27 / 20 : ℝ) else 0) (27 / 20) :=
    hasSum_single 0 fun n hn ↦ by simp [hn]
  rw [hterm, hsingle.tsum_eq] at hle
  norm_num [α] at hle

/-- Counterexample showing `lam ≤ (3 - 2 * α) / (2 * α - 1)` is necessary for the upper-convexity
convolution criterion even when `(A - B) * ‖τ‖ < 1`: at `a = 9/10`, `b = 10`, `c = 11`,
`lam = 9/10`, `α = 4/3`, `A = 9/10`, `B = 0`, `τ = 1`, `f(z) = z + (9/20) z^2` lies in
`IsDixitPalClass 1 (9/10) 0` and `IsNonnegCoeffAnalytic` with `(A - B) * ‖τ‖ < 1` and satisfies
the Gamma inequality, yet `clausenConvOp (9/10) 10 11 f ∉ IsLambdaUpperConvexNonneg (9/10) (4/3)`
because `deriv g z + (9/10) * z * deriv (deriv g) z = 0` at `z = -400/513` in `Metric.ball 0 1`. -/
theorem not_theorem3_at_nineTenths :
    let f : ℂ → ℂ := fun z ↦ z + (9 / 20 : ℂ) * z ^ 2
    let a : ℝ := 9 / 10
    let b : ℝ := 10
    let c : ℝ := 11
    let lam : ℝ := 9 / 10
    let α : ℝ := 4 / 3
    let A : ℝ := 9 / 10
    let B : ℝ := 0
    let τ : ℂ := 1
    IsDixitPalClass τ A B f ∧ IsNonnegCoeffAnalytic f ∧ (A - B) * ‖τ‖ < 1 ∧
      ((b * c * Real.Gamma (1 - a) / (c - b) *
        (((1 - α - b * (1 - α * lam)) * Real.Gamma b) / Real.Gamma (1 - a + b) -
          ((1 - α - c * (1 - α * lam)) * Real.Gamma c) / Real.Gamma (1 - a + c))) *
        ((A - B) * ‖τ‖ / (1 - (A - B) * ‖τ‖)) ≤ α - 1) ∧
      ¬ IsLambdaUpperConvexNonneg lam α (clausenConvOp (a : ℂ) (b : ℂ) (c : ℂ) f) := by
  intro f a b c lam α A B τ
  obtain ⟨hdp, hv, htc_f⟩ := quad_dixitPal_and_nonneg (c := 9 / 20) (A := 9 / 10) (τ := (1 : ℂ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hf_eq : (fun z : ℂ ↦ z + (((9 / 20 : ℝ) : ℂ)) * z ^ 2) = f := by ext z; norm_num [f]
  rw [hf_eq] at hdp hv htc_f
  change IsDixitPalClass τ A B f at hdp
  have htc_f' : ∀ m : ℕ, taylorCoeffZero f (m + 2) = if m = 0 then (9 / 20 : ℂ) else 0 :=
    fun m ↦ by simpa using htc_f m
  have hnorm_lt : (A - B) * ‖τ‖ < 1 := by norm_num [A, B, τ]
  have hineq : (b * c * Real.Gamma (1 - a) / (c - b) *
      (((1 - α - b * (1 - α * lam)) * Real.Gamma b) / Real.Gamma (1 - a + b) -
        ((1 - α - c * (1 - α * lam)) * Real.Gamma c) / Real.Gamma (1 - a + c))) *
      ((A - B) * ‖τ‖ / (1 - (A - B) * ‖τ‖)) ≤ α - 1 := by
    have hs := hasSum_starlike_clausenCoeffR (x := a) (b := b) (c := c) (lam := lam) (α := α)
      (by norm_num [a]) (by norm_num [b]) (by norm_num [c]) (by norm_num [b, c])
    have hterm_nn : ∀ n : ℕ, 0 ≤ -(((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
        clausenCoeffR a b c (n + 1)) := fun n ↦ by
      have hw_le : (n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α ≤ 0 := by
        dsimp [lam, α]; nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hw_le
        (clausenCoeffR_nonneg_of_nonneg (by norm_num [a]) (by norm_num [b]) (by norm_num [c])
          (n + 1)))
    have hS_add_np : 0 ≤ -(b * c * Real.Gamma (1 - a) / (c - b) *
        (((1 - α - b * (1 - α * lam)) * Real.Gamma b) / Real.Gamma (1 - a + b) -
          ((1 - α - c * (1 - α * lam)) * Real.Gamma c) / Real.Gamma (1 - a + c)) +
        (α - 1)) := by
      rw [← hs.neg.tsum_eq]
      exact tsum_nonneg hterm_nn
    have hS_np : b * c * Real.Gamma (1 - a) / (c - b) *
        (((1 - α - b * (1 - α * lam)) * Real.Gamma b) / Real.Gamma (1 - a + b) -
          ((1 - α - c * (1 - α * lam)) * Real.Gamma c) / Real.Gamma (1 - a + c)) ≤ 0 := by
      norm_num [a, b, c, lam, α] at hS_add_np ⊢; linarith
    have hfac_nn : 0 ≤ (A - B) * ‖τ‖ / (1 - (A - B) * ‖τ‖) := by norm_num [A, B, τ]
    exact (mul_nonpos_of_nonpos_of_nonneg hS_np hfac_nn).trans (by norm_num [α])
  refine ⟨hdp, hv, hnorm_lt, hineq, fun hcv ↦ ?_⟩
  let g := clausenConvOp (a : ℂ) (b : ℂ) (c : ℂ) f
  have hnr := nonResonantLower_succ_of_pos (b := b) (c := c) (by norm_num [b]) (by norm_num [c])
  have hg_norm := isNormalizedAnalytic_clausenConvOp (a := (a : ℂ)) hnr hv.isNormalizedAnalytic
  have hC1 : clausenCoeffR a b c 1 = 3 / 4 := by
    rw [clausenCoeffR_def]; simp [ascPochhammer_one, a, b, c]; norm_num
  have htc_g : ∀ n : ℕ, taylorCoeffZero g n =
      if n = 0 then 0 else if n = 1 then 1 else if n = 2 then (27 / 80 : ℂ) else 0 := by
    intro n; rcases n with _ | _ | _ | m
    · dsimp [g]; rw [taylorCoeffZero_zero, hg_norm.map_zero]
    · dsimp [g]; rw [taylorCoeffZero_one, hg_norm.deriv_zero]
    · dsimp [g]
      rw [taylorCoeffZero_clausenConvOp_succ hnr hv.isNormalizedAnalytic.differentiableOn 1,
        ← taylorCoeffZero_shiftedClausen_succ hnr 1,
        taylorCoeffZero_shiftedClausen_ofReal a (by norm_num [b]) (by norm_num [c]) 1,
        htc_f' 0, hC1]
      norm_num
    · dsimp [g]
      rw [taylorCoeffZero_clausenConvOp_succ hnr hv.isNormalizedAnalytic.differentiableOn (m + 2),
        htc_f' (m + 1)]
      simp
  have hg_eq : Set.EqOn g (fun z : ℂ ↦ z + (27 / 80 : ℂ) * z ^ 2) (Metric.ball 0 1) := by
    intro z hz
    have hs_g := hasSum_taylorCoeffZero_mul_pow hg_norm.differentiableOn hz
    have hs_poly : HasSum (fun n : ℕ ↦ taylorCoeffZero g n * z ^ n)
        (∑ n ∈ Finset.range 3, taylorCoeffZero g n * z ^ n) := by
      refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by rw [Finset.mem_range, not_lt] at hn; omega⟩
      simp [htc_g (m + 3)]
    dsimp [g]
    rw [hs_g.unique hs_poly, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      htc_g 0, htc_g 1, htc_g 2]
    norm_num
  have hd_eq : Set.EqOn (deriv g) (fun z : ℂ ↦ 1 + (27 / 40 : ℂ) * z) (Metric.ball 0 1) := by
    intro z hz
    have hev : g =ᶠ[𝓝 z] (fun w : ℂ ↦ w + (27 / 80 : ℂ) * w ^ 2) :=
      hg_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
    rw [hev.deriv_eq]
    have hp : HasDerivAt (fun w : ℂ ↦ (27 / 80 : ℂ) * w ^ 2) ((27 / 40 : ℂ) * z) z :=
      ((hasDerivAt_pow 2 z).const_mul (27 / 80 : ℂ)).congr_deriv (by ring)
    exact ((hasDerivAt_id' z).fun_add hp).deriv
  let z₀ : ℂ := (-400 / 513 : ℂ)
  have hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num [z₀]
  have hne := (isLambdaUpperConvex_iff.mp (isLambdaUpperConvexNonneg_iff.mp hcv).1).2.1 z₀ hz₀
  have hd1 : deriv g z₀ = 1 + (27 / 40 : ℂ) * z₀ := hd_eq hz₀
  have hd2 : deriv (deriv g) z₀ = (27 / 40 : ℂ) := by
    have hev : deriv g =ᶠ[𝓝 z₀] (fun w : ℂ ↦ 1 + (27 / 40 : ℂ) * w) :=
      hd_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz₀)
    rw [hev.deriv_eq]
    have hd := (((hasDerivAt_id' z₀).const_mul (27 / 40 : ℂ)).const_add (1 : ℂ)).deriv
    simpa only [mul_one] using hd
  apply hne
  change deriv g z₀ + (lam : ℂ) * (z₀ * deriv (deriv g) z₀) = 0
  rw [hd1, hd2]; norm_num [lam, z₀]

private lemma neg_half_clausenConvOp_setup {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ((-1 / 2 : ℝ) : ℂ) ≠ 0 ∧ ‖((-1 / 2 : ℝ) : ℂ)‖ < min 1 (min (b + 1) (c + 1)) ∧
      IsDixitPalClass (1 / 4 : ℂ) (1 / 2) 0 (fun z : ℂ ↦ z + (1 / 16 : ℂ) * z ^ 2) ∧
      IsNonnegCoeffAnalytic (fun z : ℂ ↦ z + (1 / 16 : ℂ) * z ^ 2) ∧
      ((1 / 2 : ℝ) - 0) * ‖(1 / 4 : ℂ)‖ < 1 ∧
      taylorCoeffZero
          (clausenConvOp ((-1 / 2 : ℝ) : ℂ) (b : ℂ) (c : ℂ)
            (fun z : ℂ ↦ z + (1 / 16 : ℂ) * z ^ 2)) 2 =
        ((clausenCoeffR (-1 / 2) b c 1 * (1 / 16) : ℝ) : ℂ) := by
  obtain ⟨hdp, hv, htc_f⟩ := quad_dixitPal_and_nonneg (c := 1 / 16) (A := 1 / 2) (τ := (1 / 4 : ℂ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [norm_div, norm_one])
  have hf_eq : (fun z : ℂ ↦ z + (((1 / 16 : ℝ) : ℂ)) * z ^ 2) =
      fun z : ℂ ↦ z + (1 / 16 : ℂ) * z ^ 2 := by
    ext z; norm_num
  rw [hf_eq] at hdp hv htc_f
  have ha_ne : ((-1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num
  have ha_norm : ‖((-1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by norm_num
  have ha_min : ‖((-1 / 2 : ℝ) : ℂ)‖ < min 1 (min (b + 1) (c + 1)) := by
    rw [ha_norm, lt_min_iff, lt_min_iff]
    exact ⟨by norm_num, by linarith, by linarith⟩
  have hnorm_lt : ((1 / 2 : ℝ) - 0) * ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have hnr := nonResonantLower_succ_of_pos hb hc
  have htc_f2 : taylorCoeffZero (fun z : ℂ ↦ z + (1 / 16 : ℂ) * z ^ 2) 2 =
      ((1 / 16 : ℝ) : ℂ) := by
    simpa using htc_f 0
  have htc2 : taylorCoeffZero
      (clausenConvOp ((-1 / 2 : ℝ) : ℂ) (b : ℂ) (c : ℂ)
        (fun z : ℂ ↦ z + (1 / 16 : ℂ) * z ^ 2)) 2 =
      ((clausenCoeffR (-1 / 2) b c 1 * (1 / 16) : ℝ) : ℂ) := by
    rw [taylorCoeffZero_clausenConvOp_succ hnr hv.isNormalizedAnalytic.differentiableOn 1,
      ← taylorCoeffZero_shiftedClausen_succ hnr 1,
      taylorCoeffZero_shiftedClausen_ofReal (-1 / 2) hb hc 1, htc_f2, ← Complex.ofReal_mul]
  exact ⟨ha_ne, ha_min, hdp, hv, hnorm_lt, htc2⟩

private lemma neg_half_gamma_values :
    0 < Real.Gamma (1 / 2) ∧
      Real.Gamma (3 / 2) = (1 / 2) * Real.Gamma (1 / 2) ∧
      Real.Gamma (5 / 2) = (3 / 4) * Real.Gamma (1 / 2) ∧
      Real.Gamma (7 / 2) = (15 / 8) * Real.Gamma (1 / 2) := by
  have hG12 : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hG32 : Real.Gamma (3 / 2) = (1 / 2) * Real.Gamma (1 / 2) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hG52 : Real.Gamma (5 / 2) = (3 / 4) * Real.Gamma (1 / 2) := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG32]; ring
  have hG72 : Real.Gamma (7 / 2) = (15 / 8) * Real.Gamma (1 / 2) := by
    rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG52]; ring
  exact ⟨hG12, hG32, hG52, hG72⟩

/-- Counterexample showing real `0 < a` is indispensable for `IsLambdaUpperConvexNonneg`
membership in Theorem 3: at `a = -1/2`, `b = 1`, `c = 2`, `lam = 0`,
`α = 4/3`, `A = 1/2`, `B = 0`, `τ = 1/4`, `f(z) = z + (1/16) z^2` satisfies `(a : ℂ) ≠ 0`,
`‖(a : ℂ)‖ < min 1 (min (b + 1) (c + 1))`, `f ∈ IsDixitPalClass τ A B ∩ IsNonnegCoeffAnalytic`,
`(A - B) * ‖τ‖ < 1`, and the Gamma inequality with `‖(a : ℂ)‖`, yet
`clausenConvOp (-1/2) 1 2 f ∉ IsLambdaUpperConvexNonneg 0 (4/3)` because its second Taylor
coefficient is `-1/96 < 0`. -/
theorem not_theorem3_of_neg_half :
    let f : ℂ → ℂ := fun z ↦ z + (1 / 16 : ℂ) * z ^ 2
    let a : ℝ := -1 / 2
    let b : ℝ := 1
    let c : ℝ := 2
    let lam : ℝ := 0
    let α : ℝ := 4 / 3
    let A : ℝ := 1 / 2
    let B : ℝ := 0
    let τ : ℂ := 1 / 4
    (a : ℂ) ≠ 0 ∧ ‖(a : ℂ)‖ < min 1 (min (b + 1) (c + 1)) ∧
      IsDixitPalClass τ A B f ∧ IsNonnegCoeffAnalytic f ∧ (A - B) * ‖τ‖ < 1 ∧
      ((b * c * Real.Gamma (1 - ‖(a : ℂ)‖) / (c - b) *
        (((1 - α - b * (1 - α * lam)) * Real.Gamma b) / Real.Gamma (1 - ‖(a : ℂ)‖ + b) -
          ((1 - α - c * (1 - α * lam)) * Real.Gamma c) / Real.Gamma (1 - ‖(a : ℂ)‖ + c))) *
        ((A - B) * ‖τ‖ / (1 - (A - B) * ‖τ‖)) ≤ α - 1) ∧
      ¬ IsLambdaUpperConvexNonneg lam α (clausenConvOp (a : ℂ) (b : ℂ) (c : ℂ) f) := by
  intro f a b c lam α A B τ
  obtain ⟨ha_ne, ha_min, hdp, hv, hnorm_lt, htc2⟩ :=
    neg_half_clausenConvOp_setup (b := b) (c := c) (by norm_num [b]) (by norm_num [c])
  have hineq : (b * c * Real.Gamma (1 - ‖(a : ℂ)‖) / (c - b) *
      (((1 - α - b * (1 - α * lam)) * Real.Gamma b) / Real.Gamma (1 - ‖(a : ℂ)‖ + b) -
        ((1 - α - c * (1 - α * lam)) * Real.Gamma c) / Real.Gamma (1 - ‖(a : ℂ)‖ + c))) *
      ((A - B) * ‖τ‖ / (1 - (A - B) * ‖τ‖)) ≤ α - 1 := by
    obtain ⟨hG12, hG32, hG52, -⟩ := neg_half_gamma_values
    rw [show ‖(a : ℂ)‖ = 1 / 2 by norm_num [a], show ‖τ‖ = 1 / 4 by norm_num [τ]]
    dsimp [b, c, lam, α, A, B]
    rw [show (1 - (1 / 2 : ℝ) : ℝ) = 1 / 2 by norm_num,
      show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num,
      show (1 / 2 + 2 : ℝ) = 5 / 2 by norm_num,
      Real.Gamma_one, Real.Gamma_two, hG32, hG52]
    have heval : (1 * 2 * Real.Gamma (1 / 2) / (2 - 1) *
        (((1 - 4 / 3 - 1 * (1 - 4 / 3 * 0)) * 1) / ((1 / 2) * Real.Gamma (1 / 2)) -
          ((1 - 4 / 3 - 2 * (1 - 4 / 3 * 0)) * 1) / ((3 / 4) * Real.Gamma (1 / 2)))) *
        ((1 / 2 - 0) * (1 / 4) / (1 - (1 / 2 - 0) * (1 / 4))) = 8 / 63 := by
      field_simp [hG12.ne']; ring
    rw [heval]; norm_num
  refine ⟨ha_ne, ha_min, hdp, hv, hnorm_lt, hineq, fun hcv ↦ ?_⟩
  have h2 := ((isNonnegCoeffAnalytic_iff.mp (isLambdaUpperConvexNonneg_iff.mp hcv).2).2 2 le_rfl).2
  have hC1 : clausenCoeffR a b c 1 = -1 / 6 := by
    rw [clausenCoeffR_def]; simp [ascPochhammer_one, a, b, c]; norm_num
  rw [htc2, Complex.ofReal_re, hC1] at h2
  norm_num at h2

/-- Sufficient condition for the Clausen convolution `clausenConvOp a (b : ℂ) (c : ℂ) f` to belong
to `IsLambdaUpperStarlike lam α` for `f ∈ IsDixitPalClass τ A B` under `0 < b`, `0 < c`, `c ≠ b`,
`b ≠ 1`, `c ≠ 1`, `-1 ≤ B ≤ A ≤ 1`, and `(A - B) * ‖τ‖ < 1`. -/
theorem isLambdaUpperStarlike_clausenConvOp {a : ℂ} (ha1 : ‖a‖ < 1)
    {b c lam α A B : ℝ} {τ : ℂ} {f : ℂ → ℂ}
    (hb : 0 < b) (hc : 0 < c) (hbc : c ≠ b) (hb1 : b ≠ 1) (hc1 : c ≠ 1)
    (hα : 1 < α) (hlam0 : 0 ≤ lam) (hlam_ub : lam ≤ (3 - 2 * α) / (2 * α - 1))
    (hB1 : -1 ≤ B) (hBA : B ≤ A) (hA1 : A ≤ 1)
    (hABτ : (A - B) * ‖τ‖ < 1) (hf : IsDixitPalClass τ A B f)
    (hineq : (((1 - α * lam) * b * c * Real.Gamma (1 - ‖a‖) / (c - b) *
      (Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
        Real.Gamma c / Real.Gamma (1 - ‖a‖ + c))) -
      (α * (1 - lam) * b * c / ((‖a‖ - 1) * (b - 1) * (c - 1))) *
        (Real.Gamma (2 - ‖a‖) / (c - b) *
          ((c - 1) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
            (b - 1) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) - 1)) *
      ((A - B) * ‖τ‖ / (1 - (A - B) * ‖τ‖)) ≤ α - 1) :
    IsLambdaUpperStarlike lam α (clausenConvOp a (b : ℂ) (c : ℂ) f) := by
  have hfn : IsNormalizedAnalytic f := (isDixitPalClass_iff.mp hf).1
  have hnr := nonResonantLower_succ_of_pos hb hc
  have hconv_n := isNormalizedAnalytic_clausenConvOp (a := a) hnr hfn
  have hw_pos : ∀ n : ℕ, 0 < (n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α :=
    starlike_weight_pos hα hlam0 hlam_ub
  have hterm_le : ∀ n : ℕ,
      ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
          ‖taylorCoeffZero (clausenConvOp a (b : ℂ) (c : ℂ) f) (n + 2)‖ ≤
        ((A - B) * ‖τ‖) *
          ((((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) / (n + 2 : ℝ)) *
            clausenCoeffR ‖a‖ b c (n + 1)) := by
    intro n
    rw [taylorCoeffZero_clausenConvOp_succ hnr hfn.differentiableOn (n + 1),
      ← taylorCoeffZero_shiftedClausen_succ hnr (n + 1), norm_mul]
    have hcoeff_le := norm_taylorCoeffZero_shiftedClausen_le a hb hc n
    have hdp_le : ‖taylorCoeffZero f (n + 2)‖ ≤ (A - B) * ‖τ‖ / (n + 2 : ℝ) := by
      simpa using norm_taylorCoeffZero_le_of_isDixitPalClass hB1 hBA hA1 hf
        (by omega : 2 ≤ n + 2)
    have hn2 : (n + 2 : ℝ) ≠ 0 := by positivity
    calc ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
          (‖taylorCoeffZero (shiftedClausen a (b : ℂ) (c : ℂ)) (n + 2)‖ *
            ‖taylorCoeffZero f (n + 2)‖)
        ≤ ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
            (clausenCoeffR ‖a‖ b c (n + 1) * ((A - B) * ‖τ‖ / (n + 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hcoeff_le hdp_le (norm_nonneg _)
              (clausenCoeffR_nonneg_of_nonneg (norm_nonneg a) hb hc (n + 1)))
            (hw_pos n).le
      _ = ((A - B) * ‖τ‖) *
          ((((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) / (n + 2 : ℝ)) *
            clausenCoeffR ‖a‖ b c (n + 1)) := by
          field_simp [hn2]
  have hs_maj := (hasSum_thm4_clausenCoeffR (lam := lam) (α := α) ha1 hb hc hb1 hc1
    hbc).mul_left ((A - B) * ‖τ‖)
  have hsum : Summable (fun n : ℕ ↦
      ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
        ‖taylorCoeffZero (clausenConvOp a (b : ℂ) (c : ℂ) f) (n + 2)‖) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hw_pos n).le (norm_nonneg _)) hterm_le
      hs_maj.summable
  have htsum_le : (∑' n : ℕ,
      ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
        ‖taylorCoeffZero (clausenConvOp a (b : ℂ) (c : ℂ) f) (n + 2)‖) ≤ α - 1 := by
    have h1 := Summable.tsum_le_tsum hterm_le hsum hs_maj.summable
    rw [hs_maj.tsum_eq] at h1
    have h1_ab : 0 < 1 - (A - B) * ‖τ‖ := sub_pos.mpr hABτ
    set S₄ : ℝ := ((1 - α * lam) * b * c * Real.Gamma (1 - ‖a‖) / (c - b) *
      (Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) - Real.Gamma c / Real.Gamma (1 - ‖a‖ + c))) -
      (α * (1 - lam) * b * c / ((‖a‖ - 1) * (b - 1) * (c - 1))) *
        (Real.Gamma (2 - ‖a‖) / (c - b) *
          ((c - 1) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
            (b - 1) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) - 1)
    have hineq' : S₄ * ((A - B) * ‖τ‖) ≤ (α - 1) * (1 - (A - B) * ‖τ‖) := by
      rw [← mul_div_assoc, div_le_iff₀ h1_ab] at hineq
      simpa [S₄] using hineq
    have hbound : ((A - B) * ‖τ‖) * (S₄ + (α - 1)) ≤ α - 1 := by linarith
    exact h1.trans hbound
  exact isLambdaUpperStarlike_of_norm_summable_le hα hlam0 hlam_ub hconv_n hsum htsum_le

/-- Sufficient condition for `clausenConvOp (a : ℂ) (b : ℂ) (c : ℂ) f` to belong to
`IsLambdaUpperStarlikeNonneg lam α` for `f ∈ IsDixitPalClass τ A B ∩ IsNonnegCoeffAnalytic` under
`0 < a < 1`, `0 < b`, `0 < c`, `c ≠ b`, `b ≠ 1`, `c ≠ 1`, `-1 ≤ B ≤ A ≤ 1`, and
`(A - B) * ‖τ‖ < 1`. -/
theorem isLambdaUpperStarlikeNonneg_clausenConvOp {a b c lam α A B : ℝ} {τ : ℂ} {f : ℂ → ℂ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hc : 0 < c) (hbc : c ≠ b) (hb1 : b ≠ 1)
    (hc1 : c ≠ 1) (hα : 1 < α) (hlam0 : 0 ≤ lam) (hlam_ub : lam ≤ (3 - 2 * α) / (2 * α - 1))
    (hB1 : -1 ≤ B) (hBA : B ≤ A) (hA1 : A ≤ 1)
    (hABτ : (A - B) * ‖τ‖ < 1) (hf : IsDixitPalClass τ A B f) (hfV : IsNonnegCoeffAnalytic f)
    (hineq : (((1 - α * lam) * b * c * Real.Gamma (1 - a) / (c - b) *
      (Real.Gamma b / Real.Gamma (1 - a + b) - Real.Gamma c / Real.Gamma (1 - a + c))) -
      (α * (1 - lam) * b * c / ((a - 1) * (b - 1) * (c - 1))) *
        (Real.Gamma (2 - a) / (c - b) *
          ((c - 1) * Real.Gamma b / Real.Gamma (1 - a + b) -
            (b - 1) * Real.Gamma c / Real.Gamma (1 - a + c)) - 1)) *
      ((A - B) * ‖τ‖ / (1 - (A - B) * ‖τ‖)) ≤ α - 1) :
    IsLambdaUpperStarlikeNonneg lam α (clausenConvOp (a : ℂ) (b : ℂ) (c : ℂ) f) := by
  have hnorm_a : ‖(a : ℂ)‖ = a := by
    rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
  have hst := isLambdaUpperStarlike_clausenConvOp (by rwa [hnorm_a])
    hb hc hbc hb1 hc1 hα hlam0 hlam_ub hB1 hBA hA1 hABτ hf
    (by simpa only [hnorm_a] using hineq)
  have hsV := isNonnegCoeffAnalytic_shiftedClausen_of_pos ha0 hb hc
  refine isLambdaUpperStarlikeNonneg_iff.mpr ⟨hst, ?_⟩
  rw [clausenConvOp_def]
  exact hsV.hadamardProd hfV

/-- Joint non-degenerate witness for `isLambdaUpperStarlikeNonneg_clausenConvOp` at `a = 1/5`,
`b = 2`, `c = 3`, `lam = 1/10`, `α = 4/3`, `A = 1/2`, `B = 0`, `τ = 1/4`,
`f(z) = z + (1/16) z^2`. -/
theorem isLambdaUpperStarlikeNonneg_clausenConvOp_witness :
    let f : ℂ → ℂ := fun z ↦ z + (1 / 16 : ℂ) * z ^ 2
    IsDixitPalClass (1 / 4 : ℂ) (1 / 2) 0 f ∧ IsNonnegCoeffAnalytic f ∧
      IsLambdaUpperStarlikeNonneg (1 / 10) (4 / 3)
        (clausenConvOp ((1 / 5 : ℝ) : ℂ) ((2 : ℝ) : ℂ) ((3 : ℝ) : ℂ) f) := by
  intro f
  obtain ⟨hdp, hv, -⟩ := quad_dixitPal_and_nonneg (c := 1 / 16) (A := 1 / 2) (τ := (1 / 4 : ℂ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [norm_div, norm_one])
  have hf_eq : (fun z : ℂ ↦ z + (((1 / 16 : ℝ) : ℂ)) * z ^ 2) = f := by ext z; norm_num [f]
  rw [hf_eq] at hdp hv
  refine ⟨hdp, hv, isLambdaUpperStarlikeNonneg_clausenConvOp (a := 1 / 5) (b := 2) (c := 3)
    (lam := 1 / 10) (α := 4 / 3) (A := 1 / 2) (B := 0) (τ := (1 / 4 : ℂ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hdp hv ?_⟩
  have hG45 : 0 < Real.Gamma (4 / 5) := Real.Gamma_pos_of_pos (by norm_num)
  have hG95 : Real.Gamma (9 / 5) = (4 / 5) * Real.Gamma (4 / 5) := by
    rw [show (9 / 5 : ℝ) = 4 / 5 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hG145 : Real.Gamma (14 / 5) = (9 / 5) * Real.Gamma (9 / 5) := by
    rw [show (14 / 5 : ℝ) = 9 / 5 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hG195 : Real.Gamma (19 / 5) = (14 / 5) * Real.Gamma (14 / 5) := by
    rw [show (19 / 5 : ℝ) = 14 / 5 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two,
      mul_one]
  rw [show (1 - (1 / 5 : ℝ) : ℝ) = 4 / 5 by norm_num,
    show (2 - (1 / 5 : ℝ) : ℝ) = 9 / 5 by norm_num,
    show (4 / 5 + 2 : ℝ) = 14 / 5 by norm_num,
    show (4 / 5 + 3 : ℝ) = 19 / 5 by norm_num,
    Real.Gamma_two, hG3, hG195, hG145, hG95]
  have hnorm_t : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  rw [hnorm_t]
  have heval : (((1 - 4 / 3 * (1 / 10)) * 2 * 3 * Real.Gamma (4 / 5) / (3 - 2) *
      (1 / (9 / 5 * (4 / 5 * Real.Gamma (4 / 5))) -
        2 / (14 / 5 * (9 / 5 * (4 / 5 * Real.Gamma (4 / 5)))))) -
      (4 / 3 * (1 - 1 / 10) * 2 * 3 / ((1 / 5 - 1) * (2 - 1) * (3 - 1))) *
        (4 / 5 * Real.Gamma (4 / 5) / (3 - 2) *
          ((3 - 1) * 1 / (9 / 5 * (4 / 5 * Real.Gamma (4 / 5))) -
            (2 - 1) * 2 / (14 / 5 * (9 / 5 * (4 / 5 * Real.Gamma (4 / 5))))) - 1)) *
      ((1 / 2 - 0) * (1 / 4) / (1 - (1 / 2 - 0) * (1 / 4))) = -16 / 441 := by
    field_simp [hG45.ne']; ring
  rw [heval]
  norm_num

/-- Counterexample showing `(A - B) * ‖τ‖ < 1` is indispensable for the upper-starlike
convolution criterion without division by zero: at `A = 1`, `B = 0`, `τ = 2`
(`(A - B) * ‖τ‖ = 2`), `a = 9/10`, `b = 10`, `c = 11`, `lam = 0`, `α = 11/10`, `f(z) = z + z^2`
lies in `IsDixitPalClass 2 1 0` and `IsNonnegCoeffAnalytic` and satisfies the Gamma inequality
with nonzero denominator `-1`, yet
`clausenConvOp (9/10) 10 11 f ∉ IsLambdaUpperStarlikeNonneg 0 (11/10)`. -/
theorem not_theorem4_without_norm_lt_one :
    let f : ℂ → ℂ := fun z ↦ z + z ^ 2
    let a : ℝ := 9 / 10
    let b : ℝ := 10
    let c : ℝ := 11
    let lam : ℝ := 0
    let α : ℝ := 11 / 10
    let A : ℝ := 1
    let B : ℝ := 0
    let τ : ℂ := 2
    IsDixitPalClass τ A B f ∧ IsNonnegCoeffAnalytic f ∧ (A - B) * ‖τ‖ = 2 ∧
      ((((1 - α * lam) * b * c * Real.Gamma (1 - a) / (c - b) *
        (Real.Gamma b / Real.Gamma (1 - a + b) - Real.Gamma c / Real.Gamma (1 - a + c))) -
        (α * (1 - lam) * b * c / ((a - 1) * (b - 1) * (c - 1))) *
          (Real.Gamma (2 - a) / (c - b) *
            ((c - 1) * Real.Gamma b / Real.Gamma (1 - a + b) -
              (b - 1) * Real.Gamma c / Real.Gamma (1 - a + c)) - 1)) *
        ((A - B) * ‖τ‖ / (1 - (A - B) * ‖τ‖)) ≤ α - 1) ∧
      ¬ IsLambdaUpperStarlikeNonneg lam α (clausenConvOp (a : ℂ) (b : ℂ) (c : ℂ) f) := by
  intro f a b c lam α A B τ
  obtain ⟨hdp, hv, htc_f⟩ := quad_dixitPal_and_nonneg (c := 1) (A := 1) (τ := (2 : ℂ))
    zero_le_one zero_lt_one (by norm_num) (by norm_num)
  have hf_eq : (fun z : ℂ ↦ z + ((1 : ℝ) : ℂ) * z ^ 2) = f := by ext z; norm_num [f]
  rw [hf_eq] at hdp hv htc_f
  change IsDixitPalClass τ A B f at hdp
  have htc_f' : ∀ m : ℕ, taylorCoeffZero f (m + 2) = if m = 0 then (1 : ℂ) else 0 :=
    fun m ↦ by simpa using htc_f m
  have hnorm2 : (A - B) * ‖τ‖ = 2 := by norm_num [A, B, τ]
  have hineq : ((((1 - α * lam) * b * c * Real.Gamma (1 - a) / (c - b) *
      (Real.Gamma b / Real.Gamma (1 - a + b) - Real.Gamma c / Real.Gamma (1 - a + c))) -
      (α * (1 - lam) * b * c / ((a - 1) * (b - 1) * (c - 1))) *
        (Real.Gamma (2 - a) / (c - b) *
          ((c - 1) * Real.Gamma b / Real.Gamma (1 - a + b) -
            (b - 1) * Real.Gamma c / Real.Gamma (1 - a + c)) - 1)) *
      ((A - B) * ‖τ‖ / (1 - (A - B) * ‖τ‖))) ≤ α - 1 := by
    have hs := hasSum_thm4_clausenCoeffR (x := a) (b := b) (c := c) (lam := lam) (α := α)
      (by norm_num [a]) (by norm_num [b]) (by norm_num [c])
      (by norm_num [b]) (by norm_num [c]) (by norm_num [b, c])
    have hw_nn : ∀ n : ℕ,
        0 ≤ (((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) / (n + 2 : ℝ)) *
          clausenCoeffR a b c (n + 1) :=
      fun n ↦ mul_nonneg
        (div_nonneg
          (starlike_weight_pos (by norm_num [α]) (by norm_num [lam]) (by norm_num [lam, α]) n).le
          (by positivity))
        (clausenCoeffR_nonneg_of_nonneg (by norm_num [a]) (by norm_num [b]) (by norm_num [c])
          (n + 1))
    have h0_le := hs.summable.sum_le_tsum (Finset.range 1) fun n _ ↦ hw_nn n
    rw [hs.tsum_eq, Finset.sum_range_one] at h0_le
    have hC1 : clausenCoeffR a b c 1 = 3 / 4 := by
      rw [clausenCoeffR_def]; simp [ascPochhammer_one, a, b, c]; norm_num
    rw [hC1] at h0_le
    have hS_pos : 0 < ((1 - α * lam) * b * c * Real.Gamma (1 - a) / (c - b) *
        (Real.Gamma b / Real.Gamma (1 - a + b) - Real.Gamma c / Real.Gamma (1 - a + c))) -
        (α * (1 - lam) * b * c / ((a - 1) * (b - 1) * (c - 1))) *
          (Real.Gamma (2 - a) / (c - b) *
            ((c - 1) * Real.Gamma b / Real.Gamma (1 - a + b) -
              (b - 1) * Real.Gamma c / Real.Gamma (1 - a + c)) - 1) := by
      norm_num [lam, α] at h0_le ⊢; linarith
    rw [hnorm2]
    exact (mul_nonpos_of_nonneg_of_nonpos hS_pos.le (by norm_num)).trans (by norm_num [α])
  refine ⟨hdp, hv, hnorm2, hineq, fun hst ↦ ?_⟩
  have hsV := isNonnegCoeffAnalytic_shiftedClausen_of_pos (a := a) (b := b) (c := c)
    (by norm_num [a]) (by norm_num [b]) (by norm_num [c])
  have hconvV : IsNonnegCoeffAnalytic (clausenConvOp (a : ℂ) (b : ℂ) (c : ℂ) f) := by
    rw [clausenConvOp_def]; exact hsV.hadamardProd hv
  have hle := ((isLambdaUpperStarlikeNonneg_iff_summable_le (by norm_num : (1 : ℝ) < α)
    le_rfl (by norm_num [lam, α]) hconvV).mp hst).2
  have hnr := nonResonantLower_succ_of_pos (b := b) (c := c) (by norm_num [b]) (by norm_num [c])
  have hterm : (fun n : ℕ ↦
      ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
        (taylorCoeffZero (clausenConvOp (a : ℂ) (b : ℂ) (c : ℂ) f) (n + 2)).re) =
      fun n : ℕ ↦ if n = 0 then (27 / 40 : ℝ) else 0 := by
    ext n
    rw [taylorCoeffZero_clausenConvOp_succ hnr hv.isNormalizedAnalytic.differentiableOn (n + 1),
      ← taylorCoeffZero_shiftedClausen_succ hnr (n + 1),
      taylorCoeffZero_shiftedClausen_ofReal a (by norm_num [b]) (by norm_num [c]) (n + 1),
      htc_f' n]
    cases n with
    | zero =>
      have hC1 : clausenCoeffR a b c 1 = 3 / 4 := by
        rw [clausenCoeffR_def]; simp [ascPochhammer_one, a, b, c]; norm_num
      rw [hC1]; norm_num [lam, α]
    | succ m => simp
  have hsingle : HasSum (fun n : ℕ ↦ if n = 0 then (27 / 40 : ℝ) else 0) (27 / 40) :=
    hasSum_single 0 fun n hn ↦ by simp [hn]
  rw [hterm, hsingle.tsum_eq] at hle
  norm_num [α] at hle

/-- Counterexample showing real `0 < a` is indispensable for `IsLambdaUpperStarlikeNonneg`
membership in Theorem 4: at `a = -1/2`, `b = 2`, `c = 3`, `lam = 0`,
`α = 4/3`, `A = 1/2`, `B = 0`, `τ = 1/4`, `f(z) = z + (1/16) z^2` satisfies `(a : ℂ) ≠ 0`,
`‖(a : ℂ)‖ < min 1 (min (b + 1) (c + 1))`, `f ∈ IsDixitPalClass τ A B ∩ IsNonnegCoeffAnalytic`,
`(A - B) * ‖τ‖ < 1`, and the Gamma inequality with `‖(a : ℂ)‖` (`0 ≤ 1/3`), yet
`clausenConvOp (-1/2) 2 3 f ∉ IsLambdaUpperStarlikeNonneg 0 (4/3)` because its second Taylor
coefficient is `-1/64 < 0`. -/
theorem not_theorem4_of_neg_half :
    let f : ℂ → ℂ := fun z ↦ z + (1 / 16 : ℂ) * z ^ 2
    let a : ℝ := -1 / 2
    let b : ℝ := 2
    let c : ℝ := 3
    let lam : ℝ := 0
    let α : ℝ := 4 / 3
    let A : ℝ := 1 / 2
    let B : ℝ := 0
    let τ : ℂ := 1 / 4
    (a : ℂ) ≠ 0 ∧ ‖(a : ℂ)‖ < min 1 (min (b + 1) (c + 1)) ∧
      IsDixitPalClass τ A B f ∧ IsNonnegCoeffAnalytic f ∧ (A - B) * ‖τ‖ < 1 ∧
      ((((1 - α * lam) * b * c * Real.Gamma (1 - ‖(a : ℂ)‖) / (c - b) *
        (Real.Gamma b / Real.Gamma (1 - ‖(a : ℂ)‖ + b) -
          Real.Gamma c / Real.Gamma (1 - ‖(a : ℂ)‖ + c))) -
        (α * (1 - lam) * b * c / ((‖(a : ℂ)‖ - 1) * (b - 1) * (c - 1))) *
          (Real.Gamma (2 - ‖(a : ℂ)‖) / (c - b) *
            ((c - 1) * Real.Gamma b / Real.Gamma (1 - ‖(a : ℂ)‖ + b) -
              (b - 1) * Real.Gamma c / Real.Gamma (1 - ‖(a : ℂ)‖ + c)) - 1)) *
        ((A - B) * ‖τ‖ / (1 - (A - B) * ‖τ‖)) ≤ α - 1) ∧
      ¬ IsLambdaUpperStarlikeNonneg lam α (clausenConvOp (a : ℂ) (b : ℂ) (c : ℂ) f) := by
  intro f a b c lam α A B τ
  obtain ⟨ha_ne, ha_min, hdp, hv, hnorm_lt, htc2⟩ :=
    neg_half_clausenConvOp_setup (b := b) (c := c) (by norm_num [b]) (by norm_num [c])
  have hineq : ((((1 - α * lam) * b * c * Real.Gamma (1 - ‖(a : ℂ)‖) / (c - b) *
      (Real.Gamma b / Real.Gamma (1 - ‖(a : ℂ)‖ + b) -
        Real.Gamma c / Real.Gamma (1 - ‖(a : ℂ)‖ + c))) -
      (α * (1 - lam) * b * c / ((‖(a : ℂ)‖ - 1) * (b - 1) * (c - 1))) *
        (Real.Gamma (2 - ‖(a : ℂ)‖) / (c - b) *
          ((c - 1) * Real.Gamma b / Real.Gamma (1 - ‖(a : ℂ)‖ + b) -
            (b - 1) * Real.Gamma c / Real.Gamma (1 - ‖(a : ℂ)‖ + c)) - 1)) *
      ((A - B) * ‖τ‖ / (1 - (A - B) * ‖τ‖))) ≤ α - 1 := by
    obtain ⟨hG12, hG32, hG52, hG72⟩ := neg_half_gamma_values
    have hG3 : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two,
        mul_one]
    rw [show ‖(a : ℂ)‖ = 1 / 2 by norm_num [a], show ‖τ‖ = 1 / 4 by norm_num [τ]]
    dsimp [b, c, lam, α, A, B]
    rw [show (1 - (1 / 2 : ℝ) : ℝ) = 1 / 2 by norm_num,
      show (2 - (1 / 2 : ℝ) : ℝ) = 3 / 2 by norm_num,
      show (1 / 2 + 2 : ℝ) = 5 / 2 by norm_num,
      show (1 / 2 + 3 : ℝ) = 7 / 2 by norm_num,
      Real.Gamma_two, hG3, hG32, hG52, hG72]
    have heval : (((1 - 4 / 3 * 0) * 2 * 3 * Real.Gamma (1 / 2) / (3 - 2) *
        (1 / ((3 / 4) * Real.Gamma (1 / 2)) - 2 / ((15 / 8) * Real.Gamma (1 / 2)))) -
        (4 / 3 * (1 - 0) * 2 * 3 / ((1 / 2 - 1) * (2 - 1) * (3 - 1))) *
          ((1 / 2) * Real.Gamma (1 / 2) / (3 - 2) *
            ((3 - 1) * 1 / ((3 / 4) * Real.Gamma (1 / 2)) -
              (2 - 1) * 2 / ((15 / 8) * Real.Gamma (1 / 2))) - 1)) *
        ((1 / 2 - 0) * (1 / 4) / (1 - (1 / 2 - 0) * (1 / 4))) = 0 := by
      field_simp [hG12.ne']; ring
    rw [heval]; norm_num
  refine ⟨ha_ne, ha_min, hdp, hv, hnorm_lt, hineq, fun hst ↦ ?_⟩
  have h2 :=
    ((isNonnegCoeffAnalytic_iff.mp (isLambdaUpperStarlikeNonneg_iff.mp hst).2).2 2 le_rfl).2
  have hC1 : clausenCoeffR a b c 1 = -1 / 4 := by
    rw [clausenCoeffR_def]; simp [ascPochhammer_one, a, b, c]; norm_num
  rw [htc2, Complex.ofReal_re, hC1] at h2
  norm_num at h2

end Papers.arxiv_2301_12927

end
