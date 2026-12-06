module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Chandrasekran, D. J. Prabhakaran,
   "Univalent Functions involving Generalized Hypergeometric Series", arXiv:2308.04165 (v1),
   https://arxiv.org/abs/2308.04165. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04165.Section2Moments
public import Papers.arxiv_2308_04165.Section3Moments

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Counterexamples for `arxiv-2308.04165`

Genuine-carrier counterexamples for every compiled-source discrepancy in
`main.tex` (`arXiv:2308.04165v1`, `2023-08-08`), inside the
paper's standing hypotheses. See `Papers/arxiv-2308.04165/README.md#formalization-notes`.

## Main declarations

* `exists_isLambdaUpperStarlikePos_not_isSchlicht`, `exists_isNonnegativeTaylor_not_isSchlicht`,
  `exists_isUpperStarlikeOfOrder_not_isSchlicht`, `exists_isLambdaUpperConvex_not_isSchlicht`.
* `murugu_starlike_missing_cond_counterexample`, `murugu_convex_missing_cond_counterexample`.
* `dixitPal_eq_param_denominator_zero_and_norm_eq_one`, `padmanabhan_remark_lt_one_counterexample`.
* `driverJohnston_nonterminating_diverges`, `driverJohnston_nonterminating_partial_sums_diverge`,
  `lem3eqn1_parts1_to_3_divergent`, `lem3eqn1_part4_pole_and_prefactor`.
* `nonreal_zSeriesFourThree_not_isNonnegativeTaylor`, `thm2_missing_conv_bound_counterexample`,
  `thm4_pole_at_one_and_two`.
* `coffeyJohnston_missing_hyp_counterexample`, `coffeyJohnston_boundary_neg_one_diverges`,
  `coffeyJohnston_strip_zero_conditionally_convergent`,
  `chp5lem3eqn1_divergent_at_unconvergent_shift`, `chp5lem3eqn1_part4_pole_and_prefactor`,
  `nonreal_zSeriesFiveFour_not_isNonnegativeTaylor`, `chp5thm2_missing_conv_bound_counterexample`,
  `chp5thm3_wrong_prefactor_mismatch`, `chp5thm4_pole_at_one_and_three`.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_04165

open Complex Filter Finset Metric Polynomial Topology
open scoped Asymptotics Nat

/-! ### 1. Univalent-Subclass Inclusions and Murugusundaramoorthy Sharpness -/

/-- Counterexample showing `IsLambdaUpperStarlikePos (1 / 10) (4 / 3) ⊈ IsSchlicht`. -/
theorem exists_isLambdaUpperStarlikePos_not_isSchlicht :
    ∃ f : ℂ → ℂ, IsLambdaUpperStarlikePos (1 / 10) (4 / 3) f ∧ ¬ IsSchlicht f :=
  Complex.exists_isLambdaUpperStarlikePos_not_injOn.imp fun _ ⟨hf, h⟩ ↦
    ⟨hf, fun hs ↦ h (Complex.isSchlicht_iff.mp hs).2.1⟩

/-- Counterexample showing `IsNonnegativeTaylor ⊈ IsSchlicht`. -/
theorem exists_isNonnegativeTaylor_not_isSchlicht :
    ∃ f : ℂ → ℂ, IsNonnegativeTaylor f ∧ ¬ IsSchlicht f :=
  exists_isLambdaUpperStarlikePos_not_isSchlicht.imp fun _ ⟨hf, h⟩ ↦ ⟨hf.isNonnegativeTaylor, h⟩

/-- Counterexample showing `IsUpperStarlikeOfOrder (4 / 3) ⊈ IsSchlicht`. -/
theorem exists_isUpperStarlikeOfOrder_not_isSchlicht :
    ∃ f : ℂ → ℂ, IsUpperStarlikeOfOrder (4 / 3) f ∧ ¬ IsSchlicht f :=
  Complex.exists_isUpperStarlikeOfOrder_not_injOn.imp fun _ ⟨hf, h⟩ ↦
    ⟨hf, fun hs ↦ h (Complex.isSchlicht_iff.mp hs).2.1⟩

/-- Counterexample showing `IsLambdaUpperConvex (999 / 1000) (4 / 3) ⊈ IsSchlicht`. -/
theorem exists_isLambdaUpperConvex_not_isSchlicht :
    ∃ f : ℂ → ℂ, IsLambdaUpperConvex (999 / 1000) (4 / 3) f ∧ ¬ IsSchlicht f :=
  Complex.exists_isLambdaUpperConvex_not_injOn.imp fun _ ⟨hf, h⟩ ↦
    ⟨hf, fun hs ↦ h (Complex.isSchlicht_iff.mp hs).2.1⟩

/-- Sharpness witness for Murugusundaramoorthy's starlike lemma at `λ = 1 / 4`, `α = 4 / 3`. -/
theorem murugu_starlike_missing_cond_counterexample :
    ∃ f : ℂ → ℂ, IsNonnegativeTaylor f ∧
      Summable (fun n : ℕ ↦ ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * (1 / 4 : ℝ)) * (4 / 3 : ℝ)) *
        (taylorCoeffZero f (n + 2)).re) ∧
      (∑' n : ℕ, ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * (1 / 4 : ℝ)) * (4 / 3 : ℝ)) *
        (taylorCoeffZero f (n + 2)).re) ≤ (4 / 3 : ℝ) - 1 ∧
      ¬ IsLambdaUpperStarlikePos (1 / 4) (4 / 3) f :=
  Complex.exists_isNonnegativeTaylor_tsum_le_not_isLambdaUpperStarlikePos

/-- Sharpness witness for Murugusundaramoorthy's convex lemma at `λ = 1 / 4`, `α = 4 / 3`. -/
theorem murugu_convex_missing_cond_counterexample :
    ∃ f : ℂ → ℂ, IsNonnegativeTaylor f ∧
      Summable (fun n : ℕ ↦ (n + 2 : ℝ) *
        ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * (1 / 4 : ℝ)) * (4 / 3 : ℝ)) *
        (taylorCoeffZero f (n + 2)).re) ∧
      (∑' n : ℕ, (n + 2 : ℝ) *
        ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * (1 / 4 : ℝ)) * (4 / 3 : ℝ)) *
        (taylorCoeffZero f (n + 2)).re) ≤ (4 / 3 : ℝ) - 1 ∧
      ¬ IsLambdaUpperConvexPos (1 / 4) (4 / 3) f :=
  Complex.exists_isNonnegativeTaylor_tsum_le_not_isLambdaUpperConvexPos

/-! ### 2. Dixit–Pal `B = A` and Padmanabhan Remark -/

private lemma quad_props (c : ℂ) :
    IsNormalizedAnalytic (fun z : ℂ ↦ z + c * z ^ 2) ∧
      (∀ z : ℂ, deriv (fun w : ℂ ↦ w + c * w ^ 2) z = 1 + 2 * c * z) ∧
      taylorCoeffZero (fun z : ℂ ↦ z + c * z ^ 2) 2 = c ∧
      ∀ n : ℕ, 3 ≤ n → taylorCoeffZero (fun z : ℂ ↦ z + c * z ^ 2) n = 0 := by
  have hd (z : ℂ) : HasDerivAt (fun w : ℂ ↦ w + c * w ^ 2) (1 + 2 * c * z) z := by
    simpa [mul_assoc] using
      ((hasDerivAt_id' z).fun_add ((hasDerivAt_pow 2 z).const_mul c)).congr_deriv (by ring)
  let a : ℕ → ℂ := fun n ↦ if n = 1 then 1 else if n = 2 then c else 0
  have hsum (z : ℂ) (_ : z ∈ Metric.ball (0 : ℂ) 1) :
      HasSum (fun n : ℕ ↦ a n * z ^ n) (z + c * z ^ 2) := by
    simpa [Finset.sum_range_succ, a] using hasSum_sum_of_ne_finset_zero
      (f := fun n ↦ a n * z ^ n) (s := Finset.range 3) fun n hn ↦ by
        rw [Finset.mem_range, not_lt] at hn; simp [a, show n ≠ 1 by omega, show n ≠ 2 by omega]
  exact ⟨isNormalizedAnalytic_iff.mpr ⟨fun z _ ↦ (hd z).differentiableAt.differentiableWithinAt,
      by simp, by simpa using (hd 0).deriv⟩, fun z ↦ (hd z).deriv,
    by simpa [a] using taylorCoeffZero_eq_of_hasSum_on_ball hsum 2, fun n hn ↦ by
      rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum n]
      simp [a, show n ≠ 1 by omega, show n ≠ 2 by omega]⟩

/-- At `B = A = 1, τ = 1`, `id` has zero denominator at `0` and `z ↦ z + (1 / 2) * z ^ 2`
attains quotient norm `1` at `z = 1 / 2`. -/
theorem dixitPal_eq_param_denominator_zero_and_norm_eq_one :
    ((-1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1) ∧
      ((1 - 1 : ℝ) : ℂ) * (1 : ℂ) - (1 : ℂ) * (deriv id (0 : ℂ) - 1) = 0 ∧
      ∃ f : ℂ → ℂ, IsNormalizedAnalytic f ∧ (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∧
        ‖(deriv f (1 / 2 : ℂ) - 1) /
          (((1 - 1 : ℝ) : ℂ) * (1 : ℂ) - (1 : ℂ) * (deriv f (1 / 2 : ℂ) - 1))‖ = 1 :=
  ⟨⟨by norm_num, le_rfl, le_rfl⟩, by simp, _, (quad_props (1 / 2)).1,
    by rw [mem_ball_zero_iff]; norm_num, by rw [(quad_props (1 / 2)).2.1]; norm_num⟩

/-- At `β = 1 / 10`, `f z = z + (2 / 5) * z ^ 2` satisfies Padmanabhan's `< 1` inequality on
`Metric.ball 0 1` yet fails `IsDixitPalClass 1 (1 / 10) (-(1 / 10))`. -/
theorem padmanabhan_remark_lt_one_counterexample :
    ((0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) ≤ 1) ∧
      ∃ f : ℂ → ℂ, IsNormalizedAnalytic f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1,
          deriv f z + 1 ≠ 0 ∧ ‖(deriv f z - 1) / (deriv f z + 1)‖ < 1) ∧
        ¬ IsDixitPalClass 1 (1 / 10) (-(1 / 10)) f := by
  obtain ⟨hf_norm, hf_deriv, _, _⟩ := quad_props (2 / 5 : ℂ)
  refine ⟨⟨by norm_num, by norm_num⟩, _, hf_norm, fun z hz ↦ ?_, fun hdp ↦ ?_⟩
  · have hnum : ‖(4 / 5 : ℂ) * z‖ < 4 / 5 := by
      rw [norm_mul, show ‖(4 / 5 : ℂ)‖ = 4 / 5 by norm_num]; linarith [mem_ball_zero_iff.mp hz]
    have htri := norm_sub_norm_le (2 : ℂ) (-((4 / 5 : ℂ) * z))
    rw [sub_neg_eq_add, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num] at htri
    rw [hf_deriv, show 1 + 2 * (2 / 5 : ℂ) * z - 1 = (4 / 5 : ℂ) * z by ring,
      show 1 + 2 * (2 / 5 : ℂ) * z + 1 = 2 + (4 / 5 : ℂ) * z by ring]
    exact ⟨norm_pos_iff.mp (by linarith), by rw [norm_div, div_lt_one (by linarith)]; linarith⟩
  · have hpt := ((isDixitPalClass_padmanabhan_iff (by norm_num) (by norm_num)).mp hdp).2
      (3 / 4 : ℂ) (by rw [mem_ball_zero_iff]; norm_num) |>.2
    rw [hf_deriv] at hpt; norm_num at hpt

/-! ### 3. Driver–Johnston and Section 2 Moment Lemma (`inteq6`, `lem3eqn1`) -/

private lemma natCast_poch (n a : ℕ) : (ascPochhammer ℂ n).eval (a : ℂ) =
    (((ascPochhammer ℝ n).eval (a : ℝ) : ℝ) : ℂ) := by
  simpa using (ofReal_ascPochhammer_eval n (a : ℝ)).symm

private lemma cGamma_eq {z : ℂ} {n : ℕ} (h : z = (n : ℂ) + 1) : Gamma z = (n ! : ℂ) := by
  simpa [h] using Gamma_nat_eq_factorial n

private lemma rGamma_eq {x : ℝ} (n : ℕ) (h : x = (n : ℝ) + 1 := by norm_num) :
    Real.Gamma x = (n ! : ℝ) := by simpa [h] using Real.Gamma_nat_eq_factorial n

private lemma djPre_eval {a b c : ℂ} (na nb nc nd : ℕ) (h1 : c = (na : ℂ) + 1 := by norm_num)
    (h2 : c - a - b = (nb : ℂ) + 1 := by norm_num) (h3 : c - a = (nc : ℂ) + 1 := by norm_num)
    (h4 : c - b = (nd : ℂ) + 1 := by norm_num) :
    driverJohnstonPrefactor a b c = (na ! * nb ! : ℂ) / (nc ! * nd !) := by
  rw [driverJohnstonPrefactor_eq, cGamma_eq h1, cGamma_eq h2, cGamma_eq h3, cGamma_eq h4]

private lemma cjPre_eval {a b c : ℂ} (na nb nc nd : ℕ) (h1 : c = (na : ℂ) + 1 := by norm_num)
    (h2 : c - a - b = (nb : ℂ) + 1 := by norm_num) (h3 : b = (nc : ℂ) + 1 := by norm_num)
    (h4 : c - b = (nd : ℂ) + 1 := by norm_num) :
    coffeyJohnstonPrefactor a b c = (na ! * nb ! : ℂ) / (nc ! * nd !) := by
  rw [coffeyJohnstonPrefactor_eq, cGamma_eq h1, cGamma_eq h2, cGamma_eq h3, cGamma_eq h4]

private lemma poch_mono {m : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (ascPochhammer ℝ m).eval x ≤ (ascPochhammer ℝ m).eval y := by
  induction m with | zero => simp | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact mul_le_mul ih (by linarith) (by positivity)
      (ascPochhammer_eval_nonneg_of_nonneg k (by linarith))

private lemma poch_ge_one {m : ℕ} {x : ℝ} (hx : 1 ≤ x) : 1 ≤ (ascPochhammer ℝ m).eval x :=
  (by rw [ascPochhammer_eval_one]; exact_mod_cast Nat.factorial_pos m :
    (1 : ℝ) ≤ (ascPochhammer ℝ m).eval 1).trans (poch_mono zero_le_one hx)

private lemma poch_quot_swap (k m : ℕ) {x : ℝ} (hx : 0 < x) :
    (ascPochhammer ℝ k).eval x / (ascPochhammer ℝ k).eval (x + (m : ℝ)) =
      (ascPochhammer ℝ m).eval x / (ascPochhammer ℝ m).eval (x + (k : ℝ)) := by
  have h1 := Hypergeometric.ascPochhammer_eval_add k m x
  rw [Nat.add_comm k m] at h1
  rw [div_eq_div_iff (ascPochhammer_eval_pos_of_pos k (by positivity)).ne'
    (ascPochhammer_eval_pos_of_pos m (by positivity)).ne', ← h1,
    Hypergeometric.ascPochhammer_eval_add m k x]

private lemma poch_div_ge {k d : ℕ} {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    1 / (x + k + d) ^ d ≤ (ascPochhammer ℝ k).eval y / (ascPochhammer ℝ k).eval (x + d) := by
  have hden := ascPochhammer_eval_pos_of_pos d (show 0 < x + k by positivity)
  have hpow (m : ℕ) : (ascPochhammer ℝ m).eval (x + k) ≤ (x + k + m) ^ m := by
    induction m with | zero => simp | succ j ih =>
      rw [ascPochhammer_succ_eval, pow_succ, Nat.cast_succ]
      exact mul_le_mul (ih.trans (pow_le_pow_left₀ (by positivity) (by linarith) j))
        (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity) (by positivity)
  exact (one_div_le_one_div_of_le hden (hpow d)).trans
    (((div_le_div_of_nonneg_right (poch_ge_one hx) hden.le).trans_eq
      (poch_quot_swap k d (by linarith)).symm).trans (div_le_div_of_nonneg_right
        (poch_mono (by linarith) hxy) (ascPochhammer_eval_pos_of_pos k (by positivity)).le))

private lemma one_le_tsum_poch_div_succ {k : ℕ} {a b c : ℝ} (hs : Summable (fun n : ℕ ↦
    ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ (k * n)).eval b) /
      ((n ! : ℝ) * (ascPochhammer ℝ (k * n)).eval c) / ((n : ℝ) + 1)))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    1 ≤ ∑' n : ℕ, ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ (k * n)).eval b) /
      ((n ! : ℝ) * (ascPochhammer ℝ (k * n)).eval c) / ((n : ℝ) + 1) := by
  simpa using hs.le_tsum 0 fun n _ ↦ div_nonneg (div_nonneg (mul_nonneg
    (ascPochhammer_eval_nonneg_of_nonneg n ha) (ascPochhammer_eval_nonneg_of_nonneg (k * n) hb))
    (mul_nonneg (Nat.cast_nonneg _)
      (ascPochhammer_eval_pos_of_pos (k * n) hc).le)) (by positivity)

private lemma dj_term_lb (A B D : ℕ) (hABD : 1 ≤ A ∧ 1 ≤ B ∧ 1 ≤ D) {n : ℕ} (hn : 1 ≤ n) :
    (1 / (D + 2 : ℝ) ^ (2 * (D - 1))) * ((2 : ℝ) ^ n / (n : ℝ) ^ (2 * (D - 1))) ≤
      ‖driverJohnstonTerm (A : ℂ) (B : ℂ) ((A + D : ℕ) : ℂ) n‖ := by
  let d : ℕ := D - 1
  have hDd : (D : ℝ) = 1 + (d : ℝ) := by exact_mod_cast (show D = 1 + d by omega)
  let g : ℕ → ℝ := fun k ↦ (n.choose k : ℝ) *
    ((ascPochhammer ℝ k).eval (B + n : ℝ) / (ascPochhammer ℝ k).eval (D + n : ℝ))
  let p : ℝ := ((ascPochhammer ℝ n).eval (A : ℝ) * (ascPochhammer ℝ n).eval (B : ℝ)) /
    ((n ! : ℝ) * (ascPochhammer ℝ n).eval (D : ℝ))
  have hterm (k : ℕ) : ((k !⁻¹ : ℂ) * (ascPochhammer ℂ k).eval (-(n : ℂ)) *
      (ascPochhammer ℂ k).eval ((B : ℂ) + n) *
      ((ascPochhammer ℂ k).eval ((D : ℂ) + n))⁻¹) • (-1 : ℂ) ^ k = (g k : ℂ) := by
    have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
    rw [smul_eq_mul, inv_mul_eq_div,
      Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial (K := ℂ) n k,
      ← Nat.cast_add B n, ← Nat.cast_add D n, natCast_poch, natCast_poch,
      mul_right_comm _ _ ((-1 : ℂ) ^ k), mul_right_comm _ _ ((-1 : ℂ) ^ k),
      mul_right_comm _ _ ((-1 : ℂ) ^ k), hsq, one_mul]
    dsimp only [g]; rw [div_eq_mul_inv]; push_cast; ring
  have hhyper_eq : ordinaryHypergeometric (-(n : ℂ)) ((B : ℂ) + n) ((D : ℂ) + n) (-1) =
      ((∑ k ∈ Finset.range (n + 1), g k : ℝ) : ℂ) := by
    rw [ordinaryHypergeometric_eq_tsum]; simp_rw [hterm]
    simpa using tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
      simp [g, Nat.choose_eq_zero_of_lt (not_lt.mp (Finset.mem_range.not.mp hk))]
  have hhyper_lb : (2 : ℝ) ^ n / (2 * n + D) ^ d ≤ ∑ k ∈ Finset.range (n + 1), g k := by
    rw [← mul_one_div, show (2 : ℝ) ^ n = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) by
      exact_mod_cast (Nat.sum_range_choose n).symm, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1d := poch_div_ge (k := k) (d := d) (x := 1 + (n : ℝ)) (y := (B : ℝ) + n)
      (by simp) (by gcongr; exact_mod_cast hABD.2.1)
    rw [show 1 + (n : ℝ) + d = (D : ℝ) + n by linarith [hDd]] at h1d
    exact (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith [hDd]) d)).trans h1d
  have hpre_lb : 1 / ((n : ℝ) + D) ^ d ≤ p := by
    have hA1 := poch_div_ge (k := n) (d := 0) (x := 1) (y := A) le_rfl (by exact_mod_cast hABD.1)
    have hBD := poch_div_ge (k := n) (d := d) (x := 1) (y := B) le_rfl
      (by exact_mod_cast hABD.2.1)
    simp only [Nat.cast_zero, add_zero, ascPochhammer_eval_one, pow_zero, div_one] at hA1
    rw [← hDd, show (1 : ℝ) + n + d = n + D by linarith] at hBD
    simpa [p, div_mul_div_comm] using mul_le_mul hA1 hBD (by positivity) (by positivity)
  have hden : ((n : ℝ) + D) ^ d * (2 * n + D) ^ d ≤ ((D + 2 : ℝ) * n) ^ (2 * d) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [show 2 * d = d + d by omega, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by nlinarith) d)
      (pow_le_pow_left₀ (by positivity) (by nlinarith) d) (by positivity) (by positivity)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnd : (1 / (D + 2 : ℝ) ^ (2 * d)) ≤
      (1 / ((n : ℝ) + D) ^ d * ((2 : ℝ) ^ n / (2 * n + D) ^ d)) *
        ((n : ℝ) ^ (2 * d) * (1 / 2 : ℝ) ^ n) := by
    have h2n : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    have hnd0 : (n : ℝ) ^ (2 * d) ≠ 0 := pow_ne_zero _ hn0
    calc (1 / (D + 2 : ℝ) ^ (2 * d))
        = (1 / (D + 2 : ℝ) ^ (2 * d)) * ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) := by rw [h2n, mul_one]
      _ = ((2 : ℝ) ^ n / ((D + 2 : ℝ) * n) ^ (2 * d)) *
            ((n : ℝ) ^ (2 * d) * (1 / 2 : ℝ) ^ n) := by
          rw [mul_pow]; field_simp [hnd0]
      _ ≤ (1 / ((n : ℝ) + D) ^ d * ((2 : ℝ) ^ n / (2 * n + D) ^ d)) *
            ((n : ℝ) ^ (2 * d) * (1 / 2 : ℝ) ^ n) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_mul_div_comm, one_mul]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hnorm : ‖driverJohnstonTerm (A : ℂ) (B : ℂ) ((A + D : ℕ) : ℂ) n‖ =
      p * ∑ k ∈ Finset.range (n + 1), g k := by
    rw [driverJohnstonTerm_eq, show ((A + D : ℕ) : ℂ) - A = D by push_cast; ring, hhyper_eq,
      show (ascPochhammer ℂ n).eval (A : ℂ) * (-1 : ℂ) ^ n * (ascPochhammer ℂ n).eval (B : ℂ) /
          ((n ! : ℂ) * (ascPochhammer ℂ n).eval (D : ℂ)) = (-1 : ℂ) ^ n * (p : ℂ) by
        dsimp [p]; simp only [natCast_poch]; push_cast; ring]
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_trans (by positivity) hpre_lb),
      Real.norm_of_nonneg (le_trans (by positivity) hhyper_lb)]
  have hmul := mul_le_mul_of_nonneg_right
    (hnd.trans (mul_le_mul_of_nonneg_right (mul_le_mul hpre_lb hhyper_lb (by positivity)
      (le_trans (by positivity) hpre_lb)) (by positivity)))
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n / (n : ℝ) ^ (2 * d))
  rw [hnorm]
  refine hmul.trans_eq ?_
  have h2n : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hnd0 : (n : ℝ) ^ (2 * d) ≠ 0 := pow_ne_zero _ hn0
  rw [mul_assoc, show ((n : ℝ) ^ (2 * d) * (1 / 2 : ℝ) ^ n) * ((2 : ℝ) ^ n / (n : ℝ) ^ (2 * d)) = 1
    by field_simp [hnd0]; rw [h2n], mul_one]

private lemma dj_ns (A B D : ℕ) (hABD : 1 ≤ A ∧ 1 ≤ B ∧ 1 ≤ D) :
    ¬ Summable (fun n : ℕ ↦ driverJohnstonTerm (A : ℂ) (B : ℂ) ((A + D : ℕ) : ℂ) n) := by
  intro hsum
  refine absurd (le_of_tendsto_of_tendsto tendsto_const_nhds (by
    simpa only [norm_zero, mul_zero] using hsum.tendsto_atTop_zero.norm.mul
      (tendsto_pow_const_mul_const_pow_of_abs_lt_one (2 * (D - 1))
        (by norm_num : |(1 / 2 : ℝ)| < 1)))
    ((eventually_ge_atTop (1 : ℕ)).mono fun n hn ↦ ?_))
    (not_le_of_gt (by positivity : (0 : ℝ) < 1 / (D + 2 : ℝ) ^ (2 * (D - 1))))
  have hlb := mul_le_mul_of_nonneg_right (dj_term_lb A B D hABD hn)
    (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (2 * (D - 1)) * (1 / 2 : ℝ) ^ n)
  refine le_trans (le_of_eq ?_) hlb
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2n : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hnd0 : (n : ℝ) ^ (2 * (D - 1)) ≠ 0 := pow_ne_zero _ hn0
  dsimp only
  rw [mul_assoc, show ((2 : ℝ) ^ n / (n : ℝ) ^ (2 * (D - 1))) *
    ((n : ℝ) ^ (2 * (D - 1)) * (1 / 2 : ℝ) ^ n) = 1 by field_simp [hnd0]; rw [h2n], mul_one]

/-- At `a = 1, b = 1, c = 3`, the non-terminating Driver–Johnston series diverges (`tsum = 0`
while `1 ≤ (seriesFourThree 1 1 3 1).re`). -/
theorem driverJohnston_nonterminating_diverges :
    (0 < (1 : ℂ).re ∧ (1 : ℂ).re < (3 : ℂ).re ∧ 0 < ((3 : ℂ) - 1 - 1).re) ∧
      ¬ Summable (fun n : ℕ ↦ driverJohnstonTerm 1 1 3 n) ∧
      seriesFourThree 1 1 3 1 ≠
        driverJohnstonPrefactor 1 1 3 * ∑' n : ℕ, driverJohnstonTerm 1 1 3 n := by
  have hns : ¬ Summable (driverJohnstonTerm 1 1 3) := by simpa using dj_ns 1 1 2 (by omega)
  refine ⟨⟨by simp, by norm_num, by norm_num⟩, hns, fun heq ↦ ?_⟩
  rw [tsum_eq_zero_of_not_summable hns, mul_zero] at heq
  have h1 := one_le_seriesFourThree_one_re (a := 1) (b := 1) (c := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [ofReal_one, ofReal_ofNat] at h1; rw [heq, zero_re] at h1; linarith

/-- At `a = 1, b = 1, c = 3`, even the ordered partial sums of `driverJohnstonTerm 1 1 3`
fail to converge to any limit in `ℂ`. -/
theorem driverJohnston_nonterminating_partial_sums_diverge :
    (0 < (1 : ℂ).re ∧ (1 : ℂ).re < (3 : ℂ).re ∧ 0 < ((3 : ℂ) - 1 - 1).re) ∧
      ¬ ∃ S : ℂ,
        Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, driverJohnstonTerm 1 1 3 n)
          atTop (𝓝 S) := by
  refine ⟨⟨by simp, by norm_num, by norm_num⟩, ?_⟩
  rintro ⟨S, hS⟩
  have hzero : Tendsto (fun n : ℕ ↦ driverJohnstonTerm 1 1 3 n) atTop (𝓝 0) := by
    have hdiff := ((tendsto_add_atTop_iff_nat 1).mpr hS).sub hS
    rw [sub_self] at hdiff
    refine hdiff.congr fun n ↦ ?_
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  have hpow_le : ∀ n : ℕ, 4 ≤ n → n ^ 2 ≤ 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h2k : 2 * k + 1 ≤ k ^ 2 := by nlinarith
      calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
        _ ≤ k ^ 2 + k ^ 2 := by linarith
        _ ≤ 2 ^ k + 2 ^ k := by linarith
        _ = 2 ^ (k + 1) := by ring
  have hlb : ∀ᶠ n : ℕ in atTop, (1 / 16 : ℝ) ≤ ‖driverJohnstonTerm 1 1 3 n‖ := by
    filter_upwards [eventually_ge_atTop 4] with n hn
    have h := dj_term_lb 1 1 2 (by omega) (le_trans (by norm_num) hn)
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n / (n : ℝ) ^ 2 :=
      (one_le_div (by positivity)).mpr (by exact_mod_cast hpow_le n hn)
    norm_num at h ⊢
    exact (by linarith : (1 / 16 : ℝ) ≤ 1 / 16 * ((2 : ℝ) ^ n / (n : ℝ) ^ 2)).trans h
  exact not_le_of_gt (by norm_num : (0 : ℝ) < 1 / 16)
    (le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using hzero.norm) hlb)

/-- At `a = 1, b = 1, c = 6` (`c > a + b + 3`), all four Driver–Johnston series in `lem3eqn1`
parts `(1)–(3)` diverge and have `tsum = 0`. -/
theorem lem3eqn1_parts1_to_3_divergent :
    ((1 : ℝ) + 1 + 3 < 6) ∧
      ¬ Summable (fun n : ℕ ↦ driverJohnstonTerm 1 1 6 n) ∧
      ¬ Summable (fun n : ℕ ↦ driverJohnstonTerm 2 4 9 n) ∧
      ¬ Summable (fun n : ℕ ↦ driverJohnstonTerm 3 7 12 n) ∧
      ¬ Summable (fun n : ℕ ↦ driverJohnstonTerm 4 10 15 n) ∧
      (∑' n : ℕ, driverJohnstonTerm 1 1 6 n = 0 ∧
        ∑' n : ℕ, driverJohnstonTerm 2 4 9 n = 0 ∧
        ∑' n : ℕ, driverJohnstonTerm 3 7 12 n = 0 ∧
        ∑' n : ℕ, driverJohnstonTerm 4 10 15 n = 0) := by
  have h0 : ¬ Summable (driverJohnstonTerm 1 1 6) := by simpa using dj_ns 1 1 5 (by omega)
  have h1 : ¬ Summable (driverJohnstonTerm 2 4 9) := by simpa using dj_ns 2 4 7 (by omega)
  have h2 : ¬ Summable (driverJohnstonTerm 3 7 12) := by simpa using dj_ns 3 7 9 (by omega)
  have h3 : ¬ Summable (driverJohnstonTerm 4 10 15) := by simpa using dj_ns 4 10 11 (by omega)
  exact ⟨by norm_num, h0, h1, h2, h3, tsum_eq_zero_of_not_summable h0,
    tsum_eq_zero_of_not_summable h1, tsum_eq_zero_of_not_summable h2,
    tsum_eq_zero_of_not_summable h3⟩

/-- Counterexample for `lem3eqn1` part `(4)`: pole at `(1/2, 1/2, 3)` and prefactor/sign
failure at `(2, 4, 8)`. -/
theorem lem3eqn1_part4_pole_and_prefactor :
    ((3 : ℝ) - 3) * ((3 : ℝ) - 2) * ((3 : ℝ) - 1) = 0 ∧
      (driverJohnstonPrefactor 2 4 8).re = 7 ∧
      (driverJohnstonPrefactor 1 1 5).re = 4 / 3 ∧
      1 ≤ (∑' n : ℕ,
        (((ascPochhammer ℝ n).eval 2 * (ascPochhammer ℝ (3 * n)).eval 4) /
          ((n ! : ℝ) * (ascPochhammer ℝ (3 * n)).eval 8)) / ((n : ℝ) + 1)) ∧
      (driverJohnstonPrefactor 2 4 8 *
        ((5 / 3 : ℂ) * ∑' n : ℕ, driverJohnstonTerm 1 1 5 n - 35)).re < 0 ∧
      (driverJohnstonPrefactor 2 4 8).re *
        ((5 / 4 : ℝ) * (eulerIntegral4F3 1 1 5).re - 35) < 0 ∧
      (driverJohnstonPrefactor 2 4 8).re *
        (5 * (eulerIntegral4F3 1 1 5).re - 35) < 0 := by
  have hpre : driverJohnstonPrefactor 2 4 8 = (7 : ℂ) := by
    rw [djPre_eval 7 1 5 3]; norm_num [Nat.factorial]
  have hpre1 : driverJohnstonPrefactor 1 1 5 = (4 / 3 : ℂ) := by
    rw [djPre_eval 4 2 3 3]; norm_num [Nat.factorial]
  have h1 := one_le_tsum_poch_div_succ (by
    simpa only [Hypergeometric.generalizedCoeff_four_three_mul_three, one_pow, mul_one] using
      summable_coeff_four_three_div_succ_real (a := 2) (b := 4) (c := 8)
        (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  have hns : ¬ Summable (driverJohnstonTerm 1 1 5) := by simpa using dj_ns 1 1 4 (by omega)
  have hle := eulerIntegral4F3_re_le_gamma (a := 1) (b := 1) (c := 5)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [ofReal_one, ofReal_ofNat] at hle
  rw [rGamma_eq 4, rGamma_eq 2, rGamma_eq 3] at hle; norm_num [Nat.factorial] at hle
  refine ⟨by norm_num, by rw [hpre]; norm_num, by rw [hpre1]; norm_num, h1,
    by rw [hpre, tsum_eq_zero_of_not_summable hns]; norm_num,
    by rw [hpre]; norm_num; linarith, by rw [hpre]; norm_num; linarith⟩

/-! ### 4. Section 2 Theorems 1–4 Counterexamples -/

private lemma quad_one_div_400 :
    IsDixitPalClass (1 / 100) (1 / 2) (-(1 / 2)) (fun z : ℂ ↦ z + (1 / 400 : ℂ) * z ^ 2) ∧
      IsNonnegativeTaylor (fun z : ℂ ↦ z + (1 / 400 : ℂ) * z ^ 2) ∧
      taylorCoeffZero (fun z : ℂ ↦ z + (1 / 400 : ℂ) * z ^ 2) 2 = 1 / 400 := by
  obtain ⟨hf_norm, hf_deriv, hc2, hge3⟩ := quad_props (1 / 400 : ℂ)
  refine ⟨isDixitPalClass_iff.mpr
      ⟨hf_norm, by norm_num, by norm_num, by norm_num, by norm_num, fun z hz ↦ ?_⟩,
    isNonnegativeTaylor_iff.mpr ⟨hf_norm, fun n hn ↦ (eq_or_lt_of_le hn).elim
      (fun h ↦ by rw [← h, hc2]; norm_num) fun h ↦ by rw [hge3 n h]; simp⟩, hc2⟩
  have h2 : ‖(1 / 400 : ℂ) * z‖ < 1 / 400 := by
    rw [norm_mul, show ‖(1 / 400 : ℂ)‖ = 1 / 400 by norm_num]; linarith [mem_ball_zero_iff.mp hz]
  have htri := norm_sub_norm_le (1 / 100 : ℂ) (-((1 / 400 : ℂ) * z))
  rw [sub_neg_eq_add, norm_neg, show ‖(1 / 100 : ℂ)‖ = 1 / 100 by norm_num] at htri
  rw [hf_deriv, show 1 + 2 * (1 / 400 : ℂ) * z - 1 = 2 * ((1 / 400 : ℂ) * z) by ring,
    show ((1 / 2 - -(1 / 2) : ℝ) : ℂ) * (1 / 100 : ℂ) - ((-(1 / 2) : ℝ) : ℂ) *
      (2 * ((1 / 400 : ℂ) * z)) = (1 / 100 : ℂ) + (1 / 400 : ℂ) * z by push_cast; ring,
    norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith

private lemma not_nonneg_of_im_ne_zero {g : ℂ → ℂ} (h : (taylorCoeffZero g 2).im ≠ 0) :
    ¬ IsNonnegativeTaylor g :=
  fun hV ↦ h ((isNonnegativeTaylor_iff.mp hV).2 2 le_rfl).2

private lemma nonreal_zSeries_bundle {zSer : ℂ → ℂ} {op : (ℂ → ℂ) → ℂ → ℂ}
    (hz : (taylorCoeffZero zSer 2).im ≠ 0)
    (hop : (taylorCoeffZero (op (fun z : ℂ ↦ z + (1 / 400 : ℂ) * z ^ 2)) 2).im ≠ 0) :
    ¬ IsNonnegativeTaylor zSer ∧ ¬ IsLambdaUpperStarlikePos 0 (4 / 3) zSer ∧
      ¬ IsLambdaUpperConvexPos 0 (4 / 3) zSer ∧
      ∃ f : ℂ → ℂ, IsDixitPalClass (1 / 100) (1 / 2) (-(1 / 2)) f ∧
        IsNonnegativeTaylor f ∧ ¬ IsNonnegativeTaylor (op f) :=
  ⟨not_nonneg_of_im_ne_zero hz, fun hs ↦ not_nonneg_of_im_ne_zero hz hs.isNonnegativeTaylor,
    fun hc ↦ not_nonneg_of_im_ne_zero hz hc.isNonnegativeTaylor, _,
    quad_one_div_400.1, quad_one_div_400.2.1, not_nonneg_of_im_ne_zero hop⟩

/-- At `a = I, b = 4, c = 8` (`c > ‖a‖ + ‖b‖ + 2`), `zSeriesFourThree I 4 8` and
`convOpFourThree I 4 8 f` (`f z = z + (1 / 400) * z ^ 2`) fail `IsNonnegativeTaylor`. -/
theorem nonreal_zSeriesFourThree_not_isNonnegativeTaylor :
    (‖I‖ + ‖(4 : ℂ)‖ + 2 < 8) ∧
      ¬ IsNonnegativeTaylor (zSeriesFourThree I 4 8) ∧
      ¬ IsLambdaUpperStarlikePos 0 (4 / 3) (zSeriesFourThree I 4 8) ∧
      ¬ IsLambdaUpperConvexPos 0 (4 / 3) (zSeriesFourThree I 4 8) ∧
      ∃ f : ℂ → ℂ, IsDixitPalClass (1 / 100) (1 / 2) (-(1 / 2)) f ∧
        IsNonnegativeTaylor f ∧ ¬ IsNonnegativeTaylor (convOpFourThree I 4 8 f) := by
  have hc8 := add_natCast_ne_zero_of_re_pos (w := (8 : ℂ)) (by norm_num)
  refine ⟨by norm_num, nonreal_zSeries_bundle (fun him ↦ ?_) (fun him ↦ ?_)⟩
  · rw [taylorCoeffZero_zSeriesFourThree_succ I 4 8 hc8 1] at him
    norm_num [ascPochhammer_succ_eval] at him
  · rw [taylorCoeffZero_convOpFourThree_succ hc8 quad_one_div_400.2.1.isNormalizedAnalytic 1,
      quad_one_div_400.2.2] at him
    norm_num [ascPochhammer_succ_eval] at him

private lemma not_isLambdaUpperConvexPos_half {k : ℕ} (hk : 1 ≤ k) {f : ℂ → ℂ}
    (hcoeff : ∀ n : ℕ, taylorCoeffZero f (n + 2) =
      ((ascPochhammer ℂ (n + 1)).eval (1 / 2 : ℂ) *
        (ascPochhammer ℂ (k * (n + 1))).eval (1 / 2 : ℂ)) /
        (((n + 1)! : ℂ) * (ascPochhammer ℂ (k * (n + 1))).eval (5 / 2 : ℂ))) :
    ¬ IsLambdaUpperConvexPos 0 (4 / 3) f := by
  intro hf
  have hmur := (murugu_convexPos_iff (lam := 0) (α := 4 / 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).mp hf
  let coef : ℕ → ℂ := fun n ↦
    ((ascPochhammer ℂ n).eval (1 / 2 : ℂ) * (ascPochhammer ℂ (k * n)).eval (1 / 2 : ℂ)) /
      ((n ! : ℂ) * (ascPochhammer ℂ (k * n)).eval (5 / 2 : ℂ))
  have ha : ∀ m : ℕ, (1 / 2 : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hc := add_natCast_ne_zero_of_re_pos (w := (5 / 2 : ℂ)) (by norm_num)
  let C₀ : ℂ := Gamma (5 / 2) / (Gamma (1 / 2) * Gamma (1 / 2)) * (k : ℂ) ^ ((1 / 2 : ℂ) - 5 / 2)
  have hC₀_ne : C₀ ≠ 0 := mul_ne_zero (div_ne_zero (Gamma_ne_zero fun m hm ↦ hc m
    (by linear_combination hm)) (mul_ne_zero (Gamma_ne_zero ha) (Gamma_ne_zero ha)))
    (fun h ↦ absurd (Nat.cast_eq_zero.mp ((cpow_eq_zero_iff _ _).mp h).1) (by omega))
  have hsum_sq : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2 * ‖coef (n + 1)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hmur.2.1.mul_left 2)
    have hnn := (isNonnegativeTaylor_iff.mp hf.isNonnegativeTaylor).2 (n + 2) (by omega)
    dsimp only [coef]; rw [← hcoeff n, ← Complex.re_add_im (taylorCoeffZero f (n + 2)), hnn.2,
      ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_of_nonneg hnn.1]
    simp only [mul_zero, add_zero, one_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]) hnn.1
  refine absurd ((Real.summable_nat_rpow (p := -1 / 2)).mp (summable_of_isBigO_nat
    ((summable_nat_add_iff 1).mp hsum_sq) ((Asymptotics.IsBigO.of_bound ‖C₀‖⁻¹ ?_).trans
      ((Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop).mul
        (Complex.isEquivalent_ascPochhammer_mul_div hk ha ha hc).symm.isBigO.norm_norm))))
    (by norm_num)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmn : (n : ℝ) ^ 2 * ‖C₀ * (n : ℂ) ^ ((1 / 2 : ℂ) + 1 / 2 - 5 / 2 - 1)‖ =
      ‖C₀‖ * (n : ℝ) ^ (-1 / 2 : ℝ) := by
    rw [norm_mul, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hn_pos,
      ← Real.rpow_natCast (n : ℝ) 2, mul_left_comm, ← Real.rpow_add hn_pos]; norm_num
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), Real.norm_of_nonneg (by positivity),
    hmn, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hC₀_ne), one_mul]

/-- Counterexample showing `thm2eqn1` fails when `a + b + 1 < c ≤ a + b + 2`: at
`(1 / 2, 1 / 2, 5 / 2)`, `zSeriesFourThree (1 / 2) (1 / 2) (5 / 2)` fails
`IsLambdaUpperConvexPos 0 (4 / 3)`. -/
theorem thm2_missing_conv_bound_counterexample :
    ((1 / 2 : ℝ) + 1 / 2 + 1 < 5 / 2 ∧ (5 / 2 : ℝ) ≤ 1 / 2 + 1 / 2 + 2) ∧
      ¬ IsLambdaUpperConvexPos 0 (4 / 3) (zSeriesFourThree (1 / 2) (1 / 2) (5 / 2)) :=
  ⟨⟨by norm_num, by norm_num⟩, not_isLambdaUpperConvexPos_half (k := 3) (by norm_num) fun n ↦ by
    simpa [show n + 2 = (n + 1) + 1 by omega] using taylorCoeffZero_zSeriesFourThree_succ _ _ _
      (add_natCast_ne_zero_of_re_pos (w := (5 / 2 : ℂ)) (by norm_num)) (n + 1)⟩

/-- At `a = 1, b = 2, c = 6`, the `thm4eqn0` denominators vanish at `‖a‖ - 1` and `(‖b‖ - 3)_3`.
-/
theorem thm4_pole_at_one_and_two :
    (‖(1 : ℂ)‖ + ‖(2 : ℂ)‖ + 1 < 6) ∧
      (‖(1 : ℂ)‖ - 1 = 0 ∧ (‖(2 : ℂ)‖ - 3) * (‖(2 : ℂ)‖ - 2) * (‖(2 : ℂ)‖ - 1) = 0) :=
  ⟨by norm_num, by norm_num, by norm_num⟩

/-! ### 5. Section 3 Coffey–Johnston, `chp5lem3eqn1`, and Theorems 1–4 Counterexamples -/

private lemma poch_add_k_le_mul {m k : ℕ} {u : ℝ} (hu : 1 ≤ u) :
    (ascPochhammer ℝ m).eval (u + (k : ℝ)) ≤
      (ascPochhammer ℝ m).eval ((k : ℝ) + 1) * (ascPochhammer ℝ m).eval u := by
  induction m with | zero => simp | succ j ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have hmul : u + (k : ℝ) + j ≤ ((k : ℝ) + 1 + j) * (u + j) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) j]
    exact (mul_le_mul ih hmul (by positivity) (mul_nonneg
      (ascPochhammer_eval_nonneg_of_nonneg j (by positivity))
      (ascPochhammer_eval_nonneg_of_nonneg j (by linarith)))).trans_eq (by ring)

private lemma cj_zero (A B D : ℕ) (h : 1 ≤ A ∧ 1 ≤ B ∧ B ≤ D ∧ D - B + 1 ≤ A) (n : ℕ) :
    coffeyJohnstonTerm (A : ℂ) (B : ℂ) ((A + D : ℕ) : ℂ) n = 0 := by
  let m : ℕ := D - B
  let T : ℕ → ℂ := fun k ↦ ((k !⁻¹ : ℂ) * (ascPochhammer ℂ k).eval (A : ℂ) *
    (ascPochhammer ℂ k).eval ((B + 2 * n : ℕ) : ℂ) *
    ((ascPochhammer ℂ k).eval ((D + 2 * n : ℕ) : ℂ))⁻¹) * (-1 : ℂ) ^ k
  rw [coffeyJohnstonTerm_eq, show ((A + D : ℕ) : ℂ) - A + 2 * n = ((D + 2 * n : ℕ) : ℂ) by
      push_cast; ring, show (B : ℂ) + 2 * n = ((B + 2 * n : ℕ) : ℂ) by push_cast; rfl,
    ordinaryHypergeometric_eq_tsum]
  simp_rw [smul_eq_mul]; change _ * (∑' k : ℕ, T k) = 0
  suffices ¬ Summable T by rw [tsum_eq_zero_of_not_summable this, mul_zero]
  intro hsum
  refine absurd (le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa only [norm_zero] using hsum.tendsto_atTop_zero.norm)
    (Eventually.of_forall fun k ↦ ?_))
    (not_le_of_gt (by positivity : (0 : ℝ) < 1 / ((A - 1)! : ℝ)))
  let u : ℝ := ((B + 2 * n : ℕ) : ℝ)
  have hu : 1 ≤ u := by dsimp [u]; exact_mod_cast (by omega : 1 ≤ B + 2 * n)
  have hA_swap := poch_quot_swap k (A - 1) one_pos
  rw [ascPochhammer_eval_one, ascPochhammer_eval_one, add_comm (1 : ℝ) k, show (1 : ℝ) +
    ((A - 1 : ℕ) : ℝ) = A by exact_mod_cast (by omega : 1 + (A - 1) = A)] at hA_swap
  have hA_split : (ascPochhammer ℝ m).eval ((k : ℝ) + 1) ≤
      (ascPochhammer ℝ (A - 1)).eval ((k : ℝ) + 1) := by
    rw [show A - 1 = m + (A - 1 - m) by omega, Hypergeometric.ascPochhammer_eval_add]
    exact le_mul_of_one_le_right (ascPochhammer_eval_nonneg_of_nonneg m (by positivity))
      (poch_ge_one (by linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]))
  have hBD_swap := poch_quot_swap k m (x := u) (by linarith)
  rw [show u + m = ((D + 2 * n : ℕ) : ℝ) by
    dsimp [u]; exact_mod_cast (show B + 2 * n + m = D + 2 * n by omega)] at hBD_swap
  have hfac_pos : (0 : ℝ) < ((A - 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [show ‖T k‖ = ((ascPochhammer ℝ k).eval (A : ℝ) / (k ! : ℝ)) *
      ((ascPochhammer ℝ k).eval u / (ascPochhammer ℝ k).eval ((D + 2 * n : ℕ) : ℝ)) by
      simp only [T, u, norm_mul, norm_inv, norm_pow, norm_neg, norm_one, one_pow, mul_one,
        natCast_poch, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg (ascPochhammer_eval_nonneg_of_nonneg _ (Nat.cast_nonneg _))]; ring,
    show (ascPochhammer ℝ k).eval (A : ℝ) / (k ! : ℝ) = (ascPochhammer ℝ (A - 1)).eval
      ((k : ℝ) + 1) / ((A - 1)! : ℝ) by rw [← inv_div (k ! : ℝ), hA_swap, inv_div],
    hBD_swap, div_mul_div_comm, div_le_div_iff₀ hfac_pos (mul_pos hfac_pos
      (ascPochhammer_eval_pos_of_pos m (by positivity))), one_mul, mul_comm ((A - 1)! : ℝ)]
  exact mul_le_mul_of_nonneg_right ((poch_add_k_le_mul hu).trans (mul_le_mul_of_nonneg_right
    hA_split (ascPochhammer_eval_nonneg_of_nonneg m (by linarith)))) hfac_pos.le

/-- At `a = 3, b = 1, c = 5` (`0 < b.re < c.re`, `0 < (c - a - b).re`, `(c - 2 * a - b).re ≤ 0`),
every `coffeyJohnstonTerm 3 1 5 n` vanishes, so `seriesFiveFour 3 1 5 1 ≠ RHS`. -/
theorem coffeyJohnston_missing_hyp_counterexample :
    (0 < (1 : ℂ).re ∧ (1 : ℂ).re < (5 : ℂ).re ∧ 0 < ((5 : ℂ) - 3 - 1).re ∧
        ((5 : ℂ) - 2 * 3 - 1).re ≤ 0) ∧
      (∀ n : ℕ, coffeyJohnstonTerm 3 1 5 n = 0) ∧
      seriesFiveFour 3 1 5 1 ≠
        coffeyJohnstonPrefactor 3 1 5 * ∑' n : ℕ, coffeyJohnstonTerm 3 1 5 n := by
  have hzero : ∀ n : ℕ, coffeyJohnstonTerm 3 1 5 n = 0 := fun n ↦ by
    simpa using cj_zero 3 1 2 (by omega) n
  refine ⟨⟨by simp, by norm_num, by norm_num, by norm_num⟩, hzero, fun heq ↦ ?_⟩
  simp only [hzero, tsum_zero, mul_zero] at heq
  have h1 := one_le_seriesFiveFour_one_re (a := 3) (b := 1) (c := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [ofReal_one, ofReal_ofNat] at h1; rw [heq, zero_re] at h1; linarith

private lemma ringChoose_neg_one (n : ℕ) : Ring.choose (-1 : ℂ) n = (-1 : ℂ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : ((n + 1 : ℕ) : ℂ) * Ring.choose (-1 : ℂ) (n + 1) =
        Ring.choose (-1 : ℂ) n * (-1 - n) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-1 : ℂ) (Nat.le_add_right n 1)
    have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [ih, show (-1 - (n : ℂ)) = -((n + 1 : ℕ) : ℂ) by push_cast; ring] at hc
    calc Ring.choose (-1 : ℂ) (n + 1)
        = (((n + 1 : ℕ) : ℂ) * Ring.choose (-1 : ℂ) (n + 1)) / ((n + 1 : ℕ) : ℂ) :=
          (mul_div_cancel_left₀ _ hn).symm
      _ = ((-1 : ℂ) ^ n * -((n + 1 : ℕ) : ℂ)) / ((n + 1 : ℕ) : ℂ) := by rw [hc]
      _ = (-1 : ℂ) ^ (n + 1) := by rw [pow_succ]; field_simp [hn]

private lemma ringChoose_neg_two (n : ℕ) :
    Ring.choose (-2 : ℂ) n = (-1 : ℂ) ^ n * ((n : ℂ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : ((n + 1 : ℕ) : ℂ) * Ring.choose (-2 : ℂ) (n + 1) =
        Ring.choose (-2 : ℂ) n * (-2 - n) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-2 : ℂ) (Nat.le_add_right n 1)
    have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [ih, show (-2 - (n : ℂ)) = -(((n + 1 : ℕ) : ℂ) + 1) by push_cast; ring,
      show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl] at hc
    calc Ring.choose (-2 : ℂ) (n + 1)
        = (((n + 1 : ℕ) : ℂ) * Ring.choose (-2 : ℂ) (n + 1)) / ((n + 1 : ℕ) : ℂ) :=
          (mul_div_cancel_left₀ _ hn).symm
      _ = ((-1 : ℂ) ^ n * ((n + 1 : ℕ) : ℂ) * -(((n + 1 : ℕ) : ℂ) + 1)) /
            ((n + 1 : ℕ) : ℂ) := by rw [hc]
      _ = (-1 : ℂ) ^ (n + 1) * (((n + 1 : ℕ) : ℂ) + 1) := by
          rw [pow_succ]; field_simp [hn]

private lemma coffeyJohnstonTermCut_one_add_eq {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    ∃ I : ℝ, (2 : ℝ) ^ (-a) / (2 * (n : ℝ) + 1) ≤ I ∧
      coffeyJohnstonTermCut (a : ℂ) 1 ((a + 2 : ℝ) : ℂ) n =
        Ring.choose (-(a : ℂ)) n * (I : ℂ) := by
  have hcab : (0 : ℝ) < (((a + 2 : ℝ) : ℂ) - (a : ℂ) - 1).re := by simp
  rw [coffeyJohnstonTermCut_eq_integral (by simp) hcab n]
  have hdiff : ((a + 2 : ℝ) : ℂ) - (a : ℂ) - 1 = 1 := by push_cast; ring
  have hint_real :
      (∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ ((1 : ℂ) + 2 * (n : ℂ) - 1) *
          ((1 - t : ℝ) : ℂ) ^ (((a + 2 : ℝ) : ℂ) - (a : ℂ) - 1 - 1) *
          (1 + (t : ℂ)) ^ (-(a : ℂ))) =
        ((∫ t in Set.Ioo (0 : ℝ) 1, t ^ (2 * n) * (1 + t) ^ (-a) : ℝ) : ℂ) := by
    trans ∫ t in Set.Ioo (0 : ℝ) 1, ((t ^ (2 * n) * (1 + t) ^ (-a) : ℝ) : ℂ)
    · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [hdiff, sub_self, cpow_zero, mul_one,
        show (1 : ℂ) + 2 * (n : ℂ) - 1 = ((2 * n : ℕ) : ℂ) by push_cast; ring,
        cpow_natCast, ofReal_mul, ofReal_pow,
        ofReal_cpow (by linarith [ht.1] : (0 : ℝ) ≤ 1 + t)]
      push_cast; rfl
    · exact integral_complex_ofReal
  have hint_const : (∫ t in Set.Ioo (0 : ℝ) 1, (2 : ℝ) ^ (-a) * t ^ (2 * n)) =
      (2 : ℝ) ^ (-a) / (2 * (n : ℝ) + 1) := by
    rw [MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow, zero_pow (by positivity),
      sub_zero, one_pow]
    push_cast; ring
  have hint_le : (∫ t in Set.Ioo (0 : ℝ) 1, (2 : ℝ) ^ (-a) * t ^ (2 * n)) ≤
      ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (2 * n) * (1 + t) ^ (-a) := by
    refine MeasureTheory.setIntegral_mono_on ?_ ?_ measurableSet_Ioo fun t ht ↦ ?_
    · exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    · refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioo_subset_Icc_self
      refine (Continuous.continuousOn (by fun_prop)).mul ?_
      refine ContinuousOn.rpow (by fun_prop) continuousOn_const fun r hr ↦ ?_
      exact Or.inl (by linarith [hr.1] : 1 + r ≠ 0)
    · have hpow : (2 : ℝ) ^ (-a) ≤ (1 + t) ^ (-a) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) (by linarith [ht.2]) (by linarith)
      calc (2 : ℝ) ^ (-a) * t ^ (2 * n) = t ^ (2 * n) * (2 : ℝ) ^ (-a) := mul_comm _ _
        _ ≤ t ^ (2 * n) * (1 + t) ^ (-a) :=
          mul_le_mul_of_nonneg_left hpow (pow_nonneg ht.1.le _)
  refine ⟨∫ t in Set.Ioo (0 : ℝ) 1, t ^ (2 * n) * (1 + t) ^ (-a), hint_const ▸ hint_le, ?_⟩
  rw [hint_real, hdiff, Gamma_one, div_one]

/-- Sharpness of `-1 < (c - 2 * a - b).re`: at `a = 2, b = 1, c = 4`, `(c - 2 * a - b).re = -1`
and `‖coffeyJohnstonTermCut 2 1 4 n‖ ≥ 1 / 8` for all `n`, so the partial sums diverge. -/
theorem coffeyJohnston_boundary_neg_one_diverges :
    (0 < (1 : ℂ).re ∧ (1 : ℂ).re < (4 : ℂ).re ∧ 0 < ((4 : ℂ) - 2 - 1).re ∧
        ((4 : ℂ) - 2 * 2 - 1).re = -1) ∧
      (∀ n : ℕ, (1 / 8 : ℝ) ≤ ‖coffeyJohnstonTermCut 2 1 4 n‖) ∧
      ¬ ∃ S : ℂ,
        Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, coffeyJohnstonTermCut 2 1 4 n)
          atTop (𝓝 S) := by
  have hlb : ∀ n : ℕ, (1 / 8 : ℝ) ≤ ‖coffeyJohnstonTermCut 2 1 4 n‖ := by
    intro n
    obtain ⟨I, hI_ge, hI_eq⟩ := coffeyJohnstonTermCut_one_add_eq (a := 2) (by norm_num) n
    rw [show ((2 + 2 : ℝ) : ℂ) = 4 by norm_num] at hI_eq
    simp only [ofReal_ofNat] at hI_eq
    norm_num at hI_ge
    have hI_nn : 0 ≤ I := le_trans (by positivity) hI_ge
    rw [hI_eq, ringChoose_neg_two n, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, show ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hI_nn]
    have hfrac : (1 / 8 : ℝ) ≤ ((n : ℝ) + 1) * (1 / 4 / (2 * (n : ℝ) + 1)) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      linarith
    exact hfrac.trans (mul_le_mul_of_nonneg_left hI_ge (by positivity))
  refine ⟨⟨by simp, by norm_num, by norm_num, by norm_num⟩, hlb, ?_⟩
  rintro ⟨S, hS⟩
  have hzero : Tendsto (fun n : ℕ ↦ coffeyJohnstonTermCut 2 1 4 n) atTop (𝓝 0) := by
    have hdiff := ((tendsto_add_atTop_iff_nat 1).mpr hS).sub hS
    rw [sub_self] at hdiff
    refine hdiff.congr fun n ↦ ?_
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  exact not_le_of_gt (by norm_num : (0 : ℝ) < 1 / 8)
    (le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using hzero.norm)
      (Eventually.of_forall hlb))

/-- Conditional convergence witness in the strip `(-1, 0]`: at `a = 1, b = 1, c = 3`
(`c - 2 * a - b = 0`), `coffeyJohnstonTermCut 1 1 3` is not unconditionally summable yet its
Coffey–Johnston partial sums converge to `seriesFiveFour 1 1 3 1`. -/
theorem coffeyJohnston_strip_zero_conditionally_convergent :
    (0 < (1 : ℂ).re ∧ (1 : ℂ).re < (3 : ℂ).re ∧ 0 < ((3 : ℂ) - 1 - 1).re ∧
        ((3 : ℂ) - 2 * 1 - 1).re = 0) ∧
      ¬ Summable (fun n : ℕ ↦ coffeyJohnstonTermCut 1 1 3 n) ∧
      Tendsto
        (fun N : ℕ ↦
          ∑ n ∈ Finset.range N, coffeyJohnstonPrefactor 1 1 3 * coffeyJohnstonTermCut 1 1 3 n)
        atTop (𝓝 (seriesFiveFour 1 1 3 1)) := by
  refine ⟨⟨by simp, by norm_num, by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro hsum
    have h2n_sum : Summable (fun n : ℕ ↦ (coffeyJohnstonTermCut 1 1 3 (2 * n)).re) :=
      Complex.reCLM.summable (hsum.comp_injective (fun _ _ h ↦ by omega))
    have hharm : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        (h2n_sum.mul_left (10 : ℝ))
      obtain ⟨I, hI_ge, hI_eq⟩ := coffeyJohnstonTermCut_one_add_eq (a := 1) (by norm_num) (2 * n)
      rw [show ((1 + 2 : ℝ) : ℂ) = 3 by norm_num] at hI_eq
      simp only [ofReal_one] at hI_eq
      push_cast at hI_ge
      norm_num at hI_ge
      rw [hI_eq, ringChoose_neg_one (2 * n), pow_mul, neg_one_sq, one_pow, one_mul, ofReal_re]
      have hcmp :
          (1 : ℝ) / ((n : ℝ) + 1) ≤ 10 * (1 / 2 / (2 * (2 * (n : ℝ)) + 1)) := by
        rw [div_le_iff₀ (by positivity),
          show (10 : ℝ) * (1 / 2 / (2 * (2 * (n : ℝ)) + 1)) * ((n : ℝ) + 1) =
            5 * ((n : ℝ) + 1) / (4 * (n : ℝ) + 1) by ring,
          le_div_iff₀ (by positivity)]
        linarith
      exact hcmp.trans (mul_le_mul_of_nonneg_left hI_ge (by positivity))
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp (by
      simpa only [Nat.cast_add, Nat.cast_one, one_div] using hharm))
  · exact tendsto_sum_coffeyJohnstonTermCut (by simp) (by norm_num) (by norm_num) (by norm_num)

/-- Counterexample for `chp5lem3eqn1` parts `(1)–(3)`: at `(3, 1, 6)` and `(3, 1, 8)`, all
unconvergent shifted `coffeyJohnstonTerm` values vanish identically. -/
theorem chp5lem3eqn1_divergent_at_unconvergent_shift :
    ((3 : ℝ) + 1 + 1 < 6 ∧ (3 : ℝ) + 1 + 3 < 8) ∧
      (∀ n : ℕ, coffeyJohnstonTerm 3 1 6 n = 0 ∧ coffeyJohnstonTerm 4 5 10 n = 0) ∧
      (∀ n : ℕ, coffeyJohnstonTerm 4 5 12 n = 0 ∧ coffeyJohnstonTerm 5 9 16 n = 0 ∧
        coffeyJohnstonTerm 6 13 20 n = 0) := by
  exact ⟨⟨by norm_num, by norm_num⟩, fun n ↦ ⟨by simpa using cj_zero 3 1 3 (by omega) n,
    by simpa using cj_zero 4 5 6 (by omega) n⟩, fun n ↦
      ⟨by simpa using cj_zero 4 5 8 (by omega) n, by simpa using cj_zero 5 9 11 (by omega) n,
        by simpa using cj_zero 6 13 14 (by omega) n⟩⟩

private lemma seriesFiveFour_2_1_7_one_re_le : (seriesFiveFour 2 1 7 1).re ≤ 59 / 56 := by
  have hsum := Complex.summable_generalizedCoeff_five_four_one_real (a := 2) (b := 1) (c := 7)
    (by norm_num) (by norm_num)
  simp_rw [Hypergeometric.generalizedCoeff_five_four_mul_four, one_pow, mul_one] at hsum
  let t : ℕ → ℝ := fun n ↦ ((ascPochhammer ℝ n).eval 2 * (ascPochhammer ℝ (4 * n)).eval 1) /
    ((n ! : ℝ) * (ascPochhammer ℝ (4 * n)).eval 7)
  have hre : (seriesFiveFour 2 1 7 1).re = ∑' n : ℕ, t n := by
    rw [seriesFiveFour_eq_tsum]
    refine (real_tsum_of_complex (Complex.ofRealCLM.summable hsum) ?_).symm
    congr 1; ext n; dsimp [t]
    rw [show (2 : ℂ) = (2 : ℕ) by norm_num, show (1 : ℂ) = (1 : ℕ) by norm_num,
      show (7 : ℂ) = (7 : ℕ) by norm_num, natCast_poch, natCast_poch, natCast_poch]
    push_cast; ring
  have htel : HasSum (fun m : ℕ ↦ (1 : ℝ) / (((m : ℝ) + 1) * ((m : ℝ) + 2))) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
    simp_rw [show ∀ m : ℕ, (1 : ℝ) / (((m : ℝ) + 1) * ((m : ℝ) + 2)) = 1 / ((m : ℝ) + 1) -
        1 / (((m + 1 : ℕ) : ℝ) + 1) by intro m; push_cast; field_simp; ring,
      Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1))]
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hn_le (n : ℕ) (hn : 1 ≤ n) :
      t n ≤ (3 / 56 : ℝ) * (1 / ((n : ℝ) * ((n : ℝ) + 1))) := by
    have h2n : (ascPochhammer ℝ n).eval 2 / (n ! : ℝ) = (n : ℝ) + 1 := by
      have hs := (Hypergeometric.ascPochhammer_eval_succ_left (R := ℝ) n 1).symm
      rw [ascPochhammer_eval_one, show (1 : ℝ) + 1 = 2 by norm_num, one_mul,
        Nat.factorial_succ] at hs
      rw [div_eq_iff (by positivity), hs]; push_cast; ring
    have h17 := poch_quot_swap (4 * n) 6 one_pos
    rw [show (1 : ℝ) + ((6 : ℕ) : ℝ) = 7 by norm_num, show (1 : ℝ) + ((4 * n : ℕ) : ℝ) =
        4 * n + 1 by push_cast; ring, show (ascPochhammer ℝ 6).eval 1 = 720 by
        norm_num [ascPochhammer_succ_eval]] at h17
    rw [show t n = 720 * ((n : ℝ) + 1) / (ascPochhammer ℝ 6).eval (4 * (n : ℝ) + 1) by
      dsimp [t]; rw [← div_mul_div_comm, h2n, h17]; ring]
    refine (div_le_div_of_nonneg_left (a := 720 * ((n : ℝ) + 1)) (by positivity)
      (c := 13440 * ((n : ℝ) * (n + 1) * (n + 1))) (by positivity) ?_).trans_eq
      (by field_simp; ring)
    rw [show (ascPochhammer ℝ 6).eval (4 * (n : ℝ) + 1) = (4 * n + 1) * (4 * n + 2) *
        (4 * n + 3) * (4 * n + 4) * (4 * n + 5) * (4 * n + 6) by
        simp only [ascPochhammer_succ_eval, ascPochhammer_zero, eval_one, one_mul]; ring,
      show 13440 * ((n : ℝ) * (n + 1) * (n + 1)) =
        5 * 6 * 7 * (4 * (n + 1)) * (4 * n) * (4 * (n + 1)) by ring]
    gcongr <;> linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  have htail : (∑' m : ℕ, t (m + 1)) ≤ 3 / 56 :=
    (((summable_nat_add_iff 1).mpr hsum).tsum_le_tsum (fun m ↦ (hn_le (m + 1) (by omega)).trans_eq
      (by push_cast; ring)) (htel.summable.mul_left (3 / 56))).trans_eq
      (by rw [tsum_mul_left, htel.tsum_eq, mul_one])
  have ht0 : t 0 = 1 := by simp [t]
  have := hsum.tsum_eq_zero_add; dsimp only [t] at hre ht0 htail; linarith

/-- Counterexample for `chp5lem3eqn1` part `(4)`: pole at `(1/2, 1/2, 4)` and prefactor/sign
failure at `(2, 5, 10)`. -/
theorem chp5lem3eqn1_part4_pole_and_prefactor :
    ((4 : ℝ) - 4) * ((4 : ℝ) - 3) * ((4 : ℝ) - 2) * ((4 : ℝ) - 1) = 0 ∧
      (coffeyJohnstonPrefactor 2 5 10).re = 1260 ∧
      1 ≤ (∑' n : ℕ,
        (((ascPochhammer ℝ n).eval 2 * (ascPochhammer ℝ (4 * n)).eval 5) /
          ((n ! : ℝ) * (ascPochhammer ℝ (4 * n)).eval 10)) / ((n : ℝ) + 1)) ∧
      (coffeyJohnstonPrefactor 2 5 10).re *
        (3 * (∑' n : ℕ, (coffeyJohnstonTerm 1 1 6 n).re) - 126) < 0 ∧
      (coffeyJohnstonPrefactor 2 5 10).re * 3 *
        (∑' n : ℕ, (coffeyJohnstonTerm 2 1 7 n).re) - 126 < 0 := by
  have hpre10 : coffeyJohnstonPrefactor 2 5 10 = (1260 : ℂ) := by
    rw [cjPre_eval 9 2 4 4]; norm_num [Nat.factorial]
  have h1 := one_le_tsum_poch_div_succ (by
    simpa only [Hypergeometric.generalizedCoeff_five_four_mul_four, one_pow, mul_one] using
      summable_coeff_five_four_div_succ_real (a := 2) (b := 5) (c := 10)
        (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  have hcj1 : ∑' n : ℕ, (coffeyJohnstonTerm 1 1 6 n).re ≤ 1 / 24 := by
    have hsf := seriesFiveFour_one_eq_coffeyJohnston_real (a := 1) (b := 1) (c := 6)
      (by norm_num) (by norm_num) (by norm_num)
    have hle := eulerIntegral5F4_re_le_gamma (a := 1) (b := 1) (c := 6)
      (by norm_num) (by norm_num) (by norm_num)
    rw [← seriesFiveFour_one_eq_eulerIntegral5F4 (by norm_num) (by norm_num) (by norm_num)] at hle
    simp only [ofReal_one, ofReal_ofNat] at hle hsf
    rw [cjPre_eval 5 3 0 4] at hsf; rw [rGamma_eq 5, rGamma_eq 3, rGamma_eq 4] at hle
    norm_num [Nat.factorial] at hsf hle; linarith
  have hcj2 : ∑' n : ℕ, (coffeyJohnstonTerm 2 1 7 n).re ≤ 59 / 2016 := by
    have hsf := seriesFiveFour_one_eq_coffeyJohnston_real (a := 2) (b := 1) (c := 7)
      (by norm_num) (by norm_num) (by norm_num)
    simp only [ofReal_one, ofReal_ofNat] at hsf
    rw [cjPre_eval 6 3 0 5] at hsf; norm_num [Nat.factorial] at hsf
    linarith [seriesFiveFour_2_1_7_one_re_le]
  refine ⟨by norm_num, by rw [hpre10]; norm_num, h1, ?_, ?_⟩ <;> (rw [hpre10]; norm_num; linarith)

/-- At `a = I, b = 5, c = 12` (`c > 2 * ‖a‖ + ‖b‖ + 4`), `zSeriesFiveFour I 5 12` and
`convOpFiveFour I 5 12 f` (`f z = z + (1 / 400) * z ^ 2`) fail `IsNonnegativeTaylor`. -/
theorem nonreal_zSeriesFiveFour_not_isNonnegativeTaylor :
    (2 * ‖I‖ + ‖(5 : ℂ)‖ + 4 < 12) ∧
      ¬ IsNonnegativeTaylor (zSeriesFiveFour I 5 12) ∧
      ¬ IsLambdaUpperStarlikePos 0 (4 / 3) (zSeriesFiveFour I 5 12) ∧
      ¬ IsLambdaUpperConvexPos 0 (4 / 3) (zSeriesFiveFour I 5 12) ∧
      ∃ f : ℂ → ℂ, IsDixitPalClass (1 / 100) (1 / 2) (-(1 / 2)) f ∧
        IsNonnegativeTaylor f ∧ ¬ IsNonnegativeTaylor (convOpFiveFour I 5 12 f) := by
  have hc12 := add_natCast_ne_zero_of_re_pos (w := (12 : ℂ)) (by norm_num)
  refine ⟨by norm_num, nonreal_zSeries_bundle (fun him ↦ ?_) (fun him ↦ ?_)⟩
  · rw [taylorCoeffZero_zSeriesFiveFour_succ I 5 12 hc12 1] at him
    norm_num [ascPochhammer_succ_eval] at him
  · rw [taylorCoeffZero_convOpFiveFour_succ hc12 quad_one_div_400.2.1.isNormalizedAnalytic 1,
      quad_one_div_400.2.2] at him
    norm_num [ascPochhammer_succ_eval] at him

/-- Counterexample showing `chp5thm2eqn1` fails when `c ≤ a + b + 2`: at `(1 / 2, 1 / 2, 5 / 2)`,
`zSeriesFiveFour (1 / 2) (1 / 2) (5 / 2)` fails `IsLambdaUpperConvexPos 0 (4 / 3)`. -/
theorem chp5thm2_missing_conv_bound_counterexample :
    ((1 / 2 : ℝ) + 1 / 2 + 1 < 5 / 2 ∧ (5 / 2 : ℝ) ≤ 1 / 2 + 1 / 2 + 2) ∧
      ¬ IsLambdaUpperConvexPos 0 (4 / 3) (zSeriesFiveFour (1 / 2) (1 / 2) (5 / 2)) :=
  ⟨⟨by norm_num, by norm_num⟩, not_isLambdaUpperConvexPos_half (k := 4) (by norm_num) fun n ↦ by
    simpa [show n + 2 = (n + 1) + 1 by omega] using taylorCoeffZero_zSeriesFiveFour_succ _ _ _
      (add_natCast_ne_zero_of_re_pos (w := (5 / 2 : ℂ)) (by norm_num)) (n + 1)⟩

/-- Counterexample showing `chp5thm3eqn1` uses `Γ(c - |a|)` instead of `Γ(|b|)`, differing by
`15120` at `a = 2, b = 5, c = 12`. -/
theorem chp5thm3_wrong_prefactor_mismatch :
    coffeyJohnstonPrefactor 2 5 12 = 15120 * driverJohnstonPrefactor 2 5 12 ∧
      driverJohnstonPrefactor 2 5 12 ≠ coffeyJohnstonPrefactor 2 5 12 := by
  rw [djPre_eval 11 4 9 6, cjPre_eval 11 4 4 6]; norm_num [Nat.factorial]

/-- At `a = 1, b = 3, c = 8`, the `chp5thm4eqn0` denominators vanish at `‖a‖ - 1` and
`(‖b‖ - 4)_4`. -/
theorem chp5thm4_pole_at_one_and_three :
    (2 * ‖(1 : ℂ)‖ + ‖(3 : ℂ)‖ < 8) ∧
      (‖(1 : ℂ)‖ - 1 = 0 ∧
        (‖(3 : ℂ)‖ - 4) * (‖(3 : ℂ)‖ - 3) * (‖(3 : ℂ)‖ - 2) * (‖(3 : ℂ)‖ - 1) = 0) :=
  ⟨by norm_num, by norm_num, by norm_num⟩

end Papers.arxiv_2308_04165

end
