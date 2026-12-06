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

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Section 2 Inclusion Theorems (`thm1eqn1`–`thm4eqn0`) for `arxiv-2308.04165`

Repaired Section 2 inclusion theorems and `λ = 0` corollaries for the normalized cubic
hypergeometric function `zSeriesFourThree a b c` (`z * ₄F₃(a, b/3, (b+1)/3, ...; z)`)
and the Hadamard convolution operator `convOpFourThree a b c f` in the upper starlike and upper
convex classes `IsLambdaUpperStarlike`, `IsLambdaUpperStarlikePos`, `IsLambdaUpperConvex`,
`IsLambdaUpperConvexPos`, `IsUpperStarlikeOfOrder`, and `IsUpperConvexOfOrder`, together with
concrete non-degenerate joint non-vacuity witnesses.

## Main declarations

* `zSeriesFourThree_isLambdaUpperStarlike`, `zSeriesFourThree_isLambdaUpperStarlikePos_iff`,
  `zSeriesFourThree_isUpperStarlikeOfOrder`, `zSeriesFourThree_isUpperStarlikeOfOrder_pos_iff`.
* `zSeriesFourThree_isLambdaUpperConvex`, `zSeriesFourThree_isLambdaUpperConvexPos_iff`,
  `zSeriesFourThree_isUpperConvexOfOrder`, `zSeriesFourThree_isUpperConvexOfOrder_pos_iff`.
* `convOpFourThree_isLambdaUpperConvex`, `convOpFourThree_isLambdaUpperConvexPos`,
  `convOpFourThree_isUpperConvexOfOrder`, `convOpFourThree_isUpperConvexOfOrder_pos`.
* `convOpFourThree_isLambdaUpperStarlike`, `convOpFourThree_isLambdaUpperStarlikePos`,
  `convOpFourThree_isUpperStarlikeOfOrder`, `convOpFourThree_isUpperStarlikeOfOrder_pos`.
* Joint non-vacuity witnesses: `witness_zSeriesFourThree_isLambdaUpperStarlikePos`,
  `witness_zSeriesFourThree_isLambdaUpperConvexPos_isSchlicht`,
  `witness_convOpFourThree_isLambdaUpperConvexPos_isSchlicht`,
  `witness_convOpFourThree_isLambdaUpperStarlikePos`.

## Source correspondence

* `main.tex` (`arXiv:2308.04165v1`, `2023-08-08`), Section 2.2:
  - Theorem 1 (`L421-L428`, Eq. (10) `thm1eqn1`) and Corollary (`L461-L468`).
  - Theorem 2 (`L470-L478`, Eq. (12) `thm2eqn1`) and Corollary (`L548-L556`).
  - Theorem 3 (`L566-L575`, Eq. (14) `thm3eqn0`) and Corollary (`L610-L619`).
  - Theorem 4 (`L620-L630`, Eq. (15) `thm4eqn0`) and Corollary (`L662-L672`).

## Formalization notes

See `Papers/arxiv-2308.04165/README.md#formalization-notes` for compiled discrepancies on
`(2α - 1)(1 + λ) ≤ 2`, the convergence threshold `c > |a| + |b| + 2` and repaired `+` sign in
`thm2eqn1`, and the `‖a‖ ≠ 1` and `3 < ‖b‖` hypotheses in `thm4eqn0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_04165

open Complex Filter Metric Set
open scoped Nat

/-! ### 1. Private Weight, Summability, and Moment Reduction Helpers -/

section PrivateHelpers

private def coeff43Real (a b c : ℝ) (n : ℕ) : ℝ :=
  ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ (3 * n)).eval b) /
    ((n ! : ℝ) * (ascPochhammer ℝ (3 * n)).eval c)

private lemma coeff43Real_zero (a b c : ℝ) : coeff43Real a b c 0 = 1 := by
  simp [coeff43Real]

private lemma coeff43Real_eq_generalizedCoeff (a b c : ℝ) (n : ℕ) :
    coeff43Real a b c n =
      Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] (1 : ℝ) n := by
  simp [coeff43Real, Hypergeometric.generalizedCoeff_four_three_mul_three]

private lemma weight_linear_pos {lam α : ℝ} (hlam1 : lam < 1) (hα1 : 1 < α)
    (hcond : (2 * α - 1) * (1 + lam) ≤ 2) (n : ℕ) :
    0 < (n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α := by
  have h0 : 0 ≤ 2 - (2 * α - 1) * (1 + lam) := by linarith
  have h1 : 0 ≤ 1 - (2 * α - 1) * lam := by
    have : 1 - (2 * α - 1) * lam = (2 - (2 * α - 1) * (1 + lam)) + 2 * (α - 1) := by ring
    linarith
  have hsub : 0 ≤ (n + 2 : ℝ) - (2 * α - 1) * (1 + (n + 1 : ℝ) * lam) := by
    rw [show (n + 2 : ℝ) - (2 * α - 1) * (1 + (n + 1 : ℝ) * lam) =
      (2 - (2 * α - 1) * (1 + lam)) + (n : ℝ) * (1 - (2 * α - 1) * lam) by ring]
    exact add_nonneg h0 (mul_nonneg (Nat.cast_nonneg n) h1)
  have hpos : 0 < ((n : ℝ) + 1) * (1 - lam) := mul_pos (by positivity) (sub_pos.mpr hlam1)
  have heq : 2 * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) =
      ((n : ℝ) + 1) * (1 - lam) + ((n + 2 : ℝ) - (2 * α - 1) * (1 + (n + 1 : ℝ) * lam)) := by
    ring
  linarith

private lemma seriesFourThree_one_re_eq_eulerIntegral4F3 (a b c : ℝ) (hb : 0 < b)
    (hcb : 0 < c - b) (hcab : 0 < c - a - b) :
    (∑' n : ℕ, coeff43Real a b c n) = (eulerIntegral4F3 (a : ℂ) (b : ℂ) (c : ℂ)).re := by
  have hsum_r : Summable (coeff43Real a b c) := by
    simpa only [← coeff43Real_eq_generalizedCoeff] using
      Complex.summable_generalizedCoeff_four_three_one_real (by linarith) hcab
  refine real_tsum_of_complex (Complex.ofRealCLM.summable hsum_r) ?_
  simp_rw [coeff43Real_eq_generalizedCoeff, ofReal_generalizedCoeff_four_three]
  rw [← seriesFourThree_one_eq_tsum_generalizedCoeff]
  exact seriesFourThree_one_eq_eulerIntegral4F3 (by simpa using hb)
    (by simpa [Complex.sub_re] using hcb) (by simpa [Complex.sub_re] using hcab)

private lemma summable_and_tsum_le_of_nonneg_of_le {u v : ℕ → ℝ} (C : ℝ)
    (hu : ∀ n : ℕ, 0 ≤ u n) (huv : ∀ n : ℕ, u n ≤ v n) (hv : Summable v)
    (hvC : ∑' n : ℕ, v n ≤ C) :
    Summable u ∧ ∑' n : ℕ, u n ≤ C :=
  have hsu : Summable u := Summable.of_nonneg_of_le hu huv hv
  ⟨hsu, (hsu.tsum_le_tsum huv hv).trans hvC⟩

private lemma summable_and_tsum_weighted_sub {g1 g2 : ℕ → ℝ} (c1 c2 u0 : ℝ) (w : ℕ → ℝ)
    {v1 v2 : ℝ} (hg1 : Summable g1) (hg2 : Summable g2) (hv1 : (∑' m : ℕ, g1 m) = v1)
    (hv2 : (∑' m : ℕ, g2 m) = v2) (hu0 : c1 * g1 0 - c2 * g2 0 = u0)
    (hw : ∀ n : ℕ, c1 * g1 (n + 1) - c2 * g2 (n + 1) = w n) :
    Summable w ∧ (∑' n : ℕ, w n) = c1 * v1 - c2 * v2 - u0 := by
  have hsub := (hg1.mul_left c1).sub (hg2.mul_left c2)
  refine ⟨((summable_nat_add_iff 1).mpr hsub).congr hw, ?_⟩
  have h0 := hsub.tsum_eq_zero_add
  rw [(hg1.mul_left c1).tsum_sub (hg2.mul_left c2), tsum_mul_left, tsum_mul_left,
    hv1, hv2] at h0
  rw [← tsum_congr hw]; linarith

private lemma weighted_linear_four_three_sum (a b c lam α : ℝ) (hb : 0 < b)
    (hcb : 0 < c - b) (hcab : 1 < c - a - b) :
    Summable (fun n : ℕ ↦
        ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * coeff43Real a b c (n + 1)) ∧
      (∑' n : ℕ, ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * coeff43Real a b c (n + 1)) =
        (1 - α * lam) * (a * b * (b + 1) * (b + 2) / (c * (c + 1) * (c + 2))) *
            (eulerIntegral4F3 ((a : ℂ) + 1) ((b : ℂ) + 3) ((c : ℂ) + 3)).re -
          (α - 1) * (eulerIntegral4F3 (a : ℂ) (b : ℂ) (c : ℂ)).re + (α - 1) := by
  have hc : 0 < c := by linarith
  have hs0 : Summable (coeff43Real a b c) := by
    simpa only [← coeff43Real_eq_generalizedCoeff] using
      Complex.summable_generalizedCoeff_four_three_one_real hc (by linarith)
  have hs1 : Summable (fun m : ℕ ↦ ((m : ℝ) + 1) * coeff43Real a b c m) := by
    simpa only [← coeff43Real_eq_generalizedCoeff] using
      summable_succ_mul_coeff_four_three_real hc hcab
  let w : ℕ → ℝ := fun n ↦
    ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * coeff43Real a b c (n + 1)
  obtain ⟨hs, hts⟩ := summable_and_tsum_weighted_sub (1 - α * lam) (α * (1 - lam)) (-(α - 1)) w
    hs1 hs0
    (by simpa only [coeff43Real] using tsum_succ_mul_pochhammer_four_three_real hb hcb hcab)
    (seriesFourThree_one_re_eq_eulerIntegral4F3 a b c hb hcb (by linarith))
    (by simp [coeff43Real_zero]; ring) (fun n ↦ by dsimp only [w]; push_cast; ring)
  exact ⟨hs, by rw [hts]; ring⟩

private lemma weighted_quadratic_four_three_sum (a b c lam α : ℝ) (hb : 0 < b)
    (hcb : 0 < c - b) (hcab : 2 < c - a - b) :
    Summable (fun n : ℕ ↦ (n + 2 : ℝ) *
        ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * coeff43Real a b c (n + 1)) ∧
      (∑' n : ℕ, (n + 2 : ℝ) *
          ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * coeff43Real a b c (n + 1)) =
        (1 - α * lam) *
            (a * (a + 1) * (ascPochhammer ℝ 6).eval b / (ascPochhammer ℝ 6).eval c) *
            (eulerIntegral4F3 ((a : ℂ) + 2) ((b : ℂ) + 6) ((c : ℂ) + 6)).re +
          (3 - 2 * α * lam - α) *
            (a * b * (b + 1) * (b + 2) / (c * (c + 1) * (c + 2))) *
            (eulerIntegral4F3 ((a : ℂ) + 1) ((b : ℂ) + 3) ((c : ℂ) + 3)).re -
          (α - 1) * (eulerIntegral4F3 (a : ℂ) (b : ℂ) (c : ℂ)).re + (α - 1) := by
  have hc : 0 < c := by linarith
  have hs1 : Summable (fun m : ℕ ↦ ((m : ℝ) + 1) * coeff43Real a b c m) := by
    simpa only [← coeff43Real_eq_generalizedCoeff] using
      summable_succ_mul_coeff_four_three_real hc (by linarith)
  have hs2 : Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ 2 * coeff43Real a b c m) := by
    simpa only [← coeff43Real_eq_generalizedCoeff] using
      summable_succ_sq_mul_coeff_four_three_real hc hcab
  let w : ℕ → ℝ := fun n ↦
    (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * coeff43Real a b c (n + 1)
  obtain ⟨hs, hts⟩ := summable_and_tsum_weighted_sub (1 - α * lam) (α * (1 - lam)) (-(α - 1)) w
    hs2 hs1
    (by simpa only [coeff43Real] using tsum_succ_sq_mul_pochhammer_four_three_real hb hcb hcab)
    (by simpa only [coeff43Real] using
      tsum_succ_mul_pochhammer_four_three_real (a := a) hb hcb (by linarith))
    (by simp [coeff43Real_zero]; ring) (fun n ↦ by dsimp only [w]; push_cast; ring)
  exact ⟨hs, by rw [hts]; ring⟩

private lemma weighted_div_succ_four_three_sum (a b c lam α : ℝ) (ha1 : a ≠ 1)
    (hb3 : 3 < b) (hcb : 0 < c - b) (hcab : 0 < c - a - b) :
    Summable (fun n : ℕ ↦ ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
        (coeff43Real a b c (n + 1) / (n + 2 : ℝ))) ∧
      (∑' n : ℕ, ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
          (coeff43Real a b c (n + 1) / (n + 2 : ℝ))) =
        (1 - α * lam) * (eulerIntegral4F3 (a : ℂ) (b : ℂ) (c : ℂ)).re -
          α * (1 - lam) *
            (((c - 3) * (c - 2) * (c - 1) / ((a - 1) * ((b - 3) * (b - 2) * (b - 1)))) *
              ((eulerIntegral4F3 ((a : ℂ) - 1) ((b : ℂ) - 3) ((c : ℂ) - 3)).re - 1)) +
          (α - 1) := by
  have hc : 0 < c := by linarith
  have hs0 : Summable (coeff43Real a b c) := by
    simpa only [← coeff43Real_eq_generalizedCoeff] using
      Complex.summable_generalizedCoeff_four_three_one_real hc hcab
  have hs_div : Summable (fun m : ℕ ↦ coeff43Real a b c m / ((m : ℝ) + 1)) := by
    simpa only [← coeff43Real_eq_generalizedCoeff] using
      summable_coeff_four_three_div_succ_real hc (by linarith)
  let w : ℕ → ℝ := fun n ↦
    ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * (coeff43Real a b c (n + 1) / (n + 2 : ℝ))
  obtain ⟨hs, hts⟩ := summable_and_tsum_weighted_sub (1 - α * lam) (α * (1 - lam)) (-(α - 1)) w
    hs0 hs_div
    (seriesFourThree_one_re_eq_eulerIntegral4F3 a b c (by linarith) hcb hcab)
    (by simpa only [coeff43Real] using
      tsum_pochhammer_four_three_div_succ_real ha1 hb3 hcb (by linarith))
    (by simp [coeff43Real_zero]; ring)
    (fun n ↦ by
      have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
      dsimp only [w]; push_cast; field_simp [hn2]; ring)
  exact ⟨hs, by rw [hts]; ring⟩

private lemma re_taylorCoeffZero_zSeriesFourThree_of_nonneg {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (n : ℕ) :
    (taylorCoeffZero (zSeriesFourThree a b c) (n + 2)).re = coeff43Real a b c (n + 1) := by
  have hfV := isNonnegativeTaylor_zSeriesFourThree ha hb hc
  have hnorm := norm_taylorCoeffZero_zSeriesFourThree_of_nonneg ha hb hc (n + 1)
  rwa [hfV.taylorCoeffZero_eq_ofReal (n + 2), Complex.norm_real,
    Real.norm_of_nonneg (hfV.taylorCoeffZero_re_nonneg (n + 2))] at hnorm

private lemma norm_taylorCoeffZero_zSeriesFourThree_le_coeff43Real (a b : ℂ) {c : ℝ}
    (hc : 0 < c) (n : ℕ) :
    ‖taylorCoeffZero (zSeriesFourThree a b c) (n + 2)‖ ≤ coeff43Real ‖a‖ ‖b‖ c (n + 1) := by
  rw [show n + 2 = (n + 1) + 1 by omega]
  exact norm_taylorCoeffZero_zSeriesFourThree_le a b hc (n + 1)

private lemma norm_taylorCoeffZero_convOpFourThree_le (a b : ℂ) {c : ℝ} (hc : 0 < c)
    {τ : ℂ} {A B : ℝ} {f : ℂ → ℂ} (hf : IsDixitPalClass τ A B f) (n : ℕ) :
    ‖taylorCoeffZero (convOpFourThree a b (c : ℂ) f) (n + 2)‖ ≤
      coeff43Real ‖a‖ ‖b‖ c (n + 1) * ((A - B) * ‖τ‖ / (n + 2 : ℝ)) := by
  have hc' := add_natCast_ne_zero_of_re_pos (by simpa using hc : 0 < (c : ℂ).re)
  have hconv := taylorCoeffZero_convOpFourThree_succ (a := a) (b := b) (c := (c : ℂ))
    hc' hf.isNormalizedAnalytic (n + 1)
  have hz := taylorCoeffZero_zSeriesFourThree_succ a b (c : ℂ) hc' (n + 1)
  rw [show (n + 1) + 1 = n + 2 by omega] at hconv hz
  rw [hconv, ← hz, norm_mul]
  exact mul_le_mul (norm_taylorCoeffZero_zSeriesFourThree_le_coeff43Real a b hc n)
    (by simpa [Nat.cast_add, Nat.cast_ofNat] using dixitPal_coeff_bound hf (by omega : 2 ≤ n + 2))
    (norm_nonneg _) (div_nonneg (mul_nonneg (Complex.ascPochhammer_eval_nonneg_of_nonneg _
      (norm_nonneg a)) (Complex.ascPochhammer_eval_nonneg_of_nonneg _ (norm_nonneg b)))
      (mul_nonneg (Nat.cast_nonneg _)
        (Complex.ascPochhammer_eval_pos_of_pos _ hc).le))

private lemma convOpFourThree_weighted_tsum_le {a b : ℂ} {c : ℝ} {τ : ℂ} {A B : ℝ}
    {f : ℂ → ℂ} (α : ℝ) (w : ℕ → ℝ) {v : ℕ → ℝ} (hc : 0 < c)
    (hf : IsDixitPalClass τ A B f) (hw : ∀ n : ℕ, 0 ≤ w n)
    (hv_eq : ∀ n : ℕ, w n * (coeff43Real ‖a‖ ‖b‖ c (n + 1) / (n + 2 : ℝ)) = v n)
    (hsv : Summable v)
    (htsv : (∑' n : ℕ, v n) ≤
      (α - 1) * ((1 - (A - B) * ‖τ‖) / ((A - B) * ‖τ‖)) + (α - 1)) :
    Summable (fun n : ℕ ↦ w n * ‖taylorCoeffZero (convOpFourThree a b (c : ℂ) f) (n + 2)‖) ∧
      (∑' n : ℕ, w n * ‖taylorCoeffZero (convOpFourThree a b (c : ℂ) f) (n + 2)‖) ≤ α - 1 := by
  have hM : 0 < (A - B) * ‖τ‖ :=
    mul_pos (sub_pos.mpr hf.B_lt_A) (norm_pos_iff.mpr hf.tau_ne_zero)
  have hMne : (A - B) * ‖τ‖ ≠ 0 := hM.ne'
  refine summable_and_tsum_le_of_nonneg_of_le (α - 1)
    (fun n ↦ mul_nonneg (hw n) (norm_nonneg _)) (fun n ↦ ?_) (hsv.mul_left ((A - B) * ‖τ‖)) ?_
  · have hmul := mul_le_mul_of_nonneg_left (norm_taylorCoeffZero_convOpFourThree_le a b hc hf n)
      (hw n)
    refine hmul.trans_eq ?_; rw [← hv_eq n]; ring
  · rw [tsum_mul_left]
    calc ((A - B) * ‖τ‖) * (∑' n : ℕ, v n)
        ≤ ((A - B) * ‖τ‖) *
            ((α - 1) * ((1 - (A - B) * ‖τ‖) / ((A - B) * ‖τ‖)) + (α - 1)) :=
          mul_le_mul_of_nonneg_left htsv hM.le
      _ = α - 1 := by generalize (A - B) * ‖τ‖ = M at hMne ⊢; field_simp [hMne]; ring

end PrivateHelpers

/-! ### 2. Starlike and Convex Inclusion Theorems for `z * F(z)` (`thm1eqn1`, `thm2eqn1`) -/

section SeriesInclusions

/-- **Theorem 1 (`thm1eqn1`)**: sufficient integral condition for `zSeriesFourThree a b c`
(`a, b ∈ ℂ`, `b ≠ 0`, `‖a‖ + ‖b‖ + 1 < c`) to belong to `IsLambdaUpperStarlike lam α`. -/
theorem zSeriesFourThree_isLambdaUpperStarlike {a b : ℂ} {c lam α : ℝ}
    (hb : b ≠ 0) (hcab : ‖a‖ + ‖b‖ + 1 < c) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hα1 : 1 < α) (hcond : (2 * α - 1) * (1 + lam) ≤ 2)
    (hle : (1 - α * lam) * (‖a‖ * ‖b‖ * (‖b‖ + 1) * (‖b‖ + 2) / (c * (c + 1) * (c + 2))) *
          (eulerIntegral4F3 ((‖a‖ : ℂ) + 1) ((‖b‖ : ℂ) + 3) ((c : ℂ) + 3)).re ≤
        (α - 1) * (eulerIntegral4F3 (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ)).re) :
    IsLambdaUpperStarlike lam α (zSeriesFourThree a b c) := by
  have hc : 0 < c := by linarith [norm_nonneg a, norm_nonneg b]
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hc' := add_natCast_ne_zero_of_re_pos (by simpa using hc : 0 < (c : ℂ).re)
  obtain ⟨hs_maj, hts_maj⟩ := weighted_linear_four_three_sum ‖a‖ ‖b‖ c lam α hb_pos
    (by linarith [norm_nonneg a]) (by linarith)
  obtain ⟨hs, hts⟩ := summable_and_tsum_le_of_nonneg_of_le (α - 1)
    (fun n ↦ mul_nonneg (weight_linear_pos hlam1 hα1 hcond n).le (norm_nonneg _))
    (fun n ↦ mul_le_mul_of_nonneg_left
      (norm_taylorCoeffZero_zSeriesFourThree_le_coeff43Real a b hc n)
      (weight_linear_pos hlam1 hα1 hcond n).le)
    hs_maj (by rw [hts_maj]; linarith)
  exact isLambdaUpperStarlike_of_tsum_le (isNormalizedAnalytic_zSeriesFourThree a b (c : ℂ) hc')
    hlam0 hlam1 hα1 hcond hs hts

/-- **Theorem 1 (`thm1eqn1`, positive coefficients)**: necessary and sufficient integral condition
for `zSeriesFourThree a b c` (`0 ≤ a`, `0 < b`, `a + b + 1 < c`) to belong to
`IsLambdaUpperStarlikePos lam α`. -/
theorem zSeriesFourThree_isLambdaUpperStarlikePos_iff {a b c lam α : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hcab : a + b + 1 < c) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hα1 : 1 < α) (hcond : (2 * α - 1) * (1 + lam) ≤ 2) :
    IsLambdaUpperStarlikePos lam α (zSeriesFourThree a b c) ↔
      (1 - α * lam) * (a * b * (b + 1) * (b + 2) / (c * (c + 1) * (c + 2))) *
          (eulerIntegral4F3 ((a : ℂ) + 1) ((b : ℂ) + 3) ((c : ℂ) + 3)).re ≤
        (α - 1) * (eulerIntegral4F3 (a : ℂ) (b : ℂ) (c : ℂ)).re := by
  have hc : 0 < c := by linarith
  have hfV := isNonnegativeTaylor_zSeriesFourThree ha hb.le hc
  obtain ⟨hs, hts⟩ := weighted_linear_four_three_sum a b c lam α hb (by linarith) (by linarith)
  have hcoeff : ∀ n : ℕ,
      ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
          (taylorCoeffZero (zSeriesFourThree a b c) (n + 2)).re =
        ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * coeff43Real a b c (n + 1) :=
    fun n ↦ by rw [re_taylorCoeffZero_zSeriesFourThree_of_nonneg ha hb.le hc n]
  rw [murugu_starlikePos_iff hlam0 hlam1 hα1 hcond]
  simp only [hcoeff]
  refine ⟨fun ⟨_, _, hle⟩ ↦ by linarith [hts], fun hle ↦ ⟨hfV, hs, by linarith [hts]⟩⟩

/-- **Corollary to Theorem 1 (`λ = 0`)**: sufficient integral condition for
`zSeriesFourThree a b c` to belong to `IsUpperStarlikeOfOrder α` (`1 < α ≤ 4 / 3`). -/
theorem zSeriesFourThree_isUpperStarlikeOfOrder {a b : ℂ} {c α : ℝ}
    (hb : b ≠ 0) (hcab : ‖a‖ + ‖b‖ + 1 < c) (hα1 : 1 < α) (hα43 : α ≤ 4 / 3)
    (hle : (‖a‖ * ‖b‖ * (‖b‖ + 1) * (‖b‖ + 2) / (c * (c + 1) * (c + 2))) *
          (eulerIntegral4F3 ((‖a‖ : ℂ) + 1) ((‖b‖ : ℂ) + 3) ((c : ℂ) + 3)).re ≤
        (α - 1) * (eulerIntegral4F3 (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ)).re) :
    IsUpperStarlikeOfOrder α (zSeriesFourThree a b c) :=
  isLambdaUpperStarlike_zero_iff.mp (zSeriesFourThree_isLambdaUpperStarlike hb hcab le_rfl
    zero_lt_one hα1 (by linarith) (by simpa using hle))

/-- **Corollary to Theorem 1 (`λ = 0`, positive coefficients)**: necessary and sufficient integral
condition for `zSeriesFourThree a b c` to belong to `IsLambdaUpperStarlikePos 0 α`
(`1 < α ≤ 4 / 3`). -/
theorem zSeriesFourThree_isUpperStarlikeOfOrder_pos_iff {a b c α : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hcab : a + b + 1 < c) (hα1 : 1 < α) (hα43 : α ≤ 4 / 3) :
    IsLambdaUpperStarlikePos 0 α (zSeriesFourThree a b c) ↔
      (a * b * (b + 1) * (b + 2) / (c * (c + 1) * (c + 2))) *
          (eulerIntegral4F3 ((a : ℂ) + 1) ((b : ℂ) + 3) ((c : ℂ) + 3)).re ≤
        (α - 1) * (eulerIntegral4F3 (a : ℂ) (b : ℂ) (c : ℂ)).re := by
  simpa using zSeriesFourThree_isLambdaUpperStarlikePos_iff ha hb hcab le_rfl zero_lt_one hα1
    (by linarith)

/-- **Theorem 2 (`thm2eqn1`)**: repaired sufficient integral condition (with `‖a‖ + ‖b‖ + 2 < c`
and `+ (3 - 2 * α * lam - α)`) for `zSeriesFourThree a b c` to belong to
`IsLambdaUpperConvex lam α`. -/
theorem zSeriesFourThree_isLambdaUpperConvex {a b : ℂ} {c lam α : ℝ}
    (hb : b ≠ 0) (hcab : ‖a‖ + ‖b‖ + 2 < c) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hα1 : 1 < α) (hcond : (2 * α - 1) * (1 + lam) ≤ 2)
    (hle : (1 - α * lam) *
            (‖a‖ * (‖a‖ + 1) * (ascPochhammer ℝ 6).eval ‖b‖ / (ascPochhammer ℝ 6).eval c) *
            (eulerIntegral4F3 ((‖a‖ : ℂ) + 2) ((‖b‖ : ℂ) + 6) ((c : ℂ) + 6)).re +
          (3 - 2 * α * lam - α) *
            (‖a‖ * ‖b‖ * (‖b‖ + 1) * (‖b‖ + 2) / (c * (c + 1) * (c + 2))) *
            (eulerIntegral4F3 ((‖a‖ : ℂ) + 1) ((‖b‖ : ℂ) + 3) ((c : ℂ) + 3)).re ≤
        (α - 1) * (eulerIntegral4F3 (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ)).re) :
    IsLambdaUpperConvex lam α (zSeriesFourThree a b c) := by
  have hc : 0 < c := by linarith [norm_nonneg a, norm_nonneg b]
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hc' := add_natCast_ne_zero_of_re_pos (by simpa using hc : 0 < (c : ℂ).re)
  obtain ⟨hs_maj, hts_maj⟩ := weighted_quadratic_four_three_sum ‖a‖ ‖b‖ c lam α hb_pos
    (by linarith [norm_nonneg a]) (by linarith)
  have hw_nn : ∀ n : ℕ, 0 ≤ (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) :=
    fun n ↦ mul_nonneg (by positivity) (weight_linear_pos hlam1 hα1 hcond n).le
  obtain ⟨hs, hts⟩ := summable_and_tsum_le_of_nonneg_of_le (α - 1)
    (fun n ↦ mul_nonneg (hw_nn n) (norm_nonneg _))
    (fun n ↦ mul_le_mul_of_nonneg_left
      (norm_taylorCoeffZero_zSeriesFourThree_le_coeff43Real a b hc n) (hw_nn n))
    hs_maj (by rw [hts_maj]; linarith)
  exact isLambdaUpperConvex_of_tsum_le (isNormalizedAnalytic_zSeriesFourThree a b (c : ℂ) hc')
    hlam0 hlam1 hα1 hcond hs hts

/-- **Theorem 2 (`thm2eqn1`, positive coefficients)**: repaired necessary and sufficient integral
condition for `zSeriesFourThree a b c` (`0 ≤ a`, `0 < b`, `a + b + 2 < c`) to belong to
`IsLambdaUpperConvexPos lam α`. -/
theorem zSeriesFourThree_isLambdaUpperConvexPos_iff {a b c lam α : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hcab : a + b + 2 < c) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hα1 : 1 < α) (hcond : (2 * α - 1) * (1 + lam) ≤ 2) :
    IsLambdaUpperConvexPos lam α (zSeriesFourThree a b c) ↔
      (1 - α * lam) * (a * (a + 1) * (ascPochhammer ℝ 6).eval b / (ascPochhammer ℝ 6).eval c) *
            (eulerIntegral4F3 ((a : ℂ) + 2) ((b : ℂ) + 6) ((c : ℂ) + 6)).re +
          (3 - 2 * α * lam - α) * (a * b * (b + 1) * (b + 2) / (c * (c + 1) * (c + 2))) *
            (eulerIntegral4F3 ((a : ℂ) + 1) ((b : ℂ) + 3) ((c : ℂ) + 3)).re ≤
        (α - 1) * (eulerIntegral4F3 (a : ℂ) (b : ℂ) (c : ℂ)).re := by
  have hc : 0 < c := by linarith
  have hfV := isNonnegativeTaylor_zSeriesFourThree ha hb.le hc
  obtain ⟨hs, hts⟩ := weighted_quadratic_four_three_sum a b c lam α hb (by linarith) (by linarith)
  have hcoeff : ∀ n : ℕ,
      (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
          (taylorCoeffZero (zSeriesFourThree a b c) (n + 2)).re =
        (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * coeff43Real a b c (n + 1) :=
    fun n ↦ by rw [re_taylorCoeffZero_zSeriesFourThree_of_nonneg ha hb.le hc n]
  rw [murugu_convexPos_iff hlam0 hlam1 hα1 hcond]
  simp only [hcoeff]
  refine ⟨fun ⟨_, _, hle⟩ ↦ by linarith [hts], fun hle ↦ ⟨hfV, hs, by linarith [hts]⟩⟩

/-- **Corollary to Theorem 2 (`λ = 0`)**: repaired sufficient integral condition for
`zSeriesFourThree a b c` to belong to `IsUpperConvexOfOrder α` (`1 < α ≤ 4 / 3`). -/
theorem zSeriesFourThree_isUpperConvexOfOrder {a b : ℂ} {c α : ℝ}
    (hb : b ≠ 0) (hcab : ‖a‖ + ‖b‖ + 2 < c) (hα1 : 1 < α) (hα43 : α ≤ 4 / 3)
    (hle : (‖a‖ * (‖a‖ + 1) * (ascPochhammer ℝ 6).eval ‖b‖ / (ascPochhammer ℝ 6).eval c) *
            (eulerIntegral4F3 ((‖a‖ : ℂ) + 2) ((‖b‖ : ℂ) + 6) ((c : ℂ) + 6)).re +
          (3 - α) * (‖a‖ * ‖b‖ * (‖b‖ + 1) * (‖b‖ + 2) / (c * (c + 1) * (c + 2))) *
            (eulerIntegral4F3 ((‖a‖ : ℂ) + 1) ((‖b‖ : ℂ) + 3) ((c : ℂ) + 3)).re ≤
        (α - 1) * (eulerIntegral4F3 (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ)).re) :
    IsUpperConvexOfOrder α (zSeriesFourThree a b c) :=
  isLambdaUpperConvex_zero_iff.mp (zSeriesFourThree_isLambdaUpperConvex hb hcab le_rfl
    zero_lt_one hα1 (by linarith) (by simpa using hle))

/-- **Corollary to Theorem 2 (`λ = 0`, positive coefficients)**: repaired necessary and sufficient
integral condition for `zSeriesFourThree a b c` to belong to `IsLambdaUpperConvexPos 0 α`
(`1 < α ≤ 4 / 3`). -/
theorem zSeriesFourThree_isUpperConvexOfOrder_pos_iff {a b c α : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hcab : a + b + 2 < c) (hα1 : 1 < α) (hα43 : α ≤ 4 / 3) :
    IsLambdaUpperConvexPos 0 α (zSeriesFourThree a b c) ↔
      (a * (a + 1) * (ascPochhammer ℝ 6).eval b / (ascPochhammer ℝ 6).eval c) *
            (eulerIntegral4F3 ((a : ℂ) + 2) ((b : ℂ) + 6) ((c : ℂ) + 6)).re +
          (3 - α) * (a * b * (b + 1) * (b + 2) / (c * (c + 1) * (c + 2))) *
            (eulerIntegral4F3 ((a : ℂ) + 1) ((b : ℂ) + 3) ((c : ℂ) + 3)).re ≤
        (α - 1) * (eulerIntegral4F3 (a : ℂ) (b : ℂ) (c : ℂ)).re := by
  simpa using zSeriesFourThree_isLambdaUpperConvexPos_iff ha hb hcab le_rfl zero_lt_one hα1
    (by linarith)

end SeriesInclusions

/-! ### 3. Convolution Inclusion Theorems for `I_3(f)` (`thm3eqn0`, `thm4eqn0`) -/

section ConvolutionInclusions

/-- **Theorem 3 (`thm3eqn0`)**: sufficient integral condition for `convOpFourThree a b c f` to
map `f ∈ IsDixitPalClass τ A B` into `IsLambdaUpperConvex lam α`. -/
theorem convOpFourThree_isLambdaUpperConvex {a b : ℂ} {c lam α : ℝ} {τ : ℂ} {A B : ℝ}
    {f : ℂ → ℂ} (hb : b ≠ 0) (hcab : ‖a‖ + ‖b‖ + 1 < c) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hα1 : 1 < α) (hcond : (2 * α - 1) * (1 + lam) ≤ 2) (hf : IsDixitPalClass τ A B f)
    (hle : (1 - α * lam) * (‖a‖ * ‖b‖ * (‖b‖ + 1) * (‖b‖ + 2) / (c * (c + 1) * (c + 2))) *
            (eulerIntegral4F3 ((‖a‖ : ℂ) + 1) ((‖b‖ : ℂ) + 3) ((c : ℂ) + 3)).re -
          (α - 1) * (eulerIntegral4F3 (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ)).re ≤
        (α - 1) * ((1 - (A - B) * ‖τ‖) / ((A - B) * ‖τ‖))) :
    IsLambdaUpperConvex lam α (convOpFourThree a b c f) := by
  have hc : 0 < c := by linarith [norm_nonneg a, norm_nonneg b]
  have hc' := add_natCast_ne_zero_of_re_pos (by simpa using hc : 0 < (c : ℂ).re)
  obtain ⟨hs_lin, hts_lin⟩ := weighted_linear_four_three_sum ‖a‖ ‖b‖ c lam α
    (norm_pos_iff.mpr hb) (by linarith [norm_nonneg a]) (by linarith)
  obtain ⟨hs, hts⟩ := convOpFourThree_weighted_tsum_le α
    (fun n ↦ (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α)) hc hf
    (fun n ↦ mul_nonneg (by positivity) (weight_linear_pos hlam1 hα1 hcond n).le)
    (fun n ↦ by
      have hn2 : (n + 2 : ℝ) ≠ 0 := by positivity
      field_simp [hn2])
    hs_lin (by rw [hts_lin]; linarith)
  exact isLambdaUpperConvex_of_tsum_le
    (isNormalizedAnalytic_convOpFourThree hc' hf.isNormalizedAnalytic)
    hlam0 hlam1 hα1 hcond hs hts

/-- **Theorem 3 (`thm3eqn0`, positive coefficients)**: sufficient integral condition for
`convOpFourThree a b c f` (`0 ≤ a`, `0 < b`, `a + b + 1 < c`) to map
`f ∈ IsDixitPalClass τ A B ∩ IsNonnegativeTaylor` into `IsLambdaUpperConvexPos lam α`. -/
theorem convOpFourThree_isLambdaUpperConvexPos {a b c lam α : ℝ} {τ : ℂ} {A B : ℝ}
    {f : ℂ → ℂ} (ha : 0 ≤ a) (hb : 0 < b) (hcab : a + b + 1 < c)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hα1 : 1 < α) (hcond : (2 * α - 1) * (1 + lam) ≤ 2)
    (hf : IsDixitPalClass τ A B f) (hfV : IsNonnegativeTaylor f)
    (hle : (1 - α * lam) * (a * b * (b + 1) * (b + 2) / (c * (c + 1) * (c + 2))) *
            (eulerIntegral4F3 ((a : ℂ) + 1) ((b : ℂ) + 3) ((c : ℂ) + 3)).re -
          (α - 1) * (eulerIntegral4F3 (a : ℂ) (b : ℂ) (c : ℂ)).re ≤
        (α - 1) * ((1 - (A - B) * ‖τ‖) / ((A - B) * ‖τ‖))) :
    IsLambdaUpperConvexPos lam α (convOpFourThree a b c f) :=
  isLambdaUpperConvexPos_iff.mpr
    ⟨convOpFourThree_isLambdaUpperConvex (ofReal_ne_zero.mpr hb.ne')
        (by simpa [Complex.norm_real, Real.norm_of_nonneg ha,
          Real.norm_of_nonneg hb.le] using hcab)
        hlam0 hlam1 hα1 hcond hf
        (by simpa [Complex.norm_real, Real.norm_of_nonneg ha,
          Real.norm_of_nonneg hb.le] using hle),
      isNonnegativeTaylor_convOpFourThree ha hb.le (by linarith) hfV⟩

/-- **Corollary to Theorem 3 (`λ = 0`)**: sufficient integral condition for
`convOpFourThree a b c f` to map `f ∈ IsDixitPalClass τ A B` into
`IsUpperConvexOfOrder α` (`1 < α ≤ 4 / 3`). -/
theorem convOpFourThree_isUpperConvexOfOrder {a b : ℂ} {c α : ℝ} {τ : ℂ} {A B : ℝ}
    {f : ℂ → ℂ} (hb : b ≠ 0) (hcab : ‖a‖ + ‖b‖ + 1 < c) (hα1 : 1 < α) (hα43 : α ≤ 4 / 3)
    (hf : IsDixitPalClass τ A B f)
    (hle : (‖a‖ * ‖b‖ * (‖b‖ + 1) * (‖b‖ + 2) / (c * (c + 1) * (c + 2))) *
            (eulerIntegral4F3 ((‖a‖ : ℂ) + 1) ((‖b‖ : ℂ) + 3) ((c : ℂ) + 3)).re -
          (α - 1) * (eulerIntegral4F3 (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ)).re ≤
        (α - 1) * ((1 - (A - B) * ‖τ‖) / ((A - B) * ‖τ‖))) :
    IsUpperConvexOfOrder α (convOpFourThree a b c f) :=
  isLambdaUpperConvex_zero_iff.mp (convOpFourThree_isLambdaUpperConvex hb hcab le_rfl zero_lt_one
    hα1 (by linarith) hf (by simpa using hle))

/-- **Corollary to Theorem 3 (`λ = 0`, positive coefficients)**: sufficient integral condition for
`convOpFourThree a b c f` to map `f ∈ IsDixitPalClass τ A B ∩ IsNonnegativeTaylor` into
`IsLambdaUpperConvexPos 0 α` (`1 < α ≤ 4 / 3`). -/
theorem convOpFourThree_isUpperConvexOfOrder_pos {a b c α : ℝ} {τ : ℂ} {A B : ℝ}
    {f : ℂ → ℂ} (ha : 0 ≤ a) (hb : 0 < b) (hcab : a + b + 1 < c) (hα1 : 1 < α) (hα43 : α ≤ 4 / 3)
    (hf : IsDixitPalClass τ A B f) (hfV : IsNonnegativeTaylor f)
    (hle : (a * b * (b + 1) * (b + 2) / (c * (c + 1) * (c + 2))) *
            (eulerIntegral4F3 ((a : ℂ) + 1) ((b : ℂ) + 3) ((c : ℂ) + 3)).re -
          (α - 1) * (eulerIntegral4F3 (a : ℂ) (b : ℂ) (c : ℂ)).re ≤
        (α - 1) * ((1 - (A - B) * ‖τ‖) / ((A - B) * ‖τ‖))) :
    IsLambdaUpperConvexPos 0 α (convOpFourThree a b c f) :=
  convOpFourThree_isLambdaUpperConvexPos ha hb hcab le_rfl zero_lt_one hα1 (by linarith) hf hfV
    (by simpa using hle)

/-- **Theorem 4 (`thm4eqn0`)**: repaired sufficient integral condition (`‖a‖ ≠ 1`, `3 < ‖b‖`,
`‖a‖ + ‖b‖ + 1 < c`) for `convOpFourThree a b c f` to map `f ∈ IsDixitPalClass τ A B` into
`IsLambdaUpperStarlike lam α`. -/
theorem convOpFourThree_isLambdaUpperStarlike {a b : ℂ} {c lam α : ℝ} {τ : ℂ} {A B : ℝ}
    {f : ℂ → ℂ} (ha1 : ‖a‖ ≠ 1) (hb3 : 3 < ‖b‖) (hcab : ‖a‖ + ‖b‖ + 1 < c)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hα1 : 1 < α) (hcond : (2 * α - 1) * (1 + lam) ≤ 2)
    (hf : IsDixitPalClass τ A B f)
    (hle : (1 - α * lam) * (eulerIntegral4F3 (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ)).re -
          α * (1 - lam) *
            (((c - 3) * (c - 2) * (c - 1) /
                ((‖a‖ - 1) * ((‖b‖ - 3) * (‖b‖ - 2) * (‖b‖ - 1)))) *
              ((eulerIntegral4F3 ((‖a‖ : ℂ) - 1) ((‖b‖ : ℂ) - 3) ((c : ℂ) - 3)).re - 1)) ≤
        (α - 1) * ((1 - (A - B) * ‖τ‖) / ((A - B) * ‖τ‖))) :
    IsLambdaUpperStarlike lam α (convOpFourThree a b c f) := by
  have hc : 0 < c := by linarith [norm_nonneg a]
  have hc' := add_natCast_ne_zero_of_re_pos (by simpa using hc : 0 < (c : ℂ).re)
  obtain ⟨hs_div, hts_div⟩ := weighted_div_succ_four_three_sum ‖a‖ ‖b‖ c lam α ha1 hb3
    (by linarith [norm_nonneg a]) (by linarith)
  obtain ⟨hs, hts⟩ := convOpFourThree_weighted_tsum_le α
    (fun n ↦ (n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) hc hf
    (fun n ↦ (weight_linear_pos hlam1 hα1 hcond n).le) (fun _ ↦ rfl)
    hs_div (by rw [hts_div]; linarith)
  exact isLambdaUpperStarlike_of_tsum_le
    (isNormalizedAnalytic_convOpFourThree hc' hf.isNormalizedAnalytic)
    hlam0 hlam1 hα1 hcond hs hts

/-- **Theorem 4 (`thm4eqn0`, positive coefficients)**: repaired sufficient integral condition for
`convOpFourThree a b c f` (`0 ≤ a`, `a ≠ 1`, `3 < b`, `a + b + 1 < c`) to map
`f ∈ IsDixitPalClass τ A B ∩ IsNonnegativeTaylor` into `IsLambdaUpperStarlikePos lam α`. -/
theorem convOpFourThree_isLambdaUpperStarlikePos {a b c lam α : ℝ} {τ : ℂ} {A B : ℝ}
    {f : ℂ → ℂ} (ha : 0 ≤ a) (ha1 : a ≠ 1) (hb3 : 3 < b) (hcab : a + b + 1 < c)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hα1 : 1 < α) (hcond : (2 * α - 1) * (1 + lam) ≤ 2)
    (hf : IsDixitPalClass τ A B f) (hfV : IsNonnegativeTaylor f)
    (hle : (1 - α * lam) * (eulerIntegral4F3 (a : ℂ) (b : ℂ) (c : ℂ)).re -
          α * (1 - lam) *
            (((c - 3) * (c - 2) * (c - 1) / ((a - 1) * ((b - 3) * (b - 2) * (b - 1)))) *
              ((eulerIntegral4F3 ((a : ℂ) - 1) ((b : ℂ) - 3) ((c : ℂ) - 3)).re - 1)) ≤
        (α - 1) * ((1 - (A - B) * ‖τ‖) / ((A - B) * ‖τ‖))) :
    IsLambdaUpperStarlikePos lam α (convOpFourThree a b c f) :=
  isLambdaUpperStarlikePos_iff.mpr
    ⟨convOpFourThree_isLambdaUpperStarlike
        (by simpa [Complex.norm_real, Real.norm_of_nonneg ha] using ha1)
        (by simpa [Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ b)] using hb3)
        (by simpa [Complex.norm_real, Real.norm_of_nonneg ha,
          Real.norm_of_nonneg (by linarith : 0 ≤ b)] using hcab)
        hlam0 hlam1 hα1 hcond hf
        (by simpa [Complex.norm_real, Real.norm_of_nonneg ha,
          Real.norm_of_nonneg (by linarith : 0 ≤ b)] using hle),
      isNonnegativeTaylor_convOpFourThree ha (by linarith) (by linarith) hfV⟩

/-- **Corollary to Theorem 4 (`λ = 0`)**: repaired sufficient integral condition for
`convOpFourThree a b c f` to map `f ∈ IsDixitPalClass τ A B` into
`IsUpperStarlikeOfOrder α` (`1 < α ≤ 4 / 3`). -/
theorem convOpFourThree_isUpperStarlikeOfOrder {a b : ℂ} {c α : ℝ} {τ : ℂ} {A B : ℝ}
    {f : ℂ → ℂ} (ha1 : ‖a‖ ≠ 1) (hb3 : 3 < ‖b‖) (hcab : ‖a‖ + ‖b‖ + 1 < c)
    (hα1 : 1 < α) (hα43 : α ≤ 4 / 3) (hf : IsDixitPalClass τ A B f)
    (hle : (eulerIntegral4F3 (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ)).re -
          α * (((c - 3) * (c - 2) * (c - 1) /
                ((‖a‖ - 1) * ((‖b‖ - 3) * (‖b‖ - 2) * (‖b‖ - 1)))) *
              ((eulerIntegral4F3 ((‖a‖ : ℂ) - 1) ((‖b‖ : ℂ) - 3) ((c : ℂ) - 3)).re - 1)) ≤
        (α - 1) * ((1 - (A - B) * ‖τ‖) / ((A - B) * ‖τ‖))) :
    IsUpperStarlikeOfOrder α (convOpFourThree a b c f) :=
  isLambdaUpperStarlike_zero_iff.mp (convOpFourThree_isLambdaUpperStarlike ha1 hb3 hcab le_rfl
    zero_lt_one hα1 (by linarith) hf (by simpa using hle))

/-- **Corollary to Theorem 4 (`λ = 0`, positive coefficients)**: repaired sufficient integral
condition for `convOpFourThree a b c f` to map `f ∈ IsDixitPalClass τ A B ∩ IsNonnegativeTaylor`
into `IsLambdaUpperStarlikePos 0 α` (`1 < α ≤ 4 / 3`). -/
theorem convOpFourThree_isUpperStarlikeOfOrder_pos {a b c α : ℝ} {τ : ℂ} {A B : ℝ}
    {f : ℂ → ℂ} (ha : 0 ≤ a) (ha1 : a ≠ 1) (hb3 : 3 < b) (hcab : a + b + 1 < c)
    (hα1 : 1 < α) (hα43 : α ≤ 4 / 3) (hf : IsDixitPalClass τ A B f) (hfV : IsNonnegativeTaylor f)
    (hle : (eulerIntegral4F3 (a : ℂ) (b : ℂ) (c : ℂ)).re -
          α * (((c - 3) * (c - 2) * (c - 1) / ((a - 1) * ((b - 3) * (b - 2) * (b - 1)))) *
              ((eulerIntegral4F3 ((a : ℂ) - 1) ((b : ℂ) - 3) ((c : ℂ) - 3)).re - 1)) ≤
        (α - 1) * ((1 - (A - B) * ‖τ‖) / ((A - B) * ‖τ‖))) :
    IsLambdaUpperStarlikePos 0 α (convOpFourThree a b c f) :=
  convOpFourThree_isLambdaUpperStarlikePos ha ha1 hb3 hcab le_rfl zero_lt_one hα1 (by linarith)
    hf hfV (by simpa using hle)

end ConvolutionInclusions

/-! ### 4. Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

private lemma one_le_eulerIntegral4F3_re {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hcb : 0 < c - b) (hcab : 0 < c - a - b) :
    1 ≤ (eulerIntegral4F3 (a : ℂ) (b : ℂ) (c : ℂ)).re := by
  have hre := one_le_seriesFourThree_one_re ha hb.le (by linarith) hcab
  rwa [seriesFourThree_one_eq_eulerIntegral4F3 (by simpa using hb)
    (by simpa [Complex.sub_re] using hcb) (by simpa [Complex.sub_re] using hcab)] at hre

private lemma eulerIntegral4F3_re_2_4_20_le :
    (eulerIntegral4F3 (2 : ℂ) (4 : ℂ) (20 : ℂ)).re ≤ 57 / 35 := by
  have hle := eulerIntegral4F3_re_le_gamma (a := 2) (b := 4) (c := 20)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at hle; exact hle

private lemma eulerIntegral4F3_re_3_7_23_le :
    (eulerIntegral4F3 (3 : ℂ) (7 : ℂ) (23 : ℂ)).re ≤ 44 / 13 := by
  have hle := eulerIntegral4F3_re_le_gamma (a := 3) (b := 7) (c := 23)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at hle; exact hle

private lemma eulerIntegral4F3_re_4_10_26_le :
    (eulerIntegral4F3 (4 : ℂ) (10 : ℂ) (26 : ℂ)).re ≤ 2530 / 273 := by
  have hle := eulerIntegral4F3_re_le_gamma (a := 4) (b := 10) (c := 26)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at hle; exact hle

private lemma quad_witness_dixitPal_and_nonnegTaylor :
    let f : ℂ → ℂ := fun z ↦ z + (1 / 40 : ℂ) * z ^ 2
    IsDixitPalClass (1 / 10 : ℂ) (1 / 2) (-1 / 2) f ∧ IsNonnegativeTaylor f := by
  intro f
  have hdiff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    differentiableOn_id.add
      ((differentiableOn_const (1 / 40 : ℂ)).mul (differentiableOn_id.pow 2))
  have hd : ∀ z : ℂ, HasDerivAt f (1 + (1 / 20 : ℂ) * z) z := fun z ↦
    ((hasDerivAt_id' z).fun_add ((hasDerivAt_pow 2 z).const_mul (1 / 40 : ℂ))).congr_deriv
      (by ring)
  have hf_norm : IsNormalizedAnalytic f :=
    isNormalizedAnalytic_iff.mpr ⟨hdiff, by simp [f], by simpa using (hd 0).deriv⟩
  let c : ℕ → ℂ := fun n ↦ if n = 1 then 1 else if n = 2 then (1 / 40 : ℂ) else 0
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * z ^ n) (f z) := fun z _ ↦ by
    have hs : HasSum (fun n : ℕ ↦ c n * z ^ n) (∑ n ∈ Finset.range 3, c n * z ^ n) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (Finset.mem_range.not.mp hn))
        simp [c, show 3 + k ≠ 1 by omega, show 3 + k ≠ 2 by omega]
    simpa [Finset.sum_range_succ, c, f] using hs
  refine ⟨isDixitPalClass_iff.mpr
      ⟨hf_norm, by norm_num, by norm_num, by norm_num, by norm_num, fun z hz ↦ ?_⟩,
    isNonnegativeTaylor_iff.mpr ⟨hf_norm, fun n hn ↦ ?_⟩⟩
  · have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [(hd z).deriv, show (1 + (1 / 20 : ℂ) * z) - 1 = (1 / 20 : ℂ) * z by ring,
      show (((1 / 2 : ℝ) - (-1 / 2 : ℝ) : ℝ) : ℂ) * (1 / 10 : ℂ) -
          ((-1 / 2 : ℝ) : ℂ) * ((1 / 20 : ℂ) * z) = (1 / 10 : ℂ) + (1 / 40 : ℂ) * z by
        push_cast; ring]
    have htri := norm_sub_le ((1 / 10 : ℂ) + (1 / 40 : ℂ) * z) ((1 / 40 : ℂ) * z)
    rw [add_sub_cancel_right, show ‖(1 / 10 : ℂ)‖ = 1 / 10 by norm_num, norm_mul,
      show ‖(1 / 40 : ℂ)‖ = 1 / 40 by norm_num] at htri
    rw [norm_mul, show ‖(1 / 20 : ℂ)‖ = 1 / 20 by norm_num]
    linarith
  · rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum n]
    rcases eq_or_lt_of_le hn with rfl | hgt
    · simp [c]
    · simp [c, show n ≠ 1 by omega, show n ≠ 2 by omega]

/-- Joint non-vacuity witness for `zSeriesFourThree_isLambdaUpperStarlikePos_iff` (`a = 2, b = 4,
c = 20, lam = 1 / 5, α = 4 / 3`), establishing `IsLambdaUpperStarlikePos (1 / 5) (4 / 3)` for a
non-degenerate `₄F₃` function. -/
theorem witness_zSeriesFourThree_isLambdaUpperStarlikePos :
    IsLambdaUpperStarlikePos (1 / 5) (4 / 3) (zSeriesFourThree 2 4 20) := by
  refine (zSeriesFourThree_isLambdaUpperStarlikePos_iff (a := 2) (b := 4) (c := 20) (lam := 1 / 5)
    (α := 4 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).mpr ?_
  have h1 := eulerIntegral4F3_re_3_7_23_le
  have h0 := one_le_eulerIntegral4F3_re (a := 2) (b := 4) (c := 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h1 h0 ⊢
  linarith

/-- Joint non-vacuity witness for `zSeriesFourThree_isLambdaUpperConvexPos_iff` (`a = 2, b = 4,
c = 20, lam = 1 / 5, α = 4 / 3`), yielding both `IsLambdaUpperConvexPos` and `IsSchlicht`. -/
theorem witness_zSeriesFourThree_isLambdaUpperConvexPos_isSchlicht :
    IsLambdaUpperConvexPos (1 / 5) (4 / 3) (zSeriesFourThree 2 4 20) ∧
      IsSchlicht (zSeriesFourThree 2 4 20) := by
  have hconv : IsLambdaUpperConvexPos (1 / 5) (4 / 3) (zSeriesFourThree 2 4 20) := by
    refine (zSeriesFourThree_isLambdaUpperConvexPos_iff (a := 2) (b := 4) (c := 20) (lam := 1 / 5)
      (α := 4 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).mpr ?_
    have h2 := eulerIntegral4F3_re_4_10_26_le
    have h1 := eulerIntegral4F3_re_3_7_23_le
    have h0 := one_le_eulerIntegral4F3_re (a := 2) (b := 4) (c := 20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [ascPochhammer_succ_eval] at h2 h1 h0 ⊢
    linarith
  exact ⟨hconv, hconv.isSchlicht (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Joint non-vacuity witness for `convOpFourThree_isLambdaUpperConvexPos` (`a = 2, b = 4, c = 20,
lam = 1 / 5, α = 4 / 3`, `f z = z + (1 / 40) * z ^ 2`), yielding both `IsLambdaUpperConvexPos`
and `IsSchlicht`. -/
theorem witness_convOpFourThree_isLambdaUpperConvexPos_isSchlicht :
    let f : ℂ → ℂ := fun z ↦ z + (1 / 40 : ℂ) * z ^ 2
    IsLambdaUpperConvexPos (1 / 5) (4 / 3) (convOpFourThree 2 4 20 f) ∧
      IsSchlicht (convOpFourThree 2 4 20 f) := by
  intro f
  obtain ⟨hfDP, hfV⟩ := quad_witness_dixitPal_and_nonnegTaylor
  have hconv : IsLambdaUpperConvexPos (1 / 5) (4 / 3) (convOpFourThree 2 4 20 f) := by
    refine convOpFourThree_isLambdaUpperConvexPos (a := 2) (b := 4) (c := 20) (lam := 1 / 5)
      (α := 4 / 3) (τ := (1 / 10 : ℂ)) (A := 1 / 2) (B := -1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hfDP hfV ?_
    have h1 := eulerIntegral4F3_re_3_7_23_le
    have h0 := one_le_eulerIntegral4F3_re (a := 2) (b := 4) (c := 20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [show ‖(1 / 10 : ℂ)‖ = 1 / 10 by norm_num]
    norm_num at h1 h0 ⊢
    linarith
  exact ⟨hconv, hconv.isSchlicht (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Joint non-vacuity witness for `convOpFourThree_isLambdaUpperStarlikePos` (`a = 2, b = 4,
c = 20, lam = 1 / 5, α = 4 / 3`, `f z = z + (1 / 40) * z ^ 2`). -/
theorem witness_convOpFourThree_isLambdaUpperStarlikePos :
    let f : ℂ → ℂ := fun z ↦ z + (1 / 40 : ℂ) * z ^ 2
    IsLambdaUpperStarlikePos (1 / 5) (4 / 3) (convOpFourThree 2 4 20 f) := by
  intro f
  obtain ⟨hfDP, hfV⟩ := quad_witness_dixitPal_and_nonnegTaylor
  refine convOpFourThree_isLambdaUpperStarlikePos (a := 2) (b := 4) (c := 20) (lam := 1 / 5)
    (α := 4 / 3) (τ := (1 / 10 : ℂ)) (A := 1 / 2) (B := -1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hfDP hfV ?_
  have h0 := eulerIntegral4F3_re_2_4_20_le
  have hm1 := one_le_eulerIntegral4F3_re (a := 1) (b := 1) (c := 17)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show ‖(1 / 10 : ℂ)‖ = 1 / 10 by norm_num]
  norm_num at h0 hm1 ⊢
  linarith

end NonVacuity

end Papers.arxiv_2308_04165

end
