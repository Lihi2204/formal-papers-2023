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

public import Papers.arxiv_2308_04165.Section3Moments

/-!
# Section 3 Inclusion Theorems for `arxiv-2308.04165`

Repaired Section 3 inclusion theorems (`chp5thm1eqn1`–`chp5thm4eqn0`) and `λ = 0` corollaries for
`zSeriesFiveFour` and `convOpFiveFour`, with non-degenerate intended-domain witnesses.

## Main declarations

* `zSeriesFiveFour_isLambdaUpperStarlike`, `zSeriesFiveFour_isLambdaUpperStarlikePos_iff`,
  `zSeriesFiveFour_isUpperStarlikeOfOrder`, `zSeriesFiveFour_isUpperStarlikeOfOrder_pos_iff`.
* `zSeriesFiveFour_isLambdaUpperConvex`, `zSeriesFiveFour_isLambdaUpperConvexPos_iff`,
  `zSeriesFiveFour_isUpperConvexOfOrder`, `zSeriesFiveFour_isUpperConvexOfOrder_pos_iff`.
* `convOpFiveFour_isLambdaUpperConvex`, `convOpFiveFour_isLambdaUpperConvexPos`,
  `convOpFiveFour_isUpperConvexOfOrder`, `convOpFiveFour_isUpperConvexOfOrder_pos`.
* `convOpFiveFour_isLambdaUpperStarlike`, `convOpFiveFour_isLambdaUpperStarlikePos`,
  `convOpFiveFour_isUpperStarlikeOfOrder`, `convOpFiveFour_isUpperStarlikeOfOrder_pos`.
* Conditional-strip (`-1 < Re(c - 2a - b - 2k)`) variants `*_lim` for `chp5thm1eqn1`–`chp5thm4eqn0`.
* `zSeriesFiveFour_witness_starlike_convex_schlicht`,
  `convOpFiveFour_witness_convex_starlike_schlicht`,
  `zSeriesFiveFour_conditional_strip_witness`.

## Source correspondence & formalization notes

`main.tex` (`arXiv:2308.04165v1`), Section 3.2 (`L908-L1139`).
See `Papers/arxiv-2308_04165/README.md#formalization-notes` for compiled statement repairs
(`(2α - 1)(1 + λ) ≤ 2`, complex `|a|, |b|` normalization, convergence bounds including the
conditional-strip `Filter.limUnder` extensions on `-1 < Re(c - 2a - b - 2k)`, Coffey–Johnston
prefactor in `chp5thm3eqn0`, and `|a| ≠ 1`, `|b| > 4`, boundary term in `chp5thm4eqn0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2308_04165

open Complex Filter Finset Metric
open scoped Nat

/-! ### 1. Private Weight, Moment, and Coefficient Helpers -/

private def coeff54Real (a b c : ℝ) (n : ℕ) : ℝ :=
  Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
    ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] (1 : ℝ) n

private lemma coeff54Real_zero (a b c : ℝ) : coeff54Real a b c 0 = 1 :=
  Hypergeometric.generalizedCoeff_zero _ _ _

private lemma coeff54Real_eq_pochhammer (a b c : ℝ) (n : ℕ) :
    coeff54Real a b c n =
      ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ (4 * n)).eval b) /
        ((n ! : ℝ) * (ascPochhammer ℝ (4 * n)).eval c) := by
  simp [coeff54Real, Hypergeometric.generalizedCoeff_five_four_mul_four]

private lemma coeff54Real_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (n : ℕ) :
    0 ≤ coeff54Real a b c n := by
  rw [coeff54Real_eq_pochhammer]
  exact div_nonneg (mul_nonneg (Complex.ascPochhammer_eval_nonneg_of_nonneg n ha)
      (Complex.ascPochhammer_eval_nonneg_of_nonneg (4 * n) hb))
    (mul_nonneg (Nat.cast_nonneg _) (Complex.ascPochhammer_eval_pos_of_pos (4 * n) hc).le)

private lemma norm_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) : ‖(x : ℂ)‖ = x := by
  rw [Complex.norm_real, Real.norm_of_nonneg hx]

private lemma weight_linear_pos {lam α : ℝ} (hlam1 : lam < 1) (hα1 : 1 < α)
    (hcond : (2 * α - 1) * (1 + lam) ≤ 2) (n : ℕ) :
    0 < (n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α := by
  have h1 : 0 ≤ 1 - (2 * α - 1) * lam := by
    have : 1 - (2 * α - 1) * lam = (2 - (2 * α - 1) * (1 + lam)) + 2 * (α - 1) := by ring
    linarith
  have h2 : 0 ≤ (n + 2 : ℝ) - (2 * α - 1) * (1 + (n + 1 : ℝ) * lam) := by
    rw [show (n + 2 : ℝ) - (2 * α - 1) * (1 + (n + 1 : ℝ) * lam) =
      (2 - (2 * α - 1) * (1 + lam)) + (n : ℝ) * (1 - (2 * α - 1) * lam) by ring]
    exact add_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg n) h1)
  have h3 : 0 < ((n : ℝ) + 1) * (1 - lam) := mul_pos (by positivity) (sub_pos.mpr hlam1)
  linarith

private lemma seriesFiveFour_one_re_eq_coffeyJohnston_of_nonneg (a b c : ℝ) (hb : 0 < b)
    (hcb : 0 < c - b) (hcab : 0 < c - a - b) (hc2ab : 0 < c - 2 * a - b) :
    (∑' n : ℕ, coeff54Real a b c n) =
      (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
        ∑' n : ℕ, (coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re := by
  have hsum : Summable (fun n : ℕ ↦ (coeff54Real a b c n : ℂ)) :=
    Complex.ofRealCLM.summable
      (Complex.summable_generalizedCoeff_five_four_one_real (by linarith) hcab)
  have heq : (∑' n : ℕ, (coeff54Real a b c n : ℂ)) =
      coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ) *
        ∑' n : ℕ, coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n := by
    simp_rw [coeff54Real, ofReal_generalizedCoeff_five_four,
      ← seriesFiveFour_one_eq_tsum_generalizedCoeff]
    exact seriesFiveFour_one_eq_coffeyJohnston (by simpa using hb) (by simpa [sub_re] using hcb)
      (by simpa [sub_re] using hcab) (by simp only [sub_re, mul_re, re_ofNat, im_ofNat,
        ofReal_re, ofReal_im, mul_zero, sub_zero]; exact hc2ab)
  rw [real_tsum_of_complex hsum heq, mul_re, coffeyJohnstonPrefactor_im_eq_zero, zero_mul,
    sub_zero, coffeyJohnston_tsum_re_eq hb hcab hc2ab]

private lemma summable_and_tsum_le_of_nonneg_of_le {u v : ℕ → ℝ} (C : ℝ)
    (hu : ∀ n : ℕ, 0 ≤ u n) (huv : ∀ n : ℕ, u n ≤ v n) (hv : Summable v)
    (hvC : ∑' n : ℕ, v n ≤ C) : Summable u ∧ ∑' n : ℕ, u n ≤ C :=
  have hsu : Summable u := Summable.of_nonneg_of_le hu huv hv
  ⟨hsu, (hsu.tsum_le_tsum huv hv).trans hvC⟩

private lemma summable_and_tsum_weighted_sub (c1 c2 : ℝ) (g1 g2 w : ℕ → ℝ)
    {v1 v2 : ℝ} (u0 : ℝ) (hg1 : Summable g1) (hg2 : Summable g2)
    (hv1 : (∑' m : ℕ, g1 m) = v1) (hv2 : (∑' m : ℕ, g2 m) = v2)
    (hu0 : c1 * g1 0 - c2 * g2 0 = u0)
    (hw : ∀ n : ℕ, c1 * g1 (n + 1) - c2 * g2 (n + 1) = w n) :
    Summable w ∧ (∑' n : ℕ, w n) = c1 * v1 - c2 * v2 - u0 := by
  have hsub := (hg1.mul_left c1).sub (hg2.mul_left c2)
  refine ⟨((summable_nat_add_iff 1).mpr hsub).congr hw, ?_⟩
  have h0 := hsub.tsum_eq_zero_add
  rw [(hg1.mul_left c1).tsum_sub (hg2.mul_left c2), tsum_mul_left, tsum_mul_left, hv1, hv2] at h0
  rw [← tsum_congr hw]; linarith

private lemma coeff54_starlike_tsum (a b c lam α : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (hc2ab : 2 * a + b + 2 < c) :
    Summable (fun n : ℕ ↦
        ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * coeff54Real a b c (n + 1)) ∧
      (∑' n : ℕ, ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * coeff54Real a b c (n + 1)) =
        (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
          ((1 - α * lam) * (a / (c - a - b - 1)) *
            (∑' n : ℕ, (coffeyJohnstonTerm ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n).re) -
            (α - 1) * (∑' n : ℕ, (coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re)) +
          (α - 1) := by
  have hc : 0 < c := by linarith
  obtain ⟨hs, hts⟩ := summable_and_tsum_weighted_sub (1 - α * lam) (α * (1 - lam))
    (fun m : ℕ ↦ ((m : ℝ) + 1) * coeff54Real a b c m) (coeff54Real a b c)
    (fun n : ℕ ↦ ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * coeff54Real a b c (n + 1))
    (-(α - 1)) (summable_succ_mul_coeff_five_four_real hc (by linarith))
    (Complex.summable_generalizedCoeff_five_four_one_real hc (by linarith))
    (tsum_succ_mul_coeff_five_four_real hb (by linarith) (by linarith) (by linarith))
    (seriesFiveFour_one_re_eq_coffeyJohnston_of_nonneg a b c hb (by linarith) (by linarith)
      (by linarith))
    (by simp [coeff54Real_zero]; ring) (fun n ↦ by push_cast; ring)
  exact ⟨hs, by rw [hts]; ring⟩

private lemma coeff54_convex_tsum (a b c lam α : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (hc2ab : 2 * a + b + 4 < c) :
    Summable (fun n : ℕ ↦
        (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * coeff54Real a b c (n + 1)) ∧
      (∑' n : ℕ, (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
          coeff54Real a b c (n + 1)) =
        (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
          ((1 - α * lam) * (a * (a + 1) / ((c - a - b - 2) * (c - a - b - 1))) *
            (∑' n : ℕ, (coffeyJohnstonTerm ((a : ℂ) + 2) ((b : ℂ) + 8) ((c : ℂ) + 8) n).re) +
            (3 - 2 * α * lam - α) * (a / (c - a - b - 1)) *
              (∑' n : ℕ, (coffeyJohnstonTerm ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n).re) -
            (α - 1) * (∑' n : ℕ, (coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re)) +
          (α - 1) := by
  have hc : 0 < c := by linarith
  obtain ⟨hs, hts⟩ := summable_and_tsum_weighted_sub (1 - α * lam) (α * (1 - lam))
    (fun m : ℕ ↦ ((m : ℝ) + 1) ^ 2 * coeff54Real a b c m)
    (fun m : ℕ ↦ ((m : ℝ) + 1) * coeff54Real a b c m)
    (fun n : ℕ ↦
      (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * coeff54Real a b c (n + 1))
    (-(α - 1)) (summable_succ_sq_mul_coeff_five_four_real hc (by linarith))
    (summable_succ_mul_coeff_five_four_real hc (by linarith))
    (tsum_succ_sq_mul_coeff_five_four_real hb (by linarith) (by linarith) (by linarith))
    (tsum_succ_mul_coeff_five_four_real hb (by linarith) (by linarith) (by linarith))
    (by simp [coeff54Real_zero]; ring) (fun n ↦ by push_cast; ring)
  exact ⟨hs, by rw [hts]; ring⟩

private lemma coeff54_div_succ_starlike_tsum (a b c lam α : ℝ) (ha : 0 ≤ a) (ha1 : a ≠ 1)
    (hb4 : 4 < b) (hc2ab : 2 * a + b < c) :
    Summable (fun n : ℕ ↦ ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
        (coeff54Real a b c (n + 1) / (n + 2 : ℝ))) ∧
      (∑' n : ℕ, ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
          (coeff54Real a b c (n + 1) / (n + 2 : ℝ))) =
        (1 - α * lam) * ((coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
            (∑' n : ℕ, (coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re)) -
          α * (1 - lam) *
            ((coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re * ((c - a - b) / (a - 1)) *
              (∑' n : ℕ, (coffeyJohnstonTerm ((a : ℂ) - 1) ((b : ℂ) - 4) ((c : ℂ) - 4) n).re) -
              ((c - 4) * (c - 3) * (c - 2) * (c - 1)) /
                ((a - 1) * ((b - 4) * (b - 3) * (b - 2) * (b - 1)))) +
          (α - 1) := by
  have hc : 0 < c := by linarith
  obtain ⟨hs, hts⟩ := summable_and_tsum_weighted_sub (1 - α * lam) (α * (1 - lam))
    (coeff54Real a b c) (fun m : ℕ ↦ coeff54Real a b c m / ((m : ℝ) + 1))
    (fun n : ℕ ↦
      ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * (coeff54Real a b c (n + 1) / (n + 2 : ℝ)))
    (-(α - 1)) (Complex.summable_generalizedCoeff_five_four_one_real hc (by linarith))
    (summable_coeff_five_four_div_succ_real hc (by linarith))
    (seriesFiveFour_one_re_eq_coffeyJohnston_of_nonneg a b c (by linarith) (by linarith)
      (by linarith) (by linarith))
    (tsum_coeff_five_four_div_succ_real ha1 hb4 (by linarith) (by linarith) (by linarith))
    (by simp [coeff54Real_zero]; ring)
    (fun n ↦ by
      have hn : (n : ℝ) + 2 ≠ 0 := by positivity
      rw [Nat.cast_add, Nat.cast_one, show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
      field_simp [hn]; ring)
  exact ⟨hs, by rw [hts]; ring⟩

private lemma seriesFiveFour_one_re_eq_coffeyJohnston_lim_of_nonneg (a b c : ℝ) (hb : 0 < b)
    (hcb : 0 < c - b) (hcab : 0 < c - a - b) (hc2ab : -1 < c - 2 * a - b) :
    (∑' n : ℕ, coeff54Real a b c n) =
      (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
        Filter.limUnder atTop
          (fun N : ℕ ↦
            ∑ n ∈ Finset.range N, (coffeyJohnstonTermCut (a : ℂ) (b : ℂ) (c : ℂ) n).re) := by
  have hsum : Summable (fun n : ℕ ↦ (coeff54Real a b c n : ℂ)) :=
    Complex.ofRealCLM.summable
      (Complex.summable_generalizedCoeff_five_four_one_real (by linarith) hcab)
  have heq : (∑' n : ℕ, (coeff54Real a b c n : ℂ)) =
      seriesFiveFour (a : ℂ) (b : ℂ) (c : ℂ) 1 := by
    simp_rw [coeff54Real, ofReal_generalizedCoeff_five_four,
      ← seriesFiveFour_one_eq_tsum_generalizedCoeff]
  rw [real_tsum_of_complex hsum heq]
  exact seriesFiveFour_one_eq_coffeyJohnston_lim_real hb hcb hcab hc2ab

private lemma coeff54_starlike_lim (a b c lam α : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (hc2ab : 2 * a + b + 1 < c) :
    Summable (fun n : ℕ ↦
        ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * coeff54Real a b c (n + 1)) ∧
      (∑' n : ℕ, ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * coeff54Real a b c (n + 1)) =
        (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
          ((1 - α * lam) * (a / (c - a - b - 1)) *
            Filter.limUnder atTop
              (fun N : ℕ ↦
                ∑ n ∈ Finset.range N,
                  (coffeyJohnstonTermCut ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n).re) -
            (α - 1) *
              Filter.limUnder atTop
                (fun N : ℕ ↦
                  ∑ n ∈ Finset.range N,
                    (coffeyJohnstonTermCut (a : ℂ) (b : ℂ) (c : ℂ) n).re)) +
          (α - 1) := by
  have hc : 0 < c := by linarith
  obtain ⟨hs, hts⟩ := summable_and_tsum_weighted_sub (1 - α * lam) (α * (1 - lam))
    (fun m : ℕ ↦ ((m : ℝ) + 1) * coeff54Real a b c m) (coeff54Real a b c)
    (fun n : ℕ ↦ ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * coeff54Real a b c (n + 1))
    (-(α - 1)) (summable_succ_mul_coeff_five_four_real hc (by linarith))
    (Complex.summable_generalizedCoeff_five_four_one_real hc (by linarith))
    (tsum_succ_mul_coeff_five_four_real_lim hb (by linarith) (by linarith) (by linarith))
    (seriesFiveFour_one_re_eq_coffeyJohnston_lim_of_nonneg a b c hb (by linarith) (by linarith)
      (by linarith))
    (by simp [coeff54Real_zero]; ring) (fun n ↦ by push_cast; ring)
  exact ⟨hs, by rw [hts]; ring⟩

private lemma coeff54_convex_lim (a b c lam α : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (hc2ab : 2 * a + b + 3 < c) :
    Summable (fun n : ℕ ↦
        (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * coeff54Real a b c (n + 1)) ∧
      (∑' n : ℕ, (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
          coeff54Real a b c (n + 1)) =
        (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
          ((1 - α * lam) * (a * (a + 1) / ((c - a - b - 2) * (c - a - b - 1))) *
            Filter.limUnder atTop
              (fun N : ℕ ↦
                ∑ n ∈ Finset.range N,
                  (coffeyJohnstonTermCut ((a : ℂ) + 2) ((b : ℂ) + 8) ((c : ℂ) + 8) n).re) +
            (3 - 2 * α * lam - α) * (a / (c - a - b - 1)) *
              Filter.limUnder atTop
                (fun N : ℕ ↦
                  ∑ n ∈ Finset.range N,
                    (coffeyJohnstonTermCut ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n).re) -
            (α - 1) *
              Filter.limUnder atTop
                (fun N : ℕ ↦
                  ∑ n ∈ Finset.range N,
                    (coffeyJohnstonTermCut (a : ℂ) (b : ℂ) (c : ℂ) n).re)) +
          (α - 1) := by
  have hc : 0 < c := by linarith
  obtain ⟨hs, hts⟩ := summable_and_tsum_weighted_sub (1 - α * lam) (α * (1 - lam))
    (fun m : ℕ ↦ ((m : ℝ) + 1) ^ 2 * coeff54Real a b c m)
    (fun m : ℕ ↦ ((m : ℝ) + 1) * coeff54Real a b c m)
    (fun n : ℕ ↦
      (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * coeff54Real a b c (n + 1))
    (-(α - 1)) (summable_succ_sq_mul_coeff_five_four_real hc (by linarith))
    (summable_succ_mul_coeff_five_four_real hc (by linarith))
    (tsum_succ_sq_mul_coeff_five_four_real_lim hb (by linarith) (by linarith) (by linarith))
    (tsum_succ_mul_coeff_five_four_real_lim hb (by linarith) (by linarith) (by linarith))
    (by simp [coeff54Real_zero]; ring) (fun n ↦ by push_cast; ring)
  exact ⟨hs, by rw [hts]; ring⟩

private lemma coeff54_div_succ_starlike_lim (a b c lam α : ℝ) (ha : 0 ≤ a) (ha1 : a ≠ 1)
    (hb4 : 4 < b) (hcab : a + b < c) (hc2ab : 2 * a + b - 1 < c) :
    Summable (fun n : ℕ ↦ ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
        (coeff54Real a b c (n + 1) / (n + 2 : ℝ))) ∧
      (∑' n : ℕ, ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
          (coeff54Real a b c (n + 1) / (n + 2 : ℝ))) =
        (1 - α * lam) * ((coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
            Filter.limUnder atTop
              (fun N : ℕ ↦
                ∑ n ∈ Finset.range N, (coffeyJohnstonTermCut (a : ℂ) (b : ℂ) (c : ℂ) n).re)) -
          α * (1 - lam) *
            ((coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re * ((c - a - b) / (a - 1)) *
              Filter.limUnder atTop
                (fun N : ℕ ↦
                  ∑ n ∈ Finset.range N,
                    (coffeyJohnstonTermCut ((a : ℂ) - 1) ((b : ℂ) - 4) ((c : ℂ) - 4) n).re) -
              ((c - 4) * (c - 3) * (c - 2) * (c - 1)) /
                ((a - 1) * ((b - 4) * (b - 3) * (b - 2) * (b - 1)))) +
          (α - 1) := by
  have hc : 0 < c := by linarith
  obtain ⟨hs, hts⟩ := summable_and_tsum_weighted_sub (1 - α * lam) (α * (1 - lam))
    (coeff54Real a b c) (fun m : ℕ ↦ coeff54Real a b c m / ((m : ℝ) + 1))
    (fun n : ℕ ↦
      ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * (coeff54Real a b c (n + 1) / (n + 2 : ℝ)))
    (-(α - 1)) (Complex.summable_generalizedCoeff_five_four_one_real hc (by linarith))
    (summable_coeff_five_four_div_succ_real hc (by linarith))
    (seriesFiveFour_one_re_eq_coffeyJohnston_lim_of_nonneg a b c (by linarith) (by linarith)
      (by linarith) (by linarith))
    (tsum_coeff_five_four_div_succ_real_lim ha1 hb4 (by linarith) (by linarith) (by linarith))
    (by simp [coeff54Real_zero]; ring)
    (fun n ↦ by
      have hn : (n : ℝ) + 2 ≠ 0 := by positivity
      rw [Nat.cast_add, Nat.cast_one, show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
      field_simp [hn]; ring)
  exact ⟨hs, by rw [hts]; ring⟩

private lemma re_taylorCoeffZero_zSeriesFiveFour_of_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) (n : ℕ) :
    (taylorCoeffZero (zSeriesFiveFour a b c) (n + 2)).re = coeff54Real a b c (n + 1) := by
  have hfV := isNonnegativeTaylor_zSeriesFiveFour ha hb hc
  have hnorm := norm_taylorCoeffZero_zSeriesFiveFour_of_nonneg ha hb hc (n + 1)
  rwa [hfV.taylorCoeffZero_eq_ofReal (n + 2), Complex.norm_real,
    Real.norm_of_nonneg (hfV.taylorCoeffZero_re_nonneg (n + 2)),
    ← coeff54Real_eq_pochhammer] at hnorm

private lemma norm_taylorCoeffZero_zSeriesFiveFour_le_coeff54Real (a b : ℂ) {c : ℝ}
    (hc : 0 < c) (n : ℕ) :
    ‖taylorCoeffZero (zSeriesFiveFour a b c) (n + 2)‖ ≤ coeff54Real ‖a‖ ‖b‖ c (n + 1) := by
  rw [show n + 2 = (n + 1) + 1 by omega, coeff54Real_eq_pochhammer]
  exact norm_taylorCoeffZero_zSeriesFiveFour_le a b hc (n + 1)

private lemma norm_taylorCoeffZero_convOpFiveFour_le {a b τ : ℂ} {c A B : ℝ} {f : ℂ → ℂ}
    (hc : 0 < c) (hf : IsDixitPalClass τ A B f) (n : ℕ) :
    ‖taylorCoeffZero (convOpFiveFour a b (c : ℂ) f) (n + 2)‖ ≤
      coeff54Real ‖a‖ ‖b‖ c (n + 1) * ((A - B) * ‖τ‖ / (n + 2 : ℝ)) := by
  have hc' := add_natCast_ne_zero_of_re_pos (by simpa using hc : 0 < (c : ℂ).re)
  have hconv := taylorCoeffZero_convOpFiveFour_succ (a := a) (b := b) (c := (c : ℂ))
    hc' hf.isNormalizedAnalytic (n + 1)
  have hz := taylorCoeffZero_zSeriesFiveFour_succ a b (c : ℂ) hc' (n + 1)
  rw [show (n + 1) + 1 = n + 2 by omega] at hconv hz
  rw [hconv, ← hz, norm_mul]
  exact mul_le_mul (norm_taylorCoeffZero_zSeriesFiveFour_le_coeff54Real a b hc n)
    (by simpa [Nat.cast_add, Nat.cast_ofNat] using dixitPal_coeff_bound hf (by omega : 2 ≤ n + 2))
    (norm_nonneg _) (coeff54Real_nonneg (norm_nonneg a) (norm_nonneg b) hc (n + 1))

private lemma mul_sub_add_le_iff {p X Y d : ℝ} (hp : 0 < p) : p * (X - Y) + d ≤ d ↔ X ≤ Y :=
  ⟨fun h ↦ sub_nonpos.mp (nonpos_of_mul_nonpos_right (by linarith) hp), fun h ↦ le_of_sub_nonpos
    (by have := mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr h); linarith)⟩

private lemma zSeriesFiveFour_weighted_tsum_le {a b : ℂ} {c α X Y : ℝ} (w : ℕ → ℝ)
    (hb : b ≠ 0) (hc : 0 < c) (hcb : 0 < c - ‖b‖) (hcab : 0 < c - ‖a‖ - ‖b‖)
    (hw : ∀ n : ℕ, 0 ≤ w n)
    (hs : Summable (fun n : ℕ ↦ w n * coeff54Real ‖a‖ ‖b‖ c (n + 1)))
    (heq : (∑' n : ℕ, w n * coeff54Real ‖a‖ ‖b‖ c (n + 1)) =
      (coffeyJohnstonPrefactor (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ)).re * (X - Y) + (α - 1))
    (h : X ≤ Y) :
    Summable (fun n : ℕ ↦ w n * ‖taylorCoeffZero (zSeriesFiveFour a b c) (n + 2)‖) ∧
      (∑' n : ℕ, w n * ‖taylorCoeffZero (zSeriesFiveFour a b c) (n + 2)‖) ≤ α - 1 := by
  have hpre := coffeyJohnstonPrefactor_re_pos (a := ‖a‖) (b := ‖b‖) (c := c)
    (norm_pos_iff.mpr hb) hcb hcab
  exact summable_and_tsum_le_of_nonneg_of_le (α - 1) (fun n ↦ mul_nonneg (hw n) (norm_nonneg _))
    (fun n ↦ mul_le_mul_of_nonneg_left
      (norm_taylorCoeffZero_zSeriesFiveFour_le_coeff54Real a b hc n) (hw n))
    hs (by rw [heq]; exact (mul_sub_add_le_iff hpre).mpr h)

private lemma zSeriesFiveFour_pos_iff_of_tsum {a b c α X Y : ℝ} {w : ℕ → ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) (hc : 0 < c) (hcb : 0 < c - b) (hcab : 0 < c - a - b)
    (hs : Summable (fun n : ℕ ↦ w n * coeff54Real a b c (n + 1)))
    (heq : (∑' n : ℕ, w n * coeff54Real a b c (n + 1)) =
      (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re * (X - Y) + (α - 1)) :
    (IsNonnegativeTaylor (zSeriesFiveFour a b c) ∧
        Summable (fun n : ℕ ↦ w n * (taylorCoeffZero (zSeriesFiveFour a b c) (n + 2)).re) ∧
        ∑' n : ℕ, w n * (taylorCoeffZero (zSeriesFiveFour a b c) (n + 2)).re ≤ α - 1) ↔
      X ≤ Y := by
  have hfV := isNonnegativeTaylor_zSeriesFiveFour ha hb.le hc
  have hpre := coffeyJohnstonPrefactor_re_pos (a := a) (b := b) (c := c) hb hcb hcab
  simp only [fun n ↦ re_taylorCoeffZero_zSeriesFiveFour_of_nonneg ha hb.le hc n, heq]
  exact ⟨fun ⟨_, _, hle⟩ ↦ (mul_sub_add_le_iff hpre).mp hle,
    fun hle ↦ ⟨hfV, hs, (mul_sub_add_le_iff hpre).mpr hle⟩⟩

private lemma convOpFiveFour_weighted_tsum_le (a b : ℂ) {τ : ℂ} {c A B : ℝ} (α : ℝ) {f : ℂ → ℂ}
    (hc : 0 < c) (hf : IsDixitPalClass τ A B f) (w : ℕ → ℝ) {v : ℕ → ℝ}
    (hw : ∀ n : ℕ, 0 ≤ w n)
    (hv_eq : ∀ n : ℕ, w n * (coeff54Real ‖a‖ ‖b‖ c (n + 1) / (n + 2 : ℝ)) = v n)
    (hsv : Summable v)
    (htsv : (∑' n : ℕ, v n) ≤
      (α - 1) * ((1 - (A - B) * ‖τ‖) / ((A - B) * ‖τ‖)) + (α - 1)) :
    Summable (fun n : ℕ ↦ w n * ‖taylorCoeffZero (convOpFiveFour a b (c : ℂ) f) (n + 2)‖) ∧
      (∑' n : ℕ, w n * ‖taylorCoeffZero (convOpFiveFour a b (c : ℂ) f) (n + 2)‖) ≤ α - 1 := by
  have hM : 0 < (A - B) * ‖τ‖ :=
    mul_pos (sub_pos.mpr hf.B_lt_A) (norm_pos_iff.mpr hf.tau_ne_zero)
  refine summable_and_tsum_le_of_nonneg_of_le (α - 1)
    (fun n ↦ mul_nonneg (hw n) (norm_nonneg _)) (fun n ↦ ?_) (hsv.mul_left ((A - B) * ‖τ‖)) ?_
  · exact (mul_le_mul_of_nonneg_left (norm_taylorCoeffZero_convOpFiveFour_le hc hf n)
      (hw n)).trans_eq (by rw [← hv_eq n]; ring)
  · rw [tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left htsv hM.le).trans_eq ?_
    rw [mul_add, mul_left_comm ((A - B) * ‖τ‖) (α - 1), mul_div_cancel₀ _ hM.ne']; ring

/-! ### 2. Section 3 Inclusion Theorems (`chp5thm1eqn1`–`chp5thm4eqn0`) -/

/-- **Section 3 Theorem 1 (`chp5thm1eqn1`)**: sufficient Coffey–Johnston condition for
`zSeriesFiveFour a b c` to belong to `Complex.IsLambdaUpperStarlike lam α`. -/
theorem zSeriesFiveFour_isLambdaUpperStarlike {a b : ℂ} {c lam α : ℝ} (hb : b ≠ 0)
    (hc2ab : 2 * ‖a‖ + ‖b‖ + 2 < c) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hα1 : 1 < α)
    (hcond : (2 * α - 1) * (1 + lam) ≤ 2)
    (h : (1 - α * lam) * (‖a‖ / (c - ‖a‖ - ‖b‖ - 1)) *
        (∑' n : ℕ, (coffeyJohnstonTerm ((‖a‖ : ℂ) + 1) ((‖b‖ : ℂ) + 4) ((c : ℂ) + 4) n).re) ≤
      (α - 1) * (∑' n : ℕ, (coffeyJohnstonTerm (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ) n).re)) :
    IsLambdaUpperStarlike lam α (zSeriesFiveFour a b c) := by
  have hc : 0 < c := by linarith [norm_nonneg a, norm_nonneg b]
  obtain ⟨hs_maj, heq⟩ := coeff54_starlike_tsum ‖a‖ ‖b‖ c lam α (norm_nonneg a)
    (norm_pos_iff.mpr hb) hc2ab
  obtain ⟨hs, hts⟩ := zSeriesFiveFour_weighted_tsum_le _ hb hc (by linarith [norm_nonneg a])
    (by linarith [norm_nonneg a]) (fun n ↦ (weight_linear_pos hlam1 hα1 hcond n).le) hs_maj heq h
  exact isLambdaUpperStarlike_of_tsum_le
    (isNormalizedAnalytic_zSeriesFiveFour a b (c : ℂ)
      (add_natCast_ne_zero_of_re_pos (by simpa using hc : 0 < (c : ℂ).re)))
    hlam0 hlam1 hα1 hcond hs hts

/-- **Section 3 Theorem 1 (real iff)**: `zSeriesFiveFour a b c ∈ IsLambdaUpperStarlikePos lam α`
iff the Coffey–Johnston inequality holds (`0 ≤ a`, `0 < b`, `2 * a + b + 2 < c`). -/
theorem zSeriesFiveFour_isLambdaUpperStarlikePos_iff {a b c lam α : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hc2ab : 2 * a + b + 2 < c) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hα1 : 1 < α)
    (hcond : (2 * α - 1) * (1 + lam) ≤ 2) :
    IsLambdaUpperStarlikePos lam α (zSeriesFiveFour a b c) ↔
      (1 - α * lam) * (a / (c - a - b - 1)) *
          (∑' n : ℕ, (coffeyJohnstonTerm ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n).re) ≤
        (α - 1) * (∑' n : ℕ, (coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re) := by
  obtain ⟨hs, heq⟩ := coeff54_starlike_tsum a b c lam α ha hb hc2ab
  rw [murugu_starlikePos_iff hlam0 hlam1 hα1 hcond]
  exact zSeriesFiveFour_pos_iff_of_tsum ha hb (by linarith) (by linarith) (by linarith) hs heq

/-- **Section 3 Corollary 1 (`λ = 0`)**: sufficient Coffey–Johnston condition for
`zSeriesFiveFour a b c` to belong to `Complex.IsUpperStarlikeOfOrder α`. -/
theorem zSeriesFiveFour_isUpperStarlikeOfOrder {a b : ℂ} {c α : ℝ} (hb : b ≠ 0)
    (hc2ab : 2 * ‖a‖ + ‖b‖ + 2 < c) (hα1 : 1 < α) (hα43 : α ≤ 4 / 3)
    (h : (‖a‖ / (c - ‖a‖ - ‖b‖ - 1)) *
        (∑' n : ℕ, (coffeyJohnstonTerm ((‖a‖ : ℂ) + 1) ((‖b‖ : ℂ) + 4) ((c : ℂ) + 4) n).re) ≤
      (α - 1) * (∑' n : ℕ, (coffeyJohnstonTerm (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ) n).re)) :
    IsUpperStarlikeOfOrder α (zSeriesFiveFour a b c) :=
  isLambdaUpperStarlike_zero_iff.mp
    (zSeriesFiveFour_isLambdaUpperStarlike hb hc2ab le_rfl zero_lt_one hα1 (by linarith)
      (by simpa using h))

/-- **Section 3 Corollary 1 (`λ = 0`, real iff)**: characterization of
`IsUpperStarlikeOfOrder α` with `IsNonnegativeTaylor` (`0 ≤ a, 0 < b, 2 * a + b + 2 < c`). -/
theorem zSeriesFiveFour_isUpperStarlikeOfOrder_pos_iff {a b c α : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hc2ab : 2 * a + b + 2 < c) (hα1 : 1 < α) (hα43 : α ≤ 4 / 3) :
    (IsUpperStarlikeOfOrder α (zSeriesFiveFour a b c) ∧
        IsNonnegativeTaylor (zSeriesFiveFour a b c)) ↔
      (a / (c - a - b - 1)) *
          (∑' n : ℕ, (coffeyJohnstonTerm ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n).re) ≤
        (α - 1) * (∑' n : ℕ, (coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re) := by
  have hiff := zSeriesFiveFour_isLambdaUpperStarlikePos_iff ha hb hc2ab le_rfl zero_lt_one hα1
    (by linarith : (2 * α - 1) * (1 + 0) ≤ 2)
  rw [isLambdaUpperStarlikePos_iff, isLambdaUpperStarlike_zero_iff] at hiff
  simpa using hiff

/-- **Section 3 Theorem 2 (`chp5thm2eqn1`)**: sufficient Coffey–Johnston condition for
`zSeriesFiveFour a b c` to belong to `Complex.IsLambdaUpperConvex lam α`. -/
theorem zSeriesFiveFour_isLambdaUpperConvex {a b : ℂ} {c lam α : ℝ} (hb : b ≠ 0)
    (hc2ab : 2 * ‖a‖ + ‖b‖ + 4 < c) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hα1 : 1 < α)
    (hcond : (2 * α - 1) * (1 + lam) ≤ 2)
    (h : (1 - α * lam) * (‖a‖ * (‖a‖ + 1) / ((c - ‖a‖ - ‖b‖ - 2) * (c - ‖a‖ - ‖b‖ - 1))) *
        (∑' n : ℕ, (coffeyJohnstonTerm ((‖a‖ : ℂ) + 2) ((‖b‖ : ℂ) + 8) ((c : ℂ) + 8) n).re) +
        (3 - 2 * α * lam - α) * (‖a‖ / (c - ‖a‖ - ‖b‖ - 1)) *
          (∑' n : ℕ, (coffeyJohnstonTerm ((‖a‖ : ℂ) + 1) ((‖b‖ : ℂ) + 4) ((c : ℂ) + 4) n).re) ≤
      (α - 1) * (∑' n : ℕ, (coffeyJohnstonTerm (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ) n).re)) :
    IsLambdaUpperConvex lam α (zSeriesFiveFour a b c) := by
  have hc : 0 < c := by linarith [norm_nonneg a, norm_nonneg b]
  obtain ⟨hs_maj, heq⟩ := coeff54_convex_tsum ‖a‖ ‖b‖ c lam α (norm_nonneg a)
    (norm_pos_iff.mpr hb) hc2ab
  obtain ⟨hs, hts⟩ := zSeriesFiveFour_weighted_tsum_le _ hb hc (by linarith [norm_nonneg a])
    (by linarith [norm_nonneg a])
    (fun n ↦ mul_nonneg (by positivity) (weight_linear_pos hlam1 hα1 hcond n).le) hs_maj heq h
  exact isLambdaUpperConvex_of_tsum_le
    (isNormalizedAnalytic_zSeriesFiveFour a b (c : ℂ)
      (add_natCast_ne_zero_of_re_pos (by simpa using hc : 0 < (c : ℂ).re)))
    hlam0 hlam1 hα1 hcond hs hts

/-- **Section 3 Theorem 2 (real iff)**: `zSeriesFiveFour a b c ∈ IsLambdaUpperConvexPos lam α`
iff the Coffey–Johnston inequality holds (`0 ≤ a`, `0 < b`, `2 * a + b + 4 < c`). -/
theorem zSeriesFiveFour_isLambdaUpperConvexPos_iff {a b c lam α : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hc2ab : 2 * a + b + 4 < c) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hα1 : 1 < α)
    (hcond : (2 * α - 1) * (1 + lam) ≤ 2) :
    IsLambdaUpperConvexPos lam α (zSeriesFiveFour a b c) ↔
      (1 - α * lam) * (a * (a + 1) / ((c - a - b - 2) * (c - a - b - 1))) *
          (∑' n : ℕ, (coffeyJohnstonTerm ((a : ℂ) + 2) ((b : ℂ) + 8) ((c : ℂ) + 8) n).re) +
        (3 - 2 * α * lam - α) * (a / (c - a - b - 1)) *
          (∑' n : ℕ, (coffeyJohnstonTerm ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n).re) ≤
        (α - 1) * (∑' n : ℕ, (coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re) := by
  obtain ⟨hs, heq⟩ := coeff54_convex_tsum a b c lam α ha hb hc2ab
  rw [murugu_convexPos_iff hlam0 hlam1 hα1 hcond]
  exact zSeriesFiveFour_pos_iff_of_tsum ha hb (by linarith) (by linarith) (by linarith) hs heq

/-- **Section 3 Corollary 2 (`λ = 0`)**: sufficient Coffey–Johnston condition for
`zSeriesFiveFour a b c` to belong to `Complex.IsUpperConvexOfOrder α`. -/
theorem zSeriesFiveFour_isUpperConvexOfOrder {a b : ℂ} {c α : ℝ} (hb : b ≠ 0)
    (hc2ab : 2 * ‖a‖ + ‖b‖ + 4 < c) (hα1 : 1 < α) (hα43 : α ≤ 4 / 3)
    (h : (‖a‖ * (‖a‖ + 1) / ((c - ‖a‖ - ‖b‖ - 2) * (c - ‖a‖ - ‖b‖ - 1))) *
        (∑' n : ℕ, (coffeyJohnstonTerm ((‖a‖ : ℂ) + 2) ((‖b‖ : ℂ) + 8) ((c : ℂ) + 8) n).re) +
        (3 - α) * (‖a‖ / (c - ‖a‖ - ‖b‖ - 1)) *
          (∑' n : ℕ, (coffeyJohnstonTerm ((‖a‖ : ℂ) + 1) ((‖b‖ : ℂ) + 4) ((c : ℂ) + 4) n).re) ≤
      (α - 1) * (∑' n : ℕ, (coffeyJohnstonTerm (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ) n).re)) :
    IsUpperConvexOfOrder α (zSeriesFiveFour a b c) :=
  isLambdaUpperConvex_zero_iff.mp
    (zSeriesFiveFour_isLambdaUpperConvex hb hc2ab le_rfl zero_lt_one hα1 (by linarith)
      (by simpa using h))

/-- **Section 3 Corollary 2 (`λ = 0`, real iff)**: characterization of
`IsUpperConvexOfOrder α` with `IsNonnegativeTaylor` (`0 ≤ a, 0 < b, 2 * a + b + 4 < c`). -/
theorem zSeriesFiveFour_isUpperConvexOfOrder_pos_iff {a b c α : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hc2ab : 2 * a + b + 4 < c) (hα1 : 1 < α) (hα43 : α ≤ 4 / 3) :
    (IsUpperConvexOfOrder α (zSeriesFiveFour a b c) ∧
        IsNonnegativeTaylor (zSeriesFiveFour a b c)) ↔
      (a * (a + 1) / ((c - a - b - 2) * (c - a - b - 1))) *
          (∑' n : ℕ, (coffeyJohnstonTerm ((a : ℂ) + 2) ((b : ℂ) + 8) ((c : ℂ) + 8) n).re) +
        (3 - α) * (a / (c - a - b - 1)) *
          (∑' n : ℕ, (coffeyJohnstonTerm ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n).re) ≤
        (α - 1) * (∑' n : ℕ, (coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re) := by
  have hiff := zSeriesFiveFour_isLambdaUpperConvexPos_iff ha hb hc2ab le_rfl zero_lt_one hα1
    (by linarith : (2 * α - 1) * (1 + 0) ≤ 2)
  rw [isLambdaUpperConvexPos_iff, isLambdaUpperConvex_zero_iff] at hiff
  simpa using hiff

/-- **Section 3 Theorem 3 (`chp5thm3eqn0`)**: Coffey–Johnston condition for
`convOpFiveFour a b c f` (`f ∈ IsDixitPalClass τ A B`) in `IsLambdaUpperConvex lam α`. -/
theorem convOpFiveFour_isLambdaUpperConvex {a b τ : ℂ} {c A B lam α : ℝ} {f : ℂ → ℂ}
    (hb : b ≠ 0) (hc2ab : 2 * ‖a‖ + ‖b‖ + 2 < c) (hf : IsDixitPalClass τ A B f) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) (hα1 : 1 < α) (hcond : (2 * α - 1) * (1 + lam) ≤ 2)
    (h : (coffeyJohnstonPrefactor (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ)).re *
        ((1 - α * lam) * (‖a‖ / (c - ‖a‖ - ‖b‖ - 1)) *
          (∑' n : ℕ, (coffeyJohnstonTerm ((‖a‖ : ℂ) + 1) ((‖b‖ : ℂ) + 4) ((c : ℂ) + 4) n).re) -
          (α - 1) * (∑' n : ℕ, (coffeyJohnstonTerm (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ) n).re)) ≤
      (α - 1) * ((1 - (A - B) * ‖τ‖) / ((A - B) * ‖τ‖))) :
    IsLambdaUpperConvex lam α (convOpFiveFour a b c f) := by
  have hc : 0 < c := by linarith [norm_nonneg a, norm_nonneg b]
  have hc' := add_natCast_ne_zero_of_re_pos (by simpa using hc : 0 < (c : ℂ).re)
  obtain ⟨hs_lin, heq_lin⟩ := coeff54_starlike_tsum ‖a‖ ‖b‖ c lam α (norm_nonneg a)
    (norm_pos_iff.mpr hb) hc2ab
  obtain ⟨hs, hts⟩ := convOpFiveFour_weighted_tsum_le a b α hc hf
    (fun n ↦ (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α))
    (fun n ↦ mul_nonneg (by positivity) (weight_linear_pos hlam1 hα1 hcond n).le)
    (fun n ↦ by field_simp [show (n + 2 : ℝ) ≠ 0 by positivity])
    hs_lin (by rw [heq_lin]; linarith)
  exact isLambdaUpperConvex_of_tsum_le
    (isNormalizedAnalytic_convOpFiveFour hc' hf.isNormalizedAnalytic) hlam0 hlam1 hα1 hcond hs hts

/-- **Section 3 Theorem 3 (real version)**: `convOpFiveFour a b c f ∈ IsLambdaUpperConvexPos`
for `0 ≤ a`, `0 < b`, `2 * a + b + 2 < c`, `f ∈ IsDixitPalClass τ A B ∩ IsNonnegativeTaylor`. -/
theorem convOpFiveFour_isLambdaUpperConvexPos {τ : ℂ} {a b c A B lam α : ℝ} {f : ℂ → ℂ}
    (ha : 0 ≤ a) (hb : 0 < b) (hc2ab : 2 * a + b + 2 < c) (hf : IsDixitPalClass τ A B f)
    (hfV : IsNonnegativeTaylor f) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hα1 : 1 < α)
    (hcond : (2 * α - 1) * (1 + lam) ≤ 2)
    (h : (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
        ((1 - α * lam) * (a / (c - a - b - 1)) *
          (∑' n : ℕ, (coffeyJohnstonTerm ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n).re) -
          (α - 1) * (∑' n : ℕ, (coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re)) ≤
      (α - 1) * ((1 - (A - B) * ‖τ‖) / ((A - B) * ‖τ‖))) :
    IsLambdaUpperConvexPos lam α (convOpFiveFour a b c f) :=
  have ha_n := norm_ofReal_of_nonneg ha
  have hb_n := norm_ofReal_of_nonneg hb.le
  isLambdaUpperConvexPos_iff.mpr
    ⟨convOpFiveFour_isLambdaUpperConvex (a := (a : ℂ)) (b := (b : ℂ))
        (ofReal_ne_zero.mpr hb.ne') (by rwa [ha_n, hb_n]) hf hlam0 hlam1 hα1 hcond
        (by rwa [ha_n, hb_n]),
      isNonnegativeTaylor_convOpFiveFour ha hb.le (by linarith) hfV⟩

/-- **Section 3 Corollary 3 (`λ = 0`)**: Coffey–Johnston condition for
`convOpFiveFour a b c f` (`f ∈ IsDixitPalClass τ A B`) in `IsUpperConvexOfOrder α`. -/
theorem convOpFiveFour_isUpperConvexOfOrder {a b τ : ℂ} {c A B α : ℝ} {f : ℂ → ℂ}
    (hb : b ≠ 0) (hc2ab : 2 * ‖a‖ + ‖b‖ + 2 < c) (hf : IsDixitPalClass τ A B f) (hα1 : 1 < α)
    (hα43 : α ≤ 4 / 3)
    (h : (coffeyJohnstonPrefactor (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ)).re *
        ((‖a‖ / (c - ‖a‖ - ‖b‖ - 1)) *
          (∑' n : ℕ, (coffeyJohnstonTerm ((‖a‖ : ℂ) + 1) ((‖b‖ : ℂ) + 4) ((c : ℂ) + 4) n).re) -
          (α - 1) * (∑' n : ℕ, (coffeyJohnstonTerm (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ) n).re)) ≤
      (α - 1) * ((1 - (A - B) * ‖τ‖) / ((A - B) * ‖τ‖))) :
    IsUpperConvexOfOrder α (convOpFiveFour a b c f) :=
  isLambdaUpperConvex_zero_iff.mp
    (convOpFiveFour_isLambdaUpperConvex hb hc2ab hf le_rfl zero_lt_one hα1 (by linarith)
      (by simpa using h))

/-- **Section 3 Corollary 3 (`λ = 0`, real version)**: `convOpFiveFour a b c f` in
`IsUpperConvexOfOrder α ∩ IsNonnegativeTaylor` (`0 ≤ a, 0 < b, 2 * a + b + 2 < c`). -/
theorem convOpFiveFour_isUpperConvexOfOrder_pos {τ : ℂ} {a b c A B α : ℝ} {f : ℂ → ℂ}
    (ha : 0 ≤ a) (hb : 0 < b) (hc2ab : 2 * a + b + 2 < c) (hf : IsDixitPalClass τ A B f)
    (hfV : IsNonnegativeTaylor f) (hα1 : 1 < α) (hα43 : α ≤ 4 / 3)
    (h : (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
        ((a / (c - a - b - 1)) *
          (∑' n : ℕ, (coffeyJohnstonTerm ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n).re) -
          (α - 1) * (∑' n : ℕ, (coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re)) ≤
      (α - 1) * ((1 - (A - B) * ‖τ‖) / ((A - B) * ‖τ‖))) :
    IsUpperConvexOfOrder α (convOpFiveFour a b c f) ∧
      IsNonnegativeTaylor (convOpFiveFour a b c f) := by
  have hpos := convOpFiveFour_isLambdaUpperConvexPos ha hb hc2ab hf hfV le_rfl zero_lt_one hα1
    (by linarith : (2 * α - 1) * (1 + 0) ≤ 2) (by simpa using h)
  rw [isLambdaUpperConvexPos_iff, isLambdaUpperConvex_zero_iff] at hpos
  exact hpos

/-- **Section 3 Theorem 4 (`chp5thm4eqn0`)**: Coffey–Johnston condition for
`convOpFiveFour a b c f` (`f ∈ IsDixitPalClass τ A B`) in `IsLambdaUpperStarlike lam α`. -/
theorem convOpFiveFour_isLambdaUpperStarlike {a b τ : ℂ} {c A B lam α : ℝ} {f : ℂ → ℂ}
    (ha1 : ‖a‖ ≠ 1) (hb4 : 4 < ‖b‖) (hc2ab : 2 * ‖a‖ + ‖b‖ < c) (hf : IsDixitPalClass τ A B f)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hα1 : 1 < α) (hcond : (2 * α - 1) * (1 + lam) ≤ 2)
    (h : (1 - α * lam) * ((coffeyJohnstonPrefactor (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ)).re *
          (∑' n : ℕ, (coffeyJohnstonTerm (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ) n).re)) -
        α * (1 - lam) *
          ((coffeyJohnstonPrefactor (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ)).re *
            ((c - ‖a‖ - ‖b‖) / (‖a‖ - 1)) *
            (∑' n : ℕ, (coffeyJohnstonTerm ((‖a‖ : ℂ) - 1) ((‖b‖ : ℂ) - 4) ((c : ℂ) - 4) n).re) -
            ((c - 4) * (c - 3) * (c - 2) * (c - 1)) /
              ((‖a‖ - 1) * ((‖b‖ - 4) * (‖b‖ - 3) * (‖b‖ - 2) * (‖b‖ - 1)))) ≤
      (α - 1) * ((1 - (A - B) * ‖τ‖) / ((A - B) * ‖τ‖))) :
    IsLambdaUpperStarlike lam α (convOpFiveFour a b c f) := by
  have hc : 0 < c := by linarith [norm_nonneg a]
  have hc' := add_natCast_ne_zero_of_re_pos (by simpa using hc : 0 < (c : ℂ).re)
  obtain ⟨hs_div, heq_div⟩ := coeff54_div_succ_starlike_tsum ‖a‖ ‖b‖ c lam α (norm_nonneg a)
    ha1 hb4 hc2ab
  obtain ⟨hs, hts⟩ := convOpFiveFour_weighted_tsum_le a b α hc hf
    (fun n ↦ (n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α)
    (fun n ↦ (weight_linear_pos hlam1 hα1 hcond n).le) (fun _ ↦ rfl) hs_div
    (by rw [heq_div]; linarith)
  exact isLambdaUpperStarlike_of_tsum_le
    (isNormalizedAnalytic_convOpFiveFour hc' hf.isNormalizedAnalytic) hlam0 hlam1 hα1 hcond hs hts

/-- **Section 3 Theorem 4 (real version)**: `convOpFiveFour a b c f ∈ IsLambdaUpperStarlikePos`
for `0 ≤ a, a ≠ 1, 4 < b, 2 * a + b < c`, `f ∈ IsDixitPalClass τ A B ∩ IsNonnegativeTaylor`. -/
theorem convOpFiveFour_isLambdaUpperStarlikePos {τ : ℂ} {a b c A B lam α : ℝ} {f : ℂ → ℂ}
    (ha : 0 ≤ a) (ha1 : a ≠ 1) (hb4 : 4 < b) (hc2ab : 2 * a + b < c)
    (hf : IsDixitPalClass τ A B f) (hfV : IsNonnegativeTaylor f) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) (hα1 : 1 < α) (hcond : (2 * α - 1) * (1 + lam) ≤ 2)
    (h : (1 - α * lam) * ((coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
          (∑' n : ℕ, (coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re)) -
        α * (1 - lam) *
          ((coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re * ((c - a - b) / (a - 1)) *
            (∑' n : ℕ, (coffeyJohnstonTerm ((a : ℂ) - 1) ((b : ℂ) - 4) ((c : ℂ) - 4) n).re) -
            ((c - 4) * (c - 3) * (c - 2) * (c - 1)) /
              ((a - 1) * ((b - 4) * (b - 3) * (b - 2) * (b - 1)))) ≤
      (α - 1) * ((1 - (A - B) * ‖τ‖) / ((A - B) * ‖τ‖))) :
    IsLambdaUpperStarlikePos lam α (convOpFiveFour a b c f) :=
  have ha_n := norm_ofReal_of_nonneg ha
  have hb_n := norm_ofReal_of_nonneg (by linarith : 0 ≤ b)
  isLambdaUpperStarlikePos_iff.mpr
    ⟨convOpFiveFour_isLambdaUpperStarlike (a := (a : ℂ)) (b := (b : ℂ))
        (by rwa [ha_n]) (by rwa [hb_n]) (by rwa [ha_n, hb_n]) hf hlam0 hlam1 hα1 hcond
        (by rwa [ha_n, hb_n]),
      isNonnegativeTaylor_convOpFiveFour ha (by linarith) (by linarith) hfV⟩

/-- **Section 3 Corollary 4 (`λ = 0`)**: Coffey–Johnston condition for
`convOpFiveFour a b c f` (`f ∈ IsDixitPalClass τ A B`) in `IsUpperStarlikeOfOrder α`. -/
theorem convOpFiveFour_isUpperStarlikeOfOrder {a b τ : ℂ} {c A B α : ℝ} {f : ℂ → ℂ}
    (ha1 : ‖a‖ ≠ 1) (hb4 : 4 < ‖b‖) (hc2ab : 2 * ‖a‖ + ‖b‖ < c) (hf : IsDixitPalClass τ A B f)
    (hα1 : 1 < α) (hα43 : α ≤ 4 / 3)
    (h : ((coffeyJohnstonPrefactor (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ)).re *
          (∑' n : ℕ, (coffeyJohnstonTerm (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ) n).re)) -
        α *
          ((coffeyJohnstonPrefactor (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ)).re *
            ((c - ‖a‖ - ‖b‖) / (‖a‖ - 1)) *
            (∑' n : ℕ, (coffeyJohnstonTerm ((‖a‖ : ℂ) - 1) ((‖b‖ : ℂ) - 4) ((c : ℂ) - 4) n).re) -
            ((c - 4) * (c - 3) * (c - 2) * (c - 1)) /
              ((‖a‖ - 1) * ((‖b‖ - 4) * (‖b‖ - 3) * (‖b‖ - 2) * (‖b‖ - 1)))) ≤
      (α - 1) * ((1 - (A - B) * ‖τ‖) / ((A - B) * ‖τ‖))) :
    IsUpperStarlikeOfOrder α (convOpFiveFour a b c f) :=
  isLambdaUpperStarlike_zero_iff.mp
    (convOpFiveFour_isLambdaUpperStarlike ha1 hb4 hc2ab hf le_rfl zero_lt_one hα1 (by linarith)
      (by simpa using h))

/-- **Section 3 Corollary 4 (`λ = 0`, real version)**: `convOpFiveFour a b c f` in
`IsUpperStarlikeOfOrder α ∩ IsNonnegativeTaylor` (`0 ≤ a, a ≠ 1, 4 < b, 2 * a + b < c`). -/
theorem convOpFiveFour_isUpperStarlikeOfOrder_pos {τ : ℂ} {a b c A B α : ℝ} {f : ℂ → ℂ}
    (ha : 0 ≤ a) (ha1 : a ≠ 1) (hb4 : 4 < b) (hc2ab : 2 * a + b < c)
    (hf : IsDixitPalClass τ A B f) (hfV : IsNonnegativeTaylor f) (hα1 : 1 < α)
    (hα43 : α ≤ 4 / 3)
    (h : ((coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
          (∑' n : ℕ, (coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re)) -
        α *
          ((coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re * ((c - a - b) / (a - 1)) *
            (∑' n : ℕ, (coffeyJohnstonTerm ((a : ℂ) - 1) ((b : ℂ) - 4) ((c : ℂ) - 4) n).re) -
            ((c - 4) * (c - 3) * (c - 2) * (c - 1)) /
              ((a - 1) * ((b - 4) * (b - 3) * (b - 2) * (b - 1)))) ≤
      (α - 1) * ((1 - (A - B) * ‖τ‖) / ((A - B) * ‖τ‖))) :
    IsUpperStarlikeOfOrder α (convOpFiveFour a b c f) ∧
      IsNonnegativeTaylor (convOpFiveFour a b c f) := by
  have hpos := convOpFiveFour_isLambdaUpperStarlikePos ha ha1 hb4 hc2ab hf hfV le_rfl zero_lt_one
    hα1 (by linarith : (2 * α - 1) * (1 + 0) ≤ 2) (by simpa using h)
  rw [isLambdaUpperStarlikePos_iff, isLambdaUpperStarlike_zero_iff] at hpos
  exact hpos

/-! ### 3. Joint Intended-Domain Non-Vacuity Witnesses -/

private lemma witness_five_four_bounds :
    (coffeyJohnstonPrefactor (2 : ℂ) (5 : ℂ) (25 : ℂ)).re *
        (∑' n : ℕ, (coffeyJohnstonTerm (2 : ℂ) (5 : ℂ) (25 : ℂ) n).re) =
      (eulerIntegral5F4 (2 : ℂ) (5 : ℂ) (25 : ℂ)).re ∧
    (coffeyJohnstonPrefactor (2 : ℂ) (5 : ℂ) (25 : ℂ)).re * (2 / 17 : ℝ) *
        (∑' n : ℕ, (coffeyJohnstonTerm ((2 : ℂ) + 1) ((5 : ℂ) + 4) ((25 : ℂ) + 4) n).re) =
      (4 / 585 : ℝ) * (eulerIntegral5F4 (3 : ℂ) (9 : ℂ) (29 : ℂ)).re ∧
    (coffeyJohnstonPrefactor (2 : ℂ) (5 : ℂ) (25 : ℂ)).re * (6 / (16 * 17) : ℝ) *
        (∑' n : ℕ, (coffeyJohnstonTerm ((2 : ℂ) + 2) ((5 : ℂ) + 8) ((25 : ℂ) + 8) n).re) =
      (33 / 116870 : ℝ) * (eulerIntegral5F4 (4 : ℂ) (13 : ℂ) (33 : ℂ)).re ∧
    1 ≤ (eulerIntegral5F4 (2 : ℂ) (5 : ℂ) (25 : ℂ)).re ∧
    (eulerIntegral5F4 (2 : ℂ) (5 : ℂ) (25 : ℂ)).re ≤ 92 / 57 ∧
    (eulerIntegral5F4 (3 : ℂ) (9 : ℂ) (29 : ℂ)).re ≤ 1092 / 323 ∧
    (eulerIntegral5F4 (4 : ℂ) (13 : ℂ) (33 : ℂ)).re ≤ 8990 / 969 := by
  have heu0 := eulerIntegral5F4_re_eq_coffeyJohnston_real (a := 2) (b := 5) (c := 25)
    (by norm_num) (by norm_num) (by norm_num)
  have heu1 := eulerIntegral5F4_re_eq_coffeyJohnston_real (a := 3) (b := 9) (c := 29)
    (by norm_num) (by norm_num) (by norm_num)
  have heu2 := eulerIntegral5F4_re_eq_coffeyJohnston_real (a := 4) (b := 13) (c := 33)
    (by norm_num) (by norm_num) (by norm_num)
  have hsh1 := congrArg Complex.re (coffeyJohnstonPrefactor_shift_one (a := (2 : ℂ))
    (b := 5) (c := 25) (by norm_num) (by norm_num) (by norm_num))
  have hsh2 := congrArg Complex.re (coffeyJohnstonPrefactor_shift_two (a := (2 : ℂ))
    (b := 5) (c := 25) (by norm_num) (by norm_num) (by norm_num))
  have h1 : 1 ≤ (eulerIntegral5F4 (2 : ℂ) (5 : ℂ) (25 : ℂ)).re := by
    rw [← seriesFiveFour_one_eq_eulerIntegral5F4 (by norm_num) (by norm_num) (by norm_num)]
    exact one_le_seriesFiveFour_one_re (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h25 := eulerIntegral5F4_re_le_gamma (a := 2) (b := 5) (c := 25)
    (by norm_num) (by norm_num) (by norm_num)
  have h29 := eulerIntegral5F4_re_le_gamma (a := 3) (b := 9) (c := 29)
    (by norm_num) (by norm_num) (by norm_num)
  have h33 := eulerIntegral5F4_re_le_gamma (a := 4) (b := 13) (c := 33)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [ascPochhammer_succ_eval, ascPochhammer_one] at heu0 heu1 heu2 hsh1 hsh2 h25 h29 h33 ⊢
  exact ⟨heu0.symm, by rw [← hsh1, mul_assoc, ← heu1], by rw [← hsh2, mul_assoc, ← heu2],
    h1, h25, h29, h33⟩

private lemma quad_dixitPal_nonneg_witness :
    let f : ℂ → ℂ := fun z ↦ z + (1 / 40 : ℂ) * z ^ 2
    IsDixitPalClass (1 / 10) (1 / 2) (-1 / 2) f ∧
      IsNonnegativeTaylor f ∧ taylorCoeffZero f 2 ≠ 0 := by
  intro f
  have hderiv : ∀ z : ℂ, HasDerivAt f (1 + (1 / 20 : ℂ) * z) z := fun z ↦
    ((hasDerivAt_id' z).fun_add ((hasDerivAt_pow 2 z).const_mul (1 / 40 : ℂ))).congr_deriv
      (by ring)
  have hf_norm : IsNormalizedAnalytic f := isNormalizedAnalytic_iff.mpr
    ⟨fun z _ ↦ (hderiv z).differentiableAt.differentiableWithinAt, by simp [f],
      by simpa using (hderiv 0).deriv⟩
  have hf_dp : IsDixitPalClass (1 / 10) (1 / 2) (-1 / 2) f := by
    refine isDixitPalClass_iff.mpr ⟨hf_norm, by norm_num, by norm_num, by norm_num, by norm_num,
      fun z hz ↦ ?_⟩
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have htri := norm_sub_le ((1 / 10 : ℂ) + (1 / 40 : ℂ) * z) ((1 / 40 : ℂ) * z)
    rw [add_sub_cancel_right, show ‖(1 / 10 : ℂ)‖ = 1 / 10 by norm_num, norm_mul,
      show ‖(1 / 40 : ℂ)‖ = 1 / 40 by norm_num] at htri
    rw [(hderiv z).deriv, show (1 + (1 / 20 : ℂ) * z) - 1 = (1 / 20 : ℂ) * z by ring,
      show ((1 / 2 - -1 / 2 : ℝ) : ℂ) * (1 / 10) - ((-1 / 2 : ℝ) : ℂ) * ((1 / 20 : ℂ) * z) =
        (1 / 10 : ℂ) + (1 / 40 : ℂ) * z by push_cast; ring,
      norm_mul, show ‖(1 / 20 : ℂ)‖ = 1 / 20 by norm_num]
    linarith
  let c : ℕ → ℂ := fun n ↦ if n = 1 then 1 else if n = 2 then (1 / 40 : ℂ) else 0
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * z ^ n) (f z) := fun z _ ↦ by
    have hs : HasSum (fun n : ℕ ↦ c n * z ^ n) (∑ n ∈ Finset.range 3, c n * z ^ n) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (Finset.mem_range.not.mp hn))
        simp [c, show 3 + k ≠ 1 by omega, show 3 + k ≠ 2 by omega]
    simpa [Finset.sum_range_succ, c, f] using hs
  refine ⟨hf_dp, isNonnegativeTaylor_iff.mpr ⟨hf_norm, fun n hn ↦ ?_⟩, ?_⟩
  · rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum n]
    rcases eq_or_lt_of_le hn with rfl | hgt <;> [simp [c]; simp [c, show n ≠ 1 by omega,
      show n ≠ 2 by omega]]
  · rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum 2]; simp [c]

/-- **Joint non-vacuity witness for Theorems 1 and 2**: at `a = 2`, `b = 5`, `c = 25`,
`lam = 1 / 10`, and `α = 4 / 3`, all hypotheses of `zSeriesFiveFour_isLambdaUpperStarlikePos_iff`
and `zSeriesFiveFour_isLambdaUpperConvexPos_iff` hold simultaneously, yielding
`IsLambdaUpperStarlikePos`, `IsLambdaUpperConvexPos`, and `IsSchlicht`. -/
theorem zSeriesFiveFour_witness_starlike_convex_schlicht :
    IsLambdaUpperStarlikePos (1 / 10) (4 / 3) (zSeriesFiveFour 2 5 25) ∧
      IsLambdaUpperConvexPos (1 / 10) (4 / 3) (zSeriesFiveFour 2 5 25) ∧
      IsSchlicht (zSeriesFiveFour 2 5 25) := by
  have hpre : 0 < (coffeyJohnstonPrefactor (2 : ℂ) (5 : ℂ) (25 : ℂ)).re :=
    coffeyJohnstonPrefactor_re_pos (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨he0, he1, he2, h1, _, h29, h33⟩ := witness_five_four_bounds
  have hr : (coffeyJohnstonPrefactor 2 5 25).re *
      (((4 / 3 : ℝ) - 1) * ∑' n, (coffeyJohnstonTerm 2 5 25 n).re) =
      (1 / 3 : ℝ) * (eulerIntegral5F4 2 5 25).re := by rw [← he0]; ring
  have hstar : IsLambdaUpperStarlikePos (1 / 10) (4 / 3) (zSeriesFiveFour 2 5 25) :=
    (zSeriesFiveFour_isLambdaUpperStarlikePos_iff (a := 2) (b := 5) (c := 25) (lam := 1 / 10)
      (α := 4 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).mpr ((mul_le_mul_iff_of_pos_left hpre).mp (by
        simp only [ofReal_ofNat]
        have hl : (coffeyJohnstonPrefactor 2 5 25).re * ((1 - (4 / 3 : ℝ) * (1 / 10)) *
            (2 / (25 - 2 - 5 - 1)) * ∑' n, (coffeyJohnstonTerm (2 + 1) (5 + 4) (25 + 4) n).re) =
            (13 / 15 : ℝ) * (4 / 585 * (eulerIntegral5F4 3 9 29).re) := by rw [← he1]; ring
        rw [hl, hr]; linarith))
  have hconv : IsLambdaUpperConvexPos (1 / 10) (4 / 3) (zSeriesFiveFour 2 5 25) :=
    (zSeriesFiveFour_isLambdaUpperConvexPos_iff (a := 2) (b := 5) (c := 25) (lam := 1 / 10)
      (α := 4 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).mpr ((mul_le_mul_iff_of_pos_left hpre).mp (by
        simp only [ofReal_ofNat]
        have hl : (coffeyJohnstonPrefactor 2 5 25).re * ((1 - (4 / 3 : ℝ) * (1 / 10)) *
              (2 * (2 + 1) / ((25 - 2 - 5 - 2) * (25 - 2 - 5 - 1))) *
                ∑' n, (coffeyJohnstonTerm (2 + 2) (5 + 8) (25 + 8) n).re +
              (3 - 2 * (4 / 3 : ℝ) * (1 / 10) - 4 / 3) * (2 / (25 - 2 - 5 - 1)) *
                ∑' n, (coffeyJohnstonTerm (2 + 1) (5 + 4) (25 + 4) n).re) =
            (13 / 15 : ℝ) * (33 / 116870 * (eulerIntegral5F4 4 13 33).re) +
              (7 / 5 : ℝ) * (4 / 585 * (eulerIntegral5F4 3 9 29).re) := by rw [← he2, ← he1]; ring
        rw [hl, hr]; linarith))
  exact ⟨hstar, hconv, hconv.isSchlicht (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- **Joint non-vacuity witness for Theorems 3 and 4**: for `a = 2`, `b = 5`, `c = 25`,
`lam = 1 / 10`, `α = 4 / 3`, and `f z = z + (1 / 40 : ℂ) * z ^ 2`, all hypotheses of
`convOpFiveFour_isLambdaUpperConvexPos` and `convOpFiveFour_isLambdaUpperStarlikePos` hold
simultaneously, yielding `IsLambdaUpperConvexPos`, `IsLambdaUpperStarlikePos`, and `IsSchlicht`.
-/
theorem convOpFiveFour_witness_convex_starlike_schlicht :
    ∃ f : ℂ → ℂ, IsDixitPalClass (1 / 10) (1 / 2) (-1 / 2) f ∧
      IsNonnegativeTaylor f ∧ taylorCoeffZero f 2 ≠ 0 ∧
      IsLambdaUpperConvexPos (1 / 10) (4 / 3) (convOpFiveFour 2 5 25 f) ∧
      IsLambdaUpperStarlikePos (1 / 10) (4 / 3) (convOpFiveFour 2 5 25 f) ∧
      IsSchlicht (convOpFiveFour 2 5 25 f) := by
  obtain ⟨hf_dp, hfV, hc2⟩ := quad_dixitPal_nonneg_witness
  obtain ⟨he0, he1, _, h1, h25, h29, _⟩ := witness_five_four_bounds
  have hconv : IsLambdaUpperConvexPos (1 / 10) (4 / 3) (convOpFiveFour 2 5 25 _) :=
    convOpFiveFour_isLambdaUpperConvexPos (a := 2) (b := 5) (c := 25) (lam := 1 / 10)
      (α := 4 / 3) (by norm_num) (by norm_num) (by norm_num) hf_dp hfV (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by
        simp only [ofReal_ofNat]
        have hl : (coffeyJohnstonPrefactor 2 5 25).re *
            ((1 - (4 / 3 : ℝ) * (1 / 10)) * (2 / (25 - 2 - 5 - 1)) *
                ∑' n, (coffeyJohnstonTerm (2 + 1) (5 + 4) (25 + 4) n).re -
              ((4 / 3 : ℝ) - 1) * ∑' n, (coffeyJohnstonTerm 2 5 25 n).re) =
            (13 / 15 : ℝ) * (4 / 585 * (eulerIntegral5F4 3 9 29).re) -
              (1 / 3 : ℝ) * (eulerIntegral5F4 2 5 25).re := by rw [← he1, ← he0]; ring
        rw [hl]; norm_num; linarith)
  have hdiv_nn : 0 ≤ (coffeyJohnstonPrefactor 2 5 25).re * ((25 - 2 - 5) / (2 - 1) : ℝ) *
      (∑' n : ℕ, (coffeyJohnstonTerm (2 - 1) (5 - 4) (25 - 4) n).re) -
      ((25 - 4) * (25 - 3) * (25 - 2) * (25 - 1)) /
        ((2 - 1) * ((5 - 4) * (5 - 3) * (5 - 2) * (5 - 1))) := by
    have hdiv := tsum_coeff_five_four_div_succ_real (a := 2) (b := 5) (c := 25)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [ofReal_ofNat] at hdiv
    rw [← hdiv]
    exact tsum_nonneg fun n ↦ div_nonneg (coeff54Real_nonneg (a := 2) (b := 5) (c := 25)
      (by norm_num) (by norm_num) (by norm_num) n) (by positivity)
  have hstar : IsLambdaUpperStarlikePos (1 / 10) (4 / 3) (convOpFiveFour 2 5 25 _) :=
    convOpFiveFour_isLambdaUpperStarlikePos (a := 2) (b := 5) (c := 25) (lam := 1 / 10)
      (α := 4 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf_dp hfV
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        simp only [ofReal_ofNat]
        have hmul := mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3 * (1 - 1 / 10)) hdiv_nn
        rw [he0]; norm_num at hmul ⊢; linarith)
  exact ⟨_, hf_dp, hfV, hc2, hconv, hstar,
    hconv.isSchlicht (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-! ### 4. Conditional-Strip Section 3 Inclusion Theorems (`-1 < Re(c - 2a - b - 2k)`) -/

/-- **Section 3 Theorem 1 (`chp5thm1eqn1`, conditional strip)**: sufficient Coffey–Johnston
partial-sum condition for `zSeriesFiveFour a b c ∈ IsLambdaUpperStarlike lam α` on
`2 * ‖a‖ + ‖b‖ + 1 < c` (covering `2 * ‖a‖ + ‖b‖ + 1 < c ≤ 2 * ‖a‖ + ‖b‖ + 2`). -/
theorem zSeriesFiveFour_isLambdaUpperStarlike_lim {a b : ℂ} {c lam α : ℝ} (hb : b ≠ 0)
    (hc2ab : 2 * ‖a‖ + ‖b‖ + 1 < c) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hα1 : 1 < α)
    (hcond : (2 * α - 1) * (1 + lam) ≤ 2)
    (h : (1 - α * lam) * (‖a‖ / (c - ‖a‖ - ‖b‖ - 1)) *
        Filter.limUnder atTop
          (fun N : ℕ ↦
            ∑ n ∈ Finset.range N,
              (coffeyJohnstonTermCut ((‖a‖ : ℂ) + 1) ((‖b‖ : ℂ) + 4) ((c : ℂ) + 4) n).re) ≤
      (α - 1) *
        Filter.limUnder atTop
          (fun N : ℕ ↦
            ∑ n ∈ Finset.range N,
              (coffeyJohnstonTermCut (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ) n).re)) :
    IsLambdaUpperStarlike lam α (zSeriesFiveFour a b c) := by
  have hc : 0 < c := by linarith [norm_nonneg a, norm_nonneg b]
  obtain ⟨hs_maj, heq⟩ := coeff54_starlike_lim ‖a‖ ‖b‖ c lam α (norm_nonneg a)
    (norm_pos_iff.mpr hb) hc2ab
  obtain ⟨hs, hts⟩ := zSeriesFiveFour_weighted_tsum_le _ hb hc (by linarith [norm_nonneg a])
    (by linarith [norm_nonneg a]) (fun n ↦ (weight_linear_pos hlam1 hα1 hcond n).le) hs_maj heq h
  exact isLambdaUpperStarlike_of_tsum_le
    (isNormalizedAnalytic_zSeriesFiveFour a b (c : ℂ)
      (add_natCast_ne_zero_of_re_pos (by simpa using hc : 0 < (c : ℂ).re)))
    hlam0 hlam1 hα1 hcond hs hts

/-- **Section 3 Theorem 1 (real iff, conditional strip)**:
`zSeriesFiveFour a b c ∈ IsLambdaUpperStarlikePos lam α` iff the conditional Coffey–Johnston
partial-sum inequality holds (`0 ≤ a`, `0 < b`, `2 * a + b + 1 < c`). -/
theorem zSeriesFiveFour_isLambdaUpperStarlikePos_iff_lim {a b c lam α : ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) (hc2ab : 2 * a + b + 1 < c) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hα1 : 1 < α)
    (hcond : (2 * α - 1) * (1 + lam) ≤ 2) :
    IsLambdaUpperStarlikePos lam α (zSeriesFiveFour a b c) ↔
      (1 - α * lam) * (a / (c - a - b - 1)) *
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N,
                (coffeyJohnstonTermCut ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n).re) ≤
        (α - 1) *
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N,
                (coffeyJohnstonTermCut (a : ℂ) (b : ℂ) (c : ℂ) n).re) := by
  obtain ⟨hs, heq⟩ := coeff54_starlike_lim a b c lam α ha hb hc2ab
  rw [murugu_starlikePos_iff hlam0 hlam1 hα1 hcond]
  exact zSeriesFiveFour_pos_iff_of_tsum ha hb (by linarith) (by linarith) (by linarith) hs heq

/-- **Section 3 Corollary 1 (`λ = 0`, conditional strip)**: sufficient Coffey–Johnston partial-sum
condition for `zSeriesFiveFour a b c ∈ IsUpperStarlikeOfOrder α` on `2 * ‖a‖ + ‖b‖ + 1 < c`. -/
theorem zSeriesFiveFour_isUpperStarlikeOfOrder_lim {a b : ℂ} {c α : ℝ} (hb : b ≠ 0)
    (hc2ab : 2 * ‖a‖ + ‖b‖ + 1 < c) (hα1 : 1 < α) (hα43 : α ≤ 4 / 3)
    (h : (‖a‖ / (c - ‖a‖ - ‖b‖ - 1)) *
        Filter.limUnder atTop
          (fun N : ℕ ↦
            ∑ n ∈ Finset.range N,
              (coffeyJohnstonTermCut ((‖a‖ : ℂ) + 1) ((‖b‖ : ℂ) + 4) ((c : ℂ) + 4) n).re) ≤
      (α - 1) *
        Filter.limUnder atTop
          (fun N : ℕ ↦
            ∑ n ∈ Finset.range N,
              (coffeyJohnstonTermCut (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ) n).re)) :
    IsUpperStarlikeOfOrder α (zSeriesFiveFour a b c) :=
  isLambdaUpperStarlike_zero_iff.mp
    (zSeriesFiveFour_isLambdaUpperStarlike_lim hb hc2ab le_rfl zero_lt_one hα1 (by linarith)
      (by simpa using h))

/-- **Section 3 Corollary 1 (`λ = 0`, real iff, conditional strip)**: characterization of
`IsUpperStarlikeOfOrder α ∩ IsNonnegativeTaylor` on `0 ≤ a, 0 < b, 2 * a + b + 1 < c`. -/
theorem zSeriesFiveFour_isUpperStarlikeOfOrder_pos_iff_lim {a b c α : ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) (hc2ab : 2 * a + b + 1 < c) (hα1 : 1 < α) (hα43 : α ≤ 4 / 3) :
    (IsUpperStarlikeOfOrder α (zSeriesFiveFour a b c) ∧
        IsNonnegativeTaylor (zSeriesFiveFour a b c)) ↔
      (a / (c - a - b - 1)) *
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N,
                (coffeyJohnstonTermCut ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n).re) ≤
        (α - 1) *
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N,
                (coffeyJohnstonTermCut (a : ℂ) (b : ℂ) (c : ℂ) n).re) := by
  have hiff := zSeriesFiveFour_isLambdaUpperStarlikePos_iff_lim ha hb hc2ab le_rfl zero_lt_one hα1
    (by linarith : (2 * α - 1) * (1 + 0) ≤ 2)
  rw [isLambdaUpperStarlikePos_iff, isLambdaUpperStarlike_zero_iff] at hiff
  simpa using hiff

/-- **Section 3 Theorem 2 (`chp5thm2eqn1`, conditional strip)**: sufficient Coffey–Johnston
partial-sum condition for `zSeriesFiveFour a b c ∈ IsLambdaUpperConvex lam α` on
`2 * ‖a‖ + ‖b‖ + 3 < c`. -/
theorem zSeriesFiveFour_isLambdaUpperConvex_lim {a b : ℂ} {c lam α : ℝ} (hb : b ≠ 0)
    (hc2ab : 2 * ‖a‖ + ‖b‖ + 3 < c) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hα1 : 1 < α)
    (hcond : (2 * α - 1) * (1 + lam) ≤ 2)
    (h : (1 - α * lam) * (‖a‖ * (‖a‖ + 1) / ((c - ‖a‖ - ‖b‖ - 2) * (c - ‖a‖ - ‖b‖ - 1))) *
        Filter.limUnder atTop
          (fun N : ℕ ↦
            ∑ n ∈ Finset.range N,
              (coffeyJohnstonTermCut ((‖a‖ : ℂ) + 2) ((‖b‖ : ℂ) + 8) ((c : ℂ) + 8) n).re) +
        (3 - 2 * α * lam - α) * (‖a‖ / (c - ‖a‖ - ‖b‖ - 1)) *
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N,
                (coffeyJohnstonTermCut ((‖a‖ : ℂ) + 1) ((‖b‖ : ℂ) + 4) ((c : ℂ) + 4) n).re) ≤
      (α - 1) *
        Filter.limUnder atTop
          (fun N : ℕ ↦
            ∑ n ∈ Finset.range N,
              (coffeyJohnstonTermCut (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ) n).re)) :
    IsLambdaUpperConvex lam α (zSeriesFiveFour a b c) := by
  have hc : 0 < c := by linarith [norm_nonneg a, norm_nonneg b]
  obtain ⟨hs_maj, heq⟩ := coeff54_convex_lim ‖a‖ ‖b‖ c lam α (norm_nonneg a)
    (norm_pos_iff.mpr hb) hc2ab
  obtain ⟨hs, hts⟩ := zSeriesFiveFour_weighted_tsum_le _ hb hc (by linarith [norm_nonneg a])
    (by linarith [norm_nonneg a])
    (fun n ↦ mul_nonneg (by positivity) (weight_linear_pos hlam1 hα1 hcond n).le)
    hs_maj heq h
  exact isLambdaUpperConvex_of_tsum_le
    (isNormalizedAnalytic_zSeriesFiveFour a b (c : ℂ)
      (add_natCast_ne_zero_of_re_pos (by simpa using hc : 0 < (c : ℂ).re)))
    hlam0 hlam1 hα1 hcond hs hts

/-- **Section 3 Theorem 2 (real iff, conditional strip)**:
`zSeriesFiveFour a b c ∈ IsLambdaUpperConvexPos lam α` iff the conditional Coffey–Johnston
partial-sum inequality holds (`0 ≤ a`, `0 < b`, `2 * a + b + 3 < c`). -/
theorem zSeriesFiveFour_isLambdaUpperConvexPos_iff_lim {a b c lam α : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hc2ab : 2 * a + b + 3 < c) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hα1 : 1 < α)
    (hcond : (2 * α - 1) * (1 + lam) ≤ 2) :
    IsLambdaUpperConvexPos lam α (zSeriesFiveFour a b c) ↔
      (1 - α * lam) * (a * (a + 1) / ((c - a - b - 2) * (c - a - b - 1))) *
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N,
                (coffeyJohnstonTermCut ((a : ℂ) + 2) ((b : ℂ) + 8) ((c : ℂ) + 8) n).re) +
        (3 - 2 * α * lam - α) * (a / (c - a - b - 1)) *
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N,
                (coffeyJohnstonTermCut ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n).re) ≤
        (α - 1) *
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N,
                (coffeyJohnstonTermCut (a : ℂ) (b : ℂ) (c : ℂ) n).re) := by
  obtain ⟨hs, heq⟩ := coeff54_convex_lim a b c lam α ha hb hc2ab
  rw [murugu_convexPos_iff hlam0 hlam1 hα1 hcond]
  exact zSeriesFiveFour_pos_iff_of_tsum ha hb (by linarith) (by linarith) (by linarith) hs heq

/-- **Section 3 Corollary 2 (`λ = 0`, conditional strip)**: sufficient Coffey–Johnston partial-sum
condition for `zSeriesFiveFour a b c ∈ IsUpperConvexOfOrder α` on `2 * ‖a‖ + ‖b‖ + 3 < c`. -/
theorem zSeriesFiveFour_isUpperConvexOfOrder_lim {a b : ℂ} {c α : ℝ} (hb : b ≠ 0)
    (hc2ab : 2 * ‖a‖ + ‖b‖ + 3 < c) (hα1 : 1 < α) (hα43 : α ≤ 4 / 3)
    (h : (‖a‖ * (‖a‖ + 1) / ((c - ‖a‖ - ‖b‖ - 2) * (c - ‖a‖ - ‖b‖ - 1))) *
        Filter.limUnder atTop
          (fun N : ℕ ↦
            ∑ n ∈ Finset.range N,
              (coffeyJohnstonTermCut ((‖a‖ : ℂ) + 2) ((‖b‖ : ℂ) + 8) ((c : ℂ) + 8) n).re) +
        (3 - α) * (‖a‖ / (c - ‖a‖ - ‖b‖ - 1)) *
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N,
                (coffeyJohnstonTermCut ((‖a‖ : ℂ) + 1) ((‖b‖ : ℂ) + 4) ((c : ℂ) + 4) n).re) ≤
      (α - 1) *
        Filter.limUnder atTop
          (fun N : ℕ ↦
            ∑ n ∈ Finset.range N,
              (coffeyJohnstonTermCut (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ) n).re)) :
    IsUpperConvexOfOrder α (zSeriesFiveFour a b c) :=
  isLambdaUpperConvex_zero_iff.mp
    (zSeriesFiveFour_isLambdaUpperConvex_lim hb hc2ab le_rfl zero_lt_one hα1 (by linarith)
      (by simpa using h))

/-- **Section 3 Corollary 2 (`λ = 0`, real iff, conditional strip)**: characterization of
`IsUpperConvexOfOrder α ∩ IsNonnegativeTaylor` on `0 ≤ a, 0 < b, 2 * a + b + 3 < c`. -/
theorem zSeriesFiveFour_isUpperConvexOfOrder_pos_iff_lim {a b c α : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hc2ab : 2 * a + b + 3 < c) (hα1 : 1 < α) (hα43 : α ≤ 4 / 3) :
    (IsUpperConvexOfOrder α (zSeriesFiveFour a b c) ∧
        IsNonnegativeTaylor (zSeriesFiveFour a b c)) ↔
      (a * (a + 1) / ((c - a - b - 2) * (c - a - b - 1))) *
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N,
                (coffeyJohnstonTermCut ((a : ℂ) + 2) ((b : ℂ) + 8) ((c : ℂ) + 8) n).re) +
        (3 - α) * (a / (c - a - b - 1)) *
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N,
                (coffeyJohnstonTermCut ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n).re) ≤
        (α - 1) *
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N,
                (coffeyJohnstonTermCut (a : ℂ) (b : ℂ) (c : ℂ) n).re) := by
  have hiff := zSeriesFiveFour_isLambdaUpperConvexPos_iff_lim ha hb hc2ab le_rfl zero_lt_one hα1
    (by linarith : (2 * α - 1) * (1 + 0) ≤ 2)
  rw [isLambdaUpperConvexPos_iff, isLambdaUpperConvex_zero_iff] at hiff
  simpa using hiff

/-- **Section 3 Theorem 3 (`chp5thm3eqn0`, conditional strip)**: Coffey–Johnston partial-sum
condition for `convOpFiveFour a b c f ∈ IsLambdaUpperConvex lam α` on `2 * ‖a‖ + ‖b‖ + 1 < c`. -/
theorem convOpFiveFour_isLambdaUpperConvex_lim {a b τ : ℂ} {c A B lam α : ℝ} {f : ℂ → ℂ}
    (hb : b ≠ 0) (hc2ab : 2 * ‖a‖ + ‖b‖ + 1 < c) (hf : IsDixitPalClass τ A B f) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) (hα1 : 1 < α) (hcond : (2 * α - 1) * (1 + lam) ≤ 2)
    (h : (coffeyJohnstonPrefactor (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ)).re *
        ((1 - α * lam) * (‖a‖ / (c - ‖a‖ - ‖b‖ - 1)) *
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N,
                (coffeyJohnstonTermCut ((‖a‖ : ℂ) + 1) ((‖b‖ : ℂ) + 4) ((c : ℂ) + 4) n).re) -
          (α - 1) *
            Filter.limUnder atTop
              (fun N : ℕ ↦
                ∑ n ∈ Finset.range N,
                  (coffeyJohnstonTermCut (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ) n).re)) ≤
      (α - 1) * ((1 - (A - B) * ‖τ‖) / ((A - B) * ‖τ‖))) :
    IsLambdaUpperConvex lam α (convOpFiveFour a b c f) := by
  have hc : 0 < c := by linarith [norm_nonneg a, norm_nonneg b]
  have hc' := add_natCast_ne_zero_of_re_pos (by simpa using hc : 0 < (c : ℂ).re)
  obtain ⟨hs_lin, heq_lin⟩ := coeff54_starlike_lim ‖a‖ ‖b‖ c lam α (norm_nonneg a)
    (norm_pos_iff.mpr hb) hc2ab
  obtain ⟨hs, hts⟩ := convOpFiveFour_weighted_tsum_le a b α hc hf
    (fun n ↦ (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α))
    (fun n ↦ mul_nonneg (by positivity) (weight_linear_pos hlam1 hα1 hcond n).le)
    (fun n ↦ by field_simp [show (n + 2 : ℝ) ≠ 0 by positivity])
    hs_lin (by rw [heq_lin]; linarith)
  exact isLambdaUpperConvex_of_tsum_le
    (isNormalizedAnalytic_convOpFiveFour hc' hf.isNormalizedAnalytic) hlam0 hlam1 hα1 hcond hs hts

/-- **Section 3 Theorem 3 (real version, conditional strip)**:
`convOpFiveFour a b c f ∈ IsLambdaUpperConvexPos lam α` for `0 ≤ a`, `0 < b`,
`2 * a + b + 1 < c`, `f ∈ IsDixitPalClass τ A B ∩ IsNonnegativeTaylor`. -/
theorem convOpFiveFour_isLambdaUpperConvexPos_lim {τ : ℂ} {a b c A B lam α : ℝ} {f : ℂ → ℂ}
    (ha : 0 ≤ a) (hb : 0 < b) (hc2ab : 2 * a + b + 1 < c) (hf : IsDixitPalClass τ A B f)
    (hfV : IsNonnegativeTaylor f) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hα1 : 1 < α)
    (hcond : (2 * α - 1) * (1 + lam) ≤ 2)
    (h : (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
        ((1 - α * lam) * (a / (c - a - b - 1)) *
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N,
                (coffeyJohnstonTermCut ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n).re) -
          (α - 1) *
            Filter.limUnder atTop
              (fun N : ℕ ↦
                ∑ n ∈ Finset.range N,
                  (coffeyJohnstonTermCut (a : ℂ) (b : ℂ) (c : ℂ) n).re)) ≤
      (α - 1) * ((1 - (A - B) * ‖τ‖) / ((A - B) * ‖τ‖))) :
    IsLambdaUpperConvexPos lam α (convOpFiveFour a b c f) :=
  have ha_n := norm_ofReal_of_nonneg ha
  have hb_n := norm_ofReal_of_nonneg hb.le
  isLambdaUpperConvexPos_iff.mpr
    ⟨convOpFiveFour_isLambdaUpperConvex_lim (a := (a : ℂ)) (b := (b : ℂ))
        (ofReal_ne_zero.mpr hb.ne') (by rwa [ha_n, hb_n]) hf hlam0 hlam1 hα1 hcond
        (by rwa [ha_n, hb_n]),
      isNonnegativeTaylor_convOpFiveFour ha hb.le (by linarith) hfV⟩

/-- **Section 3 Corollary 3 (`λ = 0`, conditional strip)**: Coffey–Johnston partial-sum condition
for `convOpFiveFour a b c f ∈ IsUpperConvexOfOrder α` on `2 * ‖a‖ + ‖b‖ + 1 < c`. -/
theorem convOpFiveFour_isUpperConvexOfOrder_lim {a b τ : ℂ} {c A B α : ℝ} {f : ℂ → ℂ}
    (hb : b ≠ 0) (hc2ab : 2 * ‖a‖ + ‖b‖ + 1 < c) (hf : IsDixitPalClass τ A B f) (hα1 : 1 < α)
    (hα43 : α ≤ 4 / 3)
    (h : (coffeyJohnstonPrefactor (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ)).re *
        ((‖a‖ / (c - ‖a‖ - ‖b‖ - 1)) *
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N,
                (coffeyJohnstonTermCut ((‖a‖ : ℂ) + 1) ((‖b‖ : ℂ) + 4) ((c : ℂ) + 4) n).re) -
          (α - 1) *
            Filter.limUnder atTop
              (fun N : ℕ ↦
                ∑ n ∈ Finset.range N,
                  (coffeyJohnstonTermCut (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ) n).re)) ≤
      (α - 1) * ((1 - (A - B) * ‖τ‖) / ((A - B) * ‖τ‖))) :
    IsUpperConvexOfOrder α (convOpFiveFour a b c f) :=
  isLambdaUpperConvex_zero_iff.mp
    (convOpFiveFour_isLambdaUpperConvex_lim hb hc2ab hf le_rfl zero_lt_one hα1 (by linarith)
      (by simpa using h))

/-- **Section 3 Corollary 3 (`λ = 0`, real version, conditional strip)**:
`convOpFiveFour a b c f ∈ IsUpperConvexOfOrder α ∩ IsNonnegativeTaylor`
(`0 ≤ a, 0 < b, 2 * a + b + 1 < c`). -/
theorem convOpFiveFour_isUpperConvexOfOrder_pos_lim {τ : ℂ} {a b c A B α : ℝ} {f : ℂ → ℂ}
    (ha : 0 ≤ a) (hb : 0 < b) (hc2ab : 2 * a + b + 1 < c) (hf : IsDixitPalClass τ A B f)
    (hfV : IsNonnegativeTaylor f) (hα1 : 1 < α) (hα43 : α ≤ 4 / 3)
    (h : (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
        ((a / (c - a - b - 1)) *
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N,
                (coffeyJohnstonTermCut ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n).re) -
          (α - 1) *
            Filter.limUnder atTop
              (fun N : ℕ ↦
                ∑ n ∈ Finset.range N,
                  (coffeyJohnstonTermCut (a : ℂ) (b : ℂ) (c : ℂ) n).re)) ≤
      (α - 1) * ((1 - (A - B) * ‖τ‖) / ((A - B) * ‖τ‖))) :
    IsUpperConvexOfOrder α (convOpFiveFour a b c f) ∧
      IsNonnegativeTaylor (convOpFiveFour a b c f) := by
  have hpos := convOpFiveFour_isLambdaUpperConvexPos_lim ha hb hc2ab hf hfV le_rfl zero_lt_one
    hα1 (by linarith : (2 * α - 1) * (1 + 0) ≤ 2) (by simpa using h)
  rw [isLambdaUpperConvexPos_iff, isLambdaUpperConvex_zero_iff] at hpos
  exact hpos

/-- **Section 3 Theorem 4 (`chp5thm4eqn0`, conditional strip)**: Coffey–Johnston partial-sum
condition for `convOpFiveFour a b c f ∈ IsLambdaUpperStarlike lam α` under `‖a‖ ≠ 1`,
`4 < ‖b‖`, `‖a‖ + ‖b‖ < c`, and `2 * ‖a‖ + ‖b‖ - 1 < c`. -/
theorem convOpFiveFour_isLambdaUpperStarlike_lim {a b τ : ℂ} {c A B lam α : ℝ} {f : ℂ → ℂ}
    (ha1 : ‖a‖ ≠ 1) (hb4 : 4 < ‖b‖) (hcab : ‖a‖ + ‖b‖ < c) (hc2ab : 2 * ‖a‖ + ‖b‖ - 1 < c)
    (hf : IsDixitPalClass τ A B f) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hα1 : 1 < α)
    (hcond : (2 * α - 1) * (1 + lam) ≤ 2)
    (h : (1 - α * lam) * ((coffeyJohnstonPrefactor (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ)).re *
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N,
                (coffeyJohnstonTermCut (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ) n).re)) -
        α * (1 - lam) *
          ((coffeyJohnstonPrefactor (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ)).re *
            ((c - ‖a‖ - ‖b‖) / (‖a‖ - 1)) *
            Filter.limUnder atTop
              (fun N : ℕ ↦
                ∑ n ∈ Finset.range N,
                  (coffeyJohnstonTermCut ((‖a‖ : ℂ) - 1) ((‖b‖ : ℂ) - 4) ((c : ℂ) - 4) n).re) -
            ((c - 4) * (c - 3) * (c - 2) * (c - 1)) /
              ((‖a‖ - 1) * ((‖b‖ - 4) * (‖b‖ - 3) * (‖b‖ - 2) * (‖b‖ - 1)))) ≤
      (α - 1) * ((1 - (A - B) * ‖τ‖) / ((A - B) * ‖τ‖))) :
    IsLambdaUpperStarlike lam α (convOpFiveFour a b c f) := by
  have hc : 0 < c := by linarith [norm_nonneg a, norm_nonneg b]
  have hc' := add_natCast_ne_zero_of_re_pos (by simpa using hc : 0 < (c : ℂ).re)
  obtain ⟨hs_div, heq_div⟩ := coeff54_div_succ_starlike_lim ‖a‖ ‖b‖ c lam α (norm_nonneg a)
    ha1 hb4 hcab hc2ab
  obtain ⟨hs, hts⟩ := convOpFiveFour_weighted_tsum_le a b α hc hf
    (fun n ↦ (n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α)
    (fun n ↦ (weight_linear_pos hlam1 hα1 hcond n).le) (fun _ ↦ rfl) hs_div
    (by rw [heq_div]; linarith)
  exact isLambdaUpperStarlike_of_tsum_le
    (isNormalizedAnalytic_convOpFiveFour hc' hf.isNormalizedAnalytic) hlam0 hlam1 hα1 hcond hs hts

/-- **Section 3 Theorem 4 (real version, conditional strip)**:
`convOpFiveFour a b c f ∈ IsLambdaUpperStarlikePos lam α` for `0 ≤ a, a ≠ 1, 4 < b, a + b < c`,
`2 * a + b - 1 < c`, and `f ∈ IsDixitPalClass τ A B ∩ IsNonnegativeTaylor`. -/
theorem convOpFiveFour_isLambdaUpperStarlikePos_lim {τ : ℂ} {a b c A B lam α : ℝ} {f : ℂ → ℂ}
    (ha : 0 ≤ a) (ha1 : a ≠ 1) (hb4 : 4 < b) (hcab : a + b < c) (hc2ab : 2 * a + b - 1 < c)
    (hf : IsDixitPalClass τ A B f) (hfV : IsNonnegativeTaylor f) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) (hα1 : 1 < α) (hcond : (2 * α - 1) * (1 + lam) ≤ 2)
    (h : (1 - α * lam) * ((coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N,
                (coffeyJohnstonTermCut (a : ℂ) (b : ℂ) (c : ℂ) n).re)) -
        α * (1 - lam) *
          ((coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re * ((c - a - b) / (a - 1)) *
            Filter.limUnder atTop
              (fun N : ℕ ↦
                ∑ n ∈ Finset.range N,
                  (coffeyJohnstonTermCut ((a : ℂ) - 1) ((b : ℂ) - 4) ((c : ℂ) - 4) n).re) -
            ((c - 4) * (c - 3) * (c - 2) * (c - 1)) /
              ((a - 1) * ((b - 4) * (b - 3) * (b - 2) * (b - 1)))) ≤
      (α - 1) * ((1 - (A - B) * ‖τ‖) / ((A - B) * ‖τ‖))) :
    IsLambdaUpperStarlikePos lam α (convOpFiveFour a b c f) :=
  have ha_n := norm_ofReal_of_nonneg ha
  have hb_n := norm_ofReal_of_nonneg (by linarith : 0 ≤ b)
  isLambdaUpperStarlikePos_iff.mpr
    ⟨convOpFiveFour_isLambdaUpperStarlike_lim (a := (a : ℂ)) (b := (b : ℂ))
        (by rwa [ha_n]) (by rwa [hb_n]) (by rwa [ha_n, hb_n]) (by rwa [ha_n, hb_n])
        hf hlam0 hlam1 hα1 hcond (by rwa [ha_n, hb_n]),
      isNonnegativeTaylor_convOpFiveFour ha (by linarith) (by linarith) hfV⟩

/-- **Section 3 Corollary 4 (`λ = 0`, conditional strip)**: Coffey–Johnston partial-sum condition
for `convOpFiveFour a b c f ∈ IsUpperStarlikeOfOrder α` under `‖a‖ ≠ 1, 4 < ‖b‖, ‖a‖ + ‖b‖ < c`,
`2 * ‖a‖ + ‖b‖ - 1 < c`. -/
theorem convOpFiveFour_isUpperStarlikeOfOrder_lim {a b τ : ℂ} {c A B α : ℝ} {f : ℂ → ℂ}
    (ha1 : ‖a‖ ≠ 1) (hb4 : 4 < ‖b‖) (hcab : ‖a‖ + ‖b‖ < c) (hc2ab : 2 * ‖a‖ + ‖b‖ - 1 < c)
    (hf : IsDixitPalClass τ A B f) (hα1 : 1 < α) (hα43 : α ≤ 4 / 3)
    (h : ((coffeyJohnstonPrefactor (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ)).re *
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N,
                (coffeyJohnstonTermCut (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ) n).re)) -
        α *
          ((coffeyJohnstonPrefactor (‖a‖ : ℂ) (‖b‖ : ℂ) (c : ℂ)).re *
            ((c - ‖a‖ - ‖b‖) / (‖a‖ - 1)) *
            Filter.limUnder atTop
              (fun N : ℕ ↦
                ∑ n ∈ Finset.range N,
                  (coffeyJohnstonTermCut ((‖a‖ : ℂ) - 1) ((‖b‖ : ℂ) - 4) ((c : ℂ) - 4) n).re) -
            ((c - 4) * (c - 3) * (c - 2) * (c - 1)) /
              ((‖a‖ - 1) * ((‖b‖ - 4) * (‖b‖ - 3) * (‖b‖ - 2) * (‖b‖ - 1)))) ≤
      (α - 1) * ((1 - (A - B) * ‖τ‖) / ((A - B) * ‖τ‖))) :
    IsUpperStarlikeOfOrder α (convOpFiveFour a b c f) :=
  isLambdaUpperStarlike_zero_iff.mp
    (convOpFiveFour_isLambdaUpperStarlike_lim ha1 hb4 hcab hc2ab hf le_rfl zero_lt_one hα1
      (by linarith) (by simpa using h))

/-- **Section 3 Corollary 4 (`λ = 0`, real version, conditional strip)**:
`convOpFiveFour a b c f ∈ IsUpperStarlikeOfOrder α ∩ IsNonnegativeTaylor`
(`0 ≤ a, a ≠ 1, 4 < b, a + b < c, 2 * a + b - 1 < c`). -/
theorem convOpFiveFour_isUpperStarlikeOfOrder_pos_lim {τ : ℂ} {a b c A B α : ℝ} {f : ℂ → ℂ}
    (ha : 0 ≤ a) (ha1 : a ≠ 1) (hb4 : 4 < b) (hcab : a + b < c) (hc2ab : 2 * a + b - 1 < c)
    (hf : IsDixitPalClass τ A B f) (hfV : IsNonnegativeTaylor f) (hα1 : 1 < α)
    (hα43 : α ≤ 4 / 3)
    (h : ((coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N,
                (coffeyJohnstonTermCut (a : ℂ) (b : ℂ) (c : ℂ) n).re)) -
        α *
          ((coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re * ((c - a - b) / (a - 1)) *
            Filter.limUnder atTop
              (fun N : ℕ ↦
                ∑ n ∈ Finset.range N,
                  (coffeyJohnstonTermCut ((a : ℂ) - 1) ((b : ℂ) - 4) ((c : ℂ) - 4) n).re) -
            ((c - 4) * (c - 3) * (c - 2) * (c - 1)) /
              ((a - 1) * ((b - 4) * (b - 3) * (b - 2) * (b - 1)))) ≤
      (α - 1) * ((1 - (A - B) * ‖τ‖) / ((A - B) * ‖τ‖))) :
    IsUpperStarlikeOfOrder α (convOpFiveFour a b c f) ∧
      IsNonnegativeTaylor (convOpFiveFour a b c f) := by
  have hpos := convOpFiveFour_isLambdaUpperStarlikePos_lim ha ha1 hb4 hcab hc2ab hf hfV le_rfl
    zero_lt_one hα1 (by linarith : (2 * α - 1) * (1 + 0) ≤ 2) (by simpa using h)
  rw [isLambdaUpperStarlikePos_iff, isLambdaUpperStarlike_zero_iff] at hpos
  exact hpos

/-- **Conditional-strip non-vacuity witness**: at `a = 2, b = 1, c = 7` (`2a + b + 1 = 6 < 7` and
`7 ≤ 2a + b + 2`, so `(c + 4) - 2(a + 1) - (b + 4) = 0 ∈ (-1, 0]` lies strictly inside the
conditional strip), `zSeriesFiveFour 2 1 7 ∈ IsLambdaUpperStarlikePos (1 / 10) (4 / 3)`. -/
theorem zSeriesFiveFour_conditional_strip_witness :
    ((2 : ℝ) * 2 + 1 + 1 < 7 ∧ (7 : ℝ) ≤ 2 * 2 + 1 + 2) ∧
      IsLambdaUpperStarlikePos (1 / 10) (4 / 3) (zSeriesFiveFour 2 1 7) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  have hpre : 0 < (coffeyJohnstonPrefactor (2 : ℂ) (1 : ℂ) (7 : ℂ)).re :=
    coffeyJohnstonPrefactor_re_pos (by norm_num) (by norm_num) (by norm_num)
  have he0 := seriesFiveFour_one_eq_coffeyJohnston_lim_real (a := 2) (b := 1) (c := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he1 := seriesFiveFour_one_eq_coffeyJohnston_lim_real (a := 3) (b := 5) (c := 11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heu0 := congrArg Complex.re
    (seriesFiveFour_one_eq_eulerIntegral5F4 (a := (2 : ℂ)) (b := 1) (c := 7)
      (by norm_num) (by norm_num) (by norm_num))
  have heu1 := congrArg Complex.re
    (seriesFiveFour_one_eq_eulerIntegral5F4 (a := (3 : ℂ)) (b := 5) (c := 11)
      (by norm_num) (by norm_num) (by norm_num))
  have hsh1 := congrArg Complex.re (coffeyJohnstonPrefactor_shift_one (a := (2 : ℂ))
    (b := 1) (c := 7) (by norm_num) (by norm_num) (by norm_num))
  have h1 : 1 ≤ (eulerIntegral5F4 (2 : ℂ) (1 : ℂ) (7 : ℂ)).re := by
    rw [← heu0]
    exact one_le_seriesFiveFour_one_re (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 := eulerIntegral5F4_re_le_gamma (a := 3) (b := 5) (c := 11)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [Real.Gamma_nat_eq_factorial, Nat.factorial] at h11
  norm_num at heu0 heu1 hsh1
  refine (zSeriesFiveFour_isLambdaUpperStarlikePos_iff_lim (a := 2) (b := 1) (c := 7)
    (lam := 1 / 10) (α := 4 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).mpr ((mul_le_mul_iff_of_pos_left hpre).mp ?_)
  simp only [ofReal_one, ofReal_ofNat] at he0 he1 ⊢
  have hmul : (coffeyJohnstonPrefactor 2 1 7).re * (2 / (7 - 2 - 1 - 1 : ℝ)) =
      (1 / 105 : ℝ) * (coffeyJohnstonPrefactor 3 5 11).re := by
    rw [show (7 - 2 - 1 - 1 : ℝ) = 3 by norm_num, ← hsh1]
  have h3511 : (fun N : ℕ ↦
        ∑ n ∈ Finset.range N, (coffeyJohnstonTermCut (2 + 1) (1 + 4) (7 + 4) n).re) =
      fun N : ℕ ↦ ∑ n ∈ Finset.range N, (coffeyJohnstonTermCut 3 5 11 n).re := by
    norm_num
  have hl : (coffeyJohnstonPrefactor 2 1 7).re * ((1 - (4 / 3 : ℝ) * (1 / 10)) *
      (2 / (7 - 2 - 1 - 1)) * Filter.limUnder atTop (fun N : ℕ ↦
        ∑ n ∈ Finset.range N, (coffeyJohnstonTermCut (2 + 1) (1 + 4) (7 + 4) n).re)) =
      (13 / 15 : ℝ) * ((1 / 105 : ℝ) * (eulerIntegral5F4 3 5 11).re) := by
    calc (coffeyJohnstonPrefactor 2 1 7).re * ((1 - (4 / 3 : ℝ) * (1 / 10)) *
          (2 / (7 - 2 - 1 - 1)) * Filter.limUnder atTop (fun N : ℕ ↦
            ∑ n ∈ Finset.range N, (coffeyJohnstonTermCut (2 + 1) (1 + 4) (7 + 4) n).re))
        = (1 - (4 / 3 : ℝ) * (1 / 10)) *
            (((coffeyJohnstonPrefactor 2 1 7).re * (2 / (7 - 2 - 1 - 1 : ℝ))) *
              Filter.limUnder atTop (fun N : ℕ ↦
                ∑ n ∈ Finset.range N,
                  (coffeyJohnstonTermCut (2 + 1) (1 + 4) (7 + 4) n).re)) := by ring
      _ = (13 / 15 : ℝ) * ((1 / 105 : ℝ) * ((coffeyJohnstonPrefactor 3 5 11).re *
            Filter.limUnder atTop (fun N : ℕ ↦
              ∑ n ∈ Finset.range N, (coffeyJohnstonTermCut 3 5 11 n).re))) := by
            rw [hmul, h3511]; ring
      _ = (13 / 15 : ℝ) * ((1 / 105 : ℝ) * (eulerIntegral5F4 3 5 11).re) := by
            rw [← he1, heu1]
  have hr : (coffeyJohnstonPrefactor 2 1 7).re * (((4 / 3 : ℝ) - 1) * Filter.limUnder atTop
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (coffeyJohnstonTermCut 2 1 7 n).re)) =
      (1 / 3 : ℝ) * (eulerIntegral5F4 2 1 7).re := by
    calc (coffeyJohnstonPrefactor 2 1 7).re * (((4 / 3 : ℝ) - 1) * Filter.limUnder atTop
          (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (coffeyJohnstonTermCut 2 1 7 n).re))
        = (1 / 3 : ℝ) * ((coffeyJohnstonPrefactor 2 1 7).re * Filter.limUnder atTop
            (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (coffeyJohnstonTermCut 2 1 7 n).re)) := by ring
      _ = (1 / 3 : ℝ) * (eulerIntegral5F4 2 1 7).re := by rw [← he0, heu0]
  rw [hl, hr]; linarith

end Papers.arxiv_2308_04165

end
