module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hemant Masal, Hemant Bhate, Subhash Kendre,
   "Ramanujan Theta Function Identities and Quadratic Numbers", arXiv:2301.08879,
   https://arxiv.org/abs/2301.08879v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08879.FunctionalIdentities

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Size-3 DFT Pochhammer Identity for Ramanujan Theta Functions

This module formalizes the repaired bilateral size-3 `q`-Pochhammer identity corresponding to
Lemma `r5` and Eqs. `3:1`–`3:2` of Section 4 of Masal, Bhate, and Kendre (`arXiv:2301.08879`),
valid for all `a, b, x : ℂ` with `‖a * b‖ < 1` without branch-cut restrictions.

## Main declarations

* `Papers.arxiv_2301_08879.ramanujanTheta_mul_exp_eq_tsum`: exponential phase shift identity
  `f(a e^w, b e^{-w}) = ∑' m : ℤ, a^{m(m+1)/2} b^{m(m-1)/2} e^{m w}`.
* `Papers.arxiv_2301_08879.r5_bilateral_exp_pair_norm_lt_one`: preservation of `‖a * b‖ < 1`
  under opposite exponential phase shifts.
* `Papers.arxiv_2301_08879.lemma_r5_theta_repaired`: repaired bilateral Ramanujan theta form
  of Eq. `3:2` with the corrected third argument `x / 3`.
* `Papers.arxiv_2301_08879.lemma_r5_repaired`: repaired bilateral size-3 `q`-Pochhammer
  identity with bilateral `ℤ` sums, the corrected sign `- 2 / (1 + √3)`, and `e^{± 2π i x / 3}`.
* `Papers.arxiv_2301_08879.lemma_r5_repaired_witness`: concrete non-vacuity check at
  `(a, b, x) = (1 / 2, 1 / 4, 0)`.

## Source correspondence

* Section 4 (`Ramanujan_Theta.tex`): Lemma `r5` (`lemma_r5_repaired`) and Eq. `3:2`
  (`lemma_r5_theta_repaired`).

## Formalization Notes

* Section 4, Lemma `r5` (`Ramanujan_Theta.tex`, lines 215–225, and Eqs. `3:1`–`3:2`): the source
  restricts the series to `m ≥ 0`, prints `- (-2 / (1 + √3))` on the third right-hand term, and
  writes `e^{± 2π i x}` instead of `e^{± 2π i x / 3}` in that term. Counterexamples to the
  unilateral and partial-fix formulations are proved in `Size3PochhammerCounterexamples`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2301_08879

private lemma sqrt_three_ne_zero_s3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'

private lemma one_add_sqrt_three_ne_zero_s3 : (1 + (Real.sqrt 3 : ℂ)) ≠ 0 := by
  have hpos : (0 : ℝ) < 1 + Real.sqrt 3 := by positivity
  exact_mod_cast hpos.ne'

private lemma tri_pos_sub_tri_neg_int (m : ℤ) :
    ((m * (m + 1) / 2).toNat : ℤ) - ((m * (m - 1) / 2).toNat : ℤ) = m := by
  have hm1 : 0 ≤ m * (m + 1) / 2 := Int.ediv_nonneg (by
    rcases le_or_gt 0 m with hm | hm
    · exact mul_nonneg hm (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos hm.le (by omega)) (by decide)
  have hm2 : 0 ≤ m * (m - 1) / 2 := Int.ediv_nonneg (by
    rcases le_or_gt 1 m with hm | hm
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)) (by decide)
  rw [Int.toNat_of_nonneg hm1, Int.toNat_of_nonneg hm2]
  refine Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0) ?_
  have h1 : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
    Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_succ_self m))
  have h2 : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
    Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_pred_self m))
  linarith

/-- Opposite exponential phase shifts in `ramanujanTheta`:
`f(a e^w, b e^{-w}) = ∑' m : ℤ, a^{m(m+1)/2} b^{m(m-1)/2} e^{m w}`. -/
theorem ramanujanTheta_mul_exp_eq_tsum (a b w : ℂ) :
    ramanujanTheta (a * Complex.exp w) (b * Complex.exp (-w)) =
      ∑' m : ℤ,
        a ^ (m * (m + 1) / 2).toNat * b ^ (m * (m - 1) / 2).toNat *
          Complex.exp ((m : ℂ) * w) := by
  rw [ramanujanTheta_def]
  refine tsum_congr fun m ↦ ?_
  rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hexp :
      Complex.exp (↑(m * (m + 1) / 2).toNat * w) *
          Complex.exp (↑(m * (m - 1) / 2).toNat * -w) =
        Complex.exp ((m : ℂ) * w) := by
    rw [← Complex.exp_add]
    congr 1
    have hdiff : ((m * (m + 1) / 2).toNat : ℂ) - ((m * (m - 1) / 2).toNat : ℂ) = (m : ℂ) := by
      exact_mod_cast tri_pos_sub_tri_neg_int m
    calc ↑(m * (m + 1) / 2).toNat * w + ↑(m * (m - 1) / 2).toNat * -w
        = (↑(m * (m + 1) / 2).toNat - ↑(m * (m - 1) / 2).toNat) * w := by ring
      _ = (m : ℂ) * w := by rw [hdiff]
  calc
    a ^ (m * (m + 1) / 2).toNat * Complex.exp (↑(m * (m + 1) / 2).toNat * w) *
        (b ^ (m * (m - 1) / 2).toNat * Complex.exp (↑(m * (m - 1) / 2).toNat * -w))
      = a ^ (m * (m + 1) / 2).toNat * b ^ (m * (m - 1) / 2).toNat *
          (Complex.exp (↑(m * (m + 1) / 2).toNat * w) *
            Complex.exp (↑(m * (m - 1) / 2).toNat * -w)) := by ring
    _ = a ^ (m * (m + 1) / 2).toNat * b ^ (m * (m - 1) / 2).toNat *
          Complex.exp ((m : ℂ) * w) := by rw [hexp]

/-- Opposite exponential phase shifts preserve the convergence condition `‖a * b‖ < 1`. -/
theorem r5_bilateral_exp_pair_norm_lt_one {a b : ℂ} (hab : ‖a * b‖ < 1) (w : ℂ) :
    ‖(a * Complex.exp w) * (b * Complex.exp (-w))‖ < 1 := by
  have heq : (a * Complex.exp w) * (b * Complex.exp (-w)) = a * b := by
    calc (a * Complex.exp w) * (b * Complex.exp (-w))
        = (a * b) * (Complex.exp w * Complex.exp (-w)) := by ring
      _ = (a * b) * Complex.exp (w + -w) := by rw [← Complex.exp_add]
      _ = a * b := by simp
  rwa [heq]

/-- Repaired bilateral Ramanujan theta form of the size-3 identity (corresponding to Eq. `3:2`
after rescaling `(a, b)` by ninth powers, with `ℤ` sums and `x / 3` in the third right-hand
term). -/
theorem lemma_r5_theta_repaired {a b : ℂ} (hab : ‖a * b‖ < 1) (x : ℂ) :
    (2 * (Real.sqrt 3 : ℂ) / (1 + Real.sqrt 3)) *
        ∑' m : ℤ,
          a ^ (3 * m * (3 * m + 1) / 2).toNat * b ^ (3 * m * (3 * m - 1) / 2).toNat *
            Complex.exp (2 * Real.pi * Complex.I * m * x) -
      (Real.sqrt 3 : ℂ) *
        ((∑' m : ℤ,
            a ^ ((3 * m + 1) * (3 * m + 2) / 2).toNat * b ^ (3 * m * (3 * m + 1) / 2).toNat *
              Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) + 1 / 3) * x)) +
          (∑' m : ℤ,
            a ^ (3 * m * (3 * m - 1) / 2).toNat * b ^ ((3 * m - 1) * (3 * m - 2) / 2).toNat *
              Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) - 1 / 3) * x))) =
      ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * (x + 1) / 3))
          (b * Complex.exp (-2 * Real.pi * Complex.I * (x + 1) / 3)) +
        ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * (x - 1) / 3))
          (b * Complex.exp (-2 * Real.pi * Complex.I * (x - 1) / 3)) -
        (2 / (1 + Real.sqrt 3) : ℂ) *
          ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * x / 3))
            (b * Complex.exp (-2 * Real.pi * Complex.I * x / 3)) := by
  let g : ℤ → ℂ := fun m ↦
    a ^ (m * (m + 1) / 2).toNat * b ^ (m * (m - 1) / 2).toNat *
      Complex.exp (2 * Real.pi * Complex.I * m * x / 3)
  have hg_eq (m : ℤ) :
      g m =
        (a * Complex.exp (2 * Real.pi * Complex.I * x / 3)) ^ (m * (m + 1) / 2).toNat *
          (b * Complex.exp (-2 * Real.pi * Complex.I * x / 3)) ^ (m * (m - 1) / 2).toNat := by
    dsimp [g]
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have hexp :
        Complex.exp (↑(m * (m + 1) / 2).toNat * (2 * Real.pi * Complex.I * x / 3)) *
            Complex.exp (↑(m * (m - 1) / 2).toNat * (-2 * Real.pi * Complex.I * x / 3)) =
          Complex.exp (2 * Real.pi * Complex.I * m * x / 3) := by
      rw [← Complex.exp_add]
      congr 1
      have hdiff : ((m * (m + 1) / 2).toNat : ℂ) - ((m * (m - 1) / 2).toNat : ℂ) = (m : ℂ) := by
        exact_mod_cast tri_pos_sub_tri_neg_int m
      have h1 :
          ↑(m * (m + 1) / 2).toNat * (2 * Real.pi * Complex.I * x / 3) +
              ↑(m * (m - 1) / 2).toNat * (-2 * Real.pi * Complex.I * x / 3) =
            (↑(m * (m + 1) / 2).toNat - ↑(m * (m - 1) / 2).toNat) *
              (2 * Real.pi * Complex.I * x / 3) := by
        ring
      rw [h1, hdiff]
      ring
    calc
      a ^ (m * (m + 1) / 2).toNat * b ^ (m * (m - 1) / 2).toNat *
          Complex.exp (2 * Real.pi * Complex.I * m * x / 3)
        = a ^ (m * (m + 1) / 2).toNat * b ^ (m * (m - 1) / 2).toNat *
            (Complex.exp (↑(m * (m + 1) / 2).toNat * (2 * Real.pi * Complex.I * x / 3)) *
              Complex.exp (↑(m * (m - 1) / 2).toNat * (-2 * Real.pi * Complex.I * x / 3))) := by
          rw [hexp]
      _ = a ^ (m * (m + 1) / 2).toNat *
            Complex.exp (↑(m * (m + 1) / 2).toNat * (2 * Real.pi * Complex.I * x / 3)) *
          (b ^ (m * (m - 1) / 2).toNat *
            Complex.exp (↑(m * (m - 1) / 2).toNat * (-2 * Real.pi * Complex.I * x / 3))) := by
          ring
  have hg_norm : Summable fun m : ℤ ↦ ‖g m‖ := by
    have hnorm := summable_norm_ramanujanTheta
      (r5_bilateral_exp_pair_norm_lt_one hab (2 * Real.pi * Complex.I * x / 3))
    refine hnorm.congr fun m ↦ ?_
    have hneg : -(2 * Real.pi * Complex.I * x / 3) = -2 * Real.pi * Complex.I * x / 3 := by ring
    rw [hneg, ← hg_eq m]
  have heig : dftMatrix 3 *ᵥ matveevVec 3 g 0 = matveevVec 3 g 0 := by
    simpa using matveev_dft_eigenvector (by decide : 0 < 3) hg_norm 0
  obtain ⟨_, hv01⟩ := dftMatrix_three_eigenvector_relations heig
  have htsum_pos_mul :
      ∑' m : ℤ, g m * Complex.exp (2 * Real.pi * Complex.I * m * ((1 : ℕ) : ℂ) / 3) =
        ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * (x + 1) / 3))
          (b * Complex.exp (-2 * Real.pi * Complex.I * (x + 1) / 3)) := by
    have hneg : -(2 * Real.pi * Complex.I * (x + 1) / 3) =
        -2 * Real.pi * Complex.I * (x + 1) / 3 := by ring
    rw [← hneg, ramanujanTheta_mul_exp_eq_tsum]
    refine tsum_congr fun m ↦ ?_
    dsimp [g]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have htsum_neg_mul :
      ∑' m : ℤ, g (-m) * Complex.exp (2 * Real.pi * Complex.I * m * ((1 : ℕ) : ℂ) / 3) =
        ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * (x - 1) / 3))
          (b * Complex.exp (-2 * Real.pi * Complex.I * (x - 1) / 3)) := by
    have hneg : -(2 * Real.pi * Complex.I * (x - 1) / 3) =
        -2 * Real.pi * Complex.I * (x - 1) / 3 := by ring
    rw [← hneg, ← (Equiv.neg ℤ).tsum_eq, ramanujanTheta_mul_exp_eq_tsum]
    refine tsum_congr fun m ↦ ?_
    simp only [Equiv.neg_apply, neg_neg]
    dsimp [g]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have htsum_zero :
      ∑' m : ℤ, g m =
        ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * x / 3))
          (b * Complex.exp (-2 * Real.pi * Complex.I * x / 3)) := by
    have hneg : -(2 * Real.pi * Complex.I * x / 3) = -2 * Real.pi * Complex.I * x / 3 := by ring
    rw [← hneg, ramanujanTheta_mul_exp_eq_tsum]
    refine tsum_congr fun m ↦ ?_
    dsimp [g]
    congr 2
    ring
  have hv0 :
      matveevVec 3 g 0 0 =
        2 * (∑' m : ℤ, g (m * 3)) + (2 / (Real.sqrt 3 : ℂ)) * (∑' m : ℤ, g m) := by
    rw [matveevVec_apply]
    simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat, add_zero, sub_zero, zpow_zero,
      one_mul, mul_zero, zero_div, Complex.exp_zero, mul_one]
    have hg0 : Summable fun m : ℤ ↦ g (m * 3) := by
      simpa using summable_comp_affine_int hg_norm (by decide : 0 < 3) 0
    have hgn : Summable g := hg_norm.of_norm
    have hgn_neg : Summable fun m : ℤ ↦ g (-m) := hgn.comp_injective neg_injective
    rw [hg0.tsum_add hg0, ← two_mul, hgn.tsum_add hgn_neg, tsum_comp_neg g, ← two_mul]
    ring
  have hv1 :
      matveevVec 3 g 0 1 =
        ((∑' m : ℤ, g (m * 3 + 1)) + (∑' m : ℤ, g (m * 3 - 1))) +
          (1 / (Real.sqrt 3 : ℂ)) *
            ((∑' m : ℤ, g m * Complex.exp (2 * Real.pi * Complex.I * m * ((1 : ℕ) : ℂ) / 3)) +
              (∑' m : ℤ,
                g (-m) * Complex.exp (2 * Real.pi * Complex.I * m * ((1 : ℕ) : ℂ) / 3))) := by
    rw [matveevVec_apply]
    simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat, zpow_zero, one_mul]
    have hg1 : Summable fun m : ℤ ↦ g (m * 3 + 1) :=
      summable_comp_affine_int hg_norm (by decide : 0 < 3) 1
    have hg2 : Summable fun m : ℤ ↦ g (m * 3 - 1) := by
      simpa [sub_eq_add_neg] using summable_comp_affine_int hg_norm (by decide : 0 < 3) (-1)
    have hexp_norm (m : ℤ) :
        ‖Complex.exp (2 * Real.pi * Complex.I * m * (1 : ℂ) / 3)‖ = 1 := by
      have hcoe :
          2 * Real.pi * Complex.I * m * (1 : ℂ) / 3 =
            (((2 * Real.pi * m / 3 : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hcoe, Complex.norm_exp_ofReal_mul_I]
    have hs3_pos :
        Summable fun m : ℤ ↦ g m * Complex.exp (2 * Real.pi * Complex.I * m * (1 : ℂ) / 3) :=
      .of_norm_bounded hg_norm fun m ↦ by rw [norm_mul, hexp_norm, mul_one]
    have hs3_neg :
        Summable fun m : ℤ ↦
          g (-m) * Complex.exp (2 * Real.pi * Complex.I * m * (1 : ℂ) / 3) :=
      .of_norm_bounded (hg_norm.comp_injective neg_injective) fun m ↦ by
        rw [norm_mul, hexp_norm, mul_one]; exact le_rfl
    have hadd_term (m : ℤ) :
        (g m + g (-m)) * Complex.exp (2 * Real.pi * Complex.I * m * (1 : ℂ) / 3) =
          g m * Complex.exp (2 * Real.pi * Complex.I * m * (1 : ℂ) / 3) +
            g (-m) * Complex.exp (2 * Real.pi * Complex.I * m * (1 : ℂ) / 3) := by
      ring
    simp_rw [hadd_term]
    rw [hg1.tsum_add hg2, hs3_pos.tsum_add hs3_neg]
  rw [hv0, hv1, htsum_zero, htsum_pos_mul, htsum_neg_mul] at hv01
  have hsum_0 :
      (∑' m : ℤ, g (m * 3)) =
        ∑' m : ℤ,
          a ^ (3 * m * (3 * m + 1) / 2).toNat * b ^ (3 * m * (3 * m - 1) / 2).toNat *
            Complex.exp (2 * Real.pi * Complex.I * m * x) := by
    refine tsum_congr fun m ↦ ?_
    dsimp [g]
    have h1 : m * 3 * (m * 3 + 1) / 2 = 3 * m * (3 * m + 1) / 2 := by congr 1; ring
    have h2 : m * 3 * (m * 3 - 1) / 2 = 3 * m * (3 * m - 1) / 2 := by congr 1; ring
    have h3 :
        2 * Real.pi * Complex.I * ((m * 3 : ℤ) : ℂ) * x / 3 =
          2 * Real.pi * Complex.I * m * x := by
      push_cast; ring
    rw [h1, h2, h3]
  have hsum_1 :
      (∑' m : ℤ, g (m * 3 + 1)) =
        ∑' m : ℤ,
          a ^ ((3 * m + 1) * (3 * m + 2) / 2).toNat * b ^ (3 * m * (3 * m + 1) / 2).toNat *
            Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) + 1 / 3) * x) := by
    refine tsum_congr fun m ↦ ?_
    dsimp [g]
    have h1 : (m * 3 + 1) * (m * 3 + 1 + 1) / 2 = (3 * m + 1) * (3 * m + 2) / 2 := by
      congr 1; ring
    have h2 : (m * 3 + 1) * (m * 3 + 1 - 1) / 2 = 3 * m * (3 * m + 1) / 2 := by
      congr 1; ring
    have h3 :
        2 * Real.pi * Complex.I * ((m * 3 + 1 : ℤ) : ℂ) * x / 3 =
          2 * Real.pi * Complex.I * ((m : ℂ) + 1 / 3) * x := by
      push_cast; ring
    rw [h1, h2, h3]
  have hsum_2 :
      (∑' m : ℤ, g (m * 3 - 1)) =
        ∑' m : ℤ,
          a ^ (3 * m * (3 * m - 1) / 2).toNat * b ^ ((3 * m - 1) * (3 * m - 2) / 2).toNat *
            Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) - 1 / 3) * x) := by
    refine tsum_congr fun m ↦ ?_
    dsimp [g]
    have h1 : (m * 3 - 1) * (m * 3 - 1 + 1) / 2 = 3 * m * (3 * m - 1) / 2 := by
      congr 1; ring
    have h2 : (m * 3 - 1) * (m * 3 - 1 - 1) / 2 = (3 * m - 1) * (3 * m - 2) / 2 := by
      congr 1; ring
    have h3 :
        2 * Real.pi * Complex.I * ((m * 3 - 1 : ℤ) : ℂ) * x / 3 =
          2 * Real.pi * Complex.I * ((m : ℂ) - 1 / 3) * x := by
      push_cast; ring
    rw [h1, h2, h3]
  rw [hsum_0, hsum_1, hsum_2] at hv01
  have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt_three_ne_zero_s3
  have hd : (1 + (Real.sqrt 3 : ℂ)) ≠ 0 := one_add_sqrt_three_ne_zero_s3
  refine mul_left_cancel₀ hd ?_
  calc (1 + (Real.sqrt 3 : ℂ)) *
          ((2 * (Real.sqrt 3 : ℂ) / (1 + Real.sqrt 3)) *
              ∑' m : ℤ,
                a ^ (3 * m * (3 * m + 1) / 2).toNat * b ^ (3 * m * (3 * m - 1) / 2).toNat *
                  Complex.exp (2 * Real.pi * Complex.I * m * x) -
            (Real.sqrt 3 : ℂ) *
              ((∑' m : ℤ,
                  a ^ ((3 * m + 1) * (3 * m + 2) / 2).toNat * b ^ (3 * m * (3 * m + 1) / 2).toNat *
                    Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) + 1 / 3) * x)) +
                (∑' m : ℤ,
                  a ^ (3 * m * (3 * m - 1) / 2).toNat * b ^ ((3 * m - 1) * (3 * m - 2) / 2).toNat *
                    Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) - 1 / 3) * x))))
      = 2 * (Real.sqrt 3 : ℂ) *
            ∑' m : ℤ,
              a ^ (3 * m * (3 * m + 1) / 2).toNat * b ^ (3 * m * (3 * m - 1) / 2).toNat *
                Complex.exp (2 * Real.pi * Complex.I * m * x) -
          (1 + (Real.sqrt 3 : ℂ)) * (Real.sqrt 3 : ℂ) *
            ((∑' m : ℤ,
                a ^ ((3 * m + 1) * (3 * m + 2) / 2).toNat * b ^ (3 * m * (3 * m + 1) / 2).toNat *
                  Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) + 1 / 3) * x)) +
              (∑' m : ℤ,
                a ^ (3 * m * (3 * m - 1) / 2).toNat * b ^ ((3 * m - 1) * (3 * m - 2) / 2).toNat *
                  Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) - 1 / 3) * x))) := by
        rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hd, ← mul_assoc]
    _ = (1 + (Real.sqrt 3 : ℂ)) *
          (ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * (x + 1) / 3))
              (b * Complex.exp (-2 * Real.pi * Complex.I * (x + 1) / 3)) +
            ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * (x - 1) / 3))
              (b * Complex.exp (-2 * Real.pi * Complex.I * (x - 1) / 3))) -
          2 * ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * x / 3))
            (b * Complex.exp (-2 * Real.pi * Complex.I * x / 3)) := by
        have hv' := congrArg (fun z : ℂ ↦ (Real.sqrt 3 : ℂ) * z) hv01
        have hc1 :
            (Real.sqrt 3 : ℂ) *
                ((2 / (Real.sqrt 3 : ℂ)) *
                  ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * x / 3))
                    (b * Complex.exp (-2 * Real.pi * Complex.I * x / 3))) =
              2 *
                ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * x / 3))
                  (b * Complex.exp (-2 * Real.pi * Complex.I * x / 3)) := by
          calc (Real.sqrt 3 : ℂ) *
                ((2 / (Real.sqrt 3 : ℂ)) *
                  ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * x / 3))
                    (b * Complex.exp (-2 * Real.pi * Complex.I * x / 3)))
              = ((2 / (Real.sqrt 3 : ℂ)) * (Real.sqrt 3 : ℂ)) *
                  ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * x / 3))
                    (b * Complex.exp (-2 * Real.pi * Complex.I * x / 3)) := by ring
            _ = 2 *
                  ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * x / 3))
                    (b * Complex.exp (-2 * Real.pi * Complex.I * x / 3)) := by
                rw [div_mul_cancel₀ _ hs3]
        have hc2 :
            (Real.sqrt 3 : ℂ) *
                ((1 + (Real.sqrt 3 : ℂ)) *
                  ((1 / (Real.sqrt 3 : ℂ)) *
                    (ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * (x + 1) / 3))
                        (b * Complex.exp (-2 * Real.pi * Complex.I * (x + 1) / 3)) +
                      ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * (x - 1) / 3))
                        (b * Complex.exp (-2 * Real.pi * Complex.I * (x - 1) / 3))))) =
              (1 + (Real.sqrt 3 : ℂ)) *
                (ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * (x + 1) / 3))
                    (b * Complex.exp (-2 * Real.pi * Complex.I * (x + 1) / 3)) +
                  ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * (x - 1) / 3))
                    (b * Complex.exp (-2 * Real.pi * Complex.I * (x - 1) / 3))) := by
          calc (Real.sqrt 3 : ℂ) *
                ((1 + (Real.sqrt 3 : ℂ)) *
                  ((1 / (Real.sqrt 3 : ℂ)) *
                    (ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * (x + 1) / 3))
                        (b * Complex.exp (-2 * Real.pi * Complex.I * (x + 1) / 3)) +
                      ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * (x - 1) / 3))
                        (b * Complex.exp (-2 * Real.pi * Complex.I * (x - 1) / 3)))))
              = (1 + (Real.sqrt 3 : ℂ)) * (((1 / (Real.sqrt 3 : ℂ)) * (Real.sqrt 3 : ℂ)) *
                  (ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * (x + 1) / 3))
                      (b * Complex.exp (-2 * Real.pi * Complex.I * (x + 1) / 3)) +
                    ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * (x - 1) / 3))
                      (b * Complex.exp (-2 * Real.pi * Complex.I * (x - 1) / 3)))) := by ring
            _ = (1 + (Real.sqrt 3 : ℂ)) *
                  (ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * (x + 1) / 3))
                      (b * Complex.exp (-2 * Real.pi * Complex.I * (x + 1) / 3)) +
                    ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * (x - 1) / 3))
                      (b * Complex.exp (-2 * Real.pi * Complex.I * (x - 1) / 3))) := by
                rw [div_mul_cancel₀ _ hs3, one_mul]
        rw [mul_add, hc1, mul_add, mul_add, hc2] at hv'
        linear_combination hv'
    _ = (1 + (Real.sqrt 3 : ℂ)) *
          (ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * (x + 1) / 3))
              (b * Complex.exp (-2 * Real.pi * Complex.I * (x + 1) / 3)) +
            ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * (x - 1) / 3))
              (b * Complex.exp (-2 * Real.pi * Complex.I * (x - 1) / 3)) -
            (2 / (1 + Real.sqrt 3) : ℂ) *
              ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * x / 3))
                (b * Complex.exp (-2 * Real.pi * Complex.I * x / 3))) := by
        have hc3 :
            (1 + (Real.sqrt 3 : ℂ)) *
                ((2 / (1 + Real.sqrt 3) : ℂ) *
                  ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * x / 3))
                    (b * Complex.exp (-2 * Real.pi * Complex.I * x / 3))) =
              2 *
                ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * x / 3))
                  (b * Complex.exp (-2 * Real.pi * Complex.I * x / 3)) := by
          calc (1 + (Real.sqrt 3 : ℂ)) *
                ((2 / (1 + Real.sqrt 3) : ℂ) *
                  ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * x / 3))
                    (b * Complex.exp (-2 * Real.pi * Complex.I * x / 3)))
              = ((2 / (1 + Real.sqrt 3) : ℂ) * (1 + (Real.sqrt 3 : ℂ))) *
                  ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * x / 3))
                    (b * Complex.exp (-2 * Real.pi * Complex.I * x / 3)) := by ring
            _ = 2 *
                  ramanujanTheta (a * Complex.exp (2 * Real.pi * Complex.I * x / 3))
                    (b * Complex.exp (-2 * Real.pi * Complex.I * x / 3)) := by
                rw [div_mul_cancel₀ _ hd]
        linear_combination hc3

/-- Repaired bilateral size-3 `q`-Pochhammer identity for all `a, b, x : ℂ` with `‖a * b‖ < 1`
(no branch-cut restrictions). -/
theorem lemma_r5_repaired {a b : ℂ} (hab : ‖a * b‖ < 1) (x : ℂ) :
    (2 * (Real.sqrt 3 : ℂ) / (1 + Real.sqrt 3)) *
        ∑' m : ℤ,
          a ^ (3 * m * (3 * m + 1) / 2).toNat * b ^ (3 * m * (3 * m - 1) / 2).toNat *
            Complex.exp (2 * Real.pi * Complex.I * m * x) -
      (Real.sqrt 3 : ℂ) *
        ((∑' m : ℤ,
            a ^ ((3 * m + 1) * (3 * m + 2) / 2).toNat * b ^ (3 * m * (3 * m + 1) / 2).toNat *
              Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) + 1 / 3) * x)) +
          (∑' m : ℤ,
            a ^ (3 * m * (3 * m - 1) / 2).toNat * b ^ ((3 * m - 1) * (3 * m - 2) / 2).toNat *
              Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) - 1 / 3) * x))) =
      TauCeti.qPochhammerInf (a * b) (a * b) *
          TauCeti.qPochhammerInf
            (-a * Complex.exp (2 * Real.pi * Complex.I * (x + 1) / 3)) (a * b) *
          TauCeti.qPochhammerInf
            (-b * Complex.exp (-2 * Real.pi * Complex.I * (x + 1) / 3)) (a * b) +
        TauCeti.qPochhammerInf (a * b) (a * b) *
          TauCeti.qPochhammerInf
            (-a * Complex.exp (2 * Real.pi * Complex.I * (x - 1) / 3)) (a * b) *
          TauCeti.qPochhammerInf
            (-b * Complex.exp (-2 * Real.pi * Complex.I * (x - 1) / 3)) (a * b) -
        (2 / (1 + Real.sqrt 3) : ℂ) *
          (TauCeti.qPochhammerInf (a * b) (a * b) *
            TauCeti.qPochhammerInf (-a * Complex.exp (2 * Real.pi * Complex.I * x / 3)) (a * b) *
            TauCeti.qPochhammerInf
              (-b * Complex.exp (-2 * Real.pi * Complex.I * x / 3)) (a * b)) := by
  have htheta := lemma_r5_theta_repaired hab x
  have hpair (w : ℂ) : (a * Complex.exp w) * (b * Complex.exp (-w)) = a * b := by
    calc (a * Complex.exp w) * (b * Complex.exp (-w))
        = (a * b) * (Complex.exp w * Complex.exp (-w)) := by ring
      _ = (a * b) * Complex.exp (w + -w) := by rw [← Complex.exp_add]
      _ = a * b := by simp
  have jtp1 := ramanujanTheta_eq_qPochhammerInf
    (r5_bilateral_exp_pair_norm_lt_one hab (2 * Real.pi * Complex.I * (x + 1) / 3))
  have jtp2 := ramanujanTheta_eq_qPochhammerInf
    (r5_bilateral_exp_pair_norm_lt_one hab (2 * Real.pi * Complex.I * (x - 1) / 3))
  have jtp3 := ramanujanTheta_eq_qPochhammerInf
    (r5_bilateral_exp_pair_norm_lt_one hab (2 * Real.pi * Complex.I * x / 3))
  have hneg1 :
      -(2 * Real.pi * Complex.I * (x + 1) / 3) = -2 * Real.pi * Complex.I * (x + 1) / 3 := by
    ring
  have hneg2 :
      -(2 * Real.pi * Complex.I * (x - 1) / 3) = -2 * Real.pi * Complex.I * (x - 1) / 3 := by
    ring
  have hneg3 : -(2 * Real.pi * Complex.I * x / 3) = -2 * Real.pi * Complex.I * x / 3 := by ring
  rw [hpair, hneg1] at jtp1
  rw [hpair, hneg2] at jtp2
  rw [hpair, hneg3] at jtp3
  rw [htheta, jtp1, jtp2, jtp3]
  have hs1 : -(a * Complex.exp (2 * Real.pi * Complex.I * (x + 1) / 3)) =
      -a * Complex.exp (2 * Real.pi * Complex.I * (x + 1) / 3) := (neg_mul _ _).symm
  have hs2 : -(b * Complex.exp (-2 * Real.pi * Complex.I * (x + 1) / 3)) =
      -b * Complex.exp (-2 * Real.pi * Complex.I * (x + 1) / 3) := (neg_mul _ _).symm
  have hs3 : -(a * Complex.exp (2 * Real.pi * Complex.I * (x - 1) / 3)) =
      -a * Complex.exp (2 * Real.pi * Complex.I * (x - 1) / 3) := (neg_mul _ _).symm
  have hs4 : -(b * Complex.exp (-2 * Real.pi * Complex.I * (x - 1) / 3)) =
      -b * Complex.exp (-2 * Real.pi * Complex.I * (x - 1) / 3) := (neg_mul _ _).symm
  have hs5 : -(a * Complex.exp (2 * Real.pi * Complex.I * x / 3)) =
      -a * Complex.exp (2 * Real.pi * Complex.I * x / 3) := (neg_mul _ _).symm
  have hs6 : -(b * Complex.exp (-2 * Real.pi * Complex.I * x / 3)) =
      -b * Complex.exp (-2 * Real.pi * Complex.I * x / 3) := (neg_mul _ _).symm
  rw [hs1, hs2, hs3, hs4, hs5, hs6]
  ring

/-- Concrete non-vacuity specialization witness for `lemma_r5_repaired` at
`(a, b, x) = (1 / 2, 1 / 4, 0)`. -/
theorem lemma_r5_repaired_witness :
    ‖(1 / 2 : ℂ) * (1 / 4)‖ < 1 ∧
      (2 * (Real.sqrt 3 : ℂ) / (1 + Real.sqrt 3)) *
          ∑' m : ℤ,
            (1 / 2 : ℂ) ^ (3 * m * (3 * m + 1) / 2).toNat *
              (1 / 4 : ℂ) ^ (3 * m * (3 * m - 1) / 2).toNat -
        (Real.sqrt 3 : ℂ) *
          ((∑' m : ℤ,
              (1 / 2 : ℂ) ^ ((3 * m + 1) * (3 * m + 2) / 2).toNat *
                (1 / 4 : ℂ) ^ (3 * m * (3 * m + 1) / 2).toNat) +
            (∑' m : ℤ,
              (1 / 2 : ℂ) ^ (3 * m * (3 * m - 1) / 2).toNat *
                (1 / 4 : ℂ) ^ ((3 * m - 1) * (3 * m - 2) / 2).toNat)) =
        TauCeti.qPochhammerInf (1 / 8 : ℂ) (1 / 8) *
            TauCeti.qPochhammerInf
              (-(1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3)) (1 / 8) *
            TauCeti.qPochhammerInf
              (-(1 / 4 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I / 3)) (1 / 8) +
          TauCeti.qPochhammerInf (1 / 8 : ℂ) (1 / 8) *
            TauCeti.qPochhammerInf
              (-(1 / 2 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I / 3)) (1 / 8) *
            TauCeti.qPochhammerInf
              (-(1 / 4 : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3)) (1 / 8) -
          (2 / (1 + Real.sqrt 3) : ℂ) *
            (TauCeti.qPochhammerInf (1 / 8 : ℂ) (1 / 8) *
              TauCeti.qPochhammerInf (-(1 / 2 : ℂ)) (1 / 8) *
              TauCeti.qPochhammerInf (-(1 / 4 : ℂ)) (1 / 8)) := by
  have hab : ‖(1 / 2 : ℂ) * (1 / 4)‖ < 1 := by norm_num
  have h := lemma_r5_repaired hab 0
  simp only [mul_zero, Complex.exp_zero, mul_one, zero_add, zero_sub, mul_neg, neg_div,
    zero_div] at h
  have h18 : (1 / 2 : ℂ) * (1 / 4 : ℂ) = 1 / 8 := by norm_num
  have hneg_neg : -(-2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I / 3 := by ring
  have hneg_pos : -(2 * Real.pi * Complex.I / 3) = -2 * Real.pi * Complex.I / 3 := by ring
  rw [h18, hneg_neg, hneg_pos] at h
  exact ⟨hab, h⟩

end Papers.arxiv_2301_08879
