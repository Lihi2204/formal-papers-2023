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

public import Papers.arxiv_2301_08879.Size3PochhammerIdentity

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Counterexamples for the Stated Size-3 DFT Identity

This module constructs explicit compiling counterexamples to the un-repaired formulations of
Lemma `r5` and Eqs. `3:1`–`3:2` in Section 4 of Masal, Bhate, and Kendre (`arXiv:2301.08879`).

## Main declarations

* `Papers.arxiv_2301_08879.r5StatedLHS`, `Papers.arxiv_2301_08879.r5StatedRHS`: the exact
  stated left- and right-hand sides of Lemma `r5` with unilateral `ℕ` sums, sign `-(-2 / (1 + √3))`,
  and unscaled argument `e^{± 2π i x}` in the third term.
* `Papers.arxiv_2301_08879.r5_stated_counterexample`: explicit disproof at
  `(a, b, x) = (1 / 2, 1 / 2, 0)`.
* `Papers.arxiv_2301_08879.r5_partial_fix_counterexample`: explicit disproof at
  `(a, b, x) = (1 / 2, 1 / 4, 1)` showing that even with bilateral `ℤ` sums and the corrected sign
  `-2 / (1 + √3)`, replacing `e^{± 2π i x / 3}` by `e^{± 2π i x}` still fails.

## Source correspondence

* Section 4 (`Ramanujan_Theta.tex`): Lemma `r5` (lines 215–225) and Eqs. `3:1`–`3:2`
  (lines 281–308).

## Formalization Notes

* Section 4, Lemma `r5` and Eqs. `3:1`–`3:2`: unilateral `m ≥ 0` sums, double negative
  `- (-2 / (1 + √3))`, and `e^{± 2π i x}` instead of `e^{± 2π i x / 3}`. The repaired bilateral
  identity is proved in `Size3PochhammerIdentity`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2301_08879

/-- The stated left-hand side of the size-3 `q`-Pochhammer identity in the source paper, written
with unilateral natural-number sums `∑' m : ℕ` (guarding `(3m - 1)(3m - 2) / 2` over `ℤ` so that
`m = 0` yields exponent `1`). -/
noncomputable def r5StatedLHS (a b x : ℂ) : ℂ :=
  (2 * (Real.sqrt 3 : ℂ) / (1 + Real.sqrt 3)) *
      ∑' m : ℕ,
        a ^ (3 * m * (3 * m + 1) / 2) * b ^ (3 * m * (3 * m - 1) / 2) *
          Complex.exp (2 * Real.pi * Complex.I * m * x) -
    (Real.sqrt 3 : ℂ) *
      ((∑' m : ℕ,
          a ^ ((3 * m + 1) * (3 * m + 2) / 2) * b ^ (3 * m * (3 * m + 1) / 2) *
            Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) + 1 / 3) * x)) +
        (∑' m : ℕ,
          a ^ (3 * m * (3 * m - 1) / 2) *
            b ^ ((3 * (m : ℤ) - 1) * (3 * (m : ℤ) - 2) / 2).toNat *
            Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) - 1 / 3) * x)))

/-- Explicit formula for `r5StatedLHS`. -/
theorem r5StatedLHS_def (a b x : ℂ) :
    r5StatedLHS a b x =
      (2 * (Real.sqrt 3 : ℂ) / (1 + Real.sqrt 3)) *
          ∑' m : ℕ,
            a ^ (3 * m * (3 * m + 1) / 2) * b ^ (3 * m * (3 * m - 1) / 2) *
              Complex.exp (2 * Real.pi * Complex.I * m * x) -
        (Real.sqrt 3 : ℂ) *
          ((∑' m : ℕ,
              a ^ ((3 * m + 1) * (3 * m + 2) / 2) * b ^ (3 * m * (3 * m + 1) / 2) *
                Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) + 1 / 3) * x)) +
            (∑' m : ℕ,
              a ^ (3 * m * (3 * m - 1) / 2) *
                b ^ ((3 * (m : ℤ) - 1) * (3 * (m : ℤ) - 2) / 2).toNat *
                Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) - 1 / 3) * x))) :=
  rfl

/-- The stated right-hand side of the size-3 `q`-Pochhammer identity in the source paper,
retaining both the double-negated coefficient `- (-2 / (1 + √3))` and the unscaled argument
`e^{± 2π i x}` in the third term. -/
noncomputable def r5StatedRHS (a b x : ℂ) : ℂ :=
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
    (-2 / (1 + Real.sqrt 3) : ℂ) *
      (TauCeti.qPochhammerInf (a * b) (a * b) *
        TauCeti.qPochhammerInf (-a * Complex.exp (2 * Real.pi * Complex.I * x)) (a * b) *
        TauCeti.qPochhammerInf (-b * Complex.exp (-2 * Real.pi * Complex.I * x)) (a * b))

/-- Explicit formula for `r5StatedRHS`. -/
theorem r5StatedRHS_def (a b x : ℂ) :
    r5StatedRHS a b x =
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
        (-2 / (1 + Real.sqrt 3) : ℂ) *
          (TauCeti.qPochhammerInf (a * b) (a * b) *
            TauCeti.qPochhammerInf (-a * Complex.exp (2 * Real.pi * Complex.I * x)) (a * b) *
            TauCeti.qPochhammerInf (-b * Complex.exp (-2 * Real.pi * Complex.I * x)) (a * b)) :=
  rfl

private lemma one_add_sqrt_three_ne_zero_c : (1 + (Real.sqrt 3 : ℂ)) ≠ 0 := by
  have hpos : (0 : ℝ) < 1 + Real.sqrt 3 := by positivity
  exact_mod_cast hpos.ne'

private lemma exp_two_pi_I_div_three_c :
    Complex.exp (2 * Real.pi * Complex.I / 3) =
      -(1 / 2 : ℂ) + (Real.sqrt 3 : ℂ) / 2 * Complex.I := by
  rw [show 2 * Real.pi * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_ofReal_mul_I, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three, Real.sin_pi_sub, Real.sin_pi_div_three]
  push_cast; ring

private lemma exp_neg_two_pi_I_div_three_c :
    Complex.exp (-2 * Real.pi * Complex.I / 3) =
      -(1 / 2 : ℂ) - (Real.sqrt 3 : ℂ) / 2 * Complex.I := by
  rw [show -2 * Real.pi * Complex.I / 3 = ((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
    show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three,
    Real.sin_pi_sub, Real.sin_pi_div_three]
  push_cast; ring

private lemma qPochhammerInf_real_pos {a q : ℝ} (ha : a < 1) (ha_norm : |a| < 1)
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    0 < (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ)).re ∧
      (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ)).im = 0 := by
  have hqc : ‖(q : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq₀] using hq₁
  have hac : ‖(a : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using ha_norm
  have hne : TauCeti.qPochhammerInf (a : ℂ) (q : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqc hac
  have ht_re : Filter.Tendsto
      (fun m : ℕ ↦ (TauCeti.qPochhammer (a : ℂ) (q : ℂ) m).re)
      Filter.atTop (nhds (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ)).re) :=
    (Complex.continuous_re.tendsto _).comp (TauCeti.tendsto_qPochhammer hqc (a : ℂ))
  have ht_im : Filter.Tendsto
      (fun m : ℕ ↦ (TauCeti.qPochhammer (a : ℂ) (q : ℂ) m).im)
      Filter.atTop (nhds (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ)).im) :=
    (Complex.continuous_im.tendsto _).comp (TauCeti.tendsto_qPochhammer hqc (a : ℂ))
  have hmap (m : ℕ) :
      TauCeti.qPochhammer (a : ℂ) (q : ℂ) m = ((TauCeti.qPochhammer a q m : ℝ) : ℂ) := by
    have h := TauCeti.map_qPochhammer Complex.ofRealHom a q m
    simpa [Complex.ofRealHom_eq_coe] using h.symm
  have hnonneg : 0 ≤ (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ)).re := by
    refine ge_of_tendsto ht_re (Filter.Eventually.of_forall fun m ↦ ?_)
    rw [hmap m, Complex.ofReal_re]
    exact (TauCeti.qPochhammer_pos ha hq₀ hq₁.le m).le
  have him0 : (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ)).im = 0 := by
    have hzero : (fun m : ℕ ↦ (TauCeti.qPochhammer (a : ℂ) (q : ℂ) m).im) = fun _ ↦ 0 := by
      ext m; rw [hmap m, Complex.ofReal_im]
    rw [hzero] at ht_im
    exact tendsto_nhds_unique ht_im tendsto_const_nhds
  have hre_ne : (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ)).re ≠ 0 := by
    intro hre0
    exact hne (Complex.ext hre0 him0)
  exact ⟨lt_of_le_of_ne hnonneg hre_ne.symm, him0⟩

private lemma qPochhammerInf_half_conj_prod_pos (z : ℂ) (hz : ‖z‖ = 1) :
    0 < (TauCeti.qPochhammerInf (-(1 / 2 : ℂ) * z) (((1 / 4 : ℝ) : ℂ)) *
        TauCeti.qPochhammerInf (-(1 / 2 : ℂ) * star z) (((1 / 4 : ℝ) : ℂ))).re ∧
      (TauCeti.qPochhammerInf (-(1 / 2 : ℂ) * z) (((1 / 4 : ℝ) : ℂ)) *
        TauCeti.qPochhammerInf (-(1 / 2 : ℂ) * star z) (((1 / 4 : ℝ) : ℂ))).im = 0 := by
  have hq_norm : ‖((1 / 4 : ℝ) : ℂ)‖ < 1 := by norm_num
  have hconj :
      TauCeti.qPochhammerInf (-(1 / 2 : ℂ) * star z) (((1 / 4 : ℝ) : ℂ)) =
        star (TauCeti.qPochhammerInf (-(1 / 2 : ℂ) * z) (((1 / 4 : ℝ) : ℂ))) := by
    rw [TauCeti.star_qPochhammerInf hq_norm]
    have hs1 : star (-(1 / 2 : ℂ) * z) = -(1 / 2 : ℂ) * star z := by
      rw [star_mul', star_neg, star_div₀, star_one, star_ofNat, mul_comm]
    have hs2 : star (((1 / 4 : ℝ) : ℂ)) = (((1 / 4 : ℝ) : ℂ)) := by simp
    rw [hs1, hs2]
  rw [hconj]
  have hnorm : ‖-(1 / 2 : ℂ) * z‖ < 1 := by
    rw [norm_mul, norm_neg, hz, mul_one]; norm_num
  have hne : TauCeti.qPochhammerInf (-(1 / 2 : ℂ) * z) (((1 / 4 : ℝ) : ℂ)) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm hnorm
  have hzprod := Complex.mul_conj (TauCeti.qPochhammerInf (-(1 / 2 : ℂ) * z) (((1 / 4 : ℝ) : ℂ)))
  change TauCeti.qPochhammerInf (-(1 / 2 : ℂ) * z) (((1 / 4 : ℝ) : ℂ)) *
      star (TauCeti.qPochhammerInf (-(1 / 2 : ℂ) * z) (((1 / 4 : ℝ) : ℂ))) =
    (Complex.normSq _ : ℂ) at hzprod
  rw [hzprod, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨Complex.normSq_pos.mpr hne, rfl⟩

/-- Explicit counterexample at `a = 1 / 2, b = 1 / 2, x = 0` refuting the stated unilateral
identity in Lemma `r5` (`r5StatedLHS (1/2) (1/2) 0` has negative real part, whereas
`r5StatedRHS (1/2) (1/2) 0` has strictly positive real part). -/
theorem r5_stated_counterexample :
    ∃ a b x : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ ‖a * b‖ < 1 ∧ r5StatedLHS a b x ≠ r5StatedRHS a b x := by
  refine ⟨1 / 2, 1 / 2, 0, by norm_num, by norm_num, by norm_num, ?_⟩
  let s1 : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) ^ (3 * m * (3 * m + 1) / 2 + 3 * m * (3 * m - 1) / 2)
  let s2 : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) ^ ((3 * m + 1) * (3 * m + 2) / 2 + 3 * m * (3 * m + 1) / 2)
  let s3 : ℕ → ℝ := fun m ↦
    (1 / 2 : ℝ) ^ (3 * m * (3 * m - 1) / 2 + ((3 * (m : ℤ) - 1) * (3 * (m : ℤ) - 2) / 2).toNat)
  have hs1_le (m : ℕ) : s1 (m + 1) ≤ (1 / 2 : ℝ) ^ 9 * (1 / 2 : ℝ) ^ m := by
    dsimp [s1]
    rw [← pow_add]
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega]
    have hd1 : 2 * (3 * (m + 1) * (3 * (m + 1) + 1) / 2) = 3 * (m + 1) * (3 * (m + 1) + 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (by
        have h := Nat.even_mul_succ_self (3 * (m + 1))
        simpa [Nat.succ_eq_add_one] using h))
    have hd2 : 2 * (3 * (m + 1) * (3 * m + 2) / 2) = 3 * (m + 1) * (3 * m + 2) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (by
        have h := Nat.even_mul_pred_self (3 * (m + 1))
        rwa [show 3 * (m + 1) - 1 = 3 * m + 2 by omega] at h))
    nlinarith
  have hs1_sum : Summable s1 := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun _ ↦ by dsimp [s1]; positivity) hs1_le
      (summable_geometric_two.mul_left _)
  have hs1_ub : ∑' m : ℕ, s1 m ≤ 1 + 1 / 256 := by
    rw [hs1_sum.tsum_eq_zero_add]
    have h0 : s1 0 = 1 := by dsimp [s1]; simp
    have htail : ∑' m : ℕ, s1 (m + 1) ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ 9 * (1 / 2 : ℝ) ^ m :=
      ((summable_nat_add_iff 1).mpr hs1_sum).tsum_le_tsum hs1_le (summable_geometric_two.mul_left _)
    have hgeo : ∑' m : ℕ, (1 / 2 : ℝ) ^ 9 * (1 / 2 : ℝ) ^ m = 1 / 256 := by
      rw [tsum_mul_left, tsum_geometric_two]
      norm_num
    linarith
  have hs2_sum : Summable s2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by dsimp [s2]; positivity) (fun m ↦ ?_)
      summable_geometric_two
    dsimp [s2]
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    have hm_le : m ≤ (3 * m + 1) * (3 * m + 2) / 2 :=
      (Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith)
    omega
  have hs3_sum : Summable s3 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by dsimp [s3]; positivity) (fun m ↦ ?_)
      summable_geometric_two
    dsimp [s3]
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    rcases m with _ | m
    · norm_num
    · have hm_le : m + 1 ≤ 3 * (m + 1) * (3 * (m + 1) - 1) / 2 := by
        rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega]
        exact (Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith)
      omega
  have hs2_lb : 1 / 2 ≤ ∑' m : ℕ, s2 m := by
    have h0 : s2 0 = 1 / 2 := by dsimp [s2]; norm_num
    rw [← h0]
    exact hs2_sum.le_tsum 0 fun m _ ↦ by dsimp [s2]; positivity
  have hs3_lb : 1 / 2 ≤ ∑' m : ℕ, s3 m := by
    have h0 : s3 0 = 1 / 2 := by dsimp [s3]; norm_num
    rw [← h0]
    exact hs3_sum.le_tsum 0 fun m _ ↦ by dsimp [s3]; positivity
  have hlhs_re : (r5StatedLHS (1 / 2) (1 / 2) 0).re < 0 := by
    rw [r5StatedLHS_def]
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    have he1 :
        (∑' m : ℕ,
            (1 / 2 : ℂ) ^ (3 * m * (3 * m + 1) / 2) * (1 / 2 : ℂ) ^ (3 * m * (3 * m - 1) / 2) *
              Complex.exp (2 * Real.pi * Complex.I * m * 0)) =
          ((∑' m : ℕ, s1 m : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun m ↦ ?_
      dsimp [s1]
      rw [mul_zero, Complex.exp_zero, mul_one, hhalf, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, ← pow_add]
    have he2 :
        (∑' m : ℕ,
            (1 / 2 : ℂ) ^ ((3 * m + 1) * (3 * m + 2) / 2) *
                (1 / 2 : ℂ) ^ (3 * m * (3 * m + 1) / 2) *
              Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) + 1 / 3) * 0)) =
          ((∑' m : ℕ, s2 m : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun m ↦ ?_
      dsimp [s2]
      rw [mul_zero, Complex.exp_zero, mul_one, hhalf, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, ← pow_add]
    have he3 :
        (∑' m : ℕ,
            (1 / 2 : ℂ) ^ (3 * m * (3 * m - 1) / 2) *
                (1 / 2 : ℂ) ^ ((3 * (m : ℤ) - 1) * (3 * (m : ℤ) - 2) / 2).toNat *
              Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) - 1 / 3) * 0)) =
          ((∑' m : ℕ, s3 m : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun m ↦ ?_
      dsimp [s3]
      rw [mul_zero, Complex.exp_zero, mul_one, hhalf, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, ← pow_add]
    rw [he1, he2, he3]
    have hcast :
        (2 * (Real.sqrt 3 : ℂ) / (1 + Real.sqrt 3)) * ((∑' m : ℕ, s1 m : ℝ) : ℂ) -
            (Real.sqrt 3 : ℂ) * (((∑' m : ℕ, s2 m : ℝ) : ℂ) + ((∑' m : ℕ, s3 m : ℝ) : ℂ)) =
          (((2 * Real.sqrt 3 / (1 + Real.sqrt 3)) * (∑' m : ℕ, s1 m) -
              Real.sqrt 3 * (∑' m : ℕ, s2 m + ∑' m : ℕ, s3 m) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.ofReal_re]
    have hs3_gt : (3 / 2 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs3_lt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hs3_pos : 0 < Real.sqrt 3 := by linarith
    have hcoeff_pos : 0 < 2 * Real.sqrt 3 / (1 + Real.sqrt 3) := by positivity
    have h1 : (2 * Real.sqrt 3 / (1 + Real.sqrt 3)) * (∑' m : ℕ, s1 m) ≤
        (2 * Real.sqrt 3 / (1 + Real.sqrt 3)) * (1 + 1 / 256) :=
      mul_le_mul_of_nonneg_left hs1_ub hcoeff_pos.le
    have h2 : Real.sqrt 3 * 1 ≤ Real.sqrt 3 * (∑' m : ℕ, s2 m + ∑' m : ℕ, s3 m) :=
      mul_le_mul_of_nonneg_left (by linarith) hs3_pos.le
    have hfrac : (2 * Real.sqrt 3 / (1 + Real.sqrt 3)) * (1 + 1 / 256) < Real.sqrt 3 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  have hrhs_re : 0 < (r5StatedRHS (1 / 2) (1 / 2) 0).re := by
    rw [r5StatedRHS_def]
    have h14 : (1 / 2 : ℂ) * (1 / 2 : ℂ) = (((1 / 4 : ℝ) : ℂ)) := by norm_num
    have hm12 : -(1 / 2 : ℂ) = (((-1 / 2 : ℝ) : ℂ)) := by norm_num
    have hq14 := qPochhammerInf_real_pos (a := (1 / 4 : ℝ)) (q := (1 / 4 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hqm12 := qPochhammerInf_real_pos (a := (-1 / 2 : ℝ)) (q := (1 / 4 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [h14]
    let ω := Complex.exp (2 * Real.pi * Complex.I * ((0 : ℂ) + 1) / 3)
    let η := Complex.exp (2 * Real.pi * Complex.I * ((0 : ℂ) - 1) / 3)
    have hω_conj : star ω = Complex.exp (-2 * Real.pi * Complex.I * ((0 : ℂ) + 1) / 3) := by
      dsimp [ω]; rw [← Complex.exp_conj]; congr 1
      simp only [zero_add, mul_one, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal,
        Complex.conj_I]; ring
    have hη_conj : star η = Complex.exp (-2 * Real.pi * Complex.I * ((0 : ℂ) - 1) / 3) := by
      dsimp [η]; rw [← Complex.exp_conj]; congr 1
      simp only [zero_sub, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        map_neg, map_one]; ring
    have hω_norm : ‖ω‖ = 1 := by
      dsimp [ω]
      rw [show 2 * Real.pi * Complex.I * ((0 : ℂ) + 1) / 3 =
            (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
    have hη_norm : ‖η‖ = 1 := by
      dsimp [η]
      rw [show 2 * Real.pi * Complex.I * ((0 : ℂ) - 1) / 3 =
            (((-2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
    have hterm1_pos := qPochhammerInf_half_conj_prod_pos ω hω_norm
    have hterm2_pos := qPochhammerInf_half_conj_prod_pos η hη_norm
    rw [hω_conj] at hterm1_pos
    rw [hη_conj] at hterm2_pos
    have hre1 :
        0 < (TauCeti.qPochhammerInf ((1 / 4 : ℝ) : ℂ) ((1 / 4 : ℝ) : ℂ) *
            TauCeti.qPochhammerInf
              (-(1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((0 : ℂ) + 1) / 3))
              (((1 / 4 : ℝ) : ℂ)) *
            TauCeti.qPochhammerInf
              (-(1 / 2 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((0 : ℂ) + 1) / 3))
              (((1 / 4 : ℝ) : ℂ))).re := by
      rw [mul_assoc, Complex.mul_re, hq14.2, hterm1_pos.2, mul_zero, sub_zero]
      exact mul_pos hq14.1 hterm1_pos.1
    have hre2 :
        0 < (TauCeti.qPochhammerInf ((1 / 4 : ℝ) : ℂ) ((1 / 4 : ℝ) : ℂ) *
            TauCeti.qPochhammerInf
              (-(1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((0 : ℂ) - 1) / 3))
              (((1 / 4 : ℝ) : ℂ)) *
            TauCeti.qPochhammerInf
              (-(1 / 2 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((0 : ℂ) - 1) / 3))
              (((1 / 4 : ℝ) : ℂ))).re := by
      rw [mul_assoc, Complex.mul_re, hq14.2, hterm2_pos.2, mul_zero, sub_zero]
      exact mul_pos hq14.1 hterm2_pos.1
    let c : ℝ := 2 / (1 + Real.sqrt 3)
    have hre3 :
        0 < (-((-2 / (1 + Real.sqrt 3) : ℂ) *
            (TauCeti.qPochhammerInf ((1 / 4 : ℝ) : ℂ) ((1 / 4 : ℝ) : ℂ) *
              TauCeti.qPochhammerInf (-(1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * 0))
                ((1 / 4 : ℝ) : ℂ) *
              TauCeti.qPochhammerInf (-(1 / 2 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * 0))
                ((1 / 4 : ℝ) : ℂ)))).re := by
      simp only [mul_zero, Complex.exp_zero, mul_one, hm12]
      set P := TauCeti.qPochhammerInf ((1 / 4 : ℝ) : ℂ) ((1 / 4 : ℝ) : ℂ) *
        TauCeti.qPochhammerInf ((-1 / 2 : ℝ) : ℂ) ((1 / 4 : ℝ) : ℂ) *
        TauCeti.qPochhammerInf ((-1 / 2 : ℝ) : ℂ) ((1 / 4 : ℝ) : ℂ)
      have hcoef : -((-2 / (1 + Real.sqrt 3) : ℂ) * P) = (c : ℂ) * P := by
        dsimp [c]; push_cast; ring
      have hprod_re :
          P.re = (TauCeti.qPochhammerInf ((1 / 4 : ℝ) : ℂ) ((1 / 4 : ℝ) : ℂ)).re *
            ((TauCeti.qPochhammerInf ((-1 / 2 : ℝ) : ℂ) ((1 / 4 : ℝ) : ℂ)).re *
              (TauCeti.qPochhammerInf ((-1 / 2 : ℝ) : ℂ) ((1 / 4 : ℝ) : ℂ)).re) := by
        dsimp [P]
        rw [Complex.mul_re, Complex.mul_re, hq14.2, hqm12.2]
        ring
      rw [hcoef, Complex.re_ofReal_mul, hprod_re]
      have hpos_c : 0 < c := by dsimp [c]; positivity
      exact mul_pos hpos_c (mul_pos hq14.1 (mul_pos hqm12.1 hqm12.1))
    rw [sub_eq_add_neg, Complex.add_re, Complex.add_re]
    linarith
  intro heq
  have hre := congrArg Complex.re heq
  linarith

private lemma ramanujanTheta_half_quarter_im_eq_zero :
    (ramanujanTheta (1 / 2) (1 / 4)).im = 0 := by
  rw [ramanujanTheta_def]
  have hs := summable_ramanujanTheta (by norm_num : ‖(1 / 2 : ℂ) * (1 / 4)‖ < 1)
  rw [Complex.im_tsum hs]
  refine (tsum_congr fun m ↦ ?_).trans tsum_zero
  have hhalf : (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) := by norm_num
  have hquart : (1 / 4 : ℂ) = (((1 / 4 : ℝ) : ℂ)) := by norm_num
  rw [hhalf, hquart, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_im]

private lemma ramanujanTheta_half_quarter_rot_im_pos :
    0 < (ramanujanTheta ((1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3))
      ((1 / 4 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I / 3))).im := by
  let a := (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3)
  let b := (1 / 4 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I / 3)
  have hneg_arg : -(2 * Real.pi * Complex.I / 3) = -2 * Real.pi * Complex.I / 3 := by ring
  have hab : ‖a * b‖ < 1 := by
    simpa [a, b, hneg_arg] using r5_bilateral_exp_pair_norm_lt_one
      (by norm_num : ‖(1 / 2 : ℂ) * (1 / 4)‖ < 1) (2 * Real.pi * Complex.I / 3)
  let f : ℤ → ℂ := fun m ↦
    (1 / 2 : ℂ) ^ (m * (m + 1) / 2).toNat * (1 / 4 : ℂ) ^ (m * (m - 1) / 2).toNat *
      Complex.exp ((m : ℂ) * (2 * Real.pi * Complex.I / 3))
  have hf_eq :
      ramanujanTheta a b = ∑' m : ℤ, f m := by
    simpa [a, b, f, hneg_arg] using
      ramanujanTheta_mul_exp_eq_tsum (1 / 2) (1 / 4) (2 * Real.pi * Complex.I / 3)
  have hf_term (m : ℤ) :
      f m =
        (((1 / 2 : ℝ) ^ ((m * (m + 1) / 2).toNat + 2 * (m * (m - 1) / 2).toNat) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * m / 3) := by
    dsimp [f]
    have h4 : (1 / 4 : ℂ) = (1 / 2 : ℂ) ^ 2 := by norm_num
    have hhalf : (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) := by norm_num
    rw [h4, ← pow_mul, ← pow_add, hhalf, ← Complex.ofReal_pow,
      show (m : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I * m / 3 by ring]
  have hf_sum : Summable f := by
    have hs := summable_ramanujanTheta hab
    refine hs.congr fun m ↦ ?_
    have heq := ramanujanTheta_mul_exp_eq_tsum (1 / 2) (1 / 4) (2 * Real.pi * Complex.I / 3)
    dsimp [f, a, b]
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have hnn1 : 0 ≤ m * (m + 1) / 2 := Int.ediv_nonneg (by
      rcases le_or_gt 0 m with hm | hm
      · exact mul_nonneg hm (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos hm.le (by omega)) (by decide)
    have hnn2 : 0 ≤ m * (m - 1) / 2 := Int.ediv_nonneg (by
      rcases le_or_gt 1 m with hm | hm
      · exact mul_nonneg (by omega) (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)) (by decide)
    have hd1 : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
      Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_succ_self m))
    have hd2 : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
      Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_pred_self m))
    have hdiff : ((m * (m + 1) / 2).toNat : ℂ) - ((m * (m - 1) / 2).toNat : ℂ) = (m : ℂ) := by
      have hz : ((m * (m + 1) / 2).toNat : ℤ) - ((m * (m - 1) / 2).toNat : ℤ) = m := by
        rw [Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2]
        linarith
      exact_mod_cast hz
    calc (1 / 2 : ℂ) ^ (m * (m + 1) / 2).toNat *
            Complex.exp (↑(m * (m + 1) / 2).toNat * (2 * Real.pi * Complex.I / 3)) *
          ((1 / 4 : ℂ) ^ (m * (m - 1) / 2).toNat *
            Complex.exp (↑(m * (m - 1) / 2).toNat * (-2 * Real.pi * Complex.I / 3)))
        = (1 / 2 : ℂ) ^ (m * (m + 1) / 2).toNat * (1 / 4 : ℂ) ^ (m * (m - 1) / 2).toNat *
            (Complex.exp (↑(m * (m + 1) / 2).toNat * (2 * Real.pi * Complex.I / 3)) *
              Complex.exp (↑(m * (m - 1) / 2).toNat * (-2 * Real.pi * Complex.I / 3))) := by
          ring
      _ = (1 / 2 : ℂ) ^ (m * (m + 1) / 2).toNat * (1 / 4 : ℂ) ^ (m * (m - 1) / 2).toNat *
            Complex.exp ((↑(m * (m + 1) / 2).toNat - ↑(m * (m - 1) / 2).toNat) *
              (2 * Real.pi * Complex.I / 3)) := by
          rw [← Complex.exp_add]
          congr 2
          ring
      _ = _ := by rw [hdiff]
  have hf_im_eq : (ramanujanTheta a b).im = ∑' m : ℤ, (f m).im := by
    rw [hf_eq, Complex.im_tsum hf_sum]
  have hf_norm (m : ℤ) :
      ‖f m‖ = (1 / 2 : ℝ) ^ ((m * (m + 1) / 2).toNat + 2 * (m * (m - 1) / 2).toNat) := by
    rw [hf_term m, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      show 2 * Real.pi * Complex.I * m / 3 = (((2 * Real.pi * m / 3 : ℝ) : ℂ) * Complex.I) by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have htail_bound (m : ℤ) (hm : 2 ≤ m.natAbs) :
      |(f m).im| ≤ (1 / 2 : ℝ) ^ (m.natAbs + 3) := by
    refine (Complex.abs_im_le_norm (f m)).trans ?_
    rw [hf_norm m]
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    have hd1 : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
      Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_succ_self m))
    have hd2 : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
      Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_pred_self m))
    have hnn1 : 0 ≤ m * (m + 1) / 2 := Int.ediv_nonneg (by
      rcases le_or_gt 0 m with hm0 | hm0
      · exact mul_nonneg hm0 (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos hm0.le (by omega)) (by decide)
    have hnn2 : 0 ≤ m * (m - 1) / 2 := Int.ediv_nonneg (by
      rcases le_or_gt 1 m with hm1 | hm1
      · exact mul_nonneg (by omega) (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)) (by decide)
    rw [← Int.ofNat_le]
    push_cast
    rw [Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2]
    rcases Int.natAbs_eq m with hm_eq | hm_eq
    · have hm2 : (2 : ℤ) ≤ m := by omega
      rw [abs_of_nonneg (by omega)]
      nlinarith
    · have hm2 : m ≤ (-2 : ℤ) := by omega
      rw [abs_of_nonpos (by omega)]
      nlinarith
  let g_bound : ℤ → ℝ := fun m ↦
    if m ∈ ({0, 1, -1} : Finset ℤ) then 0 else (1 / 2 : ℝ) ^ (m.natAbs + 3)
  have hg_sum : Summable g_bound := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine Summable.of_nonneg_of_le (fun _ ↦ by dsimp [g_bound]; split_ifs <;> positivity)
        (fun n ↦ ?_) (summable_geometric_two.mul_left ((1 / 2 : ℝ) ^ 3))
      dsimp [g_bound]
      split_ifs
      · positivity
      · rw [add_comm n 3, pow_add]
    · refine Summable.of_nonneg_of_le (fun _ ↦ by dsimp [g_bound]; split_ifs <;> positivity)
        (fun n ↦ ?_) (summable_geometric_two.mul_left ((1 / 2 : ℝ) ^ 3))
      dsimp [g_bound]
      split_ifs
      · positivity
      · rw [Int.natAbs_neg, Int.natAbs_natCast, add_comm n 3, pow_add]
  have hg_tsum_le : ∑' m : ℤ, g_bound m ≤ 1 / 8 := by
    have hs_pos : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 5) :=
      (summable_geometric_two.mul_left ((1 / 2 : ℝ) ^ 5)).congr fun n ↦ by
        rw [add_comm n 5, pow_add]
    have hnat : Summable fun n : ℕ ↦ g_bound n :=
      (summable_int_iff_summable_nat_and_neg.mp hg_sum).1
    have hneg_succ : Summable fun n : ℕ ↦ g_bound (-(n + 1 : ℤ)) := by
      have hneg := (summable_int_iff_summable_nat_and_neg.mp hg_sum).2
      exact (hneg.comp_injective (add_left_injective 1)).congr fun n ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    have hsplit := tsum_of_nat_of_neg_add_one (f := g_bound) hnat hneg_succ
    have hpos_le : (∑' n : ℕ, g_bound n) ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 5) := by
      rw [hnat.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hnat).tsum_eq_zero_add]
      have h0 : g_bound (0 : ℕ) = 0 := by simp [g_bound]
      have h1 : g_bound ((0 + 1 : ℕ) : ℤ) = 0 := by simp [g_bound]
      rw [h0, h1, zero_add, zero_add]
      refine ((summable_nat_add_iff 2).mpr hnat).tsum_le_tsum (fun n ↦ ?_) hs_pos
      dsimp [g_bound]
      split_ifs
      · positivity
      · have habs : ((n : ℤ) + 1 + 1).natAbs = n + 2 := by omega
        rw [habs]
    have hneg_le : (∑' n : ℕ, g_bound (-(n + 1 : ℤ))) ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 5) := by
      rw [hneg_succ.tsum_eq_zero_add]
      have h0 : g_bound (-((0 : ℕ) + 1 : ℤ)) = 0 := by simp [g_bound]
      rw [h0, zero_add]
      refine ((summable_nat_add_iff 1).mpr hneg_succ).tsum_le_tsum (fun n ↦ ?_) hs_pos
      dsimp [g_bound]
      split_ifs
      · positivity
      · have habs : (-(n + 1 + 1 : ℤ)).natAbs = n + 2 := by omega
        rw [habs]
    have hgeo : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 5) = 1 / 16 := by
      have heq : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 5)) = fun n ↦ (1 / 2 : ℝ) ^ 5 * (1 / 2 : ℝ) ^ n :=
        funext fun n ↦ by rw [add_comm n 5, pow_add]
      rw [heq, tsum_mul_left, tsum_geometric_two]
      norm_num
    rw [hsplit]
    linarith
  have hf0 : (f 0).im = 0 := by rw [hf_term 0]; simp
  have hf1 : (f 1).im = Real.sqrt 3 / 4 := by
    rw [hf_term 1]
    have hexp_n : ((1 : ℤ) * (1 + 1) / 2).toNat + 2 * ((1 : ℤ) * (1 - 1) / 2).toNat = 1 := by
      norm_num
    rw [hexp_n, pow_one, Int.cast_one, mul_one, exp_two_pi_I_div_three_c]
    have hval :
        (((1 / 2 : ℝ) : ℂ)) * (-(1 / 2 : ℂ) + (Real.sqrt 3 : ℂ) / 2 * Complex.I) =
          ((-(1 / 4 : ℝ) : ℝ) : ℂ) + (((Real.sqrt 3 / 4 : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hval, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hfm1 : (f (-1)).im = -(Real.sqrt 3 / 8) := by
    rw [hf_term (-1)]
    have hexp_n :
        ((-1 : ℤ) * (-1 + 1) / 2).toNat + 2 * ((-1 : ℤ) * (-1 - 1) / 2).toNat = 2 := by
      norm_num
    rw [hexp_n, show 2 * Real.pi * Complex.I * ((-1 : ℤ) : ℂ) / 3 =
        -2 * Real.pi * Complex.I / 3 by push_cast; ring, exp_neg_two_pi_I_div_three_c]
    have hval :
        (((1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) * (-(1 / 2 : ℂ) - (Real.sqrt 3 : ℂ) / 2 * Complex.I) =
          ((-(1 / 8 : ℝ) : ℝ) : ℂ) + (((-(Real.sqrt 3 / 8) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hval, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hdiff_sum :
      Summable fun m : ℤ ↦ if m ∈ ({0, 1, -1} : Finset ℤ) then 0 else (f m).im := by
    refine Summable.of_norm_bounded hg_sum fun m ↦ ?_
    dsimp [g_bound]
    split_ifs with hm
    · simp
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      have hge : 2 ≤ m.natAbs := by omega
      exact htail_bound m hge
  have hsplit_im :
      (∑' m : ℤ, (f m).im) =
        (f 0).im + (f 1).im + (f (-1)).im +
          ∑' m : ℤ, (if m ∈ ({0, 1, -1} : Finset ℤ) then 0 else (f m).im) := by
    let f₁ : ℤ → ℝ := fun m ↦ if m ∈ ({0, 1, -1} : Finset ℤ) then (f m).im else 0
    let f₂ : ℤ → ℝ := fun m ↦ if m ∈ ({0, 1, -1} : Finset ℤ) then 0 else (f m).im
    have hrew : (fun m : ℤ ↦ (f m).im) = fun m ↦ f₁ m + f₂ m := by
      ext m; dsimp [f₁, f₂]; split_ifs <;> ring
    have hfin_sum : Summable f₁ :=
      summable_of_ne_finset_zero (s := ({0, 1, -1} : Finset ℤ)) fun m hm ↦ by
        dsimp [f₁]; split_ifs; rfl
    have hfin_eval : ∑' m : ℤ, f₁ m = ∑ m ∈ ({0, 1, -1} : Finset ℤ), (f m).im := by
      rw [tsum_eq_sum (s := ({0, 1, -1} : Finset ℤ)) fun m hm ↦ by dsimp [f₁]; split_ifs; rfl]
      exact Finset.sum_congr rfl fun m hm ↦ by dsimp [f₁]; split_ifs; rfl
    rw [hrew, hfin_sum.tsum_add hdiff_sum, hfin_eval]
    have hs1 : (1 : ℤ) ∉ ({-1} : Finset ℤ) := by decide
    have hs0 : (0 : ℤ) ∉ ({1, -1} : Finset ℤ) := by decide
    rw [Finset.sum_insert hs0, Finset.sum_insert hs1, Finset.sum_singleton]
    ring
  have htail_ge :
      -(∑' m : ℤ, g_bound m) ≤ ∑' m : ℤ, (if m ∈ ({0, 1, -1} : Finset ℤ) then 0 else (f m).im) := by
    have hneg_sum : Summable fun m : ℤ ↦ -g_bound m := hg_sum.neg
    rw [← tsum_neg]
    refine hneg_sum.tsum_le_tsum (fun m ↦ ?_) hdiff_sum
    dsimp [g_bound]
    split_ifs with hm
    · norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      have hge : 2 ≤ m.natAbs := by omega
      have hb := htail_bound m hge
      linarith [(abs_le.mp hb).1]
  have hs3_gt : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [hf_im_eq, hsplit_im, hf0, hf1, hfm1]
  linarith

/-- Even after replacing the unilateral sums by bilateral `ℤ` sums and fixing the sign of the
third coefficient to `- 2 / (1 + √3)`, retaining `e^{± 2π i x}` instead of `e^{± 2π i x / 3}`
still yields a false identity, failing at `a = 1 / 2, b = 1 / 4, x = 1`. -/
theorem r5_partial_fix_counterexample :
    ∃ a b x : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ ‖a * b‖ < 1 ∧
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
                Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) - 1 / 3) * x))) ≠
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
              TauCeti.qPochhammerInf (-a * Complex.exp (2 * Real.pi * Complex.I * x)) (a * b) *
              TauCeti.qPochhammerInf
                (-b * Complex.exp (-2 * Real.pi * Complex.I * x)) (a * b)) := by
  refine ⟨1 / 2, 1 / 4, 1, by norm_num, by norm_num, by norm_num, ?_⟩
  intro heq
  have hrep := lemma_r5_repaired (by norm_num : ‖(1 / 2 : ℂ) * (1 / 4)‖ < 1) (1 : ℂ)
  have hdiff := hrep.symm.trans heq
  have hq_eq :
      TauCeti.qPochhammerInf ((1 / 2 : ℂ) * (1 / 4)) ((1 / 2 : ℂ) * (1 / 4)) *
          TauCeti.qPochhammerInf
            (-(1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * 1 / 3))
            ((1 / 2 : ℂ) * (1 / 4)) *
          TauCeti.qPochhammerInf
            (-(1 / 4 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * 1 / 3))
            ((1 / 2 : ℂ) * (1 / 4)) =
        TauCeti.qPochhammerInf ((1 / 2 : ℂ) * (1 / 4)) ((1 / 2 : ℂ) * (1 / 4)) *
          TauCeti.qPochhammerInf
            (-(1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * 1)) ((1 / 2 : ℂ) * (1 / 4)) *
          TauCeti.qPochhammerInf
            (-(1 / 4 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * 1))
            ((1 / 2 : ℂ) * (1 / 4)) := by
    have hcoef_ne : (2 / (1 + Real.sqrt 3) : ℂ) ≠ 0 :=
      div_ne_zero (by norm_num) one_add_sqrt_three_ne_zero_c
    have hsub :
        (2 / (1 + Real.sqrt 3) : ℂ) *
            (TauCeti.qPochhammerInf ((1 / 2 : ℂ) * (1 / 4)) ((1 / 2 : ℂ) * (1 / 4)) *
              TauCeti.qPochhammerInf
                (-(1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * 1 / 3))
                ((1 / 2 : ℂ) * (1 / 4)) *
              TauCeti.qPochhammerInf
                (-(1 / 4 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * 1 / 3))
                ((1 / 2 : ℂ) * (1 / 4))) =
          (2 / (1 + Real.sqrt 3) : ℂ) *
            (TauCeti.qPochhammerInf ((1 / 2 : ℂ) * (1 / 4)) ((1 / 2 : ℂ) * (1 / 4)) *
              TauCeti.qPochhammerInf
                (-(1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * 1))
                ((1 / 2 : ℂ) * (1 / 4)) *
              TauCeti.qPochhammerInf
                (-(1 / 4 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * 1))
                ((1 / 2 : ℂ) * (1 / 4))) := by
      linear_combination -hdiff
    exact mul_left_cancel₀ hcoef_ne hsub
  have hab1 := r5_bilateral_exp_pair_norm_lt_one (by norm_num : ‖(1 / 2 : ℂ) * (1 / 4)‖ < 1)
    (2 * Real.pi * Complex.I / 3)
  have jtp1 := ramanujanTheta_eq_qPochhammerInf hab1
  have jtp2 := ramanujanTheta_eq_qPochhammerInf (by norm_num : ‖(1 / 2 : ℂ) * (1 / 4)‖ < 1)
  have hprod1 :
      ((1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3)) *
          ((1 / 4 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I / 3)) =
        (1 / 2 : ℂ) * (1 / 4) := by
    calc ((1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3)) *
          ((1 / 4 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I / 3))
        = ((1 / 2 : ℂ) * (1 / 4)) * (Complex.exp (2 * Real.pi * Complex.I / 3) *
            Complex.exp (-2 * Real.pi * Complex.I / 3)) := by ring
      _ = (1 / 2 : ℂ) * (1 / 4) := by rw [← Complex.exp_add]; ring_nf; simp
  have hneg_arg : -(2 * Real.pi * Complex.I / 3) = -2 * Real.pi * Complex.I / 3 := by ring
  rw [hneg_arg] at jtp1
  rw [hprod1] at jtp1
  have htheta_eq :
      ramanujanTheta ((1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3))
          ((1 / 4 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I / 3)) =
        ramanujanTheta (1 / 2) (1 / 4) := by
    rw [jtp1, jtp2]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * 1) = 1 := by
      simp [Complex.exp_two_pi_mul_I]
    have h2 : Complex.exp (-2 * Real.pi * Complex.I * 1) = 1 := by
      rw [show (-2 * Real.pi * Complex.I * 1 : ℂ) = -(2 * Real.pi * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
    rw [h1, h2, mul_one, mul_one] at hq_eq
    simp only [mul_one, neg_mul] at hq_eq ⊢
    linear_combination hq_eq
  have him_eq := congrArg Complex.im htheta_eq
  rw [ramanujanTheta_half_quarter_im_eq_zero] at him_eq
  linarith [ramanujanTheta_half_quarter_rot_im_pos]

end Papers.arxiv_2301_08879
