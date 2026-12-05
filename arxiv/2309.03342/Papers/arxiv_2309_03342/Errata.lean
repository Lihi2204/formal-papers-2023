module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Reynolds, "A note on a generalized
   double series", arXiv:2309.03342 (v1), https://arxiv.org/abs/2309.03342. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03342.CatalanEulerCases
public import Papers.arxiv_2309_03342.ContourIntegral
public import Papers.arxiv_2309_03342.DoubleSeries
public import Papers.arxiv_2309_03342.GammaQuotients

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Formal Counterexamples to Source-Paper Discrepancies

Provides standard-Lean-axioms counterexample disproofs for the compiled discrepancies identified in
`amsproc-template.tex` (`arXiv:2309.03342v1`) and repaired in the
corresponding main modules:

* `erratum_gen_sec_missing_prefactor`: Section 3.1 (`\label{gen_sec}`,
  `amsproc-template.tex:170-178`), missing prefactor $-2 i$ on the two middle series expressions.
* `erratum_lssc_sum_nesting`: Section 3.3.2 (`\label{lssc}`, `amsproc-template.tex:229-241`),
  misplaced $\sum_{j=1}^z$ leaving $j$-dependent prefactors outside the inner sum.
* `erratum_example_4_6_sign`: Section 4 Example 4.6 (`\label{eq4}`,
  `amsproc-template.tex:355-367`), $+2 e^{i\pi(j+z)}$ sign instead of $-2 e^{i\pi(j+z)}$.
* `erratum_example_5_1_catalan_nesting`: Section 5 Example 5.1 (`\label{eq_catalan}`,
  `amsproc-template.tex:409-417`), $j$-independent Catalan term placed inside $\sum_{j=1}^z$.
* `erratum_example_5_2_catalan_rhs`: Section 5 Example 5.2 (`amsproc-template.tex:425-430`),
  right-hand factor $(4 z - (-1)^z + 5)/(z + 1)$ instead of $(4 z(z + 1) + 1 - (-1)^z)/(z(z + 1))$.
* `erratum_example_5_9_gamma_prod_nesting` and `erratum_example_5_9_gamma_prod_exponent`:
  Section 5 Example 5.9 (`\label{eq:gamma}`, `amsproc-template.tex:530-536`), phase factor placed
  inside $\prod_{j=1}^z$ and missing $(n + 1)$ multiplicity in the right-hand exponent.
* `erratum_table1_row6_sign`: Section 6 Table 1 Row 6 (`\label{table:kysymys}`,
  `amsproc-template.tex:578-582`), extraneous leading minus sign on a strictly positive ratio.
-/

public section

namespace Papers.arxiv_2309_03342

open Complex Filter MeasureTheory Set
open scoped Nat Real Topology

/-- Disproof of the literal first-to-second equality in `\eqref{gen_sec}`
(`amsproc-template.tex:170-178`, `arXiv:2309.03342v1`) at $a = 1, b = 1, m = 1/2 + i, r = 1/4,
k = 0$ (satisfying $\mathrm{Re}(w + m) \ge 1/4 > 0$ and $\mathrm{Im}(m + w) \ge 3/4 > 0$ everywhere
on $C(0, 1/4)$, as well as $-1 < \mathrm{Re}(m) < 1$), where the middle expressions omit the $-2 i$
prefactor specified on line 167. -/
theorem erratum_gen_sec_missing_prefactor :
    -(I * 2 ^ (0 + 1) * (I * (1 : ℂ)) ^ 0 * Complex.exp (I * (1 : ℂ) * (1 / 2 + I)) *
        Complex.lerchZeta (-Complex.exp (2 * I * (1 : ℂ) * (1 / 2 + I))) (-(0 : ℂ))
          (((1 : ℂ) - I * Complex.log 1) / (2 * 1))) / Complex.Gamma ((0 : ℂ) + 1) ≠
      (2 * Real.pi * I)⁻¹ * ∑' y : ℕ,
        ∮ w in C(0, (1 / 4 : ℝ)), (-1 : ℂ) ^ y * (1 : ℂ) ^ w * w ^ (-(0 : ℤ) - 1) *
          Complex.exp (I * (1 : ℂ) * (2 * (y : ℂ) + 1) * ((1 / 2 + I) + w)) := by
  have hv : ∀ y : ℕ, ((1 : ℂ) - I * Complex.log 1) / (2 * 1) + y ≠ 0 := fun y h ↦ by
    have hr := congrArg re h; simp at hr; linarith [Nat.cast_nonneg (α := ℝ) y]
  have hc := (contour_lerch_sec (a := 1) (m := 1 / 2 + I) (b := 1) (r := 1 / 4) one_ne_zero
    zero_lt_one (by norm_num) (by norm_num) 0 hv).1
  simp only [Nat.cast_zero, ofReal_one] at hc
  have hpull : (2 * Real.pi * I)⁻¹ * (∑' y : ℕ, ∮ w in C(0, (1 / 4 : ℝ)),
        (-2 * I) * (-1 : ℂ) ^ y * (1 : ℂ) ^ w * w ^ (-(0 : ℤ) - 1) *
          Complex.exp (I * (1 : ℂ) * (2 * (y : ℂ) + 1) * ((1 / 2 + I) + w))) =
      (-2 * I) * ((2 * Real.pi * I)⁻¹ * ∑' y : ℕ, ∮ w in C(0, (1 / 4 : ℝ)),
        (-1 : ℂ) ^ y * (1 : ℂ) ^ w * w ^ (-(0 : ℤ) - 1) *
          Complex.exp (I * (1 : ℂ) * (2 * (y : ℂ) + 1) * ((1 / 2 + I) + w))) := by
    have hcongr (y : ℕ) : (∮ w in C(0, (1 / 4 : ℝ)),
          (-2 * I) * (-1 : ℂ) ^ y * (1 : ℂ) ^ w * w ^ (-(0 : ℤ) - 1) *
            Complex.exp (I * (1 : ℂ) * (2 * (y : ℂ) + 1) * ((1 / 2 + I) + w))) =
        (-2 * I) * ∮ w in C(0, (1 / 4 : ℝ)),
          (-1 : ℂ) ^ y * (1 : ℂ) ^ w * w ^ (-(0 : ℤ) - 1) *
            Complex.exp (I * (1 : ℂ) * (2 * (y : ℂ) + 1) * ((1 / 2 + I) + w)) := by
      rw [← circleIntegral.integral_const_mul]
      exact circleIntegral.integral_congr (by norm_num) fun _ _ ↦ by ring
    simp_rw [hcongr, tsum_mul_left]; ring
  rw [hpull] at hc
  have hnorm_lt : ‖-Complex.exp (2 * I * (1 : ℂ) * (1 / 2 + I))‖ < 1 := by
    rw [norm_neg, Complex.norm_exp,
      show (2 * I * (1 : ℂ) * (1 / 2 + I)).re = -2 by simp [add_re, mul_re]]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hne : -(I * 2 ^ (0 + 1) * (I * (1 : ℂ)) ^ 0 * Complex.exp (I * (1 : ℂ) * (1 / 2 + I)) *
        Complex.lerchZeta (-Complex.exp (2 * I * (1 : ℂ) * (1 / 2 + I))) (-(0 : ℂ))
          (((1 : ℂ) - I * Complex.log 1) / (2 * 1))) / Complex.Gamma ((0 : ℂ) + 1) ≠ 0 := by
    have hcut : -Complex.exp (2 * I * (1 : ℂ) * (1 / 2 + I)) ∉ Complex.ofReal '' Ici (1 : ℝ) :=
      Complex.not_mem_ofReal_Ici_one_of_norm_lt_one hnorm_lt
    simp only [neg_zero, Complex.lerchZeta_zero_snd hcut hv, zero_add, Complex.Gamma_one, div_one]
    have h1 : (1 - -Complex.exp (2 * I * (1 : ℂ) * (1 / 2 + I))) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have hn : ‖(1 : ℂ)‖ = ‖-Complex.exp (2 * I * (1 : ℂ) * (1 / 2 + I))‖ := congrArg norm h
      rw [norm_one] at hn; linarith
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero I_ne_zero (by norm_num)) (by norm_num)) (exp_ne_zero _)) (inv_ne_zero h1))
  intro heq
  rw [← heq] at hc
  have h1 : (-2 * I : ℂ) = 1 :=
    mul_right_cancel₀ hne (by rw [← hc, one_mul])
  have him := congrArg im h1
  norm_num at him

/-- Disproof of the literal sum nesting in `\eqref{lssc}` (`amsproc-template.tex:229-241`,
`arXiv:2309.03342v1`), where the printed display places $\sum_{j=1}^z$ after the $j$-dependent
factors $(-1)^{j+z+1}$ and $\exp(i m ((2 z + 1)^p - 2 j (2 z + 1)^{p-1}))$. Evaluating at fixed
outer $j = 1$ with $a = 1, m = 1/2 + 10 i, r = 1/4, k = 0, n = 1, z = 2$ (satisfying $n, z \ge 1$,
$-1 < \mathrm{Re}(m) < 1$, and $\mathrm{Re}(w + m) > 0, \mathrm{Im}(m + w) > 0$ on $C(0, 1/4)$)
disagrees with the right-hand contour integral. -/
theorem erratum_lssc_sum_nesting :
    (∑ p ∈ Finset.range (1 + 1),
        ((0 : ℕ)! : ℂ)⁻¹ * 2 ^ ((0 : ℕ) + 1) * (-1 : ℂ) ^ ((1 : ℕ) + 2 + 1) *
          (I * (2 * (2 : ℂ) + 1) ^ p) ^ (0 : ℕ) *
          Complex.exp (I * (1 / 2 + 10 * I : ℂ) *
            ((2 * (2 : ℂ) + 1) ^ p - 2 * (1 : ℂ) * ((2 * (2 : ℂ) + 1) ^ ((p : ℤ) - 1)))) *
          ∑ j ∈ Finset.Icc (1 : ℕ) 2,
            (Complex.lerchZeta (-Complex.exp (2 * I * (1 / 2 + 10 * I : ℂ) * (2 * 2 + 1) ^ p))
                (-(0 : ℂ))
                ((1 / 2 : ℂ) * ((2 * (2 : ℂ) + 1) ^ p)⁻¹ *
                  (-2 * (j : ℂ) * ((2 * (2 : ℂ) + 1) ^ ((p : ℤ) - 1)) +
                    (2 * (2 : ℂ) + 1) ^ p - I * Complex.log 1)) +
              Complex.exp (4 * I * (j : ℂ) * (1 / 2 + 10 * I : ℂ) *
                  ((2 * (2 : ℂ) + 1) ^ ((p : ℤ) - 1))) *
                Complex.lerchZeta (-Complex.exp (2 * I * (1 / 2 + 10 * I : ℂ) * (2 * 2 + 1) ^ p))
                  (-(0 : ℂ))
                  ((1 / 2 : ℂ) * ((2 * (2 : ℂ) + 1) ^ p)⁻¹ *
                    (2 * (j : ℂ) * ((2 * (2 : ℂ) + 1) ^ ((p : ℤ) - 1)) +
                      (2 * (2 : ℂ) + 1) ^ p - I * Complex.log 1)))) ≠
      (2 * Real.pi * I)⁻¹ *
        ∮ w in C(0, (1 / 4 : ℝ)), ∑ p ∈ Finset.range (1 + 1), ∑ j ∈ Finset.Icc (1 : ℕ) 2,
          2 * (1 : ℂ) ^ w * (-1 : ℂ) ^ (j + 2 + 1) * w ^ (-(0 : ℤ) - 1) *
            (Complex.cos (((1 / 2 + 10 * I : ℂ) + w) * (2 * 2 + 1) ^ p))⁻¹ *
            Complex.cos (2 * (j : ℂ) * ((1 / 2 + 10 * I : ℂ) + w) *
              ((2 * (2 : ℂ) + 1) ^ ((p : ℤ) - 1))) := by
  set m : ℂ := 1 / 2 + 10 * I
  have hv : ∀ p : ℕ, p ≤ 1 → ∀ j ∈ Finset.Icc (1 : ℕ) 2,
      (∀ y : ℕ, (1 / 2 : ℂ) * ((2 * ((2 : ℕ) : ℂ) + 1) ^ p)⁻¹ *
          (-2 * (j : ℂ) * ((2 * ((2 : ℕ) : ℂ) + 1) ^ ((p : ℤ) - 1)) +
            (2 * ((2 : ℕ) : ℂ) + 1) ^ p - I * Complex.log 1) + y ≠ 0) ∧
      (∀ y : ℕ, (1 / 2 : ℂ) * ((2 * ((2 : ℕ) : ℂ) + 1) ^ p)⁻¹ *
          (2 * (j : ℂ) * ((2 * ((2 : ℕ) : ℂ) + 1) ^ ((p : ℤ) - 1)) +
            (2 * ((2 : ℕ) : ℂ) + 1) ^ p - I * Complex.log 1) + y ≠ 0) := by
    intro p hp j hj
    simp only [Finset.mem_Icc] at hj
    refine ⟨fun y h ↦ ?_, fun y h ↦ ?_⟩ <;>
    · have hr := congrArg re h
      simp only [Complex.log_one, mul_zero, sub_zero, zero_re, add_re, natCast_re] at hr
      rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
        rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl <;>
        · norm_num at hr; linarith [Nat.cast_nonneg (α := ℝ) y]
  have hm_im : (1 / 4 : ℝ) < m.im := by
    rw [show m = 1 / 2 + 10 * I from rfl]; norm_num
  have hrep := (contour_lhs_second (a := 1) (m := m) (r := 1 / 4) one_ne_zero
    (by norm_num) hm_im 0 1 2 hv).symm
  simp only [Nat.cast_ofNat, Nat.cast_zero] at hrep
  rw [show (-0 - 1 : ℤ) = (-(0 : ℤ) - 1) by decide] at hrep
  rw [hrep]
  have hcut : ∀ p : ℕ, p ≤ 1 → -Complex.exp (2 * I * m * (2 * 2 + 1) ^ p) ∉
      Complex.ofReal '' Ici (1 : ℝ) := fun p hp ↦ by
    refine Complex.not_mem_ofReal_Ici_one_of_norm_lt_one ?_
    rw [norm_neg, Complex.norm_exp]
    have hre : (2 * I * m * (2 * 2 + 1 : ℂ) ^ p).re = -20 * (5 : ℝ) ^ p := by
      have hm_def : m = 1 / 2 + 10 * I := rfl
      rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
        simp [hm_def, add_re, mul_re] <;> ring
    rw [hre]
    exact Real.exp_lt_one_iff.mpr (by linarith [show (0 : ℝ) < 20 * (5 : ℝ) ^ p by positivity])
  have hl_simp : ∀ p : ℕ, p ≤ 1 → ∀ j ∈ Finset.Icc (1 : ℕ) 2,
      Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * 2 + 1) ^ p)) (-(0 : ℂ))
          ((1 / 2 : ℂ) * ((2 * (2 : ℂ) + 1) ^ p)⁻¹ *
            (-2 * (j : ℂ) * ((2 * (2 : ℂ) + 1) ^ ((p : ℤ) - 1)) +
              (2 * (2 : ℂ) + 1) ^ p - I * Complex.log 1)) =
        (1 + Complex.exp (2 * I * m * (2 * 2 + 1) ^ p))⁻¹ ∧
      Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * 2 + 1) ^ p)) (-(0 : ℂ))
          ((1 / 2 : ℂ) * ((2 * (2 : ℂ) + 1) ^ p)⁻¹ *
            (2 * (j : ℂ) * ((2 * (2 : ℂ) + 1) ^ ((p : ℤ) - 1)) +
              (2 * (2 : ℂ) + 1) ^ p - I * Complex.log 1)) =
        (1 + Complex.exp (2 * I * m * (2 * 2 + 1) ^ p))⁻¹ := fun p hp j hj ↦ by
    have hv1 := hv p hp j hj
    simp only [Nat.cast_ofNat] at hv1
    have h1 := Complex.lerchZeta_zero_snd (hcut p hp) hv1.1
    have h2 := Complex.lerchZeta_zero_snd (hcut p hp) hv1.2
    simp only [sub_neg_eq_add] at h1 h2
    rw [neg_zero]
    exact ⟨h1, h2⟩
  have hp0j1 := hl_simp 0 (by decide) 1 (by decide)
  have hp0j2 := hl_simp 0 (by decide) 2 (by decide)
  have hp1j1 := hl_simp 1 (by decide) 1 (by decide)
  have hp1j2 := hl_simp 1 (by decide) 2 (by decide)
  norm_num [mul_one] at hp0j1 hp0j2 hp1j1 hp1j2
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Nat.factorial_zero, pow_zero, pow_one,
    inv_one, zero_add, sub_self, zpow_zero, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ {2}), Finset.sum_singleton]
  norm_num [mul_one]
  rw [hp0j1.1, hp0j1.2, hp0j2.1, hp0j2.2, hp1j1.1, hp1j1.2, hp1j2.1, hp1j2.2]
  rw [show 2 * I * m * 5 = 10 * I * m by ring]
  set L₀ : ℂ := (1 + Complex.exp (2 * I * m))⁻¹
  set L₁ : ℂ := (1 + Complex.exp (10 * I * m))⁻¹
  set d₀ : ℂ := -2 * L₀ * (1 + Complex.exp (8 * I * m / 5)) *
    (Complex.exp (I * m / 5) + Complex.exp (3 * I * m / 5))
  set d₁ : ℂ := -2 * L₁ * (1 + Complex.exp (8 * I * m)) *
    (Complex.exp (I * m) + Complex.exp (3 * I * m))
  have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_gt2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp_neg_le : ∀ {a : ℝ}, 0 ≤ a → Real.exp (-a) ≤ 1 := fun ha ↦
    Real.exp_le_one_iff.mpr (by linarith)
  have hexp_neg_pow_le : ∀ (n : ℕ), Real.exp (-(n : ℝ)) ≤ (1 / 2 : ℝ) ^ n := fun n ↦ by
    rw [Real.exp_neg, show (n : ℝ) = (n : ℝ) * 1 by ring, Real.exp_nat_mul, one_div, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) he_gt2.le n)
  have him_re : ∀ (c : ℝ), (c * I * m).re = -10 * c := fun c ↦ by
    have hm_def : m = 1 / 2 + 10 * I := rfl
    simp [hm_def, mul_re, add_re]; ring
  have hnorm_exp : ∀ (c : ℝ), ‖Complex.exp (c * I * m)‖ = Real.exp (-10 * c) := fun c ↦ by
    rw [Complex.norm_exp, him_re]
  have hd0_lb : 1 / 24 ≤ ‖d₀‖ := by
    have h2m : ‖Complex.exp (2 * I * m)‖ ≤ 1 := by
      rw [show (2 : ℂ) * I * m = ((2 : ℝ) : ℂ) * I * m by norm_num, hnorm_exp, neg_mul]
      exact hexp_neg_le (by norm_num)
    have hL0_lb : 1 / 2 ≤ ‖L₀‖ := by
      have hden : ‖1 + Complex.exp (2 * I * m)‖ ≤ 2 := by
        calc ‖1 + Complex.exp (2 * I * m)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (2 * I * m)‖ :=
            norm_add_le _ _
          _ ≤ 1 + 1 := by rw [norm_one]; linarith
          _ = 2 := by norm_num
      have hpos : 0 < ‖1 + Complex.exp (2 * I * m)‖ := norm_pos_iff.mpr (by
        intro h0
        have hn : ‖(1 : ℂ)‖ = ‖Complex.exp (2 * I * m)‖ := by
          have := eq_neg_of_add_eq_zero_right h0
          rw [this, norm_neg]
        have hlt : ‖Complex.exp (2 * I * m)‖ < 1 := by
          rw [show (2 : ℂ) * I * m = ((2 : ℝ) : ℂ) * I * m by norm_num, hnorm_exp]
          exact Real.exp_lt_one_iff.mpr (by norm_num)
        rw [norm_one] at hn; linarith)
      rw [show L₀ = (1 + Complex.exp (2 * I * m))⁻¹ from rfl, norm_inv]
      calc (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := one_div 2
        _ ≤ ‖1 + Complex.exp (2 * I * m)‖⁻¹ := inv_anti₀ hpos hden
    have h85_lb : 1 / 2 ≤ ‖1 + Complex.exp (8 * I * m / 5)‖ := by
      have h85 : ‖Complex.exp (8 * I * m / 5)‖ ≤ 1 / 2 := by
        rw [show 8 * I * m / 5 = ((8 / 5 : ℝ) : ℂ) * I * m by push_cast; ring, hnorm_exp]
        exact (Real.exp_le_exp.mpr (by norm_num : -10 * (8 / 5 : ℝ) ≤ -1)).trans
          (by simpa using hexp_neg_pow_le 1)
      have := norm_sub_norm_le (1 : ℂ) (-Complex.exp (8 * I * m / 5))
      rw [sub_neg_eq_add, norm_one, norm_neg] at this
      linarith
    have h15_lb : 1 / 9 < ‖Complex.exp (I * m / 5)‖ := by
      rw [show I * m / 5 = ((1 / 5 : ℝ) : ℂ) * I * m by push_cast; ring, hnorm_exp,
        show -10 * (1 / 5 : ℝ) = -(2 : ℕ) by norm_num, Real.exp_neg,
        show ((2 : ℕ) : ℝ) = (2 : ℕ) * 1 by ring, Real.exp_nat_mul]
      have hsq : (Real.exp 1) ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
      simpa [one_div] using (inv_lt_inv₀ (by norm_num) (by positivity)).mpr hsq
    have h35_ub : ‖Complex.exp (3 * I * m / 5)‖ ≤ 1 / 64 := by
      rw [show 3 * I * m / 5 = ((3 / 5 : ℝ) : ℂ) * I * m by push_cast; ring, hnorm_exp,
        show -10 * (3 / 5 : ℝ) = -(6 : ℕ) by norm_num]
      exact (hexp_neg_pow_le 6).trans (by norm_num)
    have hsum_lb : 1 / 12 ≤ ‖Complex.exp (I * m / 5) + Complex.exp (3 * I * m / 5)‖ := by
      have := norm_sub_norm_le (Complex.exp (I * m / 5)) (-Complex.exp (3 * I * m / 5))
      rw [sub_neg_eq_add, norm_neg] at this
      linarith
    have hd0_norm : ‖d₀‖ = 2 * ‖L₀‖ * ‖1 + Complex.exp (8 * I * m / 5)‖ *
        ‖Complex.exp (I * m / 5) + Complex.exp (3 * I * m / 5)‖ := by
      simp only [d₀, norm_mul, norm_neg, norm_ofNat]
    rw [hd0_norm]
    have hm1 : 1 / 2 ≤ 2 * ‖L₀‖ * ‖1 + Complex.exp (8 * I * m / 5)‖ := by nlinarith
    nlinarith
  have hd1_ub : ‖d₁‖ ≤ 1 / 64 := by
    have h10m : ‖Complex.exp (10 * I * m)‖ ≤ 1 / 2 := by
      rw [show (10 : ℂ) * I * m = ((10 : ℝ) : ℂ) * I * m by norm_num, hnorm_exp]
      exact (Real.exp_le_exp.mpr (by norm_num : -10 * (10 : ℝ) ≤ -1)).trans
        (by simpa using hexp_neg_pow_le 1)
    have hL1_ub : ‖L₁‖ ≤ 2 := by
      have hden_lb : 1 / 2 ≤ ‖1 + Complex.exp (10 * I * m)‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-Complex.exp (10 * I * m))
        rw [sub_neg_eq_add, norm_one, norm_neg] at this
        linarith
      rw [show L₁ = (1 + Complex.exp (10 * I * m))⁻¹ from rfl, norm_inv]
      calc ‖1 + Complex.exp (10 * I * m)‖⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hden_lb
        _ = 2 := by norm_num
    have h8m_ub : ‖1 + Complex.exp (8 * I * m)‖ ≤ 2 := by
      have h8m : ‖Complex.exp (8 * I * m)‖ ≤ 1 := by
        rw [show (8 : ℂ) * I * m = ((8 : ℝ) : ℂ) * I * m by norm_num, hnorm_exp, neg_mul]
        exact hexp_neg_le (by norm_num)
      calc ‖1 + Complex.exp (8 * I * m)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (8 * I * m)‖ := norm_add_le _ _
        _ ≤ 1 + 1 := by rw [norm_one]; linarith
        _ = 2 := by norm_num
    have h1m_ub : ‖Complex.exp (I * m)‖ ≤ 1 / 1024 := by
      rw [show I * m = ((1 : ℝ) : ℂ) * I * m by norm_num, hnorm_exp,
        show -10 * (1 : ℝ) = -(10 : ℕ) by norm_num]
      exact (hexp_neg_pow_le 10).trans (by norm_num)
    have h3m_ub : ‖Complex.exp (3 * I * m)‖ ≤ 1 / 1024 := by
      rw [show (3 : ℂ) * I * m = ((3 : ℝ) : ℂ) * I * m by norm_num, hnorm_exp]
      exact (Real.exp_le_exp.mpr (by norm_num : -10 * (3 : ℝ) ≤ -(10 : ℕ))).trans
        ((hexp_neg_pow_le 10).trans (by norm_num))
    have hsum_ub : ‖Complex.exp (I * m) + Complex.exp (3 * I * m)‖ ≤ 1 / 512 := by
      calc ‖Complex.exp (I * m) + Complex.exp (3 * I * m)‖
          ≤ ‖Complex.exp (I * m)‖ + ‖Complex.exp (3 * I * m)‖ := norm_add_le _ _
        _ ≤ 1 / 1024 + 1 / 1024 := add_le_add h1m_ub h3m_ub
        _ = 1 / 512 := by norm_num
    have hd1_norm : ‖d₁‖ = 2 * ‖L₁‖ * ‖1 + Complex.exp (8 * I * m)‖ *
        ‖Complex.exp (I * m) + Complex.exp (3 * I * m)‖ := by
      simp only [d₁, norm_mul, norm_neg, norm_ofNat]
    rw [hd1_norm]
    have hL1_nn : 0 ≤ ‖L₁‖ := norm_nonneg _
    have h8m_nn : 0 ≤ ‖1 + Complex.exp (8 * I * m)‖ := norm_nonneg _
    have hm1 : 2 * ‖L₁‖ * ‖1 + Complex.exp (8 * I * m)‖ ≤ 8 := by nlinarith
    calc 2 * ‖L₁‖ * ‖1 + Complex.exp (8 * I * m)‖ *
          ‖Complex.exp (I * m) + Complex.exp (3 * I * m)‖
        ≤ 8 * (1 / 512) := mul_le_mul hm1 hsum_ub (norm_nonneg _) (by positivity)
      _ = 1 / 64 := by norm_num
  intro heq
  have hsub : -(d₀ + d₁) = 0 := by
    have hs := sub_eq_zero.mpr heq
    rw [show Complex.exp (I * m * (3 / 5)) = Complex.exp (3 * I * m / 5) by congr 1; ring,
      show Complex.exp (I * m * (1 / 5)) = Complex.exp (I * m / 5) by congr 1; ring,
      show Complex.exp (4 * I * m * (1 / 5)) = Complex.exp (4 * I * m / 5) by congr 1; ring,
      show Complex.exp (I * m * 3) = Complex.exp (3 * I * m) by congr 1; ring,
      show Complex.exp (4 * I * 2 * m * (1 / 5)) = Complex.exp (8 * I * m / 5) by congr 1; ring,
      show Complex.exp (4 * I * 2 * m) = Complex.exp (8 * I * m) by congr 1; ring] at hs
    have hd_eq : -(d₀ + d₁) =
        (2 * Complex.exp (3 * I * m / 5) * (L₀ + Complex.exp (4 * I * m / 5) * L₀ +
            (L₀ + Complex.exp (8 * I * m / 5) * L₀)) +
          2 * Complex.exp (3 * I * m) * (L₁ + Complex.exp (4 * I * m) * L₁ +
            (L₁ + Complex.exp (8 * I * m) * L₁))) -
        (2 * Complex.exp (3 * I * m / 5) * (L₀ + Complex.exp (4 * I * m / 5) * L₀) +
          -(2 * Complex.exp (I * m / 5) * (L₀ + Complex.exp (8 * I * m / 5) * L₀)) +
          (2 * Complex.exp (3 * I * m) * (L₁ + Complex.exp (4 * I * m) * L₁) +
            -(2 * Complex.exp (I * m) * (L₁ + Complex.exp (8 * I * m) * L₁)))) := by
      simp only [d₀, d₁]; ring
    rw [hd_eq, hs]
  have hnorm0 : ‖-(d₀ + d₁)‖ = 0 := by rw [hsub, norm_zero]
  rw [norm_neg] at hnorm0
  have hlb : ‖d₀‖ - ‖d₁‖ ≤ ‖d₀ + d₁‖ := by
    have := norm_sub_norm_le d₀ (-d₁)
    simpa [sub_neg_eq_add, norm_neg] using this
  linarith

/-- Disproof of the literal sign `+2 e^{i\pi(j+z)}` in Example 4.6 (`\label{eq4}`,
`amsproc-template.tex:355-367`, `arXiv:2309.03342v1`) at $x = \pi / 4, n = 1, z = 1$. -/
theorem erratum_example_4_6_sign :
    (∑ p ∈ Finset.range (1 + 1), ∑ j ∈ Finset.Icc (1 : ℕ) 1,
        2 * Complex.exp (I * Real.pi * ((j : ℂ) + (1 : ℕ))) *
          ((2 * (1 : ℕ) + 1 : ℂ) ^ ((p : ℤ) - 1)) *
          (Complex.cos ((Real.pi / 4 : ℂ) * (2 * (1 : ℕ) + 1) ^ p))⁻¹ *
          ((2 * (1 : ℕ) + 1 : ℂ) *
              Complex.tan ((Real.pi / 4 : ℂ) * (2 * (1 : ℕ) + 1) ^ p) *
              Complex.cos (2 * j * (Real.pi / 4 : ℂ) *
                ((2 * (1 : ℕ) + 1 : ℂ) ^ ((p : ℤ) - 1))) -
            2 * j * Complex.sin (2 * j * (Real.pi / 4 : ℂ) *
              ((2 * (1 : ℕ) + 1 : ℂ) ^ ((p : ℤ) - 1))))) +
      (∑ p ∈ Finset.range (1 + 1),
        (1 - Complex.exp (I * Real.pi * (1 : ℕ))) * (2 * (1 : ℕ) + 1 : ℂ) ^ p *
          Complex.tan ((Real.pi / 4 : ℂ) * (2 * (1 : ℕ) + 1) ^ p) *
          (Complex.cos ((Real.pi / 4 : ℂ) * (2 * (1 : ℕ) + 1) ^ p))⁻¹) ≠
      (1 / (8 * ((1 : ℕ) : ℂ) + 4)) * ((Complex.cos ((Real.pi / 4 : ℂ) / (2 * (1 : ℕ) + 1)))⁻¹ ^ 2 *
        ((2 * ((1 : ℕ) : ℂ) + 1) ^ (1 + 1) *
            (2 * Complex.sin ((Real.pi / 4 : ℂ) * (2 * (1 : ℕ) + 1) ^ 1) -
              Complex.sin ((Real.pi / 4 : ℂ) * (2 / (2 * ((1 : ℕ) : ℂ) + 1) -
                (2 * (1 : ℕ) + 1) ^ 1)) +
              Complex.sin ((Real.pi / 4 : ℂ) * ((2 * ((1 : ℕ) : ℂ) + 1) ^ 1 +
                2 / (2 * (1 : ℕ) + 1)))) -
          Complex.sin ((Real.pi / 4 : ℂ) * (1 / (2 * ((1 : ℕ) : ℂ) + 1) -
            2 * (2 * (1 : ℕ) + 1) ^ 1)) -
          Complex.sin ((Real.pi / 4 : ℂ) * (2 * (2 * ((1 : ℕ) : ℂ) + 1) ^ 1 +
            1 / (2 * (1 : ℕ) + 1))) -
          2 * Complex.sin ((Real.pi / 4 : ℂ) / (2 * (1 : ℕ) + 1))) *
        (Complex.cos ((Real.pi / 4 : ℂ) * (2 * (1 : ℕ) + 1) ^ 1))⁻¹ ^ 2) := by
  have hc_bot : Complex.cos ((Real.pi / 4 : ℂ) / (2 * (1 : ℕ) + 1)) ≠ 0 := by
    rw [show (Real.pi / 4 : ℂ) / (2 * ((1 : ℕ) : ℂ) + 1) = ((Real.pi / 12 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_cos]
    exact ofReal_ne_zero.mpr (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
  have hc_step : ∀ p ≤ 1, Complex.cos ((Real.pi / 4 : ℂ) * (2 * (1 : ℕ) + 1) ^ p) ≠ 0 := by
    intro p hp
    rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
    · rw [pow_zero, mul_one, show (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cos, Real.cos_pi_div_four]
      exact ofReal_ne_zero.mpr (by positivity)
    · rw [pow_one, show (Real.pi / 4 : ℂ) * (2 * (1 : ℕ) + 1) = ((Real.pi - Real.pi / 4 : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_cos, Real.cos_pi_sub, Real.cos_pi_div_four]
      exact ofReal_ne_zero.mpr (neg_ne_zero.mpr (by positivity))
  have hrep := trig_double_sum_repaired (Real.pi / 4) 1 1 hc_bot hc_step
  intro hlit
  have hdiff := hlit.trans hrep.symm
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Finset.Icc_self,
    Finset.sum_singleton, Nat.cast_one, Nat.cast_zero, zero_sub, sub_self, zpow_zero, zpow_neg_one,
    pow_zero, pow_one, mul_one] at hdiff
  have hexp2 : Complex.exp (I * Real.pi * (1 + 1)) = 1 := by
    rw [show I * (Real.pi : ℂ) * (1 + 1) = 2 * Real.pi * I by ring, Complex.exp_two_pi_mul_I]
  have hcos4 : Complex.cos (Real.pi / 4 : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [show (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos, Real.cos_pi_div_four]
  have htan4 : Complex.tan (Real.pi / 4 : ℂ) = 1 := by
    rw [show (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_tan, Real.tan_pi_div_four, ofReal_one]
  have hcos34 : Complex.cos ((Real.pi / 4 : ℂ) * (2 + 1)) = -((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [show (Real.pi / 4 : ℂ) * (2 + 1) = ((Real.pi - Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, Real.cos_pi_sub, Real.cos_pi_div_four, ofReal_neg]
  have htan34 : Complex.tan ((Real.pi / 4 : ℂ) * (2 + 1)) = -1 := by
    rw [show (Real.pi / 4 : ℂ) * (2 + 1) = ((Real.pi - Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_tan, Real.tan_pi_sub, Real.tan_pi_div_four]; push_cast; rfl
  have hcos6 : Complex.cos (2 * (Real.pi / 4 : ℂ) * (2 + 1 : ℂ)⁻¹) =
      ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    rw [show 2 * (Real.pi / 4 : ℂ) * (2 + 1 : ℂ)⁻¹ = ((Real.pi / 6 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_cos, Real.cos_pi_div_six]
  have hsin6 : Complex.sin (2 * (Real.pi / 4 : ℂ) * (2 + 1 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [show 2 * (Real.pi / 4 : ℂ) * (2 + 1 : ℂ)⁻¹ = ((Real.pi / 6 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_sin, Real.sin_pi_div_six]; push_cast; rfl
  have hcos2 : Complex.cos (2 * (Real.pi / 4 : ℂ)) = 0 := by
    rw [show 2 * (Real.pi / 4 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, Real.cos_pi_div_two, ofReal_zero]
  have hsin2 : Complex.sin (2 * (Real.pi / 4 : ℂ)) = 1 := by
    rw [show 2 * (Real.pi / 4 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin, Real.sin_pi_div_two, ofReal_one]
  rw [hexp2, hcos4, htan4, hcos34, htan34, hcos6, hsin6, hcos2, hsin2, inv_neg] at hdiff
  have hval : (4 : ℂ) * (((Real.sqrt 2 / 2 : ℝ) : ℂ))⁻¹ *
      (((Real.sqrt 3 / 2 : ℝ) : ℂ) + 5 / 3) = 0 := by
    linear_combination hdiff
  have hbr_c : (((Real.sqrt 3 / 2 : ℝ) : ℂ) + 5 / 3) ≠ 0 := fun h0 ↦ by
    have hr := congrArg re h0
    norm_num at hr
    linarith [Real.sqrt_nonneg 3]
  have hpos : (((Real.sqrt 2 / 2 : ℝ) : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero (ofReal_ne_zero.mpr (by positivity))
  exact mul_ne_zero (mul_ne_zero (by norm_num) hpos) hbr_c hval

/-- Disproof of the literal nesting in Example 5.1 (`\label{eq_catalan}`,
`amsproc-template.tex:409-417`, `arXiv:2309.03342v1`) at $n = 1, z = 3$, where placing
$16 C ((-1)^z - 1)$ inside $\sum_{j=1}^z$ multiplies it by $z = 3$ rather than $1$. -/
theorem erratum_example_5_1_catalan_nesting :
    (∑ p ∈ Finset.range (1 + 1), ∑ j ∈ Finset.Icc (1 : ℕ) 3,
        ((2 * (3 : ℝ) + 1) ^ (-(2 * (p : ℤ)))) *
          (16 * Real.catalanConstant * ((-1 : ℝ) ^ (3 : ℕ) - 1) +
            (-1 : ℝ) ^ (j + 3) *
              (Real.polygamma 1 ((-2 * (j : ℝ) + 2 * 3 + 1) / (8 * 3 + 4)) +
                Real.polygamma 1 ((2 * (j : ℝ) + 2 * 3 + 1) / (8 * 3 + 4)) -
                Real.polygamma 1 ((-2 * (j : ℝ) + 6 * 3 + 3) / (8 * 3 + 4)) -
                Real.polygamma 1 ((2 * (j : ℝ) + 6 * 3 + 3) / (8 * 3 + 4))))) ≠
      16 * Real.catalanConstant *
        ((2 * (3 : ℝ) + 1) ^ 2 - (2 * (3 : ℝ) + 1) ^ (-(2 * (1 : ℤ)))) := by
  have hrep := polygamma_catalan_double_sum_repaired 1 3
  intro hlit
  have hdiff := hlit.trans hrep.symm
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero,
    Nat.cast_one, mul_zero, mul_one, neg_zero, zpow_zero, one_mul, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hdiff
  rw [show (Finset.Icc (1 : ℕ) 3).card = 3 by decide] at hdiff
  norm_num at hdiff
  linarith [Real.catalanConstant_pos]

/-- Disproof of the literal right-hand side in Example 5.2 (`amsproc-template.tex:425-430`,
`arXiv:2309.03342v1`) at $z = 3$. -/
theorem erratum_example_5_2_catalan_rhs :
    (∑ j ∈ Finset.Icc (1 : ℕ) 3,
        ((2 * (3 : ℝ) + 1) ^ 2 * (-1 : ℝ) ^ (j + 3) / (4 * 3 * (3 + 1))) *
          (Real.polygamma 1 ((-2 * (j : ℝ) + 2 * 3 + 1) / (8 * 3 + 4)) +
            Real.polygamma 1 ((2 * (j : ℝ) + 2 * 3 + 1) / (8 * 3 + 4)) -
            Real.polygamma 1 ((-2 * (j : ℝ) + 6 * 3 + 3) / (8 * 3 + 4)) -
            Real.polygamma 1 ((2 * (j : ℝ) + 6 * 3 + 3) / (8 * 3 + 4)))) ≠
      4 * Real.catalanConstant * (2 * (3 : ℝ) + 1) ^ 2 *
        (4 * (3 : ℝ) - (-1 : ℝ) ^ (3 : ℕ) + 5) / (3 + 1) := by
  have hrep := polygamma_catalan_sum_repaired (z := 3) (by decide)
  norm_num at hrep
  intro hlit
  norm_num at hlit
  linarith [Real.catalanConstant_pos, hlit.symm.trans hrep]

private lemma real_gamma_three_quarters_lt_one_quarter :
    Real.Gamma (3 / 4) < Real.Gamma (1 / 4) := by
  have h74_le : Real.Gamma (7 / 4) ≤ 1 := by
    have h74 : Real.Gamma (7 / 4) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (3 / 4 : ℝ) := by
      rw [Real.Gamma_eq_integral (by norm_num)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      norm_num
    have h1 : Real.Gamma 1 = ∫ t in Ioi (0 : ℝ), Real.exp (-t) * (1 : ℝ) := by
      rw [Real.Gamma_eq_integral zero_lt_one]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp
    have h2 : Real.Gamma 2 = ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t := by
      rw [Real.Gamma_eq_integral zero_lt_two]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      norm_num
    have hint74 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ (3 / 4 : ℝ)) (Ioi 0) := by
      simpa [show (7 / 4 : ℝ) - 1 = 3 / 4 by norm_num] using
        Real.GammaIntegral_convergent (s := 7 / 4) (by norm_num)
    have hint1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * (1 : ℝ)) (Ioi 0) := by
      simpa using Real.GammaIntegral_convergent (s := 1) zero_lt_one
    have hint2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t) (Ioi 0) := by
      simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
        Real.GammaIntegral_convergent (s := 2) zero_lt_two
    have hint_rhs : IntegrableOn
        (fun t : ℝ ↦ (3 / 4 : ℝ) * (Real.exp (-t) * t) +
          (1 / 4 : ℝ) * (Real.exp (-t) * (1 : ℝ))) (Ioi 0) :=
      (hint2.const_mul (3 / 4 : ℝ)).add (hint1.const_mul (1 / 4 : ℝ))
    have hle : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (3 / 4 : ℝ) ≤
        ∫ t in Ioi (0 : ℝ), ((3 / 4 : ℝ) * (Real.exp (-t) * t) +
          (1 / 4 : ℝ) * (Real.exp (-t) * (1 : ℝ))) := by
      refine setIntegral_mono_on hint74 hint_rhs measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      have hy := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num : (0 : ℝ) ≤ 1 / 4) ht.le zero_le_one (by norm_num)
      rw [Real.one_rpow, mul_one] at hy
      have := mul_le_mul_of_nonneg_left hy (Real.exp_pos (-t)).le
      linarith
    rw [integral_add (hint2.const_mul _) (hint1.const_mul _),
      integral_const_mul, integral_const_mul, ← h1, ← h2,
      Real.Gamma_one, Real.Gamma_two] at hle
    linarith
  have h34_le : Real.Gamma (3 / 4) ≤ 4 / 3 := by
    have hrec := Real.Gamma_add_one (s := 3 / 4) (by norm_num)
    rw [show (3 / 4 : ℝ) + 1 = 7 / 4 by norm_num] at hrec
    linarith
  have hrefl : Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = Real.pi * Real.sqrt 2 := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 4)
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
      show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four] at h
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    rw [h, div_div_eq_mul_div, div_eq_iff hs2, mul_assoc, Real.mul_self_sqrt zero_le_two]
  have h34_pos : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]; norm_num
  have hprod_gt : (3 : ℝ) < Real.Gamma (1 / 4) * Real.Gamma (3 / 4) := by
    rw [hrefl]; nlinarith [Real.pi_gt_three]
  nlinarith

private lemma complex_gamma_quarter_ratio :
    (3 : ℂ) * Complex.Gamma (-3 / 4) / Complex.Gamma (-1 / 4) =
      Complex.Gamma (1 / 4) / Complex.Gamma (3 / 4) := by
  have hg14 : Complex.Gamma (-1 / 4) ≠ 0 := Complex.Gamma_ne_zero fun m hm ↦ by
    have hr := congrArg re hm; rcases m with _ | m <;> norm_num at hr
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [show (1 / 4 : ℂ) = -3 / 4 + 1 by ring, show (3 / 4 : ℂ) = -1 / 4 + 1 by ring,
    Complex.Gamma_add_one _ (by norm_num), Complex.Gamma_add_one _ (by norm_num)]
  field_simp [hg14]

/-- Disproof of the literal phase-factor nesting in Example 5.9 (`\label{eq:gamma}`,
`amsproc-template.tex:530-536`, `arXiv:2309.03342v1`) at $n = 1, z = 3$. -/
theorem erratum_example_5_9_gamma_prod_nesting :
    (∏ p ∈ Finset.range (1 + 1), ∏ j ∈ Finset.Icc (1 : ℕ) 3,
        (I * ((2 * (3 : ℂ) + 1) ^ p)) ^
            ((-1 : ℂ) ^ (j + 3) + (((-1 : ℂ) ^ (3 : ℕ) - 1) / 2)) *
          ((Complex.Gamma ((-2 * (j : ℂ) + 6 * 3 + 3) / (8 * 3 + 4)) *
              Complex.Gamma ((j : ℂ) / (4 * 3 + 2) + 3 / 4)) /
            (Complex.Gamma ((-2 * (j : ℂ) + 2 * 3 + 1) / (8 * 3 + 4)) *
              Complex.Gamma ((j : ℂ) / (4 * 3 + 2) + 1 / 4))) ^ ((-1 : ℤ) ^ (j + 3))) ≠
      ((2 * (3 : ℝ) + 1 : ℝ) : ℂ) ^ ((-(1 : ℝ) - 1) / 2 : ℂ) *
        (3 * Complex.Gamma (-3 / 4) / Complex.Gamma (-1 / 4)) ^ ((-1 : ℤ) ^ (3 : ℕ) - 1) := by
  have hrep := gamma_double_prod_repaired 1 3
  simp only [Nat.cast_one, Nat.cast_ofNat] at hrep
  have hlhs_eq : (∏ p ∈ Finset.range (1 + 1), ∏ j ∈ Finset.Icc (1 : ℕ) 3,
        (I * ((2 * (3 : ℂ) + 1) ^ p)) ^
            ((-1 : ℂ) ^ (j + 3) + (((-1 : ℂ) ^ (3 : ℕ) - 1) / 2)) *
          ((Complex.Gamma ((-2 * (j : ℂ) + 6 * 3 + 3) / (8 * 3 + 4)) *
              Complex.Gamma ((j : ℂ) / (4 * 3 + 2) + 3 / 4)) /
            (Complex.Gamma ((-2 * (j : ℂ) + 2 * 3 + 1) / (8 * 3 + 4)) *
              Complex.Gamma ((j : ℂ) / (4 * 3 + 2) + 1 / 4))) ^ ((-1 : ℤ) ^ (j + 3))) =
      (∏ p ∈ Finset.range (1 + 1), (I * ((2 * (3 : ℂ) + 1) ^ p)) ^ (-2 : ℤ)) *
        (∏ p ∈ Finset.range (1 + 1),
          (I * ((2 * (3 : ℂ) + 1) ^ p)) ^ (((-1 : ℂ) ^ (3 : ℕ) - 1) / 2) *
            ∏ j ∈ Finset.Icc (1 : ℕ) 3,
              (I * ((2 * (3 : ℂ) + 1) ^ p)) ^ ((-1 : ℂ) ^ (j + 3)) *
                ((Complex.Gamma ((-2 * (j : ℂ) + 6 * 3 + 3) / (8 * 3 + 4)) *
                    Complex.Gamma ((j : ℂ) / (4 * 3 + 2) + 3 / 4)) /
                  (Complex.Gamma ((-2 * (j : ℂ) + 2 * 3 + 1) / (8 * 3 + 4)) *
                    Complex.Gamma ((j : ℂ) / (4 * 3 + 2) + 1 / 4))) ^ ((-1 : ℤ) ^ (j + 3))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    set w : ℂ := I * ((2 * (3 : ℂ) + 1) ^ p)
    have hw : w ≠ 0 := mul_ne_zero I_ne_zero (pow_ne_zero p (by norm_num))
    have hsplit : ∀ j : ℕ,
        w ^ ((-1 : ℂ) ^ (j + 3) + (((-1 : ℂ) ^ (3 : ℕ) - 1) / 2)) =
          w ^ ((-1 : ℂ) ^ (j + 3)) * w⁻¹ := fun j ↦ by
      rw [Complex.cpow_add _ _ hw]
      norm_num [Complex.cpow_neg_one]
    have hfac : ∀ j ∈ Finset.Icc (1 : ℕ) 3,
        w ^ ((-1 : ℂ) ^ (j + 3) + (((-1 : ℂ) ^ (3 : ℕ) - 1) / 2)) *
          ((Complex.Gamma ((-2 * (j : ℂ) + 6 * 3 + 3) / (8 * 3 + 4)) *
              Complex.Gamma ((j : ℂ) / (4 * 3 + 2) + 3 / 4)) /
            (Complex.Gamma ((-2 * (j : ℂ) + 2 * 3 + 1) / (8 * 3 + 4)) *
              Complex.Gamma ((j : ℂ) / (4 * 3 + 2) + 1 / 4))) ^ ((-1 : ℤ) ^ (j + 3)) =
        w⁻¹ * (w ^ ((-1 : ℂ) ^ (j + 3)) *
          ((Complex.Gamma ((-2 * (j : ℂ) + 6 * 3 + 3) / (8 * 3 + 4)) *
              Complex.Gamma ((j : ℂ) / (4 * 3 + 2) + 3 / 4)) /
            (Complex.Gamma ((-2 * (j : ℂ) + 2 * 3 + 1) / (8 * 3 + 4)) *
              Complex.Gamma ((j : ℂ) / (4 * 3 + 2) + 1 / 4))) ^ ((-1 : ℤ) ^ (j + 3))) :=
        fun j _ ↦ by
      rw [hsplit j]; ring
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const,
      show (Finset.Icc (1 : ℕ) 3).card = 3 by decide,
      show (((-1 : ℂ) ^ (3 : ℕ) - 1) / 2 : ℂ) = -1 by norm_num, Complex.cpow_neg_one]
    simp only [zpow_neg, zpow_two, mul_inv_rev]; ring
  have hpre : (∏ p ∈ Finset.range (1 + 1), (I * ((2 * (3 : ℂ) + 1) ^ p)) ^ (-2 : ℤ)) =
      (1 / 49 : ℂ) := by
    rw [Finset.prod_range_succ, Finset.range_one, Finset.prod_singleton]
    norm_num [zpow_neg, zpow_two, mul_pow, Complex.I_sq]
  rw [hlhs_eq, hpre, hrep]
  have hbase_ne : ((2 * (3 : ℝ) + 1 : ℝ) : ℂ) ^ ((-(1 : ℝ) - 1) / 2 : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num)]
    exact Complex.exp_ne_zero _
  intro heq
  have hpow : (1 / 49 : ℂ) * (3 * Complex.Gamma (-3 / 4) / Complex.Gamma (-1 / 4)) ^ (-4 : ℤ) =
      (3 * Complex.Gamma (-3 / 4) / Complex.Gamma (-1 / 4)) ^ (-2 : ℤ) := by
    have heq' : ((2 * (3 : ℝ) + 1 : ℝ) : ℂ) ^ ((-(1 : ℝ) - 1) / 2 : ℂ) *
        ((1 / 49 : ℂ) * (3 * Complex.Gamma (-3 / 4) / Complex.Gamma (-1 / 4)) ^ (-4 : ℤ)) =
      ((2 * (3 : ℝ) + 1 : ℝ) : ℂ) ^ ((-(1 : ℝ) - 1) / 2 : ℂ) *
        ((3 * Complex.Gamma (-3 / 4) / Complex.Gamma (-1 / 4)) ^ (-2 : ℤ)) := by
      rw [show (1 + 1 : ℤ) * ((-1 : ℤ) ^ (3 : ℕ) - 1) = (-4 : ℤ) by decide,
        show ((-1 : ℤ) ^ (3 : ℕ) - 1) = (-2 : ℤ) by decide] at heq
      linear_combination heq
    exact mul_left_cancel₀ hbase_ne heq'
  rw [complex_gamma_quarter_ratio] at hpow
  have hreal : (1 / 49 : ℝ) * (Real.Gamma (1 / 4) / Real.Gamma (3 / 4))⁻¹ ^ (4 : ℕ) =
      (Real.Gamma (1 / 4) / Real.Gamma (3 / 4))⁻¹ ^ (2 : ℕ) := by
    apply Complex.ofReal_inj.mp
    push_cast
    rw [← Complex.Gamma_ofReal (1 / 4), ← Complex.Gamma_ofReal (3 / 4),
      inv_pow, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_neg]
    norm_num at hpow ⊢
    exact hpow
  have hpos3 : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hr_gt : 1 < Real.Gamma (1 / 4) / Real.Gamma (3 / 4) :=
    (one_lt_div hpos3).mpr real_gamma_three_quarters_lt_one_quarter
  set r : ℝ := Real.Gamma (1 / 4) / Real.Gamma (3 / 4)
  have hr_ne : r ≠ 0 := (zero_lt_one.trans hr_gt).ne'
  have h49 : (1 : ℝ) = 49 * r ^ 2 := by
    have hmul : (1 / 49 : ℝ) * (r⁻¹ ^ 4 * (49 * r ^ 4)) = r⁻¹ ^ 2 * (49 * r ^ 4) := by
      have := congrArg (· * (49 * r ^ 4)) hreal
      linear_combination this
    field_simp [hr_ne] at hmul
    linarith
  nlinarith

/-- Disproof of the literal right-hand exponent `(-1)^z - 1` (missing the factor `n + 1`) in
Example 5.9 (`\label{eq:gamma}`, `amsproc-template.tex:530-536`, `arXiv:2309.03342v1`) at
$n = 1, z = 1$. -/
theorem erratum_example_5_9_gamma_prod_exponent :
    (∏ p ∈ Finset.range (1 + 1), ∏ j ∈ Finset.Icc (1 : ℕ) 1,
        (I * ((2 * (1 : ℂ) + 1) ^ p)) ^
            ((-1 : ℂ) ^ (j + 1) + (((-1 : ℂ) ^ (1 : ℕ) - 1) / 2)) *
          ((Complex.Gamma ((-2 * (j : ℂ) + 6 * 1 + 3) / (8 * 1 + 4)) *
              Complex.Gamma ((j : ℂ) / (4 * 1 + 2) + 3 / 4)) /
            (Complex.Gamma ((-2 * (j : ℂ) + 2 * 1 + 1) / (8 * 1 + 4)) *
              Complex.Gamma ((j : ℂ) / (4 * 1 + 2) + 1 / 4))) ^ ((-1 : ℤ) ^ (j + 1))) ≠
      ((2 * (1 : ℝ) + 1 : ℝ) : ℂ) ^ ((-(1 : ℝ) - 1) / 2 : ℂ) *
        (3 * Complex.Gamma (-3 / 4) / Complex.Gamma (-1 / 4)) ^ ((-1 : ℤ) ^ (1 : ℕ) - 1) := by
  have hrep := gamma_double_prod_repaired 1 1
  simp only [Nat.cast_one] at hrep
  have hlhs_eq : (∏ p ∈ Finset.range (1 + 1), ∏ j ∈ Finset.Icc (1 : ℕ) 1,
        (I * ((2 * (1 : ℂ) + 1) ^ p)) ^
            ((-1 : ℂ) ^ (j + 1) + (((-1 : ℂ) ^ (1 : ℕ) - 1) / 2)) *
          ((Complex.Gamma ((-2 * (j : ℂ) + 6 * 1 + 3) / (8 * 1 + 4)) *
              Complex.Gamma ((j : ℂ) / (4 * 1 + 2) + 3 / 4)) /
            (Complex.Gamma ((-2 * (j : ℂ) + 2 * 1 + 1) / (8 * 1 + 4)) *
              Complex.Gamma ((j : ℂ) / (4 * 1 + 2) + 1 / 4))) ^ ((-1 : ℤ) ^ (j + 1))) =
      (∏ p ∈ Finset.range (1 + 1),
        (I * ((2 * (1 : ℂ) + 1) ^ p)) ^ (((-1 : ℂ) ^ (1 : ℕ) - 1) / 2) *
          ∏ j ∈ Finset.Icc (1 : ℕ) 1,
            (I * ((2 * (1 : ℂ) + 1) ^ p)) ^ ((-1 : ℂ) ^ (j + 1)) *
              ((Complex.Gamma ((-2 * (j : ℂ) + 6 * 1 + 3) / (8 * 1 + 4)) *
                  Complex.Gamma ((j : ℂ) / (4 * 1 + 2) + 3 / 4)) /
                (Complex.Gamma ((-2 * (j : ℂ) + 2 * 1 + 1) / (8 * 1 + 4)) *
                  Complex.Gamma ((j : ℂ) / (4 * 1 + 2) + 1 / 4))) ^ ((-1 : ℤ) ^ (j + 1))) := by
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp only [Finset.Icc_self, Finset.prod_singleton, ← mul_assoc]
    congr 1
    have hw : I * ((2 * (1 : ℂ) + 1) ^ p) ≠ 0 :=
      mul_ne_zero I_ne_zero (pow_ne_zero p (by norm_num))
    rw [Complex.cpow_add _ _ hw, mul_comm]
  rw [hlhs_eq, hrep]
  have hbase_ne : ((2 * (1 : ℝ) + 1 : ℝ) : ℂ) ^ ((-(1 : ℝ) - 1) / 2 : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num)]
    exact Complex.exp_ne_zero _
  intro heq
  have hpow := mul_left_cancel₀ hbase_ne heq
  norm_num at hpow
  rw [show (-(3 / 4) : ℂ) = -3 / 4 by ring, show (-(1 / 4) : ℂ) = -1 / 4 by ring,
    complex_gamma_quarter_ratio] at hpow
  have hreal : (Real.Gamma (1 / 4) / Real.Gamma (3 / 4)) ^ (4 : ℕ) =
      (Real.Gamma (1 / 4) / Real.Gamma (3 / 4)) ^ (2 : ℕ) := by
    apply Complex.ofReal_inj.mp
    push_cast
    rw [← Complex.Gamma_ofReal (1 / 4), ← Complex.Gamma_ofReal (3 / 4),
      show ((1 / 4 : ℝ) : ℂ) = 1 / 4 by norm_num,
      show ((3 / 4 : ℝ) : ℂ) = 3 / 4 by norm_num]
    exact hpow
  have hpos1 : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hpos3 : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hr_gt : 1 < Real.Gamma (1 / 4) / Real.Gamma (3 / 4) :=
    (one_lt_div hpos3).mpr real_gamma_three_quarters_lt_one_quarter
  set r : ℝ := Real.Gamma (1 / 4) / Real.Gamma (3 / 4)
  have hr_ne : r ≠ 0 := (zero_lt_one.trans hr_gt).ne'
  have hsq1 : r ^ 2 = 1 :=
    mul_left_cancel₀ (pow_ne_zero 2 hr_ne) (by linear_combination hreal)
  nlinarith

/-- Disproof of the literal leading minus sign in Table 1 Row 6 (`\label{table:kysymys}`,
`amsproc-template.tex:578-582`, `arXiv:2309.03342v1`). -/
theorem erratum_table1_row6_sign :
    -((Real.Gamma (3 / 28) * Real.Gamma (11 / 28) * Real.Gamma (15 / 28) * Real.Gamma (19 / 28) *
          Real.Gamma (23 / 28) * Real.Gamma (27 / 28)) /
        (Real.Gamma (1 / 28) * Real.Gamma (5 / 28) * Real.Gamma (9 / 28) * Real.Gamma (13 / 28) *
          Real.Gamma (17 / 28) * Real.Gamma (25 / 28))) ≠
      Real.Gamma (-1 / 4) ^ 2 / (9 * Real.sqrt 7 * Real.Gamma (-3 / 4) ^ 2) := by
  have hlhs_pos : 0 < (Real.Gamma (3 / 28) * Real.Gamma (11 / 28) * Real.Gamma (15 / 28) *
        Real.Gamma (19 / 28) * Real.Gamma (23 / 28) * Real.Gamma (27 / 28)) /
      (Real.Gamma (1 / 28) * Real.Gamma (5 / 28) * Real.Gamma (9 / 28) * Real.Gamma (13 / 28) *
        Real.Gamma (17 / 28) * Real.Gamma (25 / 28)) := by
    have hg : ∀ {x : ℝ}, 0 < x → 0 < Real.Gamma x := fun hx ↦ Real.Gamma_pos_of_pos hx
    exact div_pos
      (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (hg (by norm_num)) (hg (by norm_num)))
        (hg (by norm_num))) (hg (by norm_num))) (hg (by norm_num))) (hg (by norm_num)))
      (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (hg (by norm_num)) (hg (by norm_num)))
        (hg (by norm_num))) (hg (by norm_num))) (hg (by norm_num))) (hg (by norm_num)))
  rw [table1_row6_repaired] at hlhs_pos ⊢
  linarith

end Papers.arxiv_2309_03342
