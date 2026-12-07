module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert C. Elliott, Witold A. Krzymień,
   "Corrections, Improvements, and Comments on Some Gradshteyn and Ryzhik Integrals",
   arXiv:2307.14546 (v3), https://arxiv.org/abs/2307.14546. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14546.Derivation

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Integral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Branch-Cut Error Analysis for Gradshteyn–Ryzhik 3.937 1 & 2 (`arXiv:2307.14546v3`, Sections 3–4)

Formalization of the complex half-integer power branch-cut analysis in Section 3 and the
complete sign-error classification (Cases 1, 2, 3, and Overall) in
Section 4 of Elliott and Krzymień (`arXiv:2307.14546v3`), together
with the branch-cut conjugation repair and explicit counterexamples for
`\label{eq:sin_int_old}`, and Section 4.4.

## Main declarations

* `Papers.arxiv_2307_14546.cpow_half_neg_one_counterexample`: the counterexample `z = w = -1`,
  `α = 1/2` (`(-1)^{1/2} (-1)^{1/2} = -1 ≠ 1 = ((-1)(-1))^{1/2}`) of Section 3.
* `Papers.arxiv_2307_14546.cpow_nat_half_mul_eq_ite`, `cpow_neg_nat_half_mul_eq_ite`: general
  half-integer power product laws `z^{±m/2} w^{±m/2} = (±1)^m (zw)^{±m/2}` governed by
  `arg z + arg w ∈ (-π, π]` (Section 3).
* `Papers.arxiv_2307_14546.case1_cpow_eq`, `case2_cpow_eq`, `case3_cpow_eq`: exact sign-error
  characterizations for `X^{m/2} conj(Y)^{m/2}`, `X^{1/2} Y^{1/2}`, and `Y^{-m/2} conj(Y)^{-m/2}`.
* `Papers.arxiv_2307_14546.not_two_of_three_errorConds_and_overall_iff`: mutual-exclusion of
  two-of-three errors and parity equivalence with `overallSignErrorCond`.
* `Papers.arxiv_2307_14546.grOldF_eq`: exact sign relation between `grOldF` and `complexIntegral`.
* `Papers.arxiv_2307_14546.grOldSin_eq_of_not_branchCut`, `grOldCos_eq_of_not_branchCut`,
  `grOldCos_branchCut_counterexample`, `grOldSin_branchCut_counterexample`: branch-cut conjugation
  repair and counterexamples for `\label{eq:sin_int_old}`, and
  Section 4.4.

## Source correspondence

* `main_RCE090123_formatted.tex`:
  - Section 3: multi-valuedness / principal-branch sign flips for
    `z^{m/2} w^{m/2}`.
  - Section 4: Subsections 4.1–4.4.

## Formalization Notes

* Section 2 (`\label{sec:orig_dev}`, after `\label{eq:f_Im_final}`) and Section 4.4 (last paragraph)
  assume `conj(z^α) = conj(z)^α` unconditionally for half-integer `α = m/2`, which fails when
  `A - iB ∈ (-∞, 0)` or `C + iD ∈ (-∞, 0)` and `m` is odd (`grOldCos_branchCut_counterexample`,
  `grOldSin_branchCut_counterexample`; repaired in `grOldSin_eq_of_not_branchCut` and
  `grOldCos_eq_of_not_branchCut`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_14546

open Complex Real

/-! ### Section 3: Principal-branch half-integer power identities -/

/-- Counterexample `z = w = -1`, `α = 1/2` of Section 3:
`(-1)^{1/2} * (-1)^{1/2} = -1`, whereas `((-1) * (-1))^{1/2} = 1`. -/
theorem cpow_half_neg_one_counterexample :
    ((-1 : ℂ) ^ ((1 : ℂ) / 2)) * ((-1 : ℂ) ^ ((1 : ℂ) / 2)) = -1 ∧
      (((-1 : ℂ) * (-1 : ℂ)) ^ ((1 : ℂ) / 2)) = 1 := by
  refine ⟨?_, by norm_num⟩
  calc ((-1 : ℂ) ^ ((1 : ℂ) / 2)) * ((-1 : ℂ) ^ ((1 : ℂ) / 2))
      = ((-1 : ℂ) ^ ((1 : ℂ) / 2)) ^ 2 := by ring
    _ = -1 := by simp [one_div]

private lemma arg_mul_of_gt_pi {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (hgt : Real.pi < Complex.arg z + Complex.arg w) :
    Complex.arg (z * w) = Complex.arg z + Complex.arg w - 2 * Real.pi := by
  set θ := Complex.arg z + Complex.arg w - 2 * Real.pi
  have hθ_mem : θ ∈ Set.Ioc (-Real.pi) Real.pi := by
    refine ⟨by linarith, ?_⟩
    have hz_le := Complex.arg_le_pi z
    have hw_le := Complex.arg_le_pi w
    linarith
  have hr : 0 < ‖z‖ * ‖w‖ := mul_pos (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hw)
  have hzw : z * w = ((‖z‖ * ‖w‖ : ℝ) : ℂ) * (Complex.cos θ + Complex.sin θ * I) := by
    rw [← Complex.exp_mul_I, Complex.ofReal_mul]
    have hexp : Complex.exp ((θ : ℂ) * I) =
        Complex.exp ((Complex.arg z : ℂ) * I) * Complex.exp ((Complex.arg w : ℂ) * I) := by
      have hθ_eq : (θ : ℂ) * I =
          ((Complex.arg z : ℂ) * I + (Complex.arg w : ℂ) * I) - (2 * Real.pi : ℂ) * I := by
        dsimp only [θ]; push_cast; ring
      rw [hθ_eq, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, Complex.exp_add]
    rw [hexp]
    calc z * w
        = ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * I)) *
            ((‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I]
      _ = ((‖z‖ : ℂ) * (‖w‖ : ℂ)) *
            (Complex.exp ((Complex.arg z : ℂ) * I) *
              Complex.exp ((Complex.arg w : ℂ) * I)) := by ring
  rw [hzw, Complex.arg_mul_cos_add_sin_mul_I hr hθ_mem]

private lemma arg_mul_of_le_neg_pi {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (hle : Complex.arg z + Complex.arg w ≤ -Real.pi) :
    Complex.arg (z * w) = Complex.arg z + Complex.arg w + 2 * Real.pi := by
  set θ := Complex.arg z + Complex.arg w + 2 * Real.pi
  have hθ_mem : θ ∈ Set.Ioc (-Real.pi) Real.pi := by
    refine ⟨?_, by linarith⟩
    have hz_gt := Complex.neg_pi_lt_arg z
    have hw_gt := Complex.neg_pi_lt_arg w
    linarith
  have hr : 0 < ‖z‖ * ‖w‖ := mul_pos (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hw)
  have hzw : z * w = ((‖z‖ * ‖w‖ : ℝ) : ℂ) * (Complex.cos θ + Complex.sin θ * I) := by
    rw [← Complex.exp_mul_I, Complex.ofReal_mul]
    have hexp : Complex.exp ((θ : ℂ) * I) =
        Complex.exp ((Complex.arg z : ℂ) * I) * Complex.exp ((Complex.arg w : ℂ) * I) := by
      have hθ_eq : (θ : ℂ) * I =
          ((Complex.arg z : ℂ) * I + (Complex.arg w : ℂ) * I) + (2 * Real.pi : ℂ) * I := by
        dsimp only [θ]; push_cast; ring
      rw [hθ_eq, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.exp_add]
    rw [hexp]
    calc z * w
        = ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * I)) *
            ((‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I]
      _ = ((‖z‖ : ℂ) * (‖w‖ : ℂ)) *
            (Complex.exp ((Complex.arg z : ℂ) * I) *
              Complex.exp ((Complex.arg w : ℂ) * I)) := by ring
  rw [hzw, Complex.arg_mul_cos_add_sin_mul_I hr hθ_mem]

private lemma cpow_half_mul_eq_ite {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    z ^ ((1 : ℂ) / 2) * w ^ ((1 : ℂ) / 2) =
      (if Complex.arg z + Complex.arg w ∈ Set.Ioc (-Real.pi) Real.pi then 1 else -1) *
        (z * w) ^ ((1 : ℂ) / 2) := by
  have hzw : z * w ≠ 0 := mul_ne_zero hz hw
  rw [Complex.cpow_def_of_ne_zero hz, Complex.cpow_def_of_ne_zero hw,
    Complex.cpow_def_of_ne_zero hzw, ← Complex.exp_add]
  split_ifs with hmem
  · rw [one_mul, ← add_mul, ← Complex.log_mul hz hw hmem]
  · have hlog_re : (Complex.log (z * w)).re = (Complex.log z + Complex.log w).re := by
      simp [Complex.log_re,
        Real.log_mul (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hw)]
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hmem
    rcases hmem with hle | hgt
    · have hlog_eq : Complex.log z + Complex.log w = Complex.log (z * w) - 2 * Real.pi * I := by
        apply Complex.ext
        · simp [hlog_re]
        · simp [Complex.log_im, arg_mul_of_le_neg_pi hz hw hle]
      rw [← add_mul, hlog_eq, sub_mul, Complex.exp_sub]
      have hpi : Complex.exp (2 * (Real.pi : ℂ) * I * ((1 : ℂ) / 2)) = -1 := by
        rw [show 2 * (Real.pi : ℂ) * I * ((1 : ℂ) / 2) = (Real.pi : ℂ) * I by ring,
          Complex.exp_pi_mul_I]
      rw [hpi]; ring
    · have hlog_eq : Complex.log z + Complex.log w = Complex.log (z * w) + 2 * Real.pi * I := by
        apply Complex.ext
        · simp [hlog_re]
        · simp [Complex.log_im, arg_mul_of_gt_pi hz hw hgt]
      rw [← add_mul, hlog_eq, add_mul, Complex.exp_add]
      have hpi : Complex.exp (2 * (Real.pi : ℂ) * I * ((1 : ℂ) / 2)) = -1 := by
        rw [show 2 * (Real.pi : ℂ) * I * ((1 : ℂ) / 2) = (Real.pi : ℂ) * I by ring,
          Complex.exp_pi_mul_I]
      rw [hpi]; ring

private lemma cpow_half_pow_nat' (z : ℂ) (m : ℕ) :
    (z ^ ((1 : ℂ) / 2)) ^ m = z ^ ((m : ℂ) / 2) := by
  rw [show (1 : ℂ) / 2 = ((2 : ℕ) : ℂ)⁻¹ by norm_num, ← Complex.cpow_mul_nat]
  congr 1; push_cast; ring

/-- Principal-branch half-integer power product law of Section 3:
for nonzero `z, w : ℂ` and `m : ℕ`, `z^{m/2} w^{m/2}` equals `(zw)^{m/2}` when
`arg z + arg w ∈ (-π, π]`, and `(-1)^m (zw)^{m/2}` otherwise. -/
theorem cpow_nat_half_mul_eq_ite {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (m : ℕ) :
    z ^ ((m : ℂ) / 2) * w ^ ((m : ℂ) / 2) =
      (if Complex.arg z + Complex.arg w ∈ Set.Ioc (-Real.pi) Real.pi then 1 else (-1 : ℂ) ^ m) *
        (z * w) ^ ((m : ℂ) / 2) := by
  rw [← cpow_half_pow_nat' z m, ← cpow_half_pow_nat' w m, ← cpow_half_pow_nat' (z * w) m,
    ← mul_pow, cpow_half_mul_eq_ite hz hw, mul_pow]
  split_ifs <;> simp

/-- Negative half-integer power product law of Section 3:
for nonzero `z, w : ℂ` and `m : ℕ`, `z^{-m/2} w^{-m/2}` equals `(zw)^{-m/2}` when
`arg z + arg w ∈ (-π, π]`, and `(-1)^m (zw)^{-m/2}` otherwise. -/
theorem cpow_neg_nat_half_mul_eq_ite {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (m : ℕ) :
    z ^ (-(m : ℂ) / 2) * w ^ (-(m : ℂ) / 2) =
      (if Complex.arg z + Complex.arg w ∈ Set.Ioc (-Real.pi) Real.pi then 1 else (-1 : ℂ) ^ m) *
        (z * w) ^ (-(m : ℂ) / 2) := by
  have hneg_exp : ∀ u : ℂ, u ^ (-(m : ℂ) / 2) = (u ^ ((m : ℂ) / 2))⁻¹ := fun u ↦ by
    rw [show -(m : ℂ) / 2 = -((m : ℂ) / 2) by ring, Complex.cpow_neg]
  rw [hneg_exp z, hneg_exp w, hneg_exp (z * w), ← mul_inv, cpow_nat_half_mul_eq_ite hz hw m,
    mul_inv]
  congr 1
  split_ifs
  · simp
  · rw [← inv_pow, inv_neg, inv_one]

/-! ### Section 4: Cases 1, 2, 3 and Overall Sign-Error Conditions -/

private lemma arg_paramX_ofReal (p q a b : ℝ) :
    Complex.arg (paramX p q a b) = Real.arctan2 (a - q) (p + b) := by
  rw [Real.arctan2_def]
  have hX : paramX p q a b = (((p + b : ℝ) : ℂ) + ((a - q : ℝ) : ℂ) * I) * ((1 / 2 : ℝ) : ℂ) := by
    rw [paramX_def]; push_cast; ring
  rw [hX, Complex.arg_mul_real (by norm_num : (0 : ℝ) < 1 / 2)]

private lemma arg_conj_paramY_ofReal (p q a b : ℝ) :
    Complex.arg (starRingEnd ℂ (paramY p q a b)) = Real.arctan2 (-a - q) (p - b) := by
  rw [← paramYAlgConj_ofReal, Real.arctan2_def]
  have hY : paramYAlgConj p q a b =
      (((p - b : ℝ) : ℂ) + ((-a - q : ℝ) : ℂ) * I) * ((1 / 2 : ℝ) : ℂ) := by
    rw [paramYAlgConj_def]; push_cast; ring
  rw [hY, Complex.arg_mul_real (by norm_num : (0 : ℝ) < 1 / 2)]

private lemma paramX_ne_zero_iff_ofReal (p q a b : ℝ) :
    paramX p q a b ≠ 0 ↔ p + b ≠ 0 ∨ a - q ≠ 0 := by
  rw [ne_eq, Complex.ext_iff]
  simp only [paramX_ofReal_re, paramX_ofReal_im, Complex.zero_re, Complex.zero_im,
    div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false, not_and_or]

private lemma paramY_ne_zero_iff_ofReal (p q a b : ℝ) :
    paramY p q a b ≠ 0 ↔ p - b ≠ 0 ∨ a + q ≠ 0 := by
  rw [ne_eq, Complex.ext_iff]
  simp only [paramY_ofReal_re, paramY_ofReal_im, Complex.zero_re, Complex.zero_im,
    div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false, not_and_or]

private lemma arg_paramX_add_arg_conj_paramY_not_mem_Ioc {p q a b : ℝ}
    (hX : paramX p q a b ≠ 0) (hY : paramY p q a b ≠ 0) :
    Complex.arg (paramX p q a b) + Complex.arg (starRingEnd ℂ (paramY p q a b)) ∉
        Set.Ioc (-Real.pi) Real.pi ↔
      case1ErrorCond p q a b := by
  rw [arg_paramX_ofReal, arg_conj_paramY_ofReal, case1ErrorCond_iff]
  have hX' := (paramX_ne_zero_iff_ofReal p q a b).mp hX
  have hY' := (paramY_ne_zero_iff_ofReal p q a b).mp hY
  set y₁ := a - q
  set x₁ := p + b
  set y₂ := -a - q
  set x₂ := p - b
  have hy₁_mem : Real.arctan2 y₁ x₁ ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Real.arctan2_def]; exact Complex.arg_mem_Ioc _
  have hy₂_mem : Real.arctan2 y₂ x₂ ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Real.arctan2_def]; exact Complex.arg_mem_Ioc _
  rcases lt_trichotomy y₁ 0 with hy₁ | hy₁ | hy₁ <;>
    rcases lt_trichotomy y₂ 0 with hy₂ | hy₂ | hy₂
  · -- Subcase y₁ < 0 and y₂ < 0, i.e., q > |a|
    have hq_gt : q > |a| := by
      rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩ <;> dsimp [y₁, y₂] at hy₁ hy₂ <;> linarith
    have hq_pos : 0 < q := lt_of_le_of_lt (abs_nonneg a) hq_gt
    have habs_gt : |q| > |a| := by rwa [abs_of_pos hq_pos]
    have h1 : Real.arctan2 y₁ x₁ < 0 := by
      rw [Real.arctan2_def, Complex.arg_neg_iff]; simp [y₁, hy₁]
    have h2 : Real.arctan2 y₂ x₂ < 0 := by
      rw [Real.arctan2_def, Complex.arg_neg_iff]; simp [y₂, hy₂]
    have hsum_le_pi : Real.arctan2 y₁ x₁ + Real.arctan2 y₂ x₂ ≤ Real.pi := by linarith [Real.pi_pos]
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le]
    have h_iff : Real.arctan2 y₁ x₁ + Real.arctan2 y₂ x₂ ≤ -Real.pi ↔ p ≤ -(b * a / q) := by
      rw [arctan2_of_im_neg hy₁ x₁, arctan2_of_im_neg hy₂ x₂]
      have h_eq : -(Real.pi / 2) - Real.arctan (x₁ / y₁) +
          (-(Real.pi / 2) - Real.arctan (x₂ / y₂)) ≤ -Real.pi ↔
          Real.arctan (-(x₂ / y₂)) ≤ Real.arctan (x₁ / y₁) := by
        rw [Real.arctan_neg]; constructor <;> intro h <;> linarith
      rw [h_eq, Real.arctan_strictMono.le_iff_le]
      have hprod : 0 < y₁ * y₂ := mul_pos_of_neg_of_neg hy₁ hy₂
      have hdiv : -(x₂ / y₂) ≤ x₁ / y₁ ↔ -(x₂ * y₁) ≤ x₁ * y₂ := by
        rw [← mul_le_mul_iff_of_pos_right hprod]
        have h1 : -(x₂ / y₂) * (y₁ * y₂) = -(x₂ * y₁) := by field_simp [hy₂.ne]
        have h2 : (x₁ / y₁) * (y₁ * y₂) = x₁ * y₂ := by field_simp [hy₁.ne]
        rw [h1, h2]
      rw [hdiv]
      have hid : x₁ * y₂ + x₂ * y₁ = -(2 * q * p + 2 * b * a) := by
        dsimp [x₁, y₁, x₂, y₂]; ring
      have hmul_q : p ≤ -(b * a / q) ↔ -(x₂ * y₁) ≤ x₁ * y₂ := by
        rw [le_neg, div_le_iff₀ hq_pos]
        constructor <;> intro h <;> linarith
      exact hmul_q.symm
    constructor
    · rintro (hle | hgt)
      · have hp_le := h_iff.mp hle
        rcases lt_or_eq_of_le hp_le with hp_lt | hp_eq
        · exact Or.inl ⟨Or.inl habs_gt, hp_lt⟩
        · exact Or.inr (Or.inl ⟨hq_gt, hp_eq⟩)
      · exfalso; linarith
    · rintro (⟨_, hp_lt⟩ | ⟨_, hp_eq⟩ | ⟨hq0, _, _⟩)
      · exact Or.inl (h_iff.mpr (le_of_lt hp_lt))
      · exact Or.inl (h_iff.mpr (le_of_eq hp_eq))
      · linarith
  · -- Subcase y₁ < 0 and y₂ = 0: q = -a and q > 0
    have haq : a = -q := by dsimp [y₂] at hy₂; linarith
    have hq_pos : 0 < q := by dsimp [y₁] at hy₁; linarith
    have hx₂_ne : x₂ ≠ 0 := by
      rcases hY' with h | h
      · exact h
      · exfalso; apply h; linarith
    have h1 : Real.arctan2 y₁ x₁ ∈ Set.Ioo (-Real.pi) 0 := by
      refine ⟨hy₁_mem.1, ?_⟩
      rw [Real.arctan2_def, Complex.arg_neg_iff]; simp [y₁, hy₁]
    have h2 : Real.arctan2 y₂ x₂ = 0 ∨ Real.arctan2 y₂ x₂ = Real.pi := by
      rcases lt_or_gt_of_ne hx₂_ne with hx₂ | hx₂
      · right; rw [Real.arctan2_def, hy₂]; simp [Complex.arg_ofReal_of_neg hx₂]
      · left; rw [Real.arctan2_def, hy₂]; simp [Complex.arg_ofReal_of_nonneg (le_of_lt hx₂)]
    have h_not : ¬ (Real.arctan2 y₁ x₁ + Real.arctan2 y₂ x₂ ∉ Set.Ioc (-Real.pi) Real.pi) := by
      rw [not_not, Set.mem_Ioc]
      rcases h2 with h2 | h2 <;> rw [h2] <;> constructor <;> linarith [h1.1, h1.2, Real.pi_pos]
    constructor
    · intro h; exact absurd h h_not
    · rintro (⟨habs | ⟨hq_neg, _⟩, _⟩ | ⟨hq_gt, _⟩ | ⟨hq0, _, _⟩)
      · exfalso; rw [haq, abs_neg] at habs; linarith
      · exfalso; rw [haq, abs_neg, abs_of_pos hq_pos] at hq_neg; linarith
      · exfalso; rw [haq, abs_neg, abs_of_pos hq_pos] at hq_gt; linarith
      · linarith
  · -- Subcase y₁ < 0 and y₂ > 0: Real.arctan2 y₁ x₁ ∈ (-π, 0) and Real.arctan2 y₂ x₂ ∈ (0, π)
    have h1 : Real.arctan2 y₁ x₁ ∈ Set.Ioo (-Real.pi) 0 := by
      refine ⟨hy₁_mem.1, ?_⟩
      rw [Real.arctan2_def, Complex.arg_neg_iff]; simp [y₁, hy₁]
    have h2 : Real.arctan2 y₂ x₂ ∈ Set.Ioo 0 Real.pi := by
      have hpos : 0 < Real.arctan2 y₂ x₂ := by
        rw [arctan2_of_im_pos hy₂ x₂]
        have := Real.arctan_lt_pi_div_two (x₂ / y₂)
        linarith
      have hlt : Real.arctan2 y₂ x₂ < Real.pi := by
        rw [arctan2_of_im_pos hy₂ x₂]
        have := Real.neg_pi_div_two_lt_arctan (x₂ / y₂)
        linarith
      exact ⟨hpos, hlt⟩
    have h_in : Real.arctan2 y₁ x₁ + Real.arctan2 y₂ x₂ ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
    have ha_gt : |a| > |q| := by
      rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
        rcases abs_cases q with ⟨hq, _⟩ | ⟨hq, _⟩ <;> dsimp [y₁, y₂] at hy₁ hy₂ <;> linarith
    constructor
    · intro h; exact absurd h_in h
    · rintro (⟨habs | ⟨hq_neg, _⟩, _⟩ | ⟨hq_gt, _⟩ | ⟨hq0, ha0, _⟩)
      · linarith
      · exfalso; have hq_abs : |q| = |a| := by rw [hq_neg, abs_neg, abs_abs]
        linarith
      · exfalso; have := le_abs_self q; linarith
      · rw [hq0, ha0, abs_zero] at ha_gt; linarith
  · -- Subcase y₁ = 0 and y₂ < 0: a = q and q > 0
    have haq : a = q := by dsimp [y₁] at hy₁; linarith
    have hq_pos : 0 < q := by dsimp [y₂] at hy₂; linarith
    have hx₁_ne : x₁ ≠ 0 := by
      rcases hX' with h | h
      · exact h
      · exfalso; apply h; linarith
    have h2 : Real.arctan2 y₂ x₂ ∈ Set.Ioo (-Real.pi) 0 := by
      refine ⟨hy₂_mem.1, ?_⟩
      rw [Real.arctan2_def, Complex.arg_neg_iff]; simp [y₂, hy₂]
    have h1 : Real.arctan2 y₁ x₁ = 0 ∨ Real.arctan2 y₁ x₁ = Real.pi := by
      rcases lt_or_gt_of_ne hx₁_ne with hx₁ | hx₁
      · right; rw [Real.arctan2_def, hy₁]; simp [Complex.arg_ofReal_of_neg hx₁]
      · left; rw [Real.arctan2_def, hy₁]; simp [Complex.arg_ofReal_of_nonneg (le_of_lt hx₁)]
    have h_not : ¬ (Real.arctan2 y₁ x₁ + Real.arctan2 y₂ x₂ ∉ Set.Ioc (-Real.pi) Real.pi) := by
      rw [not_not, Set.mem_Ioc]
      rcases h1 with h1 | h1 <;> rw [h1] <;> constructor <;> linarith [h2.1, h2.2, Real.pi_pos]
    constructor
    · intro h; exact absurd h h_not
    · rintro (⟨habs | ⟨hq_neg, _⟩, _⟩ | ⟨hq_gt, _⟩ | ⟨hq0, _, _⟩)
      · exfalso; rw [haq] at habs; linarith
      · exfalso; rw [haq, abs_of_pos hq_pos] at hq_neg; linarith
      · exfalso; rw [haq, abs_of_pos hq_pos] at hq_gt; linarith
      · linarith
  · -- Subcase y₁ = 0 and y₂ = 0: a = q = 0
    have ha0 : a = 0 := by dsimp [y₁, y₂] at hy₁ hy₂; linarith
    have hq0 : q = 0 := by dsimp [y₁, y₂] at hy₁ hy₂; linarith
    have hx₁_ne : x₁ ≠ 0 := by
      rcases hX' with h | h
      · exact h
      · exfalso; apply h; dsimp [y₁]; linarith
    have hx₂_ne : x₂ ≠ 0 := by
      rcases hY' with h | h
      · exact h
      · exfalso; apply h; linarith
    have h1 : Real.arctan2 y₁ x₁ = if x₁ < 0 then Real.pi else 0 := by
      rw [Real.arctan2_def, hy₁]
      split_ifs with hx₁
      · simp [Complex.arg_ofReal_of_neg hx₁]
      · push Not at hx₁; simp [Complex.arg_ofReal_of_nonneg hx₁]
    have h2 : Real.arctan2 y₂ x₂ = if x₂ < 0 then Real.pi else 0 := by
      rw [Real.arctan2_def, hy₂]
      split_ifs with hx₂
      · simp [Complex.arg_ofReal_of_neg hx₂]
      · push Not at hx₂; simp [Complex.arg_ofReal_of_nonneg hx₂]
    rw [h1, h2]
    have hp_abs : x₁ < 0 ∧ x₂ < 0 ↔ p < -|b| := by
      dsimp [x₁, x₂]
      constructor
      · intro h; rcases abs_cases b with ⟨hb, _⟩ | ⟨hb, _⟩ <;> linarith
      · intro h; rcases abs_cases b with ⟨hb, _⟩ | ⟨hb, _⟩ <;> exact ⟨by linarith, by linarith⟩
    constructor
    · intro hnot
      by_cases hx₁ : x₁ < 0 <;> by_cases hx₂ : x₂ < 0
      · exact Or.inr (Or.inr ⟨hq0, ha0, hp_abs.mp ⟨hx₁, hx₂⟩⟩)
      · exfalso; apply hnot; simp [hx₁, hx₂, Real.pi_pos]
      · exfalso; apply hnot; simp [hx₁, hx₂, Real.pi_pos]
      · exfalso; apply hnot; simp [hx₁, hx₂, Real.pi_pos, Real.pi_pos.le]
    · rintro (⟨habs | ⟨_, hq_ne⟩, _⟩ | ⟨hq_gt, _⟩ | ⟨_, _, hp_lt⟩)
      · exfalso; rw [ha0, hq0] at habs; linarith
      · exact absurd hq0 hq_ne
      · exfalso; rw [ha0, hq0, abs_zero] at hq_gt; linarith
      · obtain ⟨hx₁, hx₂⟩ := hp_abs.mpr hp_lt
        simp only [hx₁, hx₂, ↓reduceIte, Set.mem_Ioc, not_and_or, not_lt, not_le]
        right; linarith [Real.pi_pos]
  · -- Subcase y₁ = 0 and y₂ > 0: a = q and q < 0
    have haq : a = q := by dsimp [y₁] at hy₁; linarith
    have hq_neg : q < 0 := by dsimp [y₂] at hy₂; linarith
    have hx₁_ne : x₁ ≠ 0 := by
      rcases hX' with h | h
      · exact h
      · exfalso; apply h; dsimp [y₁]; linarith
    have h2 : Real.arctan2 y₂ x₂ ∈ Set.Ioo 0 Real.pi := by
      refine ⟨?_, ?_⟩
      · rw [arctan2_of_im_pos hy₂ x₂]; have := Real.arctan_lt_pi_div_two (x₂ / y₂); linarith
      · rw [arctan2_of_im_pos hy₂ x₂]; have := Real.neg_pi_div_two_lt_arctan (x₂ / y₂); linarith
    have h1 : Real.arctan2 y₁ x₁ = if x₁ < 0 then Real.pi else 0 := by
      rw [Real.arctan2_def, hy₁]
      split_ifs with hx₁
      · simp [Complex.arg_ofReal_of_neg hx₁]
      · push Not at hx₁; simp [Complex.arg_ofReal_of_nonneg hx₁]
    have hratio : -(b * a / q) = -b := by
      rw [haq, mul_div_cancel_right₀ b (ne_of_lt hq_neg)]
    rw [h1]
    constructor
    · intro hnot
      by_cases hx₁ : x₁ < 0
      · refine Or.inl ⟨Or.inr ⟨?_, ne_of_lt hq_neg⟩, ?_⟩
        · rw [haq, abs_of_neg hq_neg, neg_neg]
        · rw [hratio]; dsimp [x₁] at hx₁; linarith
      · exfalso; apply hnot
        simp only [hx₁, ↓reduceIte, zero_add, Set.mem_Ioc]
        exact ⟨by linarith [h2.1, Real.pi_pos], le_of_lt h2.2⟩
    · rintro (⟨habs | ⟨_hq_pair, _⟩, hp_lt⟩ | ⟨hq_gt, _⟩ | ⟨hq0, _, _⟩)
      · exfalso; rw [haq] at habs; linarith
      · rw [hratio] at hp_lt
        have hx₁ : x₁ < 0 := by dsimp [x₁]; linarith
        simp only [hx₁, ↓reduceIte, Set.mem_Ioc, not_and_or, not_lt, not_le]
        right; linarith [h2.1]
      · exfalso; rw [haq, abs_of_neg hq_neg] at hq_gt; linarith
      · linarith
  · -- Subcase y₁ > 0 and y₂ < 0: Real.arctan2 y₁ x₁ ∈ (0, π) and Real.arctan2 y₂ x₂ ∈ (-π, 0)
    have h1 : Real.arctan2 y₁ x₁ ∈ Set.Ioo 0 Real.pi := by
      refine ⟨?_, ?_⟩
      · rw [arctan2_of_im_pos hy₁ x₁]; have := Real.arctan_lt_pi_div_two (x₁ / y₁); linarith
      · rw [arctan2_of_im_pos hy₁ x₁]; have := Real.neg_pi_div_two_lt_arctan (x₁ / y₁); linarith
    have h2 : Real.arctan2 y₂ x₂ ∈ Set.Ioo (-Real.pi) 0 := by
      refine ⟨hy₂_mem.1, ?_⟩
      rw [Real.arctan2_def, Complex.arg_neg_iff]; simp [y₂, hy₂]
    have h_in : Real.arctan2 y₁ x₁ + Real.arctan2 y₂ x₂ ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
    have ha_gt : |a| > |q| := by
      rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
        rcases abs_cases q with ⟨hq, _⟩ | ⟨hq, _⟩ <;> dsimp [y₁, y₂] at hy₁ hy₂ <;> linarith
    constructor
    · intro h; exact absurd h_in h
    · rintro (⟨habs | ⟨hq_neg, _⟩, _⟩ | ⟨hq_gt, _⟩ | ⟨hq0, _, _⟩)
      · linarith
      · exfalso; have hq_abs : |q| = |a| := by rw [hq_neg, abs_neg, abs_abs]
        linarith
      · exfalso; have := le_abs_self q; linarith
      · dsimp only [y₁, y₂] at hy₁ hy₂; rw [hq0] at hy₁ hy₂; linarith
  · -- Subcase y₁ > 0 and y₂ = 0: a = -q and q < 0
    have haq : a = -q := by dsimp [y₂] at hy₂; linarith
    have hq_neg : q < 0 := by dsimp [y₁] at hy₁; linarith
    have hx₂_ne : x₂ ≠ 0 := by
      rcases hY' with h | h
      · exact h
      · exfalso; apply h; linarith
    have h1 : Real.arctan2 y₁ x₁ ∈ Set.Ioo 0 Real.pi := by
      refine ⟨?_, ?_⟩
      · rw [arctan2_of_im_pos hy₁ x₁]; have := Real.arctan_lt_pi_div_two (x₁ / y₁); linarith
      · rw [arctan2_of_im_pos hy₁ x₁]; have := Real.neg_pi_div_two_lt_arctan (x₁ / y₁); linarith
    have h2 : Real.arctan2 y₂ x₂ = if x₂ < 0 then Real.pi else 0 := by
      rw [Real.arctan2_def, hy₂]
      split_ifs with hx₂
      · simp [Complex.arg_ofReal_of_neg hx₂]
      · push Not at hx₂; simp [Complex.arg_ofReal_of_nonneg hx₂]
    have hratio : -(b * a / q) = b := by
      rw [haq]
      have hq_ne : q ≠ 0 := ne_of_lt hq_neg
      field_simp [hq_ne]
    rw [h2]
    constructor
    · intro hnot
      by_cases hx₂ : x₂ < 0
      · refine Or.inl ⟨Or.inr ⟨?_, ne_of_lt hq_neg⟩, ?_⟩
        · rw [haq, abs_neg, abs_of_neg hq_neg, neg_neg]
        · rw [hratio]; dsimp [x₂] at hx₂; linarith
      · exfalso; apply hnot
        simp only [hx₂, ↓reduceIte, add_zero, Set.mem_Ioc]
        exact ⟨by linarith [h1.1, Real.pi_pos], le_of_lt h1.2⟩
    · rintro (⟨habs | ⟨_hq_pair, _⟩, hp_lt⟩ | ⟨hq_gt, _⟩ | ⟨hq0, _, _⟩)
      · exfalso; rw [haq, abs_neg] at habs; linarith
      · rw [hratio] at hp_lt
        have hx₂ : x₂ < 0 := by dsimp [x₂]; linarith
        simp only [hx₂, ↓reduceIte, Set.mem_Ioc, not_and_or, not_lt, not_le]
        right; linarith [h1.1]
      · exfalso; rw [haq, abs_neg, abs_of_neg hq_neg] at hq_gt; linarith
      · linarith
  · -- Subcase y₁ > 0 and y₂ > 0: q < -|a|
    have hq_lt : q < -|a| := by
      rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩ <;> dsimp [y₁, y₂] at hy₁ hy₂ <;> linarith
    have hq_neg : q < 0 := lt_of_lt_of_le hq_lt (by linarith [abs_nonneg a])
    have habs_gt : |q| > |a| := by rw [abs_of_neg hq_neg]; linarith
    have h1_pos : 0 < Real.arctan2 y₁ x₁ := by
      rw [arctan2_of_im_pos hy₁ x₁]; have := Real.arctan_lt_pi_div_two (x₁ / y₁); linarith
    have h2_pos : 0 < Real.arctan2 y₂ x₂ := by
      rw [arctan2_of_im_pos hy₂ x₂]; have := Real.arctan_lt_pi_div_two (x₂ / y₂); linarith
    have h_gt_neg_pi : -Real.pi < Real.arctan2 y₁ x₁ + Real.arctan2 y₂ x₂ := by
      linarith [Real.pi_pos]
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le]
    have h_iff : Real.pi < Real.arctan2 y₁ x₁ + Real.arctan2 y₂ x₂ ↔ p < -(b * a / q) := by
      rw [arctan2_of_im_pos hy₁ x₁, arctan2_of_im_pos hy₂ x₂]
      have h_eq : Real.pi / 2 - Real.arctan (x₁ / y₁) +
          (Real.pi / 2 - Real.arctan (x₂ / y₂)) > Real.pi ↔
          Real.arctan (x₁ / y₁) < Real.arctan (-(x₂ / y₂)) := by
        rw [Real.arctan_neg]; constructor <;> intro h <;> linarith
      rw [gt_iff_lt] at h_eq
      rw [h_eq, Real.arctan_strictMono.lt_iff_lt]
      have hdiv : x₁ / y₁ < -(x₂ / y₂) ↔ x₁ * y₂ < -(x₂ * y₁) := by
        rw [← mul_lt_mul_iff_of_pos_right (mul_pos hy₁ hy₂)]
        have h1 : (x₁ / y₁) * (y₁ * y₂) = x₁ * y₂ := by field_simp [hy₁.ne']
        have h2 : -(x₂ / y₂) * (y₁ * y₂) = -(x₂ * y₁) := by field_simp [hy₂.ne']
        rw [h1, h2]
      rw [hdiv]
      have hid : x₁ * y₂ + x₂ * y₁ = -(2 * q * p + 2 * b * a) := by
        dsimp [x₁, y₁, x₂, y₂]; ring
      have hmul_q : p < -(b * a / q) ↔ x₁ * y₂ < -(x₂ * y₁) := by
        rw [lt_neg, div_lt_iff_of_neg hq_neg]
        constructor <;> intro h <;> linarith
      exact hmul_q.symm
    constructor
    · rintro (hle | hgt)
      · exfalso; linarith
      · exact Or.inl ⟨Or.inl habs_gt, h_iff.mp hgt⟩
    · rintro (⟨_, hp_lt⟩ | ⟨hq_gt, _⟩ | ⟨hq0, _, _⟩)
      · exact Or.inr (h_iff.mpr hp_lt)
      · exfalso; have := abs_nonneg a; linarith
      · linarith

/-- Case 1 half-integer power product identity:
`X^{m/2} conj(Y)^{m/2} = (if case1ErrorCond then (-1)^m else 1) (X conj(Y))^{m/2}`. -/
theorem case1_cpow_eq (p q a b : ℝ) (m : ℕ) :
    (paramX p q a b) ^ ((m : ℂ) / 2) * (starRingEnd ℂ (paramY p q a b)) ^ ((m : ℂ) / 2) =
      (if case1ErrorCond p q a b then (-1 : ℂ) ^ m else 1) *
        (paramX p q a b * starRingEnd ℂ (paramY p q a b)) ^ ((m : ℂ) / 2) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have hm_ne : (m : ℂ) / 2 ≠ 0 := by
    refine div_ne_zero (Nat.cast_ne_zero.mpr hm0) two_ne_zero
  by_cases hX : paramX p q a b = 0
  · simp [hX, Complex.zero_cpow hm_ne]
  by_cases hY : paramY p q a b = 0
  · simp [hY, Complex.zero_cpow hm_ne]
  have hYbar : starRingEnd ℂ (paramY p q a b) ≠ 0 := by simpa using hY
  rw [cpow_nat_half_mul_eq_ite hX hYbar m]
  congr 1
  by_cases hmem : Complex.arg (paramX p q a b) + Complex.arg (starRingEnd ℂ (paramY p q a b)) ∈
      Set.Ioc (-Real.pi) Real.pi
  · have hc1 : ¬ case1ErrorCond p q a b := by
      rwa [← arg_paramX_add_arg_conj_paramY_not_mem_Ioc hX hY, not_not]
    rw [ite_eq_left hmem, ite_eq_right hc1]
  · have hc1 : case1ErrorCond p q a b :=
      (arg_paramX_add_arg_conj_paramY_not_mem_Ioc hX hY).mp hmem
    rw [ite_eq_right hmem, ite_eq_left hc1]

private lemma paramX_swap_neg (p q a b : ℝ) :
    paramX p (-a) (-q) b = paramX p q a b := by
  rw [paramX_def, paramX_def]; ring

private lemma conj_paramY_swap_neg (p q a b : ℝ) :
    starRingEnd ℂ (paramY p (-a) (-q) b) = paramY p q a b := by
  rw [paramY_def, paramY_def]
  apply Complex.ext <;> simp [Complex.conj_ofNat]

private lemma case1ErrorCond_swap_neg_iff (p q a b : ℝ) :
    case1ErrorCond p (-a) (-q) b ↔ case2ErrorCond p q a b := by
  rw [case1ErrorCond_iff, case2ErrorCond_iff]
  have hratio : -(b * (-q : ℝ) / (-a : ℝ)) = -(b * q / a) := by
    by_cases ha : a = 0
    · simp [ha]
    · field_simp [ha]
  simp only [abs_neg, neg_eq_zero, neg_ne_zero]
  rw [hratio]
  have h1 : (-a = -|q| ∧ a ≠ 0) ↔ (a = |q| ∧ a ≠ 0) := by
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩
  have h2 : -a > |q| ↔ a < -|q| := by
    constructor <;> intro h <;> linarith
  rw [h1, h2]

/-- Case 2 half-integer power product identity:
`X^{m/2} Y^{m/2} = (if case2ErrorCond then (-1)^m else 1) (X Y)^{m/2}`. -/
theorem case2_cpow_eq (p q a b : ℝ) (m : ℕ) :
    (paramX p q a b) ^ ((m : ℂ) / 2) * (paramY p q a b) ^ ((m : ℂ) / 2) =
      (if case2ErrorCond p q a b then (-1 : ℂ) ^ m else 1) *
        (paramX p q a b * paramY p q a b) ^ ((m : ℂ) / 2) := by
  have h := case1_cpow_eq p (-a) (-q) b m
  simp only [Complex.ofReal_neg] at h
  rw [paramX_swap_neg, conj_paramY_swap_neg] at h
  simp only [case1ErrorCond_swap_neg_iff] at h
  exact h

private lemma paramY_ofReal_ne_zero_of_sum_sq_pos {p q a b : ℝ}
    (hY : (b - p) ^ 2 + (a + q) ^ 2 > 0) : paramY p q a b ≠ 0 := by
  intro h
  have hmul := paramY_mul_conj p q a b
  rw [h, zero_mul] at hmul
  have hr := congrArg Complex.re hmul.symm
  rw [Complex.div_ofNat_re, Complex.ofReal_re, Complex.zero_re] at hr
  linarith

/-- Case 3 negative half-integer power product identity:
for `(b - p)² + (a + q)² > 0`,
`Y^{-m/2} conj(Y)^{-m/2} = (if case3ErrorCond then (-1)^m else 1) (Y conj(Y))^{-m/2}`. -/
theorem case3_cpow_eq (p q a b : ℝ) (m : ℕ)
    (hY : (b - p) ^ 2 + (a + q) ^ 2 > 0) :
    (paramY p q a b) ^ (-(m : ℂ) / 2) * (starRingEnd ℂ (paramY p q a b)) ^ (-(m : ℂ) / 2) =
      (if case3ErrorCond p q a b then (-1 : ℂ) ^ m else 1) *
        (paramY p q a b * starRingEnd ℂ (paramY p q a b)) ^ (-(m : ℂ) / 2) := by
  have hY0 : paramY p q a b ≠ 0 := paramY_ofReal_ne_zero_of_sum_sq_pos hY
  have hYbar0 : starRingEnd ℂ (paramY p q a b) ≠ 0 := by simpa using hY0
  rw [cpow_neg_nat_half_mul_eq_ite hY0 hYbar0 m]
  congr 1
  have hpi_iff : Complex.arg (paramY p q a b) = Real.pi ↔ case3ErrorCond p q a b := by
    rw [Complex.arg_eq_pi_iff, paramY_ofReal_re, paramY_ofReal_im, case3ErrorCond_iff]
    constructor
    · rintro ⟨hr, hi⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨haq, hpb⟩; exact ⟨by linarith, by linarith⟩
  rw [Complex.arg_conj]
  by_cases hpi : Complex.arg (paramY p q a b) = Real.pi
  · have hc3 : case3ErrorCond p q a b := hpi_iff.mp hpi
    have hnot_mem : Complex.arg (paramY p q a b) +
        (if Complex.arg (paramY p q a b) = Real.pi then Real.pi
          else -Complex.arg (paramY p q a b)) ∉ Set.Ioc (-Real.pi) Real.pi := by
      rw [ite_eq_left hpi, hpi, Set.mem_Ioc]
      intro h
      linarith [Real.pi_pos]
    rw [ite_eq_right hnot_mem, ite_eq_left hc3]
  · have hc3 : ¬ case3ErrorCond p q a b := fun h ↦ hpi (hpi_iff.mpr h)
    have hmem : Complex.arg (paramY p q a b) +
        (if Complex.arg (paramY p q a b) = Real.pi then Real.pi
          else -Complex.arg (paramY p q a b)) ∈ Set.Ioc (-Real.pi) Real.pi := by
      rw [ite_eq_right hpi, add_neg_cancel, Set.mem_Ioc]
      exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
    rw [ite_eq_left hmem, ite_eq_right hc3]

private def OverallCasesProp (p q a b : ℝ) : Prop :=
  (¬ (case1ErrorCond p q a b ∧ case2ErrorCond p q a b ∧ ¬ case3ErrorCond p q a b)) ∧
  (¬ (case1ErrorCond p q a b ∧ ¬ case2ErrorCond p q a b ∧ case3ErrorCond p q a b)) ∧
  (¬ (¬ case1ErrorCond p q a b ∧ case2ErrorCond p q a b ∧ case3ErrorCond p q a b)) ∧
  (overallSignErrorCond p q a b ↔
    ((case1ErrorCond p q a b ↔ ¬ case2ErrorCond p q a b) ↔ ¬ case3ErrorCond p q a b))

private lemma overallCases_of_only1 {p q a b : ℝ} {P : Prop}
    (h1 : case1ErrorCond p q a b ↔ P) (h2 : ¬ case2ErrorCond p q a b)
    (h3 : ¬ case3ErrorCond p q a b) (hov : overallSignErrorCond p q a b ↔ P) :
    OverallCasesProp p q a b := by
  dsimp only [OverallCasesProp]
  rw [h1, hov]
  by_cases hp : P <;> simp [hp, h2, h3]

private lemma overallCases_of_only2 {p q a b : ℝ} {P : Prop}
    (h1 : ¬ case1ErrorCond p q a b) (h2 : case2ErrorCond p q a b ↔ P)
    (h3 : ¬ case3ErrorCond p q a b) (hov : overallSignErrorCond p q a b ↔ P) :
    OverallCasesProp p q a b := by
  dsimp only [OverallCasesProp]
  rw [h2, hov]
  by_cases hp : P <;> simp [hp, h1, h3]

private lemma overallCases_of_only3 {p q a b : ℝ} {P : Prop}
    (h1 : ¬ case1ErrorCond p q a b) (h2 : ¬ case2ErrorCond p q a b)
    (h3 : case3ErrorCond p q a b ↔ P) (hov : overallSignErrorCond p q a b ↔ P) :
    OverallCasesProp p q a b := by
  dsimp only [OverallCasesProp]
  rw [h3, hov]
  by_cases hp : P <;> simp [hp, h1, h2]

private lemma overallCases_of_all_eq {p q a b : ℝ} {P : Prop}
    (h1 : case1ErrorCond p q a b ↔ P) (h2 : case2ErrorCond p q a b ↔ P)
    (h3 : case3ErrorCond p q a b ↔ P) (hov : overallSignErrorCond p q a b ↔ P) :
    OverallCasesProp p q a b := by
  dsimp only [OverallCasesProp]
  rw [h1, h2, h3, hov]
  by_cases hp : P <;> simp [hp]

private lemma overallCases_zero_zero (p b : ℝ) : OverallCasesProp p 0 0 b := by
  have hc1 : case1ErrorCond p 0 0 b ↔ p < -|b| := by
    rw [case1ErrorCond_iff]
    simp only [abs_zero, lt_self_iff_false, neg_zero, ne_eq, not_true_eq_false, and_false,
      or_self, false_and, false_or, true_and]
  have hc2 : case2ErrorCond p 0 0 b ↔ p < -|b| := by
    rw [case2ErrorCond_iff]
    simp only [abs_zero, lt_self_iff_false, neg_zero, ne_eq, not_true_eq_false, and_false,
      or_self, false_and, false_or, true_and]
  have hc3 : case3ErrorCond p 0 0 b ↔ p < b := by
    rw [case3ErrorCond_iff]; simp
  have hov : overallSignErrorCond p 0 0 b ↔ p < b := by
    rw [overallSignErrorCond_iff, overallParamK_def]
    simp only [abs_zero, ge_iff_le, le_refl, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
      mul_neg, mul_one, neg_neg, lt_self_iff_false, neg_zero, or_self, false_and, or_false]
  rcases le_or_gt b 0 with hb | hb
  · have habs : -|b| = b := by rw [abs_of_nonpos hb, neg_neg]
    rw [habs] at hc1 hc2
    exact overallCases_of_all_eq hc1 hc2 hc3 hov
  · have habs : -|b| = -b := by rw [abs_of_pos hb]
    rw [habs] at hc1 hc2
    dsimp only [OverallCasesProp]
    rw [hc1, hc2, hc3, hov]
    by_cases hp1 : p < -b <;> by_cases hp2 : p < b
    · simp [hp1, hp2]
    · exfalso; linarith
    · simp [hp1, hp2]
    · simp [hp1, hp2]

private lemma overallCases_zero_ne (p q b : ℝ) (hq0 : q ≠ 0) : OverallCasesProp p q 0 b := by
  have hq_pos : 0 < |q| := abs_pos.mpr hq0
  have hK : overallParamK q 0 = 0 := by rw [overallParamK_def]; simp [hq0]
  have hc1 : case1ErrorCond p q 0 b ↔ p < 0 ∨ (q > 0 ∧ p = 0) := by
    rw [case1ErrorCond_iff]
    simp only [abs_zero, hq_pos, true_and, mul_zero, zero_div, neg_zero, hq0, false_and, or_false]
  have hc2 : ¬ case2ErrorCond p q 0 b := by
    rw [case2ErrorCond_iff]
    rintro ((⟨h | ⟨_, ha0⟩, _⟩) | ⟨h, _⟩ | ⟨_, hq_eq, _⟩)
    · simp only [abs_zero] at h; linarith [abs_nonneg q]
    · exact absurd rfl ha0
    · linarith
    · exact absurd hq_eq hq0
  have hc3 : ¬ case3ErrorCond p q 0 b := by
    rw [case3ErrorCond_iff]; rintro ⟨h, _⟩; exact hq0 (by linarith)
  have hov : overallSignErrorCond p q 0 b ↔ p < 0 ∨ (q > 0 ∧ p = 0) := by
    rw [overallSignErrorCond_iff, hK]
    simp only [abs_zero, mul_zero, neg_zero]
    have hnot : ¬ ((0 : ℝ) < -|q|) := by linarith
    simp only [hnot, false_or]
  exact overallCases_of_only1 hc1 hc2 hc3 hov

private lemma overallCases_ne_zero (p a b : ℝ) (ha0 : a ≠ 0) : OverallCasesProp p 0 a b := by
  have ha_pos : 0 < |a| := abs_pos.mpr ha0
  have hK : overallParamK 0 a = 0 := by rw [overallParamK_def]; simp [ha0]
  have hc1 : ¬ case1ErrorCond p 0 a b := by
    rw [case1ErrorCond_iff]
    rintro ((⟨h | ⟨_, hq0⟩, _⟩) | ⟨h, _⟩ | ⟨_, ha_eq, _⟩)
    · simp only [abs_zero] at h; linarith [abs_nonneg a]
    · exact absurd rfl hq0
    · linarith
    · exact absurd ha_eq ha0
  have hc2 : case2ErrorCond p 0 a b ↔ p < 0 ∨ (a < 0 ∧ p = 0) := by
    rw [case2ErrorCond_iff]
    simp only [abs_zero, ha_pos, true_and, mul_zero, zero_div, neg_zero, ha0, false_and, or_false]
  have hc3 : ¬ case3ErrorCond p 0 a b := by
    rw [case3ErrorCond_iff]; rintro ⟨h, _⟩; exact ha0 (by linarith)
  have hov : overallSignErrorCond p 0 a b ↔ p < 0 ∨ (a < 0 ∧ p = 0) := by
    rw [overallSignErrorCond_iff, hK]
    simp only [abs_zero, mul_zero, neg_zero]
    have hnot : ¬ ((0 : ℝ) > |a|) := by linarith
    simp only [hnot, or_false]
  exact overallCases_of_only2 hc1 hc2 hc3 hov

private lemma overallCases_abs_lt (p q a b : ℝ) (ha0 : a ≠ 0) (hq0 : q ≠ 0) (hlt : |a| < |q|) :
    OverallCasesProp p q a b := by
  have hK : overallParamK q a = a / q := by
    rw [overallParamK_def, ite_eq_right (fun h ↦ absurd h.1 (not_le.mpr hlt)),
      ite_eq_left ⟨le_of_lt hlt, hq0⟩]
  have hc1 : case1ErrorCond p q a b ↔ p < -(b * (a / q)) ∨ (q > |a| ∧ p = -(b * (a / q))) := by
    rw [case1ErrorCond_iff]
    simp only [hlt, hq0, false_and, or_false, true_or, true_and, mul_div_assoc]
  have hc2 : ¬ case2ErrorCond p q a b := by
    rw [case2ErrorCond_iff]
    rintro ((⟨h | ⟨ha_eq, _⟩, _⟩) | ⟨h, _⟩ | ⟨ha_eq, _⟩)
    · exact not_lt_of_ge (le_of_lt hlt) h
    · rw [ha_eq, abs_abs] at hlt; exact lt_irrefl _ hlt
    · have := neg_abs_le a; linarith
    · exact absurd ha_eq ha0
  have hc3 : ¬ case3ErrorCond p q a b := by
    rw [case3ErrorCond_iff]; rintro ⟨rfl, _⟩; rw [abs_neg] at hlt; exact lt_irrefl _ hlt
  have hov : overallSignErrorCond p q a b ↔
      p < -(b * (a / q)) ∨ (q > |a| ∧ p = -(b * (a / q))) := by
    rw [overallSignErrorCond_iff, hK]
    have ha_not : ¬ (a < -|q|) := by intro h; have := neg_abs_le a; linarith
    simp only [ha_not, false_or]
  exact overallCases_of_only1 hc1 hc2 hc3 hov

private lemma overallCases_abs_eq (p q a b : ℝ) (ha0 : a ≠ 0) (hq0 : q ≠ 0) (heq : |a| = |q|) :
    OverallCasesProp p q a b := by
  have hK : overallParamK q a = q / a := by
    rw [overallParamK_def]; exact ite_eq_left ⟨ge_of_eq heq, ha0⟩
  rcases abs_eq_abs.mp heq with haq | haq
  · subst haq
    have hdiv : -(b * (a / a)) = -b := by rw [div_self ha0, mul_one]
    have hdiv' : -(b * a / a) = -b := by rw [mul_div_cancel_right₀ b ha0]
    have hc3 : ¬ case3ErrorCond p a a b := by
      rw [case3ErrorCond_iff]; rintro ⟨h, _⟩; apply ha0; linarith
    have hov : overallSignErrorCond p a a b ↔ p < -b := by
      rw [overallSignErrorCond_iff, hK, hdiv]
      have h1 : ¬ (a < -|a|) := by intro h; have := neg_abs_le a; linarith
      have h2 : ¬ (a > |a|) := by intro h; have := le_abs_self a; linarith
      simp only [h1, h2, or_self, false_and, or_false]
    rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
    · have habs : |a| = -a := abs_of_neg ha_neg
      have hc1 : case1ErrorCond p a a b ↔ p < -b := by
        rw [case1ErrorCond_iff, hdiv']
        have hnot : ¬ (a > -a) := by linarith
        simp only [lt_irrefl, habs, neg_neg, ha0, ne_eq, not_false_eq_true, and_self,
          or_true, true_and, hnot, false_and, or_false]
      have hc2 : ¬ case2ErrorCond p a a b := by
        rw [case2ErrorCond_iff, hdiv']
        rintro ((⟨h | ⟨h, _⟩, _⟩) | ⟨h, _⟩ | ⟨h, _⟩)
        · exact lt_irrefl _ h
        · rw [habs] at h; apply ha0; linarith
        · rw [habs] at h; linarith
        · exact absurd h ha0
      exact overallCases_of_only1 hc1 hc2 hc3 hov
    · have habs : |a| = a := abs_of_pos ha_pos
      have hc1 : ¬ case1ErrorCond p a a b := by
        rw [case1ErrorCond_iff, hdiv']
        rintro ((⟨h | ⟨h, _⟩, _⟩) | ⟨h, _⟩ | ⟨h, _⟩)
        · exact lt_irrefl _ h
        · rw [habs] at h; apply ha0; linarith
        · rw [habs] at h; linarith
        · exact absurd h ha0
      have hc2 : case2ErrorCond p a a b ↔ p < -b := by
        rw [case2ErrorCond_iff, hdiv']
        have hnot : ¬ (a < -a) := by linarith
        simp only [lt_irrefl, habs, ha0, ne_eq, not_false_eq_true, and_self,
          or_true, true_and, hnot, false_and, or_false]
      exact overallCases_of_only2 hc1 hc2 hc3 hov
  · subst haq
    have hdiv1 : -(b * (q / -q)) = b := by
      have : q / -q = -1 := by field_simp [hq0]
      rw [this]; ring
    have hdiv2 : -(b * (-q) / q) = b := by field_simp [hq0]
    have hdiv3 : -(b * q / -q) = b := by field_simp [hq0]
    have hc3 : case3ErrorCond p q (-q) b ↔ p < b := by
      rw [case3ErrorCond_iff]; simp only [true_and]
    have hov : overallSignErrorCond p q (-q) b ↔ p < b := by
      rw [overallSignErrorCond_iff, hK, hdiv1]
      have h1 : ¬ (-q < -|q|) := by intro h; have := le_abs_self q; linarith
      have h2 : ¬ (q > |-q|) := by rw [abs_neg]; intro h; have := le_abs_self q; linarith
      simp only [h1, h2, or_self, false_and, or_false]
    rcases lt_or_gt_of_ne hq0 with hq_neg | hq_pos
    · have habs_q : |q| = -q := abs_of_neg hq_neg
      have hc1 : case1ErrorCond p q (-q) b ↔ p < b := by
        rw [case1ErrorCond_iff, hdiv2]
        have hnot : ¬ (q > -q) := by linarith
        simp only [abs_neg, lt_irrefl, habs_q, neg_neg, hq0, ne_eq, not_false_eq_true,
          and_self, or_true, true_and, hnot, false_and, or_false]
      have hc2 : case2ErrorCond p q (-q) b ↔ p < b := by
        rw [case2ErrorCond_iff, hdiv3]
        have hnot : ¬ (-q < -(-q)) := by linarith
        simp only [abs_neg, lt_irrefl, habs_q, neg_eq_zero, hq0, ne_eq, not_false_eq_true,
          and_self, or_true, true_and, hnot, false_and, or_false]
      exact overallCases_of_all_eq hc1 hc2 hc3 hov
    · have habs_q : |q| = q := abs_of_pos hq_pos
      have hc1 : ¬ case1ErrorCond p q (-q) b := by
        rw [case1ErrorCond_iff, hdiv2]
        rintro ((⟨h | ⟨h, _⟩, _⟩) | ⟨h, _⟩ | ⟨h, _⟩)
        · rw [abs_neg] at h; exact lt_irrefl _ h
        · rw [abs_neg, habs_q] at h; apply hq0; linarith
        · rw [abs_neg, habs_q] at h; linarith
        · exact absurd h hq0
      have hc2 : ¬ case2ErrorCond p q (-q) b := by
        rw [case2ErrorCond_iff, hdiv3]
        rintro ((⟨h | ⟨h, _⟩, _⟩) | ⟨h, _⟩ | ⟨_, h, _⟩)
        · rw [abs_neg] at h; exact lt_irrefl _ h
        · rw [habs_q] at h; apply hq0; linarith
        · rw [habs_q] at h; linarith
        · exact absurd h hq0
      exact overallCases_of_only3 hc1 hc2 hc3 hov

private lemma overallCases_abs_gt (p q a b : ℝ) (ha0 : a ≠ 0) (hq0 : q ≠ 0) (hgt : |a| > |q|) :
    OverallCasesProp p q a b := by
  have hK : overallParamK q a = q / a := by
    rw [overallParamK_def]; exact ite_eq_left ⟨le_of_lt hgt, ha0⟩
  have hc1 : ¬ case1ErrorCond p q a b := by
    rw [case1ErrorCond_iff]
    rintro ((⟨h | ⟨hq_eq, _⟩, _⟩) | ⟨h, _⟩ | ⟨hq_eq, _⟩)
    · exact not_lt_of_ge (le_of_lt hgt) h
    · rw [hq_eq, abs_neg, abs_abs] at hgt; exact lt_irrefl _ hgt
    · have := le_abs_self q; linarith
    · exact absurd hq_eq hq0
  have hc2 : case2ErrorCond p q a b ↔ p < -(b * (q / a)) ∨ (a < -|q| ∧ p = -(b * (q / a))) := by
    rw [case2ErrorCond_iff]
    simp only [hgt, ha0, false_and, or_false, true_or, true_and, mul_div_assoc]
  have hc3 : ¬ case3ErrorCond p q a b := by
    rw [case3ErrorCond_iff]; rintro ⟨rfl, _⟩; rw [abs_neg] at hgt; exact lt_irrefl _ hgt
  have hov : overallSignErrorCond p q a b ↔
      p < -(b * (q / a)) ∨ (a < -|q| ∧ p = -(b * (q / a))) := by
    rw [overallSignErrorCond_iff, hK]
    have hq_not : ¬ (q > |a|) := by intro h; have := le_abs_self q; linarith
    simp only [hq_not, or_false]
  exact overallCases_of_only2 hc1 hc2 hc3 hov

/-- Mutual exclusion of two-of-three sign errors and parity equivalence with
`overallSignErrorCond` (Section 4.4):
for all `p, q, a, b : ℝ`, it is impossible for two of Cases 1–3 to hold while the third fails,
and `overallSignErrorCond` holds iff an odd number of Cases 1–3 hold. -/
theorem not_two_of_three_errorConds_and_overall_iff (p q a b : ℝ) :
    (¬ (case1ErrorCond p q a b ∧ case2ErrorCond p q a b ∧ ¬ case3ErrorCond p q a b)) ∧
    (¬ (case1ErrorCond p q a b ∧ ¬ case2ErrorCond p q a b ∧ case3ErrorCond p q a b)) ∧
    (¬ (¬ case1ErrorCond p q a b ∧ case2ErrorCond p q a b ∧ case3ErrorCond p q a b)) ∧
    (overallSignErrorCond p q a b ↔
      ((case1ErrorCond p q a b ↔ ¬ case2ErrorCond p q a b) ↔ ¬ case3ErrorCond p q a b)) := by
  change OverallCasesProp p q a b
  by_cases ha0 : a = 0 <;> by_cases hq0 : q = 0
  · subst ha0; subst hq0; exact overallCases_zero_zero p b
  · subst ha0; exact overallCases_zero_ne p q b hq0
  · subst hq0; exact overallCases_ne_zero p a b ha0
  · rcases lt_trichotomy |a| |q| with hlt | heq | hgt
    · exact overallCases_abs_lt p q a b ha0 hq0 hlt
    · exact overallCases_abs_eq p q a b ha0 hq0 heq
    · exact overallCases_abs_gt p q a b ha0 hq0 hgt

private lemma sign_triple_prod_eq_overall (p q a b : ℝ) (m : ℕ) :
    (if case1ErrorCond p q a b then (-1 : ℂ) ^ m else 1) *
      (if case2ErrorCond p q a b then (-1 : ℂ) ^ m else 1) *
      (if case3ErrorCond p q a b then (-1 : ℂ) ^ m else 1) =
    (if overallSignErrorCond p q a b then (-1 : ℂ) ^ m else 1) := by
  obtain ⟨h12, h13, h23, hover⟩ := not_two_of_three_errorConds_and_overall_iff p q a b
  have hsq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  by_cases hc1 : case1ErrorCond p q a b <;>
    by_cases hc2 : case2ErrorCond p q a b <;>
    by_cases hc3 : case3ErrorCond p q a b
  · have hc : overallSignErrorCond p q a b := hover.mpr (by tauto)
    simp [hc1, hc2, hc3, hc, hsq]
  · exact absurd ⟨hc1, hc2, hc3⟩ h12
  · exact absurd ⟨hc1, hc2, hc3⟩ h13
  · have hc : overallSignErrorCond p q a b := hover.mpr (by tauto)
    simp [hc1, hc2, hc3, hc]
  · exact absurd ⟨hc1, hc2, hc3⟩ h23
  · have hc : overallSignErrorCond p q a b := hover.mpr (by tauto)
    simp [hc1, hc2, hc3, hc]
  · have hc : overallSignErrorCond p q a b := hover.mpr (by tauto)
    simp [hc1, hc2, hc3, hc]
  · have hc : ¬ overallSignErrorCond p q a b := fun h ↦ by have := hover.mp h; tauto
    simp [hc1, hc2, hc3, hc]

private lemma ofReal_pos_mul_cpow {r : ℝ} (hr : 0 < r) (w s : ℂ) :
    ((r : ℂ) * w) ^ s = (r : ℂ) ^ s * w ^ s := by
  by_cases hw : w = 0
  · subst hw; by_cases hs : s = 0 <;> simp [hs]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hrC hw),
    Complex.cpow_def_of_ne_zero hrC, Complex.cpow_def_of_ne_zero hw,
    Complex.log_ofReal_mul hr hw, ← Complex.ofReal_log hr.le, add_mul, Complex.exp_add]

/-- Main sign-error theorem for `f` (`\label{eq:f_Im_final}` vs. `\label{eq:orig_int}`): for all
real `p, q, a, b` with `(b - p)² + (a + q)² > 0`
and all `m : ℕ`, the original Gradshteyn–Ryzhik formula `grOldF` equals
`(if overallSignErrorCond p q a b then (-1)^m else 1) * complexIntegral p q a b m`. -/
theorem grOldF_eq (p q a b : ℝ) (m : ℕ)
    (hY : (b - p) ^ 2 + (a + q) ^ 2 > 0) :
    grOldF p q a b m =
      (if overallSignErrorCond p q a b then (-1 : ℂ) ^ m else 1) *
        complexIntegral p q a b m := by
  have hY0 : paramY p q a b ≠ 0 := paramY_ofReal_ne_zero_of_sum_sq_pos hY
  have hYbar0 : starRingEnd ℂ (paramY p q a b) ≠ 0 := by simpa using hY0
  have hsum_pos : 0 < (b - p) ^ 2 + (a + q) ^ 2 := hY
  set X : ℂ := paramX p q a b
  set Y : ℂ := paramY p q a b
  set Ybar : ℂ := starRingEnd ℂ Y
  set s₁ : ℂ := if case1ErrorCond p q a b then (-1 : ℂ) ^ m else 1
  set s₂ : ℂ := if case2ErrorCond p q a b then (-1 : ℂ) ^ m else 1
  set s₃ : ℂ := if case3ErrorCond p q a b then (-1 : ℂ) ^ m else 1
  have h1 : (X * Ybar) ^ ((m : ℂ) / 2) =
      ((paramA p q a b - I * paramB p q a b) ^ ((m : ℂ) / 2)) * ((4 : ℂ) ^ (-(m : ℂ) / 2)) := by
    have hXYbar : X * Ybar =
        ((1 / 4 : ℝ) : ℂ) * (paramA p q a b - I * paramB p q a b) := by
      dsimp only [X, Ybar, Y]
      rw [paramX_mul_conj_paramY]; push_cast; ring
    have h4inv : ((1 / 4 : ℝ) : ℂ) ^ ((m : ℂ) / 2) = (4 : ℂ) ^ (-(m : ℂ) / 2) := by
      rw [show ((1 / 4 : ℝ) : ℂ) = ((4 : ℝ) : ℂ)⁻¹ by push_cast; norm_num,
        Complex.inv_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 4),
        show -(m : ℂ) / 2 = -((m : ℂ) / 2) by ring, Complex.cpow_neg]
      norm_num
    rw [hXYbar, ofReal_pos_mul_cpow (by norm_num : (0 : ℝ) < 1 / 4), h4inv]
    ring
  have h3 : (Y * Ybar) ^ (-(m : ℂ) / 2) =
      ((((b - p : ℂ) ^ 2 + (a + q : ℂ) ^ 2)) ^ (-(m : ℂ) / 2)) * ((4 : ℂ) ^ ((m : ℂ) / 2)) := by
    have hYYbar : Y * Ybar =
        ((4⁻¹ : ℝ) : ℂ) * (((b - p) ^ 2 + (a + q) ^ 2 : ℝ) : ℂ) := by
      dsimp only [Ybar, Y]
      rw [paramY_mul_conj]; push_cast; ring
    have h4inv : ((4⁻¹ : ℝ) : ℂ) ^ (-(m : ℂ) / 2) = (4 : ℂ) ^ ((m : ℂ) / 2) := by
      rw [show ((4⁻¹ : ℝ) : ℂ) = ((4 : ℝ) : ℂ)⁻¹ by push_cast; norm_num,
        Complex.inv_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 4),
        show -(m : ℂ) / 2 = -((m : ℂ) / 2) by ring, Complex.cpow_neg, inv_inv]
      norm_num
    rw [hYYbar, ofReal_pos_mul_cpow (by norm_num : (0 : ℝ) < 4⁻¹), h4inv]
    push_cast; ring
  have h2_arg : 2 * (X ^ ((1 : ℂ) / 2) * Y ^ ((1 : ℂ) / 2)) =
      (if case2ErrorCond p q a b then -1 else 1) *
        (paramC p q a b + I * paramD p q a b) ^ ((1 : ℂ) / 2) := by
    dsimp only [X, Y]
    rw [show (1 : ℂ) / 2 = ((1 : ℕ) : ℂ) / 2 by simp, case2_cpow_eq p q a b 1]
    simp only [Nat.cast_one, pow_one]
    have h4XY : 4 * (paramX p q a b * paramY p q a b) = paramC p q a b + I * paramD p q a b :=
      four_mul_paramX_mul_paramY _ _ _ _
    have h2 : (2 : ℂ) = ((4 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) := by
      rw [show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    have h2mul : (2 : ℂ) * (paramX p q a b * paramY p q a b) ^ ((1 : ℂ) / 2) =
        ((4 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) *
          (paramX p q a b * paramY p q a b) ^ ((1 : ℂ) / 2) := by
      congr 1
    calc 2 * ((if case2ErrorCond p q a b then -1 else 1) *
            (paramX p q a b * paramY p q a b) ^ ((1 : ℂ) / 2))
        = (if case2ErrorCond p q a b then -1 else 1) *
            ((2 : ℂ) * (paramX p q a b * paramY p q a b) ^ ((1 : ℂ) / 2)) := by ring
      _ = (if case2ErrorCond p q a b then -1 else 1) *
            (((4 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) *
              (paramX p q a b * paramY p q a b) ^ ((1 : ℂ) / 2)) := by rw [h2mul]
      _ = (if case2ErrorCond p q a b then -1 else 1) *
            (((4 : ℝ) : ℂ) * (paramX p q a b * paramY p q a b)) ^ ((1 : ℂ) / 2) := by
          rw [← ofReal_pos_mul_cpow (by norm_num : (0 : ℝ) < 4)]
      _ = (if case2ErrorCond p q a b then -1 else 1) *
            (paramC p q a b + I * paramD p q a b) ^ ((1 : ℂ) / 2) := by
          rw [Complex.ofReal_ofNat, h4XY]
  have h2_bessel : Complex.besselI (m : ℂ) (2 * (X ^ ((1 : ℂ) / 2) * Y ^ ((1 : ℂ) / 2))) =
      s₂ * Complex.besselI (m : ℂ) ((paramC p q a b + I * paramD p q a b) ^ ((1 : ℂ) / 2)) := by
    rw [h2_arg]
    dsimp only [s₂]
    split_ifs
    · rw [neg_one_mul, ← Int.cast_natCast m, Complex.besselI_int_neg, zpow_natCast]
    · simp
  have hY_cancel : Ybar ^ ((m : ℂ) / 2) * Ybar ^ (-(m : ℂ) / 2) = 1 := by
    rw [show -(m : ℂ) / 2 = -((m : ℂ) / 2) by ring, ← Complex.cpow_add _ _ hYbar0,
      add_neg_cancel, Complex.cpow_zero]
  have h4_cancel : (4 : ℂ) ^ (-(m : ℂ) / 2) * (4 : ℂ) ^ ((m : ℂ) / 2) = 1 := by
    rw [show -(m : ℂ) / 2 = -((m : ℂ) / 2) by ring, ← Complex.cpow_add _ _ (by norm_num),
      neg_add_cancel, Complex.cpow_zero]
  have hc1 := case1_cpow_eq p q a b m
  have hc3 := case3_cpow_eq p q a b m hY
  change X ^ ((m : ℂ) / 2) * Ybar ^ ((m : ℂ) / 2) = s₁ * (X * Ybar) ^ ((m : ℂ) / 2) at hc1
  change Y ^ (-(m : ℂ) / 2) * Ybar ^ (-(m : ℂ) / 2) = s₃ * (Y * Ybar) ^ (-(m : ℂ) / 2) at hc3
  rw [← sign_triple_prod_eq_overall p q a b m]
  dsimp only [s₁, s₂, s₃] at hc1 hc3 h2_bessel ⊢
  rw [complexIntegral_eq_besselI_uncombined (p : ℂ) q a b m hY0, grOldF_def]
  change 2 * Real.pi * (((b - p : ℂ) ^ 2 + (a + q : ℂ) ^ 2) ^ (-(m : ℂ) / 2)) *
      (paramA p q a b - I * paramB p q a b) ^ ((m : ℂ) / 2) *
      Complex.besselI (m : ℂ) ((paramC p q a b + I * paramD p q a b) ^ ((1 : ℂ) / 2)) =
    (s₁ * s₂ * s₃) * (2 * Real.pi * X ^ ((m : ℂ) / 2) * Y ^ (-(m : ℂ) / 2) *
      Complex.besselI (m : ℂ) (2 * (X ^ ((1 : ℂ) / 2) * Y ^ ((1 : ℂ) / 2))))
  rw [h2_bessel]
  have hprod : (s₁ * (X * Ybar) ^ ((m : ℂ) / 2)) * (s₃ * (Y * Ybar) ^ (-(m : ℂ) / 2)) =
      (X ^ ((m : ℂ) / 2) * Ybar ^ ((m : ℂ) / 2)) *
        (Y ^ (-(m : ℂ) / 2) * Ybar ^ (-(m : ℂ) / 2)) := by
    rw [hc1, hc3]
  have hs1_sq : s₁ * s₁ = 1 := by
    dsimp only [s₁]; split_ifs <;> simp [← pow_add, ← two_mul, pow_mul]
  have hs2_sq : s₂ * s₂ = 1 := by
    dsimp only [s₂]; split_ifs <;> simp [← pow_add, ← two_mul, pow_mul]
  have hs3_sq : s₃ * s₃ = 1 := by
    dsimp only [s₃]; split_ifs <;> simp [← pow_add, ← two_mul, pow_mul]
  calc 2 * Real.pi * (((b - p : ℂ) ^ 2 + (a + q : ℂ) ^ 2) ^ (-(m : ℂ) / 2)) *
        (paramA p q a b - I * paramB p q a b) ^ ((m : ℂ) / 2) *
        Complex.besselI (m : ℂ) ((paramC p q a b + I * paramD p q a b) ^ ((1 : ℂ) / 2))
      = 2 * Real.pi *
          ((((b - p : ℂ) ^ 2 + (a + q : ℂ) ^ 2) ^ (-(m : ℂ) / 2)) * (4 : ℂ) ^ ((m : ℂ) / 2)) *
          ((paramA p q a b - I * paramB p q a b) ^ ((m : ℂ) / 2) * (4 : ℂ) ^ (-(m : ℂ) / 2)) *
          Complex.besselI (m : ℂ) ((paramC p q a b + I * paramD p q a b) ^ ((1 : ℂ) / 2)) := by
        calc _ = 2 * Real.pi * (((b - p : ℂ) ^ 2 + (a + q : ℂ) ^ 2) ^ (-(m : ℂ) / 2)) *
              (paramA p q a b - I * paramB p q a b) ^ ((m : ℂ) / 2) *
              ((4 : ℂ) ^ (-(m : ℂ) / 2) * (4 : ℂ) ^ ((m : ℂ) / 2)) *
              Complex.besselI (m : ℂ)
                ((paramC p q a b + I * paramD p q a b) ^ ((1 : ℂ) / 2)) := by
              rw [h4_cancel, mul_one]
          _ = _ := by ring
    _ = 2 * Real.pi * ((X * Ybar) ^ ((m : ℂ) / 2) * (Y * Ybar) ^ (-(m : ℂ) / 2)) *
          Complex.besselI (m : ℂ) ((paramC p q a b + I * paramD p q a b) ^ ((1 : ℂ) / 2)) := by
        rw [← h1, ← h3]; ring
    _ = (s₁ * s₂ * s₃) * (2 * Real.pi * X ^ ((m : ℂ) / 2) * Y ^ (-(m : ℂ) / 2) *
          (s₂ * Complex.besselI (m : ℂ)
            ((paramC p q a b + I * paramD p q a b) ^ ((1 : ℂ) / 2)))) := by
        calc 2 * Real.pi * ((X * Ybar) ^ ((m : ℂ) / 2) * (Y * Ybar) ^ (-(m : ℂ) / 2)) *
              Complex.besselI (m : ℂ) ((paramC p q a b + I * paramD p q a b) ^ ((1 : ℂ) / 2))
            = (s₁ * s₃) * (2 * Real.pi *
                ((s₁ * (X * Ybar) ^ ((m : ℂ) / 2)) * (s₃ * (Y * Ybar) ^ (-(m : ℂ) / 2))) *
                Complex.besselI (m : ℂ)
                  ((paramC p q a b + I * paramD p q a b) ^ ((1 : ℂ) / 2))) := by
              calc _ = (s₁ * s₁) * (s₃ * s₃) * (2 * Real.pi *
                    ((X * Ybar) ^ ((m : ℂ) / 2) * (Y * Ybar) ^ (-(m : ℂ) / 2)) *
                    Complex.besselI (m : ℂ)
                      ((paramC p q a b + I * paramD p q a b) ^ ((1 : ℂ) / 2))) := by
                    rw [hs1_sq, hs3_sq]; ring
                _ = _ := by ring
          _ = (s₁ * s₃) * (2 * Real.pi *
                ((X ^ ((m : ℂ) / 2) * Ybar ^ ((m : ℂ) / 2)) *
                  (Y ^ (-(m : ℂ) / 2) * Ybar ^ (-(m : ℂ) / 2))) *
                Complex.besselI (m : ℂ)
                  ((paramC p q a b + I * paramD p q a b) ^ ((1 : ℂ) / 2))) := by
              rw [hprod]
          _ = (s₁ * s₃) * (2 * Real.pi * X ^ ((m : ℂ) / 2) * Y ^ (-(m : ℂ) / 2) *
                (Ybar ^ ((m : ℂ) / 2) * Ybar ^ (-(m : ℂ) / 2)) *
                Complex.besselI (m : ℂ)
                  ((paramC p q a b + I * paramD p q a b) ^ ((1 : ℂ) / 2))) := by ring
          _ = (s₁ * s₃) * (s₂ * s₂) * (2 * Real.pi * X ^ ((m : ℂ) / 2) * Y ^ (-(m : ℂ) / 2) *
                Complex.besselI (m : ℂ)
                  ((paramC p q a b + I * paramD p q a b) ^ ((1 : ℂ) / 2))) := by
              rw [hY_cancel, hs2_sq]; ring
          _ = _ := by ring

/-! ### Section 2 & Section 4.4 Branch-Cut Conjugation Repair and Counterexamples -/

private lemma besselI_natCast_conj (m : ℕ) (z : ℂ) :
    Complex.besselI (m : ℂ) (starRingEnd ℂ z) = starRingEnd ℂ (Complex.besselI (m : ℂ) z) := by
  simpa using (Complex.besselI_int_conj m z).symm

private lemma grOldF_conj_of_not_branchCut {p q a b : ℝ} (m : ℕ)
    (hBC : ¬ ((p ^ 2 - q ^ 2 + a ^ 2 - b ^ 2 < 0 ∧ 2 * (p * q + a * b) = 0) ∨
      (p ^ 2 + q ^ 2 - a ^ 2 - b ^ 2 < 0 ∧ 2 * (a * p + b * q) = 0))) :
    starRingEnd ℂ (grOldF p q a b m) =
      2 * Real.pi * (((b - p : ℂ) ^ 2 + (a + q : ℂ) ^ 2) ^ (-(m : ℂ) / 2)) *
        (paramA p q a b + I * paramB p q a b) ^ ((m : ℂ) / 2) *
        Complex.besselI (m : ℂ) ((paramC p q a b - I * paramD p q a b) ^ ((1 : ℂ) / 2)) := by
  rw [not_or] at hBC
  set z₁ : ℂ := (((p ^ 2 - q ^ 2 + a ^ 2 - b ^ 2 : ℝ) : ℂ)) +
    (((-(2 * (p * q + a * b)) : ℝ) : ℂ)) * I
  set z₂ : ℂ := (((p ^ 2 + q ^ 2 - a ^ 2 - b ^ 2 : ℝ) : ℂ)) +
    (((2 * (a * p + b * q) : ℝ) : ℂ)) * I
  have hz₁_eq : paramA (p : ℂ) q a b - I * paramB p q a b = z₁ := by
    rw [paramA_def, paramB_def]; dsimp only [z₁]; push_cast; ring
  have hz₂_eq : paramC (p : ℂ) q a b + I * paramD p q a b = z₂ := by
    rw [paramC_def, paramD_def]; dsimp only [z₂]; push_cast; ring
  have hz₁_conj : starRingEnd ℂ z₁ = paramA p q a b + I * paramB p q a b := by
    rw [paramA_def, paramB_def]; dsimp only [z₁]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have hz₂_conj : starRingEnd ℂ z₂ = paramC p q a b - I * paramD p q a b := by
    rw [paramC_def, paramD_def]; dsimp only [z₂]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have hz₁_arg : z₁.arg ≠ Real.pi := by
    rw [ne_eq, Complex.arg_eq_pi_iff]
    dsimp only [z₁]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, I_im, ofReal_im, sub_self, add_zero,
      add_im, mul_im, mul_one, zero_add]
    simpa [neg_eq_zero] using hBC.1
  have hz₂_arg : z₂.arg ≠ Real.pi := by
    rw [ne_eq, Complex.arg_eq_pi_iff]
    dsimp only [z₂]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, I_im, ofReal_im, sub_self, add_zero,
      add_im, mul_im, mul_one, zero_add]
    exact hBC.2
  have hm_conj : starRingEnd ℂ ((m : ℂ) / 2) = (m : ℂ) / 2 := by
    simp [map_div₀, map_natCast, map_ofNat]
  have hhalf_conj : starRingEnd ℂ ((1 : ℂ) / 2) = (1 : ℂ) / 2 := by
    simp [map_ofNat]
  have hneg_conj : starRingEnd ℂ (-(m : ℂ) / 2) = -(m : ℂ) / 2 := by
    simp [map_div₀, map_natCast, map_ofNat]
  have hpow₁ : starRingEnd ℂ (z₁ ^ ((m : ℂ) / 2)) =
      (paramA p q a b + I * paramB p q a b) ^ ((m : ℂ) / 2) := by
    rw [← hz₁_conj, Complex.conj_cpow z₁ _ hz₁_arg, hm_conj]
  have hpow₂ : starRingEnd ℂ (z₂ ^ ((1 : ℂ) / 2)) =
      (paramC p q a b - I * paramD p q a b) ^ ((1 : ℂ) / 2) := by
    rw [← hz₂_conj, Complex.conj_cpow z₂ _ hz₂_arg, hhalf_conj]
  have hbase : starRingEnd ℂ (((b - p : ℂ) ^ 2 + (a + q : ℂ) ^ 2) ^ (-(m : ℂ) / 2)) =
      ((b - p : ℂ) ^ 2 + (a + q : ℂ) ^ 2) ^ (-(m : ℂ) / 2) := by
    set base : ℂ := (b - p : ℂ) ^ 2 + (a + q : ℂ) ^ 2
    have hre : base = (((b - p) ^ 2 + (a + q) ^ 2 : ℝ) : ℂ) := by dsimp [base]; push_cast; rfl
    have harg : base.arg ≠ Real.pi := by
      rw [hre, Complex.arg_ofReal_of_nonneg (by positivity)]
      exact Real.pi_ne_zero.symm
    have hconj_base : starRingEnd ℂ base = base := by
      rw [hre, Complex.conj_ofReal]
    calc starRingEnd ℂ (base ^ (-(m : ℂ) / 2))
        = starRingEnd ℂ (base ^ (starRingEnd ℂ (-(m : ℂ) / 2))) := by rw [hneg_conj]
      _ = (starRingEnd ℂ base) ^ (-(m : ℂ) / 2) := (Complex.conj_cpow base _ harg).symm
      _ = base ^ (-(m : ℂ) / 2) := by rw [hconj_base]
  rw [grOldF_def, hz₁_eq, hz₂_eq]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, hbase, hpow₁, ← besselI_natCast_conj, hpow₂]

/-- Corrected sign-error relation for Gradshteyn–Ryzhik 3.937 1:
when `(b - p)² + (a + q)² > 0` and neither `A - iB` nor `C + iD` lies on the negative real
branch cut `(-∞, 0)`, `grOldSin p q a b m` equals
`(if overallSignErrorCond p q a b then (-1)^m else 1) * sinIntegral p q a b m`. -/
theorem grOldSin_eq_of_not_branchCut (p q a b : ℝ) (m : ℕ)
    (hY : (b - p) ^ 2 + (a + q) ^ 2 > 0)
    (hBC : ¬ ((p ^ 2 - q ^ 2 + a ^ 2 - b ^ 2 < 0 ∧ 2 * (p * q + a * b) = 0) ∨
      (p ^ 2 + q ^ 2 - a ^ 2 - b ^ 2 < 0 ∧ 2 * (a * p + b * q) = 0))) :
    grOldSin p q a b m =
      (if overallSignErrorCond p q a b then (-1 : ℂ) ^ m else 1) *
        sinIntegral p q a b m := by
  have hsub : grOldSin p q a b m =
      (grOldF p q a b m - starRingEnd ℂ (grOldF p q a b m)) / (2 * I) := by
    rw [grOldF_conj_of_not_branchCut m hBC, grOldSin_def, grOldF_def]
    have hI : I ≠ 0 := I_ne_zero
    field_simp [hI]
    ring_nf
    simp only [I_sq]
    ring
  rw [hsub, grOldF_eq p q a b m hY, sinIntegral_ofReal_eq_sub_conj_div, map_mul]
  by_cases hover : overallSignErrorCond p q a b <;> simp [hover]; ring

/-- Corrected sign-error relation for Gradshteyn–Ryzhik 3.937 2:
when `(b - p)² + (a + q)² > 0` and neither `A - iB` nor `C + iD` lies on the negative real
branch cut `(-∞, 0)`, `grOldCos p q a b m` equals
`(if overallSignErrorCond p q a b then (-1)^m else 1) * cosIntegral p q a b m`. -/
theorem grOldCos_eq_of_not_branchCut (p q a b : ℝ) (m : ℕ)
    (hY : (b - p) ^ 2 + (a + q) ^ 2 > 0)
    (hBC : ¬ ((p ^ 2 - q ^ 2 + a ^ 2 - b ^ 2 < 0 ∧ 2 * (p * q + a * b) = 0) ∨
      (p ^ 2 + q ^ 2 - a ^ 2 - b ^ 2 < 0 ∧ 2 * (a * p + b * q) = 0))) :
    grOldCos p q a b m =
      (if overallSignErrorCond p q a b then (-1 : ℂ) ^ m else 1) *
        cosIntegral p q a b m := by
  have hadd : grOldCos p q a b m =
      (starRingEnd ℂ (grOldF p q a b m) + grOldF p q a b m) / 2 := by
    rw [grOldF_conj_of_not_branchCut m hBC, grOldCos_def, grOldF_def]
    ring
  rw [hadd, grOldF_eq p q a b m hY, cosIntegral_ofReal_eq_half_add_conj, map_mul]
  by_cases hover : overallSignErrorCond p q a b <;> simp [hover] <;> ring

private lemma neg_three_cpow_half :
    ((-3 : ℂ) ^ ((1 : ℂ) / 2)) = (Real.sqrt 3 : ℂ) * I := by
  have hne : (-3 : ℂ) ≠ 0 := by norm_num
  have hnorm : ‖(-3 : ℂ)‖ = 3 := by norm_num
  have harg : Complex.arg (-3 : ℂ) = Real.pi := by
    have h3 : (-3 : ℂ) = ((-3 : ℝ) : ℂ) := by norm_num
    rw [h3, Complex.arg_ofReal_of_neg (by norm_num)]
  have hlog : Complex.log (-3 : ℂ) = (Real.log 3 : ℂ) + (Real.pi : ℂ) * I := by
    rw [Complex.log, hnorm, harg]
  rw [Complex.cpow_def_of_ne_zero hne, hlog, add_mul, Complex.exp_add,
    show (Real.pi : ℂ) * I * ((1 : ℂ) / 2) = ((Real.pi : ℂ) / 2) * I by ring,
    Complex.exp_pi_div_two_mul_I,
    show (Real.log 3 : ℂ) * ((1 : ℂ) / 2) = (((Real.log 3 / 2 : ℝ) : ℂ)) by push_cast; ring,
    ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
  congr 3
  ring

private lemma ascPochhammer_two_eval (n : ℕ) :
    Polynomial.eval ((1 : ℂ) + 1) (ascPochhammer ℂ n) = (((n + 1).factorial : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, ih, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast]
    have hfac : ((n + 1 + 1).factorial : ℝ) = ((n + 1).factorial : ℝ) * ((n + 2 : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hfac, Complex.ofReal_mul]
    congr 1
    push_cast
    ring

private lemma besselI_one_sqrt_three_ne_zero :
    Complex.besselI (1 : ℂ) (Real.sqrt 3 : ℂ) ≠ 0 := by
  have hb := besselI_natCast_eq_cpow_mul_hypergeometric0F1 1 (Real.sqrt 3 : ℂ)
  rw [Nat.cast_one] at hb
  rw [hb]
  refine mul_ne_zero ?_ ?_
  · refine div_ne_zero ?_ (by norm_num)
    simp
  · have hm : ∀ n : ℕ, ((1 : ℂ) + 1) + n ≠ 0 := fun n ↦ by
      rw [show (1 : ℂ) + 1 + n = ((n + 2 : ℕ) : ℂ) by push_cast; ring]
      exact Nat.cast_ne_zero.mpr (by omega)
    have harg : (((Real.sqrt 3 : ℂ) / 2) ^ 2) = (((3 / 4 : ℝ) : ℂ)) := by
      have hsq : ((Real.sqrt 3 : ℂ)) ^ 2 = (3 : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      calc ((Real.sqrt 3 : ℂ) / 2) ^ 2 = ((Real.sqrt 3 : ℂ)) ^ 2 / 4 := by ring
        _ = (3 : ℂ) / 4 := by rw [hsq]
        _ = ((3 / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [harg]
    have hsum := Complex.hasSum_hypergeometric0F1 hm (((3 / 4 : ℝ) : ℂ))
    have hre := Complex.hasSum_re hsum
    have hterm_nonneg : ∀ n : ℕ, 0 ≤
        ((((3 / 4 : ℝ) : ℂ) ^ n /
          (Polynomial.eval ((1 : ℂ) + 1) (ascPochhammer ℂ n) * (n.factorial : ℂ)))).re := by
      intro n
      rw [ascPochhammer_two_eval, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
        ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
      positivity
    have h0 : 0 <
        ((((3 / 4 : ℝ) : ℂ) ^ 0 /
          (Polynomial.eval ((1 : ℂ) + 1) (ascPochhammer ℂ 0) * ((0 : ℕ).factorial : ℂ)))).re := by
      simp
    have hpos : 0 < (Complex.hypergeometric0F1 ((1 : ℂ) + 1) ((3 / 4 : ℝ) : ℂ)).re :=
      lt_of_lt_of_le h0 (le_hasSum hre 0 fun n _ ↦ hterm_nonneg n)
    intro h0_eq
    rw [h0_eq, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos

/-- Genuine-carrier counterexample to Section 2 (`\label{sec:orig_dev}`, after
`\label{eq:f_Im_final}`) and Section 4.4 (last paragraph): at `(p, q, a, b, m) = (0, 2, 1, 0, 1)`,
we have `(b - p)² + (a + q)² = 9 > 0`, `overallSignErrorCond 0 2 1 0` holds, and
`realCosIntegral 0 2 1 0 1 = 0`, yet `grOldCos 0 2 1 0 1 ≠ 0` because `A - iB = -3` lies on
the negative real branch cut (`conj((-3)^{1/2}) = -conj(-3)^{1/2}`). -/
theorem grOldCos_branchCut_counterexample :
    ((0 : ℝ) - 0) ^ 2 + ((1 : ℝ) + 2) ^ 2 > 0 ∧
      overallSignErrorCond 0 2 1 0 ∧
      realCosIntegral 0 2 1 0 1 = 0 ∧
      grOldCos 0 2 1 0 1 ≠ (realCosIntegral 0 2 1 0 1 : ℂ) := by
  have hcos_real0 : realCosIntegral 0 2 1 0 1 = 0 := by
    rw [realCosIntegral_eq_hypergeometric0F1, paramA'_def, paramB'_def, paramC'_def, paramD'_def]
    simp only [ofReal_zero, ofReal_ofNat, ofReal_one, zero_add, Nat.cast_one, Nat.factorial_one,
      div_one, pow_one, mul_zero, zero_mul]
    have h34 : ((0 : ℂ) ^ 2 + 2 ^ 2 - 1 ^ 2 - 0 ^ 2) / 4 = ((3 / 4 : ℝ) : ℂ) := by push_cast; ring
    have hsub0 : (0 : ℂ) / 2 = 0 := zero_div 2
    have him : ((1 : ℂ) - 2) / 2 = -(1 / 2 : ℂ) := by ring
    rw [h34, hsub0, him, zero_sub, zero_add]
    simp
  refine ⟨by norm_num, ?_, hcos_real0, ?_⟩
  · rw [overallSignErrorCond_iff, overallParamK_def]
    norm_num
  · rw [hcos_real0, Complex.ofReal_zero, grOldCos_def]
    have hA : paramA ((0 : ℝ) : ℂ) ((2 : ℝ) : ℂ) ((1 : ℝ) : ℂ) ((0 : ℝ) : ℂ) = -3 := by
      rw [paramA_def]; norm_num
    have hB : paramB ((0 : ℝ) : ℂ) ((2 : ℝ) : ℂ) ((1 : ℝ) : ℂ) ((0 : ℝ) : ℂ) = 0 := by
      rw [paramB_def]; norm_num
    have hC : paramC ((0 : ℝ) : ℂ) ((2 : ℝ) : ℂ) ((1 : ℝ) : ℂ) ((0 : ℝ) : ℂ) = 3 := by
      rw [paramC_def]; norm_num
    have hD : paramD ((0 : ℝ) : ℂ) ((2 : ℝ) : ℂ) ((1 : ℝ) : ℂ) ((0 : ℝ) : ℂ) = 0 := by
      rw [paramD_def]; norm_num
    rw [hA, hB, hC, hD]
    simp only [mul_zero, add_zero, sub_zero, Nat.cast_one]
    rw [neg_three_cpow_half]
    have hsqrt3 : ((3 : ℂ) ^ ((1 : ℂ) / 2)) = (Real.sqrt 3 : ℂ) := by
      rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
        show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_eq_rpow]
    rw [hsqrt3]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    · rw [Complex.cpow_def_of_ne_zero (by norm_num)]
      exact Complex.exp_ne_zero _
    · have h2 : (((Real.sqrt 3 : ℂ) * I) * Complex.besselI 1 (Real.sqrt 3 : ℂ) +
          ((Real.sqrt 3 : ℂ) * I) * Complex.besselI 1 (Real.sqrt 3 : ℂ)) =
          2 * (Real.sqrt 3 : ℂ) * I * Complex.besselI 1 (Real.sqrt 3 : ℂ) := by ring
      rw [h2]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) I_ne_zero)
        besselI_one_sqrt_three_ne_zero
      simp

private lemma hypergeometric0F1_two_neg_three_quarters_ne_zero :
    Complex.hypergeometric0F1 ((1 : ℂ) + 1) (-3 / 4) ≠ 0 := by
  have hm : ∀ n : ℕ, ((1 : ℂ) + 1) + n ≠ 0 := fun n ↦ by
    rw [show (1 : ℂ) + 1 + n = ((n + 2 : ℕ) : ℂ) by push_cast; ring]
    exact Nat.cast_ne_zero.mpr (by omega)
  have harg : (-3 / 4 : ℂ) = (((-3 / 4 : ℝ) : ℂ)) := by push_cast; ring
  rw [harg]
  have hsum := Complex.hasSum_hypergeometric0F1 hm (((-3 / 4 : ℝ) : ℂ))
  set f : ℕ → ℂ := fun n ↦
    (((-3 / 4 : ℝ) : ℂ) ^ n /
      (Polynomial.eval ((1 : ℂ) + 1) (ascPochhammer ℂ n) * (n.factorial : ℂ)))
  have hf_val : ∀ n : ℕ,
      f n = (((-3 / 4 : ℝ) ^ n / (((n + 1).factorial * n.factorial : ℕ) : ℝ)) : ℂ) := by
    intro n
    dsimp only [f]
    rw [ascPochhammer_two_eval]
    push_cast
    ring
  change HasSum f _ at hsum
  have hsum' : HasSum f
      (Complex.hypergeometric0F1 ((1 : ℂ) + 1) (((-3 / 4 : ℝ) : ℂ)) -
        (∑ i ∈ Finset.range 2, f i) + ∑ i ∈ Finset.range 2, f i) := by
    rwa [sub_add_cancel]
  have hsplit : HasSum (fun k : ℕ ↦ f (k + 2))
      (Complex.hypergeometric0F1 ((1 : ℂ) + 1) (((-3 / 4 : ℝ) : ℂ)) -
        ∑ i ∈ Finset.range 2, f i) := (hasSum_nat_add_iff 2).mpr hsum'
  have htsum : Complex.hypergeometric0F1 ((1 : ℂ) + 1) (((-3 / 4 : ℝ) : ℂ)) =
      (∑ i ∈ Finset.range 2, f i) + ∑' k : ℕ, f (k + 2) := by
    rw [hsplit.tsum_eq, add_sub_cancel]
  have hhead : ∑ i ∈ Finset.range 2, f i = ((5 / 8 : ℝ) : ℂ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, hf_val 0, hf_val 1]
    push_cast
    norm_num
  have hbound : ∀ k : ℕ, ‖f (k + 2)‖ ≤ (1 / 12 : ℝ) * (3 / 4 : ℝ) ^ (k + 2) := by
    intro k
    rw [hf_val (k + 2), norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by norm_num : (-3 / 4 : ℝ) < 0), neg_div, neg_neg,
      Complex.norm_real, Real.norm_eq_abs, Nat.abs_cast]
    have hfac3 : (3 : ℕ).factorial ≤ (k + 3).factorial := Nat.factorial_le (by omega)
    have hfac2 : (2 : ℕ).factorial ≤ (k + 2).factorial := Nat.factorial_le (by omega)
    have hdenom : (12 : ℝ) ≤ (((k + 3).factorial * (k + 2).factorial : ℕ) : ℝ) := by
      have h12 : 12 ≤ (k + 3).factorial * (k + 2).factorial := by
        calc 12 = (3 : ℕ).factorial * (2 : ℕ).factorial := by decide
          _ ≤ (k + 3).factorial * (k + 2).factorial := Nat.mul_le_mul hfac3 hfac2
      exact_mod_cast h12
    rw [div_le_iff₀ (by positivity)]
    have hpow_nonneg : 0 ≤ (3 / 4 : ℝ) ^ (k + 2) := by positivity
    nlinarith
  have hgeom_sum : HasSum (fun k : ℕ ↦ (1 / 12 : ℝ) * (3 / 4 : ℝ) ^ (k + 2)) (3 / 16 : ℝ) := by
    have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1)
    have hmul := hg.mul_left ((1 / 12 : ℝ) * (3 / 4 : ℝ) ^ 2)
    convert hmul using 1
    · ext k; rw [pow_add]; ring
    · norm_num
  have htail_norm : ‖∑' k : ℕ, f (k + 2)‖ ≤ 3 / 16 := by
    have hsum_f : Summable fun k : ℕ ↦ ‖f (k + 2)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hgeom_sum.summable
    calc ‖∑' k : ℕ, f (k + 2)‖
        ≤ ∑' k : ℕ, ‖f (k + 2)‖ := norm_tsum_le_tsum_norm hsum_f
      _ ≤ ∑' k : ℕ, (1 / 12 : ℝ) * (3 / 4 : ℝ) ^ (k + 2) :=
          Summable.tsum_le_tsum hbound hsum_f hgeom_sum.summable
      _ = 3 / 16 := hgeom_sum.tsum_eq
  intro h0
  rw [htsum, hhead] at h0
  have hre := congrArg Complex.re h0
  rw [add_re, Complex.ofReal_re, Complex.zero_re] at hre
  have habs := neg_abs_le (∑' k : ℕ, f (k + 2)).re
  have hre_le : |(∑' k : ℕ, f (k + 2)).re| ≤ ‖∑' k : ℕ, f (k + 2)‖ := Complex.abs_re_le_norm _
  linarith

/-- Second genuine-carrier branch-cut counterexample: at `(p, q, a, b, m) = (0, 1, 2, 0, 1)`,
`(b - p)² + (a + q)² = 9 > 0` and `overallSignErrorCond 0 1 2 0` is false, yet
`grOldSin 0 1 2 0 1 = 0 ≠ sinIntegral 0 1 2 0 1` because `C + iD = -3` lies on the
negative real branch cut (`(-3)^{1/2} = √3 i`). -/
theorem grOldSin_branchCut_counterexample :
    ((0 : ℝ) - 0) ^ 2 + ((2 : ℝ) + 1) ^ 2 > 0 ∧
      ¬ overallSignErrorCond 0 1 2 0 ∧
      grOldSin 0 1 2 0 1 = 0 ∧
      grOldSin 0 1 2 0 1 ≠ sinIntegral 0 1 2 0 1 := by
  have hgr0 : grOldSin 0 1 2 0 1 = 0 := by
    rw [grOldSin_def]
    have hA : paramA ((0 : ℝ) : ℂ) ((1 : ℝ) : ℂ) ((2 : ℝ) : ℂ) ((0 : ℝ) : ℂ) = 3 := by
      rw [paramA_def]; norm_num
    have hB : paramB ((0 : ℝ) : ℂ) ((1 : ℝ) : ℂ) ((2 : ℝ) : ℂ) ((0 : ℝ) : ℂ) = 0 := by
      rw [paramB_def]; norm_num
    have hC : paramC ((0 : ℝ) : ℂ) ((1 : ℝ) : ℂ) ((2 : ℝ) : ℂ) ((0 : ℝ) : ℂ) = -3 := by
      rw [paramC_def]; norm_num
    have hD : paramD ((0 : ℝ) : ℂ) ((1 : ℝ) : ℂ) ((2 : ℝ) : ℂ) ((0 : ℝ) : ℂ) = 0 := by
      rw [paramD_def]; norm_num
    rw [hA, hB, hC, hD]
    simp only [mul_zero, add_zero, sub_zero, Nat.cast_one]
    rw [neg_three_cpow_half]
    ring
  have hsin_ne : sinIntegral 0 1 2 0 1 ≠ 0 := by
    have hsin_eq := sinIntegral_ofReal_eq_hypergeometric0F1 0 1 2 0 1
    simp only [ofReal_zero, ofReal_one, ofReal_ofNat] at hsin_eq
    rw [hsin_eq]
    have hA' : paramA' 0 1 2 0 = 0 := by rw [paramA'_def]; norm_num
    have hB' : paramB' 0 1 2 0 = 1 / 2 := by rw [paramB'_def]; norm_num
    have hC' : paramC' 0 1 2 0 = -3 / 4 := by rw [paramC'_def]; norm_num
    have hD' : paramD' 0 1 2 0 = 0 := by rw [paramD'_def]; norm_num
    rw [hA', hB', hC', hD']
    simp only [Nat.cast_one, Nat.factorial_one, div_one, pow_one, zero_sub, zero_add, mul_zero,
      sub_zero]
    have heq : (I * Real.pi) *
        (-(I * (1 / 2 : ℂ)) * Complex.hypergeometric0F1 ((1 : ℂ) + 1) (-3 / 4) -
          (I * (1 / 2 : ℂ)) * Complex.hypergeometric0F1 ((1 : ℂ) + 1) (-3 / 4 + 0)) =
        (Real.pi : ℂ) * Complex.hypergeometric0F1 ((1 : ℂ) + 1) (-3 / 4) := by
      rw [add_zero]
      calc _ = -((Real.pi : ℂ) * I ^ 2 *
              Complex.hypergeometric0F1 ((1 : ℂ) + 1) (-3 / 4)) := by ring
        _ = (Real.pi : ℂ) * Complex.hypergeometric0F1 ((1 : ℂ) + 1) (-3 / 4) := by
              rw [I_sq]; ring
    rw [heq]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      hypergeometric0F1_two_neg_three_quarters_ne_zero
  refine ⟨by norm_num, ?_, hgr0, ?_⟩
  · rw [overallSignErrorCond_iff, overallParamK_def]
    norm_num
  · rw [hgr0]
    exact hsin_ne.symm

/-- Section 4.4 (`\label{subsec:overall}`, final paragraph): when `p = b = 0` and `m` is odd,
`Re(f) = 0`, i.e., `realCosIntegral 0 q a 0 m = 0`. -/
theorem realCosIntegral_zero_of_p_b_zero (q a : ℝ) {m : ℕ} (hm : Odd m) :
    realCosIntegral 0 q a 0 m = 0 := by
  rw [realCosIntegral_eq_hypergeometric0F1, paramA'_def, paramB'_def, paramC'_def, paramD'_def]
  simp only [ofReal_zero, add_zero, mul_zero, zero_mul, zero_div, zero_sub, zero_add, sub_zero]
  set z : ℂ := I * (((a : ℂ) - q) / 2)
  set F : ℂ := Complex.hypergeometric0F1 ((m : ℂ) + 1)
    ((0 ^ 2 + (q : ℂ) ^ 2 - (a : ℂ) ^ 2 - 0 ^ 2) / 4)
  have hneg : (-z) ^ m + z ^ m = 0 := by
    rw [neg_eq_neg_one_mul, mul_pow, hm.neg_one_pow]; ring
  rw [show (-z) ^ m * F + z ^ m * F = ((-z) ^ m + z ^ m) * F by ring, hneg, zero_mul, mul_zero,
    Complex.zero_re]

/-- Section 4.4 (`\label{subsec:overall}`, final paragraph): when `a = q = 0`, `Im(f) = 0`, i.e.,
`realSinIntegral p 0 0 b m = 0` for all `m : ℕ`. -/
theorem realSinIntegral_zero_of_a_q_zero (p b : ℝ) (m : ℕ) :
    realSinIntegral p 0 0 b m = 0 := by
  rw [realSinIntegral_eq_hypergeometric0F1, paramA'_def, paramB'_def, paramC'_def, paramD'_def]
  simp only [ofReal_zero, sub_zero, zero_mul, add_zero, mul_zero, zero_div, sub_self,
    Complex.zero_re]

end Papers.arxiv_2307_14546

end
