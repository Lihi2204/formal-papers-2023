module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weslley da Silva Pereira, "An algorithm for
   scaling vectors by the reciprocal of a complex number", arXiv:2311.05736,
   https://arxiv.org/abs/2311.05736. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.ComplexError
public import Papers.arxiv_2311_05736.Algorithm
public import Papers.arxiv_2311_05736.NumericalAnalysis
public import Papers.arxiv_2311_05736.Invariants

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subnormal Accuracy Counterexample and Normal-Input Error Bounds

Formalization of the subnormal accuracy counterexample and normal-input repair for Section 2
(`main.tex:134`) of Weslley da Silva Pereira, *"An algorithm for scaling vectors by the reciprocal
of a complex number"* (`arXiv:2311.05736`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2311_05736

open FloatingPoint

private lemma six_mul_unitRoundoff_lt_one {p : ℕ} (hp : 3 ≤ p) : 6 * unitRoundoff p < 1 := by
  rw [unitRoundoff_def]
  linarith [(zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (by omega : -(p : ℤ) ≤ -3)).trans_eq (by norm_num : (2 : ℝ) ^ (-3 : ℤ) = 1 / 8)]

private lemma two_zpow_mul_eq (a b c : ℤ) (h : a + b = c := by omega) :
    (2 : ℝ) ^ a * (2 : ℝ) ^ b = (2 : ℝ) ^ c := by rw [← zpow_add₀ (by norm_num), h]

private lemma two_zpow_le (a b : ℤ) (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h

private lemma two_le_expBits_of_minNormal_le_neg_one {fmt : BinaryFormat}
    (h : fmt.minNormalExponent ≤ -1) : 2 ≤ fmt.expBits := by
  by_contra hlt; push Not at hlt
  have hpow : fmt.expBits - 1 = 0 := by omega
  have hmin : fmt.minNormalExponent = 1 := by
    rw [BinaryFormat.minNormalExponent_def, hpow]; norm_num
  omega

private lemma extMul_binary32_zpow (a b c : ℤ) (h : a + b = c := by omega)
    (hlo : -149 ≤ c := by omega) (hhi : c ≤ 127 := by omega) :
    extMul binary32Format (.finite ((2 : ℝ) ^ a)) (.finite ((2 : ℝ) ^ b)) =
      .finite ((2 : ℝ) ^ c) := by
  rw [extMul_finite_finite, two_zpow_mul_eq a b c h]
  exact rnFormat_binary32_zpow c hlo hhi

private lemma extDiv_binary32_zpow (a b c : ℤ) (h : a - b = c := by omega)
    (hlo : -149 ≤ c := by omega) (hhi : c ≤ 127 := by omega) :
    extDiv binary32Format (.finite ((2 : ℝ) ^ a)) (.finite ((2 : ℝ) ^ b)) =
      .finite ((2 : ℝ) ^ c) := by
  rw [extDiv_finite_finite_of_ne_zero binary32Format _ (by positivity),
    ← zpow_sub₀ (by norm_num), h]
  exact rnFormat_binary32_zpow c hlo hhi

private lemma rnFormat_finite_lt_overflow (fmt : BinaryFormat) {x y : ℝ}
    (h : rnFormat fmt x = .finite y) : |x| < overflowThreshold fmt := by
  by_contra hge; push Not at hge
  rw [rnFormat_eq_inf_of_overflowThreshold_le fmt hge] at h; cases h

private lemma rnFormat_nonneg_of_nonneg (fmt : BinaryFormat) {x y : ℝ} (hx : 0 ≤ x)
    (h : rnFormat fmt x = .finite y) : 0 ≤ y := by
  rw [rnFormat_def] at h
  by_cases hov : overflowThreshold fmt ≤ |x|
  · rw [ite_eq_left_iff.mpr (fun h0 ↦ False.elim (h0 hov))] at h; cases h
  · rw [ite_eq_right_iff.mpr (fun h0 ↦ False.elim (hov h0))] at h
    by_cases hsub : |x| < smallestNormal fmt
    · rw [ite_eq_left_iff.mpr (fun h0 ↦ False.elim (h0 hsub))] at h
      injection h with hy; subst hy
      have hre : (0 : ℤ) ≤ roundEven (x / smallestSubnormal fmt) := by
        simpa [roundEven_zero] using roundEven_mono (div_nonneg hx (smallestSubnormal_pos fmt).le)
      exact mul_nonneg (by exact_mod_cast hre) (smallestSubnormal_pos fmt).le
    · rw [ite_eq_right_iff.mpr (fun h0 ↦ False.elim (hsub h0))] at h
      injection h with hy; subst hy
      simpa [rnBinade_zero] using rnBinade_mono fmt.one_le_precision hx

private lemma rnFormat_mul_same_sign (fmt : BinaryFormat) {x y : ℝ}
    (h : rnFormat fmt x = .finite y) : 0 ≤ x * y := by
  rcases le_total 0 x with hx | hx
  · exact mul_nonneg hx (rnFormat_nonneg_of_nonneg fmt hx h)
  · have hneg : rnFormat fmt (-x) = .finite (-y) := by
      rw [rnFormat_neg, h, ExtFloat.extNeg_finite]
    have hy : y ≤ 0 := by linarith [rnFormat_nonneg_of_nonneg fmt (neg_nonneg.mpr hx) hneg]
    exact mul_nonneg_of_nonpos_of_nonpos hx hy

private lemma rnFormat_subnormal_err (fmt : BinaryFormat) (hExp : 2 ≤ fmt.expBits) {x y : ℝ}
    (hsub : |x| < smallestNormal fmt) (hy : rnFormat fmt x = .finite y) :
    |y - x| ≤ unitRoundoff fmt.precision * smallestNormal fmt := by
  obtain ⟨y', hy', herr⟩ := abs_subnormal_rnFormat_sub_le fmt hExp hsub
  rw [hy] at hy'; injection hy' with hyy; rw [hyy]; refine herr.trans_eq ?_
  rw [smallestSubnormal_def, unitRoundoff_def, smallestNormal_def, BinaryFormat.precision_def,
    div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
  congr 1; push_cast; ring

private lemma rnFormat_normal_pert (fmt : BinaryFormat) {x y : ℝ}
    (hlo : smallestNormal fmt ≤ |x|) (hy : rnFormat fmt x = .finite y) :
    ∃ δ : ℝ, |δ| ≤ unitRoundoff fmt.precision ∧ y = x * (1 + δ) := by
  obtain ⟨y', hy', hrnd⟩ :=
    isFloatRound_rnFormat_normal fmt hlo (rnFormat_finite_lt_overflow fmt hy)
  rw [hy] at hy'; injection hy' with hyy
  obtain ⟨δ, hδ, hval⟩ := (isFloatRound_iff _ _ _).mp hrnd
  rw [formatUnitRoundoff_def] at hδ
  exact ⟨δ, hδ, by rwa [← hyy] at hval⟩

private lemma extInSafeRange_eq_finite {fmt : BinaryFormat} {z : ExtFloat}
    (h : extInSafeRange fmt z) : ∃ r : ℝ, z = .finite r ∧ inSafeRange fmt r := by
  cases z with
  | finite r => exact ⟨r, rfl, by simpa [extInSafeRange_finite] using h⟩
  | _ => simp at h

private lemma extUr_unpack_finite (fmt : BinaryFormat) {ar ai u : ℝ} (har : ar ≠ 0)
    (hu : extUr fmt (.finite ar) (.finite ai) = .finite u) :
    ∃ q r : ℝ, rnFormat fmt (ai / ar) = .finite q ∧ rnFormat fmt (ai * q) = .finite r ∧
      rnFormat fmt (ar + r) = .finite u ∧ |ar| ≤ |ar + r| := by
  rw [extUr_def, extDiv_finite_finite_of_ne_zero fmt ai har] at hu
  cases hq : rnFormat fmt (ai / ar) with
  | nan => rw [rnFormat_def] at hq; split_ifs at hq
  | inf _ =>
    have hai : ai ≠ 0 := fun h0 ↦ by rw [h0, zero_div, rnFormat_zero] at hq; cases hq
    rw [hq, extMul_finite_inf, ite_eq_right_iff.mpr (fun h0 ↦ False.elim (hai h0)),
      extAdd_finite_inf] at hu
    cases hu
  | finite q =>
    rw [hq, extMul_finite_finite] at hu
    cases hm : rnFormat fmt (ai * q) with
    | nan => rw [rnFormat_def] at hm; split_ifs at hm
    | inf _ => rw [hm, extAdd_finite_inf] at hu; cases hu
    | finite r =>
      have hr_sign : 0 ≤ ar * r := by
        rcases eq_or_ne (ai * q) 0 with h0 | h0
        · rw [h0, rnFormat_zero] at hm; injection hm with hr; subst hr; simp
        · exact nonneg_of_mul_nonneg_left (by
            rw [show (ar * r) * (ai * q) ^ 2 = (ar ^ 2 * ((ai / ar) * q)) * ((ai * q) * r) by
              field_simp]
            exact mul_nonneg (mul_nonneg (sq_nonneg ar) (rnFormat_mul_same_sign fmt hq))
              (rnFormat_mul_same_sign fmt hm)) (sq_pos_of_ne_zero h0)
      rw [hm, extAdd_finite_finite] at hu
      exact ⟨q, r, rfl, hm, hu, sq_le_sq.mp (by nlinarith [sq_nonneg r])⟩

private def zeroOrNormal (fmt : BinaryFormat) (x : ℝ) : Prop :=
  x = 0 ∨ (smallestNormal fmt ≤ |x| ∧ |x| < overflowThreshold fmt)

private lemma rnFormat_zero_or_normal_pert (fmt : BinaryFormat) {x : ℝ}
    (hx : zeroOrNormal fmt x) :
    ∃ y η : ℝ, rnFormat fmt x = .finite y ∧ |η| ≤ unitRoundoff fmt.precision ∧
      y = x * (1 + η) := by
  rcases hx with rfl | ⟨hlo, hhi⟩
  · exact ⟨0, 0, rnFormat_zero fmt, by simp [(unitRoundoff_pos fmt.precision).le], by ring⟩
  · obtain ⟨y, hy, hrnd⟩ := isFloatRound_rnFormat_normal fmt hlo hhi
    obtain ⟨η, hη, hval⟩ := (isFloatRound_iff _ _ _).mp hrnd
    rw [formatUnitRoundoff_def] at hη
    exact ⟨y, η, hy, hη, hval⟩

private lemma extComplexMul_pert_normwise_le (fmt : BinaryFormat) (hp3 : 3 ≤ fmt.precision)
    {r0 i0 wr wi θr θi : ℝ} (z : ℂ) (hr : wr = r0 * (1 + θr)) (hi : wi = i0 * (1 + θi))
    (hθr : |θr| ≤ gammaConst 4 (unitRoundoff fmt.precision))
    (hθi : |θi| ≤ gammaConst 4 (unitRoundoff fmt.precision))
    (hm₁ : zeroOrNormal fmt (wr * z.re)) (hm₂ : zeroOrNormal fmt ((-wi) * z.im))
    (hm₃ : zeroOrNormal fmt (wr * z.im)) (hm₄ : zeroOrNormal fmt ((-wi) * z.re))
    (hsub : zeroOrNormal fmt ((extMul fmt (.finite wr) (.finite z.re)).toReal -
      (extMul fmt (.finite (-wi)) (.finite z.im)).toReal))
    (hadd : zeroOrNormal fmt ((extMul fmt (.finite wr) (.finite z.im)).toReal +
      (extMul fmt (.finite (-wi)) (.finite z.re)).toReal)) :
    ‖(⟨r0, -i0⟩ : ℂ) * z - (extComplexMul fmt ⟨.finite wr, .finite (-wi)⟩
        (ExtComplex.ofComplex z)).toComplex‖ ≤
      Real.sqrt 2 * gammaConst 6 (unitRoundoff fmt.precision) * ‖(⟨r0, -i0⟩ : ℂ) * z‖ := by
  have hm : ∀ {a b : ℝ}, zeroOrNormal fmt (a * b) →
      ∃ m η : ℝ, extMul fmt (.finite a) (.finite b) = .finite m ∧
        |η| ≤ unitRoundoff fmt.precision ∧ m = (a * b) * (1 + η) := fun hab ↦ by
    obtain ⟨m, η, r, hη, v⟩ := rnFormat_zero_or_normal_pert fmt hab
    exact ⟨m, η, (extMul_finite_finite fmt _ _).trans r, hη, v⟩
  obtain ⟨m₁, η₁, e₁, h₁, v₁⟩ := hm hm₁; obtain ⟨m₂, η₂, e₂, h₂, v₂⟩ := hm hm₂
  obtain ⟨m₃, η₃, e₃, h₃, v₃⟩ := hm hm₃; obtain ⟨m₄, η₄, e₄, h₄, v₄⟩ := hm hm₄
  simp only [e₁, e₂, e₃, e₄, ExtFloat.toReal_finite] at hsub hadd
  obtain ⟨yr, η₅, r₅, h₅, v₅⟩ := rnFormat_zero_or_normal_pert fmt hsub
  obtain ⟨yi, η₆, r₆, h₆, v₆⟩ := rnFormat_zero_or_normal_pert fmt hadd
  rw [show (extComplexMul fmt ⟨.finite wr, .finite (-wi)⟩ (ExtComplex.ofComplex z)).toComplex =
      flComplexMul ⟨wr, -wi⟩ z η₁ η₂ η₃ η₄ η₅ η₆ by
    rw [extComplexMul_def, ExtComplex.ofComplex_re, ExtComplex.ofComplex_im,
      e₁, e₂, e₃, e₄, extSub_finite_finite, extAdd_finite_finite, r₅, r₆]
    apply Complex.ext <;> simp [flComplexMul_re, flComplexMul_im, v₁, v₂, v₃, v₄, v₅, v₆]]
  exact norm_complexMul_sub_flComplexMul_perturbed_le (k := 4) ⟨r0, -i0⟩ ⟨wr, -wi⟩ z
    η₁ η₂ η₃ η₄ η₅ η₆ (unitRoundoff_pos fmt.precision).le
    (by norm_num; exact six_mul_unitRoundoff_lt_one hp3)
    hr (by dsimp; rw [hi]; ring) hθr hθi h₁ h₂ h₃ h₄ h₅ h₆

/-! ### Subnormal Case 3(b) accuracy counterexample -/

/-- Subnormal Case 3(b) accuracy counterexample in `binary32Format`: for `ar = 2 ^ (-148)` and
`ai = 2 ^ (-149)`, `extUr` flushes `2 ^ (-150)` to zero, giving `25%` relative error
(`1 / 4 > gammaConst 4 (unitRoundoff binary32Format.precision)`) and exceeding
`Real.sqrt 2 * gammaConst 6 u * ‖a⁻¹ * x‖` at `x = 2 ^ (-100)`. -/
theorem binary32_subnormal_case3b_accuracy_counterexample :
    let ar : ℝ := (2 : ℝ) ^ (-148 : ℤ)
    let ai : ℝ := (2 : ℝ) ^ (-149 : ℤ)
    let a : ℂ := ⟨ar, ai⟩
    let x : ℂ := ((2 : ℝ) ^ (-100 : ℤ) : ℝ)
    (IsFiniteBinaryFloat binary32Format ar ∧ IsFiniteBinaryFloat binary32Format ai ∧
        ar ≠ 0 ∧ ai ≠ 0) ∧
      classifyBranch binary32Format (ExtComplex.ofComplex a) = .case3b ∧
      extUr binary32Format (.finite ar) (.finite ai) = .finite ((2 : ℝ) ^ (-148 : ℤ)) ∧
      recipUr ar ai = (5 / 4 : ℝ) * (2 : ℝ) ^ (-148 : ℤ) ∧
      extDiv binary32Format (.finite (smallestNormal binary32Format))
          (extUr binary32Format (.finite ar) (.finite ai)) =
        .finite ((2 : ℝ) ^ (22 : ℤ)) ∧
      smallestNormal binary32Format / recipUr ar ai = (4 / 5 : ℝ) * (2 : ℝ) ^ (22 : ℤ) ∧
      |(extDiv binary32Format (.finite (smallestNormal binary32Format))
            (extUr binary32Format (.finite ar) (.finite ai))).toReal -
          smallestNormal binary32Format / recipUr ar ai| =
        (1 / 4 : ℝ) * |smallestNormal binary32Format / recipUr ar ai| ∧
      gammaConst 4 (unitRoundoff binary32Format.precision) *
          |smallestNormal binary32Format / recipUr ar ai| <
        |(extDiv binary32Format (.finite (smallestNormal binary32Format))
            (extUr binary32Format (.finite ar) (.finite ai))).toReal -
          smallestNormal binary32Format / recipUr ar ai| ∧
      Real.sqrt 2 * gammaConst 6 (unitRoundoff binary32Format.precision) * ‖a⁻¹ * x‖ <
        ‖a⁻¹ * x -
          (extRecipApply binary32Format (ExtComplex.ofComplex a)
            (ExtComplex.ofComplex x)).toComplex‖ := by
  intro ar ai a x
  have ⟨har_pos, hai_pos⟩ : 0 < ar ∧ 0 < ai := by dsimp [ar, ai]; constructor <;> positivity
  have hur_eq :
      extUr binary32Format (.finite ar) (.finite ai) = .finite ((2 : ℝ) ^ (-148 : ℤ)) := by
    rw [show ar = (2 : ℝ) ^ (-148 : ℤ) from rfl, show ai = (2 : ℝ) ^ (-149 : ℤ) from rfl,
      extUr_def, extDiv_binary32_zpow (-149) (-148) (-1), extMul_finite_finite,
      two_zpow_mul_eq (-149) (-1) (-150),
      rnFormat_binary32_flush_zpow (-150) (by omega),
      extAdd_finite_finite, add_zero, rnFormat_binary32_zpow (-148) (by omega) (by omega)]
  have hui_eq :
      extUi binary32Format (.finite ar) (.finite ai) = .finite (5 * (2 : ℝ) ^ (-149 : ℤ)) := by
    rw [show ar = (2 : ℝ) ^ (-148 : ℤ) from rfl, show ai = (2 : ℝ) ^ (-149 : ℤ) from rfl,
      extUi_def, extDiv_binary32_zpow (-148) (-149) 1, extMul_binary32_zpow (-148) 1 (-147),
      extAdd_finite_finite,
      show (2 : ℝ) ^ (-149 : ℤ) + (2 : ℝ) ^ (-147 : ℤ) = 5 * (2 : ℝ) ^ (-149 : ℤ) by norm_num,
      rnFormat_eq_finite_self_iff binary32Format (by simp [binary32Format_def])]
    exact (isFiniteBinaryFloat_iff binary32Format _).mpr
      (Or.inr (Or.inr ⟨5, by norm_num, by rw [binary32Format_def]; norm_num,
        by rw [binary32Format_minNormalExponent, binary32Format_def]; norm_num⟩))
  have hbr : classifyBranch binary32Format (ExtComplex.ofComplex a) = .case3b := by
    have hsm : |(2 : ℝ) ^ (-148 : ℤ)| < smallestNormal binary32Format := by
      rw [smallestNormal_binary32]; norm_num
    refine classifyBranch_eq_case3b binary32Format (by simp [a, hai_pos.ne'])
      (by simp [a, har_pos.ne']) (fun ⟨h1, _⟩ ↦ ?_) (Or.inl ?_)
    · rw [ExtComplex.ofComplex_re, ExtComplex.ofComplex_im, hur_eq, extInSafeRange_finite,
        inSafeRange_iff] at h1
      linarith [h1.1, hsm]
    · simp only [a, ExtComplex.ofComplex_re, ExtComplex.ofComplex_im, hur_eq,
        ExtFloat.isFinite_finite, ExtFloat.toReal_finite]
      exact ⟨trivial, hsm⟩
  have hrecip_ur : recipUr ar ai = (5 / 4 : ℝ) * (2 : ℝ) ^ (-148 : ℤ) := by
    rw [recipUr_def]; dsimp [ar, ai]; norm_num
  have hext_div : extDiv binary32Format (.finite (smallestNormal binary32Format))
      (extUr binary32Format (.finite ar) (.finite ai)) = .finite ((2 : ℝ) ^ (22 : ℤ)) := by
    rw [hur_eq, smallestNormal_binary32]; exact extDiv_binary32_zpow (-126) (-148) 22
  have hdiv_exact :
      smallestNormal binary32Format / recipUr ar ai = (4 / 5 : ℝ) * (2 : ℝ) ^ (22 : ℤ) := by
    rw [smallestNormal_binary32, hrecip_ur]; norm_num
  have hdiff_eq : |(extDiv binary32Format (.finite (smallestNormal binary32Format))
        (extUr binary32Format (.finite ar) (.finite ai))).toReal -
      smallestNormal binary32Format / recipUr ar ai| =
      (1 / 4 : ℝ) * |smallestNormal binary32Format / recipUr ar ai| := by
    rw [hext_div, ExtFloat.toReal_finite, hdiv_exact]; norm_num
  refine ⟨⟨isFiniteBinaryFloat_binary32_zpow (-148) (by omega) (by omega),
    isFiniteBinaryFloat_binary32_zpow (-149) (by omega) (by omega),
    har_pos.ne', hai_pos.ne'⟩, hbr, hur_eq, hrecip_ur, hext_div, hdiv_exact, hdiff_eq, ?_, ?_⟩
  · rw [hdiff_eq]
    exact mul_lt_mul_of_pos_right
      (by rw [gammaConst_def, unitRoundoff_def, binary32Format_precision]; norm_num)
      (by rw [hdiv_exact]; positivity)
  · obtain ⟨wi, hwi_eq⟩ : ∃ wi : ℝ, extDiv binary32Format
        (.finite (smallestNormal binary32Format))
        (extUi binary32Format (.finite ar) (.finite ai)) = .finite wi := by
      rw [hui_eq, extDiv_finite_finite_of_ne_zero binary32Format _ (by positivity), rnFormat_def,
        ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (not_le.mpr (by
          rw [smallestNormal_binary32, overflowThreshold_binary32]; norm_num)))]
      split_ifs <;> exact ⟨_, rfl⟩
    have hres_re : (extRecipApply binary32Format (ExtComplex.ofComplex a)
        (ExtComplex.ofComplex x)).toComplex.re = (2 : ℝ) ^ (48 : ℤ) := by
      rw [extRecipApply_of_case3b hbr, ExtComplex.toComplex_re, extRealComplexMul_re,
        extComplexMul_re]
      simp only [a, x, ExtComplex.ofComplex_re, ExtComplex.ofComplex_im,
        Complex.ofReal_re, Complex.ofReal_im]
      rw [hext_div, hwi_eq, ExtFloat.extNeg_finite, extMul_finite_finite binary32Format (-wi) 0,
        mul_zero, rnFormat_zero, extMul_binary32_zpow 22 (-100) (-78), extSub_finite_finite,
        sub_zero, rnFormat_binary32_zpow (-78) (by omega) (by omega),
        show (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) by norm_num, smallestNormal_binary32,
        extDiv_binary32_zpow 0 (-126) 126, extMul_binary32_zpow 126 (-78) 48,
        ExtFloat.toReal_finite]
    have hax_re : (a⁻¹ * x).re = (4 / 5 : ℝ) * (2 : ℝ) ^ (48 : ℤ) := by
      rw [complex_inv_eq_recipUr_recipUi (a := a) har_pos.ne' hai_pos.ne', Complex.mul_re,
        show x.im = 0 from Complex.ofReal_im _, hrecip_ur]
      dsimp [a, x]; norm_num
    have hax_im : (a⁻¹ * x).im = -(2 / 5 : ℝ) * (2 : ℝ) ^ (48 : ℤ) := by
      rw [complex_inv_eq_recipUr_recipUi (a := a) har_pos.ne' hai_pos.ne', Complex.mul_im,
        show x.im = 0 from Complex.ofReal_im _, recipUi_def]
      dsimp [a, x]; norm_num
    have hax_norm_le : ‖a⁻¹ * x‖ ≤ (2 : ℝ) ^ (48 : ℤ) := le_of_sq_le_sq (by
      rw [Complex.sq_norm, Complex.normSq_apply, hax_re, hax_im]; norm_num) (by positivity)
    have hgam : 0 < gammaConst 6 (unitRoundoff binary32Format.precision) ∧
        gammaConst 6 (unitRoundoff binary32Format.precision) < 1 / 10 := by
      rw [gammaConst_def, unitRoundoff_def, binary32Format_precision]; norm_num
    calc Real.sqrt 2 * gammaConst 6 (unitRoundoff binary32Format.precision) * ‖a⁻¹ * x‖
        ≤ Real.sqrt 2 * gammaConst 6 (unitRoundoff binary32Format.precision) *
            (2 : ℝ) ^ (48 : ℤ) :=
          mul_le_mul_of_nonneg_left hax_norm_le (mul_nonneg (Real.sqrt_nonneg _) hgam.1.le)
      _ < (1 / 5 : ℝ) * (2 : ℝ) ^ (48 : ℤ) := mul_lt_mul_of_pos_right (by
          nlinarith [show Real.sqrt 2 < 2 by rw [Real.sqrt_lt' (by norm_num)]; norm_num])
          (by positivity)
      _ ≤ _ := le_trans (by rw [Complex.sub_re, hax_re, hres_re]; norm_num)
          (Complex.abs_re_le_norm _)

/-! ### Normal-input `extUr` enclosure and reciprocal division perturbation bounds -/

/-- Multiplicative enclosure for `extUr` on normal inputs (`smallestNormal fmt ≤ |ar|, |ai|`) with
`fmt.minNormalExponent ≤ -2`, allowing subnormal intermediate `ai / ar` or `ai * q`. -/
theorem extUr_normal_mul_enclosure (fmt : BinaryFormat) (hFrac : 1 ≤ fmt.fracBits)
    (hemin : fmt.minNormalExponent ≤ -2) {ar ai ur : ℝ}
    (har_sf : smallestNormal fmt ≤ |ar|) (hai_sf : smallestNormal fmt ≤ |ai|)
    (hur : extUr fmt (.finite ar) (.finite ai) = .finite ur) :
    ∃ α ∈ Set.Icc ((1 - unitRoundoff fmt.precision) ^ 3)
        ((1 + unitRoundoff fmt.precision) ^ 3),
      ur = recipUr ar ai * α := by
  have hp2 : 2 ≤ fmt.precision := by rw [BinaryFormat.precision_def]; omega
  have hExp : 2 ≤ fmt.expBits := two_le_expBits_of_minNormal_le_neg_one (by omega)
  set u : ℝ := unitRoundoff fmt.precision
  have hu_nn : 0 ≤ u := (unitRoundoff_pos fmt.precision).le
  have h2u : 2 * u < 1 := by
    rw [show u = unitRoundoff fmt.precision from rfl, unitRoundoff_def]
    linarith [(two_zpow_le (-(fmt.precision : ℤ)) (-2) (by omega)).trans_eq
      (by norm_num : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4)]
  have har_ne : ar ≠ 0 := abs_pos.mp (lt_of_lt_of_le (smallestNormal_pos fmt) har_sf)
  have hrec_ne : recipUr ar ai ≠ 0 := recipUr_ne_zero har_ne
  obtain ⟨q, r, hq_rn, hr_rn, hur_rn, har_le⟩ := extUr_unpack_finite fmt har_ne hur
  obtain ⟨δ₃, hδ₃, hur_val⟩ := rnFormat_normal_pert fmt (le_trans har_sf har_le) hur_rn
  have hfrom : |(ar + r) - recipUr ar ai| ≤ u * |recipUr ar ai| →
      ∃ α ∈ Set.Icc ((1 - u) ^ 3) ((1 + u) ^ 3), ur = recipUr ar ai * α := fun herr ↦ by
    set ε := ((ar + r) - recipUr ar ai) / recipUr ar ai
    have hb := abs_le.mp (show |ε| ≤ u by rwa [abs_div, div_le_iff₀ (abs_pos.mpr hrec_ne)])
    have hd := abs_le.mp hδ₃
    have hsq : (1 - u) ^ 2 ≤ (1 + ε) * (1 + δ₃) ∧ (1 + ε) * (1 + δ₃) ≤ (1 + u) ^ 2 := by
      rw [sq, sq]
      exact ⟨mul_le_mul (by linarith [hb.1]) (by linarith [hd.1]) (by linarith) (by linarith),
        mul_le_mul (by linarith [hb.2]) (by linarith [hd.2]) (by linarith [hb.1]) (by linarith)⟩
    refine ⟨_, ⟨le_trans (by nlinarith [sq_nonneg (1 - u)]) hsq.1,
      le_trans hsq.2 (by nlinarith [sq_nonneg (1 + u)])⟩, ?_⟩
    rw [hur_val, show ar + r = recipUr ar ai * (1 + ε) by dsimp [ε]; field_simp [hrec_ne]; ring,
      mul_assoc]
  have hid : (ar + r) - recipUr ar ai = (r - ai * q) + ai * (q - ai / ar) := by
    rw [recipUr_def]; ring
  by_cases hq_sub : |ai / ar| < smallestNormal fmt
  · have hsf_le : smallestNormal fmt ≤ 1 / 4 := by
      rw [smallestNormal_def]
      exact (two_zpow_le fmt.minNormalExponent (-2) hemin).trans_eq (by norm_num)
    have hq_err := rnFormat_subnormal_err fmt hExp hq_sub hq_rn
    have hq_le : |q| ≤ 2 * smallestNormal fmt := by
      have h := abs_add_le (q - ai / ar) (ai / ar); rw [sub_add_cancel] at h
      nlinarith [smallestNormal_pos fmt]
    rw [abs_div, div_lt_iff₀ (abs_pos.mpr har_ne)] at hq_sub
    have h1_lt_ar : 1 < |ar| := by
      by_contra hle; push Not at hle
      linarith [mul_le_of_le_one_right (smallestNormal_pos fmt).le hle, hai_sf]
    have hsf_sq : smallestNormal fmt * smallestNormal fmt ≤ 1 / 16 := by
      nlinarith [smallestNormal_pos fmt]
    have hprod_err : |ai * (q - ai / ar)| ≤ (1 / 16 : ℝ) * u * |ar| := by
      rw [abs_mul]
      nlinarith [mul_le_mul hq_sub.le hq_err (abs_nonneg _)
        (mul_nonneg (smallestNormal_pos fmt).le (abs_nonneg _)), mul_nonneg hu_nn (abs_nonneg ar)]
    have hr_err : |r - ai * q| ≤ (1 / 4 : ℝ) * u * |ar| := by
      by_cases hr_sub : |ai * q| < smallestNormal fmt
      · nlinarith [rnFormat_subnormal_err fmt hExp hr_sub hr_rn,
          mul_le_mul_of_nonneg_left hsf_le hu_nn, mul_le_mul_of_nonneg_left h1_lt_ar.le hu_nn]
      · obtain ⟨δ₂, hδ₂, hr_val⟩ := rnFormat_normal_pert fmt (not_lt.mp hr_sub) hr_rn
        have hdiff : |r - ai * q| ≤ u * |ai * q| := by
          rw [hr_val, show (ai * q) * (1 + δ₂) - ai * q = δ₂ * (ai * q) by ring, abs_mul]
          exact mul_le_mul_of_nonneg_right hδ₂ (abs_nonneg _)
        have haiq : |ai * q| ≤ (1 / 8 : ℝ) * |ar| := by
          rw [abs_mul]
          nlinarith [mul_le_mul hq_sub.le hq_le (abs_nonneg _)
            (mul_nonneg (smallestNormal_pos fmt).le (abs_nonneg _)), abs_nonneg ar]
        nlinarith [mul_le_mul_of_nonneg_left haiq hu_nn, abs_nonneg ar]
    have htri := abs_add_le (r - ai * q) (ai * (q - ai / ar)); rw [← hid] at htri
    exact hfrom (by linarith [mul_nonneg hu_nn (abs_nonneg ar),
      mul_le_mul_of_nonneg_left (abs_le_abs_recipUr ar ai) hu_nn])
  · obtain ⟨δ₁, hδ₁, hq_val⟩ := rnFormat_normal_pert fmt (not_lt.mp hq_sub) hq_rn
    by_cases hr_sub : |ai * q| < smallestNormal fmt
    · have hterm1 : |r - ai * q| ≤ u * |ar| :=
        (rnFormat_subnormal_err fmt hExp hr_sub hr_rn).trans
          (mul_le_mul_of_nonneg_left har_sf hu_nn)
      have hterm2 : |ai * (q - ai / ar)| ≤ u * (ai * (ai / |ar|)) := by
        rw [show ai * (q - ai / ar) = δ₁ * (ai * (ai / ar)) by rw [hq_val]; ring,
          abs_mul, abs_mul, abs_div, show |ai| * (|ai| / |ar|) = ai * (ai / |ar|) by
            rw [← mul_div_assoc, ← sq, sq_abs, sq, mul_div_assoc]]
        exact mul_le_mul_of_nonneg_right hδ₁ (by rw [← mul_div_assoc, ← sq]; positivity)
      have htri := abs_add_le (r - ai * q) (ai * (q - ai / ar)); rw [← hid] at htri
      exact hfrom (by rw [abs_recipUr_eq_add har_ne]; linarith)
    · obtain ⟨δ₂, hδ₂, hr_val⟩ := rnFormat_normal_pert fmt (not_lt.mp hr_sub) hr_rn
      rw [show ur = flRecipUr ar ai δ₁ δ₂ δ₃ by
        rw [hur_val, hr_val, hq_val, flRecipUr_def, flAdd_def, flMul_def, flRealDiv_def]]
      exact flRecipUr_mul_enclosure har_ne hu_nn h2u hδ₁ hδ₂ hδ₃

private lemma extDiv_one_of_enclosure (fmt : BinaryFormat) (hp3 : 3 ≤ fmt.precision)
    {den val : ℝ} (hden : den ≠ 0) (hsafe : inSafeRange fmt den) (hval : val ≠ 0)
    (hencl : ∃ α ∈ Set.Icc ((1 - unitRoundoff fmt.precision) ^ 3)
        ((1 + unitRoundoff fmt.precision) ^ 3), den = val * α) :
    ∃ w : ℝ, extDiv fmt (.finite 1) (.finite den) = .finite w ∧
      ∃ θ : ℝ, |θ| ≤ gammaConst 4 (unitRoundoff fmt.precision) ∧ w = val⁻¹ * (1 + θ) := by
  have hsafe_inv := (inSafeRange_inv_iff fmt den).mpr hsafe
  rw [← one_div, inSafeRange_iff] at hsafe_inv
  obtain ⟨w, hw_rn, hw_round⟩ := isFloatRound_rnFormat_normal fmt hsafe_inv.1
    (lt_of_le_of_lt hsafe_inv.2 (invSmallestNormal_lt_overflowThreshold fmt))
  obtain ⟨δ, hδ, hw_val⟩ := (isFloatRound_iff _ _ _).mp hw_round
  rw [formatUnitRoundoff_def] at hδ
  obtain ⟨α, hα_mem, hden_eq⟩ := hencl
  have hdiv := abs_div_prod_bounds_sub_one_le_gammaConst (a := 1) (b := 3) (P := 1 + δ)
    (unitRoundoff_pos fmt.precision).le
    (by norm_num; linarith [six_mul_unitRoundoff_lt_one hp3])
    (by rw [pow_one]; linarith [(abs_le.mp hδ).1])
    (by rw [pow_one]; linarith [(abs_le.mp hδ).2]) hα_mem.1 hα_mem.2
  refine ⟨w, by rw [extDiv_finite_finite_of_ne_zero fmt 1 hden, hw_rn], (1 + δ) / α - 1,
    by simpa using hdiv.2, by rw [hw_val, hden_eq]; field_simp [hval, hdiv.1.ne']; ring⟩

/-- Relative error bound (`gammaConst 4 (unitRoundoff fmt.precision)`) for unscaled and
`smallestNormal`-scaled reciprocal division of `extUr` on normal inputs
(`smallestNormal fmt ≤ |ar|, |ai|`) with `fmt.minNormalExponent ≤ -2`. -/
theorem extDiv_scaled_normal_extUr_pert (fmt : BinaryFormat) (hemin : fmt.minNormalExponent ≤ -2)
    (hp3 : 3 ≤ fmt.precision) {ar ai ur : ℝ}
    (har_sf : smallestNormal fmt ≤ |ar|) (hai_sf : smallestNormal fmt ≤ |ai|)
    (hur : extUr fmt (.finite ar) (.finite ai) = .finite ur) :
    (inSafeRange fmt ur →
      ∃ wr : ℝ, extDiv fmt (.finite 1) (extUr fmt (.finite ar) (.finite ai)) = .finite wr ∧
        ∃ θ_r : ℝ, |θ_r| ≤ gammaConst 4 (unitRoundoff fmt.precision) ∧
          wr = (recipUr ar ai)⁻¹ * (1 + θ_r)) ∧
      (extMul fmt (.finite (smallestNormal fmt)) (.finite ur) =
          .finite (smallestNormal fmt * ur) →
        inSafeRange fmt (smallestNormal fmt * ur) →
        ∃ wr : ℝ,
          extDiv fmt (.finite 1)
              (extMul fmt (.finite (smallestNormal fmt)) (extUr fmt (.finite ar) (.finite ai))) =
            .finite wr ∧
          ∃ θ_r : ℝ, |θ_r| ≤ gammaConst 4 (unitRoundoff fmt.precision) ∧
            wr = (invSmallestNormal fmt / recipUr ar ai) * (1 + θ_r)) := by
  have hFrac : 1 ≤ fmt.fracBits := by have := BinaryFormat.precision_def fmt; omega
  have hrec_ne : recipUr ar ai ≠ 0 :=
    recipUr_ne_zero (abs_pos.mp (lt_of_lt_of_le (smallestNormal_pos fmt) har_sf))
  obtain ⟨α, hα_mem, hur_eq⟩ := extUr_normal_mul_enclosure fmt hFrac hemin har_sf hai_sf hur
  refine ⟨fun hsafe ↦ ?_, fun hmul hsafe_sc ↦ ?_⟩
  · rw [hur]
    exact extDiv_one_of_enclosure fmt hp3 (abs_pos.mp (lt_of_lt_of_le (smallestNormal_pos fmt)
      ((inSafeRange_iff fmt ur).mp hsafe).1)) hsafe hrec_ne ⟨α, hα_mem, hur_eq⟩
  · obtain ⟨wr, hwr_eq, θ_r, hθ, hwr_val⟩ := extDiv_one_of_enclosure fmt hp3
      (abs_pos.mp (lt_of_lt_of_le (smallestNormal_pos fmt)
        ((inSafeRange_iff fmt _).mp hsafe_sc).1))
      hsafe_sc (mul_ne_zero (smallestNormal_pos fmt).ne' hrec_ne)
      ⟨α, hα_mem, by rw [hur_eq]; ring⟩
    exact ⟨wr, by rw [hur, hmul]; exact hwr_eq, θ_r, hθ, by rw [hwr_val, mul_inv,
      (eq_inv_of_mul_eq_one_right (smallestNormal_mul_invSmallestNormal fmt)).symm,
      div_eq_mul_inv]⟩

/-- Symmetric `gammaConst 4 (unitRoundoff fmt.precision)` relative error bound for `extUi`. -/
theorem extDiv_scaled_normal_extUi_pert (fmt : BinaryFormat) (hemin : fmt.minNormalExponent ≤ -2)
    (hp3 : 3 ≤ fmt.precision) {ar ai ui : ℝ}
    (har_sf : smallestNormal fmt ≤ |ar|) (hai_sf : smallestNormal fmt ≤ |ai|)
    (hui : extUi fmt (.finite ar) (.finite ai) = .finite ui) :
    (inSafeRange fmt ui →
      ∃ wi : ℝ, extDiv fmt (.finite 1) (extUi fmt (.finite ar) (.finite ai)) = .finite wi ∧
        ∃ θ_i : ℝ, |θ_i| ≤ gammaConst 4 (unitRoundoff fmt.precision) ∧
          wi = (recipUi ar ai)⁻¹ * (1 + θ_i)) ∧
      (extMul fmt (.finite (smallestNormal fmt)) (.finite ui) =
          .finite (smallestNormal fmt * ui) →
        inSafeRange fmt (smallestNormal fmt * ui) →
        ∃ wi : ℝ,
          extDiv fmt (.finite 1)
              (extMul fmt (.finite (smallestNormal fmt)) (extUi fmt (.finite ar) (.finite ai))) =
            .finite wi ∧
          ∃ θ_i : ℝ, |θ_i| ≤ gammaConst 4 (unitRoundoff fmt.precision) ∧
            wi = (invSmallestNormal fmt / recipUi ar ai) * (1 + θ_i)) := by
  rw [extUi_eq_extUr_swap] at hui ⊢; rw [recipUi_eq_recipUr_swap]
  exact extDiv_scaled_normal_extUr_pert fmt hemin hp3 hai_sf har_sf hui

/-! ### Normal-input Case 3(a) and Case 3(c)(iii) accuracy theorems -/

/-- Normal-input IEEE-754 Case 3(a) accuracy bound without intermediate non-subnormal hypotheses:
achieves `extRecipScaleOpCount = 6 * n` and `Real.sqrt 2 * gammaConst 6 u * ‖a⁻¹ * x‖` error. -/
theorem case3a_ieee_normwise_error_le_of_normal (fmt : BinaryFormat)
    (hemin : fmt.minNormalExponent ≤ -2) (hp3 : 3 ≤ fmt.precision) (a x : ℂ) (n : ℕ)
    (har_sf : smallestNormal fmt ≤ |a.re|) (hai_sf : smallestNormal fmt ≤ |a.im|)
    (h3a : classifyBranch fmt (ExtComplex.ofComplex a) = .case3a)
    (hm₁ : (extDiv fmt (.finite 1) (extUr fmt (.finite a.re) (.finite a.im))).toReal * x.re = 0 ∨
      (smallestNormal fmt ≤
          |(extDiv fmt (.finite 1) (extUr fmt (.finite a.re) (.finite a.im))).toReal * x.re| ∧
        |(extDiv fmt (.finite 1) (extUr fmt (.finite a.re) (.finite a.im))).toReal * x.re| <
          overflowThreshold fmt))
    (hm₂ : (extDiv fmt (.finite 1) (extUi fmt (.finite a.re) (.finite a.im))).extNeg.toReal *
        x.im = 0 ∨
      (smallestNormal fmt ≤
          |(extDiv fmt (.finite 1) (extUi fmt (.finite a.re) (.finite a.im))).extNeg.toReal *
            x.im| ∧
        |(extDiv fmt (.finite 1) (extUi fmt (.finite a.re) (.finite a.im))).extNeg.toReal *
          x.im| < overflowThreshold fmt))
    (hm₃ : (extDiv fmt (.finite 1) (extUr fmt (.finite a.re) (.finite a.im))).toReal * x.im = 0 ∨
      (smallestNormal fmt ≤
          |(extDiv fmt (.finite 1) (extUr fmt (.finite a.re) (.finite a.im))).toReal * x.im| ∧
        |(extDiv fmt (.finite 1) (extUr fmt (.finite a.re) (.finite a.im))).toReal * x.im| <
          overflowThreshold fmt))
    (hm₄ : (extDiv fmt (.finite 1) (extUi fmt (.finite a.re) (.finite a.im))).extNeg.toReal *
        x.re = 0 ∨
      (smallestNormal fmt ≤
          |(extDiv fmt (.finite 1) (extUi fmt (.finite a.re) (.finite a.im))).extNeg.toReal *
            x.re| ∧
        |(extDiv fmt (.finite 1) (extUi fmt (.finite a.re) (.finite a.im))).extNeg.toReal *
          x.re| < overflowThreshold fmt))
    (hsub_re :
      (extMul fmt (extDiv fmt (.finite 1) (extUr fmt (.finite a.re) (.finite a.im)))
          (.finite x.re)).toReal -
        (extMul fmt (extDiv fmt (.finite 1) (extUi fmt (.finite a.re) (.finite a.im))).extNeg
          (.finite x.im)).toReal = 0 ∨
      (smallestNormal fmt ≤
          |(extMul fmt (extDiv fmt (.finite 1) (extUr fmt (.finite a.re) (.finite a.im)))
              (.finite x.re)).toReal -
            (extMul fmt (extDiv fmt (.finite 1) (extUi fmt (.finite a.re) (.finite a.im))).extNeg
              (.finite x.im)).toReal| ∧
        |(extMul fmt (extDiv fmt (.finite 1) (extUr fmt (.finite a.re) (.finite a.im)))
            (.finite x.re)).toReal -
          (extMul fmt (extDiv fmt (.finite 1) (extUi fmt (.finite a.re) (.finite a.im))).extNeg
            (.finite x.im)).toReal| < overflowThreshold fmt))
    (hadd_im :
      (extMul fmt (extDiv fmt (.finite 1) (extUr fmt (.finite a.re) (.finite a.im)))
          (.finite x.im)).toReal +
        (extMul fmt (extDiv fmt (.finite 1) (extUi fmt (.finite a.re) (.finite a.im))).extNeg
          (.finite x.re)).toReal = 0 ∨
      (smallestNormal fmt ≤
          |(extMul fmt (extDiv fmt (.finite 1) (extUr fmt (.finite a.re) (.finite a.im)))
              (.finite x.im)).toReal +
            (extMul fmt (extDiv fmt (.finite 1) (extUi fmt (.finite a.re) (.finite a.im))).extNeg
              (.finite x.re)).toReal| ∧
        |(extMul fmt (extDiv fmt (.finite 1) (extUr fmt (.finite a.re) (.finite a.im)))
            (.finite x.im)).toReal +
          (extMul fmt (extDiv fmt (.finite 1) (extUi fmt (.finite a.re) (.finite a.im))).extNeg
            (.finite x.re)).toReal| < overflowThreshold fmt)) :
    extRecipScaleOpCount fmt (ExtComplex.ofComplex a) n = 6 * n ∧
      ‖a⁻¹ * x -
          (extRecipApply fmt (ExtComplex.ofComplex a) (ExtComplex.ofComplex x)).toComplex‖ ≤
        Real.sqrt 2 * gammaConst 6 (unitRoundoff fmt.precision) * ‖a⁻¹ * x‖ := by
  obtain ⟨hur_safe, hui_safe⟩ := extInSafeRange_of_classifyBranch_case3a h3a
  obtain ⟨ur, hur_eq, hur_safe'⟩ := extInSafeRange_eq_finite (by simpa using hur_safe)
  obtain ⟨ui, hui_eq, hui_safe'⟩ := extInSafeRange_eq_finite (by simpa using hui_safe)
  obtain ⟨wr, hwr_eq, θ_r, hθr, hwr_val⟩ :=
    (extDiv_scaled_normal_extUr_pert fmt hemin hp3 har_sf hai_sf hur_eq).1 hur_safe'
  obtain ⟨wi_pos, hwi_eq, θ_i, hθi, hwi_val⟩ :=
    (extDiv_scaled_normal_extUi_pert fmt hemin hp3 har_sf hai_sf hui_eq).1 hui_safe'
  simp only [hwr_eq, hwi_eq, ExtFloat.extNeg_finite, ExtFloat.toReal_finite]
    at hm₁ hm₂ hm₃ hm₄ hsub_re hadd_im
  exact ⟨extRecipScaleOpCount_case3a h3a n, by
    rw [extRecipApply_of_case3a h3a, ExtComplex.ofComplex_re, ExtComplex.ofComplex_im,
      hwr_eq, hwi_eq, ExtFloat.extNeg_finite, complex_inv_eq_recipUr_recipUi
        (abs_pos.mp (lt_of_lt_of_le (smallestNormal_pos fmt) har_sf))
        (abs_pos.mp (lt_of_lt_of_le (smallestNormal_pos fmt) hai_sf))]
    exact extComplexMul_pert_normwise_le fmt hp3 x hwr_val hwi_val hθr hθi
      hm₁ hm₂ hm₃ hm₄ hsub_re hadd_im⟩

/-- Exactness of `extRealComplexMul fmt (.finite (smallestNormal fmt)) (ExtComplex.ofComplex x)`
when `2 ≤ fmt.expBits` and both components of `x` are finite IEEE-754 floats that are `0` or
have magnitude at least `1`. -/
theorem extRealComplexMul_smallestNormal_exact_of_ge_one (fmt : BinaryFormat)
    (hExp : 2 ≤ fmt.expBits) {x : ℂ}
    (hxre_fp : IsFiniteBinaryFloat fmt x.re) (hxim_fp : IsFiniteBinaryFloat fmt x.im)
    (hxre_ge : x.re = 0 ∨ 1 ≤ |x.re|) (hxim_ge : x.im = 0 ∨ 1 ≤ |x.im|) :
    extRealComplexMul fmt (.finite (smallestNormal fmt)) (ExtComplex.ofComplex x) =
      ExtComplex.ofComplex (((smallestNormal fmt : ℝ) : ℂ) * x) := by
  have hcomp : ∀ t : ℝ, IsFiniteBinaryFloat fmt t → (t = 0 ∨ 1 ≤ |t|) →
      extMul fmt (.finite (smallestNormal fmt)) (.finite t) = .finite (smallestNormal fmt * t) :=
    fun t ht_fp ht_ge ↦ by
      rcases ht_ge with rfl | ht1
      · rw [extMul_finite_finite, mul_zero, rnFormat_zero]
      · have habs : |t * smallestNormal fmt| = smallestNormal fmt * |t| := by
          rw [mul_comm, abs_mul, abs_of_pos (smallestNormal_pos fmt)]
        rw [extMul_finite_finite, (rnFormat_eq_finite_self_iff fmt hExp _).mpr (by
          rw [mul_comm, smallestNormal_def]
          exact isFiniteBinaryFloat_mul_zpow_two_of_bounds fmt.minNormalExponent ht_fp
            (by rw [← smallestNormal_def, habs]
                exact le_mul_of_one_le_right (smallestNormal_pos fmt).le ht1)
            (by rw [← smallestNormal_def, habs]
                exact (mul_le_of_le_one_left (abs_nonneg _)
                  (smallestNormal_le_one hExp)).trans
                  (abs_le_largestFinite_of_isFiniteBinaryFloat ht_fp)))]
  rw [extRealComplexMul_def, ExtComplex.ofComplex_def, ExtComplex.ofComplex_def]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero, hcomp x.re hxre_fp hxre_ge, hcomp x.im hxim_fp hxim_ge]

/-- Case 3(c)(iii) normal-input accuracy: `w` is finite with
`gammaConst 4 (unitRoundoff fmt.precision)` accuracy and `extRecipApply` achieves `8 * n` ops and
`Real.sqrt 2 * gammaConst 6 u * ‖a⁻¹ * x‖` error. -/
theorem case3ciii_ieee_recip_and_normwise_error_le_of_normal (fmt : BinaryFormat)
    (hfmt1 : (fmt.precision : ℤ) + 1 ≤ -2 * fmt.minNormalExponent)
    (hp3 : 3 ≤ fmt.precision) (hfmt2 : fmt.maxNormalExponent + 2 * fmt.minNormalExponent + 1 ≤ 0)
    {a : ℂ} (har_fp : IsFiniteBinaryFloat fmt a.re) (hai_fp : IsFiniteBinaryFloat fmt a.im)
    (har_sf : smallestNormal fmt ≤ |a.re|) (hai_sf : smallestNormal fmt ≤ |a.im|)
    (h3ciii : classifyBranch fmt (ExtComplex.ofComplex a) = .case3ciii) :
    let w : ExtComplex :=
      ⟨extDiv fmt (.finite 1)
          (extMul fmt (.finite (smallestNormal fmt)) (extUr fmt (.finite a.re) (.finite a.im))),
       (extDiv fmt (.finite 1)
          (extMul fmt (.finite (smallestNormal fmt))
            (extUi fmt (.finite a.re) (.finite a.im)))).extNeg⟩
    (w.isFinite = true ∧
      ∃ θ_r θ_i : ℝ,
        |θ_r| ≤ gammaConst 4 (unitRoundoff fmt.precision) ∧
        |θ_i| ≤ gammaConst 4 (unitRoundoff fmt.precision) ∧
        w.re.toReal = (invSmallestNormal fmt / recipUr a.re a.im) * (1 + θ_r) ∧
        w.im.toReal = -(invSmallestNormal fmt / recipUi a.re a.im) * (1 + θ_i)) ∧
    (∀ (x : ℂ) (n : ℕ),
      extRealComplexMul fmt (.finite (smallestNormal fmt)) (ExtComplex.ofComplex x) =
          ExtComplex.ofComplex (((smallestNormal fmt : ℝ) : ℂ) * x) →
      (w.re.toReal * (smallestNormal fmt * x.re) = 0 ∨
        (smallestNormal fmt ≤ |w.re.toReal * (smallestNormal fmt * x.re)| ∧
          |w.re.toReal * (smallestNormal fmt * x.re)| < overflowThreshold fmt)) →
      (w.im.toReal * (smallestNormal fmt * x.im) = 0 ∨
        (smallestNormal fmt ≤ |w.im.toReal * (smallestNormal fmt * x.im)| ∧
          |w.im.toReal * (smallestNormal fmt * x.im)| < overflowThreshold fmt)) →
      (w.re.toReal * (smallestNormal fmt * x.im) = 0 ∨
        (smallestNormal fmt ≤ |w.re.toReal * (smallestNormal fmt * x.im)| ∧
          |w.re.toReal * (smallestNormal fmt * x.im)| < overflowThreshold fmt)) →
      (w.im.toReal * (smallestNormal fmt * x.re) = 0 ∨
        (smallestNormal fmt ≤ |w.im.toReal * (smallestNormal fmt * x.re)| ∧
          |w.im.toReal * (smallestNormal fmt * x.re)| < overflowThreshold fmt)) →
      ((extMul fmt w.re (.finite (smallestNormal fmt * x.re))).toReal -
          (extMul fmt w.im (.finite (smallestNormal fmt * x.im))).toReal = 0 ∨
        (smallestNormal fmt ≤
            |(extMul fmt w.re (.finite (smallestNormal fmt * x.re))).toReal -
              (extMul fmt w.im (.finite (smallestNormal fmt * x.im))).toReal| ∧
          |(extMul fmt w.re (.finite (smallestNormal fmt * x.re))).toReal -
            (extMul fmt w.im (.finite (smallestNormal fmt * x.im))).toReal| <
            overflowThreshold fmt)) →
      ((extMul fmt w.re (.finite (smallestNormal fmt * x.im))).toReal +
          (extMul fmt w.im (.finite (smallestNormal fmt * x.re))).toReal = 0 ∨
        (smallestNormal fmt ≤
            |(extMul fmt w.re (.finite (smallestNormal fmt * x.im))).toReal +
              (extMul fmt w.im (.finite (smallestNormal fmt * x.re))).toReal| ∧
          |(extMul fmt w.re (.finite (smallestNormal fmt * x.im))).toReal +
            (extMul fmt w.im (.finite (smallestNormal fmt * x.re))).toReal| <
            overflowThreshold fmt)) →
      extRecipScaleOpCount fmt (ExtComplex.ofComplex a) n = 8 * n ∧
        ‖a⁻¹ * x -
            (extRecipApply fmt (ExtComplex.ofComplex a) (ExtComplex.ofComplex x)).toComplex‖ ≤
          Real.sqrt 2 * gammaConst 6 (unitRoundoff fmt.precision) * ‖a⁻¹ * x‖) := by
  intro w
  have hFrac : 1 ≤ fmt.fracBits := by have := BinaryFormat.precision_def fmt; omega
  obtain ⟨⟨ur, ui, hur_eq, hui_eq, _, _, _, _, hmr_eq, hmi_eq, hmr_safe, hmi_safe⟩, _⟩ :=
    recipScalar_case3ciii_finite_nonzero fmt hFrac hfmt1 hfmt2 har_fp hai_fp har_sf hai_sf h3ciii
  simp only [ExtComplex.ofComplex_re, ExtComplex.ofComplex_im] at hur_eq hui_eq hmr_eq hmi_eq
  rw [hur_eq] at hmr_eq; rw [hui_eq] at hmi_eq
  obtain ⟨wr, hwr_eq, θ_r, hθr, hwr_val⟩ :=
    (extDiv_scaled_normal_extUr_pert fmt (by omega) hp3 har_sf hai_sf hur_eq).2 hmr_eq hmr_safe
  obtain ⟨wi_pos, hwi_eq, θ_i, hθi, hwi_val⟩ :=
    (extDiv_scaled_normal_extUi_pert fmt (by omega) hp3 har_sf hai_sf hui_eq).2 hmi_eq hmi_safe
  have hw_re : w.re = .finite wr := hwr_eq
  have hw_im : w.im = .finite (-wi_pos) := by
    change (extDiv fmt (.finite 1) _).extNeg = _; rw [hwi_eq, ExtFloat.extNeg_finite]
  refine ⟨⟨by rw [ExtComplex.isFinite_def, hw_re, hw_im, ExtFloat.isFinite_finite,
      ExtFloat.isFinite_finite, Bool.and_self], θ_r, θ_i, hθr, hθi,
    by rw [hw_re, ExtFloat.toReal_finite, hwr_val],
    by rw [hw_im, ExtFloat.toReal_finite, hwi_val]; ring⟩,
    fun x n hscale hm₁ hm₂ hm₃ hm₄ hsub_re hadd_im ↦ ?_⟩
  set z : ℂ := ((smallestNormal fmt : ℝ) : ℂ) * x
  simp only [hw_re, hw_im, ExtFloat.toReal_finite] at hm₁ hm₂ hm₃ hm₄ hsub_re hadd_im
  rw [← show z.re = smallestNormal fmt * x.re by simp [z]] at hm₁ hm₄ hsub_re hadd_im
  rw [← show z.im = smallestNormal fmt * x.im by simp [z]] at hm₂ hm₃ hsub_re hadd_im
  have hwz_exact : (⟨invSmallestNormal fmt / recipUr a.re a.im,
      -(invSmallestNormal fmt / recipUi a.re a.im)⟩ : ℂ) * z = a⁻¹ * x := by
    rw [show z = (((invSmallestNormal fmt)⁻¹ : ℝ) : ℂ) * x by
      rw [invSmallestNormal_eq_inv_smallestNormal, inv_inv]]
    exact scaled_recip_case3_eq_inv_mul
      (abs_pos.mp (lt_of_lt_of_le (smallestNormal_pos fmt) har_sf))
      (abs_pos.mp (lt_of_lt_of_le (smallestNormal_pos fmt) hai_sf))
      (invSmallestNormal_pos fmt).ne' x
  exact ⟨extRecipScaleOpCount_case3ciii h3ciii n, by
    rw [extRecipApply_of_case3ciii h3ciii, ExtComplex.ofComplex_re, ExtComplex.ofComplex_im]
    change ‖a⁻¹ * x - (extComplexMul fmt w (extRealComplexMul fmt (.finite (smallestNormal fmt))
      (ExtComplex.ofComplex x))).toComplex‖ ≤ _
    rw [hscale, show w = ⟨.finite wr, .finite (-wi_pos)⟩ from ExtComplex.ext hw_re hw_im,
      ← hwz_exact]
    exact extComplexMul_pert_normwise_le fmt hp3 z hwr_val hwi_val hθr hθi
      hm₁ hm₂ hm₃ hm₄ hsub_re hadd_im⟩

/-- Concrete `binary32Format` witness for `case3ciii_ieee_recip_and_normwise_error_le_of_normal`
at `a = ⟨2 ^ 126, 2 ^ 126⟩`, `x = 2 ^ 126`. -/
theorem case3ciii_ieee_witness (n : ℕ) :
    let a : ℂ := ⟨(2 : ℝ) ^ (126 : ℤ), (2 : ℝ) ^ (126 : ℤ)⟩
    let x : ℂ := ((2 : ℝ) ^ (126 : ℤ) : ℝ)
    let w : ExtComplex :=
      ⟨extDiv binary32Format (.finite 1)
          (extMul binary32Format (.finite (smallestNormal binary32Format))
            (extUr binary32Format (.finite a.re) (.finite a.im))),
       (extDiv binary32Format (.finite 1)
          (extMul binary32Format (.finite (smallestNormal binary32Format))
            (extUi binary32Format (.finite a.re) (.finite a.im)))).extNeg⟩
    classifyBranch binary32Format (ExtComplex.ofComplex a) = .case3ciii ∧
      w.isFinite = true ∧ w.re = .finite (1 / 2) ∧ w.im = .finite (-(1 / 2)) ∧
      extRecipScaleOpCount binary32Format (ExtComplex.ofComplex a) n = 8 * n ∧
      ‖a⁻¹ * x -
          (extRecipApply binary32Format (ExtComplex.ofComplex a)
            (ExtComplex.ofComplex x)).toComplex‖ ≤
        Real.sqrt 2 * gammaConst 6 (unitRoundoff binary32Format.precision) * ‖a⁻¹ * x‖ := by
  intro a x w
  have ha_fp := isFiniteBinaryFloat_binary32_zpow 126 (by omega) (by omega)
  have ha_sf : smallestNormal binary32Format ≤ |(2 : ℝ) ^ (126 : ℤ)| := by
    rw [smallestNormal_binary32]; norm_num
  have hur_eq :
      extUr binary32Format (.finite a.re) (.finite a.im) = .finite ((2 : ℝ) ^ (127 : ℤ)) := by
    dsimp only [a]
    rw [extUr_def, extDiv_binary32_zpow 126 126 0, zpow_zero, extMul_finite_finite, mul_one,
      rnFormat_binary32_zpow 126 (by omega) (by omega), extAdd_finite_finite,
      show (2 : ℝ) ^ (126 : ℤ) + (2 : ℝ) ^ (126 : ℤ) = (2 : ℝ) ^ (127 : ℤ) by norm_num,
      rnFormat_binary32_zpow 127 (by omega) (by omega)]
  have hui_eq :
      extUi binary32Format (.finite a.re) (.finite a.im) = .finite ((2 : ℝ) ^ (127 : ℤ)) :=
    (extUi_eq_extUr_swap binary32Format (.finite a.re) (.finite a.im)).trans hur_eq
  have h127_pos : (0 : ℝ) < (2 : ℝ) ^ (127 : ℤ) := by positivity
  have hbr : classifyBranch binary32Format (ExtComplex.ofComplex a) = .case3ciii := by
    refine classifyBranch_eq_case3ciii binary32Format (by simp [a]) (by simp [a])
      (fun ⟨h1, _⟩ ↦ ?_) ?_ (by simp [a]) (by simp [hur_eq, hui_eq])
    · rw [ExtComplex.ofComplex_re, ExtComplex.ofComplex_im, hur_eq, extInSafeRange_finite,
        inSafeRange_iff, abs_of_pos h127_pos, invSmallestNormal_binary32] at h1
      linarith [zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega : (126 : ℤ) < 127),
        h1.2]
    · simp only [ExtComplex.ofComplex_re, ExtComplex.ofComplex_im, hur_eq, hui_eq,
        ExtFloat.isFinite_finite, ExtFloat.toReal_finite, abs_of_pos h127_pos,
        smallestNormal_binary32]
      rintro (⟨_, h⟩ | ⟨_, h⟩) <;>
        exact absurd (two_zpow_le (-126) 127 (by omega)) (not_le.mpr h)
  have hdiv2 : extDiv binary32Format (.finite 1)
      (extMul binary32Format (.finite (smallestNormal binary32Format))
        (.finite ((2 : ℝ) ^ (127 : ℤ)))) = .finite (1 / 2) := by
    rw [smallestNormal_binary32, extMul_binary32_zpow (-126) 127 1,
      show (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) by norm_num, extDiv_binary32_zpow 0 1 (-1)]
    norm_num
  have hwr_raw : extDiv binary32Format (.finite 1)
      (extMul binary32Format (.finite (smallestNormal binary32Format))
        (extUr binary32Format (.finite a.re) (.finite a.im))) = .finite (1 / 2) := by
    rw [hur_eq, hdiv2]
  have hwi_raw : (extDiv binary32Format (.finite 1)
      (extMul binary32Format (.finite (smallestNormal binary32Format))
        (extUi binary32Format (.finite a.re) (.finite a.im)))).extNeg =
      .finite (-(1 / 2)) := by
    rw [hui_eq, hdiv2, ExtFloat.extNeg_finite]
  have hx_sc := extRealComplexMul_smallestNormal_exact_of_ge_one binary32Format
    (by simp [binary32Format_def]) (x := x) (Complex.ofReal_re _ ▸ ha_fp)
    (Complex.ofReal_im _ ▸ isFiniteBinaryFloat_zero binary32Format)
    (Or.inr (by rw [Complex.ofReal_re]; norm_num)) (Or.inl (Complex.ofReal_im _))
  have hsf_xre : smallestNormal binary32Format * x.re = 1 := by
    rw [Complex.ofReal_re, smallestNormal_binary32]; norm_num
  have hsf_xim : smallestNormal binary32Format * x.im = 0 := by
    rw [Complex.ofReal_im, mul_zero]
  have hmain := case3ciii_ieee_recip_and_normwise_error_le_of_normal binary32Format
    (by rw [binary32Format_precision, binary32Format_minNormalExponent]; norm_num)
    (by rw [binary32Format_precision]; norm_num)
    (by rw [binary32Format_maxNormalExponent, binary32Format_minNormalExponent]; norm_num)
    (by simpa [a] using ha_fp) (by simpa [a] using ha_fp) (by simpa [a] using ha_sf)
    (by simpa [a] using ha_sf) hbr
  have hhalf_rn : rnFormat binary32Format (1 / 2) = .finite (1 / 2) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num]
    exact rnFormat_binary32_zpow (-1) (by omega) (by omega)
  have hmul0 : ∀ t : ℝ, extMul binary32Format (.finite t) (.finite 0) = .finite 0 := fun t ↦ by
    rw [extMul_finite_finite, mul_zero, rnFormat_zero]
  have hhalf_bnd : smallestNormal binary32Format ≤ |(1 / 2 : ℝ)| ∧
      |(1 / 2 : ℝ)| < overflowThreshold binary32Format := by
    rw [smallestNormal_binary32, overflowThreshold_binary32]; norm_num
  exact ⟨hbr, hmain.1.1, hwr_raw, hwi_raw, hmain.2 x n hx_sc
    (Or.inr (by dsimp only; rwa [hwr_raw, ExtFloat.toReal_finite, hsf_xre, mul_one]))
    (Or.inl (by rw [hsf_xim, mul_zero])) (Or.inl (by rw [hsf_xim, mul_zero]))
    (Or.inr (by dsimp only; rw [hwi_raw, ExtFloat.toReal_finite, hsf_xre, mul_one]
                simpa [abs_neg] using hhalf_bnd))
    (Or.inr (by dsimp only; rw [hwr_raw, hwi_raw, hsf_xre, hsf_xim, hmul0, extMul_finite_finite,
        mul_one, hhalf_rn, ExtFloat.toReal_finite, ExtFloat.toReal_finite, sub_zero]
                exact hhalf_bnd))
    (Or.inr (by dsimp only; rw [hwr_raw, hwi_raw, hsf_xre, hsf_xim, hmul0, extMul_finite_finite,
        mul_one, rnFormat_neg, hhalf_rn, ExtFloat.extNeg_finite, ExtFloat.toReal_finite,
        ExtFloat.toReal_finite, zero_add]; simpa [abs_neg] using hhalf_bnd))⟩

end Papers.arxiv_2311_05736
