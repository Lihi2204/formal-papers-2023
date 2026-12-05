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
# Case 3(b), Case 3(c)(ii), Case 3(a) Non-Flush Invariants, and `binary32Format` Witnesses

Section 2 non-flush/non-overflow invariants and Section 1–3 `binary32Format` counterexamples and
non-vacuity witnesses from Weslley da Silva Pereira, *"An algorithm for scaling vectors by the
reciprocal of a complex number"* (`arXiv:2311.05736`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- Case 3(b) invariants: `classifyBranch_case3b_subnormal_inputs` and
  `recipScalar_case3b_nonflush_and_safe`.
- Case 3(c)(ii) and Case 3(a) invariants: `recipScalar_case3cii_nonflush_normal` and
  `extRecipApply_case3a_finite_and_noNaN`.
- `binary32Format` counterexamples and non-vacuity witnesses:
  `unscaled_flush_to_zero_counterexample_binary32`, `small_a_clarfg_overflow_vs_case3b`,
  `binary32_subnormal_case3cii_overflow_counterexample`, `case1_ieee_safe_witness`, and
  `case2_ieee_safe_witness`.

## Source correspondence

- `main.tex` (Section 1, Section 2 lines 114–140, and Section 3,
  `arXiv:2311.05736`).

## Formalization notes

- `binary32_subnormal_case3cii_overflow_counterexample` and
  `recipScalar_case3cii_nonflush_normal` witness and repair Note 3 (Section 2, lines 131–132) in
  `Papers/arxiv-2311.05736/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2311_05736

open FloatingPoint

section Helpers

private lemma two_le_expBits_of_minNormal_le_neg_one {fmt : BinaryFormat}
    (h : fmt.minNormalExponent ≤ -1) : 2 ≤ fmt.expBits := by
  by_contra hlt; push Not at hlt
  have hpow : fmt.expBits - 1 = 0 := by omega
  have hmin : fmt.minNormalExponent = 1 := by
    rw [BinaryFormat.minNormalExponent_def, hpow]; norm_num
  omega

private lemma rnFormat_ne_nan (fmt : BinaryFormat) (x : ℝ) : rnFormat fmt x ≠ .nan := by
  rw [rnFormat_def]; split_ifs <;> simp

private lemma rnFormat_nonneg_of_nonneg (fmt : BinaryFormat) {x y : ℝ} (hx : 0 ≤ x)
    (h : rnFormat fmt x = .finite y) : 0 ≤ y := by
  rw [rnFormat_def] at h
  by_cases hov : overflowThreshold fmt ≤ |x|
  · rw [ite_eq_left hov] at h; cases h
  · rw [ite_eq_right hov] at h
    by_cases hsub : |x| < smallestNormal fmt
    · rw [ite_eq_left hsub] at h; injection h with hy; subst hy
      have hre : (0 : ℤ) ≤ roundEven (x / smallestSubnormal fmt) := by
        simpa [roundEven_zero] using roundEven_mono (div_nonneg hx (smallestSubnormal_pos fmt).le)
      exact mul_nonneg (by exact_mod_cast hre) (smallestSubnormal_pos fmt).le
    · rw [ite_eq_right hsub] at h; injection h with hy; subst hy
      simpa [rnBinade_zero] using rnBinade_mono fmt.one_le_precision hx

private lemma rnFormat_mul_same_sign (fmt : BinaryFormat) {x y : ℝ}
    (h : rnFormat fmt x = .finite y) : 0 ≤ x * y := by
  rcases le_total 0 x with hx | hx
  · exact mul_nonneg hx (rnFormat_nonneg_of_nonneg fmt hx h)
  · have hneg : rnFormat fmt (-x) = .finite (-y) := by
      rw [rnFormat_neg, h, ExtFloat.extNeg_finite]
    have hy : y ≤ 0 := by linarith [rnFormat_nonneg_of_nonneg fmt (neg_nonneg.mpr hx) hneg]
    exact mul_nonneg_of_nonpos_of_nonpos hx hy

private lemma rnFormat_lt_ov (fmt : BinaryFormat) {x : ℝ} (h : |x| < overflowThreshold fmt) :
    ∃ y : ℝ, rnFormat fmt x = .finite y := by
  rw [rnFormat_def, ite_eq_right (not_le.mpr h)]
  split_ifs <;> exact ⟨_, rfl⟩

private lemma rnFormat_normal_abs_eq (fmt : BinaryFormat) {x y : ℝ}
    (hlo : smallestNormal fmt ≤ |x|) (hy : rnFormat fmt x = .finite y) :
    |y| = rnBinade fmt.precision |x| := by
  have hov : |x| < overflowThreshold fmt := by_contra fun hge ↦ by
    rw [rnFormat_eq_inf_of_overflowThreshold_le fmt (not_lt.mp hge)] at hy; cases hy
  have hya : rnFormat fmt |x| = .finite |y| := by rw [rnFormat_abs, hy, ExtFloat.extAbs_finite]
  rw [rnFormat_eq_finite_rnBinade fmt (by simpa using hlo) (by simpa using hov)] at hya
  exact (ExtFloat.finite.inj hya).symm

private lemma rnBinade_self {fmt : BinaryFormat} {B : ℝ} (hB_fp : IsFiniteBinaryFloat fmt B) :
    rnBinade fmt.precision B = B :=
  rnBinade_eq_self_of_isBinaryFloat fmt.one_le_precision
    (isBinaryFloat_of_isFiniteBinaryFloat hB_fp)

private lemma abs_rnBinade_eq_rnBinade_abs (fmt : BinaryFormat) (x : ℝ) :
    |rnBinade fmt.precision x| = rnBinade fmt.precision |x| := by
  have hp1 := fmt.one_le_precision
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0, abs_of_nonneg (by simpa [rnBinade_zero] using rnBinade_mono hp1 h0)]
  · have hle : rnBinade fmt.precision x ≤ 0 := by
      simpa [rnBinade_zero] using rnBinade_mono hp1 h0
    rw [abs_of_nonpos hle, ← rnBinade_neg, abs_of_nonpos h0]

private lemma rnFormat_abs_le (fmt : BinaryFormat) (hExp : 2 ≤ fmt.expBits) {B x y : ℝ}
    (hB_fp : IsFiniteBinaryFloat fmt B) (hB_sf : smallestNormal fmt ≤ B) (hx : |x| ≤ B)
    (hy : rnFormat fmt x = .finite y) : |y| ≤ B := by
  by_cases hsub : |x| < smallestNormal fmt
  · have hya : rnFormat fmt |x| = .finite |y| := by rw [rnFormat_abs, hy, ExtFloat.extAbs_finite]
    rw [rnFormat_eq_finite_subnormal fmt hExp (by simpa using hsub)] at hya
    have hm := roundEven_mono ((div_le_iff₀ (smallestSubnormal_pos fmt)).mpr
      (by push_cast; rw [pow_fracBits_mul_smallestSubnormal]; exact hsub.le) :
      |x| / smallestSubnormal fmt ≤ ((2 ^ fmt.fracBits : ℤ) : ℝ))
    rw [← ExtFloat.finite.inj hya]
    rw [roundEven_intCast] at hm
    exact le_trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hm)
      (smallestSubnormal_pos fmt).le).trans_eq (pow_fracBits_mul_smallestSubnormal fmt)) hB_sf
  · rw [rnFormat_normal_abs_eq fmt (not_lt.mp hsub) hy]
    exact (rnBinade_mono fmt.one_le_precision hx).trans_eq (rnBinade_self hB_fp)

private lemma rnFormat_abs_ge (fmt : BinaryFormat) {B x y : ℝ}
    (hB_fp : IsFiniteBinaryFloat fmt B) (hB_sf : smallestNormal fmt ≤ B) (hx : B ≤ |x|)
    (hy : rnFormat fmt x = .finite y) : B ≤ |y| :=
  rnFormat_normal_abs_eq fmt (hB_sf.trans hx) hy ▸
    (rnBinade_self hB_fp).symm.trans_le (rnBinade_mono fmt.one_le_precision hx)

private lemma two_zpow_mul_eq (a b c : ℤ) (h : a + b = c) :
    (2 : ℝ) ^ a * (2 : ℝ) ^ b = (2 : ℝ) ^ c := by rw [← zpow_add₀ (by norm_num), h]

private lemma two_zpow_div_eq (a b c : ℤ) (h : a - b = c) :
    (2 : ℝ) ^ a / (2 : ℝ) ^ b = (2 : ℝ) ^ c := by rw [← zpow_sub₀ (by norm_num), h]

private lemma two_zpow_le (a b : ℤ) (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h

private lemma two_mul_zpow_eq (a b : ℤ) (h : 1 + a = b) :
    (2 : ℝ) * (2 : ℝ) ^ a = (2 : ℝ) ^ b := by rw [← h, zpow_add₀ (by norm_num), zpow_one]

private lemma two_zpow_bnds (fmt : BinaryFormat) (k : ℤ) (hlo : fmt.minNormalExponent ≤ k)
    (hhi : k ≤ fmt.maxNormalExponent) :
    IsFiniteBinaryFloat fmt ((2 : ℝ) ^ k) ∧ smallestNormal fmt ≤ (2 : ℝ) ^ k ∧
      (2 : ℝ) ^ k < overflowThreshold fmt := by
  have hsf : smallestNormal fmt ≤ (2 : ℝ) ^ k := smallestNormal_def fmt ▸ two_zpow_le _ _ hlo
  have hmx :=
    (two_zpow_le k fmt.maxNormalExponent hhi).trans (zpow_maxNormal_le_largestFinite fmt)
  refine ⟨?_, hsf, hmx.trans_lt (largestFinite_lt_overflowThreshold fmt)⟩
  refine Or.inr (Or.inl ⟨k, (2 ^ fmt.fracBits : ℤ), hlo, hhi, by simp, ?_, ?_⟩)
  · simpa using Nat.pow_lt_pow_right (by norm_num : 1 < 2) (Nat.lt_succ_self fmt.fracBits)
  · push_cast; rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring

private lemma unitRoundoff_le_quarter {fmt : BinaryFormat} (hFrac : 1 ≤ fmt.fracBits) :
    unitRoundoff fmt.precision ≤ 1 / 4 := by
  have hp : 2 ≤ fmt.precision := by rw [BinaryFormat.precision_def]; omega
  rw [unitRoundoff_def]
  exact (two_zpow_le _ (-2) (by omega)).trans (by norm_num)

private lemma abs_le_abs_add_of_mul_nonneg {a b : ℝ} (h : 0 ≤ a * b) : |a| ≤ |a + b| :=
  sq_le_sq.mp (by nlinarith [sq_nonneg b])

private lemma scaled_add_sign (fmt : BinaryFormat) {x sx y sy q r : ℝ} (hx : x ≠ 0)
    (hsx : 0 ≤ x * sx) (hsy : 0 ≤ y * sy) (hq : rnFormat fmt (sy / x) = .finite q)
    (hm : rnFormat fmt (q * y) = .finite r) : 0 ≤ sx * r := by
  by_cases hsy0 : sy = 0
  · rw [hsy0, zero_div, rnFormat_zero] at hq; cases hq; rw [zero_mul, rnFormat_zero] at hm
    cases hm; simp
  by_cases hqy0 : q * y = 0; · rw [hqy0, rnFormat_zero] at hm; cases hm; simp
  refine nonneg_of_mul_nonneg_left ?_ (sq_pos_of_ne_zero (mul_ne_zero hsy0 hqy0))
  rw [show sx * r * (sy * (q * y)) ^ 2 = (x * sx) * (y * sy) * ((sy / x) * q) * ((q * y) * r)
    by field_simp [hx]]
  exact mul_nonneg (mul_nonneg (mul_nonneg hsx hsy) (rnFormat_mul_same_sign fmt hq))
    (rnFormat_mul_same_sign fmt hm)

private lemma extMul_one_right {fmt : BinaryFormat} (hExp : 2 ≤ fmt.expBits) {x : ℝ}
    (hx : IsFiniteBinaryFloat fmt x) : extMul fmt (.finite x) (.finite 1) = .finite x := by
  rw [extMul_finite_finite, mul_one, (rnFormat_eq_finite_self_iff fmt hExp x).mpr hx]

private lemma rnFormat_abs_le_of_mul (fmt : BinaryFormat) (hFrac : 1 ≤ fmt.fracBits)
    (hExp : 2 ≤ fmt.expBits) {B D x y : ℝ} (hB_lt : B < overflowThreshold fmt)
    (hBD : (5 / 4 : ℝ) * B ≤ D) (hsf : smallestNormal fmt ≤ D) (hx : |x| ≤ B)
    (hy : rnFormat fmt x = .finite y) : |y| ≤ D := by
  by_cases hsub : |x| < smallestNormal fmt
  · exact (rnFormat_abs_le fmt hExp (isFiniteBinaryFloat_smallestNormal hExp) le_rfl hsub.le
      hy).trans hsf
  obtain ⟨_, hy', hrnd⟩ := isFloatRound_rnFormat_normal fmt (not_lt.mp hsub) (hx.trans_lt hB_lt)
  rw [hy] at hy'; cases hy'; obtain ⟨δ, hδ, hval⟩ := (isFloatRound_iff _ _ _).mp hrnd
  rw [formatUnitRoundoff_def] at hδ
  have h1δ : |1 + δ| ≤ 5 / 4 := by
    linarith [abs_add_le 1 δ, unitRoundoff_le_quarter hFrac, abs_one (α := ℝ)]
  rw [hval, abs_mul]; linarith [mul_le_mul hx h1δ (abs_nonneg _) ((abs_nonneg _).trans hx)]

private lemma extComplexMul_bnd (fmt : BinaryFormat) (hFrac : 1 ≤ fmt.fracBits)
    (hExp : 2 ≤ fmt.expBits) {A B M : ℝ} (hAB : (5 / 2 : ℝ) * (A * B) ≤ M)
    (hsf : smallestNormal fmt ≤ M / 2) (hM : M < overflowThreshold fmt) {wr wi : ℝ}
    (hwr : |wr| ≤ A) (hwi : |wi| ≤ A) {z : ExtComplex} (hz_fin : z.isFinite = true)
    (hzr : |z.re.toReal| ≤ B) (hzi : |z.im.toReal| ≤ B) :
    ∃ qr qi : ℝ, extComplexMul fmt ⟨.finite wr, .finite wi⟩ z = ⟨.finite qr, .finite qi⟩ ∧
      |qr| ≤ (5 / 4 : ℝ) * M ∧ |qi| ≤ (5 / 4 : ℝ) * M := by
  rcases hzr_eq : z.re with zr | _ | _ <;> rcases hzi_eq : z.im with zi | _ | _ <;>
    try (simp [ExtComplex.isFinite_def, hzr_eq, hzi_eq] at hz_fin; done)
  simp only [hzr_eq, hzi_eq, ExtFloat.toReal_finite] at hzr hzi
  have hm : ∀ a b : ℝ, |a| ≤ A → |b| ≤ B →
      ∃ p, extMul fmt (.finite a) (.finite b) = .finite p ∧ |p| ≤ M / 2 := fun a b ha hb ↦ by
    have hab := abs_mul a b ▸ mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
    obtain ⟨p, hp⟩ :=
      rnFormat_lt_ov fmt (lt_of_le_of_lt hab (by linarith [smallestNormal_pos fmt]))
    exact ⟨p, extMul_finite_finite fmt a b ▸ hp,
      rnFormat_abs_le_of_mul fmt hFrac hExp (by linarith [smallestNormal_pos fmt]) (by linarith)
        hsf hab hp⟩
  obtain ⟨p1, hp1, _⟩ := hm wr zr hwr hzr; obtain ⟨p2, hp2, _⟩ := hm wi zi hwi hzi
  obtain ⟨p3, hp3, _⟩ := hm wr zi hwr hzi; obtain ⟨p4, hp4, _⟩ := hm wi zr hwi hzr
  have hre : |p1 - p2| ≤ M := (abs_sub p1 p2).trans (by linarith)
  have him : |p3 + p4| ≤ M := (abs_add_le p3 p4).trans (by linarith)
  obtain ⟨qr, hqr⟩ := rnFormat_lt_ov fmt (hre.trans_lt hM)
  obtain ⟨qi, hqi⟩ := rnFormat_lt_ov fmt (him.trans_lt hM)
  exact ⟨qr, qi, by simp [extComplexMul_def, hzr_eq, hzi_eq, hp1, hp2, hp3, hp4, hqr, hqi],
    rnFormat_abs_le_of_mul fmt hFrac hExp hM le_rfl (by linarith [smallestNormal_pos fmt])
      hre hqr,
    rnFormat_abs_le_of_mul fmt hFrac hExp hM le_rfl (by linarith [smallestNormal_pos fmt])
      him hqi⟩

private lemma extComplexMul_sfmin_q (fmt : BinaryFormat) (hFrac : 1 ≤ fmt.fracBits)
    (hExp : 2 ≤ fmt.expBits) (hsf_q : smallestNormal fmt ≤ largestFinite fmt / 4)
    {wr wi : ℝ} (hwr : |wr| ≤ invSmallestNormal fmt) (hwi : |wi| ≤ invSmallestNormal fmt)
    {z : ExtComplex} (hz_fin : z.isFinite = true)
    (hzr : |z.re.toReal| ≤ smallestNormal fmt * largestFinite fmt / 4)
    (hzi : |z.im.toReal| ≤ smallestNormal fmt * largestFinite fmt / 4) :
    (extComplexMul fmt ⟨.finite wr, .finite wi⟩ z).isFinite = true ∧
      (extComplexMul fmt ⟨.finite wr, .finite wi⟩ z).hasNaN = false ∧
      (extComplexMul fmt ⟨.finite wr, .finite wi⟩ z).hasInf = false := by
  obtain ⟨_, _, hcm, _, _⟩ := extComplexMul_bnd fmt hFrac hExp
    (M := (5 / 8 : ℝ) * largestFinite fmt)
    (by rw [mul_div_assoc', ← mul_assoc, mul_comm (invSmallestNormal fmt),
      smallestNormal_mul_invSmallestNormal, one_mul]; linarith)
    (by linarith [one_lt_largestFinite hExp])
    (lt_of_le_of_lt (by linarith [one_lt_largestFinite hExp])
      (largestFinite_lt_overflowThreshold fmt))
    hwr hwi hz_fin hzr hzi
  simp [hcm]

private lemma extDiv_one_sfmin (fmt : BinaryFormat) (hExp : 2 ≤ fmt.expBits) {u : ℝ}
    (hu_sf : smallestNormal fmt ≤ |u|) :
    ∃ d, extDiv fmt (.finite 1) (.finite u) = .finite d ∧ |d| ≤ invSmallestNormal fmt ∧
      IsFiniteBinaryFloat fmt d ∧ (inSafeRange fmt u → d ≠ 0 ∧ smallestNormal fmt ≤ |d|) := by
  have hu_ne : u ≠ 0 := abs_pos.mp (lt_of_lt_of_le (smallestNormal_pos fmt) hu_sf)
  have hdiv_inv : |1 / u| ≤ invSmallestNormal fmt := by
    rw [abs_div, abs_one, div_le_iff₀ (abs_pos.mpr hu_ne), mul_comm (invSmallestNormal fmt),
      ← smallestNormal_mul_invSmallestNormal]
    exact mul_le_mul_of_nonneg_right hu_sf (invSmallestNormal_pos fmt).le
  obtain ⟨d, hd⟩ :=
    rnFormat_lt_ov fmt (hdiv_inv.trans_lt (invSmallestNormal_lt_overflowThreshold fmt))
  have hd_sf : inSafeRange fmt u → smallestNormal fmt ≤ |d| := fun hs ↦
    rnFormat_abs_ge fmt (isFiniteBinaryFloat_smallestNormal hExp) le_rfl (by
      simpa [one_div] using
        ((inSafeRange_iff fmt u⁻¹).mp ((inSafeRange_inv_iff fmt u).mpr hs)).1) hd
  exact ⟨d, by rw [extDiv_finite_finite_of_ne_zero fmt 1 hu_ne, hd],
    rnFormat_abs_le fmt hExp (isFiniteBinaryFloat_invSmallestNormal hExp)
      (le_trans (smallestNormal_le_one hExp) (one_le_invSmallestNormal hExp)) hdiv_inv hd,
    isFiniteBinaryFloat_of_rnFormat_eq_finite hExp hd,
    fun hs ↦ ⟨abs_pos.mp (lt_of_lt_of_le (smallestNormal_pos fmt) (hd_sf hs)), hd_sf hs⟩⟩

private lemma smallestNormal_mul_largestFinite_lt_half_inv (fmt : BinaryFormat)
    (hfmt2 : fmt.maxNormalExponent + 2 * fmt.minNormalExponent + 2 ≤ 0) :
    smallestNormal fmt * largestFinite fmt < invSmallestNormal fmt / 2 := by
  refine (mul_lt_mul_of_pos_left ((largestFinite_lt_overflowThreshold fmt).trans
    (overflowThreshold_lt_zpow fmt)) (smallestNormal_pos fmt)).trans_le ?_
  rw [smallestNormal_def, invSmallestNormal_def, div_eq_mul_inv, ← zpow_neg_one,
    two_zpow_mul_eq fmt.minNormalExponent _ _ rfl,
    two_zpow_mul_eq (-fmt.minNormalExponent) _ _ rfl]
  exact two_zpow_le _ _ (by omega)

private lemma binary32_div_zpow (a b : ℤ) (h : -149 ≤ a - b ∧ a - b ≤ 127 := by omega) :
    extDiv binary32Format (.finite ((2 : ℝ) ^ a)) (.finite ((2 : ℝ) ^ b)) =
      .finite ((2 : ℝ) ^ (a - b)) := by
  rw [extDiv_finite_finite_of_ne_zero binary32Format _ (by positivity), ← zpow_sub₀ (by norm_num)]
  exact rnFormat_binary32_zpow (a - b) h.1 h.2

end Helpers

section Case3bNonFlush

private lemma extUr_small_bounds (fmt : BinaryFormat) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hsmall : (extUr fmt (.finite x) (.finite y)).isFinite = true ∧
      |(extUr fmt (.finite x) (.finite y)).toReal| < smallestNormal fmt) :
    |x| < smallestNormal fmt ∧ |y| < smallestNormal fmt := by
  have hx_lt : |x| < smallestNormal fmt := by_contra fun h ↦
    extUr_normal_not_small fmt (not_lt.mp h) y hsmall
  refine ⟨hx_lt, by_contra fun hge ↦ ?_⟩; push Not at hge
  rcases hu_eq : extUr fmt (.finite x) (.finite y) with u | _ | _
  · rw [hu_eq, ExtFloat.toReal_finite] at hsmall
    rw [extUr_def, extDiv_finite_finite_of_ne_zero fmt y hx] at hu_eq
    rcases hq : rnFormat fmt (y / x) with q | _ | _
    · rw [hq, extMul_finite_finite] at hu_eq; rcases hm : rnFormat fmt (y * q) with r | _ | _
      · by_cases hExp : 2 ≤ fmt.expBits
        · have hq1 := rnFormat_abs_ge fmt (isFiniteBinaryFloat_one hExp)
            (smallestNormal_le_one hExp)
            (by rw [abs_div, one_le_div (abs_pos.mpr hx)]; linarith) hq
          have hyq : smallestNormal fmt ≤ |y * q| := by
            rw [abs_mul]; linarith [mul_le_mul hge hq1 zero_le_one (abs_nonneg _)]
          have hxr := scaled_add_sign fmt hx (mul_self_nonneg x) (mul_self_nonneg y) hq
            (mul_comm y q ▸ hm)
          rw [hm, extAdd_finite_finite] at hu_eq
          linarith [rnFormat_abs_ge fmt (isFiniteBinaryFloat_smallestNormal hExp) le_rfl
            ((rnFormat_abs_ge fmt (isFiniteBinaryFloat_smallestNormal hExp) le_rfl hyq hm).trans
              (add_comm x r ▸ abs_le_abs_add_of_mul_nonneg (mul_comm x r ▸ hxr))) hu_eq, hsmall.2]
        · have hpow : fmt.expBits - 1 = 0 := by omega
          have hmax : fmt.maxNormalExponent = 0 := by
            rw [BinaryFormat.maxNormalExponent_def, hpow]; norm_num
          have hmin : fmt.minNormalExponent = 1 := by
            rw [fmt.minNormalExponent_eq_one_sub_maxNormalExponent, hmax]; norm_num
          have hsf2 : smallestNormal fmt = 2 := by rw [smallestNormal_def, hmin, zpow_one]
          have hov_lt : overflowThreshold fmt < 2 := by
            rw [overflowThreshold_def, hmax, zpow_zero, mul_one]
            have hp : (0 : ℝ) < (2 : ℝ) ^ (-(fmt.precision : ℤ)) := by positivity
            linarith
          have hq_ov : |y / x| < overflowThreshold fmt := by_contra fun hle ↦ by
            rw [rnFormat_eq_inf_of_overflowThreshold_le fmt (not_lt.mp hle)] at hq; cases hq
          have hq_sub : |y / x| < smallestNormal fmt := hsf2 ▸ hq_ov.trans hov_lt
          have hqa : rnFormat fmt |y / x| = .finite |q| := by
            rw [rnFormat_abs, hq, ExtFloat.extAbs_finite]
          rw [rnFormat_def, ite_eq_right (not_le.mpr (by simpa using hq_ov)),
            ite_eq_left (by simpa using hq_sub)] at hqa
          injection hqa with hq_abs
          have hq1 : 1 ≤ |q| := by
            rw [← hq_abs]
            by_cases hfrac : fmt.fracBits = 0
            · have hsub2 : smallestSubnormal fmt = 2 := by
                rw [smallestSubnormal_def, hmin, hfrac]; norm_num
              have hdiv_gt : 1 < |y / x| := by
                rw [abs_div, one_lt_div (abs_pos.mpr hx)]; linarith
              have hhalf : ((0 : ℤ) : ℝ) + 1 / 2 < |y / x| / smallestSubnormal fmt := by
                rw [hsub2, Int.cast_zero, zero_add]; linarith
              have hre1 : (1 : ℝ) ≤ (roundEven (|y / x| / smallestSubnormal fmt) : ℝ) := by
                exact_mod_cast add_one_le_roundEven_of_add_half_lt hhalf
              rw [hsub2] at hre1 ⊢; linarith
            · have hfrac1 : 1 ≤ fmt.fracBits := Nat.pos_of_ne_zero hfrac
              have hpow_mul : ((2 ^ (fmt.fracBits - 1) : ℤ) : ℝ) * smallestSubnormal fmt = 1 := by
                rw [smallestSubnormal_def, hmin]; push_cast
                have hf1 : ((fmt.fracBits - 1 : ℕ) : ℤ) = (fmt.fracBits : ℤ) - 1 := by omega
                rw [← zpow_natCast, hf1, two_zpow_mul_eq _ _ 0 (by ring), zpow_zero]
              have hdiv1 : 1 ≤ |y / x| := by
                rw [abs_div, one_le_div (abs_pos.mpr hx)]; linarith
              have hle_t : ((2 ^ (fmt.fracBits - 1) : ℤ) : ℝ) ≤
                  |y / x| / smallestSubnormal fmt := by
                rw [le_div_iff₀ (smallestSubnormal_pos fmt), hpow_mul]; exact hdiv1
              have hre := roundEven_mono hle_t
              rw [roundEven_intCast] at hre
              have hre' : ((2 ^ (fmt.fracBits - 1) : ℤ) : ℝ) ≤
                  (roundEven (|y / x| / smallestSubnormal fmt) : ℝ) := by exact_mod_cast hre
              calc (1 : ℝ) = ((2 ^ (fmt.fracBits - 1) : ℤ) : ℝ) * smallestSubnormal fmt :=
                    hpow_mul.symm
                _ ≤ (roundEven (|y / x| / smallestSubnormal fmt) : ℝ) * smallestSubnormal fmt :=
                    mul_le_mul_of_nonneg_right hre' (smallestSubnormal_pos fmt).le
          have hyq_ov : overflowThreshold fmt ≤ |y * q| := by
            rw [abs_mul]; nlinarith [hsf2, hge, hq1, hov_lt]
          rw [rnFormat_eq_inf_of_overflowThreshold_le fmt hyq_ov] at hm; cases hm
      · rw [hm, extAdd_finite_inf] at hu_eq; cases hu_eq
      · exact absurd hm (rnFormat_ne_nan fmt _)
    · simp [hq, hy, extMul_finite_inf, extAdd_finite_inf] at hu_eq
    · exact absurd hq (rnFormat_ne_nan fmt _)
  all_goals simp [hu_eq] at hsmall

/-- Branch `.case3b` arises exclusively from nonzero subnormal inputs. -/
theorem classifyBranch_case3b_subnormal_inputs (fmt : BinaryFormat) {ar ai : ℝ}
    (h3b : classifyBranch fmt (ExtComplex.ofComplex ⟨ar, ai⟩) = .case3b) :
    ar ≠ 0 ∧ ai ≠ 0 ∧ |ar| < smallestNormal fmt ∧ |ai| < smallestNormal fmt := by
  rw [classifyBranch_def] at h3b; simp only [ExtComplex.ofComplex_re, ExtComplex.ofComplex_im,
    ExtFloat.isFinite_finite, ExtFloat.toReal_finite, true_and] at h3b
  have hai : ai ≠ 0 := fun h0 ↦ by rw [h0] at h3b; split_ifs at h3b; simp_all
  have har : ar ≠ 0 := fun h0 ↦ by rw [h0] at h3b; split_ifs at h3b; simp_all
  rcases (by split_ifs at h3b; simp_all :
      ((extUr fmt (.finite ar) (.finite ai)).isFinite = true ∧
        |(extUr fmt (.finite ar) (.finite ai)).toReal| < smallestNormal fmt) ∨
      ((extUi fmt (.finite ar) (.finite ai)).isFinite = true ∧
        |(extUi fmt (.finite ar) (.finite ai)).toReal| < smallestNormal fmt)) with h | h
  · exact ⟨har, hai, extUr_small_bounds fmt har hai h⟩
  · rw [extUi_eq_extUr_swap] at h; exact ⟨har, hai, (extUr_small_bounds fmt hai har h).symm⟩

private lemma case3b_comp_bounds (fmt : BinaryFormat) (hFrac : 1 ≤ fmt.fracBits)
    (hfmt1 : (fmt.precision : ℤ) ≤ -fmt.minNormalExponent) {x y : ℝ}
    (hx_fp : IsFiniteBinaryFloat fmt x) (hx_ne : x ≠ 0) (hx_lt : |x| < smallestNormal fmt)
    (hy_lt : |y| < smallestNormal fmt) :
    ∃ u d : ℝ, extUr fmt (.finite x) (.finite y) = .finite u ∧ smallestSubnormal fmt ≤ |u| ∧
      |u| ≤ (2 : ℝ) ^ (fmt.minNormalExponent + (fmt.precision : ℤ)) ∧
      extDiv fmt (.finite (smallestNormal fmt)) (.finite u) = .finite d ∧ d ≠ 0 ∧
      (2 : ℝ) ^ (-(fmt.precision : ℤ)) ≤ |d| ∧ |d| ≤ (2 : ℝ) ^ ((fmt.precision : ℤ) - 1) ∧
      inSafeRange fmt d := by
  have hp2 : 2 ≤ fmt.precision := by rw [BinaryFormat.precision_def]; omega
  have hemin2 : fmt.minNormalExponent ≤ -2 := by omega
  have hExp : 2 ≤ fmt.expBits := two_le_expBits_of_minNormal_le_neg_one (by omega)
  have hfmt3 : -fmt.minNormalExponent ≤ fmt.maxNormalExponent := by
    rw [fmt.minNormalExponent_eq_one_sub_maxNormalExponent]; omega
  have hBp := two_zpow_bnds fmt ((fmt.precision : ℤ) - 1) (by omega) (by omega)
  have hB2 := two_zpow_bnds fmt (fmt.minNormalExponent + (fmt.precision : ℤ) - 1)
    (by omega) (by omega)
  have hB3 :=
    two_zpow_bnds fmt (fmt.minNormalExponent + (fmt.precision : ℤ)) (by omega) (by omega)
  have hBlo := two_zpow_bnds fmt (-(fmt.precision : ℤ)) (by omega) (by omega)
  have hp_frac : (fmt.fracBits : ℤ) = (fmt.precision : ℤ) - 1 := by
    rw [BinaryFormat.precision_def]; push_cast; ring
  have hdiv_lt : |y / x| < (2 : ℝ) ^ ((fmt.precision : ℤ) - 1) := by
    rw [abs_div, div_lt_iff₀ (abs_pos.mpr hx_ne)]
    refine hy_lt.trans_le ((pow_fracBits_mul_smallestSubnormal fmt).symm.trans_le ?_)
    rw [← zpow_natCast, hp_frac]
    exact mul_le_mul_of_nonneg_left
      (smallestSubnormal_le_abs_of_isFiniteBinaryFloat hx_fp hx_ne) (by positivity)
  obtain ⟨q, hq⟩ := rnFormat_lt_ov fmt (hdiv_lt.trans hBp.2.2)
  have hyq_le : |y * q| ≤ (2 : ℝ) ^ (fmt.minNormalExponent + (fmt.precision : ℤ) - 1) :=
    abs_mul y q ▸ (mul_le_mul hy_lt.le (rnFormat_abs_le fmt hExp hBp.1 hBp.2.1 hdiv_lt.le hq)
      (abs_nonneg _) (smallestNormal_pos fmt).le).trans_eq
      (by rw [smallestNormal_def]
          exact two_zpow_mul_eq fmt.minNormalExponent ((fmt.precision : ℤ) - 1) _ (by ring))
  obtain ⟨r, hr⟩ := rnFormat_lt_ov fmt (hyq_le.trans_lt hB2.2.2)
  have hsum_le : |x + r| ≤ (2 : ℝ) ^ (fmt.minNormalExponent + (fmt.precision : ℤ)) := by
    linarith [abs_add_le x r, hx_lt, hB2.2.1, rnFormat_abs_le fmt hExp hB2.1 hB2.2.1 hyq_le hr,
      two_mul_zpow_eq (fmt.minNormalExponent + (fmt.precision : ℤ) - 1)
        (fmt.minNormalExponent + (fmt.precision : ℤ)) (by ring)]
  obtain ⟨u, hu⟩ := rnFormat_lt_ov fmt (hsum_le.trans_lt hB3.2.2)
  have hur : extUr fmt (.finite x) (.finite y) = .finite u := by
    rw [extUr_def, extDiv_finite_finite_of_ne_zero fmt y hx_ne, hq, extMul_finite_finite, hr,
      extAdd_finite_finite, hu]
  have hu_lo := smallestSubnormal_le_abs_of_isFiniteBinaryFloat
    (isFiniteBinaryFloat_of_rnFormat_eq_finite hExp hu)
    (fun h0 ↦ extUr_ne_zero_of_isFiniteBinaryFloat fmt hx_fp hx_ne (.finite y) (h0 ▸ hur))
  have hu_hi := rnFormat_abs_le fmt hExp hB3.1 hB3.2.1 hsum_le hu
  have hu_ne : u ≠ 0 := abs_pos.mp (lt_of_lt_of_le (smallestSubnormal_pos fmt) hu_lo)
  have hdiv_lo : (2 : ℝ) ^ (-(fmt.precision : ℤ)) ≤ |smallestNormal fmt / u| := by
    rw [abs_div, abs_of_pos (smallestNormal_pos fmt), le_div_iff₀ (abs_pos.mpr hu_ne),
      smallestNormal_def]
    exact (mul_le_mul_of_nonneg_left hu_hi (by positivity)).trans_eq
      (two_zpow_mul_eq _ _ fmt.minNormalExponent (by ring))
  have hdiv_hi : |smallestNormal fmt / u| ≤ (2 : ℝ) ^ ((fmt.precision : ℤ) - 1) := by
    rw [abs_div, abs_of_pos (smallestNormal_pos fmt), div_le_iff₀ (abs_pos.mpr hu_ne),
      smallestNormal_def, ← hp_frac]
    exact (two_zpow_mul_eq (fmt.fracBits : ℤ) (fmt.minNormalExponent - (fmt.fracBits : ℤ))
      fmt.minNormalExponent (by ring)).symm.le.trans
      (mul_le_mul_of_nonneg_left (smallestSubnormal_def fmt ▸ hu_lo) (by positivity))
  obtain ⟨d, hd⟩ := rnFormat_lt_ov fmt (hdiv_hi.trans_lt hBp.2.2)
  have hd_lo := rnFormat_abs_ge fmt hBlo.1 hBlo.2.1 hdiv_lo hd
  have hd_hi := rnFormat_abs_le fmt hExp hBp.1 hBp.2.1 hdiv_hi hd
  exact ⟨u, d, hur, hu_lo, hu_hi,
    by rw [extDiv_finite_finite_of_ne_zero fmt (smallestNormal fmt) hu_ne, hd],
    abs_pos.mp (lt_of_lt_of_le (by positivity) hd_lo), hd_lo, hd_hi, (inSafeRange_iff fmt d).mpr
      ⟨le_trans hBlo.2.1 hd_lo,
        hd_hi.trans (invSmallestNormal_def fmt ▸ two_zpow_le _ _ (by omega))⟩⟩

/-- Case 3(b) non-flush bounds, safe-range membership of the scaled reciprocal scalar `w`, and
finiteness/NaN-freedom of `extComplexMul fmt w z` and `extRecipApply fmt a z`. -/
theorem recipScalar_case3b_nonflush_and_safe (fmt : BinaryFormat) (hFrac : 1 ≤ fmt.fracBits)
    (hfmt1 : (fmt.precision : ℤ) ≤ -fmt.minNormalExponent) {ar ai : ℝ}
    (har_fp : IsFiniteBinaryFloat fmt ar) (hai_fp : IsFiniteBinaryFloat fmt ai)
    (h3b : classifyBranch fmt (ExtComplex.ofComplex ⟨ar, ai⟩) = .case3b) :
    let a : ExtComplex := ExtComplex.ofComplex ⟨ar, ai⟩
    let w : ExtComplex := ⟨extDiv fmt (.finite (smallestNormal fmt)) (extUr fmt a.re a.im),
      (extDiv fmt (.finite (smallestNormal fmt)) (extUi fmt a.re a.im)).extNeg⟩
    (∃ ur ui : ℝ, extUr fmt a.re a.im = .finite ur ∧ extUi fmt a.re a.im = .finite ui ∧
        smallestSubnormal fmt ≤ |ur| ∧
        |ur| ≤ (2 : ℝ) ^ (fmt.minNormalExponent + (fmt.precision : ℤ)) ∧
        smallestSubnormal fmt ≤ |ui| ∧
        |ui| ≤ (2 : ℝ) ^ (fmt.minNormalExponent + (fmt.precision : ℤ))) ∧
      (w.isFinite = true ∧ w.hasNaN = false ∧ w.hasInf = false ∧ w.re.toReal ≠ 0 ∧
        w.im.toReal ≠ 0 ∧ (2 : ℝ) ^ (-(fmt.precision : ℤ)) ≤ |w.re.toReal| ∧
        |w.re.toReal| ≤ (2 : ℝ) ^ ((fmt.precision : ℤ) - 1) ∧
        (2 : ℝ) ^ (-(fmt.precision : ℤ)) ≤ |w.im.toReal| ∧
        |w.im.toReal| ≤ (2 : ℝ) ^ ((fmt.precision : ℤ) - 1) ∧ inSafeRange fmt w.re.toReal ∧
        inSafeRange fmt w.im.toReal) ∧
      (∀ z : ExtComplex, z.isFinite = true →
        |z.re.toReal| ≤ smallestNormal fmt * largestFinite fmt / 4 →
        |z.im.toReal| ≤ smallestNormal fmt * largestFinite fmt / 4 →
        (extComplexMul fmt w z).isFinite = true ∧
        (extComplexMul fmt w z).hasNaN = false ∧ (extComplexMul fmt w z).hasInf = false) ∧
      (∀ z : ExtComplex, z.isFinite = true →
        |z.re.toReal| ≤ smallestSubnormal fmt * largestFinite fmt / 8 →
        |z.im.toReal| ≤ smallestSubnormal fmt * largestFinite fmt / 8 →
        (extRecipApply fmt a z).isFinite = true ∧
        (extRecipApply fmt a z).hasNaN = false ∧ (extRecipApply fmt a z).hasInf = false) := by
  intro a w
  have hp2 : 2 ≤ fmt.precision := by rw [BinaryFormat.precision_def]; omega
  have hExp : 2 ≤ fmt.expBits := two_le_expBits_of_minNormal_le_neg_one (by omega)
  have hfmt3 : -fmt.minNormalExponent ≤ fmt.maxNormalExponent := by
    rw [fmt.minNormalExponent_eq_one_sub_maxNormalExponent]; omega
  obtain ⟨har_ne, hai_ne, har_lt, hai_lt⟩ :=
    classifyBranch_case3b_subnormal_inputs fmt h3b
  obtain ⟨ur, wr, hur_eq, hur_lo, hur_hi, hwr_eq, hwr_ne, hwr_lo, hwr_hi, hwr_safe⟩ :=
    case3b_comp_bounds fmt hFrac hfmt1 har_fp har_ne har_lt hai_lt
  obtain ⟨ui, wi, hui_eq', hui_lo, hui_hi, hwi_eq, hwi_ne, hwi_lo, hwi_hi, hwi_safe⟩ :=
    case3b_comp_bounds fmt hFrac hfmt1 hai_fp hai_ne hai_lt har_lt
  have hui_eq : extUi fmt (.finite ar) (.finite ai) = .finite ui :=
    (extUi_eq_extUr_swap fmt (.finite ar) (.finite ai)).trans hui_eq'
  have hw_eq : w = ⟨.finite wr, .finite (-wi)⟩ := by
    dsimp [w]; rw [ExtComplex.ofComplex_re, ExtComplex.ofComplex_im, hur_eq, hui_eq, hwr_eq,
      hwi_eq, ExtFloat.extNeg_finite]
  have h4 : 4 ≤ largestFinite fmt := le_trans (by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ (2 : ℤ))
    ((two_zpow_le 2 fmt.maxNormalExponent (by omega)).trans (zpow_maxNormal_le_largestFinite fmt))
  refine ⟨⟨ur, ui, by simpa [a] using hur_eq, by simpa [a] using hui_eq,
      hur_lo, hur_hi, hui_lo, hui_hi⟩, ?_, ?_, ?_⟩
  · simp only [ExtComplex.isFinite_def, ExtComplex.hasNaN_def, ExtComplex.hasInf_def, hw_eq,
      ExtFloat.isFinite_finite, ExtFloat.isNaN_finite, ExtFloat.isInf_finite,
      ExtFloat.toReal_finite, Bool.and_self, Bool.or_self, abs_neg, inSafeRange_neg]
    exact ⟨trivial, trivial, trivial, hwr_ne, neg_ne_zero.mpr hwi_ne,
      hwr_lo, hwr_hi, hwi_lo, hwi_hi, hwr_safe, hwi_safe⟩
  · intro z hz hzr hzi; rw [hw_eq]
    exact extComplexMul_sfmin_q fmt hFrac hExp (by linarith [smallestNormal_le_one hExp])
      ((inSafeRange_iff fmt wr).mp hwr_safe).2
      (abs_neg wi ▸ ((inSafeRange_iff fmt wi).mp hwi_safe).2) hz hzr hzi
  · intro z hz hzr hzi
    have hp_frac : ((fmt.precision : ℤ) - 1) = (fmt.fracBits : ℤ) := by
      rw [BinaryFormat.precision_def]; push_cast; ring
    obtain ⟨qr, qi, hcm, hqr, hqi⟩ := extComplexMul_bnd fmt hFrac hExp
      (A := (2 : ℝ) ^ ((fmt.precision : ℤ) - 1))
      (B := smallestSubnormal fmt * largestFinite fmt / 8)
      (M := (1 / 2 : ℝ) * (smallestNormal fmt * largestFinite fmt))
      (wi := -wi) (by
        rw [mul_div_assoc', ← mul_assoc, hp_frac, zpow_natCast,
          pow_fracBits_mul_smallestSubnormal]
        nlinarith [smallestNormal_pos fmt])
      (by nlinarith [smallestNormal_pos fmt])
      (lt_of_le_of_lt (by nlinarith [smallestNormal_pos fmt, smallestNormal_le_one hExp])
        (largestFinite_lt_overflowThreshold fmt))
      hwr_hi (abs_neg wi ▸ hwi_hi) hz hzr hzi
    have hinv_fin : ∀ q : ℝ, |q| ≤ (5 / 8 : ℝ) * (smallestNormal fmt * largestFinite fmt) →
        ∃ y, extMul fmt (.finite (invSmallestNormal fmt)) (.finite q) = .finite y := fun q hq ↦ by
      have h1 : |invSmallestNormal fmt * q| ≤ (5 / 8 : ℝ) * largestFinite fmt := by
        rw [abs_mul, abs_of_pos (invSmallestNormal_pos fmt)]
        nlinarith [invSmallestNormal_pos fmt, smallestNormal_mul_invSmallestNormal fmt]
      obtain ⟨y, hy⟩ := rnFormat_lt_ov fmt (h1.trans_lt
        (by linarith [one_lt_largestFinite hExp, largestFinite_lt_overflowThreshold fmt]))
      exact ⟨y, extMul_finite_finite fmt _ _ ▸ hy⟩
    obtain ⟨yr, hyr⟩ := hinv_fin qr (by linarith); obtain ⟨yi, hyi⟩ := hinv_fin qi (by linarith)
    have hdiv_sf : extDiv fmt (.finite 1) (.finite (smallestNormal fmt)) =
        .finite (invSmallestNormal fmt) := by
      rw [extDiv_finite_finite_of_ne_zero fmt 1 (smallestNormal_pos fmt).ne', one_div,
        ← eq_inv_of_mul_eq_one_right (smallestNormal_mul_invSmallestNormal fmt),
        (rnFormat_eq_finite_self_iff fmt hExp _).mpr (isFiniteBinaryFloat_invSmallestNormal hExp)]
    rw [extRecipApply_of_case3b h3b, hdiv_sf, ExtComplex.ofComplex_re, ExtComplex.ofComplex_im,
      hur_eq, hui_eq, hwr_eq, hwi_eq, ExtFloat.extNeg_finite, hcm, extRealComplexMul_def,
      hyr, hyi]
    simp

end Case3bNonFlush

section Case3ciiAndCase3aNonFlush

private lemma extMul_sfmin_normal_scaled (fmt : BinaryFormat) (hExp : 2 ≤ fmt.expBits) {t : ℝ}
    (ht_fp : IsFiniteBinaryFloat fmt t) :
    ∃ s : ℝ, extMul fmt (.finite (smallestNormal fmt)) (.finite t) = .finite s ∧ 0 ≤ t * s ∧
      (1 ≤ |t| → s = smallestNormal fmt * t ∧ smallestNormal fmt ≤ |s| ∧
        IsFiniteBinaryFloat fmt s) ∧
      (|t| < 1 → |s| ≤ smallestNormal fmt) := by
  have hhi : |smallestNormal fmt * t| ≤ largestFinite fmt := by
    rw [abs_mul, abs_of_pos (smallestNormal_pos fmt)]
    exact (mul_le_mul (smallestNormal_le_one hExp)
      (abs_le_largestFinite_of_isFiniteBinaryFloat ht_fp) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  obtain ⟨s, hs⟩ := rnFormat_lt_ov fmt (hhi.trans_lt (largestFinite_lt_overflowThreshold fmt))
  refine ⟨s, extMul_finite_finite fmt _ _ ▸ hs, nonneg_of_mul_nonneg_left (by
    rw [show (t * s) * smallestNormal fmt = (smallestNormal fmt * t) * s by ring]
    exact rnFormat_mul_same_sign fmt hs) (smallestNormal_pos fmt), fun ht1 ↦ ?_, fun ht1 ↦ ?_⟩
  · have hlo : smallestNormal fmt ≤ |smallestNormal fmt * t| := by
      rw [abs_mul, abs_of_pos (smallestNormal_pos fmt)]
      exact le_mul_of_one_le_right (smallestNormal_pos fmt).le ht1
    have hfp : IsFiniteBinaryFloat fmt (smallestNormal fmt * t) := by
      rw [mul_comm, smallestNormal_def]
      exact isFiniteBinaryFloat_mul_zpow_two_of_bounds fmt.minNormalExponent ht_fp
        (by simpa [mul_comm, smallestNormal_def] using hlo)
        (by simpa [mul_comm, smallestNormal_def] using hhi)
    rw [(rnFormat_eq_finite_self_iff fmt hExp _).mpr hfp] at hs; cases hs; exact ⟨rfl, hlo, hfp⟩
  · exact rnFormat_abs_le fmt hExp (isFiniteBinaryFloat_smallestNormal hExp) le_rfl (by
      rw [abs_mul, abs_of_pos (smallestNormal_pos fmt)]
      exact (mul_lt_of_lt_one_right (smallestNormal_pos fmt) ht1).le) hs

private lemma case3cii_extUrScaled_invariants (fmt : BinaryFormat) (hExp : 2 ≤ fmt.expBits)
    (hfmt2 : fmt.maxNormalExponent + 2 * fmt.minNormalExponent + 2 ≤ 0) {x y : ℝ}
    (hx_fp : IsFiniteBinaryFloat fmt x) (hy_fp : IsFiniteBinaryFloat fmt y)
    (hx_sf : smallestNormal fmt ≤ |x|) (hy_sf : smallestNormal fmt ≤ |y|)
    (hge1 : 1 ≤ |x| ∨ 1 ≤ |y|) :
    (extUrScaled fmt (.finite x) (.finite y)).isNaN = false ∧
      extUrScaled fmt (.finite x) (.finite y) ≠ .finite 0 ∧
      (∀ u : ℝ, extUrScaled fmt (.finite x) (.finite y) = .finite u →
        smallestNormal fmt ≤ |u| ∧ |u| ≤ largestFinite fmt) ∧
      (|y| ≤ |x| → ∃ u : ℝ, extUrScaled fmt (.finite x) (.finite y) = .finite u ∧
        inSafeRange fmt u) := by
  have hx_ne : x ≠ 0 := abs_pos.mp (lt_of_lt_of_le (smallestNormal_pos fmt) hx_sf)
  have hy_ne : y ≠ 0 := abs_pos.mp (lt_of_lt_of_le (smallestNormal_pos fmt) hy_sf)
  have hmax_half := smallestNormal_mul_largestFinite_lt_half_inv fmt hfmt2
  obtain ⟨sx, hsx_eq, hsx_sign, hsx_ge1, _⟩ := extMul_sfmin_normal_scaled fmt hExp hx_fp
  obtain ⟨sy, hsy_eq, hsy_sign, hsy_ge1, hsy_lt1⟩ := extMul_sfmin_normal_scaled fmt hExp hy_fp
  have hdiv_le : |y| ≤ |x| → |sy / x| ≤ smallestNormal fmt := fun hyx ↦ by
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hx_ne)]; rcases lt_or_ge |y| 1 with hy1 | hy1
    · exact (hsy_lt1 hy1).trans
        (le_mul_of_one_le_right (smallestNormal_pos fmt).le (hge1.resolve_right (not_le.mpr hy1)))
    · rw [(hsy_ge1 hy1).1, abs_mul, abs_of_pos (smallestNormal_pos fmt)]
      exact mul_le_mul_of_nonneg_left hyx (smallestNormal_pos fmt).le
  rw [extUrScaled_def, hsx_eq, hsy_eq, extDiv_finite_finite_of_ne_zero fmt sy hx_ne]
  rcases hq : rnFormat fmt (sy / x) with q | _ | _
  · rw [extMul_finite_finite]; rcases hm : rnFormat fmt (q * y) with r | _ | _
    · have hsxr := scaled_add_sign fmt hx_ne hsx_sign hsy_sign hq hm
      have hsum_sf : smallestNormal fmt ≤ |sx + r| := by
        by_cases hx1 : 1 ≤ |x|
        · exact (hsx_ge1 hx1).2.1.trans (abs_le_abs_add_of_mul_nonneg hsxr)
        have hy1 := hge1.resolve_left hx1
        have hqy_sf : smallestNormal fmt ≤ |q * y| := abs_mul q y ▸
          (rnFormat_abs_ge fmt (isFiniteBinaryFloat_smallestNormal hExp) le_rfl (by
            rw [abs_div, le_div_iff₀ (abs_pos.mpr hx_ne)]
            exact (mul_le_of_le_one_right (smallestNormal_pos fmt).le
              (not_le.mp hx1).le).trans (hsy_ge1 hy1).2.1) hq).trans
            (le_mul_of_one_le_right (abs_nonneg _) hy1)
        exact
          (rnFormat_abs_ge fmt (isFiniteBinaryFloat_smallestNormal hExp) le_rfl hqy_sf hm).trans
            (add_comm sx r ▸ abs_le_abs_add_of_mul_nonneg (mul_comm sx r ▸ hsxr))
      have hsafe_sum : |y| ≤ |x| → |sx + r| ≤ invSmallestNormal fmt := fun hyx ↦ by
        obtain ⟨hsx_val, hsx_sf, hsx_fp⟩ := hsx_ge1 (hge1.elim id fun h ↦ le_trans h hyx)
        have hr_sx := rnFormat_abs_le fmt hExp ((isFiniteBinaryFloat_abs_iff fmt sx).mpr hsx_fp)
          hsx_sf (by
            rw [abs_mul, hsx_val, abs_mul, abs_of_pos (smallestNormal_pos fmt)]
            exact mul_le_mul (rnFormat_abs_le fmt hExp (isFiniteBinaryFloat_smallestNormal hExp)
              le_rfl (hdiv_le hyx) hq) hyx (abs_nonneg _) (smallestNormal_pos fmt).le) hm
        have hsx_bnd : |sx| ≤ smallestNormal fmt * largestFinite fmt := by
          rw [hsx_val, abs_mul, abs_of_pos (smallestNormal_pos fmt)]
          exact mul_le_mul_of_nonneg_left (abs_le_largestFinite_of_isFiniteBinaryFloat hx_fp)
            (smallestNormal_pos fmt).le
        linarith [abs_add_le sx r]
      rw [extAdd_finite_finite]; by_cases hov : overflowThreshold fmt ≤ |sx + r|
      · rw [rnFormat_eq_inf_of_overflowThreshold_le fmt hov]
        exact ⟨by simp, by simp, fun _ hu ↦ by simp at hu, fun hyx ↦
          by linarith [hsafe_sum hyx, invSmallestNormal_lt_overflowThreshold fmt]⟩
      · obtain ⟨u, hu⟩ := rnFormat_lt_ov fmt (not_le.mp hov)
        have hu_sf :=
          rnFormat_abs_ge fmt (isFiniteBinaryFloat_smallestNormal hExp) le_rfl hsum_sf hu
        refine ⟨by simp [hu],
          by simp [hu, abs_pos.mp (lt_of_lt_of_le (smallestNormal_pos fmt) hu_sf)],
          fun _ hu' ↦ by rw [hu] at hu'; cases hu'; exact ⟨hu_sf,
            abs_le_largestFinite_of_isFiniteBinaryFloat
              (isFiniteBinaryFloat_of_rnFormat_eq_finite hExp hu)⟩,
          fun hyx ↦ ⟨u, hu, (inSafeRange_iff fmt u).mpr ⟨hu_sf, rnFormat_abs_le fmt hExp
            (isFiniteBinaryFloat_invSmallestNormal hExp)
            (le_trans (smallestNormal_le_one hExp) (one_le_invSmallestNormal hExp))
            (hsafe_sum hyx) hu⟩⟩⟩
    · refine ⟨by simp, by simp, fun _ hu ↦ by simp at hu, fun hyx ↦ ?_⟩
      have h1 : |q * y| ≤ largestFinite fmt := abs_mul q y ▸ (mul_le_mul
        (rnFormat_abs_le fmt hExp (isFiniteBinaryFloat_smallestNormal hExp) le_rfl
          (hdiv_le hyx) hq)
        (abs_le_largestFinite_of_isFiniteBinaryFloat hy_fp) (abs_nonneg _)
        (smallestNormal_pos fmt).le).trans (mul_le_of_le_one_left
        (by linarith [one_lt_largestFinite hExp]) (smallestNormal_le_one hExp))
      obtain ⟨_, hf⟩ := rnFormat_lt_ov fmt (h1.trans_lt (largestFinite_lt_overflowThreshold fmt))
      rw [hm] at hf; cases hf
    · exact absurd hm (rnFormat_ne_nan fmt _)
  · refine ⟨by simp [hy_ne], by simp [hy_ne], fun _ hu ↦ by simp [hy_ne] at hu, fun hyx ↦ ?_⟩
    obtain ⟨_, hf⟩ := rnFormat_lt_ov fmt
      ((hdiv_le hyx).trans_lt (smallestNormal_lt_overflowThreshold hExp))
    rw [hq] at hf; cases hf
  · exact absurd hq (rnFormat_ne_nan fmt _)

/-- Case 3(c)(ii) normal-input invariants: `1 ≤ |ar| ∨ 1 ≤ |ai|`, `extUrScaled`/`extUiScaled`
non-NaN and nonzero bounds, safe range on the dominant component, non-flush reciprocal scalar `w`,
and NaN-free / finite `extRecipApply`. -/
theorem recipScalar_case3cii_nonflush_normal (fmt : BinaryFormat) (hFrac : 1 ≤ fmt.fracBits)
    (hfmt1 : (fmt.precision : ℤ) + 1 ≤ -2 * fmt.minNormalExponent)
    (hfmt2 : fmt.maxNormalExponent + 2 * fmt.minNormalExponent + 2 ≤ 0) {ar ai : ℝ}
    (har_fp : IsFiniteBinaryFloat fmt ar) (hai_fp : IsFiniteBinaryFloat fmt ai)
    (har_sf : smallestNormal fmt ≤ |ar|) (hai_sf : smallestNormal fmt ≤ |ai|)
    (h3cii : classifyBranch fmt (ExtComplex.ofComplex ⟨ar, ai⟩) = .case3cii) :
    let a : ExtComplex := ExtComplex.ofComplex ⟨ar, ai⟩
    let w : ExtComplex := ⟨extDiv fmt (.finite 1) (extUrScaled fmt a.re a.im),
      (extDiv fmt (.finite 1) (extUiScaled fmt a.re a.im)).extNeg⟩
    (1 ≤ |ar| ∨ 1 ≤ |ai|) ∧
      ((extUrScaled fmt a.re a.im).isNaN = false ∧ extUrScaled fmt a.re a.im ≠ .finite 0 ∧
        (∀ u : ℝ, extUrScaled fmt a.re a.im = .finite u →
          smallestNormal fmt ≤ |u| ∧ |u| ≤ largestFinite fmt)) ∧
      ((extUiScaled fmt a.re a.im).isNaN = false ∧ extUiScaled fmt a.re a.im ≠ .finite 0 ∧
        (∀ u : ℝ, extUiScaled fmt a.re a.im = .finite u →
          smallestNormal fmt ≤ |u| ∧ |u| ≤ largestFinite fmt)) ∧
      ((|ai| ≤ |ar| → ∃ u : ℝ, extUrScaled fmt a.re a.im = .finite u ∧ inSafeRange fmt u) ∧
        (|ar| ≤ |ai| → ∃ u : ℝ, extUiScaled fmt a.re a.im = .finite u ∧ inSafeRange fmt u)) ∧
      (w.isFinite = true ∧ w.hasNaN = false ∧ w.hasInf = false ∧
        |w.re.toReal| ≤ invSmallestNormal fmt ∧ |w.im.toReal| ≤ invSmallestNormal fmt ∧
        ((w.re.toReal ≠ 0 ∧ smallestNormal fmt ≤ |w.re.toReal|) ∨
          (w.im.toReal ≠ 0 ∧ smallestNormal fmt ≤ |w.im.toReal|))) ∧
      (∀ z : ExtComplex, z.isFinite = true → IsFiniteBinaryFloat fmt z.re.toReal →
        IsFiniteBinaryFloat fmt z.im.toReal → (extRecipApply fmt a z).hasNaN = false) ∧
      (∀ z : ExtComplex, z.isFinite = true → |z.re.toReal| ≤ largestFinite fmt / 4 →
        |z.im.toReal| ≤ largestFinite fmt / 4 → (extRecipApply fmt a z).isFinite = true ∧
        (extRecipApply fmt a z).hasNaN = false ∧ (extRecipApply fmt a z).hasInf = false) ∧
      ((extRecipApply fmt a (ExtComplex.ofComplex 1)).isFinite = true ∧
        (extRecipApply fmt a (ExtComplex.ofComplex 1)).hasNaN = false ∧
        (extRecipApply fmt a (ExtComplex.ofComplex 1)).hasInf = false) := by
  intro a w
  have hp2 : 2 ≤ fmt.precision := by rw [BinaryFormat.precision_def]; omega
  have hExp : 2 ≤ fmt.expBits := two_le_expBits_of_minNormal_le_neg_one (by omega)
  have hge1 := (normal_case3_ge_one fmt hFrac hfmt1 har_fp hai_fp har_sf hai_sf).2 (Or.inl h3cii)
  obtain ⟨hur_nnan, hur_nz, hur_bnd, hur_safe⟩ :=
    case3cii_extUrScaled_invariants fmt hExp hfmt2 har_fp hai_fp har_sf hai_sf hge1
  obtain ⟨hui_nnan, hui_nz, hui_bnd, hui_safe⟩ :=
    case3cii_extUrScaled_invariants fmt hExp hfmt2 hai_fp har_fp hai_sf har_sf hge1.symm
  have hdiv_sc : ∀ {e : ExtFloat}, e.isNaN = false → (∀ u : ℝ, e = .finite u →
      smallestNormal fmt ≤ |u| ∧ |u| ≤ largestFinite fmt) →
      ∃ d, extDiv fmt (.finite 1) e = .finite d ∧ |d| ≤ invSmallestNormal fmt ∧
        (∀ u : ℝ, e = .finite u → inSafeRange fmt u → d ≠ 0 ∧ smallestNormal fmt ≤ |d|) := by
    rintro (u | s | _) hn hb
    · obtain ⟨d, hd, hinv, _, hs⟩ := extDiv_one_sfmin fmt hExp (hb u rfl).1
      exact ⟨d, hd, hinv, fun _ hu hsu ↦ by cases hu; exact hs hsu⟩
    · exact ⟨0, extDiv_finite_inf fmt 1 s, by simp [(invSmallestNormal_pos fmt).le],
        fun _ h ↦ by cases h⟩
    · simp at hn
  obtain ⟨wr, hwr_eq, hwr_inv, hwr_safe⟩ := hdiv_sc hur_nnan hur_bnd
  obtain ⟨wi, hwi_eq, hwi_inv, hwi_safe⟩ := hdiv_sc hui_nnan hui_bnd
  have hw_nz_sf : (wr ≠ 0 ∧ smallestNormal fmt ≤ |wr|) ∨
      (wi ≠ 0 ∧ smallestNormal fmt ≤ |wi|) := by
    rcases le_total |ai| |ar| with hle | hle
    · obtain ⟨u, hu, hsu⟩ := hur_safe hle; exact Or.inl (hwr_safe u hu hsu)
    · obtain ⟨u, hu, hsu⟩ := hui_safe hle; exact Or.inr (hwi_safe u hu hsu)
  obtain ⟨h_noNaN, h_quarter, h_one⟩ := extComplexMul_scaled_finite_and_noNaN fmt hFrac hfmt1
    (by omega) hwr_inv (abs_neg wi ▸ hwi_inv)
  have hw_eq : w = ⟨.finite wr, .finite (-wi)⟩ := by
    dsimp [w]; rw [ExtComplex.ofComplex_re, ExtComplex.ofComplex_im,
      extUiScaled_eq_extUrScaled_swap, hwr_eq, hwi_eq, ExtFloat.extNeg_finite]
  have happly : ∀ z : ExtComplex, extRecipApply fmt a z =
      extComplexMul fmt ⟨.finite wr, .finite (-wi)⟩
        (extRealComplexMul fmt (.finite (smallestNormal fmt)) z) :=
    fun z ↦ (extRecipApply_of_case3cii h3cii z).trans (congrArg (extComplexMul fmt · _) hw_eq)
  refine ⟨hge1, by simpa [a] using ⟨hur_nnan, hur_nz, hur_bnd⟩,
    by simpa [a, extUiScaled_eq_extUrScaled_swap] using ⟨hui_nnan, hui_nz, hui_bnd⟩,
    by simpa [a, extUiScaled_eq_extUrScaled_swap] using ⟨hur_safe, hui_safe⟩,
    by simp [hw_eq, abs_neg, hwr_inv, hwi_inv, hw_nz_sf],
    fun z hz hr hi ↦ happly z ▸ h_noNaN z hz hr hi,
    fun z hz hr hi ↦ happly z ▸ h_quarter z hz hr hi, happly _ ▸ h_one⟩

/-- In Case 3(a) under `1 ≤ fmt.fracBits` and `fmt.maxNormalExponent + 2 * fmt.minNormalExponent +
1 ≤ 0`, `extRecipApply` is finite and NaN/Inf-free on `z = 1` and on
`|z.re.toReal|, |z.im.toReal| ≤ smallestNormal fmt * largestFinite fmt / 4`. -/
theorem extRecipApply_case3a_finite_and_noNaN (fmt : BinaryFormat) (hFrac : 1 ≤ fmt.fracBits)
    (hfmt2 : fmt.maxNormalExponent + 2 * fmt.minNormalExponent + 1 ≤ 0) {a : ExtComplex}
    (h3a : classifyBranch fmt a = .case3a) :
    ((extRecipApply fmt a (ExtComplex.ofComplex 1)).isFinite = true ∧
        (extRecipApply fmt a (ExtComplex.ofComplex 1)).hasNaN = false ∧
        (extRecipApply fmt a (ExtComplex.ofComplex 1)).hasInf = false) ∧
      (∀ z : ExtComplex, z.isFinite = true →
        |z.re.toReal| ≤ smallestNormal fmt * largestFinite fmt / 4 →
        |z.im.toReal| ≤ smallestNormal fmt * largestFinite fmt / 4 →
        (extRecipApply fmt a z).isFinite = true ∧
        (extRecipApply fmt a z).hasNaN = false ∧ (extRecipApply fmt a z).hasInf = false) := by
  have hemin2 : fmt.minNormalExponent ≤ -2 := by
    have hmin_eq := fmt.minNormalExponent_eq_one_sub_maxNormalExponent; omega
  have hExp : 2 ≤ fmt.expBits := two_le_expBits_of_minNormal_le_neg_one (by omega)
  have hemax1 : 1 ≤ fmt.maxNormalExponent := fmt.one_le_maxNormalExponent hExp
  obtain ⟨hur_safe, hui_safe⟩ := extInSafeRange_of_classifyBranch_case3a h3a
  have hdiv_safe : ∀ {u : ExtFloat}, extInSafeRange fmt u → ∃ d, extDiv fmt (.finite 1) u =
      .finite d ∧ |d| ≤ invSmallestNormal fmt ∧ IsFiniteBinaryFloat fmt d := by
    rintro (x | _ | _) hu
    · obtain ⟨d, hd, hinv, hfp, _⟩ := extDiv_one_sfmin fmt hExp
        ((inSafeRange_iff fmt x).mp ((extInSafeRange_finite fmt x).mp hu)).1
      exact ⟨d, hd, hinv, hfp⟩
    all_goals simp at hu
  obtain ⟨wr, hwr_eq, hwr_inv, hwr_fp⟩ := hdiv_safe hur_safe
  obtain ⟨wi, hwi_eq, hwi_inv, hwi_fp⟩ := hdiv_safe hui_safe
  have hsf_half : smallestNormal fmt ≤ 1 / 2 :=
    (smallestNormal_def fmt ▸ two_zpow_le fmt.minNormalExponent (-1) (by omega)).trans
      (by norm_num)
  have h2_max : 2 ≤ largestFinite fmt := le_trans (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℤ))
    ((two_zpow_le 1 fmt.maxNormalExponent hemax1).trans (zpow_maxNormal_le_largestFinite fmt))
  refine ⟨?_, fun z hz hzr hzi ↦ ?_⟩
  · rw [extRecipApply_of_case3a h3a, extComplexMul_def, hwr_eq, hwi_eq, ExtFloat.extNeg_finite]
    simp [ExtComplex.ofComplex_re, ExtComplex.ofComplex_im, extMul_one_right hExp hwr_fp,
      extMul_one_right hExp hwi_fp.neg, extMul_finite_finite, rnFormat_zero, extSub_finite_finite,
      extAdd_finite_finite, (rnFormat_eq_finite_self_iff fmt hExp wr).mpr hwr_fp,
      (rnFormat_eq_finite_self_iff fmt hExp (-wi)).mpr hwi_fp.neg]
  · rw [extRecipApply_of_case3a h3a, hwr_eq, hwi_eq, ExtFloat.extNeg_finite]
    exact extComplexMul_sfmin_q fmt hFrac hExp (by linarith) hwr_inv (abs_neg wi ▸ hwi_inv)
      hz hzr hzi

end Case3ciiAndCase3aNonFlush

section Binary32CounterexamplesAndWitnesses

/-- Unscaled reciprocal flush-to-zero counterexample in `binary32Format` at
`ar = ai = 2 ^ 127`. -/
theorem unscaled_flush_to_zero_counterexample_binary32 :
    let ar : ℝ := (2 : ℝ) ^ (127 : ℤ); let ai : ℝ := (2 : ℝ) ^ (127 : ℤ)
    let a : ExtComplex := ExtComplex.ofComplex ⟨ar, ai⟩
    extDiv binary32Format (.finite 1) (extUr binary32Format (.finite ar) (.finite ai)) =
        .finite 0 ∧
      (extDiv binary32Format (.finite 1)
          (extUi binary32Format (.finite ar) (.finite ai))).extNeg = .finite 0 ∧
      classifyBranch binary32Format a = .case3cii ∧
      extUrScaled binary32Format (.finite ar) (.finite ai) = .finite 4 ∧
      extUiScaled binary32Format (.finite ar) (.finite ai) = .finite 4 ∧
      extRecipApply binary32Format a (ExtComplex.ofComplex 1) =
        ⟨.finite (smallestNormal binary32Format / 4),
          .finite (-smallestNormal binary32Format / 4)⟩ ∧
      smallestNormal binary32Format / 4 ≠ 0 ∧ -smallestNormal binary32Format / 4 ≠ 0 := by
  intro ar ai a
  have hExp32 : 2 ≤ binary32Format.expBits := by simp [binary32Format_def]
  have hur : extUr binary32Format (.finite ar) (.finite ai) = .inf false := by
    rw [extUr_def, show extDiv binary32Format (.finite ai) (.finite ar) = .finite 1 by
        simpa [ar, ai] using binary32_div_zpow 127 127,
      extMul_one_right hExp32 (isFiniteBinaryFloat_binary32_zpow 127 (by omega) (by omega)),
      extAdd_finite_finite, show ar + ar = (2 : ℝ) ^ (128 : ℤ) from
        (two_mul ar).symm ▸ two_mul_zpow_eq 127 128 rfl]
    exact rnFormat_binary32_overflow_zpow 128 (by omega)
  have hui : extUi binary32Format (.finite ar) (.finite ai) = .inf false :=
    (extUi_eq_extUr_swap binary32Format _ _).trans hur
  have hnz : ExtFloat.finite ar ≠ .finite 0 := by simp [show ar ≠ 0 by dsimp [ar]; positivity]
  have hbr : classifyBranch binary32Format a = .case3cii := classifyBranch_eq_case3cii
    binary32Format (by simpa [a] using hnz) (by simpa [a] using hnz)
    (fun ⟨h, _⟩ ↦ by simp [a, hur] at h) (by simp [a, hur, hui]) (by simp [a])
    (by simp [a, hur])
  have hsf_ar : extMul binary32Format (.finite (smallestNormal binary32Format)) (.finite ar) =
      .finite 2 := by
    rw [extMul_finite_finite, smallestNormal_binary32, two_zpow_mul_eq (-126) 127 1 rfl, zpow_one]
    simpa using rnFormat_binary32_zpow 1 (by omega) (by omega)
  have hdiv2 : extDiv binary32Format (.finite 2) (.finite ar) =
      .finite (smallestNormal binary32Format) := by
    rw [smallestNormal_binary32]; simpa [ar] using binary32_div_zpow 1 127
  have hur_sc : extUrScaled binary32Format (.finite ar) (.finite ai) = .finite 4 := by
    rw [extUrScaled_def, hsf_ar, hdiv2, hsf_ar, extAdd_finite_finite]
    simpa [show (2 : ℝ) + 2 = (2 : ℝ) ^ (2 : ℤ) by norm_num,
      show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num] using rnFormat_binary32_zpow 2 (by omega) (by omega)
  have hui_sc : extUiScaled binary32Format (.finite ar) (.finite ai) = .finite 4 :=
    (extUiScaled_eq_extUrScaled_swap binary32Format _ _).trans hur_sc
  have hfp_sf4 : IsFiniteBinaryFloat binary32Format (smallestNormal binary32Format / 4) := by
    rw [smallestNormal_binary32, div_eq_mul_inv, show (4 : ℝ)⁻¹ = (2 : ℝ) ^ (-2 : ℤ) by norm_num,
      two_zpow_mul_eq (-126) (-2) (-128) (by omega)]
    exact isFiniteBinaryFloat_binary32_zpow (-128) (by omega) (by omega)
  have hrec : extRecipApply binary32Format a (ExtComplex.ofComplex 1) =
      ⟨.finite (smallestNormal binary32Format / 4),
        .finite (-smallestNormal binary32Format / 4)⟩ := by
    rw [extRecipApply_of_case3cii hbr]
    simp only [a, ExtComplex.ofComplex_re, ExtComplex.ofComplex_im, hur_sc, hui_sc,
      show extDiv binary32Format (.finite 1) (.finite 4) = .finite (1 / 4) by
        simpa [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num] using binary32_div_zpow 0 2,
      ExtFloat.extNeg_finite, extRealComplexMul_def, Complex.one_re, Complex.one_im,
      extMul_one_right hExp32 (isFiniteBinaryFloat_smallestNormal hExp32), extMul_finite_finite,
      mul_zero, rnFormat_zero, extComplexMul_def,
      show (1 / 4 : ℝ) * smallestNormal binary32Format =
        smallestNormal binary32Format / 4 by ring,
      show -(1 / 4 : ℝ) * smallestNormal binary32Format =
        -smallestNormal binary32Format / 4 by ring,
      (rnFormat_eq_finite_self_iff binary32Format hExp32 _).mpr hfp_sf4,
      (rnFormat_eq_finite_self_iff binary32Format hExp32
        (-smallestNormal binary32Format / 4)).mpr (by rw [neg_div]; exact hfp_sf4.neg),
      extSub_finite_finite, sub_zero, extAdd_finite_finite, zero_add]
  have hsf4_ne : smallestNormal binary32Format / 4 ≠ 0 :=
    (div_pos (smallestNormal_pos binary32Format) (by norm_num)).ne'
  exact ⟨by rw [hur, extDiv_finite_inf],
    by rw [hui, extDiv_finite_inf, ExtFloat.extNeg_finite]; norm_num, hbr, hur_sc, hui_sc,
    hrec, hsf4_ne, by rw [neg_div, neg_ne_zero]; exact hsf4_ne⟩

/-- Small-denominator `CLARFG` overflow versus Case 3(b) non-overflow in `binary32Format`. -/
theorem small_a_clarfg_overflow_vs_case3b :
    let a : ℂ := ⟨(2 : ℝ) ^ (-130 : ℤ), (2 : ℝ) ^ (-130 : ℤ)⟩
    extDiv binary32Format (.finite 1) (.finite a.re) = .inf false ∧
      extDiv binary32Format (.finite 1)
        (extUr binary32Format (.finite a.re) (.finite a.im)) = .inf false ∧
      classifyBranch binary32Format (ExtComplex.ofComplex a) = .case3b ∧
      extDiv binary32Format (.finite (smallestNormal binary32Format))
        (extUr binary32Format (.finite a.re) (.finite a.im)) = .finite 8 ∧
      inSafeRange binary32Format 8 := by
  intro a
  have hExp32 : 2 ≤ binary32Format.expBits := by simp [binary32Format_def]
  have hur : extUr binary32Format (.finite a.re) (.finite a.im) =
      .finite ((2 : ℝ) ^ (-129 : ℤ)) := by
    rw [extUr_def, show extDiv binary32Format (.finite a.im) (.finite a.re) = .finite 1 by
        dsimp [a]; simpa using binary32_div_zpow (-130) (-130),
      extMul_one_right hExp32 (isFiniteBinaryFloat_binary32_zpow (-130) (by omega) (by omega)),
      extAdd_finite_finite, show a.re + a.im = (2 : ℝ) ^ (-129 : ℤ) by
        dsimp [a]; rw [← two_mul]; exact two_mul_zpow_eq (-130) (-129) rfl]
    exact rnFormat_binary32_zpow (-129) (by omega) (by omega)
  have hsmall : |(2 : ℝ) ^ (-129 : ℤ)| < smallestNormal binary32Format := by
    rw [abs_of_pos (by positivity), smallestNormal_binary32]
    exact zpow_lt_zpow_right₀ (by norm_num) (by omega)
  refine ⟨?_, ?_, ?_, ?_,
    by rw [inSafeRange_iff, smallestNormal_binary32, invSmallestNormal_binary32]; norm_num⟩
  · rw [extDiv_finite_finite_of_ne_zero binary32Format 1 (by dsimp [a]; positivity), one_div,
      show ((2 : ℝ) ^ (-130 : ℤ))⁻¹ = (2 : ℝ) ^ (130 : ℤ) by norm_num]
    exact rnFormat_binary32_overflow_zpow 130 (by omega)
  · rw [hur, extDiv_finite_finite_of_ne_zero binary32Format 1 (by positivity), one_div,
      show ((2 : ℝ) ^ (-129 : ℤ))⁻¹ = (2 : ℝ) ^ (129 : ℤ) by norm_num]
    exact rnFormat_binary32_overflow_zpow 129 (by omega)
  · refine classifyBranch_eq_case3b binary32Format (by simp [a]) (by simp [a])
      (fun ⟨h, _⟩ ↦ ?_) ?_
    · rw [ExtComplex.ofComplex_re, ExtComplex.ofComplex_im, hur, extInSafeRange_finite,
        inSafeRange_iff] at h
      linarith [h.1]
    · left; rw [ExtComplex.ofComplex_re, ExtComplex.ofComplex_im, hur]
      exact ⟨ExtFloat.isFinite_finite _, by rw [ExtFloat.toReal_finite]; exact hsmall⟩
  · rw [hur, smallestNormal_binary32]
    simpa [show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num] using binary32_div_zpow (-126) (-129)

/-- Sharp subnormal overflow and NaN boundary counterexample in IEEE-754 `binary32Format`:
for `ar = 2 ^ (-10)` and `ai = 2 ^ (-147)`, both components satisfy
`IsFiniteBinaryFloat binary32Format`, `a ≠ 0`,
`invSmallestNormal binary32Format < |recipUi ar ai|`, yet
`rnFormat binary32Format ((smallestNormal binary32Format * recipUr ar ai)⁻¹) = .inf false`,
`classifyBranch binary32Format (ExtComplex.ofComplex ⟨ar, ai⟩) = .case3cii`, and
`extRecipApply binary32Format (ExtComplex.ofComplex ⟨ar, ai⟩) (ExtComplex.ofComplex 1)` has
`.re = .inf false`, `.im = .nan`, and `.hasNaN = true`. -/
theorem binary32_subnormal_case3cii_overflow_counterexample :
    let ar : ℝ := (2 : ℝ) ^ (-10 : ℤ); let ai : ℝ := (2 : ℝ) ^ (-147 : ℤ)
    let a : ExtComplex := ExtComplex.ofComplex ⟨ar, ai⟩
    IsFiniteBinaryFloat binary32Format ar ∧ IsFiniteBinaryFloat binary32Format ai ∧
      (⟨ar, ai⟩ : ℂ) ≠ 0 ∧ invSmallestNormal binary32Format < |recipUi ar ai| ∧
      rnFormat binary32Format ((smallestNormal binary32Format * recipUr ar ai)⁻¹) = .inf false ∧
      classifyBranch binary32Format a = .case3cii ∧
      (extRecipApply binary32Format a (ExtComplex.ofComplex 1)).re = .inf false ∧
      (extRecipApply binary32Format a (ExtComplex.ofComplex 1)).im = .nan ∧
      (extRecipApply binary32Format a (ExtComplex.ofComplex 1)).hasNaN = true := by
  intro ar ai a
  have hExp32 : 2 ≤ binary32Format.expBits := by simp [binary32Format_def]
  have har_pos : 0 < ar := by dsimp [ar]; positivity
  have hai_pos : 0 < ai := by dsimp [ai]; positivity
  have har_fp := isFiniteBinaryFloat_binary32_zpow (-10) (by omega) (by omega)
  have hai_fp := isFiniteBinaryFloat_binary32_zpow (-147) (by omega) (by omega)
  have ha_ne : (⟨ar, ai⟩ : ℂ) ≠ 0 := fun h ↦ har_pos.ne' (by simpa using congrArg Complex.re h)
  have hui_big : invSmallestNormal binary32Format < |recipUi ar ai| := by
    rw [invSmallestNormal_binary32, abs_recipUi_eq hai_pos.ne', abs_of_pos hai_pos]
    dsimp [ar, ai]
    rw [sq, two_zpow_mul_eq (-10) (-10) (-20) (by omega),
      sq, two_zpow_mul_eq (-147) (-147) (-294) (by omega), add_div,
      two_zpow_div_eq (-20) (-147) 127 (by omega),
      two_zpow_div_eq (-294) (-147) (-147) (by omega)]
    have hlt : (2 : ℝ) ^ (126 : ℤ) < (2 : ℝ) ^ (127 : ℤ) :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    linarith [(by positivity : (0 : ℝ) < (2 : ℝ) ^ (-147 : ℤ))]
  have hov_exact : rnFormat binary32Format ((smallestNormal binary32Format * recipUr ar ai)⁻¹) =
      .inf false := by
    have hur_val : recipUr ar ai = (2 : ℝ) ^ (-10 : ℤ) + (2 : ℝ) ^ (-284 : ℤ) := by
      rw [recipUr_def]; dsimp [ar, ai]
      rw [two_zpow_div_eq (-147) (-10) (-137) (by omega),
        two_zpow_mul_eq (-147) (-137) (-284) (by omega)]
    have hprod_pos : 0 < smallestNormal binary32Format * recipUr ar ai := by
      rw [smallestNormal_binary32, hur_val]; positivity
    have hprod_le : smallestNormal binary32Format * recipUr ar ai ≤ (2 : ℝ) ^ (-135 : ℤ) := by
      rw [smallestNormal_binary32, hur_val, mul_add,
        two_zpow_mul_eq (-126) (-10) (-136) (by omega),
        two_zpow_mul_eq (-126) (-284) (-410) (by omega)]
      have h1 := two_zpow_le (-410) (-136) (by omega)
      have h2 : (2 : ℝ) ^ (-136 : ℤ) + (2 : ℝ) ^ (-136 : ℤ) = (2 : ℝ) ^ (-135 : ℤ) := by
        rw [← two_mul, two_mul_zpow_eq (-136) (-135) (by omega)]
      linarith
    have hinv_ge : overflowThreshold binary32Format ≤
        |(smallestNormal binary32Format * recipUr ar ai)⁻¹| := by
      rw [abs_of_pos (inv_pos.mpr hprod_pos)]
      refine binary32_overflow_of_two_zpow_le (le_trans (two_zpow_le 128 135 (by omega)) ?_)
      rw [show (2 : ℝ) ^ (135 : ℤ) = ((2 : ℝ) ^ (-135 : ℤ))⁻¹ by rw [← zpow_neg]; norm_num]
      exact (inv_le_inv₀ (by positivity) hprod_pos).mpr hprod_le
    rw [rnFormat_eq_inf_of_overflowThreshold_le binary32Format hinv_ge,
      decide_eq_false (not_lt.mpr (inv_pos.mpr hprod_pos).le)]
  have hur_fp : extUr binary32Format a.re a.im = .finite ar := by
    dsimp only [a]; rw [ExtComplex.ofComplex_re, ExtComplex.ofComplex_im]
    have hd : extDiv binary32Format (.finite ai) (.finite ar) =
        .finite ((2 : ℝ) ^ (-137 : ℤ)) := by
      rw [extDiv_finite_finite_of_ne_zero binary32Format ai har_pos.ne',
        show ai / ar = (2 : ℝ) ^ (-137 : ℤ) by
          dsimp [ar, ai]; exact two_zpow_div_eq _ _ _ (by omega)]
      exact rnFormat_binary32_zpow (-137) (by omega) (by omega)
    have hm : extMul binary32Format (.finite ai) (.finite ((2 : ℝ) ^ (-137 : ℤ))) =
        .finite 0 := by
      rw [extMul_finite_finite]; dsimp [ai]; rw [two_zpow_mul_eq (-147) (-137) (-284) (by omega)]
      exact rnFormat_binary32_flush_zpow (-284) (by omega)
    rw [extUr_def, hd, hm, extAdd_finite_finite, add_zero]
    exact rnFormat_binary32_zpow (-10) (by omega) (by omega)
  have hui_fp : extUi binary32Format a.re a.im = .inf false := by
    dsimp only [a]; rw [ExtComplex.ofComplex_re, ExtComplex.ofComplex_im]
    have hov2 : overflowThreshold binary32Format ≤ |ar / ai| := by
      rw [abs_of_pos (div_pos har_pos hai_pos)]
      refine binary32_overflow_of_two_zpow_le ?_
      dsimp [ar, ai]; rw [two_zpow_div_eq (-10) (-147) 137 (by omega)]
      exact two_zpow_le 128 137 (by omega)
    rw [extUi_eq_inf_of_div_overflow binary32Format har_pos.ne' hai_pos.ne' hov2,
      decide_eq_false (not_lt.mpr hai_pos.le)]
  have hbr : classifyBranch binary32Format a = .case3cii := by
    refine classifyBranch_eq_case3cii binary32Format (by simp [a, hai_pos.ne'])
      (by simp [a, har_pos.ne']) (fun ⟨_, h⟩ ↦ by simp [hui_fp] at h) ?_
      (by simp [a]) (by simp [hui_fp])
    simp only [hur_fp, hui_fp, ExtFloat.isFinite_finite, ExtFloat.toReal_finite,
      ExtFloat.isFinite_inf, ExtFloat.toReal_inf, smallestNormal_binary32]
    rintro (⟨_, hlt⟩ | ⟨hf, _⟩)
    · rw [abs_of_pos har_pos] at hlt
      dsimp [ar] at hlt; linarith [two_zpow_le (-126) (-10) (by omega)]
    · cases hf
  have hsf_ar : extMul binary32Format (.finite (smallestNormal binary32Format)) (.finite ar) =
      .finite ((2 : ℝ) ^ (-136 : ℤ)) := by
    rw [extMul_finite_finite, smallestNormal_binary32]
    dsimp [ar]; rw [two_zpow_mul_eq (-126) (-10) (-136) (by omega)]
    exact rnFormat_binary32_zpow (-136) (by omega) (by omega)
  have hsf_ai : extMul binary32Format (.finite (smallestNormal binary32Format)) (.finite ai) =
      .finite 0 := by
    rw [extMul_finite_finite, smallestNormal_binary32]
    dsimp [ai]; rw [two_zpow_mul_eq (-126) (-147) (-273) (by omega)]
    exact rnFormat_binary32_flush_zpow (-273) (by omega)
  have hur_scaled : extUrScaled binary32Format a.re a.im = .finite ((2 : ℝ) ^ (-136 : ℤ)) := by
    dsimp only [a]; rw [ExtComplex.ofComplex_re, ExtComplex.ofComplex_im]
    rw [extUrScaled_def, hsf_ar, hsf_ai,
      extDiv_finite_finite_of_ne_zero binary32Format 0 har_pos.ne', zero_div, rnFormat_zero,
      extMul_finite_finite, zero_mul, rnFormat_zero, extAdd_finite_finite, add_zero]
    exact rnFormat_binary32_zpow (-136) (by omega) (by omega)
  have hui_scaled : extUiScaled binary32Format a.re a.im = .finite 2 := by
    dsimp only [a]; rw [ExtComplex.ofComplex_re, ExtComplex.ofComplex_im]
    have h2eq : (2 : ℝ) ^ (1 : ℤ) = 2 := zpow_one 2
    rw [extUiScaled_def, hsf_ai, hsf_ar,
      extDiv_finite_finite_of_ne_zero binary32Format _ hai_pos.ne',
      show ((2 : ℝ) ^ (-136 : ℤ)) / ai = (2 : ℝ) ^ (11 : ℤ) by
        dsimp [ai]; exact two_zpow_div_eq (-136) (-147) 11 (by omega),
      rnFormat_binary32_zpow 11 (by omega) (by omega), extMul_finite_finite,
      show (2 : ℝ) ^ (11 : ℤ) * ar = (2 : ℝ) ^ (1 : ℤ) by
        dsimp [ar]; exact two_zpow_mul_eq 11 (-10) 1 (by omega),
      rnFormat_binary32_zpow 1 (by omega) (by omega), extAdd_finite_finite, zero_add,
      rnFormat_binary32_zpow 1 (by omega) (by omega), h2eq]
  have hdiv_ur_sc : extDiv binary32Format (.finite 1) (extUrScaled binary32Format a.re a.im) =
      .inf false := by
    rw [hur_scaled, extDiv_finite_finite_of_ne_zero binary32Format 1 (by positivity),
      show (1 : ℝ) / (2 : ℝ) ^ (-136 : ℤ) = (2 : ℝ) ^ (136 : ℤ) by
        rw [one_div, ← zpow_neg]; norm_num]
    exact rnFormat_binary32_overflow_zpow 136 (by omega)
  have hrec_re :
      (extRecipApply binary32Format a (ExtComplex.ofComplex 1)).re = .inf false := by
    rw [extRecipApply_of_case3cii hbr, extComplexMul_re, extRealComplexMul_re,
      extRealComplexMul_im, ExtComplex.ofComplex_re 1, ExtComplex.ofComplex_im 1,
      Complex.one_re, Complex.one_im, hdiv_ur_sc, hui_scaled,
      extDiv_finite_finite_of_ne_zero binary32Format 1 (by norm_num),
      extMul_finite_finite, mul_one, extMul_finite_finite, mul_zero, rnFormat_zero,
      (rnFormat_eq_finite_self_iff binary32Format hExp32 _).mpr
        (isFiniteBinaryFloat_smallestNormal hExp32),
      show (1 : ℝ) / 2 = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
      rnFormat_binary32_zpow (-1) (by omega) (by omega), ExtFloat.extNeg_finite,
      extMul_inf_finite, ite_eq_right (smallestNormal_pos binary32Format).ne',
      decide_eq_false (not_lt.mpr (smallestNormal_pos binary32Format).le), Bool.xor_false,
      extMul_finite_finite, mul_zero, rnFormat_zero, extSub_inf_finite]
  have hrec_im :
      (extRecipApply binary32Format a (ExtComplex.ofComplex 1)).im = .nan := by
    rw [extRecipApply_of_case3cii hbr, extComplexMul_im, extRealComplexMul_re,
      extRealComplexMul_im, ExtComplex.ofComplex_re 1, ExtComplex.ofComplex_im 1,
      Complex.one_re, Complex.one_im, hdiv_ur_sc, extMul_finite_finite, mul_zero, rnFormat_zero,
      extMul_inf_finite_zero, extAdd_nan_left]
  have hrec_nan : (extRecipApply binary32Format a (ExtComplex.ofComplex 1)).hasNaN = true := by
    rw [ExtComplex.hasNaN_def, hrec_im, ExtFloat.isNaN_nan, Bool.or_true]
  exact ⟨har_fp, hai_fp, ha_ne, hui_big, hov_exact, hbr, hrec_re, hrec_im, hrec_nan⟩

private lemma binary32_two_safe_and_half_bound :
    inSafeRange binary32Format 2 ∧
      (smallestNormal binary32Format ≤
          (1 - unitRoundoff binary32Format.precision) * |(2 : ℝ)⁻¹ * 1| ∧
        (1 + unitRoundoff binary32Format.precision) * |(2 : ℝ)⁻¹ * 1| <
          overflowThreshold binary32Format) := by
  have hu := unitRoundoff_le_quarter (fmt := binary32Format) (by simp [binary32Format_def])
  have h0 := (unitRoundoff_pos binary32Format.precision).le
  have hsf : smallestNormal binary32Format ≤ 1 / 4 := by rw [smallestNormal_binary32]; norm_num
  have hov : 1 < overflowThreshold binary32Format := by rw [overflowThreshold_binary32]; norm_num
  refine ⟨by rw [inSafeRange_iff, smallestNormal_binary32, invSmallestNormal_binary32]; norm_num,
    ?_, ?_⟩ <;> rw [abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹ * 1)] <;> linarith

/-- Concrete `binary32Format` non-vacuity witness for `case1_ieee_safe_error_and_opCount`. -/
theorem case1_ieee_safe_witness (n : ℕ) :
    let a : ℂ := ⟨2, 0⟩; let x : ℂ := ⟨1, 1⟩
    classifyBranch binary32Format (ExtComplex.ofComplex a) = .case1Safe ∧
      extRecipScaleOpCount binary32Format (ExtComplex.ofComplex a) n = 2 * n ∧
      |(a⁻¹ * x - (extRecipApply binary32Format (ExtComplex.ofComplex a)
          (ExtComplex.ofComplex x)).toComplex).re| ≤
        gammaConst 2 (unitRoundoff binary32Format.precision) * |(a⁻¹ * x).re| ∧
      |(a⁻¹ * x - (extRecipApply binary32Format (ExtComplex.ofComplex a)
          (ExtComplex.ofComplex x)).toComplex).im| ≤
        gammaConst 2 (unitRoundoff binary32Format.precision) * |(a⁻¹ * x).im| ∧
      ‖a⁻¹ * x - (extRecipApply binary32Format (ExtComplex.ofComplex a)
          (ExtComplex.ofComplex x)).toComplex‖ ≤
        gammaConst 2 (unitRoundoff binary32Format.precision) * ‖a⁻¹ * x‖ := by
  obtain ⟨hsafe, hbound⟩ := binary32_two_safe_and_half_bound
  exact case1_ieee_safe_error_and_opCount binary32Format (by simp [binary32Format_def]) n rfl
    hsafe (Or.inr hbound) (Or.inr hbound)

/-- Concrete `binary32Format` non-vacuity witness for `case2_ieee_safe_error_and_opCount`. -/
theorem case2_ieee_safe_witness (n : ℕ) :
    let a : ℂ := ⟨0, 2⟩; let x : ℂ := ⟨1, 1⟩
    classifyBranch binary32Format (ExtComplex.ofComplex a) = .case2Safe ∧
      extRecipScaleOpCount binary32Format (ExtComplex.ofComplex a) n = 2 * n ∧
      |(a⁻¹ * x - (extRecipApply binary32Format (ExtComplex.ofComplex a)
          (ExtComplex.ofComplex x)).toComplex).re| ≤
        gammaConst 2 (unitRoundoff binary32Format.precision) * |(a⁻¹ * x).re| ∧
      |(a⁻¹ * x - (extRecipApply binary32Format (ExtComplex.ofComplex a)
          (ExtComplex.ofComplex x)).toComplex).im| ≤
        gammaConst 2 (unitRoundoff binary32Format.precision) * |(a⁻¹ * x).im| ∧
      ‖a⁻¹ * x - (extRecipApply binary32Format (ExtComplex.ofComplex a)
          (ExtComplex.ofComplex x)).toComplex‖ ≤
        gammaConst 2 (unitRoundoff binary32Format.precision) * ‖a⁻¹ * x‖ := by
  obtain ⟨hsafe, hbound⟩ := binary32_two_safe_and_half_bound
  exact case2_ieee_safe_error_and_opCount binary32Format (by simp [binary32Format_def]) n rfl
    hsafe (Or.inr hbound) (Or.inr hbound)

end Binary32CounterexamplesAndWitnesses

end Papers.arxiv_2311_05736
