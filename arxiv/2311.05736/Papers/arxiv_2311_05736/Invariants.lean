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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normal-Input Case 3 Safe-Range and Case 3(c)(iii) Algorithm Invariants

Formalization of Section 2 normal-input Case 3 invariants from Weslley da Silva Pereira,
*"An algorithm for scaling vectors by the reciprocal of a complex number"* (`arXiv:2311.05736`),
proved in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `extComplexMul_scaled_finite_and_noNaN`: finiteness and NaN-freedom of `smallestNormal`-scaled
  reciprocal complex multiplication when `|wr|, |wi| ≤ invSmallestNormal fmt`.
- `normal_case3_ge_one`: for normal IEEE-754 inputs (`smallestNormal fmt ≤ |ar|, |ai|`) with
  `1 ≤ fmt.fracBits` and `(fmt.precision : ℤ) + 1 ≤ -2 * fmt.minNormalExponent`, `|ar|, |ai| < 1`
  forces `.case3a` (so `.case3cii` and `.case3ciii` require `1 ≤ |ar| ∨ 1 ≤ |ai|`).
- `recipScalar_case3ciii_finite_nonzero`: in Case 3(c)(iii) on normal IEEE-754 inputs,
  `smallestNormal fmt * extUr` and `smallestNormal fmt * extUi` lie in `inSafeRange fmt`, both
  reciprocal scalar components are finite and normal nonzero
  (`smallestNormal fmt ≤ |·| ≤ invSmallestNormal fmt`), and `extRecipApply` is NaN-free on all
  finite IEEE-754 `z` and finite on `|z.re|, |z.im| ≤ largestFinite fmt / 4` and `z = 1`.

See `Papers.«arxiv-2311.05736».NonFlushInvariants` for Case 3(b), Case 3(c)(ii), and the
unscaled flush-to-zero counterexample (`main.tex:133`), and
`Papers.«arxiv-2311.05736».SubnormalAccuracy` for subnormal accuracy analysis (`main.tex:134`).

## Source correspondence

- `main.tex` (Section 2, lines 122–133, `arXiv:2311.05736`).

## Formalization notes

- Normal-input Case 3(c)(iii) component of the repair for Note 3 (Section 2, lines 131–132)
  in `Papers/arxiv-2311.05736/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2311_05736

open FloatingPoint

section Case3Invariants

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

private lemma rnFormat_finite_lt_overflowThreshold (fmt : BinaryFormat) {x y : ℝ}
    (h : rnFormat fmt x = .finite y) : |x| < overflowThreshold fmt := by
  by_contra hge; push Not at hge
  rw [rnFormat_eq_inf_of_overflowThreshold_le fmt hge] at h; cases h

private lemma rnFormat_eq_finite_of_lt_overflowThreshold (fmt : BinaryFormat) {x : ℝ}
    (h : |x| < overflowThreshold fmt) : ∃ y : ℝ, rnFormat fmt x = .finite y := by
  rw [rnFormat_def, ite_eq_right (not_le.mpr h)]
  split_ifs <;> exact ⟨_, rfl⟩

private lemma abs_rnBinade_eq_rnBinade_abs (fmt : BinaryFormat) (x : ℝ) :
    |rnBinade fmt.precision x| = rnBinade fmt.precision |x| := by
  have hp1 : 1 ≤ fmt.precision := fmt.one_le_precision
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0, abs_of_nonneg (by simpa [rnBinade_zero] using rnBinade_mono hp1 h0)]
  · have hle : rnBinade fmt.precision x ≤ 0 := by
      simpa [rnBinade_zero] using rnBinade_mono hp1 h0
    rw [abs_of_nonpos hle, ← rnBinade_neg, abs_of_nonpos h0]

private lemma rnFormat_abs_le_of_bound (fmt : BinaryFormat) (hExp : 2 ≤ fmt.expBits) {B x y : ℝ}
    (hB_fp : IsFiniteBinaryFloat fmt B) (hB_sf : smallestNormal fmt ≤ B) (hx : |x| ≤ B)
    (hy : rnFormat fmt x = .finite y) : |y| ≤ B := by
  have hp1 : 1 ≤ fmt.precision := fmt.one_le_precision
  have hB_bin := isBinaryFloat_of_isFiniteBinaryFloat hB_fp
  have hlt := rnFormat_finite_lt_overflowThreshold fmt hy
  by_cases hsub : |x| < smallestNormal fmt
  · rw [rnFormat_eq_finite_subnormal fmt hExp hsub] at hy; injection hy with hy_eq; subst hy_eq
    have hdiv : |x| / smallestSubnormal fmt < (2 : ℝ) ^ fmt.fracBits := by
      rw [div_lt_iff₀ (smallestSubnormal_pos fmt), pow_fracBits_mul_smallestSubnormal]
      exact hsub
    have hdiv_le : |x / smallestSubnormal fmt| ≤ ((2 ^ fmt.fracBits : ℤ) : ℝ) := by
      rw [abs_div, abs_of_pos (smallestSubnormal_pos fmt)]; push_cast; exact hdiv.le
    have hre_abs : |(roundEven (x / smallestSubnormal fmt) : ℝ)| ≤ (2 : ℝ) ^ fmt.fracBits := by
      rcases le_total 0 (x / smallestSubnormal fmt) with hnn | hneg
      · have h0 : (0 : ℤ) ≤ roundEven (x / smallestSubnormal fmt) := by
          simpa [roundEven_zero] using roundEven_mono hnn
        have h1 : roundEven (x / smallestSubnormal fmt) ≤ (2 ^ fmt.fracBits : ℤ) := by
          rw [abs_of_nonneg hnn] at hdiv_le
          have hm := roundEven_mono hdiv_le
          rwa [roundEven_intCast] at hm
        rw [abs_of_nonneg (by exact_mod_cast h0)]; exact_mod_cast h1
      · have h0 : roundEven (x / smallestSubnormal fmt) ≤ 0 := by
          simpa [roundEven_zero] using roundEven_mono hneg
        have h1 : -((2 ^ fmt.fracBits : ℤ)) ≤ roundEven (x / smallestSubnormal fmt) := by
          rw [abs_of_nonpos hneg] at hdiv_le
          have hm := roundEven_mono
            (by linarith : -((2 ^ fmt.fracBits : ℤ) : ℝ) ≤ x / smallestSubnormal fmt)
          rwa [← Int.cast_neg, roundEven_intCast] at hm
        rw [abs_of_nonpos (by exact_mod_cast h0)]
        exact_mod_cast (by omega : _ ≤ (2 ^ fmt.fracBits : ℤ))
    rw [abs_mul, abs_of_pos (smallestSubnormal_pos fmt)]
    calc |(roundEven (x / smallestSubnormal fmt) : ℝ)| * smallestSubnormal fmt
        ≤ (2 : ℝ) ^ fmt.fracBits * smallestSubnormal fmt :=
          mul_le_mul_of_nonneg_right hre_abs (smallestSubnormal_pos fmt).le
      _ = smallestNormal fmt := pow_fracBits_mul_smallestSubnormal fmt
      _ ≤ B := hB_sf
  · rw [rnFormat_eq_finite_rnBinade fmt (not_lt.mp hsub) hlt] at hy
    injection hy with hy_eq; subst hy_eq
    rw [abs_rnBinade_eq_rnBinade_abs]
    calc rnBinade fmt.precision |x| ≤ rnBinade fmt.precision B := rnBinade_mono hp1 hx
      _ = B := rnBinade_eq_self_of_isBinaryFloat hp1 hB_bin

private lemma rnFormat_abs_ge_of_bound (fmt : BinaryFormat) {B x y : ℝ}
    (hB_fp : IsFiniteBinaryFloat fmt B) (hB_sf : smallestNormal fmt ≤ B) (hx : B ≤ |x|)
    (hy : rnFormat fmt x = .finite y) : B ≤ |y| := by
  have hp1 : 1 ≤ fmt.precision := fmt.one_le_precision
  have hB_bin := isBinaryFloat_of_isFiniteBinaryFloat hB_fp
  have hlt := rnFormat_finite_lt_overflowThreshold fmt hy
  rw [rnFormat_eq_finite_rnBinade fmt (le_trans hB_sf hx) hlt] at hy
  injection hy with hy_eq; subst hy_eq
  rw [abs_rnBinade_eq_rnBinade_abs]
  calc B = rnBinade fmt.precision B := (rnBinade_eq_self_of_isBinaryFloat hp1 hB_bin).symm
    _ ≤ rnBinade fmt.precision |x| := rnBinade_mono hp1 hx

private lemma rnFormat_lt_of_lt (fmt : BinaryFormat) {B x y : ℝ}
    (hB_fp : IsFiniteBinaryFloat fmt B) (hB_sf : smallestNormal fmt ≤ B)
    (hy : rnFormat fmt x = .finite y) (hylt : |y| < B) : |x| < B := by
  by_contra hge; push Not at hge
  exact absurd (rnFormat_abs_ge_of_bound fmt hB_fp hB_sf hge hy) (not_le.mpr hylt)

private lemma two_zpow_mul_eq (a b c : ℤ) (h : a + b = c) :
    (2 : ℝ) ^ a * (2 : ℝ) ^ b = (2 : ℝ) ^ c := by rw [← zpow_add₀ (by norm_num), h]

private lemma two_zpow_le (a b : ℤ) (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h

private lemma smallestNormal_mul_largestFinite_lt_invSmallestNormal (fmt : BinaryFormat)
    (hfmt2 : fmt.maxNormalExponent + 2 * fmt.minNormalExponent + 1 ≤ 0) :
    smallestNormal fmt * largestFinite fmt < invSmallestNormal fmt := by
  have hlt := mul_lt_mul_of_pos_left
    (lt_trans (largestFinite_lt_overflowThreshold fmt) (overflowThreshold_lt_zpow fmt))
    (smallestNormal_pos fmt)
  have hpow : smallestNormal fmt * (2 : ℝ) ^ (fmt.maxNormalExponent + 1) ≤
      invSmallestNormal fmt := by
    rw [smallestNormal_def, invSmallestNormal_def,
      two_zpow_mul_eq fmt.minNormalExponent (fmt.maxNormalExponent + 1)
        (fmt.minNormalExponent + fmt.maxNormalExponent + 1) (by ring)]
    exact two_zpow_le (fmt.minNormalExponent + fmt.maxNormalExponent + 1)
      (-fmt.minNormalExponent) (by omega)
  linarith

private lemma invSmallestNormal_le_largestFinite (fmt : BinaryFormat) :
    invSmallestNormal fmt ≤ largestFinite fmt := by
  have hfmt3 : -fmt.minNormalExponent ≤ fmt.maxNormalExponent := by
    rw [fmt.minNormalExponent_eq_one_sub_maxNormalExponent]; omega
  rw [invSmallestNormal_def]
  exact le_trans (two_zpow_le (-fmt.minNormalExponent) fmt.maxNormalExponent hfmt3)
    (zpow_maxNormal_le_largestFinite fmt)

private lemma isFiniteBinaryFloat_zpow_of_bounds (fmt : BinaryFormat) {k : ℤ}
    (hlo : fmt.minNormalExponent ≤ k) (hhi : k ≤ fmt.maxNormalExponent) :
    IsFiniteBinaryFloat fmt ((2 : ℝ) ^ k) := by
  rw [isFiniteBinaryFloat_iff]
  refine Or.inr (Or.inl ⟨k, (2 ^ fmt.fracBits : ℤ), hlo, hhi, by simp, ?_, ?_⟩)
  · simpa using Nat.pow_lt_pow_right (by norm_num : 1 < 2) (Nat.lt_succ_self fmt.fracBits)
  · push_cast; rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring

private lemma extUr_unpack_finite (fmt : BinaryFormat) {ar ai u : ℝ} (har : ar ≠ 0)
    (hu : extUr fmt (.finite ar) (.finite ai) = .finite u) :
    ∃ q r : ℝ, extDiv fmt (.finite ai) (.finite ar) = .finite q ∧
      extMul fmt (.finite ai) (.finite q) = .finite r ∧
      rnFormat fmt (ar + r) = .finite u ∧
      0 ≤ (ai / ar) * q ∧ 0 ≤ (ai * q) * r ∧ 0 ≤ ar * r ∧ |ar| ≤ |ar + r| := by
  rw [extUr_def, extDiv_finite_finite_of_ne_zero fmt ai har] at hu
  cases hq : rnFormat fmt (ai / ar) with
  | nan => exact absurd hq (rnFormat_ne_nan fmt _)
  | inf s =>
    have hai : ai ≠ 0 := by
      intro h0; rw [h0, zero_div, rnFormat_zero] at hq; cases hq
    rw [hq, extMul_finite_inf, ite_eq_right hai, extAdd_finite_inf] at hu; cases hu
  | finite q =>
    have hq_sign : 0 ≤ (ai / ar) * q := rnFormat_mul_same_sign fmt hq
    have harq_sign : 0 ≤ ar * (ai * q) := by
      rw [show ar * (ai * q) = ar ^ 2 * ((ai / ar) * q) by field_simp]
      exact mul_nonneg (sq_nonneg ar) hq_sign
    rw [hq, extMul_finite_finite] at hu
    cases hm : rnFormat fmt (ai * q) with
    | nan => exact absurd hm (rnFormat_ne_nan fmt _)
    | inf s => rw [hm, extAdd_finite_inf] at hu; cases hu
    | finite r =>
      have hm_sign : 0 ≤ (ai * q) * r := rnFormat_mul_same_sign fmt hm
      have hr_sign : 0 ≤ ar * r := by
        by_cases h0 : ai * q = 0
        · rw [h0, rnFormat_zero] at hm; injection hm with hr; subst hr; simp
        · have hprod : 0 ≤ (ar * r) * (ai * q) ^ 2 := by
            rw [show (ar * r) * (ai * q) ^ 2 = (ar * (ai * q)) * ((ai * q) * r) by ring]
            exact mul_nonneg harq_sign hm_sign
          exact nonneg_of_mul_nonneg_left hprod (sq_pos_of_ne_zero h0)
      have har_le : |ar| ≤ |ar + r| := by
        have hsq : |ar| ^ 2 ≤ |ar + r| ^ 2 := by rw [sq_abs, sq_abs]; nlinarith [sq_nonneg r]
        exact sq_le_sq.mp (by simpa [sq_abs] using hsq)
      rw [hm, extAdd_finite_finite] at hu
      exact ⟨q, r, extDiv_finite_finite_of_ne_zero fmt ai har ▸ hq,
        extMul_finite_finite fmt ai q ▸ hm, hu, hq_sign, hm_sign, hr_sign, har_le⟩

private lemma extMul_smallestNormal_isFiniteBinaryFloat_abs_le (fmt : BinaryFormat)
    (hExp : 2 ≤ fmt.expBits)
    (hmax : smallestNormal fmt * largestFinite fmt ≤ largestFinite fmt)
    {x : ℝ} (hx_fp : IsFiniteBinaryFloat fmt x) (hx_bnd : |x| ≤ largestFinite fmt) :
    ∃ s : ℝ, extMul fmt (.finite (smallestNormal fmt)) (.finite x) = .finite s ∧
      |s| ≤ smallestNormal fmt * largestFinite fmt := by
  have hsf_pos := smallestNormal_pos fmt
  have hlt : |smallestNormal fmt * x| < overflowThreshold fmt := by
    rw [abs_mul, abs_of_pos hsf_pos]
    exact lt_of_le_of_lt (le_trans (mul_le_mul_of_nonneg_left hx_bnd hsf_pos.le) hmax)
      (largestFinite_lt_overflowThreshold fmt)
  obtain ⟨s, hs⟩ := rnFormat_eq_finite_of_lt_overflowThreshold fmt hlt
  have hs_abs : |s| ≤ smallestNormal fmt * largestFinite fmt := by
    by_cases hsub : |x| < 1
    · have hsub2 : |smallestNormal fmt * x| < smallestNormal fmt := by
        rw [abs_mul, abs_of_pos hsf_pos]; exact mul_lt_of_lt_one_right hsf_pos hsub
      have hs_le := rnFormat_abs_le_of_bound fmt hExp (isFiniteBinaryFloat_smallestNormal hExp)
        le_rfl hsub2.le hs
      calc |s| ≤ smallestNormal fmt := hs_le
        _ ≤ smallestNormal fmt * largestFinite fmt :=
          le_mul_of_one_le_right hsf_pos.le (one_lt_largestFinite hExp).le
    · have hx1 : 1 ≤ |x| := not_lt.mp hsub
      have hprod_lo : smallestNormal fmt ≤ |smallestNormal fmt * x| := by
        rw [abs_mul, abs_of_pos hsf_pos]; exact le_mul_of_one_le_right hsf_pos.le hx1
      have hprod_hi : |smallestNormal fmt * x| ≤ largestFinite fmt := by
        rw [abs_mul, abs_of_pos hsf_pos]
        exact le_trans (mul_le_mul_of_nonneg_left hx_bnd hsf_pos.le) hmax
      have hsf_x_fp : IsFiniteBinaryFloat fmt (smallestNormal fmt * x) := by
        rw [mul_comm, smallestNormal_def]
        exact isFiniteBinaryFloat_mul_zpow_two_of_bounds fmt.minNormalExponent hx_fp
          (by simpa [mul_comm, smallestNormal_def] using hprod_lo)
          (by simpa [mul_comm, smallestNormal_def] using hprod_hi)
      have hs_eq : rnFormat fmt (smallestNormal fmt * x) = .finite (smallestNormal fmt * x) :=
        (rnFormat_eq_finite_self_iff fmt hExp _).mpr hsf_x_fp
      rw [hs_eq] at hs; injection hs with hseq; subst hseq
      rw [abs_mul, abs_of_pos hsf_pos]
      exact mul_le_mul_of_nonneg_left hx_bnd hsf_pos.le
  exact ⟨s, by simpa using hs, hs_abs⟩

private lemma extComplexMul_noNaN_of_scaled (fmt : BinaryFormat) (hExp : 2 ≤ fmt.expBits)
    (hmax : smallestNormal fmt * largestFinite fmt ≤ largestFinite fmt) {wr wi : ℝ}
    (hwr : |wr| ≤ invSmallestNormal fmt) (hwi : |wi| ≤ invSmallestNormal fmt)
    {z : ExtComplex} (hz_fin : z.isFinite = true)
    (hzr_fp : IsFiniteBinaryFloat fmt z.re.toReal)
    (hzi_fp : IsFiniteBinaryFloat fmt z.im.toReal) :
    (extComplexMul fmt ⟨.finite wr, .finite wi⟩
      (extRealComplexMul fmt (.finite (smallestNormal fmt)) z)).hasNaN = false := by
  obtain ⟨zr, hzr_eq⟩ : ∃ zr : ℝ, z.re = .finite zr := by
    cases h : z.re with
    | finite x => exact ⟨x, rfl⟩
    | _ => simp [ExtComplex.isFinite_def, h] at hz_fin
  obtain ⟨zi, hzi_eq⟩ : ∃ zi : ℝ, z.im = .finite zi := by
    cases h : z.im with
    | finite x => exact ⟨x, rfl⟩
    | _ => simp [ExtComplex.isFinite_def, h] at hz_fin
  have hzr_bnd : |zr| ≤ largestFinite fmt := by
    rw [hzr_eq, ExtFloat.toReal_finite] at hzr_fp
    exact abs_le_largestFinite_of_isFiniteBinaryFloat hzr_fp
  have hzi_bnd : |zi| ≤ largestFinite fmt := by
    rw [hzi_eq, ExtFloat.toReal_finite] at hzi_fp
    exact abs_le_largestFinite_of_isFiniteBinaryFloat hzi_fp
  obtain ⟨sr, hsr_eq, hsr_bnd⟩ := extMul_smallestNormal_isFiniteBinaryFloat_abs_le fmt hExp hmax
    (by simpa [hzr_eq] using hzr_fp) hzr_bnd
  obtain ⟨si, hsi_eq, hsi_bnd⟩ := extMul_smallestNormal_isFiniteBinaryFloat_abs_le fmt hExp hmax
    (by simpa [hzi_eq] using hzi_fp) hzi_bnd
  have hmul_fin : ∀ a b : ℝ,
      |a| ≤ invSmallestNormal fmt → |b| ≤ smallestNormal fmt * largestFinite fmt →
      ∃ p : ℝ, extMul fmt (.finite a) (.finite b) = .finite p := by
    intro a b ha hb
    have hprod : |a * b| ≤ largestFinite fmt := by
      rw [abs_mul]
      calc |a| * |b| ≤ invSmallestNormal fmt * (smallestNormal fmt * largestFinite fmt) :=
            mul_le_mul ha hb (abs_nonneg _) (invSmallestNormal_pos fmt).le
        _ = (smallestNormal fmt * invSmallestNormal fmt) * largestFinite fmt := by ring
        _ = largestFinite fmt := by rw [smallestNormal_mul_invSmallestNormal, one_mul]
    obtain ⟨p, hp⟩ := rnFormat_eq_finite_of_lt_overflowThreshold fmt
      (lt_of_le_of_lt hprod (largestFinite_lt_overflowThreshold fmt))
    exact ⟨p, by simpa using hp⟩
  obtain ⟨p1, hp1⟩ := hmul_fin wr sr hwr hsr_bnd
  obtain ⟨p2, hp2⟩ := hmul_fin wi si hwi hsi_bnd
  obtain ⟨p3, hp3⟩ := hmul_fin wr si hwr hsi_bnd
  obtain ⟨p4, hp4⟩ := hmul_fin wi sr hwi hsr_bnd
  have hsc : extRealComplexMul fmt (.finite (smallestNormal fmt)) z = ⟨.finite sr, .finite si⟩ := by
    rw [extRealComplexMul_def, hzr_eq, hzi_eq, hsr_eq, hsi_eq]
  rw [hsc, ExtComplex.hasNaN_def, extComplexMul_re, extComplexMul_im, hp1, hp2, hp3, hp4,
    extSub_finite_finite, extAdd_finite_finite]
  cases hre : rnFormat fmt (p1 - p2) with
  | nan => exact absurd hre (rnFormat_ne_nan fmt _)
  | inf _ =>
    cases him : rnFormat fmt (p3 + p4) with
    | nan => exact absurd him (rnFormat_ne_nan fmt _)
    | inf _ => simp
    | finite _ => simp
  | finite _ =>
    cases him : rnFormat fmt (p3 + p4) with
    | nan => exact absurd him (rnFormat_ne_nan fmt _)
    | inf _ => simp
    | finite _ => simp

private lemma extComplexMul_finite_of_scaled_quarter (fmt : BinaryFormat) (hFrac : 1 ≤ fmt.fracBits)
    (hfmt1 : (fmt.precision : ℤ) + 1 ≤ -2 * fmt.minNormalExponent)
    (hfmt2 : fmt.maxNormalExponent + 2 * fmt.minNormalExponent + 1 ≤ 0)
    {wr wi : ℝ} (hwr : |wr| ≤ invSmallestNormal fmt) (hwi : |wi| ≤ invSmallestNormal fmt)
    {z : ExtComplex} (hz_fin : z.isFinite = true)
    (hzr : |z.re.toReal| ≤ largestFinite fmt / 4)
    (hzi : |z.im.toReal| ≤ largestFinite fmt / 4) :
    let r := extComplexMul fmt ⟨.finite wr, .finite wi⟩
      (extRealComplexMul fmt (.finite (smallestNormal fmt)) z)
    r.isFinite = true ∧ r.hasNaN = false ∧ r.hasInf = false := by
  have hp2 : 2 ≤ fmt.precision := by rw [BinaryFormat.precision_def]; omega
  have hemin2 : fmt.minNormalExponent ≤ -2 := by omega
  have hExp : 2 ≤ fmt.expBits := two_le_expBits_of_minNormal_le_neg_one (by omega)
  have hfmt3 : -fmt.minNormalExponent ≤ fmt.maxNormalExponent := by
    rw [fmt.minNormalExponent_eq_one_sub_maxNormalExponent]; omega
  obtain ⟨zr, hzr_eq⟩ : ∃ zr : ℝ, z.re = .finite zr := by
    cases h : z.re with
    | finite x => exact ⟨x, rfl⟩
    | _ => simp [ExtComplex.isFinite_def, h] at hz_fin
  obtain ⟨zi, hzi_eq⟩ : ∃ zi : ℝ, z.im = .finite zi := by
    cases h : z.im with
    | finite x => exact ⟨x, rfl⟩
    | _ => simp [ExtComplex.isFinite_def, h] at hz_fin
  rw [hzr_eq, ExtFloat.toReal_finite] at hzr
  rw [hzi_eq, ExtFloat.toReal_finite] at hzi
  have hu : unitRoundoff fmt.precision ≤ 1 / 4 := by
    rw [unitRoundoff_def]
    calc (2 : ℝ) ^ (-(fmt.precision : ℤ)) ≤ (2 : ℝ) ^ (-2 : ℤ) :=
          two_zpow_le _ (-2) (by omega)
      _ = 1 / 4 := by norm_num
  have h4 : 4 ≤ largestFinite fmt := by
    have he2 : 2 ≤ fmt.maxNormalExponent := by omega
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
      _ ≤ (2 : ℝ) ^ fmt.maxNormalExponent := two_zpow_le 2 fmt.maxNormalExponent he2
      _ ≤ largestFinite fmt := zpow_maxNormal_le_largestFinite fmt
  have hmax_pos : 0 < largestFinite fmt := by linarith
  have hsf_q_nn : 0 ≤ smallestNormal fmt * (largestFinite fmt / 4) :=
    mul_nonneg (smallestNormal_pos fmt).le (by linarith)
  have hmax_lt_inv : smallestNormal fmt * largestFinite fmt < invSmallestNormal fmt :=
    smallestNormal_mul_largestFinite_lt_invSmallestNormal fmt hfmt2
  have hinv_ov := invSmallestNormal_lt_overflowThreshold fmt
  have hsc_comp : ∀ t : ℝ, |t| ≤ largestFinite fmt / 4 →
      ∃ s : ℝ, extMul fmt (.finite (smallestNormal fmt)) (.finite t) = .finite s ∧
        |s| ≤ (5 / 4 : ℝ) * (smallestNormal fmt * (largestFinite fmt / 4)) := fun t ht ↦ by
    have hprod_le : |smallestNormal fmt * t| ≤ smallestNormal fmt * (largestFinite fmt / 4) := by
      rw [abs_mul, abs_of_pos (smallestNormal_pos fmt)]
      exact mul_le_mul_of_nonneg_left ht (smallestNormal_pos fmt).le
    have hlt_ov : |smallestNormal fmt * t| < overflowThreshold fmt := by
      have h0 : 0 < smallestNormal fmt * largestFinite fmt :=
        mul_pos (smallestNormal_pos fmt) hmax_pos
      linarith
    obtain ⟨s, hs⟩ := rnFormat_eq_finite_of_lt_overflowThreshold fmt hlt_ov
    have hs_bnd : |s| ≤ (5 / 4 : ℝ) * (smallestNormal fmt * (largestFinite fmt / 4)) := by
      by_cases hsub : |smallestNormal fmt * t| < smallestNormal fmt
      · have hs_le := rnFormat_abs_le_of_bound fmt hExp (isFiniteBinaryFloat_smallestNormal hExp)
          le_rfl hsub.le hs
        calc |s| ≤ smallestNormal fmt := hs_le
          _ = smallestNormal fmt * (4 / 4) := by ring
          _ ≤ smallestNormal fmt * (largestFinite fmt / 4) :=
              mul_le_mul_of_nonneg_left (by linarith) (smallestNormal_pos fmt).le
          _ ≤ (5 / 4 : ℝ) * (smallestNormal fmt * (largestFinite fmt / 4)) :=
              le_mul_of_one_le_left hsf_q_nn (by norm_num)
      · obtain ⟨s', hs', hrnd⟩ := isFloatRound_rnFormat_normal fmt (not_lt.mp hsub) hlt_ov
        rw [hs] at hs'; injection hs' with hseq; subst hseq
        obtain ⟨δ, hδ, hval⟩ := (isFloatRound_iff _ _ _).mp hrnd
        rw [formatUnitRoundoff_def] at hδ
        have h1δ : |1 + δ| ≤ 5 / 4 := by
          calc |1 + δ| ≤ 1 + |δ| := by simpa using abs_add_le 1 δ
            _ ≤ 1 + unitRoundoff fmt.precision := by linarith
            _ ≤ 5 / 4 := by linarith
        rw [hval, abs_mul]
        calc |smallestNormal fmt * t| * |1 + δ|
            ≤ (smallestNormal fmt * (largestFinite fmt / 4)) * (5 / 4) :=
              mul_le_mul hprod_le h1δ (abs_nonneg _) hsf_q_nn
          _ = (5 / 4 : ℝ) * (smallestNormal fmt * (largestFinite fmt / 4)) := by ring
    exact ⟨s, by simpa using hs, hs_bnd⟩
  obtain ⟨sr, hsr_eq, hsr_bnd⟩ := hsc_comp zr hzr
  obtain ⟨si, hsi_eq, hsi_bnd⟩ := hsc_comp zi hzi
  have hmul_fin : ∀ a b : ℝ, |a| ≤ invSmallestNormal fmt →
      |b| ≤ (5 / 4 : ℝ) * (smallestNormal fmt * (largestFinite fmt / 4)) →
      ∃ p : ℝ, extMul fmt (.finite a) (.finite b) = .finite p ∧
        |p| ≤ largestFinite fmt / 2 := by
    intro a b ha hb
    have hab : |a * b| ≤ (5 / 4 : ℝ) * (largestFinite fmt / 4) := by
      rw [abs_mul]
      calc |a| * |b|
          ≤ invSmallestNormal fmt *
              ((5 / 4 : ℝ) * (smallestNormal fmt * (largestFinite fmt / 4))) :=
            mul_le_mul ha hb (abs_nonneg _) (invSmallestNormal_pos fmt).le
        _ = (5 / 4 : ℝ) *
              ((smallestNormal fmt * invSmallestNormal fmt) * (largestFinite fmt / 4)) := by ring
        _ = (5 / 4 : ℝ) * (largestFinite fmt / 4) := by
            rw [smallestNormal_mul_invSmallestNormal, one_mul]
    have hlt_ov : |a * b| < overflowThreshold fmt :=
      lt_of_le_of_lt (by linarith) (largestFinite_lt_overflowThreshold fmt)
    obtain ⟨p, hp⟩ := rnFormat_eq_finite_of_lt_overflowThreshold fmt hlt_ov
    have hp_bnd : |p| ≤ largestFinite fmt / 2 := by
      by_cases hsub : |a * b| < smallestNormal fmt
      · have hp_le := rnFormat_abs_le_of_bound fmt hExp (isFiniteBinaryFloat_smallestNormal hExp)
          le_rfl hsub.le hp
        have hsf_le : smallestNormal fmt ≤ 1 := smallestNormal_le_one hExp
        linarith
      · obtain ⟨p', hp', hrnd⟩ := isFloatRound_rnFormat_normal fmt (not_lt.mp hsub) hlt_ov
        rw [hp] at hp'; injection hp' with hpeq; subst hpeq
        obtain ⟨δ, hδ, hval⟩ := (isFloatRound_iff _ _ _).mp hrnd
        rw [formatUnitRoundoff_def] at hδ
        have h1δ : |1 + δ| ≤ 5 / 4 := by
          calc |1 + δ| ≤ 1 + |δ| := by simpa using abs_add_le 1 δ
            _ ≤ 1 + unitRoundoff fmt.precision := by linarith
            _ ≤ 5 / 4 := by linarith
        rw [hval, abs_mul]
        calc |a * b| * |1 + δ| ≤ ((5 / 4 : ℝ) * (largestFinite fmt / 4)) * (5 / 4) :=
              mul_le_mul hab h1δ (abs_nonneg _) (by linarith)
          _ ≤ largestFinite fmt / 2 := by linarith
    exact ⟨p, by simpa using hp, hp_bnd⟩
  obtain ⟨p1, hp1, hb1⟩ := hmul_fin wr sr hwr hsr_bnd
  obtain ⟨p2, hp2, hb2⟩ := hmul_fin wi si hwi hsi_bnd
  obtain ⟨p3, hp3, hb3⟩ := hmul_fin wr si hwr hsi_bnd
  obtain ⟨p4, hp4, hb4⟩ := hmul_fin wi sr hwi hsr_bnd
  have hre_ov : |p1 - p2| < overflowThreshold fmt :=
    lt_of_le_of_lt (le_trans (abs_sub p1 p2) (by linarith))
      (largestFinite_lt_overflowThreshold fmt)
  have him_ov : |p3 + p4| < overflowThreshold fmt :=
    lt_of_le_of_lt (le_trans (abs_add_le p3 p4) (by linarith))
      (largestFinite_lt_overflowThreshold fmt)
  obtain ⟨re_val, hre⟩ := rnFormat_eq_finite_of_lt_overflowThreshold fmt hre_ov
  obtain ⟨im_val, him⟩ := rnFormat_eq_finite_of_lt_overflowThreshold fmt him_ov
  have hsc : extRealComplexMul fmt (.finite (smallestNormal fmt)) z = ⟨.finite sr, .finite si⟩ := by
    rw [extRealComplexMul_def, hzr_eq, hzi_eq, hsr_eq, hsi_eq]
  dsimp only
  simp [hsc, extComplexMul_def, hp1, hp2, hp3, hp4, hre, him]

private lemma extComplexMul_one_finite_of_scaled (fmt : BinaryFormat) (hExp : 2 ≤ fmt.expBits)
    {wr wi : ℝ} (hwr : |wr| ≤ invSmallestNormal fmt) (hwi : |wi| ≤ invSmallestNormal fmt) :
    let r := extComplexMul fmt ⟨.finite wr, .finite wi⟩
      (extRealComplexMul fmt (.finite (smallestNormal fmt)) (ExtComplex.ofComplex 1))
    r.isFinite = true ∧ r.hasNaN = false ∧ r.hasInf = false := by
  have hsf_1 : extMul fmt (.finite (smallestNormal fmt)) (.finite 1) =
      .finite (smallestNormal fmt) := by
    rw [extMul_finite_finite, mul_one,
      (rnFormat_eq_finite_self_iff fmt hExp _).mpr (isFiniteBinaryFloat_smallestNormal hExp)]
  have hsf_0 : extMul fmt (.finite (smallestNormal fmt)) (.finite 0) = .finite 0 := by
    rw [extMul_finite_finite, mul_zero, rnFormat_zero]
  have hmul_bnd : ∀ w : ℝ, |w| ≤ invSmallestNormal fmt →
      ∃ p : ℝ, extMul fmt (.finite w) (.finite (smallestNormal fmt)) = .finite p ∧ |p| ≤ 1 :=
    fun w hw ↦ by
      have hsf_pos := smallestNormal_pos fmt
      have hprod : |w * smallestNormal fmt| ≤ 1 := by
        rw [abs_mul, abs_of_pos hsf_pos]
        calc |w| * smallestNormal fmt ≤ invSmallestNormal fmt * smallestNormal fmt :=
              mul_le_mul_of_nonneg_right hw hsf_pos.le
          _ = 1 := by rw [mul_comm, smallestNormal_mul_invSmallestNormal]
      have hlt := lt_of_le_of_lt hprod
        (lt_trans (one_lt_largestFinite hExp) (largestFinite_lt_overflowThreshold fmt))
      obtain ⟨p, hp⟩ := rnFormat_eq_finite_of_lt_overflowThreshold fmt hlt
      exact ⟨p, by simpa using hp,
        rnFormat_abs_le_of_bound fmt hExp (isFiniteBinaryFloat_one hExp)
          (smallestNormal_le_one hExp) hprod hp⟩
  obtain ⟨pr, hpr, _⟩ := hmul_bnd wr hwr
  obtain ⟨pi, hpi, _⟩ := hmul_bnd wi hwi
  have hmul_0 : ∀ w : ℝ, extMul fmt (.finite w) (.finite 0) = .finite 0 := fun w ↦ by
    rw [extMul_finite_finite, mul_zero, rnFormat_zero]
  have hrn_r : rnFormat fmt pr = .finite pr := (rnFormat_eq_finite_self_iff fmt hExp pr).mpr
    (isFiniteBinaryFloat_of_rnFormat_eq_finite hExp (by simpa [extMul_finite_finite] using hpr))
  have hrn_i : rnFormat fmt pi = .finite pi := (rnFormat_eq_finite_self_iff fmt hExp pi).mpr
    (isFiniteBinaryFloat_of_rnFormat_eq_finite hExp (by simpa [extMul_finite_finite] using hpi))
  have hsc : extRealComplexMul fmt (.finite (smallestNormal fmt)) (ExtComplex.ofComplex 1) =
      ⟨.finite (smallestNormal fmt), .finite 0⟩ := by
    simp [extRealComplexMul_def, hsf_1, hsf_0]
  dsimp only
  simp [hsc, extComplexMul_def, hpr, hpi, hmul_0, hrn_r, hrn_i]

/-- Finiteness and NaN-freedom of `smallestNormal`-scaled reciprocal multiplication
`extComplexMul fmt ⟨.finite wr, .finite wi⟩` applied to
`extRealComplexMul fmt (.finite (smallestNormal fmt)) z` whenever `1 ≤ fmt.fracBits`,
`|wr|, |wi| ≤ invSmallestNormal fmt`, `(fmt.precision : ℤ) + 1 ≤ -2 * fmt.minNormalExponent`, and
`fmt.maxNormalExponent + 2 * fmt.minNormalExponent + 1 ≤ 0`. -/
theorem extComplexMul_scaled_finite_and_noNaN (fmt : BinaryFormat) (hFrac : 1 ≤ fmt.fracBits)
    (hfmt1 : (fmt.precision : ℤ) + 1 ≤ -2 * fmt.minNormalExponent)
    (hfmt2 : fmt.maxNormalExponent + 2 * fmt.minNormalExponent + 1 ≤ 0)
    {wr wi : ℝ} (hwr : |wr| ≤ invSmallestNormal fmt) (hwi : |wi| ≤ invSmallestNormal fmt) :
    (∀ z : ExtComplex, z.isFinite = true → IsFiniteBinaryFloat fmt z.re.toReal →
        IsFiniteBinaryFloat fmt z.im.toReal →
        (extComplexMul fmt ⟨.finite wr, .finite wi⟩
          (extRealComplexMul fmt (.finite (smallestNormal fmt)) z)).hasNaN = false) ∧
      (∀ z : ExtComplex, z.isFinite = true → |z.re.toReal| ≤ largestFinite fmt / 4 →
        |z.im.toReal| ≤ largestFinite fmt / 4 →
        let r := extComplexMul fmt ⟨.finite wr, .finite wi⟩
          (extRealComplexMul fmt (.finite (smallestNormal fmt)) z)
        r.isFinite = true ∧ r.hasNaN = false ∧ r.hasInf = false) ∧
      (let r := extComplexMul fmt ⟨.finite wr, .finite wi⟩
          (extRealComplexMul fmt (.finite (smallestNormal fmt)) (ExtComplex.ofComplex 1))
       r.isFinite = true ∧ r.hasNaN = false ∧ r.hasInf = false) := by
  have hp2 : 2 ≤ fmt.precision := by rw [BinaryFormat.precision_def]; omega
  have hExp : 2 ≤ fmt.expBits := two_le_expBits_of_minNormal_le_neg_one (by omega)
  have hmax : smallestNormal fmt * largestFinite fmt ≤ largestFinite fmt :=
    le_trans (smallestNormal_mul_largestFinite_lt_invSmallestNormal fmt hfmt2).le
      (invSmallestNormal_le_largestFinite fmt)
  exact ⟨fun z hz hr hi ↦ extComplexMul_noNaN_of_scaled fmt hExp hmax hwr hwi hz hr hi,
    fun z hz hr hi ↦ extComplexMul_finite_of_scaled_quarter fmt hFrac hfmt1 hfmt2 hwr hwi hz hr hi,
    extComplexMul_one_finite_of_scaled fmt hExp hwr hwi⟩

private lemma abs_le_one_sub_unitRoundoff_of_abs_lt_one {fmt : BinaryFormat} {y : ℝ}
    (hy_fp : IsFiniteBinaryFloat fmt y) (hy_sf : smallestNormal fmt ≤ |y|) (hy_lt : |y| < 1) :
    |y| ≤ 1 - unitRoundoff fmt.precision := by
  have hp1 : 1 ≤ fmt.precision := fmt.one_le_precision
  have hbin : IsBinaryFloat fmt.precision |y| :=
    isBinaryFloat_of_isFiniteBinaryFloat ((isFiniteBinaryFloat_abs_iff fmt y).mpr hy_fp)
  rw [isBinaryFloat_iff] at hbin
  rcases hbin with h0 | ⟨e, m, hlo, hhi, hval⟩
  · linarith [smallestNormal_pos fmt]
  · have hm_pos : (0 : ℝ) < m := by
      have hy_pos : 0 < |y| := lt_of_lt_of_le (smallestNormal_pos fmt) hy_sf
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (e + 1 - (fmt.precision : ℤ)) := by positivity
      exact (mul_pos_iff_of_pos_right hpow_pos).mp (hval ▸ hy_pos)
    have hm_nn : 0 ≤ m := by exact_mod_cast hm_pos.le
    have hm_abs : (m : ℝ) = (m.natAbs : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hm_nn]
    have he_neg : e ≤ -1 := by
      by_contra hge; push Not at hge
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ e := one_le_zpow₀ (by norm_num) hge
      have h2 : (2 : ℝ) ^ (fmt.precision - 1) ≤ (m : ℝ) := by rw [hm_abs]; exact_mod_cast hlo
      have hpow : (2 : ℝ) ^ (fmt.precision - 1) * (2 : ℝ) ^ (e + 1 - (fmt.precision : ℤ)) =
          (2 : ℝ) ^ e := by
        have hp' : ((fmt.precision - 1 : ℕ) : ℤ) = (fmt.precision : ℤ) - 1 := by omega
        rw [← zpow_natCast, hp', ← zpow_add₀ (by norm_num)]; congr 1; ring
      have hy_ge : 1 ≤ |y| := by
        rw [hval]
        calc (1 : ℝ) ≤ (2 : ℝ) ^ e := h1
          _ = (2 : ℝ) ^ (fmt.precision - 1) * (2 : ℝ) ^ (e + 1 - (fmt.precision : ℤ)) := hpow.symm
          _ ≤ (m : ℝ) * (2 : ℝ) ^ (e + 1 - (fmt.precision : ℤ)) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
      linarith
    have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ fmt.precision - 1 := by
      have hhi_z : (m.natAbs : ℤ) < (2 ^ fmt.precision : ℤ) := by exact_mod_cast hhi
      rw [Int.natAbs_of_nonneg hm_nn] at hhi_z
      have hm_le' : m ≤ (2 ^ fmt.precision : ℤ) - 1 := by omega
      exact_mod_cast hm_le'
    have hpow_le : (2 : ℝ) ^ (e + 1 - (fmt.precision : ℤ)) ≤ unitRoundoff fmt.precision := by
      rw [unitRoundoff_def]; exact two_zpow_le _ _ (by omega)
    have hprod_eq : ((2 : ℝ) ^ fmt.precision - 1) * unitRoundoff fmt.precision =
        1 - unitRoundoff fmt.precision := by
      rw [sub_mul, one_mul, unitRoundoff_def, ← zpow_natCast, ← zpow_add₀ (by norm_num),
        add_neg_cancel, zpow_zero]
    rw [hval, ← hprod_eq]
    exact mul_le_mul hm_le hpow_le (by positivity) (by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ fmt.precision := one_le_pow₀ (by norm_num)
      linarith)

private lemma invSmallestNormal_sub_unitRoundoff_isFiniteBinaryFloat (fmt : BinaryFormat)
    (hFrac : 1 ≤ fmt.fracBits) (hemin2 : fmt.minNormalExponent ≤ -2) :
    IsFiniteBinaryFloat fmt ((1 - unitRoundoff fmt.precision) * invSmallestNormal fmt) := by
  have hp_eq : fmt.precision = fmt.fracBits + 1 := BinaryFormat.precision_def fmt
  have hfmt3 : -fmt.minNormalExponent ≤ fmt.maxNormalExponent := by
    rw [fmt.minNormalExponent_eq_one_sub_maxNormalExponent]; omega
  have h2f : 2 ≤ 2 ^ fmt.fracBits :=
    le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hFrac)
  have h2p : 2 ^ fmt.precision = 2 * 2 ^ fmt.fracBits := by rw [hp_eq, pow_succ']
  set m : ℤ := (2 ^ fmt.precision : ℤ) - 1
  have hm_nn : 0 ≤ m := by
    have h4 : (4 : ℤ) ≤ ((2 ^ fmt.precision : ℕ) : ℤ) := by
      exact_mod_cast (by omega : 4 ≤ 2 ^ fmt.precision)
    push_cast at h4; omega
  have hm_abs : m.natAbs = 2 ^ fmt.precision - 1 := by
    have hsub : ((2 ^ fmt.precision - 1 : ℕ) : ℤ) = (2 ^ fmt.precision : ℤ) - 1 := by
      rw [Int.ofNat_sub (by omega)]; simp
    exact_mod_cast (show (m.natAbs : ℤ) = ((2 ^ fmt.precision - 1 : ℕ) : ℤ) by
      rw [Int.natAbs_of_nonneg hm_nn, hsub])
  have hval : (1 - unitRoundoff fmt.precision) * invSmallestNormal fmt =
      (m : ℝ) * (2 : ℝ) ^ ((-fmt.minNormalExponent - 1) - (fmt.fracBits : ℤ)) := by
    dsimp [m]; push_cast
    have hexp : (-fmt.minNormalExponent - 1) - (fmt.fracBits : ℤ) =
        -(fmt.precision : ℤ) - fmt.minNormalExponent := by
      rw [hp_eq]; push_cast; ring
    rw [hexp, unitRoundoff_def, invSmallestNormal_def, sub_mul, one_mul,
      two_zpow_mul_eq (-(fmt.precision : ℤ)) (-fmt.minNormalExponent)
        (-(fmt.precision : ℤ) - fmt.minNormalExponent) (by ring),
      sub_mul, one_mul, ← zpow_natCast,
      two_zpow_mul_eq (fmt.precision : ℤ) (-(fmt.precision : ℤ) - fmt.minNormalExponent)
        (-fmt.minNormalExponent) (by ring)]
  refine Or.inr (Or.inl ⟨-fmt.minNormalExponent - 1, m, by omega, by omega,
    by rw [hm_abs]; omega, by rw [hm_abs]; omega, hval⟩)

/-- For normal IEEE-754 inputs (`smallestNormal fmt ≤ |ar|, |ai|`) with `1 ≤ fmt.fracBits` and
`(fmt.precision : ℤ) + 1 ≤ -2 * fmt.minNormalExponent`, if `|ar| < 1` and `|ai| < 1`, then
`classifyBranch` always selects `.case3a` (hence in `.case3cii` or `.case3ciii`, necessarily
`1 ≤ |ar| ∨ 1 ≤ |ai|`). -/
theorem normal_case3_ge_one (fmt : BinaryFormat) (hFrac : 1 ≤ fmt.fracBits)
    (hfmt1 : (fmt.precision : ℤ) + 1 ≤ -2 * fmt.minNormalExponent) {ar ai : ℝ}
    (har_fp : IsFiniteBinaryFloat fmt ar) (hai_fp : IsFiniteBinaryFloat fmt ai)
    (har_sf : smallestNormal fmt ≤ |ar|) (hai_sf : smallestNormal fmt ≤ |ai|) :
    (|ar| < 1 → |ai| < 1 → classifyBranch fmt (ExtComplex.ofComplex ⟨ar, ai⟩) = .case3a) ∧
      ((classifyBranch fmt (ExtComplex.ofComplex ⟨ar, ai⟩) = .case3cii ∨
        classifyBranch fmt (ExtComplex.ofComplex ⟨ar, ai⟩) = .case3ciii) →
        1 ≤ |ar| ∨ 1 ≤ |ai|) := by
  have hp2 : 2 ≤ fmt.precision := by rw [BinaryFormat.precision_def]; omega
  have hemin2 : fmt.minNormalExponent ≤ -2 := by omega
  have hExp : 2 ≤ fmt.expBits := two_le_expBits_of_minNormal_le_neg_one (by omega)
  have hfmt3 : -fmt.minNormalExponent ≤ fmt.maxNormalExponent := by
    rw [fmt.minNormalExponent_eq_one_sub_maxNormalExponent]; omega
  have hinv_ov := invSmallestNormal_lt_overflowThreshold fmt
  have hinv_fp : IsFiniteBinaryFloat fmt (invSmallestNormal fmt) :=
    isFiniteBinaryFloat_invSmallestNormal hExp
  have hhalf_inv_fp : IsFiniteBinaryFloat fmt (invSmallestNormal fmt / 2) := by
    rw [invSmallestNormal_def, div_eq_mul_inv, ← zpow_neg_one,
      two_zpow_mul_eq (-fmt.minNormalExponent) (-1) (-fmt.minNormalExponent - 1) (by ring)]
    exact isFiniteBinaryFloat_zpow_of_bounds fmt (by omega) (by omega)
  have hhalf_inv_sf : smallestNormal fmt ≤ invSmallestNormal fmt / 2 := by
    rw [smallestNormal_def, invSmallestNormal_def, div_eq_mul_inv, ← zpow_neg_one,
      two_zpow_mul_eq (-fmt.minNormalExponent) (-1) (-fmt.minNormalExponent - 1) (by ring)]
    exact two_zpow_le fmt.minNormalExponent (-fmt.minNormalExponent - 1) (by omega)
  have htwo_le_half_inv : 2 ≤ invSmallestNormal fmt / 2 := by
    rw [invSmallestNormal_def, div_eq_mul_inv, ← zpow_neg_one,
      two_zpow_mul_eq (-fmt.minNormalExponent) (-1) (-fmt.minNormalExponent - 1) (by ring)]
    simpa [zpow_one] using two_zpow_le 1 (-fmt.minNormalExponent - 1) (by omega)
  have hus_inv_fp := invSmallestNormal_sub_unitRoundoff_isFiniteBinaryFloat fmt hFrac hemin2
  have hus_inv_sf :
      smallestNormal fmt ≤ (1 - unitRoundoff fmt.precision) * invSmallestNormal fmt := by
    have hu : unitRoundoff fmt.precision ≤ 1 / 4 := by
      rw [unitRoundoff_def]
      exact le_trans (two_zpow_le _ (-2) (by omega)) (by norm_num)
    have hsf1 := smallestNormal_le_one hExp
    have h4 : 4 ≤ invSmallestNormal fmt := by linarith
    nlinarith
  have hsafe_one : ∀ {x y : ℝ}, IsFiniteBinaryFloat fmt x → IsFiniteBinaryFloat fmt y →
      smallestNormal fmt ≤ |x| → smallestNormal fmt ≤ |y| → |x| < 1 → |y| < 1 →
      extInSafeRange fmt (extUr fmt (.finite x) (.finite y)) := by
    intro x y hxf hyf hx_sf hy_sf hx_lt hy_lt
    have hx_ne : x ≠ 0 := abs_pos.mp (lt_of_lt_of_le (smallestNormal_pos fmt) hx_sf)
    have hy_le := abs_le_one_sub_unitRoundoff_of_abs_lt_one hyf hy_sf hy_lt
    have hdiv_lt : |y / x| < invSmallestNormal fmt := by
      rw [abs_div, div_lt_iff₀ (abs_pos.mpr hx_ne)]
      calc |y| < 1 := hy_lt
        _ = invSmallestNormal fmt * smallestNormal fmt := by
            rw [mul_comm, smallestNormal_mul_invSmallestNormal]
        _ ≤ invSmallestNormal fmt * |x| :=
            mul_le_mul_of_nonneg_left hx_sf (invSmallestNormal_pos fmt).le
    obtain ⟨q, hq_ov⟩ := rnFormat_eq_finite_of_lt_overflowThreshold fmt (lt_trans hdiv_lt hinv_ov)
    have hq_le : |q| ≤ invSmallestNormal fmt :=
      rnFormat_abs_le_of_bound fmt hExp hinv_fp
        (le_trans (smallestNormal_le_one hExp) (one_le_invSmallestNormal hExp)) hdiv_lt.le hq_ov
    have hr_bound : ∃ r : ℝ, extMul fmt (.finite y) (.finite q) = .finite r ∧
        |x + r| < invSmallestNormal fmt := by
      by_cases hx2 : 2 * smallestNormal fmt ≤ |x|
      · have hdiv_half : |y / x| < invSmallestNormal fmt / 2 := by
          rw [abs_div, div_lt_iff₀ (abs_pos.mpr hx_ne)]
          calc |y| < 1 := hy_lt
            _ = (invSmallestNormal fmt / 2) * (2 * smallestNormal fmt) := by
                rw [← smallestNormal_mul_invSmallestNormal fmt]; ring
            _ ≤ (invSmallestNormal fmt / 2) * |x| :=
                mul_le_mul_of_nonneg_left hx2 (by positivity)
        have hq_half := rnFormat_abs_le_of_bound fmt hExp hhalf_inv_fp hhalf_inv_sf
          hdiv_half.le hq_ov
        have hyq_half : |y * q| ≤ invSmallestNormal fmt / 2 := by
          rw [abs_mul]
          calc |y| * |q| ≤ 1 * (invSmallestNormal fmt / 2) :=
                mul_le_mul hy_lt.le hq_half (abs_nonneg _) zero_le_one
            _ = invSmallestNormal fmt / 2 := one_mul _
        obtain ⟨r, hr_eq⟩ := rnFormat_eq_finite_of_lt_overflowThreshold fmt
          (lt_of_le_of_lt hyq_half (by linarith))
        have hr_half := rnFormat_abs_le_of_bound fmt hExp hhalf_inv_fp hhalf_inv_sf hyq_half hr_eq
        refine ⟨r, by simpa using hr_eq, ?_⟩
        calc |x + r| ≤ |x| + |r| := abs_add_le x r
          _ < 1 + invSmallestNormal fmt / 2 := by linarith
          _ ≤ invSmallestNormal fmt := by linarith
      · have hx2_lt : |x| < 2 * smallestNormal fmt := not_le.mp hx2
        have hyq_le : |y * q| ≤ (1 - unitRoundoff fmt.precision) * invSmallestNormal fmt := by
          rw [abs_mul]
          exact mul_le_mul hy_le hq_le (abs_nonneg _) (by linarith [unitRoundoff_pos fmt.precision])
        have hyq_ov : |y * q| < overflowThreshold fmt := lt_of_le_of_lt hyq_le (by
          have h0 : 0 < unitRoundoff fmt.precision := unitRoundoff_pos fmt.precision
          nlinarith [invSmallestNormal_pos fmt])
        obtain ⟨r, hr_eq⟩ := rnFormat_eq_finite_of_lt_overflowThreshold fmt hyq_ov
        have hr_le := rnFormat_abs_le_of_bound fmt hExp hus_inv_fp hus_inv_sf hyq_le hr_eq
        have hsf_u : 2 * smallestNormal fmt ≤
            unitRoundoff fmt.precision * invSmallestNormal fmt := by
          rw [smallestNormal_def, unitRoundoff_def, invSmallestNormal_def,
            show (2 : ℝ) * (2 : ℝ) ^ fmt.minNormalExponent =
              (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ fmt.minNormalExponent by norm_num,
            two_zpow_mul_eq 1 fmt.minNormalExponent (fmt.minNormalExponent + 1) (by ring),
            two_zpow_mul_eq (-(fmt.precision : ℤ)) (-fmt.minNormalExponent)
              (-(fmt.precision : ℤ) - fmt.minNormalExponent) (by ring)]
          exact two_zpow_le (fmt.minNormalExponent + 1)
            (-(fmt.precision : ℤ) - fmt.minNormalExponent) (by omega)
        refine ⟨r, by simpa using hr_eq, ?_⟩
        calc |x + r| ≤ |x| + |r| := abs_add_le x r
          _ < 2 * smallestNormal fmt +
              (1 - unitRoundoff fmt.precision) * invSmallestNormal fmt := by linarith
          _ = 2 * smallestNormal fmt -
              unitRoundoff fmt.precision * invSmallestNormal fmt + invSmallestNormal fmt := by ring
          _ ≤ invSmallestNormal fmt := by linarith
    obtain ⟨r, hr_eq, hsum_lt⟩ := hr_bound
    obtain ⟨u, hu_eq⟩ := rnFormat_eq_finite_of_lt_overflowThreshold fmt (lt_trans hsum_lt hinv_ov)
    have hur_fin : extUr fmt (.finite x) (.finite y) = .finite u := by
      rw [extUr_def, extDiv_finite_finite_of_ne_zero fmt y hx_ne, hq_ov, hr_eq,
        extAdd_finite_finite, hu_eq]
    have hu_hi := rnFormat_abs_le_of_bound fmt hExp hinv_fp
      (le_trans (smallestNormal_le_one hExp) (one_le_invSmallestNormal hExp)) hsum_lt.le hu_eq
    have hu_lo : smallestNormal fmt ≤ |u| := by
      by_contra hlt; push Not at hlt
      exact extUr_normal_not_small fmt hx_sf y
        ⟨by rw [hur_fin]; simp, by rw [hur_fin]; simpa using hlt⟩
    rw [hur_fin, extInSafeRange_finite, inSafeRange_iff]
    exact ⟨hu_lo, hu_hi⟩
  have h3a_impl : |ar| < 1 → |ai| < 1 →
      classifyBranch fmt (ExtComplex.ofComplex ⟨ar, ai⟩) = .case3a := fun har1 hai1 ↦ by
    have har_ne : ar ≠ 0 := abs_pos.mp (lt_of_lt_of_le (smallestNormal_pos fmt) har_sf)
    have hai_ne : ai ≠ 0 := abs_pos.mp (lt_of_lt_of_le (smallestNormal_pos fmt) hai_sf)
    have hur : extInSafeRange fmt (extUr fmt (ExtComplex.ofComplex ⟨ar, ai⟩).re
        (ExtComplex.ofComplex ⟨ar, ai⟩).im) := by
      simpa using hsafe_one har_fp hai_fp har_sf hai_sf har1 hai1
    have hui : extInSafeRange fmt (extUi fmt (ExtComplex.ofComplex ⟨ar, ai⟩).re
        (ExtComplex.ofComplex ⟨ar, ai⟩).im) := by
      simpa [extUi_eq_extUr_swap] using hsafe_one hai_fp har_fp hai_sf har_sf hai1 har1
    exact classifyBranch_eq_case3a fmt (by simp [hai_ne]) (by simp [har_ne]) hur hui
  refine ⟨h3a_impl, fun hbr ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have h3a := h3a_impl hlt.1 hlt.2
  rcases hbr with h | h <;> rw [h3a] at h <;> cases h

/-- In Case 3(c)(iii) on normal IEEE-754 inputs (`smallestNormal fmt ≤ |ar|, |ai|`) with
`1 ≤ fmt.fracBits`, `(fmt.precision : ℤ) + 1 ≤ -2 * fmt.minNormalExponent`, and
`fmt.maxNormalExponent + 2 * fmt.minNormalExponent + 1 ≤ 0`:
1. Both `extUr` and `extUi` are finite with `1 ≤ |ur|, |ui| ≤ largestFinite fmt`;
2. Both `smallestNormal fmt * extUr` and `smallestNormal fmt * extUi` lie in `inSafeRange fmt`;
3. Both Case 3(c)(iii) reciprocal scalar components are finite, normal nonzero
   (`smallestNormal fmt ≤ |·| ≤ invSmallestNormal fmt`);
4. `extRecipApply fmt a z` never generates `NaN` for any finite IEEE-754 `z`, and is finite
   (`isFinite = true`, `hasInf = false`, `hasNaN = false`) for
   `|z.re|, |z.im| ≤ largestFinite fmt / 4` and for `z = 1`. -/
theorem recipScalar_case3ciii_finite_nonzero (fmt : BinaryFormat) (hFrac : 1 ≤ fmt.fracBits)
    (hfmt1 : (fmt.precision : ℤ) + 1 ≤ -2 * fmt.minNormalExponent)
    (hfmt2 : fmt.maxNormalExponent + 2 * fmt.minNormalExponent + 1 ≤ 0) {ar ai : ℝ}
    (har_fp : IsFiniteBinaryFloat fmt ar) (hai_fp : IsFiniteBinaryFloat fmt ai)
    (har_sf : smallestNormal fmt ≤ |ar|) (hai_sf : smallestNormal fmt ≤ |ai|)
    (h3ciii : classifyBranch fmt (ExtComplex.ofComplex ⟨ar, ai⟩) = .case3ciii) :
    let a : ExtComplex := ExtComplex.ofComplex ⟨ar, ai⟩
    let w : ExtComplex :=
      ⟨extDiv fmt (.finite 1) (extMul fmt (.finite (smallestNormal fmt)) (extUr fmt a.re a.im)),
       (extDiv fmt (.finite 1)
         (extMul fmt (.finite (smallestNormal fmt)) (extUi fmt a.re a.im))).extNeg⟩
    (∃ ur ui : ℝ, extUr fmt a.re a.im = .finite ur ∧ extUi fmt a.re a.im = .finite ui ∧
        1 ≤ |ur| ∧ |ur| ≤ largestFinite fmt ∧ 1 ≤ |ui| ∧ |ui| ≤ largestFinite fmt ∧
        extMul fmt (.finite (smallestNormal fmt)) (extUr fmt a.re a.im) =
          .finite (smallestNormal fmt * ur) ∧
        extMul fmt (.finite (smallestNormal fmt)) (extUi fmt a.re a.im) =
          .finite (smallestNormal fmt * ui) ∧
        inSafeRange fmt (smallestNormal fmt * ur) ∧
        inSafeRange fmt (smallestNormal fmt * ui)) ∧
      (w.isFinite = true ∧ w.hasNaN = false ∧ w.hasInf = false ∧
        w.re.toReal ≠ 0 ∧ w.im.toReal ≠ 0 ∧
        smallestNormal fmt ≤ |w.re.toReal| ∧ |w.re.toReal| ≤ invSmallestNormal fmt ∧
        smallestNormal fmt ≤ |w.im.toReal| ∧ |w.im.toReal| ≤ invSmallestNormal fmt) ∧
      (∀ z : ExtComplex, z.isFinite = true → IsFiniteBinaryFloat fmt z.re.toReal →
        IsFiniteBinaryFloat fmt z.im.toReal → (extRecipApply fmt a z).hasNaN = false) ∧
      (∀ z : ExtComplex, z.isFinite = true → |z.re.toReal| ≤ largestFinite fmt / 4 →
        |z.im.toReal| ≤ largestFinite fmt / 4 →
        (extRecipApply fmt a z).isFinite = true ∧ (extRecipApply fmt a z).hasNaN = false ∧
          (extRecipApply fmt a z).hasInf = false) ∧
      ((extRecipApply fmt a (ExtComplex.ofComplex 1)).isFinite = true ∧
        (extRecipApply fmt a (ExtComplex.ofComplex 1)).hasNaN = false ∧
        (extRecipApply fmt a (ExtComplex.ofComplex 1)).hasInf = false) := by
  intro a w
  have hp2 : 2 ≤ fmt.precision := by rw [BinaryFormat.precision_def]; omega
  have hExp : 2 ≤ fmt.expBits := two_le_expBits_of_minNormal_le_neg_one (by omega)
  have hfmt3 : -fmt.minNormalExponent ≤ fmt.maxNormalExponent := by
    rw [fmt.minNormalExponent_eq_one_sub_maxNormalExponent]; omega
  have har_ne : ar ≠ 0 := abs_pos.mp (lt_of_lt_of_le (smallestNormal_pos fmt) har_sf)
  have hai_ne : ai ≠ 0 := abs_pos.mp (lt_of_lt_of_le (smallestNormal_pos fmt) hai_sf)
  have hinv_ov := invSmallestNormal_lt_overflowThreshold fmt
  have hinv_fp : IsFiniteBinaryFloat fmt (invSmallestNormal fmt) :=
    isFiniteBinaryFloat_invSmallestNormal hExp
  have hnot_inf : ¬ ((extUr fmt (.finite ar) (.finite ai)).isInf = true ∨
      (extUi fmt (.finite ar) (.finite ai)).isInf = true) := by
    intro hinf
    have hbr_step := h3ciii
    rw [classifyBranch_def] at hbr_step
    simp only [ExtComplex.ofComplex_re, ExtComplex.ofComplex_im,
      ExtFloat.isFinite_finite, ExtFloat.toReal_finite, true_and,
      ExtFloat.isInf_finite, ExtFloat.isNaN_finite, or_self, Bool.false_eq_true,
      ite_false] at hbr_step
    rw [ite_eq_right hai_ne, ite_eq_right har_ne] at hbr_step
    split_ifs at hbr_step
  obtain ⟨ur, hur_eq⟩ : ∃ ur : ℝ, extUr fmt (.finite ar) (.finite ai) = .finite ur := by
    cases h : extUr fmt (.finite ar) (.finite ai) with
    | finite u => exact ⟨u, rfl⟩
    | inf s => exact False.elim (hnot_inf (Or.inl (by simp [h])))
    | nan => exact absurd h (extUr_ne_nan_of_ne_zero fmt har_ne ai)
  obtain ⟨ui, hui_eq⟩ : ∃ ui : ℝ, extUi fmt (.finite ar) (.finite ai) = .finite ui := by
    cases h : extUi fmt (.finite ar) (.finite ai) with
    | finite u => exact ⟨u, rfl⟩
    | inf s => exact False.elim (hnot_inf (Or.inr (by simp [h])))
    | nan =>
      rw [extUi_eq_extUr_swap] at h
      exact absurd h (extUr_ne_nan_of_ne_zero fmt hai_ne ar)
  have one_le_of_fin : ∀ {x y u : ℝ}, IsFiniteBinaryFloat fmt x → IsFiniteBinaryFloat fmt y →
      smallestNormal fmt ≤ |x| → smallestNormal fmt ≤ |y| →
      extUr fmt (.finite x) (.finite y) = .finite u →
      classifyBranch fmt (ExtComplex.ofComplex ⟨x, y⟩) ≠ .case3a → 1 ≤ |u| := by
    intro x y u hxf hyf hx_sf hy_sf hu hnot3a
    by_contra hlt; push Not at hlt
    have hx_ne : x ≠ 0 := abs_pos.mp (lt_of_lt_of_le (smallestNormal_pos fmt) hx_sf)
    obtain ⟨q, r, hdiv, hmul, hadd, _, _, hr_sign, _⟩ := extUr_unpack_finite fmt hx_ne hu
    have hsum_lt : |x + r| < 1 :=
      rnFormat_lt_of_lt fmt (isFiniteBinaryFloat_one hExp) (smallestNormal_le_one hExp) hadd hlt
    have hx_lt1 : |x| < 1 := by
      have hsq : |x| ^ 2 ≤ |x + r| ^ 2 := by rw [sq_abs, sq_abs]; nlinarith [sq_nonneg r]
      have hle : |x| ≤ |x + r| := sq_le_sq.mp (by simpa [sq_abs] using hsq)
      linarith
    have hr_lt1 : |r| < 1 := by
      have hsq : |r| ^ 2 ≤ |x + r| ^ 2 := by rw [sq_abs, sq_abs]; nlinarith [sq_nonneg x]
      have hle : |r| ≤ |x + r| := sq_le_sq.mp (by simpa [sq_abs] using hsq)
      linarith
    have hy_lt1 : |y| < 1 := by
      by_contra hy1; push Not at hy1
      have hquot : 1 ≤ |y / x| := by
        rw [abs_div, one_le_div (abs_pos.mpr hx_ne)]; linarith
      rw [extDiv_finite_finite_of_ne_zero fmt y hx_ne] at hdiv
      have hq1 := rnFormat_abs_ge_of_bound fmt (isFiniteBinaryFloat_one hExp)
        (smallestNormal_le_one hExp) hquot hdiv
      have hyq1 : 1 ≤ |y * q| := by
        rw [abs_mul]; calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
          _ ≤ |y| * |q| := mul_le_mul hy1 hq1 zero_le_one (abs_nonneg _)
      rw [extMul_finite_finite] at hmul
      have hr1 := rnFormat_abs_ge_of_bound fmt (isFiniteBinaryFloat_one hExp)
        (smallestNormal_le_one hExp) hyq1 hmul
      linarith
    exact hnot3a ((normal_case3_ge_one fmt hFrac hfmt1 hxf hyf hx_sf hy_sf).1 hx_lt1 hy_lt1)
  have hur1 : 1 ≤ |ur| := one_le_of_fin har_fp hai_fp har_sf hai_sf hur_eq (by rw [h3ciii]; decide)
  have hui1 : 1 ≤ |ui| := by
    have hnot3a_swap : classifyBranch fmt (ExtComplex.ofComplex ⟨ai, ar⟩) ≠ .case3a := by
      intro h3a
      obtain ⟨h1, h2⟩ := extInSafeRange_of_classifyBranch_case3a h3a
      simp only [ExtComplex.ofComplex_re, ExtComplex.ofComplex_im] at h1 h2
      rw [← extUi_eq_extUr_swap] at h1
      rw [extUi_eq_extUr_swap] at h2
      have h3a_orig := classifyBranch_eq_case3a fmt (a := ExtComplex.ofComplex ⟨ar, ai⟩)
        (by simp [hai_ne]) (by simp [har_ne]) (by simpa using h2) (by simpa using h1)
      rw [h3ciii] at h3a_orig; cases h3a_orig
    exact one_le_of_fin hai_fp har_fp hai_sf har_sf
      (by simpa [← extUi_eq_extUr_swap] using hui_eq) hnot3a_swap
  obtain ⟨_, _, _, _, hadd_r, _⟩ := extUr_unpack_finite fmt har_ne hur_eq
  obtain ⟨_, _, _, _, hadd_i, _⟩ := extUr_unpack_finite fmt hai_ne
    (by simpa [← extUi_eq_extUr_swap] using hui_eq)
  have hur_fp : IsFiniteBinaryFloat fmt ur := isFiniteBinaryFloat_of_rnFormat_eq_finite hExp hadd_r
  have hui_fp : IsFiniteBinaryFloat fmt ui := isFiniteBinaryFloat_of_rnFormat_eq_finite hExp hadd_i
  have hur_max : |ur| ≤ largestFinite fmt := abs_le_largestFinite_of_isFiniteBinaryFloat hur_fp
  have hui_max : |ui| ≤ largestFinite fmt := abs_le_largestFinite_of_isFiniteBinaryFloat hui_fp
  have hmax_inv : smallestNormal fmt * largestFinite fmt ≤ invSmallestNormal fmt :=
    (smallestNormal_mul_largestFinite_lt_invSmallestNormal fmt hfmt2).le
  have hinv_max : invSmallestNormal fmt ≤ largestFinite fmt :=
    invSmallestNormal_le_largestFinite fmt
  have hsf_scale : ∀ u : ℝ, IsFiniteBinaryFloat fmt u → 1 ≤ |u| → |u| ≤ largestFinite fmt →
      extMul fmt (.finite (smallestNormal fmt)) (.finite u) = .finite (smallestNormal fmt * u) ∧
        inSafeRange fmt (smallestNormal fmt * u) := fun u huf hu1 humax ↦ by
    have hsf_pos := smallestNormal_pos fmt
    have hlo : smallestNormal fmt ≤ |smallestNormal fmt * u| := by
      rw [abs_mul, abs_of_pos hsf_pos]; exact le_mul_of_one_le_right hsf_pos.le hu1
    have hhi_inv : |smallestNormal fmt * u| ≤ invSmallestNormal fmt := by
      rw [abs_mul, abs_of_pos hsf_pos]
      exact le_trans (mul_le_mul_of_nonneg_left humax hsf_pos.le) hmax_inv
    have hfp : IsFiniteBinaryFloat fmt (smallestNormal fmt * u) := by
      rw [mul_comm, smallestNormal_def]
      exact isFiniteBinaryFloat_mul_zpow_two_of_bounds fmt.minNormalExponent huf
        (by simpa [mul_comm, smallestNormal_def] using hlo)
        (by simpa [mul_comm, smallestNormal_def] using le_trans hhi_inv hinv_max)
    exact ⟨by rw [extMul_finite_finite, (rnFormat_eq_finite_self_iff fmt hExp _).mpr hfp],
      (inSafeRange_iff fmt _).mpr ⟨hlo, hhi_inv⟩⟩
  obtain ⟨hmr_eq, hmr_safe⟩ := hsf_scale ur hur_fp hur1 hur_max
  obtain ⟨hmi_eq, hmi_safe⟩ := hsf_scale ui hui_fp hui1 hui_max
  have hdiv_inv : ∀ s : ℝ, inSafeRange fmt s →
      ∃ d : ℝ, extDiv fmt (.finite 1) (.finite s) = .finite d ∧
        smallestNormal fmt ≤ |d| ∧ |d| ≤ invSmallestNormal fmt ∧ d ≠ 0 := fun s hs ↦ by
    have hsf_pos := smallestNormal_pos fmt
    have hs_pos : 0 < |s| := lt_of_lt_of_le hsf_pos ((inSafeRange_iff fmt s).mp hs).1
    have hsinv : inSafeRange fmt (1 / s) := by
      simpa [one_div] using (inSafeRange_inv_iff fmt s).mpr hs
    rw [inSafeRange_iff] at hsinv
    have hlt := lt_of_le_of_lt hsinv.2 hinv_ov
    obtain ⟨d, hd⟩ := rnFormat_eq_finite_of_lt_overflowThreshold fmt hlt
    have hd_lo := rnFormat_abs_ge_of_bound fmt (isFiniteBinaryFloat_smallestNormal hExp)
      le_rfl hsinv.1 hd
    have hd_hi := rnFormat_abs_le_of_bound fmt hExp hinv_fp
      (le_trans (smallestNormal_le_one hExp) (one_le_invSmallestNormal hExp)) hsinv.2 hd
    exact ⟨d, by rw [extDiv_finite_finite_of_ne_zero fmt 1 (abs_pos.mp hs_pos), hd],
      hd_lo, hd_hi, abs_pos.mp (lt_of_lt_of_le hsf_pos hd_lo)⟩
  obtain ⟨wr, hwr_eq, hwr_lo, hwr_hi, hwr_ne⟩ := hdiv_inv (smallestNormal fmt * ur) hmr_safe
  obtain ⟨wi, hwi_eq, hwi_lo, hwi_hi, hwi_ne⟩ := hdiv_inv (smallestNormal fmt * ui) hmi_safe
  have hw_re : w.re = .finite wr := by
    dsimp [w]; rw [ExtComplex.ofComplex_re, ExtComplex.ofComplex_im, hur_eq, hmr_eq, hwr_eq]
  have hw_im : w.im = .finite (-wi) := by
    dsimp [w]; rw [ExtComplex.ofComplex_re, ExtComplex.ofComplex_im, hui_eq, hmi_eq, hwi_eq,
      ExtFloat.extNeg_finite]
  obtain ⟨h_noNaN, h_quarter, h_one⟩ := extComplexMul_scaled_finite_and_noNaN fmt hFrac hfmt1 hfmt2
    hwr_hi (show |-wi| ≤ invSmallestNormal fmt by simpa [abs_neg] using hwi_hi)
  have hw_eq : w = ⟨.finite wr, .finite (-wi)⟩ := ExtComplex.ext hw_re hw_im
  have happly : ∀ z : ExtComplex, extRecipApply fmt a z =
      extComplexMul fmt ⟨.finite wr, .finite (-wi)⟩
        (extRealComplexMul fmt (.finite (smallestNormal fmt)) z) := by
    intro z
    rw [extRecipApply_of_case3ciii h3ciii]
    change extComplexMul fmt w (extRealComplexMul fmt (.finite (smallestNormal fmt)) z) = _
    rw [hw_eq]
  refine ⟨⟨ur, ui, ?_, ?_, hur1, hur_max, hui1, hui_max, ?_, ?_, hmr_safe, hmi_safe⟩,
    ?_, fun z hz hr hi ↦ ?_, fun z hz hr hi ↦ ?_, ?_⟩
  · simpa [a] using hur_eq
  · simpa [a] using hui_eq
  · simpa [a, hur_eq] using hmr_eq
  · simpa [a, hui_eq] using hmi_eq
  · simp [ExtComplex.isFinite_def, ExtComplex.hasNaN_def, ExtComplex.hasInf_def,
      hw_re, hw_im, hwr_ne, hwi_ne, hwr_lo, hwr_hi, hwi_lo, hwi_hi]
  · rw [happly z]; exact h_noNaN z hz hr hi
  · rw [happly z]; exact h_quarter z hz hr hi
  · rw [happly (ExtComplex.ofComplex 1)]; exact h_one

end Case3Invariants

end Papers.arxiv_2311_05736
