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

public import PaperLib.NumericalAnalysis.FloatingPoint.ExtendedFloat
public import Mathlib.Analysis.Complex.Norm

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex Reciprocal Vector Scaling Algorithm (IEEE-754 Extended Model)

Formalization of Section 2 of Weslley da Silva Pereira, *"An algorithm for scaling vectors by the
reciprocal of a complex number"* (`arXiv:2311.05736`), covering the exact reciprocal identities,
small-denominator bounds, branch-classified IEEE-754 extended-arithmetic scaling algorithm,
operation-count bounds, structural invariants (NaN/infinity propagation and safe-range
non-underflow), and `binary32Format` power-of-two rounding helpers.

## Main declarations

- Real/complex reciprocal identities: `recipUr`, `recipUi`, `recipUr_eq_div`, `recipUi_eq_div`,
  `abs_recipUr_eq`, `abs_recipUi_eq`, `complex_inv_eq_recipUr_recipUi`,
  `scaled_recip_case1_eq_inv_mul`, `scaled_recip_case2_eq_inv_mul`, `scaled_recip_case3_eq_inv_mul`,
  `normal_case3_invSmallestNormal_bounds`.
- Small-denominator bounds: `smallUR_bounds`, `smallUR_ieee_bounds`,
  `smallUR_invSmallestNormal_of_isFiniteBinaryFloat`,
  `smallUI_invSmallestNormal_of_isFiniteBinaryFloat`, `binary32Format_fracBits_le`,
  `binary64Format_fracBits_le`.
- Extended complex algorithm: `ExtComplex`, `extComplexMul`, `extRealComplexMul`,
  `extImagComplexMul`, `extInSafeRange`, `extUr`, `extUi`, `extUrScaled`, `extUiScaled`,
  `RecipBranch`, `classifyBranch`, `extRecipApply`, `extRecipScale`, `extRecipScaleOpCount`,
  `complexDivOpCount`, `extRecipScaleOpCount_le_eight_mul`.
- Invariants and helpers: `extUr_normal_not_nan`, `extUr_eq_nan_iff`, `extUi_eq_nan_iff`,
  `extUr_ne_zero_of_isFiniteBinaryFloat`, `extUi_ne_zero_of_isFiniteBinaryFloat`,
  `extUr_ne_zero`, `extUi_ne_zero`, `extUr_normal_not_small`,
  `classifyBranch_ne_case3b_of_normal`, `extRecipApply_hasNaN_of_hasNaN`,
  `extRecipApply_hasNaN_of_both_inf`, `extRecipApply_inf_finite`,
  `extRecipApply_finite_inf`, `recipScalar_case3a_finite_nonzero`,
  `isFiniteBinaryFloat_binary32_zpow`, `rnFormat_binary32_zpow`,
  `rnFormat_binary32_flush_zpow`, `rnFormat_binary32_overflow_zpow`.

## Source correspondence

- `main.tex` (Section 2, `arXiv:2311.05736`).

## Formalization notes

- See `Papers.«arxiv-2311.05736».NonFlushInvariants`
  (`binary32_subnormal_case3cii_overflow_counterexample`) and `## Formalization Notes` in
  `Papers/arxiv-2311.05736/README.md`.
-/

public section

namespace Papers.arxiv_2311_05736

/-! ### Exact real and complex reciprocal identities -/

section ExactIdentities

open FloatingPoint

/-- Real denominator helper `u_r = a_r + a_i (a_i / a_r)` for complex reciprocal scaling. -/
noncomputable def recipUr (ar ai : ℝ) : ℝ := ar + ai * (ai / ar)
theorem recipUr_def (ar ai : ℝ) : recipUr ar ai = ar + ai * (ai / ar) := by rfl

/-- Imaginary denominator helper `u_i = a_i + a_r (a_r / a_i)` for complex reciprocal scaling. -/
noncomputable def recipUi (ar ai : ℝ) : ℝ := ai + ar * (ar / ai)
theorem recipUi_def (ar ai : ℝ) : recipUi ar ai = ai + ar * (ar / ai) := by rfl

/-- Symmetry `recipUi ar ai = recipUr ai ar`. -/
theorem recipUi_eq_recipUr_swap (ar ai : ℝ) : recipUi ar ai = recipUr ai ar := by rfl

/-- Rational expression `recipUr ar ai = (ar ^ 2 + ai ^ 2) / ar` for `ar ≠ 0`. -/
theorem recipUr_eq_div {ar ai : ℝ} (har : ar ≠ 0) :
    recipUr ar ai = (ar ^ 2 + ai ^ 2) / ar := by rw [recipUr_def]; field_simp

/-- Rational expression `recipUi ar ai = (ar ^ 2 + ai ^ 2) / ai` for `ai ≠ 0`. -/
theorem recipUi_eq_div {ar ai : ℝ} (hai : ai ≠ 0) :
    recipUi ar ai = (ar ^ 2 + ai ^ 2) / ai := by rw [recipUi_def]; field_simp; ring

/-- Non-vanishing of `recipUr ar ai` whenever `ar ≠ 0`. -/
theorem recipUr_ne_zero {ar ai : ℝ} (har : ar ≠ 0) : recipUr ar ai ≠ 0 := by
  rw [recipUr_eq_div har]
  exact div_ne_zero (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero har) (sq_nonneg ai)).ne' har

/-- Non-vanishing of `recipUi ar ai` whenever `ai ≠ 0`. -/
theorem recipUi_ne_zero {ar ai : ℝ} (hai : ai ≠ 0) : recipUi ar ai ≠ 0 := recipUr_ne_zero hai

/-- Magnitude formula `|recipUr ar ai| = (ar ^ 2 + ai ^ 2) / |ar|` for `ar ≠ 0`. -/
theorem abs_recipUr_eq {ar ai : ℝ} (har : ar ≠ 0) :
    |recipUr ar ai| = (ar ^ 2 + ai ^ 2) / |ar| := by
  rw [recipUr_eq_div har, abs_div, abs_of_nonneg (by positivity)]

/-- Magnitude formula `|recipUi ar ai| = (ar ^ 2 + ai ^ 2) / |ai|` for `ai ≠ 0`. -/
theorem abs_recipUi_eq {ar ai : ℝ} (hai : ai ≠ 0) :
    |recipUi ar ai| = (ar ^ 2 + ai ^ 2) / |ai| := by
  rw [recipUi_eq_recipUr_swap, abs_recipUr_eq hai, add_comm]

/-- Additive magnitude formula `|recipUr ar ai| = |ar| + ai * (ai / |ar|)` for `ar ≠ 0`. -/
theorem abs_recipUr_eq_add {ar ai : ℝ} (har : ar ≠ 0) :
    |recipUr ar ai| = |ar| + ai * (ai / |ar|) := by
  have har_pos : 0 < |ar| := abs_pos.mpr har; rw [abs_recipUr_eq har]; field_simp; rw [sq_abs]

/-- Additive magnitude formula `|recipUi ar ai| = |ai| + ar * (ar / |ai|)` for `ai ≠ 0`. -/
theorem abs_recipUi_eq_add {ar ai : ℝ} (hai : ai ≠ 0) :
    |recipUi ar ai| = |ai| + ar * (ar / |ai|) := abs_recipUr_eq_add hai

/-- Lower bound `|ar| ≤ |recipUr ar ai|`. -/
theorem abs_le_abs_recipUr (ar ai : ℝ) : |ar| ≤ |recipUr ar ai| := by
  by_cases har : ar = 0
  · subst har; simp [recipUr_def]
  · rw [abs_recipUr_eq_add har]
    have hnn : 0 ≤ ai * (ai / |ar|) := by
      rw [show ai * (ai / |ar|) = ai ^ 2 / |ar| by ring]; positivity
    linarith

/-- Lower bound `|ai| ≤ |recipUi ar ai|`. -/
theorem abs_le_abs_recipUi (ar ai : ℝ) : |ai| ≤ |recipUi ar ai| := abs_le_abs_recipUr ai ar

/-- Strict squared norm bound `ar ^ 2 + ai ^ 2 < recipUr ar ai ^ 2` when `ar ≠ 0` and `ai ≠ 0`. -/
theorem sq_add_sq_lt_sq_recipUr {ar ai : ℝ} (har : ar ≠ 0) (hai : ai ≠ 0) :
    ar ^ 2 + ai ^ 2 < recipUr ar ai ^ 2 := by
  rw [recipUr_eq_div har, div_pow, lt_div_iff₀ (sq_pos_of_ne_zero har)]
  have h1 : 0 < ar ^ 2 + ai ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero har) (sq_nonneg ai)
  have h2 : 0 < ai ^ 2 := sq_pos_of_ne_zero hai; nlinarith

/-- Strict squared norm bound `ar ^ 2 + ai ^ 2 < recipUi ar ai ^ 2` when `ar ≠ 0` and `ai ≠ 0`. -/
theorem sq_add_sq_lt_sq_recipUi {ar ai : ℝ} (har : ar ≠ 0) (hai : ai ≠ 0) :
    ar ^ 2 + ai ^ 2 < recipUi ar ai ^ 2 := by
  rw [recipUi_eq_recipUr_swap, add_comm]; exact sq_add_sq_lt_sq_recipUr hai har

/-- Exact complex reciprocal `a⁻¹ = ⟨(recipUr a.re a.im)⁻¹, -(recipUi a.re a.im)⁻¹⟩`. -/
theorem complex_inv_eq_recipUr_recipUi {a : ℂ} (hre : a.re ≠ 0) (him : a.im ≠ 0) :
    a⁻¹ = ⟨(recipUr a.re a.im)⁻¹, -(recipUi a.re a.im)⁻¹⟩ := by
  have hnorm : Complex.normSq a = a.re ^ 2 + a.im ^ 2 := by rw [Complex.normSq_apply]; ring
  apply Complex.ext
  · rw [Complex.inv_re, recipUr_eq_div hre, inv_div, hnorm]
  · rw [Complex.inv_im, recipUi_eq_div him, inv_div, hnorm, neg_div]

/-- Exact scaled reciprocal identity for Case 1 (`a.im = 0`, `a.re ≠ 0`, `s ≠ 0`). -/
theorem scaled_recip_case1_eq_inv_mul {a : ℂ} {s : ℝ} (him : a.im = 0) (hre : a.re ≠ 0)
    (hs : s ≠ 0) (x : ℂ) : ((s / a.re : ℝ) : ℂ) * (((s⁻¹ : ℝ) : ℂ) * x) = a⁻¹ * x := by
  have ha : a = (a.re : ℂ) := Complex.ext rfl (by simp [him])
  have hscal : (s / a.re : ℝ) * s⁻¹ = a.re⁻¹ := by field_simp
  have hainv : a⁻¹ = ((a.re⁻¹ : ℝ) : ℂ) := by conv_lhs => rw [ha, ← Complex.ofReal_inv]
  rw [← mul_assoc, ← Complex.ofReal_mul, hscal, hainv]

/-- Exact scaled reciprocal identity for Case 2 (`a.re = 0`, `a.im ≠ 0`, `s ≠ 0`). -/
theorem scaled_recip_case2_eq_inv_mul {a : ℂ} {s : ℝ} (hre : a.re = 0) (him : a.im ≠ 0)
    (hs : s ≠ 0) (x : ℂ) :
    (-((s / a.im : ℝ) : ℂ) * Complex.I) * (((s⁻¹ : ℝ) : ℂ) * x) = a⁻¹ * x := by
  have ha : a = (a.im : ℂ) * Complex.I := Complex.ext (by simp [hre]) (by simp)
  have hscal : (s / a.im : ℝ) * s⁻¹ = a.im⁻¹ := by field_simp
  have hinv : a⁻¹ = -((a.im⁻¹ : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [ha, mul_inv, Complex.inv_I, ← Complex.ofReal_inv]
    ring
  calc (-((s / a.im : ℝ) : ℂ) * Complex.I) * (((s⁻¹ : ℝ) : ℂ) * x)
      = (-(((s / a.im : ℝ) * s⁻¹ : ℝ) : ℂ) * Complex.I) * x := by rw [Complex.ofReal_mul]; ring
    _ = a⁻¹ * x := by rw [hscal, hinv]

/-- Exact scaled reciprocal identity for Case 3 (`a.re ≠ 0`, `a.im ≠ 0`, `s ≠ 0`). -/
theorem scaled_recip_case3_eq_inv_mul {a : ℂ} {s : ℝ} (hre : a.re ≠ 0) (him : a.im ≠ 0)
    (hs : s ≠ 0) (x : ℂ) :
    (⟨s / recipUr a.re a.im, -(s / recipUi a.re a.im)⟩ : ℂ) * (((s⁻¹ : ℝ) : ℂ) * x) = a⁻¹ * x := by
  have hr : (s / recipUr a.re a.im) * s⁻¹ = (recipUr a.re a.im)⁻¹ := by field_simp
  have hi : -(s / recipUi a.re a.im) * s⁻¹ = -(recipUi a.re a.im)⁻¹ := by field_simp
  have hmul : (⟨s / recipUr a.re a.im, -(s / recipUi a.re a.im)⟩ : ℂ) * ((s⁻¹ : ℝ) : ℂ) = a⁻¹ := by
    rw [complex_inv_eq_recipUr_recipUi hre him]; apply Complex.ext <;> simp [hr, hi]
  rw [← mul_assoc, hmul]

private lemma one_lt_abs_recipUr_of_one_lt_sq_add_sq {ar ai : ℝ} (har : ar ≠ 0)
    (hsq : 1 < ar ^ 2 + ai ^ 2) : 1 < |recipUr ar ai| := by
  by_contra hle; push Not at hle
  have har_le : |ar| ≤ 1 := le_trans (abs_le_abs_recipUr ar ai) hle
  have hmul : |ar| * |recipUr ar ai| = ar ^ 2 + ai ^ 2 := by
    rw [abs_recipUr_eq har, mul_div_cancel₀ _ (abs_ne_zero.mpr har)]
  have hprod_le : |ar| * |recipUr ar ai| ≤ 1 :=
    (mul_le_mul har_le hle (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  linarith

/-- Lower and upper reciprocal bounds in Case 3 when both parts of `a` are normal
(`smallestNormal fmt ≤ |ar|`, `smallestNormal fmt ≤ |ai|`) and
`invSmallestNormal fmt < |recipUr ar ai| ∨ invSmallestNormal fmt < |recipUi ar ai|`. -/
theorem normal_case3_invSmallestNormal_bounds (fmt : BinaryFormat) {ar ai : ℝ}
    (har_sf : smallestNormal fmt ≤ |ar|) (hai_sf : smallestNormal fmt ≤ |ai|)
    (hbig : invSmallestNormal fmt < |recipUr ar ai| ∨
      invSmallestNormal fmt < |recipUi ar ai|) :
    1 < ar ^ 2 + ai ^ 2 ∧ 1 < |recipUr ar ai| ∧ 1 < |recipUi ar ai| ∧
      smallestNormal fmt < smallestNormal fmt * |recipUr ar ai| ∧
      smallestNormal fmt < smallestNormal fmt * |recipUi ar ai| ∧
      (smallestNormal fmt * |recipUr ar ai|)⁻¹ < invSmallestNormal fmt ∧
      (smallestNormal fmt * |recipUi ar ai|)⁻¹ < invSmallestNormal fmt := by
  have hsf_pos := smallestNormal_pos fmt
  have har : ar ≠ 0 := abs_pos.mp (lt_of_lt_of_le hsf_pos har_sf)
  have hai : ai ≠ 0 := abs_pos.mp (lt_of_lt_of_le hsf_pos hai_sf)
  have hsq : 1 < ar ^ 2 + ai ^ 2 := by
    rcases hbig with hur | hui
    · have hm : |ar| * |recipUr ar ai| = ar ^ 2 + ai ^ 2 := by
        rw [abs_recipUr_eq har, mul_div_cancel₀ _ (abs_ne_zero.mpr har)]
      calc (1 : ℝ) = smallestNormal fmt * invSmallestNormal fmt :=
            (smallestNormal_mul_invSmallestNormal fmt).symm
        _ < smallestNormal fmt * |recipUr ar ai| := mul_lt_mul_of_pos_left hur hsf_pos
        _ ≤ |ar| * |recipUr ar ai| := mul_le_mul_of_nonneg_right har_sf (abs_nonneg _)
        _ = ar ^ 2 + ai ^ 2 := hm
    · have hm : |ai| * |recipUi ar ai| = ar ^ 2 + ai ^ 2 := by
        rw [abs_recipUi_eq hai, mul_div_cancel₀ _ (abs_ne_zero.mpr hai)]
      calc (1 : ℝ) = smallestNormal fmt * invSmallestNormal fmt :=
            (smallestNormal_mul_invSmallestNormal fmt).symm
        _ < smallestNormal fmt * |recipUi ar ai| := mul_lt_mul_of_pos_left hui hsf_pos
        _ ≤ |ai| * |recipUi ar ai| := mul_le_mul_of_nonneg_right hai_sf (abs_nonneg _)
        _ = ar ^ 2 + ai ^ 2 := hm
  have hur1 := one_lt_abs_recipUr_of_one_lt_sq_add_sq har hsq
  have hui1 : 1 < |recipUi ar ai| := by
    rw [recipUi_eq_recipUr_swap]; exact one_lt_abs_recipUr_of_one_lt_sq_add_sq hai (by linarith)
  have hsf_ur := lt_mul_of_one_lt_right hsf_pos hur1
  have hsf_ui := lt_mul_of_one_lt_right hsf_pos hui1
  have hinv_eq : (smallestNormal fmt)⁻¹ = invSmallestNormal fmt :=
    (invSmallestNormal_eq_inv_smallestNormal fmt).symm
  exact ⟨hsq, hur1, hui1, hsf_ur, hsf_ui,
    hinv_eq ▸ (inv_lt_inv₀ (lt_trans hsf_pos hsf_ur) hsf_pos).mpr hsf_ur,
    hinv_eq ▸ (inv_lt_inv₀ (lt_trans hsf_pos hsf_ui) hsf_pos).mpr hsf_ui⟩

end ExactIdentities

/-! ### Small-denominator bounds (Remark on small UR) -/

section SmallUR

open FloatingPoint

/-- Bounds implied by `|recipUr ar ai| < c` for `0 < c`, `ar ≠ 0`, `ai ≠ 0`. -/
theorem smallUR_bounds {c ar ai : ℝ} (hc : 0 < c) (har : ar ≠ 0) (hai : ai ≠ 0)
    (hur : |recipUr ar ai| < c) :
    |ar| < c ∧ ar ^ 2 + ai ^ 2 < c ^ 2 ∧ |recipUi ar ai| < c ^ 2 / |ai| := by
  have har_lt : |ar| < c := lt_of_le_of_lt (abs_le_abs_recipUr ar ai) hur
  have hmul : ar ^ 2 + ai ^ 2 = |ar| * |recipUr ar ai| := by
    rw [abs_recipUr_eq har, mul_div_cancel₀ _ (abs_ne_zero.mpr har)]
  have hsq_lt : ar ^ 2 + ai ^ 2 < c ^ 2 := by
    rw [hmul, sq]; exact mul_lt_mul' har_lt.le hur (abs_nonneg _) hc
  exact ⟨har_lt, hsq_lt, by
    rw [abs_recipUi_eq hai]; exact div_lt_div_of_pos_right hsq_lt (abs_pos.mpr hai)⟩

/-- Non-strict squared-norm bound `ar ^ 2 + ai ^ 2 ≤ c ^ 2` when `|recipUr ar ai| < c`. -/
theorem sq_add_sq_le_of_abs_recipUr_lt {c ar ai : ℝ} (hc : 0 < c) (har : ar ≠ 0)
    (hur : |recipUr ar ai| < c) : ar ^ 2 + ai ^ 2 ≤ c ^ 2 := by
  have har_lt : |ar| < c := lt_of_le_of_lt (abs_le_abs_recipUr ar ai) hur
  have hmul : ar ^ 2 + ai ^ 2 = |ar| * |recipUr ar ai| := by
    rw [abs_recipUr_eq har, mul_div_cancel₀ _ (abs_ne_zero.mpr har)]
  rw [hmul, sq]; exact mul_le_mul har_lt.le hur.le (abs_nonneg _) hc.le

/-- Non-strict reciprocal bound `|recipUi ar ai| ≤ c ^ 2 / |ai|` when `|recipUr ar ai| < c`. -/
theorem abs_recipUi_le_of_abs_recipUr_lt {c ar ai : ℝ} (hc : 0 < c) (har : ar ≠ 0)
    (hai : ai ≠ 0) (hur : |recipUr ar ai| < c) : |recipUi ar ai| ≤ c ^ 2 / |ai| :=
  (smallUR_bounds hc har hai hur).2.2.le

/-- IEEE-754 `smallestNormal` bounds when `|recipUr ar ai| < smallestNormal fmt`
(`ar ≠ 0`, `ai ≠ 0`). -/
theorem smallUR_ieee_bounds (fmt : BinaryFormat) {ar ai : ℝ} (har : ar ≠ 0) (hai : ai ≠ 0)
    (hur : |recipUr ar ai| < smallestNormal fmt) :
    |ar| < smallestNormal fmt ∧ |ai| < smallestNormal fmt ∧
      ar ^ 2 + ai ^ 2 ≤ (smallestNormal fmt) ^ 2 ∧
      |recipUi ar ai| ≤ (smallestNormal fmt) ^ 2 / |ai| := by
  obtain ⟨har_lt, hsq_lt, hui_lt⟩ := smallUR_bounds (smallestNormal_pos fmt) har hai hur
  have hai_lt : |ai| < smallestNormal fmt := by
    rw [← abs_of_pos (smallestNormal_pos fmt)]
    exact sq_lt_sq.mp (lt_of_le_of_lt (by linarith [sq_nonneg ar]) hsq_lt)
  exact ⟨har_lt, hai_lt, hsq_lt.le, hui_lt.le⟩

/-- Non-overlap of small and large cases when `(fmt.fracBits : ℤ) ≤ -2 * fmt.minNormalExponent`:
for nonzero `ar, ai` with `IsFiniteBinaryFloat fmt ai` and `|recipUr ar ai| < smallestNormal fmt`,
`|recipUi ar ai| < invSmallestNormal fmt`. -/
theorem smallUR_invSmallestNormal_of_isFiniteBinaryFloat (fmt : BinaryFormat) {ar ai : ℝ}
    (hai_fp : IsFiniteBinaryFloat fmt ai) (har : ar ≠ 0) (hai : ai ≠ 0)
    (hur : |recipUr ar ai| < smallestNormal fmt)
    (hfmt : (fmt.fracBits : ℤ) ≤ -2 * fmt.minNormalExponent) :
    |recipUi ar ai| < invSmallestNormal fmt := by
  have hai_ulp := smallestSubnormal_le_abs_of_isFiniteBinaryFloat hai_fp hai
  have hui_lt := (smallUR_bounds (smallestNormal_pos fmt) har hai hur).2.2
  have hdiv_le : (smallestNormal fmt) ^ 2 / |ai| ≤
      (smallestNormal fmt) ^ 2 / smallestSubnormal fmt :=
    div_le_div_of_nonneg_left (sq_nonneg (smallestNormal fmt)) (smallestSubnormal_pos fmt) hai_ulp
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hpow_eq : (smallestNormal fmt) ^ 2 / smallestSubnormal fmt =
      (2 : ℝ) ^ (fmt.minNormalExponent + (fmt.fracBits : ℤ)) := by
    rw [smallestNormal_def, smallestSubnormal_def, sq, ← zpow_add₀ h2ne, ← zpow_sub₀ h2ne]
    congr 1; ring
  have hpow_le : (2 : ℝ) ^ (fmt.minNormalExponent + (fmt.fracBits : ℤ)) ≤
      invSmallestNormal fmt := by
    rw [invSmallestNormal_def]
    exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  exact lt_of_lt_of_le (lt_of_lt_of_le hui_lt hdiv_le) (hpow_eq ▸ hpow_le)

/-- Symmetric non-overlap bound: if `IsFiniteBinaryFloat fmt ar` and
`|recipUi ar ai| < smallestNormal fmt` for nonzero `ar, ai` with
`(fmt.fracBits : ℤ) ≤ -2 * fmt.minNormalExponent`, then
`|recipUr ar ai| < invSmallestNormal fmt`. -/
theorem smallUI_invSmallestNormal_of_isFiniteBinaryFloat (fmt : BinaryFormat) {ar ai : ℝ}
    (har_fp : IsFiniteBinaryFloat fmt ar) (har : ar ≠ 0) (hai : ai ≠ 0)
    (hui : |recipUi ar ai| < smallestNormal fmt)
    (hfmt : (fmt.fracBits : ℤ) ≤ -2 * fmt.minNormalExponent) :
    |recipUr ar ai| < invSmallestNormal fmt := by
  rw [← recipUi_eq_recipUr_swap]
  exact smallUR_invSmallestNormal_of_isFiniteBinaryFloat fmt har_fp hai har hui hfmt

/-- IEEE-754 `binary32Format` satisfies `(fracBits : ℤ) ≤ -2 * minNormalExponent`. -/
theorem binary32Format_fracBits_le :
    (binary32Format.fracBits : ℤ) ≤ -2 * binary32Format.minNormalExponent := by
  rw [binary32Format_minNormalExponent, binary32Format_def]; norm_num

/-- IEEE-754 `binary64Format` satisfies `(fracBits : ℤ) ≤ -2 * minNormalExponent`. -/
theorem binary64Format_fracBits_le :
    (binary64Format.fracBits : ℤ) ≤ -2 * binary64Format.minNormalExponent := by
  rw [binary64Format_minNormalExponent, binary64Format_def]; norm_num

end SmallUR

/-! ### Extended complex arithmetic and the reciprocal scaling algorithm -/

section ExtendedComplexAlgorithm

open FloatingPoint

/-- Extended IEEE-754 complex value represented as a pair of extended floats `(re, im)`. -/
@[ext] structure ExtComplex where
  /-- Real part. -/
  re : ExtFloat
  /-- Imaginary part. -/
  im : ExtFloat

namespace ExtComplex

/-- Embed a mathematical complex number into `ExtComplex`. -/
def ofComplex (z : ℂ) : ExtComplex := ⟨.finite z.re, .finite z.im⟩
theorem ofComplex_def (z : ℂ) : ofComplex z = ⟨.finite z.re, .finite z.im⟩ := by rfl
@[simp, grind =] theorem ofComplex_re (z : ℂ) : (ofComplex z).re = .finite z.re := by rfl
@[simp, grind =] theorem ofComplex_im (z : ℂ) : (ofComplex z).im = .finite z.im := by rfl

/-- Project an `ExtComplex` to `ℂ` via `ExtFloat.toReal` on each component. -/
def toComplex (z : ExtComplex) : ℂ := ⟨z.re.toReal, z.im.toReal⟩
theorem toComplex_def (z : ExtComplex) : z.toComplex = ⟨z.re.toReal, z.im.toReal⟩ := by rfl
@[simp, grind =] theorem toComplex_re (z : ExtComplex) : z.toComplex.re = z.re.toReal := by rfl
@[simp, grind =] theorem toComplex_im (z : ExtComplex) : z.toComplex.im = z.im.toReal := by rfl
@[simp, grind =] theorem toComplex_ofComplex (z : ℂ) : (ofComplex z).toComplex = z := by
  apply Complex.ext <;> simp

/-- Boolean predicate checking whether both components of an `ExtComplex` are finite. -/
def isFinite (z : ExtComplex) : Bool := z.re.isFinite && z.im.isFinite
theorem isFinite_def (z : ExtComplex) : z.isFinite = (z.re.isFinite && z.im.isFinite) := by rfl
@[simp, grind =] theorem isFinite_mk (r i : ExtFloat) :
    (ExtComplex.mk r i).isFinite = (r.isFinite && i.isFinite) := by rfl
@[simp, grind =] theorem isFinite_ofComplex (z : ℂ) : (ofComplex z).isFinite = true := by
  simp [isFinite_def]

/-- Boolean predicate checking whether either component of an `ExtComplex` is `nan`. -/
def hasNaN (z : ExtComplex) : Bool := z.re.isNaN || z.im.isNaN
theorem hasNaN_def (z : ExtComplex) : z.hasNaN = (z.re.isNaN || z.im.isNaN) := by rfl
@[simp, grind =] theorem hasNaN_mk (r i : ExtFloat) :
    (ExtComplex.mk r i).hasNaN = (r.isNaN || i.isNaN) := by rfl
@[simp, grind =] theorem hasNaN_ofComplex (z : ℂ) : (ofComplex z).hasNaN = false := by
  simp [hasNaN_def]

/-- Boolean predicate checking whether either component of an `ExtComplex` is infinite. -/
def hasInf (z : ExtComplex) : Bool := z.re.isInf || z.im.isInf
theorem hasInf_def (z : ExtComplex) : z.hasInf = (z.re.isInf || z.im.isInf) := by rfl
@[simp, grind =] theorem hasInf_mk (r i : ExtFloat) :
    (ExtComplex.mk r i).hasInf = (r.isInf || i.isInf) := by rfl
@[simp, grind =] theorem hasInf_ofComplex (z : ℂ) : (ofComplex z).hasInf = false := by
  simp [hasInf_def]

end ExtComplex

/-- Extended IEEE-754 complex multiplication `(wr * zr - wi * zi, wr * zi + wi * zr)`. -/
noncomputable def extComplexMul (fmt : BinaryFormat) (w z : ExtComplex) : ExtComplex :=
  ⟨extSub fmt (extMul fmt w.re z.re) (extMul fmt w.im z.im),
    extAdd fmt (extMul fmt w.re z.im) (extMul fmt w.im z.re)⟩
theorem extComplexMul_def (fmt : BinaryFormat) (w z : ExtComplex) :
    extComplexMul fmt w z = ⟨extSub fmt (extMul fmt w.re z.re) (extMul fmt w.im z.im),
      extAdd fmt (extMul fmt w.re z.im) (extMul fmt w.im z.re)⟩ := by rfl
@[simp, grind =] theorem extComplexMul_re (fmt : BinaryFormat) (w z : ExtComplex) :
    (extComplexMul fmt w z).re = extSub fmt (extMul fmt w.re z.re) (extMul fmt w.im z.im) := by
  rfl
@[simp, grind =] theorem extComplexMul_im (fmt : BinaryFormat) (w z : ExtComplex) :
    (extComplexMul fmt w z).im = extAdd fmt (extMul fmt w.re z.im) (extMul fmt w.im z.re) := by
  rfl

/-- Extended IEEE-754 scaling of a complex value `z` by a real scalar `c`. -/
noncomputable def extRealComplexMul (fmt : BinaryFormat) (c : ExtFloat) (z : ExtComplex) :
    ExtComplex := ⟨extMul fmt c z.re, extMul fmt c z.im⟩
theorem extRealComplexMul_def (fmt : BinaryFormat) (c : ExtFloat) (z : ExtComplex) :
    extRealComplexMul fmt c z = ⟨extMul fmt c z.re, extMul fmt c z.im⟩ := by rfl
@[simp, grind =] theorem extRealComplexMul_re (fmt : BinaryFormat) (c : ExtFloat)
    (z : ExtComplex) : (extRealComplexMul fmt c z).re = extMul fmt c z.re := by rfl
@[simp, grind =] theorem extRealComplexMul_im (fmt : BinaryFormat) (c : ExtFloat)
    (z : ExtComplex) : (extRealComplexMul fmt c z).im = extMul fmt c z.im := by rfl

/-- Extended IEEE-754 scaling of a complex value `z` by a purely imaginary scalar `i * c`. -/
noncomputable def extImagComplexMul (fmt : BinaryFormat) (c : ExtFloat) (z : ExtComplex) :
    ExtComplex := ⟨extMul fmt c.extNeg z.im, extMul fmt c z.re⟩
theorem extImagComplexMul_def (fmt : BinaryFormat) (c : ExtFloat) (z : ExtComplex) :
    extImagComplexMul fmt c z = ⟨extMul fmt c.extNeg z.im, extMul fmt c z.re⟩ := by rfl
@[simp, grind =] theorem extImagComplexMul_re (fmt : BinaryFormat) (c : ExtFloat)
    (z : ExtComplex) : (extImagComplexMul fmt c z).re = extMul fmt c.extNeg z.im := by rfl
@[simp, grind =] theorem extImagComplexMul_im (fmt : BinaryFormat) (c : ExtFloat)
    (z : ExtComplex) : (extImagComplexMul fmt c z).im = extMul fmt c z.re := by rfl

/-- Safe-range predicate lifted to `ExtFloat`. -/
def extInSafeRange (fmt : BinaryFormat) : ExtFloat → Prop
  | .finite x => inSafeRange fmt x | _ => False
theorem extInSafeRange_def (fmt : BinaryFormat) (z : ExtFloat) :
    extInSafeRange fmt z = match z with | .finite x => inSafeRange fmt x | _ => False := by
  cases z <;> rfl
@[simp, grind =] theorem extInSafeRange_finite (fmt : BinaryFormat) (x : ℝ) :
    extInSafeRange fmt (.finite x) ↔ inSafeRange fmt x := by rfl
@[simp, grind =] theorem extInSafeRange_inf (fmt : BinaryFormat) (s : Bool) :
    extInSafeRange fmt (.inf s) ↔ False := by rfl
@[simp, grind =] theorem extInSafeRange_nan (fmt : BinaryFormat) :
    extInSafeRange fmt .nan ↔ False := by rfl

/-- `extInSafeRange` implies finiteness and safe magnitude bounds on `toReal`. -/
theorem extInSafeRange_iff_isFinite_and_bounds (fmt : BinaryFormat) (z : ExtFloat) :
    extInSafeRange fmt z ↔
      (z.isFinite = true ∧ smallestNormal fmt ≤ |z.toReal| ∧
        |z.toReal| ≤ invSmallestNormal fmt) := by
  cases z <;> simp [inSafeRange_iff]

/-- Extended IEEE-754 evaluation of `UR = AR + AI * (AI / AR)`. -/
noncomputable def extUr (fmt : BinaryFormat) (ar ai : ExtFloat) : ExtFloat :=
  extAdd fmt ar (extMul fmt ai (extDiv fmt ai ar))
theorem extUr_def (fmt : BinaryFormat) (ar ai : ExtFloat) :
    extUr fmt ar ai = extAdd fmt ar (extMul fmt ai (extDiv fmt ai ar)) := by rfl

/-- Extended IEEE-754 evaluation of `UI = AI + AR * (AR / AI)`. -/
noncomputable def extUi (fmt : BinaryFormat) (ar ai : ExtFloat) : ExtFloat :=
  extAdd fmt ai (extMul fmt ar (extDiv fmt ar ai))
theorem extUi_def (fmt : BinaryFormat) (ar ai : ExtFloat) :
    extUi fmt ar ai = extAdd fmt ai (extMul fmt ar (extDiv fmt ar ai)) := by rfl
/-- Symmetry `extUi fmt ar ai = extUr fmt ai ar`. -/
theorem extUi_eq_extUr_swap (fmt : BinaryFormat) (ar ai : ExtFloat) :
    extUi fmt ar ai = extUr fmt ai ar := by rfl

/-- Extended IEEE-754 evaluation of scaled `UR = SFMIN * AR + ((SFMIN * AI) / AR) * AI`. -/
noncomputable def extUrScaled (fmt : BinaryFormat) (ar ai : ExtFloat) : ExtFloat :=
  extAdd fmt (extMul fmt (.finite (smallestNormal fmt)) ar)
    (extMul fmt (extDiv fmt (extMul fmt (.finite (smallestNormal fmt)) ai) ar) ai)
theorem extUrScaled_def (fmt : BinaryFormat) (ar ai : ExtFloat) :
    extUrScaled fmt ar ai = extAdd fmt (extMul fmt (.finite (smallestNormal fmt)) ar)
      (extMul fmt (extDiv fmt (extMul fmt (.finite (smallestNormal fmt)) ai) ar) ai) := by rfl

/-- Extended IEEE-754 evaluation of scaled `UI = SFMIN * AI + ((SFMIN * AR) / AI) * AR`. -/
noncomputable def extUiScaled (fmt : BinaryFormat) (ar ai : ExtFloat) : ExtFloat :=
  extAdd fmt (extMul fmt (.finite (smallestNormal fmt)) ai)
    (extMul fmt (extDiv fmt (extMul fmt (.finite (smallestNormal fmt)) ar) ai) ar)
theorem extUiScaled_def (fmt : BinaryFormat) (ar ai : ExtFloat) :
    extUiScaled fmt ar ai = extAdd fmt (extMul fmt (.finite (smallestNormal fmt)) ai)
      (extMul fmt (extDiv fmt (extMul fmt (.finite (smallestNormal fmt)) ar) ai) ar) := by rfl
/-- Symmetry `extUiScaled fmt ar ai = extUrScaled fmt ai ar`. -/
theorem extUiScaled_eq_extUrScaled_swap (fmt : BinaryFormat) (ar ai : ExtFloat) :
    extUiScaled fmt ar ai = extUrScaled fmt ai ar := by rfl

@[simp, grind =] theorem extUr_nan_left (fmt : BinaryFormat) (ai : ExtFloat) :
    extUr fmt .nan ai = .nan := by simp [extUr_def]
@[simp, grind =] theorem extUr_nan_right (fmt : BinaryFormat) (ar : ExtFloat) :
    extUr fmt ar .nan = .nan := by simp [extUr_def]
@[simp, grind =] theorem extUi_nan_left (fmt : BinaryFormat) (ai : ExtFloat) :
    extUi fmt .nan ai = .nan := by simp [extUi_def]
@[simp, grind =] theorem extUi_nan_right (fmt : BinaryFormat) (ar : ExtFloat) :
    extUi fmt ar .nan = .nan := by simp [extUi_def]
@[simp, grind =] theorem extUr_inf_inf (fmt : BinaryFormat) (s₁ s₂ : Bool) :
    extUr fmt (.inf s₁) (.inf s₂) = .nan := by simp [extUr_def]
@[simp, grind =] theorem extUi_inf_inf (fmt : BinaryFormat) (s₁ s₂ : Bool) :
    extUi fmt (.inf s₁) (.inf s₂) = .nan := by simp [extUi_def]
@[simp, grind =] theorem extUr_inf_finite (fmt : BinaryFormat) (s : Bool) (y : ℝ) :
    extUr fmt (.inf s) (.finite y) = .inf s := by simp [extUr_def]
@[simp, grind =] theorem extUr_finite_inf (fmt : BinaryFormat) (x : ℝ) (s : Bool) :
    extUr fmt (.finite x) (.inf s) = .inf (decide (x < 0)) := by simp [extUr_def]
@[simp, grind =] theorem extUi_inf_finite (fmt : BinaryFormat) (s : Bool) (y : ℝ) :
    extUi fmt (.inf s) (.finite y) = .inf (decide (y < 0)) := extUr_finite_inf fmt y s
@[simp, grind =] theorem extUi_finite_inf (fmt : BinaryFormat) (x : ℝ) (s : Bool) :
    extUi fmt (.finite x) (.inf s) = .inf s := extUr_inf_finite fmt s x

/-- Branch cases of the complex reciprocal scaling algorithm. -/
inductive RecipBranch where
  /-- Case 1 (`a.im = 0`) without scaling (`2n` operations). -/
  | case1Safe
  /-- Case 1 (`a.im = 0`) with `smallestNormal` rescaling (`4n` operations). -/
  | case1Scaled
  /-- Case 2 (`a.re = 0`, `a.im ≠ 0`) without scaling (`2n` operations). -/
  | case2Safe
  /-- Case 2 (`a.re = 0`, `a.im ≠ 0`) with `smallestNormal` rescaling (`4n` operations). -/
  | case2Scaled
  /-- Case 3(a): both `u_r` and `u_i` in the safe range (`6n` operations). -/
  | case3a
  /-- Case 3(b): small-denominator underflow-avoidance scaling by `smallestNormal` (`8n` ops). -/
  | case3b
  /-- Case 3(c)(i): input contains infinity or NaN (`6n` operations). -/
  | case3ci
  /-- Case 3(c)(ii): overflow in `u_r` or `u_i` on finite nonzero inputs (`8n` operations). -/
  | case3cii
  /-- Case 3(c)(iii): remaining large-denominator scaling by `smallestNormal` (`8n` operations). -/
  | case3ciii
  deriving DecidableEq

/-- Classify the execution branch of the reciprocal scaling algorithm on `a`. -/
noncomputable def classifyBranch (fmt : BinaryFormat) (a : ExtComplex) : RecipBranch :=
  if a.im.isFinite = true ∧ a.im.toReal = 0 then
    if (a.re.isFinite = true ∧ smallestNormal fmt ≤ |a.re.toReal| ∧
          |a.re.toReal| ≤ invSmallestNormal fmt) ∨
        (a.re.isFinite = true ∧ a.re.toReal = 0) ∨ a.re.isFinite = false then .case1Safe
    else .case1Scaled
  else if a.re.isFinite = true ∧ a.re.toReal = 0 then
    if (a.im.isFinite = true ∧ smallestNormal fmt ≤ |a.im.toReal| ∧
          |a.im.toReal| ≤ invSmallestNormal fmt) ∨
        a.im.isFinite = false then .case2Safe
    else .case2Scaled
  else
    let ur := extUr fmt a.re a.im; let ui := extUi fmt a.re a.im
    if (ur.isFinite = true ∧ smallestNormal fmt ≤ |ur.toReal| ∧
          |ur.toReal| ≤ invSmallestNormal fmt) ∧
        (ui.isFinite = true ∧ smallestNormal fmt ≤ |ui.toReal| ∧
          |ui.toReal| ≤ invSmallestNormal fmt) then .case3a
    else if (ur.isFinite = true ∧ |ur.toReal| < smallestNormal fmt) ∨
        (ui.isFinite = true ∧ |ui.toReal| < smallestNormal fmt) then .case3b
    else if a.re.isInf = true ∨ a.im.isInf = true ∨
        a.re.isNaN = true ∨ a.im.isNaN = true then .case3ci
    else if ur.isInf = true ∨ ui.isInf = true then .case3cii else .case3ciii

theorem classifyBranch_def (fmt : BinaryFormat) (a : ExtComplex) :
    classifyBranch fmt a =
      if a.im.isFinite = true ∧ a.im.toReal = 0 then
        if (a.re.isFinite = true ∧ smallestNormal fmt ≤ |a.re.toReal| ∧
              |a.re.toReal| ≤ invSmallestNormal fmt) ∨
            (a.re.isFinite = true ∧ a.re.toReal = 0) ∨ a.re.isFinite = false then .case1Safe
        else .case1Scaled
      else if a.re.isFinite = true ∧ a.re.toReal = 0 then
        if (a.im.isFinite = true ∧ smallestNormal fmt ≤ |a.im.toReal| ∧
              |a.im.toReal| ≤ invSmallestNormal fmt) ∨
            a.im.isFinite = false then .case2Safe
        else .case2Scaled
      else
        let ur := extUr fmt a.re a.im; let ui := extUi fmt a.re a.im
        if (ur.isFinite = true ∧ smallestNormal fmt ≤ |ur.toReal| ∧
              |ur.toReal| ≤ invSmallestNormal fmt) ∧
            (ui.isFinite = true ∧ smallestNormal fmt ≤ |ui.toReal| ∧
              |ui.toReal| ≤ invSmallestNormal fmt) then .case3a
        else if (ur.isFinite = true ∧ |ur.toReal| < smallestNormal fmt) ∨
            (ui.isFinite = true ∧ |ui.toReal| < smallestNormal fmt) then .case3b
        else if a.re.isInf = true ∨ a.im.isInf = true ∨
            a.re.isNaN = true ∨ a.im.isNaN = true then .case3ci
        else if ur.isInf = true ∨ ui.isInf = true then .case3cii else .case3ciii := by rfl

private lemma extFloat_eq_finite_zero_iff (z : ExtFloat) :
    z = .finite 0 ↔ z.isFinite = true ∧ z.toReal = 0 := by cases z <;> simp

/-- Case 1 safe branch characterization. -/
theorem classifyBranch_eq_case1Safe (fmt : BinaryFormat) {a : ExtComplex}
    (him : a.im = .finite 0)
    (hre : (a.re.isFinite = true ∧ extInSafeRange fmt a.re) ∨
      a.re = .finite 0 ∨ a.re.isFinite = false) : classifyBranch fmt a = .case1Safe := by
  rw [classifyBranch_def, ite_eq_left ((extFloat_eq_finite_zero_iff a.im).mp him)]
  refine ite_eq_left ?_
  rcases hre with ⟨_, hs⟩ | hz | hnf
  · exact Or.inl ((extInSafeRange_iff_isFinite_and_bounds fmt a.re).mp hs)
  · exact Or.inr (Or.inl ((extFloat_eq_finite_zero_iff a.re).mp hz))
  · exact Or.inr (Or.inr hnf)

/-- Case 1 scaled branch characterization. -/
theorem classifyBranch_eq_case1Scaled (fmt : BinaryFormat) {a : ExtComplex}
    (him : a.im = .finite 0) (hf : a.re.isFinite = true) (hnz : a.re ≠ .finite 0)
    (hnsafe : ¬ extInSafeRange fmt a.re) : classifyBranch fmt a = .case1Scaled := by
  rw [classifyBranch_def, ite_eq_left ((extFloat_eq_finite_zero_iff a.im).mp him)]
  refine ite_eq_right ?_; rintro (hs | hz | hnf)
  · exact hnsafe ((extInSafeRange_iff_isFinite_and_bounds fmt a.re).mpr hs)
  · exact hnz ((extFloat_eq_finite_zero_iff a.re).mpr hz)
  · simp [hf] at hnf

/-- Case 2 safe branch characterization. -/
theorem classifyBranch_eq_case2Safe (fmt : BinaryFormat) {a : ExtComplex}
    (him : a.im ≠ .finite 0) (hre : a.re = .finite 0)
    (hsafe : extInSafeRange fmt a.im ∨ a.im.isFinite = false) :
    classifyBranch fmt a = .case2Safe := by
  rw [classifyBranch_def, ite_eq_right (by rwa [← extFloat_eq_finite_zero_iff]),
    ite_eq_left ((extFloat_eq_finite_zero_iff a.re).mp hre)]
  refine ite_eq_left ?_; rcases hsafe with hs | hnf
  · exact Or.inl ((extInSafeRange_iff_isFinite_and_bounds fmt a.im).mp hs)
  · exact Or.inr hnf

/-- Case 2 scaled branch characterization. -/
theorem classifyBranch_eq_case2Scaled (fmt : BinaryFormat) {a : ExtComplex}
    (him : a.im ≠ .finite 0) (hre : a.re = .finite 0) (hf : a.im.isFinite = true)
    (hnsafe : ¬ extInSafeRange fmt a.im) : classifyBranch fmt a = .case2Scaled := by
  rw [classifyBranch_def, ite_eq_right (by rwa [← extFloat_eq_finite_zero_iff]),
    ite_eq_left ((extFloat_eq_finite_zero_iff a.re).mp hre)]
  refine ite_eq_right ?_; rintro (hs | hnf)
  · exact hnsafe ((extInSafeRange_iff_isFinite_and_bounds fmt a.im).mpr hs)
  · simp [hf] at hnf

private lemma classifyBranch_case3_step (fmt : BinaryFormat) {a : ExtComplex}
    (him : a.im ≠ .finite 0) (hre : a.re ≠ .finite 0) :
    classifyBranch fmt a =
      let ur := extUr fmt a.re a.im; let ui := extUi fmt a.re a.im
      if (ur.isFinite = true ∧ smallestNormal fmt ≤ |ur.toReal| ∧
            |ur.toReal| ≤ invSmallestNormal fmt) ∧
          (ui.isFinite = true ∧ smallestNormal fmt ≤ |ui.toReal| ∧
            |ui.toReal| ≤ invSmallestNormal fmt) then .case3a
      else if (ur.isFinite = true ∧ |ur.toReal| < smallestNormal fmt) ∨
          (ui.isFinite = true ∧ |ui.toReal| < smallestNormal fmt) then .case3b
      else if a.re.isInf = true ∨ a.im.isInf = true ∨
          a.re.isNaN = true ∨ a.im.isNaN = true then .case3ci
      else if ur.isInf = true ∨ ui.isInf = true then .case3cii else .case3ciii := by
  rw [classifyBranch_def, ite_eq_right (by rwa [← extFloat_eq_finite_zero_iff]),
    ite_eq_right (by rwa [← extFloat_eq_finite_zero_iff])]

private lemma classifyBranch_case3c_step (fmt : BinaryFormat) {a : ExtComplex}
    (him : a.im ≠ .finite 0) (hre : a.re ≠ .finite 0)
    (hnsafe : ¬ (extInSafeRange fmt (extUr fmt a.re a.im) ∧
      extInSafeRange fmt (extUi fmt a.re a.im)))
    (hnsmall : ¬ ((extUr fmt a.re a.im).isFinite = true ∧
        |(extUr fmt a.re a.im).toReal| < smallestNormal fmt ∨
      (extUi fmt a.re a.im).isFinite = true ∧
        |(extUi fmt a.re a.im).toReal| < smallestNormal fmt)) :
    classifyBranch fmt a =
      if a.re.isInf = true ∨ a.im.isInf = true ∨ a.re.isNaN = true ∨ a.im.isNaN = true then
        .case3ci
      else if (extUr fmt a.re a.im).isInf = true ∨
          (extUi fmt a.re a.im).isInf = true then .case3cii
      else .case3ciii := by
  rw [classifyBranch_case3_step fmt him hre,
    ite_eq_right (fun ⟨h1, h2⟩ ↦ hnsafe ⟨(extInSafeRange_iff_isFinite_and_bounds fmt _).mpr h1,
      (extInSafeRange_iff_isFinite_and_bounds fmt _).mpr h2⟩), ite_eq_right hnsmall]

/-- Case 3(a) branch characterization. -/
theorem classifyBranch_eq_case3a (fmt : BinaryFormat) {a : ExtComplex}
    (him : a.im ≠ .finite 0) (hre : a.re ≠ .finite 0)
    (hur : extInSafeRange fmt (extUr fmt a.re a.im))
    (hui : extInSafeRange fmt (extUi fmt a.re a.im)) : classifyBranch fmt a = .case3a := by
  rw [classifyBranch_case3_step fmt him hre]
  exact ite_eq_left ⟨(extInSafeRange_iff_isFinite_and_bounds fmt _).mp hur,
    (extInSafeRange_iff_isFinite_and_bounds fmt _).mp hui⟩

/-- Case 3(b) branch characterization. -/
theorem classifyBranch_eq_case3b (fmt : BinaryFormat) {a : ExtComplex}
    (him : a.im ≠ .finite 0) (hre : a.re ≠ .finite 0)
    (hnsafe : ¬ (extInSafeRange fmt (extUr fmt a.re a.im) ∧
      extInSafeRange fmt (extUi fmt a.re a.im)))
    (hsmall : (extUr fmt a.re a.im).isFinite = true ∧
        |(extUr fmt a.re a.im).toReal| < smallestNormal fmt ∨
      (extUi fmt a.re a.im).isFinite = true ∧
        |(extUi fmt a.re a.im).toReal| < smallestNormal fmt) :
    classifyBranch fmt a = .case3b := by
  rw [classifyBranch_case3_step fmt him hre,
    ite_eq_right (fun ⟨h1, h2⟩ ↦ hnsafe ⟨(extInSafeRange_iff_isFinite_and_bounds fmt _).mpr h1,
      (extInSafeRange_iff_isFinite_and_bounds fmt _).mpr h2⟩), ite_eq_left hsmall]

/-- Case 3(c)(i) branch characterization. -/
theorem classifyBranch_eq_case3ci (fmt : BinaryFormat) {a : ExtComplex}
    (him : a.im ≠ .finite 0) (hre : a.re ≠ .finite 0)
    (hnsafe : ¬ (extInSafeRange fmt (extUr fmt a.re a.im) ∧
      extInSafeRange fmt (extUi fmt a.re a.im)))
    (hnsmall : ¬ ((extUr fmt a.re a.im).isFinite = true ∧
        |(extUr fmt a.re a.im).toReal| < smallestNormal fmt ∨
      (extUi fmt a.re a.im).isFinite = true ∧
        |(extUi fmt a.re a.im).toReal| < smallestNormal fmt))
    (hnfin : a.re.isInf = true ∨ a.im.isInf = true ∨ a.re.isNaN = true ∨ a.im.isNaN = true) :
    classifyBranch fmt a = .case3ci := by
  rw [classifyBranch_case3c_step fmt him hre hnsafe hnsmall, ite_eq_left hnfin]

/-- Case 3(c)(ii) branch characterization. -/
theorem classifyBranch_eq_case3cii (fmt : BinaryFormat) {a : ExtComplex}
    (him : a.im ≠ .finite 0) (hre : a.re ≠ .finite 0)
    (hnsafe : ¬ (extInSafeRange fmt (extUr fmt a.re a.im) ∧
      extInSafeRange fmt (extUi fmt a.re a.im)))
    (hnsmall : ¬ ((extUr fmt a.re a.im).isFinite = true ∧
        |(extUr fmt a.re a.im).toReal| < smallestNormal fmt ∨
      (extUi fmt a.re a.im).isFinite = true ∧
        |(extUi fmt a.re a.im).toReal| < smallestNormal fmt))
    (hfin : ¬ (a.re.isInf = true ∨ a.im.isInf = true ∨ a.re.isNaN = true ∨ a.im.isNaN = true))
    (hinf : (extUr fmt a.re a.im).isInf = true ∨ (extUi fmt a.re a.im).isInf = true) :
    classifyBranch fmt a = .case3cii := by
  rw [classifyBranch_case3c_step fmt him hre hnsafe hnsmall, ite_eq_right hfin, ite_eq_left hinf]

/-- Case 3(c)(iii) branch characterization. -/
theorem classifyBranch_eq_case3ciii (fmt : BinaryFormat) {a : ExtComplex}
    (him : a.im ≠ .finite 0) (hre : a.re ≠ .finite 0)
    (hnsafe : ¬ (extInSafeRange fmt (extUr fmt a.re a.im) ∧
      extInSafeRange fmt (extUi fmt a.re a.im)))
    (hnsmall : ¬ ((extUr fmt a.re a.im).isFinite = true ∧
        |(extUr fmt a.re a.im).toReal| < smallestNormal fmt ∨
      (extUi fmt a.re a.im).isFinite = true ∧
        |(extUi fmt a.re a.im).toReal| < smallestNormal fmt))
    (hfin : ¬ (a.re.isInf = true ∨ a.im.isInf = true ∨ a.re.isNaN = true ∨ a.im.isNaN = true))
    (hninf : ¬ ((extUr fmt a.re a.im).isInf = true ∨ (extUi fmt a.re a.im).isInf = true)) :
    classifyBranch fmt a = .case3ciii := by
  rw [classifyBranch_case3c_step fmt him hre hnsafe hnsmall, ite_eq_right hfin, ite_eq_right hninf]

/-- If `classifyBranch fmt a = .case3a`, both `extUr` and `extUi` lie in `extInSafeRange fmt`. -/
theorem extInSafeRange_of_classifyBranch_case3a {fmt : BinaryFormat} {a : ExtComplex}
    (h : classifyBranch fmt a = .case3a) :
    extInSafeRange fmt (extUr fmt a.re a.im) ∧ extInSafeRange fmt (extUi fmt a.re a.im) := by
  by_cases him : a.im = .finite 0
  · rw [classifyBranch_def, ite_eq_left ((extFloat_eq_finite_zero_iff a.im).mp him)] at h
    split_ifs at h
  · by_cases hre : a.re = .finite 0
    · rw [classifyBranch_def, ite_eq_right (by rwa [← extFloat_eq_finite_zero_iff]),
        ite_eq_left ((extFloat_eq_finite_zero_iff a.re).mp hre)] at h
      split_ifs at h
    · rw [classifyBranch_case3_step fmt him hre] at h; by_contra hnsafe
      rw [ite_eq_right (fun ⟨h1, h2⟩ ↦ hnsafe
        ⟨(extInSafeRange_iff_isFinite_and_bounds fmt _).mpr h1,
          (extInSafeRange_iff_isFinite_and_bounds fmt _).mpr h2⟩)] at h
      split_ifs at h

/-- Apply one step of the reciprocal scaling algorithm to `z` with denominator `a`. -/
noncomputable def extRecipApply (fmt : BinaryFormat) (a z : ExtComplex) : ExtComplex :=
  match classifyBranch fmt a with
  | .case1Safe => extRealComplexMul fmt (extDiv fmt (.finite 1) a.re) z
  | .case1Scaled =>
    if |a.re.toReal| < smallestNormal fmt then
      extRealComplexMul fmt (extDiv fmt (.finite 1) (.finite (smallestNormal fmt)))
        (extRealComplexMul fmt (extDiv fmt (.finite (smallestNormal fmt)) a.re) z)
    else
      extRealComplexMul fmt
        (extDiv fmt (.finite 1) (extMul fmt (.finite (smallestNormal fmt)) a.re))
        (extRealComplexMul fmt (.finite (smallestNormal fmt)) z)
  | .case2Safe => extImagComplexMul fmt (extDiv fmt (.finite (-1)) a.im) z
  | .case2Scaled =>
    if |a.im.toReal| < smallestNormal fmt then
      extRealComplexMul fmt (extDiv fmt (.finite 1) (.finite (smallestNormal fmt)))
        (extImagComplexMul fmt (extDiv fmt (.finite (-smallestNormal fmt)) a.im) z)
    else
      extImagComplexMul fmt
        (extDiv fmt (.finite (-1)) (extMul fmt (.finite (smallestNormal fmt)) a.im))
        (extRealComplexMul fmt (.finite (smallestNormal fmt)) z)
  | .case3a | .case3ci => extComplexMul fmt ⟨extDiv fmt (.finite 1) (extUr fmt a.re a.im),
      (extDiv fmt (.finite 1) (extUi fmt a.re a.im)).extNeg⟩ z
  | .case3b => extRealComplexMul fmt (extDiv fmt (.finite 1) (.finite (smallestNormal fmt)))
      (extComplexMul fmt ⟨extDiv fmt (.finite (smallestNormal fmt)) (extUr fmt a.re a.im),
        (extDiv fmt (.finite (smallestNormal fmt)) (extUi fmt a.re a.im)).extNeg⟩ z)
  | .case3cii => extComplexMul fmt ⟨extDiv fmt (.finite 1) (extUrScaled fmt a.re a.im),
      (extDiv fmt (.finite 1) (extUiScaled fmt a.re a.im)).extNeg⟩
      (extRealComplexMul fmt (.finite (smallestNormal fmt)) z)
  | .case3ciii => extComplexMul fmt
      ⟨extDiv fmt (.finite 1) (extMul fmt (.finite (smallestNormal fmt)) (extUr fmt a.re a.im)),
        (extDiv fmt (.finite 1)
          (extMul fmt (.finite (smallestNormal fmt)) (extUi fmt a.re a.im))).extNeg⟩
      (extRealComplexMul fmt (.finite (smallestNormal fmt)) z)

theorem extRecipApply_def (fmt : BinaryFormat) (a z : ExtComplex) :
    extRecipApply fmt a z = match classifyBranch fmt a with
      | .case1Safe => extRealComplexMul fmt (extDiv fmt (.finite 1) a.re) z
      | .case1Scaled =>
        if |a.re.toReal| < smallestNormal fmt then
          extRealComplexMul fmt (extDiv fmt (.finite 1) (.finite (smallestNormal fmt)))
            (extRealComplexMul fmt (extDiv fmt (.finite (smallestNormal fmt)) a.re) z)
        else
          extRealComplexMul fmt
            (extDiv fmt (.finite 1) (extMul fmt (.finite (smallestNormal fmt)) a.re))
            (extRealComplexMul fmt (.finite (smallestNormal fmt)) z)
      | .case2Safe => extImagComplexMul fmt (extDiv fmt (.finite (-1)) a.im) z
      | .case2Scaled =>
        if |a.im.toReal| < smallestNormal fmt then
          extRealComplexMul fmt (extDiv fmt (.finite 1) (.finite (smallestNormal fmt)))
            (extImagComplexMul fmt (extDiv fmt (.finite (-smallestNormal fmt)) a.im) z)
        else
          extImagComplexMul fmt
            (extDiv fmt (.finite (-1)) (extMul fmt (.finite (smallestNormal fmt)) a.im))
            (extRealComplexMul fmt (.finite (smallestNormal fmt)) z)
      | .case3a | .case3ci => extComplexMul fmt ⟨extDiv fmt (.finite 1) (extUr fmt a.re a.im),
          (extDiv fmt (.finite 1) (extUi fmt a.re a.im)).extNeg⟩ z
      | .case3b => extRealComplexMul fmt (extDiv fmt (.finite 1) (.finite (smallestNormal fmt)))
          (extComplexMul fmt ⟨extDiv fmt (.finite (smallestNormal fmt)) (extUr fmt a.re a.im),
            (extDiv fmt (.finite (smallestNormal fmt)) (extUi fmt a.re a.im)).extNeg⟩ z)
      | .case3cii => extComplexMul fmt ⟨extDiv fmt (.finite 1) (extUrScaled fmt a.re a.im),
          (extDiv fmt (.finite 1) (extUiScaled fmt a.re a.im)).extNeg⟩
          (extRealComplexMul fmt (.finite (smallestNormal fmt)) z)
      | .case3ciii => extComplexMul fmt
          ⟨extDiv fmt (.finite 1)
              (extMul fmt (.finite (smallestNormal fmt)) (extUr fmt a.re a.im)),
            (extDiv fmt (.finite 1)
              (extMul fmt (.finite (smallestNormal fmt)) (extUi fmt a.re a.im))).extNeg⟩
          (extRealComplexMul fmt (.finite (smallestNormal fmt)) z) := by rfl

@[simp] theorem extRecipApply_of_case1Safe {fmt : BinaryFormat} {a : ExtComplex}
    (h : classifyBranch fmt a = .case1Safe) (z : ExtComplex) :
    extRecipApply fmt a z = extRealComplexMul fmt (extDiv fmt (.finite 1) a.re) z := by
  rw [extRecipApply_def, h]
@[simp] theorem extRecipApply_of_case1Scaled {fmt : BinaryFormat} {a : ExtComplex}
    (h : classifyBranch fmt a = .case1Scaled) (z : ExtComplex) :
    extRecipApply fmt a z = if |a.re.toReal| < smallestNormal fmt then
      extRealComplexMul fmt (extDiv fmt (.finite 1) (.finite (smallestNormal fmt)))
        (extRealComplexMul fmt (extDiv fmt (.finite (smallestNormal fmt)) a.re) z)
    else
      extRealComplexMul fmt
        (extDiv fmt (.finite 1) (extMul fmt (.finite (smallestNormal fmt)) a.re))
        (extRealComplexMul fmt (.finite (smallestNormal fmt)) z) := by
  rw [extRecipApply_def, h]
@[simp] theorem extRecipApply_of_case2Safe {fmt : BinaryFormat} {a : ExtComplex}
    (h : classifyBranch fmt a = .case2Safe) (z : ExtComplex) :
    extRecipApply fmt a z = extImagComplexMul fmt (extDiv fmt (.finite (-1)) a.im) z := by
  rw [extRecipApply_def, h]
@[simp] theorem extRecipApply_of_case2Scaled {fmt : BinaryFormat} {a : ExtComplex}
    (h : classifyBranch fmt a = .case2Scaled) (z : ExtComplex) :
    extRecipApply fmt a z = if |a.im.toReal| < smallestNormal fmt then
      extRealComplexMul fmt (extDiv fmt (.finite 1) (.finite (smallestNormal fmt)))
        (extImagComplexMul fmt (extDiv fmt (.finite (-smallestNormal fmt)) a.im) z)
    else
      extImagComplexMul fmt
        (extDiv fmt (.finite (-1)) (extMul fmt (.finite (smallestNormal fmt)) a.im))
        (extRealComplexMul fmt (.finite (smallestNormal fmt)) z) := by
  rw [extRecipApply_def, h]
@[simp] theorem extRecipApply_of_case3a {fmt : BinaryFormat} {a : ExtComplex}
    (h : classifyBranch fmt a = .case3a) (z : ExtComplex) :
    extRecipApply fmt a z = extComplexMul fmt ⟨extDiv fmt (.finite 1) (extUr fmt a.re a.im),
      (extDiv fmt (.finite 1) (extUi fmt a.re a.im)).extNeg⟩ z := by
  rw [extRecipApply_def, h]
@[simp] theorem extRecipApply_of_case3b {fmt : BinaryFormat} {a : ExtComplex}
    (h : classifyBranch fmt a = .case3b) (z : ExtComplex) :
    extRecipApply fmt a z =
      extRealComplexMul fmt (extDiv fmt (.finite 1) (.finite (smallestNormal fmt)))
        (extComplexMul fmt ⟨extDiv fmt (.finite (smallestNormal fmt)) (extUr fmt a.re a.im),
          (extDiv fmt (.finite (smallestNormal fmt)) (extUi fmt a.re a.im)).extNeg⟩ z) := by
  rw [extRecipApply_def, h]
@[simp] theorem extRecipApply_of_case3ci {fmt : BinaryFormat} {a : ExtComplex}
    (h : classifyBranch fmt a = .case3ci) (z : ExtComplex) :
    extRecipApply fmt a z = extComplexMul fmt ⟨extDiv fmt (.finite 1) (extUr fmt a.re a.im),
      (extDiv fmt (.finite 1) (extUi fmt a.re a.im)).extNeg⟩ z := by
  rw [extRecipApply_def, h]
@[simp] theorem extRecipApply_of_case3cii {fmt : BinaryFormat} {a : ExtComplex}
    (h : classifyBranch fmt a = .case3cii) (z : ExtComplex) :
    extRecipApply fmt a z = extComplexMul fmt ⟨extDiv fmt (.finite 1) (extUrScaled fmt a.re a.im),
      (extDiv fmt (.finite 1) (extUiScaled fmt a.re a.im)).extNeg⟩
      (extRealComplexMul fmt (.finite (smallestNormal fmt)) z) := by
  rw [extRecipApply_def, h]
@[simp] theorem extRecipApply_of_case3ciii {fmt : BinaryFormat} {a : ExtComplex}
    (h : classifyBranch fmt a = .case3ciii) (z : ExtComplex) :
    extRecipApply fmt a z = extComplexMul fmt
      ⟨extDiv fmt (.finite 1) (extMul fmt (.finite (smallestNormal fmt)) (extUr fmt a.re a.im)),
        (extDiv fmt (.finite 1)
          (extMul fmt (.finite (smallestNormal fmt)) (extUi fmt a.re a.im))).extNeg⟩
      (extRealComplexMul fmt (.finite (smallestNormal fmt)) z) := by
  rw [extRecipApply_def, h]

/-- Scale an `ι`-indexed extended complex vector `x` by the reciprocal of `a`. -/
noncomputable def extRecipScale {ι : Type*} (fmt : BinaryFormat) (a : ExtComplex)
    (x : ι → ExtComplex) : ι → ExtComplex := fun i ↦ extRecipApply fmt a (x i)
theorem extRecipScale_def {ι : Type*} (fmt : BinaryFormat) (a : ExtComplex)
    (x : ι → ExtComplex) : extRecipScale fmt a x = fun i ↦ extRecipApply fmt a (x i) := by rfl
@[simp, grind =] theorem extRecipScale_apply {ι : Type*} (fmt : BinaryFormat) (a : ExtComplex)
    (x : ι → ExtComplex) (i : ι) :
    extRecipScale fmt a x i = extRecipApply fmt a (x i) := by rfl

/-- Asymptotic per-vector operation count (`2n`, `4n`, `6n`, or `8n`) of `extRecipScale`. -/
noncomputable def extRecipScaleOpCount (fmt : BinaryFormat) (a : ExtComplex) (n : ℕ) : ℕ :=
  match classifyBranch fmt a with
  | .case1Safe | .case2Safe => 2 * n | .case1Scaled | .case2Scaled => 4 * n
  | .case3a | .case3ci => 6 * n | .case3b | .case3cii | .case3ciii => 8 * n
theorem extRecipScaleOpCount_def (fmt : BinaryFormat) (a : ExtComplex) (n : ℕ) :
    extRecipScaleOpCount fmt a n = match classifyBranch fmt a with
      | .case1Safe | .case2Safe => 2 * n | .case1Scaled | .case2Scaled => 4 * n
      | .case3a | .case3ci => 6 * n | .case3b | .case3cii | .case3ciii => 8 * n := by rfl

@[simp] theorem extRecipScaleOpCount_case1Safe {fmt : BinaryFormat} {a : ExtComplex}
    (h : classifyBranch fmt a = .case1Safe) (n : ℕ) :
    extRecipScaleOpCount fmt a n = 2 * n := by rw [extRecipScaleOpCount_def, h]
@[simp] theorem extRecipScaleOpCount_case2Safe {fmt : BinaryFormat} {a : ExtComplex}
    (h : classifyBranch fmt a = .case2Safe) (n : ℕ) :
    extRecipScaleOpCount fmt a n = 2 * n := by rw [extRecipScaleOpCount_def, h]
@[simp] theorem extRecipScaleOpCount_case1Scaled {fmt : BinaryFormat} {a : ExtComplex}
    (h : classifyBranch fmt a = .case1Scaled) (n : ℕ) :
    extRecipScaleOpCount fmt a n = 4 * n := by rw [extRecipScaleOpCount_def, h]
@[simp] theorem extRecipScaleOpCount_case2Scaled {fmt : BinaryFormat} {a : ExtComplex}
    (h : classifyBranch fmt a = .case2Scaled) (n : ℕ) :
    extRecipScaleOpCount fmt a n = 4 * n := by rw [extRecipScaleOpCount_def, h]
@[simp] theorem extRecipScaleOpCount_case3a {fmt : BinaryFormat} {a : ExtComplex}
    (h : classifyBranch fmt a = .case3a) (n : ℕ) :
    extRecipScaleOpCount fmt a n = 6 * n := by rw [extRecipScaleOpCount_def, h]
@[simp] theorem extRecipScaleOpCount_case3ci {fmt : BinaryFormat} {a : ExtComplex}
    (h : classifyBranch fmt a = .case3ci) (n : ℕ) :
    extRecipScaleOpCount fmt a n = 6 * n := by rw [extRecipScaleOpCount_def, h]
@[simp] theorem extRecipScaleOpCount_case3b {fmt : BinaryFormat} {a : ExtComplex}
    (h : classifyBranch fmt a = .case3b) (n : ℕ) :
    extRecipScaleOpCount fmt a n = 8 * n := by rw [extRecipScaleOpCount_def, h]
@[simp] theorem extRecipScaleOpCount_case3cii {fmt : BinaryFormat} {a : ExtComplex}
    (h : classifyBranch fmt a = .case3cii) (n : ℕ) :
    extRecipScaleOpCount fmt a n = 8 * n := by rw [extRecipScaleOpCount_def, h]
@[simp] theorem extRecipScaleOpCount_case3ciii {fmt : BinaryFormat} {a : ExtComplex}
    (h : classifyBranch fmt a = .case3ciii) (n : ℕ) :
    extRecipScaleOpCount fmt a n = 8 * n := by rw [extRecipScaleOpCount_def, h]

/-- Naive elementwise complex division operation count `13 * n` for an `n`-element vector. -/
def complexDivOpCount (n : ℕ) : ℕ := 13 * n
theorem complexDivOpCount_def (n : ℕ) : complexDivOpCount n = 13 * n := by rfl

/-- Universal operation-count bound `extRecipScaleOpCount fmt a n ≤ 8 * n`. -/
theorem extRecipScaleOpCount_le_eight_mul (fmt : BinaryFormat) (a : ExtComplex) (n : ℕ) :
    extRecipScaleOpCount fmt a n ≤ 8 * n := by
  rw [extRecipScaleOpCount_def]
  cases classifyBranch fmt a <;> dsimp <;> exact Nat.mul_le_mul_right n (by decide)

/-- `extRecipScaleOpCount fmt a n ≤ complexDivOpCount n` for all inputs. -/
theorem extRecipScaleOpCount_le_complexDivOpCount (fmt : BinaryFormat) (a : ExtComplex) (n : ℕ) :
    extRecipScaleOpCount fmt a n ≤ complexDivOpCount n := by
  rw [complexDivOpCount_def]
  exact le_trans (extRecipScaleOpCount_le_eight_mul fmt a n) (Nat.mul_le_mul_right n (by decide))

end ExtendedComplexAlgorithm

/-! ### Section 2 invariants and subnormal overflow boundary counterexample -/

section AlgorithmInvariants

open FloatingPoint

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

private lemma rnBinade_smallestNormal_le_abs (fmt : BinaryFormat) {x : ℝ}
    (hx : smallestNormal fmt ≤ |x|) : smallestNormal fmt ≤ |rnBinade fmt.precision x| := by
  have hp1 : 1 ≤ fmt.precision := fmt.one_le_precision
  have habs : |rnBinade fmt.precision x| = rnBinade fmt.precision |x| := by
    rcases le_total 0 x with h0 | h0
    · rw [abs_of_nonneg h0]
      exact abs_of_nonneg (by simpa [rnBinade_zero] using rnBinade_mono hp1 h0)
    · have hle : rnBinade fmt.precision x ≤ 0 := by
        simpa [rnBinade_zero] using rnBinade_mono hp1 h0
      rw [abs_of_nonpos hle, ← rnBinade_neg, abs_of_nonpos h0]
  rw [habs]
  exact (smallestNormal_def fmt ▸ rnBinade_zpow_two hp1 fmt.minNormalExponent) ▸
    rnBinade_mono hp1 hx

private lemma rnFormat_smallestNormal_le_abs (fmt : BinaryFormat) {x y : ℝ}
    (hx : smallestNormal fmt ≤ |x|) (h : rnFormat fmt x = .finite y) :
    smallestNormal fmt ≤ |y| := by
  have hlt : |x| < overflowThreshold fmt := by
    by_contra hge; push Not at hge
    rw [rnFormat_eq_inf_of_overflowThreshold_le fmt hge] at h; cases h
  rw [rnFormat_eq_finite_rnBinade fmt hx hlt] at h; injection h with hy; subst hy
  exact rnBinade_smallestNormal_le_abs fmt hx

/-- Overflow of `extDiv` propagates to `extUr fmt (.finite x) (.finite y) = .inf (decide (x < 0))`.
-/
theorem extUr_eq_inf_of_div_overflow (fmt : BinaryFormat) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hov : overflowThreshold fmt ≤ |y / x|) :
    extUr fmt (.finite x) (.finite y) = .inf (decide (x < 0)) := by
  have hsign : xor (decide (y < 0)) (decide (y / x < 0)) = decide (x < 0) := by
    rcases lt_or_gt_of_ne hx with hx_lt | hx_gt <;> rcases lt_or_gt_of_ne hy with hy_lt | hy_gt
    · simp [hx_lt, hy_lt, not_lt.mpr (div_pos_of_neg_of_neg hy_lt hx_lt).le]
    · simp [hx_lt, not_lt.mpr hy_gt.le, div_neg_of_pos_of_neg hy_gt hx_lt]
    · simp [not_lt.mpr hx_gt.le, hy_lt, div_neg_of_neg_of_pos hy_lt hx_gt]
    · simp [not_lt.mpr hx_gt.le, not_lt.mpr hy_gt.le, not_lt.mpr (div_pos hy_gt hx_gt).le]
  rw [extUr_def, extDiv_finite_finite_of_ne_zero fmt y hx,
    rnFormat_eq_inf_of_overflowThreshold_le fmt hov, extMul_finite_inf, ite_eq_right hy, hsign,
    extAdd_finite_inf]

/-- Overflow of `extMul` propagates to `extUr fmt (.finite x) (.finite y)`. -/
theorem extUr_eq_inf_of_mul_overflow (fmt : BinaryFormat) {x y q : ℝ}
    (hdiv : extDiv fmt (.finite y) (.finite x) = .finite q)
    (hov : overflowThreshold fmt ≤ |y * q|) :
    extUr fmt (.finite x) (.finite y) = .inf (decide (y * q < 0)) := by
  rw [extUr_def, hdiv, extMul_finite_finite, rnFormat_eq_inf_of_overflowThreshold_le fmt hov,
    extAdd_finite_inf]

/-- Overflow of `extAdd` propagates to `extUr fmt (.finite x) (.finite y)`. -/
theorem extUr_eq_inf_of_add_overflow (fmt : BinaryFormat) {x y q r : ℝ}
    (hdiv : extDiv fmt (.finite y) (.finite x) = .finite q)
    (hmul : extMul fmt (.finite y) (.finite q) = .finite r)
    (hov : overflowThreshold fmt ≤ |x + r|) :
    extUr fmt (.finite x) (.finite y) = .inf (decide (x + r < 0)) := by
  rw [extUr_def, hdiv, hmul, extAdd_finite_finite, rnFormat_eq_inf_of_overflowThreshold_le fmt hov]

/-- Overflow of `extDiv` propagates to `extUi fmt (.finite x) (.finite y) = .inf (decide (y < 0))`.
-/
theorem extUi_eq_inf_of_div_overflow (fmt : BinaryFormat) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hov : overflowThreshold fmt ≤ |x / y|) :
    extUi fmt (.finite x) (.finite y) = .inf (decide (y < 0)) :=
  extUr_eq_inf_of_div_overflow fmt hy hx hov

/-- Overflow of `extMul` propagates to `extUi fmt (.finite x) (.finite y)`. -/
theorem extUi_eq_inf_of_mul_overflow (fmt : BinaryFormat) {x y q : ℝ}
    (hdiv : extDiv fmt (.finite x) (.finite y) = .finite q)
    (hov : overflowThreshold fmt ≤ |x * q|) :
    extUi fmt (.finite x) (.finite y) = .inf (decide (x * q < 0)) :=
  extUr_eq_inf_of_mul_overflow fmt hdiv hov

/-- Overflow of `extAdd` propagates to `extUi fmt (.finite x) (.finite y)`. -/
theorem extUi_eq_inf_of_add_overflow (fmt : BinaryFormat) {x y q r : ℝ}
    (hdiv : extDiv fmt (.finite x) (.finite y) = .finite q)
    (hmul : extMul fmt (.finite x) (.finite q) = .finite r)
    (hov : overflowThreshold fmt ≤ |y + r|) :
    extUi fmt (.finite x) (.finite y) = .inf (decide (y + r < 0)) :=
  extUr_eq_inf_of_add_overflow fmt hdiv hmul hov

/-- When `ar ≠ 0`, `extUr fmt (.finite ar) (.finite ai)` never evaluates to `.nan`. -/
theorem extUr_ne_nan_of_ne_zero (fmt : BinaryFormat) {ar : ℝ} (har : ar ≠ 0) (ai : ℝ) :
    extUr fmt (.finite ar) (.finite ai) ≠ .nan := by
  rw [extUr_def, extDiv_finite_finite_of_ne_zero fmt ai har]
  cases hq : rnFormat fmt (ai / ar) with
  | nan => exact absurd hq (rnFormat_ne_nan fmt _)
  | inf s =>
    have hai : ai ≠ 0 := by
      intro h0; rw [h0, zero_div, rnFormat_zero] at hq; cases hq
    rw [extMul_finite_inf, ite_eq_right hai, extAdd_finite_inf]; simp
  | finite q =>
    rw [extMul_finite_finite]
    cases hm : rnFormat fmt (ai * q) with
    | nan => exact absurd hm (rnFormat_ne_nan fmt _)
    | inf s => simp
    | finite r => rw [extAdd_finite_finite]; exact rnFormat_ne_nan fmt _

/-- Normal inputs (`smallestNormal fmt ≤ |ar|`) never produce `.nan` in `extUr`. -/
theorem extUr_normal_not_nan (fmt : BinaryFormat) {ar : ℝ} (har : smallestNormal fmt ≤ |ar|)
    (ai : ℝ) : (extUr fmt (.finite ar) (.finite ai)).isNaN = false := by
  have har_ne : ar ≠ 0 := abs_pos.mp (lt_of_lt_of_le (smallestNormal_pos fmt) har)
  cases hu : extUr fmt (.finite ar) (.finite ai) with
  | nan => exact absurd hu (extUr_ne_nan_of_ne_zero fmt har_ne ai)
  | finite _ => simp
  | inf _ => simp

/-- Exact characterization of when `extUr fmt ar ai = .nan` under `ar ≠ .finite 0`: `extUr`
returns `.nan` iff `ar` or `ai` is `.nan`, or both `ar` and `ai` are infinite. -/
theorem extUr_eq_nan_iff (fmt : BinaryFormat) {ar ai : ExtFloat} (har : ar ≠ .finite 0) :
    extUr fmt ar ai = .nan ↔
      ar.isNaN = true ∨ ai.isNaN = true ∨ (ar.isInf = true ∧ ai.isInf = true) := by
  rcases ar with x | s₁ | _
  · rcases ai with y | s₂ | _
    · have hx : x ≠ 0 := by intro h0; subst h0; exact har rfl
      simpa using extUr_ne_nan_of_ne_zero fmt hx y
    · simp
    · simp
  · rcases ai with y | s₂ | _ <;> simp
  · simp

/-- Exact characterization of when `extUi fmt ar ai = .nan` under `ai ≠ .finite 0`: `extUi`
returns `.nan` iff `ar` or `ai` is `.nan`, or both `ar` and `ai` are infinite. -/
theorem extUi_eq_nan_iff (fmt : BinaryFormat) {ar ai : ExtFloat} (hai : ai ≠ .finite 0) :
    extUi fmt ar ai = .nan ↔
      ar.isNaN = true ∨ ai.isNaN = true ∨ (ar.isInf = true ∧ ai.isInf = true) := by
  rw [extUi_eq_extUr_swap, extUr_eq_nan_iff fmt hai]
  refine ⟨?_, ?_⟩
  · rintro (h | h | ⟨h1, h2⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
  · rintro (h | h | ⟨h1, h2⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h2, h1⟩)

private lemma extUr_abs_le_sum_of_finite (fmt : BinaryFormat) {ar ai u : ℝ} (har : ar ≠ 0)
    (hu : extUr fmt (.finite ar) (.finite ai) = .finite u) :
    ∃ r : ℝ, rnFormat fmt (ar + r) = .finite u ∧ |ar| ≤ |ar + r| := by
  rw [extUr_def, extDiv_finite_finite_of_ne_zero fmt ai har] at hu
  cases hq : rnFormat fmt (ai / ar) with
  | nan => exact absurd hq (rnFormat_ne_nan fmt (ai / ar))
  | inf s =>
    have hai : ai ≠ 0 := by
      intro h0; rw [h0, zero_div, rnFormat_zero] at hq; cases hq
    rw [hq, extMul_finite_inf, ite_eq_right hai, extAdd_finite_inf] at hu; cases hu
  | finite q =>
    have hq_sign : 0 ≤ ar * (ai * q) := by
      have h1 : 0 ≤ (ai / ar) * q := rnFormat_mul_same_sign fmt hq
      rw [show ar * (ai * q) = ar ^ 2 * ((ai / ar) * q) by field_simp]
      exact mul_nonneg (sq_nonneg ar) h1
    rw [hq, extMul_finite_finite] at hu
    cases hm : rnFormat fmt (ai * q) with
    | nan => exact absurd hm (rnFormat_ne_nan fmt (ai * q))
    | inf s => rw [hm, extAdd_finite_inf] at hu; cases hu
    | finite r =>
      have hr_sign : 0 ≤ ar * r := by
        by_cases h0 : ai * q = 0
        · rw [h0, rnFormat_zero] at hm; injection hm with hr; subst hr; simp
        · have h2 := rnFormat_mul_same_sign fmt hm
          have hprod : 0 ≤ (ar * r) * (ai * q) ^ 2 := by
            rw [show (ar * r) * (ai * q) ^ 2 = (ar * (ai * q)) * ((ai * q) * r) by ring]
            exact mul_nonneg hq_sign h2
          exact nonneg_of_mul_nonneg_left hprod (sq_pos_of_ne_zero h0)
      have har_le : |ar| ≤ |ar + r| := by
        have hsq : |ar| ^ 2 ≤ |ar + r| ^ 2 := by rw [sq_abs, sq_abs]; nlinarith [sq_nonneg r]
        exact sq_le_sq.mp (by simpa [sq_abs] using hsq)
      rw [hm, extAdd_finite_finite] at hu
      exact ⟨r, hu, har_le⟩

/-- Non-vanishing of `extUr` on nonzero finite IEEE-754 floats `ar` (covering subnormals). -/
theorem extUr_ne_zero_of_isFiniteBinaryFloat (fmt : BinaryFormat) {ar : ℝ}
    (har_fp : IsFiniteBinaryFloat fmt ar) (har : ar ≠ 0) (ai : ExtFloat) :
    extUr fmt (.finite ar) ai ≠ .finite 0 := by
  rcases ai with y | s | _
  · intro hzero
    obtain ⟨r, hrn, har_le⟩ := extUr_abs_le_sum_of_finite fmt har hzero
    have hsub_le : smallestSubnormal fmt ≤ |ar + r| :=
      le_trans (smallestSubnormal_le_abs_of_isFiniteBinaryFloat har_fp har) har_le
    by_cases hov : overflowThreshold fmt ≤ |ar + r|
    · rw [rnFormat_eq_inf_of_overflowThreshold_le fmt hov] at hrn; cases hrn
    · by_cases hsub : |ar + r| < smallestNormal fmt
      · rw [rnFormat_def, ite_eq_right hov, ite_eq_left hsub] at hrn
        injection hrn with hz
        have hre0 : roundEven ((ar + r) / smallestSubnormal fmt) = 0 := by
          exact_mod_cast (mul_eq_zero.mp hz).resolve_right (smallestSubnormal_pos fmt).ne'
        have hdiv1 : 1 ≤ |(ar + r) / smallestSubnormal fmt| := by
          rw [abs_div, abs_of_pos (smallestSubnormal_pos fmt),
            one_le_div (smallestSubnormal_pos fmt)]
          exact hsub_le
        rcases le_or_gt 0 ((ar + r) / smallestSubnormal fmt) with hnn | hneg
        · rw [abs_of_nonneg hnn] at hdiv1
          have h1 : (1 : ℤ) ≤ roundEven ((ar + r) / smallestSubnormal fmt) := by
            simpa [roundEven_one] using roundEven_mono hdiv1
          omega
        · rw [abs_of_neg hneg] at hdiv1
          have hm1 : roundEven ((ar + r) / smallestSubnormal fmt) ≤ (-1 : ℤ) := by
            simpa using roundEven_mono (by linarith : (ar + r) / smallestSubnormal fmt ≤ -1)
          omega
      · have hsf := rnFormat_smallestNormal_le_abs fmt (not_lt.mp hsub) hrn
        rw [abs_zero] at hsf; linarith [smallestNormal_pos fmt]
  · simp
  · simp

/-- Non-vanishing of `extUi` on nonzero finite IEEE-754 floats `ai` (covering subnormals). -/
theorem extUi_ne_zero_of_isFiniteBinaryFloat (fmt : BinaryFormat) (ar : ExtFloat) {ai : ℝ}
    (hai_fp : IsFiniteBinaryFloat fmt ai) (hai : ai ≠ 0) :
    extUi fmt ar (.finite ai) ≠ .finite 0 :=
  extUr_ne_zero_of_isFiniteBinaryFloat fmt hai_fp hai ar

/-- Non-vanishing of `extUr fmt ar ai` whenever `ar ≠ .finite 0` and any finite `ar` satisfies
`IsFiniteBinaryFloat fmt`. -/
theorem extUr_ne_zero (fmt : BinaryFormat) {ar : ExtFloat} (har : ar ≠ .finite 0)
    (har_fp : ∀ x : ℝ, ar = .finite x → IsFiniteBinaryFloat fmt x) (ai : ExtFloat) :
    extUr fmt ar ai ≠ .finite 0 := by
  rcases ar with x | s | _
  · exact extUr_ne_zero_of_isFiniteBinaryFloat fmt (har_fp x rfl)
      (fun h0 ↦ har (by subst h0; rfl)) ai
  · rcases ai with y | s' | _ <;> simp
  · simp

/-- Non-vanishing of `extUi fmt ar ai` whenever `ai ≠ .finite 0` and any finite `ai` satisfies
`IsFiniteBinaryFloat fmt`. -/
theorem extUi_ne_zero (fmt : BinaryFormat) {ar ai : ExtFloat} (hai : ai ≠ .finite 0)
    (hai_fp : ∀ y : ℝ, ai = .finite y → IsFiniteBinaryFloat fmt y) :
    extUi fmt ar ai ≠ .finite 0 :=
  extUr_ne_zero fmt hai hai_fp ar

/-- A normal real component (`smallestNormal fmt ≤ |ar|`) never produces a finite `extUr` with
magnitude strictly below `smallestNormal fmt`, for any imaginary component `ai : ℝ`. -/
theorem extUr_normal_not_small (fmt : BinaryFormat) {ar : ℝ}
    (har : smallestNormal fmt ≤ |ar|) (ai : ℝ) :
    ¬ ((extUr fmt (.finite ar) (.finite ai)).isFinite = true ∧
      |(extUr fmt (.finite ar) (.finite ai)).toReal| < smallestNormal fmt) := by
  have har_ne : ar ≠ 0 := abs_pos.mp (lt_of_lt_of_le (smallestNormal_pos fmt) har)
  cases hu : extUr fmt (.finite ar) (.finite ai) with
  | nan => simp
  | inf s => simp
  | finite u =>
    obtain ⟨r, hrn, har_le⟩ := extUr_abs_le_sum_of_finite fmt har_ne hu
    have hsf := rnFormat_smallestNormal_le_abs fmt (le_trans har har_le) hrn
    rintro ⟨_, hlt⟩; simp only [ExtFloat.toReal_finite] at hlt; linarith

/-- Normal inputs (`smallestNormal fmt ≤ |ar|` and `smallestNormal fmt ≤ |ai|`) never take branch
`.case3b`. -/
theorem classifyBranch_ne_case3b_of_normal (fmt : BinaryFormat) {ar ai : ℝ}
    (har : smallestNormal fmt ≤ |ar|) (hai : smallestNormal fmt ≤ |ai|) :
    classifyBranch fmt (ExtComplex.ofComplex ⟨ar, ai⟩) ≠ .case3b := by
  have har_ne : ar ≠ 0 := abs_pos.mp (lt_of_lt_of_le (smallestNormal_pos fmt) har)
  have hai_ne : ai ≠ 0 := abs_pos.mp (lt_of_lt_of_le (smallestNormal_pos fmt) hai)
  have hur := extUr_normal_not_small fmt har ai
  have hui : ¬ ((extUi fmt (.finite ar) (.finite ai)).isFinite = true ∧
      |(extUi fmt (.finite ar) (.finite ai)).toReal| < smallestNormal fmt) := by
    rw [extUi_eq_extUr_swap]; exact extUr_normal_not_small fmt hai ar
  rw [classifyBranch_case3_step fmt (by simp [hai_ne]) (by simp [har_ne])]
  by_cases hsafe : ((extUr fmt (.finite ar) (.finite ai)).isFinite = true ∧
      smallestNormal fmt ≤ |(extUr fmt (.finite ar) (.finite ai)).toReal| ∧
      |(extUr fmt (.finite ar) (.finite ai)).toReal| ≤ invSmallestNormal fmt) ∧
      ((extUi fmt (.finite ar) (.finite ai)).isFinite = true ∧
      smallestNormal fmt ≤ |(extUi fmt (.finite ar) (.finite ai)).toReal| ∧
      |(extUi fmt (.finite ar) (.finite ai)).toReal| ≤ invSmallestNormal fmt)
  · simp only [ExtComplex.ofComplex_re, ExtComplex.ofComplex_im]; rw [ite_eq_left hsafe]; simp
  · simp only [ExtComplex.ofComplex_re, ExtComplex.ofComplex_im]
    rw [ite_eq_right hsafe, ite_eq_right (not_or.mpr ⟨hur, hui⟩)]; split_ifs <;> simp

/-- NaN propagation when `a.re = .nan`. -/
theorem extRecipApply_hasNaN_of_re_nan (fmt : BinaryFormat) {a : ExtComplex} (ha : a.re = .nan)
    (z : ExtComplex) : (extRecipApply fmt a z).hasNaN = true := by
  by_cases him : a.im = .finite 0
  · have hbr := classifyBranch_eq_case1Safe fmt him (Or.inr (Or.inr (by simp [ha])))
    rw [extRecipApply_of_case1Safe hbr, ha]; simp [extRealComplexMul_def]
  · have hbr : classifyBranch fmt a = .case3ci :=
      classifyBranch_eq_case3ci fmt him (by simp [ha]) (fun ⟨h, _⟩ ↦ by simp [ha] at h)
        (by simp [ha]) (by simp [ha])
    rw [extRecipApply_of_case3ci hbr, ha]; simp [extComplexMul_def]

/-- NaN propagation when `a.im = .nan`. -/
theorem extRecipApply_hasNaN_of_im_nan (fmt : BinaryFormat) {a : ExtComplex} (ha : a.im = .nan)
    (z : ExtComplex) : (extRecipApply fmt a z).hasNaN = true := by
  have him : a.im ≠ .finite 0 := by simp [ha]
  by_cases hre : a.re = .finite 0
  · have hbr := classifyBranch_eq_case2Safe fmt him hre (Or.inr (by simp [ha]))
    rw [extRecipApply_of_case2Safe hbr, ha]; simp [extImagComplexMul_def]
  · have hbr : classifyBranch fmt a = .case3ci :=
      classifyBranch_eq_case3ci fmt him hre (fun ⟨h, _⟩ ↦ by simp [ha] at h)
        (by simp [ha]) (by simp [ha])
    rw [extRecipApply_of_case3ci hbr, ha]; simp [extComplexMul_def]

/-- NaN propagation whenever either component of `a` is `nan`. -/
theorem extRecipApply_hasNaN_of_hasNaN (fmt : BinaryFormat) {a : ExtComplex}
    (ha : a.hasNaN = true) (z : ExtComplex) : (extRecipApply fmt a z).hasNaN = true := by
  rw [ExtComplex.hasNaN_def, Bool.or_eq_true] at ha
  rcases ha with hre | him
  · exact extRecipApply_hasNaN_of_re_nan fmt (by cases h : a.re <;> simp_all) z
  · exact extRecipApply_hasNaN_of_im_nan fmt (by cases h : a.im <;> simp_all) z

/-- When both components of `a` are infinite, `extUr` and `extUi` evaluate to `nan` and
`extRecipApply` propagates `nan`. -/
theorem extRecipApply_hasNaN_of_both_inf (fmt : BinaryFormat) {a : ExtComplex}
    (hre : a.re.isInf = true) (him : a.im.isInf = true) (z : ExtComplex) :
    extUr fmt a.re a.im = .nan ∧ extUi fmt a.re a.im = .nan ∧
      (extRecipApply fmt a z).hasNaN = true := by
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : Bool, a.re = .inf s₁ := by cases h : a.re <;> simp_all
  obtain ⟨s₂, hs₂⟩ : ∃ s₂ : Bool, a.im = .inf s₂ := by cases h : a.im <;> simp_all
  have hur : extUr fmt a.re a.im = .nan := by simp [hs₁, hs₂]
  have hui : extUi fmt a.re a.im = .nan := by simp [hs₁, hs₂]
  have hbr : classifyBranch fmt a = .case3ci :=
    classifyBranch_eq_case3ci fmt (by simp [hs₂]) (by simp [hs₁])
      (fun ⟨hs, _⟩ ↦ by simp [hur] at hs) (by simp [hur, hui]) (Or.inl hre)
  refine ⟨hur, hui, ?_⟩
  rw [extRecipApply_of_case3ci hbr, hur, hui]; simp [extComplexMul_def]

private lemma extComplexMul_zero_of_isFinite (fmt : BinaryFormat) {z : ExtComplex}
    (hz : z.isFinite = true) :
    extComplexMul fmt ⟨.finite 0, .finite 0⟩ z = ⟨.finite 0, .finite 0⟩ := by
  rcases z with ⟨rz, iz⟩
  obtain ⟨rx, rfl⟩ : ∃ rx : ℝ, rz = .finite rx := by cases rz <;> simp_all
  obtain ⟨ix, rfl⟩ : ∃ ix : ℝ, iz = .finite ix := by cases iz <;> simp_all
  simp [extComplexMul_def]

/-- When `a = ⟨.inf s, .finite y⟩` (`y ≠ 0`), `extUr` and `extUi` are infinite (no `nan`),
`classifyBranch` selects `.case3ci`, and the reciprocal scalar is `(0, 0)`. -/
theorem extRecipApply_inf_finite (fmt : BinaryFormat) (s : Bool) {y : ℝ} (hy : y ≠ 0) :
    let a : ExtComplex := ⟨.inf s, .finite y⟩
    extUr fmt a.re a.im = .inf s ∧ extUi fmt a.re a.im = .inf (decide (y < 0)) ∧
      classifyBranch fmt a = .case3ci ∧
      (⟨extDiv fmt (.finite 1) (extUr fmt a.re a.im),
        (extDiv fmt (.finite 1) (extUi fmt a.re a.im)).extNeg⟩ : ExtComplex) =
        ⟨.finite 0, .finite 0⟩ := by
  intro a
  have hur : extUr fmt a.re a.im = .inf s := extUr_inf_finite fmt s y
  have hui : extUi fmt a.re a.im = .inf (decide (y < 0)) := extUi_inf_finite fmt s y
  have hbr : classifyBranch fmt a = .case3ci :=
    classifyBranch_eq_case3ci fmt (by simp [a, hy]) (by simp [a])
      (fun ⟨hs, _⟩ ↦ by simp [hur] at hs) (by simp [hur, hui]) (by simp [a])
  exact ⟨hur, hui, hbr, by simp [hur, hui]⟩

/-- Scaling any finite entry `z` when `a = ⟨.inf s, .finite y⟩` (`y ≠ 0`) produces `(0, 0)`. -/
theorem extRecipApply_eq_zero_of_inf_finite (fmt : BinaryFormat) (s : Bool) {y : ℝ} (hy : y ≠ 0)
    {z : ExtComplex} (hz : z.isFinite = true) :
    extRecipApply fmt ⟨.inf s, .finite y⟩ z = ⟨.finite 0, .finite 0⟩ := by
  obtain ⟨_, _, hbr, hsc⟩ := extRecipApply_inf_finite fmt s hy
  rw [extRecipApply_of_case3ci hbr]
  change extComplexMul fmt ⟨extDiv fmt (.finite 1) (extUr fmt (.inf s) (.finite y)),
    (extDiv fmt (.finite 1) (extUi fmt (.inf s) (.finite y))).extNeg⟩ z = ⟨.finite 0, .finite 0⟩
  rw [hsc]; exact extComplexMul_zero_of_isFinite fmt hz

/-- Symmetric case: when `a = ⟨.finite x, .inf s⟩` (`x ≠ 0`), `extUr` and `extUi` are infinite
(no `nan`), `classifyBranch` selects `.case3ci`, and the reciprocal scalar is `(0, 0)`. -/
theorem extRecipApply_finite_inf (fmt : BinaryFormat) {x : ℝ} (hx : x ≠ 0) (s : Bool) :
    let a : ExtComplex := ⟨.finite x, .inf s⟩
    extUr fmt a.re a.im = .inf (decide (x < 0)) ∧ extUi fmt a.re a.im = .inf s ∧
      classifyBranch fmt a = .case3ci ∧
      (⟨extDiv fmt (.finite 1) (extUr fmt a.re a.im),
        (extDiv fmt (.finite 1) (extUi fmt a.re a.im)).extNeg⟩ : ExtComplex) =
        ⟨.finite 0, .finite 0⟩ := by
  intro a
  have hur : extUr fmt a.re a.im = .inf (decide (x < 0)) := extUr_finite_inf fmt x s
  have hui : extUi fmt a.re a.im = .inf s := extUi_finite_inf fmt x s
  have hbr : classifyBranch fmt a = .case3ci :=
    classifyBranch_eq_case3ci fmt (by simp [a]) (by simp [a, hx])
      (fun ⟨hs, _⟩ ↦ by simp [hur] at hs) (by simp [hur, hui]) (by simp [a])
  exact ⟨hur, hui, hbr, by simp [hur, hui]⟩

/-- Scaling any finite entry `z` when `a = ⟨.finite x, .inf s⟩` (`x ≠ 0`) produces `(0, 0)`. -/
theorem extRecipApply_eq_zero_of_finite_inf (fmt : BinaryFormat) {x : ℝ} (hx : x ≠ 0) (s : Bool)
    {z : ExtComplex} (hz : z.isFinite = true) :
    extRecipApply fmt ⟨.finite x, .inf s⟩ z = ⟨.finite 0, .finite 0⟩ := by
  obtain ⟨_, _, hbr, hsc⟩ := extRecipApply_finite_inf fmt hx s
  rw [extRecipApply_of_case3ci hbr]
  change extComplexMul fmt ⟨extDiv fmt (.finite 1) (extUr fmt (.finite x) (.inf s)),
    (extDiv fmt (.finite 1) (extUi fmt (.finite x) (.inf s))).extNeg⟩ z = ⟨.finite 0, .finite 0⟩
  rw [hsc]; exact extComplexMul_zero_of_isFinite fmt hz

private lemma extDiv_one_finite_of_inSafeRange (fmt : BinaryFormat) {u : ExtFloat}
    (hu : extInSafeRange fmt u) :
    ∃ r : ℝ, extDiv fmt (.finite 1) u = .finite r ∧ smallestNormal fmt ≤ |r| ∧
      |r| ≤ largestFinite fmt ∧ r ≠ 0 := by
  rcases u with x | s | _
  · rw [extInSafeRange_finite] at hu
    have hsafe_inv : inSafeRange fmt (1 / x) := by
      simpa [one_div] using (inSafeRange_inv_iff fmt x).mpr hu
    rw [inSafeRange_iff] at hu hsafe_inv
    have hlo := hsafe_inv.1
    have hhi := lt_of_le_of_lt hsafe_inv.2 (invSmallestNormal_lt_overflowThreshold fmt)
    have hsf := rnBinade_smallestNormal_le_abs fmt hlo
    exact ⟨rnBinade fmt.precision (1 / x), by
      rw [extDiv_finite_finite_of_ne_zero fmt 1
        (abs_pos.mp (lt_of_lt_of_le (smallestNormal_pos fmt) hu.1)),
        rnFormat_eq_finite_rnBinade fmt hlo hhi],
      hsf, rnFormat_normal_abs_le_largestFinite fmt hhi,
      abs_pos.mp (lt_of_lt_of_le (smallestNormal_pos fmt) hsf)⟩
  · simp at hu
  · simp at hu

/-- In Case 3(a), the reciprocal scalar is finite and nonzero in both components
(no NaNs, infinities, or flush-to-zero). -/
theorem recipScalar_case3a_finite_nonzero (fmt : BinaryFormat) {a : ExtComplex}
    (h3a : classifyBranch fmt a = .case3a) :
    let w : ExtComplex := ⟨extDiv fmt (.finite 1) (extUr fmt a.re a.im),
      (extDiv fmt (.finite 1) (extUi fmt a.re a.im)).extNeg⟩
    w.isFinite = true ∧ w.hasNaN = false ∧ w.hasInf = false ∧
      w.re.toReal ≠ 0 ∧ w.im.toReal ≠ 0 ∧
      smallestNormal fmt ≤ |w.re.toReal| ∧ smallestNormal fmt ≤ |w.im.toReal| := by
  intro w
  obtain ⟨hur, hui⟩ := extInSafeRange_of_classifyBranch_case3a h3a
  obtain ⟨r, hr_eq, hr_sf, _, hr_ne⟩ := extDiv_one_finite_of_inSafeRange fmt hur
  obtain ⟨q, hq_eq, hq_sf, _, hq_ne⟩ := extDiv_one_finite_of_inSafeRange fmt hui
  have hw_re : w.re = .finite r := hr_eq
  have hw_im : w.im = .finite (-q) := by
    change (extDiv fmt (.finite 1) (extUi fmt a.re a.im)).extNeg = .finite (-q)
    rw [hq_eq, ExtFloat.extNeg_finite]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [ExtComplex.isFinite_def,
    ExtComplex.hasNaN_def, ExtComplex.hasInf_def, hw_re, hw_im, hr_ne, hq_ne, hr_sf, hq_sf]

private lemma two_zpow_mul_eq (a b c : ℤ) (h : a + b = c) :
    (2 : ℝ) ^ a * (2 : ℝ) ^ b = (2 : ℝ) ^ c := by rw [← zpow_add₀ (by norm_num), h]
private lemma two_zpow_le (a b : ℤ) (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h
private lemma two_mul_two_zpow_eq (a b : ℤ) (h : 1 + a = b) :
    (2 : ℝ) * (2 : ℝ) ^ a = (2 : ℝ) ^ b := by rw [← h, zpow_add₀ (by norm_num), zpow_one]

/-- Every power of two `2 ^ e` with `-149 ≤ e ≤ 127` is a finite `binary32Format` float. -/
theorem isFiniteBinaryFloat_binary32_zpow (e : ℤ) (hlo : -149 ≤ e) (hhi : e ≤ 127) :
    IsFiniteBinaryFloat binary32Format ((2 : ℝ) ^ e) := by
  have hfrac : binary32Format.fracBits = 23 := by simp [binary32Format_def]
  rw [isFiniteBinaryFloat_iff]
  by_cases hsub : e ≤ -127
  · refine Or.inr (Or.inr ⟨(2 : ℤ) ^ (e + 149).toNat, ?_, ?_, ?_⟩)
    · rw [Int.natAbs_pow]; exact Nat.one_le_pow _ 2 (by norm_num)
    · have hpow : ((2 : ℤ) ^ (e + 149).toNat).natAbs = 2 ^ (e + 149).toNat := by
        rw [Int.natAbs_pow]; norm_num
      rw [hfrac, hpow]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    · rw [binary32Format_minNormalExponent, hfrac]; push_cast
      rw [← zpow_natCast, Int.ofNat_toNat, max_eq_left (by omega)]
      exact (two_zpow_mul_eq (e + 149) (-149) e (by omega)).symm
  · refine Or.inr (Or.inl ⟨e, (2 ^ 23 : ℤ),
      by rw [binary32Format_minNormalExponent]; omega,
      by rw [binary32Format_maxNormalExponent]; omega,
      by rw [hfrac]; norm_num, by rw [hfrac]; norm_num, ?_⟩)
    rw [hfrac]; push_cast
    rw [show (8388608 : ℝ) = (2 : ℝ) ^ (23 : ℤ) by norm_num]
    exact (two_zpow_mul_eq 23 (e - 23) e (by omega)).symm

/-- Every `2 ^ e` with `-149 ≤ e ≤ 127` rounds exactly in `binary32Format`. -/
theorem rnFormat_binary32_zpow (e : ℤ) (hlo : -149 ≤ e) (hhi : e ≤ 127) :
    rnFormat binary32Format ((2 : ℝ) ^ e) = .finite ((2 : ℝ) ^ e) :=
  (rnFormat_eq_finite_self_iff binary32Format (by simp [binary32Format_def]) _).mpr
    (isFiniteBinaryFloat_binary32_zpow e hlo hhi)

/-- Any real `x ≥ 2 ^ 128` exceeds or equals `overflowThreshold binary32Format`. -/
theorem binary32_overflow_of_two_zpow_le {x : ℝ} (hx : (2 : ℝ) ^ (128 : ℤ) ≤ x) :
    overflowThreshold binary32Format ≤ x := by
  rw [overflowThreshold_binary32]
  have h1 : (2 - (2 : ℝ) ^ (-24 : ℤ)) * (2 : ℝ) ^ (127 : ℤ) ≤ 2 * (2 : ℝ) ^ (127 : ℤ) :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  exact le_trans (h1.trans_eq (two_mul_two_zpow_eq 127 128 (by omega))) hx

/-- Every `2 ^ e` with `e ≤ -150` flushes to zero under `rnFormat binary32Format`. -/
theorem rnFormat_binary32_flush_zpow (e : ℤ) (h : e ≤ -150) :
    rnFormat binary32Format ((2 : ℝ) ^ e) = .finite 0 := by
  refine rnFormat_eq_zero_of_abs_le_half_smallestSubnormal binary32Format ?_
  rw [smallestSubnormal_binary32, abs_of_pos (by positivity),
    div_eq_mul_inv, ← zpow_neg_one, two_zpow_mul_eq (-149) (-1) (-150) (by omega)]
  exact two_zpow_le e (-150) h

/-- Every `2 ^ e` with `128 ≤ e` overflows to `+∞` under `rnFormat binary32Format`. -/
theorem rnFormat_binary32_overflow_zpow (e : ℤ) (h : 128 ≤ e) :
    rnFormat binary32Format ((2 : ℝ) ^ e) = .inf false := by
  rw [rnFormat_eq_inf_of_overflowThreshold_le binary32Format (by
    rw [abs_of_pos (by positivity)]; exact binary32_overflow_of_two_zpow_le (two_zpow_le 128 e h)),
    decide_eq_false (not_lt.mpr (by positivity))]

end AlgorithmInvariants

end Papers.arxiv_2311_05736
