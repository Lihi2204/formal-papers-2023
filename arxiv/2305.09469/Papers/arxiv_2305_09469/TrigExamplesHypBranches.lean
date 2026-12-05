module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Acus, A. Dargys, "Logarithm of
   multivector in real 3D Clifford algebras", arXiv:2305.09469,
   https://arxiv.org/abs/2305.09469. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09469.TrigExamplesHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Worked Example 19 (`arccosh` and `arcsinh`) Branches and Erratum in `Cl(3, 0)`

Formalizes all 4 square-root branches of `√(A ± 1)` and `√(A² + 1)`, the 16/4-branch inversions
for `mvArccosh` and `mvArcsinh`, periodicity, distinctness, and the `arcsinh` `±` sign erratum
for Example 19 (`logarithm3D.tex:1619-1671`) of `arXiv:2305.09469`.

## Main declarations

* `example19_roots_and_arccosh_arcsinh`: all branches of `√(A ± 1)`, `√(A² + 1)`, `mvArccosh`,
  and `mvArcsinh`, plus branch symmetries and distinctness.
* `example19_arcsinh_neg_erratum`: refutation of L1660/L1666 `± arcsinh A`.

## Source correspondence

Corresponds to Section 7 Example 19 (`logarithm3D.tex:1619-1671`) of A. Acus and A. Dargys,
`arXiv:2305.09469`.
-/

public section

namespace Papers.arxiv_2305_09469

open CliffordAlgebra TauCeti

attribute [local instance] TauCeti.normedAlgebraRatOfReal instCompleteSpaceRealClifford

/-! ### Example 19 Square-Root Sectors, `arccosh`, and `arcsinh` -/

section Example19Branches

private lemma rPm_bounds :
    let rPm := cSqrt (zP19 - 1)
    rPm ^ 2 = zP19 - 1 ∧ 0 < rPm.im ∧ rPm.im < rPm.re ∧ 3 * rPm.im < rPm.re := by
  intro rPm
  obtain ⟨hs_lo, hs_hi⟩ := sqrt73_bounds
  obtain ⟨hzPr, hzPi, _, _⟩ := zP19_re_im
  have hsq : rPm ^ 2 = zP19 - 1 := cSqrt_sq _
  have hzre : 6.5 < (zP19 - 1).re := by
    rw [Complex.sub_re, Complex.one_re, hzPr]; linarith only [hs_lo]
  have hzim : 0 < (zP19 - 1).im ∧ (zP19 - 1).im < 0.47 := by
    rw [Complex.sub_im, Complex.one_im, hzPi]
    exact ⟨by linarith only [hs_hi], by linarith only [hs_lo]⟩
  have hsec := cSqrt_pos_pos (w := zP19 - 1) (by linarith only [hzre]) hzim.1
  have hre2 : rPm.re ^ 2 - rPm.im ^ 2 = (zP19 - 1).re := by
    have := congrArg Complex.re hsq
    simp only [sq, Complex.mul_re] at this; linarith only [this]
  have him2 : 2 * rPm.re * rPm.im = (zP19 - 1).im := by
    have := congrArg Complex.im hsq
    simp only [sq, Complex.mul_im] at this; linarith only [this]
  have hge : 6.5 < rPm.re ^ 2 := by nlinarith only [hre2, hzre, sq_nonneg rPm.im]
  have hre_gt : 2.5 < rPm.re := by nlinarith only [hge, hsec.1, hsec.2]
  exact ⟨hsq, hsec.1, hsec.2, by nlinarith only [him2, hzim.2, hre_gt, hsec.1]⟩

private lemma rPp_bounds :
    let rPp := cSqrt (zP19 + 1)
    rPp ^ 2 = zP19 + 1 ∧ 0 < rPp.im ∧ rPp.im < rPp.re ∧ 3 * rPp.im < rPp.re := by
  intro rPp
  obtain ⟨hs_lo, hs_hi⟩ := sqrt73_bounds
  obtain ⟨hzPr, hzPi, _, _⟩ := zP19_re_im
  have hsq : rPp ^ 2 = zP19 + 1 := cSqrt_sq _
  have hzre : 8.5 < (zP19 + 1).re := by
    rw [Complex.add_re, Complex.one_re, hzPr]; linarith only [hs_lo]
  have hzim : 0 < (zP19 + 1).im ∧ (zP19 + 1).im < 0.47 := by
    rw [Complex.add_im, Complex.one_im, hzPi]
    exact ⟨by linarith only [hs_hi], by linarith only [hs_lo]⟩
  have hsec := cSqrt_pos_pos (w := zP19 + 1) (by linarith only [hzre]) hzim.1
  have hre2 : rPp.re ^ 2 - rPp.im ^ 2 = (zP19 + 1).re := by
    have := congrArg Complex.re hsq
    simp only [sq, Complex.mul_re] at this; linarith only [this]
  have him2 : 2 * rPp.re * rPp.im = (zP19 + 1).im := by
    have := congrArg Complex.im hsq
    simp only [sq, Complex.mul_im] at this; linarith only [this]
  have hge : 8.5 < rPp.re ^ 2 := by nlinarith only [hre2, hzre, sq_nonneg rPp.im]
  have hre_gt : 2.5 < rPp.re := by nlinarith only [hge, hsec.1, hsec.2]
  exact ⟨hsq, hsec.1, hsec.2, by nlinarith only [him2, hzim.2, hre_gt, hsec.1]⟩

private lemma ex19_cosh_exp :
    let log30 := fun X ↦ log30Generic (p := 3) (q := 0) rfl X 0 0
    let rPm := cSqrt (zP19 - 1); let rPp := cSqrt (zP19 + 1)
    let rMm := cSqrt (zM19 - 1); let rMp := cSqrt (zM19 + 1)
    ∀ sP sM : ℝ, (sP = 1 ∨ sP = -1) → (sM = 1 ∨ sM = -1) →
      let w₁ := zP19 + (sP : ℂ) * (rPm * rPp)
      let w₂ := zM19 + (sM : ℂ) * (rMm * rMp)
      NormedSpace.exp (log30 (split19 w₁ w₂)) = split19 w₁ w₂ := by
  intro log30 rPm rPp rMm rMp sP sM hsP hsM w₁ w₂
  obtain ⟨hs_lo, hs_hi⟩ := sqrt73_bounds
  obtain ⟨hzPr, hzPi, hzMr, hzMi⟩ := zP19_re_im
  obtain ⟨hrPm_sq, hPm_im, hPm_lt, hPm_3⟩ := rPm_bounds
  obtain ⟨hrPp_sq, hPp_im, hPp_lt, hPp_3⟩ := rPp_bounds
  have hrMm_sq : rMm ^ 2 = zM19 - 1 := cSqrt_sq _
  have hrMp_sq : rMp ^ 2 = zM19 + 1 := cSqrt_sq _
  have hrPc_re : 0 < (rPm * rPp).re := by
    simp only [Complex.mul_re]; nlinarith only [hPm_im, hPp_im, hPm_3, hPp_3]
  have hrPc_im : 0 < (rPm * rPp).im ∧ (rPm * rPp).im < (rPm * rPp).re := by
    simp only [Complex.mul_re, Complex.mul_im]
    exact ⟨by nlinarith only [hPm_im, hPp_im, hPm_lt, hPp_lt],
      by nlinarith only [hPm_im, hPp_im, hPm_3, hPp_3]⟩
  have hrMc_sec := cSqrt_prod_neg_pos_gt
    (w₁ := zM19 - 1) (w₂ := zM19 + 1)
    ⟨by rw [Complex.sub_re, Complex.one_re, hzMr]; linarith only [hs_lo],
      by rw [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hzMr, hzMi]
         linarith only [hs_lo]⟩
    ⟨by rw [Complex.add_re, Complex.one_re, hzMr]; linarith only [hs_lo],
      by rw [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, hzMr, hzMi]
         linarith only [hs_lo]⟩
  have hvPc_sec : 0 < (zP19 + rPm * rPp).im ∧
      (zP19 + rPm * rPp).im < (zP19 + rPm * rPp).re ∧ 0 < (zP19 + rPm * rPp).re := by
    simp only [Complex.add_re, Complex.add_im, hzPr, hzPi]
    exact ⟨by linarith only [hrPc_im.1, hs_hi],
      by linarith only [hrPc_im.2, hs_lo], by linarith only [hrPc_re, hs_lo]⟩
  have hvMc_sec : (zM19 + rMm * rMp).re < 0 ∧
      -(zM19 + rMm * rMp).re < (zM19 + rMm * rMp).im := by
    simp only [Complex.add_re, Complex.add_im, hzMr, hzMi]
    exact ⟨by linarith only [hrMc_sec.1, hs_lo], by linarith only [hrMc_sec.2, hs_lo]⟩
  have hw1_prod : (zP19 + rPm * rPp) * (zP19 - rPm * rPp) = 1 := by
    calc (zP19 + rPm * rPp) * (zP19 - rPm * rPp) = zP19 ^ 2 - rPm ^ 2 * rPp ^ 2 := by ring
      _ = 1 := by rw [hrPm_sq, hrPp_sq]; ring
  have hw2_prod : (zM19 + rMm * rMp) * (zM19 - rMm * rMp) = 1 := by
    calc (zM19 + rMm * rMp) * (zM19 - rMm * rMp) = zM19 ^ 2 - rMm ^ 2 * rMp ^ 2 := by ring
      _ = 1 := by rw [hrMm_sq, hrMp_sq]; ring
  have hw1_inv : zP19 - rPm * rPp = (zP19 + rPm * rPp)⁻¹ := inv_eq_of_prod hw1_prod
  have hw2_inv : zM19 - rMm * rMp = (zM19 + rMm * rMp)⁻¹ := inv_eq_of_prod hw2_prod
  have h1_sec : 0 < w₁.re ∧ |w₁.im| < |w₁.re| := by
    have h0 : |((zP19 + rPm * rPp).im)| < |((zP19 + rPm * rPp).re)| := by
      rw [abs_of_pos hvPc_sec.1, abs_of_pos hvPc_sec.2.2]; exact hvPc_sec.2.1
    have hne0 : zP19 + rPm * rPp ≠ 0 := fun h ↦ by simp [h] at hvPc_sec
    rcases hsP with rfl | rfl
    · have hw1_eq : w₁ = zP19 + rPm * rPp := by dsimp [w₁]; simp only [one_mul]
      rw [hw1_eq]; exact ⟨hvPc_sec.2.2, h0⟩
    · have hw1_eq : w₁ = (zP19 + rPm * rPp)⁻¹ := by
        dsimp [w₁]; rw [← hw1_inv]; simp only [Complex.ofReal_neg, Complex.ofReal_one]; ring
      rw [hw1_eq]
      exact ⟨by rw [Complex.inv_re]; exact div_pos hvPc_sec.2.2 (Complex.normSq_pos.mpr hne0),
        (inv_preserves_im_lt_re h0).1⟩
  have h2_sec : w₂.re < 0 ∧ |w₂.re| < |w₂.im| := by
    have h0 : |((zM19 + rMm * rMp).re)| < |((zM19 + rMm * rMp).im)| := by
      rw [abs_of_neg hvMc_sec.1, abs_of_pos (by linarith only [hvMc_sec.1, hvMc_sec.2])]
      exact hvMc_sec.2
    have hne0 : zM19 + rMm * rMp ≠ 0 := fun h ↦ by simp [h] at hvMc_sec
    rcases hsM with rfl | rfl
    · have hw2_eq : w₂ = zM19 + rMm * rMp := by dsimp [w₂]; simp only [one_mul]
      rw [hw2_eq]; exact ⟨hvMc_sec.1, h0⟩
    · have hw2_eq : w₂ = (zM19 + rMm * rMp)⁻¹ := by
        dsimp [w₂]; rw [← hw2_inv]; simp only [Complex.ofReal_neg, Complex.ofReal_one]; ring
      rw [hw2_eq]
      have hre_neg : ((zM19 + rMm * rMp)⁻¹).re < 0 := by
        rw [Complex.inv_re]; exact div_neg_of_neg_of_pos hvMc_sec.1 (Complex.normSq_pos.mpr hne0)
      exact ⟨hre_neg, (inv_preserves_re_lt_im h0).1⟩
  obtain ⟨hne1, hne2, hcol⟩ := hcol_of_abs_lt h1_sec.2 h2_sec.2
  exact log30Generic_split19_exp hne1 hne2 (by linarith only [h1_sec.1, h2_sec.1]) hcol

private lemma zPM19_sq_add_one_secs :
    (0 < (zP19 ^ 2 + 1).im ∧ (zP19 ^ 2 + 1).im < (zP19 ^ 2 + 1).re) ∧
      ((zM19 ^ 2 + 1).re < 0 ∧ (zM19 ^ 2 + 1).im < (zM19 ^ 2 + 1).re) := by
  obtain ⟨hs_lo, hs_hi⟩ := sqrt73_bounds
  obtain ⟨hzPr, hzPi, hzMr, hzMi⟩ := zP19_re_im
  refine ⟨?_, ?_⟩
  · have hre : (zP19 ^ 2 + 1).re = zP19.re ^ 2 - zP19.im ^ 2 + 1 := by
      simp [pow_two, Complex.mul_re]
    have him : (zP19 ^ 2 + 1).im = 2 * zP19.re * zP19.im := by
      simp [pow_two, Complex.mul_im]; ring
    rw [hre, him]
    exact ⟨by nlinarith only [hzPr, hzPi, hs_lo, hs_hi],
      by nlinarith only [hzPr, hzPi, hs_lo, hs_hi]⟩
  · have hre : (zM19 ^ 2 + 1).re = zM19.re ^ 2 - zM19.im ^ 2 + 1 := by
      simp [pow_two, Complex.mul_re]
    have him : (zM19 ^ 2 + 1).im = 2 * zM19.re * zM19.im := by
      simp [pow_two, Complex.mul_im]; ring
    rw [hre, him]
    exact ⟨by nlinarith only [hzMr, hzMi, hs_lo, hs_hi],
      by nlinarith only [hzMr, hzMi, hs_lo, hs_hi]⟩

private lemma ex19_sinh_exp :
    let log30 := fun X ↦ log30Generic (p := 3) (q := 0) rfl X 0 0
    let rPs := cSqrt (zP19 ^ 2 + 1); let rMs := cSqrt (zM19 ^ 2 + 1)
    ∀ sP sM : ℝ, (sP = 1 ∨ sP = -1) → (sM = 1 ∨ sM = -1) →
      let w₁ := zP19 + (sP : ℂ) * rPs
      let w₂ := zM19 + (sM : ℂ) * rMs
      NormedSpace.exp (log30 (split19 w₁ w₂)) = split19 w₁ w₂ := by
  intro log30 rPs rMs sP sM hsP hsM w₁ w₂
  obtain ⟨hs_lo, hs_hi⟩ := sqrt73_bounds
  obtain ⟨hzPr, hzPi, hzMr, hzMi⟩ := zP19_re_im
  obtain ⟨hzPsq1_sec, hzMsq1_sec⟩ := zPM19_sq_add_one_secs
  have hrPs_sq : rPs ^ 2 = zP19 ^ 2 + 1 := cSqrt_sq _
  have hrMs_sq : rMs ^ 2 = zM19 ^ 2 + 1 := cSqrt_sq _
  have hrPs_sec := cSqrt_pos_pos (by linarith only [hzPsq1_sec.1, hzPsq1_sec.2]) hzPsq1_sec.1
  have hvPs_sec : 7 < (zP19 + rPs).re ∧ 0 < (zP19 + rPs).im ∧
      (zP19 + rPs).im < (zP19 + rPs).re := by
    simp only [Complex.add_re, Complex.add_im, hzPr, hzPi]
    exact ⟨by linarith only [hrPs_sec.1, hrPs_sec.2, hs_lo],
      by linarith only [hrPs_sec.1, hs_hi], by linarith only [hrPs_sec.2, hs_lo]⟩
  have hrMs_sec : 0 < rMs.re ∧ rMs.re < -rMs.im := by
    have hm := arg_gt_neg_three_pi_div_four hzMsq1_sec.1 hzMsq1_sec.2
    have hp := Real.pi_pos
    have hcs := cos_lt_sin_of_Ioo (t := -(zM19 ^ 2 + 1).arg / 2)
      (by linarith only [hm.2]) (by linarith only [hm.1, hp])
    have hw : zM19 ^ 2 + 1 ≠ 0 := fun h ↦ by simp [h] at hzMsq1_sec
    have hr : 0 < Real.sqrt ‖zM19 ^ 2 + 1‖ := Real.sqrt_pos.mpr (norm_pos_iff.mpr hw)
    obtain ⟨hcr, hci⟩ := cSqrt_re_im (w := zM19 ^ 2 + 1)
    change 0 < rMs.re ∧ rMs.re < -rMs.im
    have hneg_arg : (zM19 ^ 2 + 1).arg / 2 = -(-(zM19 ^ 2 + 1).arg / 2) := by ring
    rw [hcr, hci, hneg_arg, Real.cos_neg, Real.sin_neg, mul_neg, neg_neg]
    exact ⟨mul_pos hr hcs.1, mul_lt_mul_of_pos_left hcs.2 hr⟩
  have hvMs_neg_sec : (zM19 - rMs).re < -9 ∧ -(zM19 - rMs).re < (zM19 - rMs).im := by
    simp only [Complex.sub_re, Complex.sub_im, hzMr, hzMi]
    exact ⟨by linarith only [hrMs_sec.1, hs_lo], by linarith only [hrMs_sec.2]⟩
  have hw1_prod : (zP19 + rPs) * (zP19 - rPs) = -1 := by
    calc (zP19 + rPs) * (zP19 - rPs) = zP19 ^ 2 - rPs ^ 2 := by ring
      _ = -1 := by rw [hrPs_sq]; ring
  have hw2_prod : (zM19 - rMs) * (zM19 + rMs) = -1 := by
    calc (zM19 - rMs) * (zM19 + rMs) = zM19 ^ 2 - rMs ^ 2 := by ring
      _ = -1 := by rw [hrMs_sq]; ring
  have hw1_inv : zP19 - rPs = -((zP19 + rPs)⁻¹) := neg_inv_eq_of_prod hw1_prod
  have hw2_inv : zM19 + rMs = -((zM19 - rMs)⁻¹) := neg_inv_eq_of_prod hw2_prod
  have hvP_abs : |((zP19 + rPs).im)| < |((zP19 + rPs).re)| := by
    rw [abs_of_pos hvPs_sec.2.1, abs_of_pos (by linarith only [hvPs_sec.1])]; exact hvPs_sec.2.2
  have hvM_abs : |((zM19 - rMs).re)| < |((zM19 - rMs).im)| := by
    rw [abs_of_neg (by linarith only [hvMs_neg_sec.1]),
      abs_of_pos (by linarith only [hvMs_neg_sec.1, hvMs_neg_sec.2])]
    exact hvMs_neg_sec.2
  have h1_bounds : (sP = 1 → 7 < w₁.re ∧ |w₁.im| < |w₁.re|) ∧
      (sP = -1 → -1 < w₁.re ∧ w₁.re < 0 ∧ |w₁.im| < |w₁.re|) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · subst h
      have hw1_eq : w₁ = zP19 + rPs := by dsimp [w₁]; simp only [one_mul]
      rw [hw1_eq]; exact ⟨hvPs_sec.1, hvP_abs⟩
    · subst h
      have hw1_eq : w₁ = -((zP19 + rPs)⁻¹) := by
        dsimp [w₁]; rw [← hw1_inv]; simp only [Complex.ofReal_neg, Complex.ofReal_one]; ring
      rw [hw1_eq]
      have hpos_re : 0 < (zP19 + rPs).re := by linarith only [hvPs_sec.1]
      have hpos_ns : 0 < Complex.normSq (zP19 + rPs) := by
        rw [Complex.normSq_apply]; nlinarith only [hvPs_sec.1, sq_nonneg (zP19 + rPs).im]
      have hre_neg : (-((zP19 + rPs)⁻¹)).re < 0 := by
        rw [Complex.neg_re, Complex.inv_re, ← neg_div]
        exact div_neg_of_neg_of_pos (neg_neg_of_pos hpos_re) hpos_ns
      have hre_gt : -1 < (-((zP19 + rPs)⁻¹)).re := by
        rw [Complex.neg_re, Complex.inv_re, Complex.normSq_apply]
        exact real_neg_inv_gt_neg_one (by linarith only [hvPs_sec.1])
      exact ⟨hre_gt, hre_neg, (inv_preserves_im_lt_re hvP_abs).2⟩
  have h2_bounds : (sM = 1 → 0 < w₂.re ∧ w₂.re < 1 ∧ |w₂.re| < |w₂.im|) ∧
      (sM = -1 → w₂.re < -9 ∧ |w₂.re| < |w₂.im|) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · subst h
      have hw2_eq : w₂ = -((zM19 - rMs)⁻¹) := by
        dsimp [w₂]; rw [← hw2_inv]; simp only [one_mul]
      rw [hw2_eq]
      have hb := real_neg_inv_bounds (b := (zM19 - rMs).im) (by linarith only [hvMs_neg_sec.1])
      refine ⟨?_, ?_, (inv_preserves_re_lt_im hvM_abs).2⟩
      · rw [Complex.neg_re, Complex.inv_re, ← neg_div, Complex.normSq_apply]; exact hb.1
      · rw [Complex.neg_re, Complex.inv_re, ← neg_div, Complex.normSq_apply]; exact hb.2
    · subst h
      have hw2_eq : w₂ = zM19 - rMs := by
        dsimp [w₂]; simp only [Complex.ofReal_neg, Complex.ofReal_one]; ring
      rw [hw2_eq]; exact ⟨hvMs_neg_sec.1, hvM_abs⟩
  have hne_abs : w₁.re ≠ w₂.re ∧ |w₁.im| < |w₁.re| ∧ |w₂.re| < |w₂.im| := by
    rcases hsP with rfl | rfl <;> rcases hsM with rfl | rfl
    · have a1 := h1_bounds.1 rfl; have a2 := h2_bounds.1 rfl
      exact ⟨fun h ↦ by linarith only [a1.1, a2.2.1, h], a1.2, a2.2.2⟩
    · have a1 := h1_bounds.1 rfl; have a2 := h2_bounds.2 rfl
      exact ⟨fun h ↦ by linarith only [a1.1, a2.1, h], a1.2, a2.2⟩
    · have a1 := h1_bounds.2 rfl; have a2 := h2_bounds.1 rfl
      exact ⟨fun h ↦ by linarith only [a1.2.1, a2.1, h], a1.2.2, a2.2.2⟩
    · have a1 := h1_bounds.2 rfl; have a2 := h2_bounds.2 rfl
      exact ⟨fun h ↦ by linarith only [a1.1, a2.1, h], a1.2.2, a2.2⟩
  obtain ⟨hne1, hne2, hcol⟩ := hcol_of_abs_lt hne_abs.2.1 hne_abs.2.2
  exact log30Generic_split19_exp hne1 hne2 hne_abs.1 hcol

/-- **Example 19 (`√(A ± 1)`, `√(A² + 1)`, `arccosh`, `arcsinh`)**
(`logarithm3D.tex:1619-1671`): constructs all 4 branches of the square roots, verifies
`cosh (arccosh A) = A` (with `-X` evenness across all 16 `Rm, Rp` choices), verifies
`sinh (arcsinh A) = A` (with `±π I - X` periodicity across all 4 branches), and proves
the 4 `mvArcsinh` values are distinct. -/
theorem example19_roots_and_arccosh_arcsinh :
    let log30 := fun X ↦ log30Generic (p := 3) (q := 0) rfl X 0 0
    let rPm := cSqrt (zP19 - 1); let rPp := cSqrt (zP19 + 1)
    let rMm := cSqrt (zM19 - 1); let rMp := cSqrt (zM19 + 1)
    let rPs := cSqrt (zP19 ^ 2 + 1); let rMs := cSqrt (zM19 ^ 2 + 1)
    (∀ sP sM tP tM : ℝ, (sP = 1 ∨ sP = -1) → (sM = 1 ∨ sM = -1) →
        (tP = 1 ∨ tP = -1) → (tM = 1 ∨ tM = -1) →
      let Rm := split19 ((sP : ℂ) * rPm) ((sM : ℂ) * rMm)
      let Rp := split19 ((tP : ℂ) * rPp) ((tM : ℂ) * rMp)
      Rm ^ 2 = ex19A - 1 ∧ Rp ^ 2 = ex19A + 1 ∧
        gaCosh (mvArccosh log30 Rm Rp ex19A) = ex19A ∧
        gaCosh (-(mvArccosh log30 Rm Rp ex19A)) = ex19A) ∧
    (∀ sP sM : ℝ, (sP = 1 ∨ sP = -1) → (sM = 1 ∨ sM = -1) →
      let Rs := split19 ((sP : ℂ) * rPs) ((sM : ℂ) * rMs)
      Rs ^ 2 = ex19A ^ 2 + 1 ∧ gaSinh (mvArcsinh log30 Rs ex19A) = ex19A ∧
        ∀ s : ℝ, s = Real.pi ∨ s = -Real.pi →
          gaSinh (s • volI (p := 3) (q := 0) rfl - mvArcsinh log30 Rs ex19A) = ex19A) ∧
    (∀ sP₁ sM₁ sP₂ sM₂ : ℝ,
        (sP₁ = 1 ∨ sP₁ = -1) → (sM₁ = 1 ∨ sM₁ = -1) →
        (sP₂ = 1 ∨ sP₂ = -1) → (sM₂ = 1 ∨ sM₂ = -1) →
      mvArcsinh log30 (split19 ((sP₁ : ℂ) * rPs) ((sM₁ : ℂ) * rMs)) ex19A =
        mvArcsinh log30 (split19 ((sP₂ : ℂ) * rPs) ((sM₂ : ℂ) * rMs)) ex19A →
      sP₁ = sP₂ ∧ sM₁ = sM₂) := by
  intro log30 rPm rPp rMm rMp rPs rMs
  have hrPm_sq : rPm ^ 2 = zP19 - 1 := cSqrt_sq _
  have hrPp_sq : rPp ^ 2 = zP19 + 1 := cSqrt_sq _
  have hrMm_sq : rMm ^ 2 = zM19 - 1 := cSqrt_sq _
  have hrMp_sq : rMp ^ 2 = zM19 + 1 := cSqrt_sq _
  have hrPs_sq : rPs ^ 2 = zP19 ^ 2 + 1 := cSqrt_sq _
  have hrMs_sq : rMs ^ 2 = zM19 ^ 2 + 1 := cSqrt_sq _
  obtain ⟨hzPsq1_sec, hzMsq1_sec⟩ := zPM19_sq_add_one_secs
  refine ⟨?_, ?_, ?_⟩
  · intro sP sM tP tM hsP hsM htP htM Rm Rp
    have hsP_sq : (sP : ℂ) ^ 2 = 1 := by rcases hsP with rfl | rfl <;> norm_num
    have hsM_sq : (sM : ℂ) ^ 2 = 1 := by rcases hsM with rfl | rfl <;> norm_num
    have htP_sq : (tP : ℂ) ^ 2 = 1 := by rcases htP with rfl | rfl <;> norm_num
    have htM_sq : (tM : ℂ) ^ 2 = 1 := by rcases htM with rfl | rfl <;> norm_num
    have hRm_sq : Rm ^ 2 = ex19A - 1 := by
      dsimp [Rm]; rw [split19_pow, ex19A_eq_split19, ← split19_one, split19_sub,
        mul_pow, hsP_sq, one_mul, hrPm_sq, mul_pow, hsM_sq, one_mul, hrMm_sq]
    have hRp_sq : Rp ^ 2 = ex19A + 1 := by
      dsimp [Rp]; rw [split19_pow, ex19A_eq_split19, ← split19_one, split19_add,
        mul_pow, htP_sq, one_mul, hrPp_sq, mul_pow, htM_sq, one_mul, hrMp_sq]
    have hRmRp : ex19A + Rm * Rp =
        split19 (zP19 + ((sP * tP : ℝ) : ℂ) * (cSqrt (zP19 - 1) * cSqrt (zP19 + 1)))
          (zM19 + ((sM * tM : ℝ) : ℂ) * (cSqrt (zM19 - 1) * cSqrt (zM19 + 1))) := by
      dsimp [Rm, Rp, rPm, rPp, rMm, rMp]; rw [ex19A_eq_split19, split19_mul, split19_add]
      congr 1 <;> push_cast <;> ring
    have hstP : sP * tP = 1 ∨ sP * tP = -1 := by
      rcases hsP with rfl | rfl <;> rcases htP with rfl | rfl <;> norm_num
    have hstM : sM * tM = 1 ∨ sM * tM = -1 := by
      rcases hsM with rfl | rfl <;> rcases htM with rfl | rfl <;> norm_num
    have hexp : NormedSpace.exp (log30 (ex19A + Rm * Rp)) = ex19A + Rm * Rp := by
      rw [hRmRp]; exact ex19_cosh_exp (sP * tP) (sM * tM) hstP hstM
    have hc := gaCosh_mvArccosh (pow_two Rm ▸ hRm_sq) (pow_two Rp ▸ hRp_sq)
      (split19_commute _ _ _ _) hexp
    exact ⟨hRm_sq, hRp_sq, hc, (gaCosh_neg _).trans hc⟩
  · intro sP sM hsP hsM Rs
    have hsP_sq : (sP : ℂ) ^ 2 = 1 := by rcases hsP with rfl | rfl <;> norm_num
    have hsM_sq : (sM : ℂ) ^ 2 = 1 := by rcases hsM with rfl | rfl <;> norm_num
    have hRs_sq : Rs ^ 2 = ex19A ^ 2 + 1 := by
      dsimp [Rs]; rw [split19_pow, ex19A_eq_split19, split19_pow, ← split19_one, split19_add,
        mul_pow, hsP_sq, one_mul, hrPs_sq, mul_pow, hsM_sq, one_mul, hrMs_sq]
    have hAR : ex19A + Rs =
        split19 (zP19 + (sP : ℂ) * cSqrt (zP19 ^ 2 + 1))
          (zM19 + (sM : ℂ) * cSqrt (zM19 ^ 2 + 1)) := by
      dsimp [Rs, rPs, rMs]; rw [ex19A_eq_split19, split19_add]
    have hexp : NormedSpace.exp (log30 (ex19A + Rs)) = ex19A + Rs := by
      rw [hAR]; exact ex19_sinh_exp sP sM hsP hsM
    have hs := gaSinh_mvArcsinh (pow_two Rs ▸ hRs_sq)
      (ex19A_eq_split19 ▸ split19_commute _ _ _ _) hexp
    refine ⟨hRs_sq, hs, fun s hs' ↦ ?_⟩
    rw [gaSinh_pi_volI_sub rfl hI_30 s hs', hs]
  · intro sP₁ sM₁ sP₂ sM₂ hsP1 hsM1 hsP2 hsM2 heq
    have hexp1 := ex19_sinh_exp sP₁ sM₁ hsP1 hsM1
    have hexp2 := ex19_sinh_exp sP₂ sM₂ hsP2 hsM2
    dsimp only at hexp1 hexp2
    have hAR : ∀ a b : ℝ,
        ex19A + split19 ((a : ℂ) * rPs) ((b : ℂ) * rMs) =
          split19 (zP19 + (a : ℂ) * cSqrt (zP19 ^ 2 + 1))
            (zM19 + (b : ℂ) * cSqrt (zM19 ^ 2 + 1)) := fun a b ↦ by
      dsimp [rPs, rMs]; rw [ex19A_eq_split19, split19_add]
    have he := congrArg NormedSpace.exp heq
    simp only [mvArcsinh_def, hAR] at he
    rw [hexp1, hexp2, split19_inj] at he
    have hrP_ne : rPs ≠ 0 := fun h ↦ by
      have := congrArg (fun z : ℂ ↦ z ^ 2) h
      rw [hrPs_sq, zero_pow (by norm_num)] at this
      have hi := congrArg Complex.im this
      rw [Complex.zero_im] at hi
      linarith only [hzPsq1_sec.1, hi]
    have hrM_ne : rMs ≠ 0 := fun h ↦ by
      have := congrArg (fun z : ℂ ↦ z ^ 2) h
      rw [hrMs_sq, zero_pow (by norm_num)] at this
      have hr := congrArg Complex.re this
      rw [Complex.zero_re] at hr
      linarith only [hzMsq1_sec.1, hr]
    have hP_eq : ((sP₁ - sP₂ : ℝ) : ℂ) * rPs = 0 := by
      push_cast; dsimp only [rPs]; linear_combination he.1
    have hM_eq : ((sM₁ - sM₂ : ℝ) : ℂ) * rMs = 0 := by
      push_cast; dsimp only [rMs]; linear_combination he.2
    exact ⟨sub_eq_zero.mp (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hP_eq).resolve_right hrP_ne)),
      sub_eq_zero.mp (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hM_eq).resolve_right hrM_ne))⟩

/-- **Example 19 (`arcsinh` `±` sign erratum)** (`logarithm3D.tex:1660, 1666`):
for all 4 square-root branches `R_s` of `ex19A^2 + 1`, negating `mvArcsinh log30 R_s ex19A`
yields `-ex19A ≠ ex19A`; the true second solution family is `(±π) • I - X`, not `-X`. -/
theorem example19_arcsinh_neg_erratum :
    let log30 := fun X ↦ log30Generic (p := 3) (q := 0) rfl X 0 0
    ∀ sP sM : ℝ, (sP = 1 ∨ sP = -1) → (sM = 1 ∨ sM = -1) →
      let Rs := split19 ((sP : ℂ) * cSqrt (zP19 ^ 2 + 1)) ((sM : ℂ) * cSqrt (zM19 ^ 2 + 1))
      let X := mvArcsinh log30 Rs ex19A
      gaSinh X = ex19A ∧ gaSinh (-X) = -ex19A ∧ gaSinh (-X) ≠ ex19A ∧
        ∀ s : ℝ, (s = Real.pi ∨ s = -Real.pi) →
          gaSinh (s • volI (p := 3) (q := 0) rfl - X) = ex19A := by
  intro log30 sP sM hsP hsM Rs X
  obtain ⟨_, hsinh, _⟩ := example19_roots_and_arccosh_arcsinh
  obtain ⟨_, hs, hper⟩ := hsinh sP sM hsP hsM
  have hneg : gaSinh (-X) = -ex19A := by rw [gaSinh_neg, hs]
  refine ⟨hs, hneg, fun heq ↦ ?_, hper⟩
  rw [hneg] at heq
  have hc := congrArg (coeff0 (p := 3) (q := 0) rfl) heq
  rw [map_neg, ex19A_def, coeff0_ofCoeffs] at hc
  norm_num at hc

end Example19Branches

end Papers.arxiv_2305_09469

end
