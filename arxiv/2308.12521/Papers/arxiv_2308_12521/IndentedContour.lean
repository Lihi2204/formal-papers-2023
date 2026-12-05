module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yayun Wu, "The generalized Bernoulli
   numbers and its relation with the Riemann zeta function at odd-integer arguments",
   arXiv:2308.12521, https://arxiv.org/abs/2308.12521. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import TauCeti.Analysis.Contour.Curve.Rectangle
public import TauCeti.Analysis.Contour.Residue.Basic
public import TauCeti.Analysis.Contour.Winding.Number.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Contour.Curve.Reparam
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Winding.Number.Homotopy
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.Contour.Winding.StarConvex

/-!
# The indented upper-half-plane rectangular contour

This module constructs and analyzes the indented rectangular contour `indentedRectBoundary R ε`
parametrized on `[0, 4]` with vertices `-R`, `-ε`, `+ε`, `R`, `R + R * I`, `-R + R * I` and an
upper semicircular indentation of radius `ε` around the origin from `-ε` through `ε * I` to `+ε`.

## Main definitions

* `Papers.arxiv_2308_12521.indentedDomain` — open ambient domain
  `(Ioo (-R - 1) (R + 1) ×ℂ Ioo (-1) (R + 1)) \ closedBall 0 (ε / 2)`.
* `Papers.arxiv_2308_12521.indentedRectBoundary` — the piecewise-`C¹` closed indented rectangle
  contour on `[0, 4]`.
* `Papers.arxiv_2308_12521.raisedRectMid` — auxiliary reparametrized raised rectangle contour on
  `[0, 4]` used in the homotopy invariance proofs.

## Main results

* `isPiecewiseC1On_indentedRectBoundary` — piecewise-`C¹` regularity on `[0, 4]`.
* `isNullHomologous_indentedRectBoundary` and `windingNumber_indentedRectBoundary_eq_one` —
  null-homology in `indentedDomain R ε` and unit winding number inside `Ioo (-R) R ×ℂ Ioo ε R`.
* `classicalResidueTheorem_indentedRectBoundary` — residue theorem along `indentedRectBoundary`.
* `integral_indentedRectBoundary` — splitting of the contour integral into six edge/arc integrals.
* `tendsto_semicircle_integral_zero` and `outerEdgesIntegral_norm_le` — asymptotic bounds for the
  small semicircle (`ε → 0⁺`) and outer edges (`R → ∞`).

## Source correspondence

Formalizes the indented contour $\gamma_n$ and asymptotic edge estimates from
`Generalized_Bernoulli_numbers_and__Riemann_zeta_function.tex`
(`arXiv:2308.12521`):

* Section 2, Figure 1, Lemma 2.1, and Section 3.1, Lemma 3.1:
  `indentedDomain`, `indentedRectBoundary`, `isPiecewiseC1On_indentedRectBoundary`,
  `isNullHomologous_indentedRectBoundary`, `windingNumber_indentedRectBoundary_eq_one`,
  `classicalResidueTheorem_indentedRectBoundary`, `integral_indentedRectBoundary`,
  `tendsto_semicircle_integral_zero`, and `outerEdgesIntegral_norm_le`.

## Formalization Notes

See `README.md#formalization-notes` regarding the pointwise top-edge bound
$O(1 / (R_n e^{R_n}))$ stated in the proofs of Lemma 2.1 and Lemma 3.1; `outerEdgesIntegral_norm_le`
uses the valid integrable bound $C_2 e^{-|x|}$ along the horizontal top segment.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval

namespace Papers.arxiv_2308_12521

/-! ### Domain and indented rectangular contour -/

/-- Open ambient domain containing the indented rectangular contour `indentedRectBoundary R ε`
while excising a closed ball of radius `ε / 2` around the origin. -/
def indentedDomain (R ε : ℝ) : Set ℂ :=
  (Set.Ioo (-R - 1) (R + 1) ×ℂ Set.Ioo (-1) (R + 1)) \ Metric.closedBall 0 (ε / 2)

/-- Characteristic definition of `indentedDomain`. -/
theorem indentedDomain_def (R ε : ℝ) :
    indentedDomain R ε =
      (Set.Ioo (-R - 1) (R + 1) ×ℂ Set.Ioo (-1) (R + 1)) \ Metric.closedBall 0 (ε / 2) := by
  rfl

/-- Membership characterization for `indentedDomain`. -/
@[simp]
theorem mem_indentedDomain_iff {R ε : ℝ} {z : ℂ} :
    z ∈ indentedDomain R ε ↔
      ((-R - 1 < z.re ∧ z.re < R + 1) ∧ (-1 < z.im ∧ z.im < R + 1)) ∧ ε / 2 < ‖z‖ := by
  simp [indentedDomain_def, Complex.mem_reProdIm, Metric.mem_closedBall, dist_zero_right]

/-- The ambient domain `indentedDomain R ε` is open. -/
theorem isOpen_indentedDomain (R ε : ℝ) : IsOpen (indentedDomain R ε) :=
  (isOpen_Ioo.reProdIm isOpen_Ioo).sdiff Metric.isClosed_closedBall

/-- The indented rectangular contour on `[0, 4]`:
* on `[0, 1/3]`, the real segment from `-R` to `-ε`;
* on `(1/3, 2/3]`, the upper semicircle of radius `ε` from `-ε` through `ε * I` to `+ε`;
* on `(2/3, 1]`, the real segment from `+ε` to `+R`;
* for `t > 1`, the right, top, and left edges of `Complex.rectBoundary (-R) (R + R * I)`. -/
def indentedRectBoundary (R ε : ℝ) (t : ℝ) : ℂ :=
  if t ≤ 1 / 3 then ((-R + (3 * t) * (R - ε) : ℝ) : ℂ)
  else if t ≤ 2 / 3 then (ε : ℂ) * Complex.exp ((Real.pi * (2 - 3 * t) : ℝ) * Complex.I)
  else if t ≤ 1 then ((ε + (3 * t - 2) * (R - ε) : ℝ) : ℂ)
  else Complex.rectBoundary (-R) (R + R * Complex.I) t

/-- Characteristic definition of `indentedRectBoundary`. -/
theorem indentedRectBoundary_def (R ε t : ℝ) :
    indentedRectBoundary R ε t =
      if t ≤ 1 / 3 then ((-R + (3 * t) * (R - ε) : ℝ) : ℂ)
      else if t ≤ 2 / 3 then (ε : ℂ) * Complex.exp ((Real.pi * (2 - 3 * t) : ℝ) * Complex.I)
      else if t ≤ 1 then ((ε + (3 * t - 2) * (R - ε) : ℝ) : ℂ)
      else Complex.rectBoundary (-R) (R + R * Complex.I) t := by
  rfl

theorem indentedRectBoundary_of_le_one_third {R ε t : ℝ} (ht : t ≤ 1 / 3) :
    indentedRectBoundary R ε t = ((-R + (3 * t) * (R - ε) : ℝ) : ℂ) :=
  ite_eq_left ht

theorem indentedRectBoundary_of_one_third_lt_of_le_two_third {R ε t : ℝ}
    (ht₁ : 1 / 3 < t) (ht₂ : t ≤ 2 / 3) :
    indentedRectBoundary R ε t =
      (ε : ℂ) * Complex.exp ((Real.pi * (2 - 3 * t) : ℝ) * Complex.I) := by
  rw [indentedRectBoundary_def, ite_eq_right (not_le.2 ht₁), ite_eq_left ht₂]

theorem indentedRectBoundary_of_mem_Icc_one_third_two_third {R ε t : ℝ}
    (ht : t ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)) :
    indentedRectBoundary R ε t =
      (ε : ℂ) * Complex.exp ((Real.pi * (2 - 3 * t) : ℝ) * Complex.I) := by
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · rw [indentedRectBoundary_of_le_one_third le_rfl]
    norm_num [Complex.exp_pi_mul_I]
    ring
  · exact indentedRectBoundary_of_one_third_lt_of_le_two_third hlt ht.2

theorem indentedRectBoundary_of_two_third_lt_of_le_one {R ε t : ℝ}
    (ht₁ : 2 / 3 < t) (ht₂ : t ≤ 1) :
    indentedRectBoundary R ε t = ((ε + (3 * t - 2) * (R - ε) : ℝ) : ℂ) := by
  rw [indentedRectBoundary_def, ite_eq_right (not_le.2 (lt_trans (by norm_num) ht₁)),
    ite_eq_right (not_le.2 ht₁), ite_eq_left ht₂]

theorem indentedRectBoundary_of_mem_Icc_two_third_one {R ε t : ℝ}
    (ht : t ∈ Set.Icc (2 / 3 : ℝ) 1) :
    indentedRectBoundary R ε t = ((ε + (3 * t - 2) * (R - ε) : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · rw [indentedRectBoundary_of_one_third_lt_of_le_two_third (by norm_num) le_rfl]
    norm_num
  · exact indentedRectBoundary_of_two_third_lt_of_le_one hlt ht.2

theorem indentedRectBoundary_of_one_lt {R ε t : ℝ} (ht : 1 < t) :
    indentedRectBoundary R ε t = Complex.rectBoundary (-R) (R + R * Complex.I) t := by
  rw [indentedRectBoundary_def, ite_eq_right (not_le.2 (lt_trans (by norm_num) ht)),
    ite_eq_right (not_le.2 (lt_trans (by norm_num) ht)), ite_eq_right (not_le.2 ht)]

theorem indentedRectBoundary_of_one_le {R ε t : ℝ} (ht : 1 ≤ t) :
    indentedRectBoundary R ε t = Complex.rectBoundary (-R) (R + R * Complex.I) t := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [indentedRectBoundary_of_two_third_lt_of_le_one (by norm_num) le_rfl]
    simp [Complex.rectBoundary_one]
    ring
  · exact indentedRectBoundary_of_one_lt hlt

@[simp]
theorem indentedRectBoundary_zero (R ε : ℝ) :
    indentedRectBoundary R ε 0 = -(R : ℂ) := by
  rw [indentedRectBoundary_of_le_one_third (by norm_num)]
  simp

theorem indentedRectBoundary_one_third (R ε : ℝ) :
    indentedRectBoundary R ε (1 / 3) = -(ε : ℂ) := by
  rw [indentedRectBoundary_of_le_one_third le_rfl]
  ring_nf
  simp

@[simp]
theorem indentedRectBoundary_inv_three (R ε : ℝ) :
    indentedRectBoundary R ε 3⁻¹ = -(ε : ℂ) := by
  simpa only [one_div] using indentedRectBoundary_one_third R ε

@[simp]
theorem indentedRectBoundary_two_third (R ε : ℝ) :
    indentedRectBoundary R ε (2 / 3) = (ε : ℂ) := by
  rw [indentedRectBoundary_of_one_third_lt_of_le_two_third (by norm_num) le_rfl]
  norm_num

@[simp]
theorem indentedRectBoundary_one (R ε : ℝ) :
    indentedRectBoundary R ε 1 = (R : ℂ) := by
  rw [indentedRectBoundary_of_two_third_lt_of_le_one (by norm_num) le_rfl]
  ring_nf

@[simp]
theorem indentedRectBoundary_four (R ε : ℝ) :
    indentedRectBoundary R ε 4 = -(R : ℂ) := by
  rw [indentedRectBoundary_of_one_lt (by norm_num), Complex.rectBoundary_four]

theorem indentedRectBoundary_closed (R ε : ℝ) :
    indentedRectBoundary R ε 0 = indentedRectBoundary R ε 4 := by
  simp

/-- For `0 < ε < R`, the indented rectangular contour over `[0, 4]` lies in the closed rectangle
`Complex.Rectangle (-R) (R + R * Complex.I)`. -/
theorem mem_rectangle_of_indentedRectBoundary {R ε t : ℝ} (hε : 0 < ε) (hεR : ε < R)
    (ht : t ∈ Set.Icc 0 4) :
    indentedRectBoundary R ε t ∈ Complex.Rectangle (-R) (R + R * Complex.I) := by
  have hR : 0 < R := hε.trans hεR
  rw [Complex.Rectangle, Complex.mem_reProdIm]
  simp only [Complex.neg_re, Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.neg_im,
    neg_zero, Complex.add_im, Complex.mul_im, zero_add]
  rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le hR.le]
  rcases le_or_gt t (1 / 3) with h1 | h1
  · rw [indentedRectBoundary_of_le_one_third h1]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Set.mem_Icc]
    refine ⟨⟨?_, ?_⟩, le_rfl, hR.le⟩
    · nlinarith [ht.1]
    · nlinarith
  · rcases le_or_gt t (2 / 3) with h2 | h2
    · rw [indentedRectBoundary_of_one_third_lt_of_le_two_third h1 h2]
      have harg : Real.pi * (2 - 3 * t) ∈ Set.Icc 0 Real.pi :=
        ⟨mul_nonneg Real.pi_pos.le (by linarith),
          mul_le_of_le_one_right Real.pi_pos.le (by linarith)⟩
      have hcos := Real.cos_mem_Icc (Real.pi * (2 - 3 * t))
      have hsin := Real.sin_nonneg_of_nonneg_of_le_pi harg.1 harg.2
      have hsin1 := Real.sin_le_one (Real.pi * (2 - 3 * t))
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.mul_im, add_zero, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Set.mem_Icc]
      exact ⟨⟨by nlinarith [hcos.1], by nlinarith [hcos.2]⟩,
        ⟨mul_nonneg hε.le hsin, by nlinarith⟩⟩
    · rcases le_or_gt t 1 with h3 | h3
      · rw [indentedRectBoundary_of_two_third_lt_of_le_one h2 h3]
        simp only [Complex.ofReal_re, Complex.ofReal_im, Set.mem_Icc]
        refine ⟨⟨?_, ?_⟩, le_rfl, hR.le⟩
        · nlinarith
        · nlinarith
      · rw [indentedRectBoundary_of_one_lt h3]
        have hmem := Complex.rectBoundary_mem_rectangle (z := (-R : ℂ)) (w := R + R * Complex.I) t
        rw [Complex.Rectangle, Complex.mem_reProdIm] at hmem
        simp only [Complex.neg_re, Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re,
          mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.neg_im,
          neg_zero, Complex.add_im, Complex.mul_im, zero_add,
          Set.uIcc_of_le (by linarith : -R ≤ R), Set.uIcc_of_le hR.le] at hmem
        exact hmem

/-- For `0 < ε < R`, every point of `indentedRectBoundary R ε` on `[0, 4]` has norm at least `ε`. -/
theorem norm_indentedRectBoundary_ge {R ε t : ℝ} (hε : 0 < ε) (hεR : ε < R)
    (ht : t ∈ Set.Icc 0 4) :
    ε ≤ ‖indentedRectBoundary R ε t‖ := by
  have hR : 0 < R := hε.trans hεR
  rcases le_or_gt t (1 / 3) with h1 | h1
  · rw [indentedRectBoundary_of_le_one_third h1, Complex.norm_real, Real.norm_eq_abs]
    exact le_trans (by nlinarith) (neg_le_abs _)
  · rcases le_or_gt t (2 / 3) with h2 | h2
    · rw [indentedRectBoundary_of_one_third_lt_of_le_two_third h1 h2, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    · rcases le_or_gt t 1 with h3 | h3
      · rw [indentedRectBoundary_of_two_third_lt_of_le_one h2 h3, Complex.norm_real,
          Real.norm_eq_abs]
        exact le_trans (by nlinarith) (le_abs_self _)
      · rw [indentedRectBoundary_of_one_lt h3]
        rcases le_or_gt t 2 with h4 | h4
        · rw [Complex.rectBoundary_of_mem_Icc_one_two ⟨h3.le, h4⟩]
          refine le_trans hεR.le (le_trans (le_abs_self R) ?_)
          simpa using Complex.abs_re_le_norm
            ((R : ℂ) + ((0 + (t - 1) * (R - 0) : ℝ) : ℂ) * Complex.I)
        · rcases le_or_gt t 3 with h5 | h5
          · rw [Complex.rectBoundary_of_mem_Icc_two_three ⟨h4.le, h5⟩]
            refine le_trans hεR.le (le_trans (le_abs_self R) ?_)
            simpa using Complex.abs_im_le_norm
              (((R + (t - 2) * (-R - R) : ℝ) : ℂ) + (R : ℂ) * Complex.I)
          · rw [Complex.rectBoundary_of_mem_Icc_three_four ⟨h5.le, ht.2⟩]
            refine le_trans hεR.le (le_trans (abs_neg R ▸ le_abs_self R) ?_)
            simpa using Complex.abs_re_le_norm
              ((-R : ℂ) + ((R + (t - 3) * (0 - R) : ℝ) : ℂ) * Complex.I)

/-- For `0 < ε < R`, the indented rectangular contour over `[0, 4]` lies inside
`indentedDomain R ε`. -/
theorem indentedRectBoundary_mem_indentedDomain {R ε t : ℝ} (hε : 0 < ε) (hεR : ε < R)
    (ht : t ∈ Set.Icc 0 4) :
    indentedRectBoundary R ε t ∈ indentedDomain R ε := by
  have hrect := mem_rectangle_of_indentedRectBoundary hε hεR ht
  have hR : 0 < R := hε.trans hεR
  rw [Complex.Rectangle, Complex.mem_reProdIm] at hrect
  simp only [Complex.neg_re, Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.neg_im,
    neg_zero, Complex.add_im, Complex.mul_im, zero_add] at hrect
  rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le hR.le, Set.mem_Icc, Set.mem_Icc] at hrect
  rw [mem_indentedDomain_iff]
  refine ⟨⟨⟨by linarith [hrect.1.1], by linarith [hrect.1.2]⟩,
    ⟨by linarith [hrect.2.1], by linarith [hrect.2.2]⟩⟩, ?_⟩
  exact lt_of_lt_of_le (by linarith) (norm_indentedRectBoundary_ge hε hεR ht)

/-- For `0 < ε`, the indented rectangular contour avoids the open interior rectangle
`Set.Ioo (-R) R ×ℂ Set.Ioo ε R`. -/
theorem indentedRectBoundary_notMem_openRect {R ε t : ℝ} (hε : 0 < ε)
    (ht : t ∈ Set.Icc 0 4) :
    indentedRectBoundary R ε t ∉ Set.Ioo (-R) R ×ℂ Set.Ioo ε R := by
  rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo]
  intro ⟨⟨hre₁, hre₂⟩, him₁, him₂⟩
  rcases le_or_gt t (1 / 3) with h1 | h1
  · rw [indentedRectBoundary_of_le_one_third h1] at him₁
    simp only [Complex.ofReal_im] at him₁
    linarith
  · rcases le_or_gt t (2 / 3) with h2 | h2
    · rw [indentedRectBoundary_of_one_third_lt_of_le_two_third h1 h2] at him₁
      have him_le : ((ε : ℂ) * Complex.exp ((Real.pi * (2 - 3 * t) : ℝ) * Complex.I)).im ≤ ε := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.exp_ofReal_mul_I_im]
        nlinarith [Real.sin_le_one (Real.pi * (2 - 3 * t))]
      linarith
    · rcases le_or_gt t 1 with h3 | h3
      · rw [indentedRectBoundary_of_two_third_lt_of_le_one h2 h3] at him₁
        simp only [Complex.ofReal_im] at him₁
        linarith
      · rw [indentedRectBoundary_of_one_lt h3] at hre₁ hre₂ him₂
        rcases le_or_gt t 2 with h4 | h4
        · rw [Complex.rectBoundary_of_mem_Icc_one_two ⟨h3.le, h4⟩] at hre₂
          simp at hre₂
        · rcases le_or_gt t 3 with h5 | h5
          · rw [Complex.rectBoundary_of_mem_Icc_two_three ⟨h4.le, h5⟩] at him₂
            simp at him₂
          · rw [Complex.rectBoundary_of_mem_Icc_three_four ⟨h5.le, ht.2⟩] at hre₁
            simp at hre₁

/-- The indented rectangular contour `indentedRectBoundary R ε` is piecewise `C¹` on `[0, 4]`. -/
theorem isPiecewiseC1On_indentedRectBoundary (R ε : ℝ) :
    TauCeti.IsPiecewiseC1On (indentedRectBoundary R ε) 0 4 := by
  have hofReal : ContDiff ℝ 1 (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  let p₁ : ℝ → ℂ := fun t => ((-R + (3 * t) * (R - ε) : ℝ) : ℂ)
  let p₂ : ℝ → ℂ := fun t => (ε : ℂ) * Complex.exp ((Real.pi * (2 - 3 * t) : ℝ) * Complex.I)
  let p₃ : ℝ → ℂ := fun t => ((ε + (3 * t - 2) * (R - ε) : ℝ) : ℂ)
  let p₄ : ℝ → ℂ := Complex.rectBoundary (-R) (R + R * Complex.I)
  have hp₁ : TauCeti.IsPiecewiseC1On p₁ 0 (1 / 3) :=
    .of_contDiffOn (hofReal.comp (by fun_prop)).contDiffOn
  have hp₂ : TauCeti.IsPiecewiseC1On p₂ (1 / 3) (2 / 3) :=
    .of_contDiffOn
      (contDiff_const.mul ((hofReal.comp (by fun_prop)).mul contDiff_const).cexp).contDiffOn
  have hp₃ : TauCeti.IsPiecewiseC1On p₃ (2 / 3) 1 :=
    .of_contDiffOn (hofReal.comp (by fun_prop)).contDiffOn
  have hp₄ : TauCeti.IsPiecewiseC1On p₄ 1 4 :=
    (Complex.isPiecewiseC1On_rectBoundary (-R) (R + R * Complex.I)).mono (by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc (by norm_num) le_rfl)
  have h34 : TauCeti.IsPiecewiseC1On (fun t => if t ≤ 1 then p₃ t else p₄ t) (2 / 3) 4 :=
    hp₃.if_le hp₄ (by norm_num) (by norm_num) (by
      dsimp only [p₃, p₄]
      rw [Complex.rectBoundary_one]
      norm_num)
  have h24 : TauCeti.IsPiecewiseC1On
      (fun t => if t ≤ 2 / 3 then p₂ t else if t ≤ 1 then p₃ t else p₄ t) (1 / 3) 4 :=
    hp₂.if_le h34 (by norm_num) (by norm_num) (by
      dsimp only [p₂, p₃]
      rw [ite_eq_left (by norm_num : (2 / 3 : ℝ) ≤ 1)]
      norm_num)
  have h14 : TauCeti.IsPiecewiseC1On (indentedRectBoundary R ε) 0 4 := by
    change TauCeti.IsPiecewiseC1On
      (fun t => if t ≤ 1 / 3 then p₁ t else if t ≤ 2 / 3 then p₂ t else
        if t ≤ 1 then p₃ t else p₄ t) 0 4
    exact hp₁.if_le h24 (by norm_num) (by norm_num) (by
      dsimp only [p₁, p₂]
      rw [ite_eq_left (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)]
      norm_num [Complex.exp_pi_mul_I]
      ring)
  exact h14

/-! ### Winding numbers and null-homology -/

/-- Outside the outer closed rectangle, `indentedRectBoundary R ε` has winding number `0`. -/
theorem windingNumber_indentedRectBoundary_eq_zero_of_notMem_rectangle {R ε : ℝ}
    (hε : 0 < ε) (hεR : ε < R) {p : ℂ}
    (hp : p ∉ Complex.Rectangle (-R) (R + R * Complex.I)) :
    TauCeti.Contour.windingNumber (indentedRectBoundary R ε) 0 4 p = 0 := by
  refine TauCeti.Contour.windingNumber_eq_zero_of_starConvex
    ((Complex.convex_rectangle (-R) (R + R * Complex.I)).starConvex
      (mem_rectangle_of_indentedRectBoundary hε hεR ⟨le_rfl, by norm_num⟩))
    (isPiecewiseC1On_indentedRectBoundary R ε)
    (indentedRectBoundary_closed R ε)
    (fun t ht => mem_rectangle_of_indentedRectBoundary hε hεR
      (by rwa [Set.uIcc_of_le (by norm_num)] at ht))
    hp

/-- Auxiliary reparametrized raised rectangle contour on `[0, 4]` matching
`Complex.rectBoundary (-R + ε * I) (R + R * I)` on `[1, 4]` and running linearly along the bottom
edge `[-R + ε * I, R + ε * I]` across `[0, 1/3]`, `[1/3, 2/3]`, and `[2/3, 1]`. -/
def raisedRectMid (R ε : ℝ) (t : ℝ) : ℂ :=
  if t ≤ 1 / 3 then ((-R + (3 * t) * (R - ε) : ℝ) : ℂ) + (ε : ℂ) * Complex.I
  else if t ≤ 2 / 3 then ((-ε + (3 * t - 1) * (2 * ε) : ℝ) : ℂ) + (ε : ℂ) * Complex.I
  else if t ≤ 1 then ((ε + (3 * t - 2) * (R - ε) : ℝ) : ℂ) + (ε : ℂ) * Complex.I
  else Complex.rectBoundary (-R + ε * Complex.I) (R + R * Complex.I) t

/-- Characteristic definition of `raisedRectMid`. -/
theorem raisedRectMid_def (R ε t : ℝ) :
    raisedRectMid R ε t =
      if t ≤ 1 / 3 then ((-R + (3 * t) * (R - ε) : ℝ) : ℂ) + (ε : ℂ) * Complex.I
      else if t ≤ 2 / 3 then ((-ε + (3 * t - 1) * (2 * ε) : ℝ) : ℂ) + (ε : ℂ) * Complex.I
      else if t ≤ 1 then ((ε + (3 * t - 2) * (R - ε) : ℝ) : ℂ) + (ε : ℂ) * Complex.I
      else Complex.rectBoundary (-R + ε * Complex.I) (R + R * Complex.I) t := by
  rfl

theorem raisedRectMid_of_le_one_third {R ε t : ℝ} (ht : t ≤ 1 / 3) :
    raisedRectMid R ε t = ((-R + (3 * t) * (R - ε) : ℝ) : ℂ) + (ε : ℂ) * Complex.I :=
  ite_eq_left ht

theorem raisedRectMid_of_one_third_lt_of_le_two_third {R ε t : ℝ}
    (ht₁ : 1 / 3 < t) (ht₂ : t ≤ 2 / 3) :
    raisedRectMid R ε t = ((-ε + (3 * t - 1) * (2 * ε) : ℝ) : ℂ) + (ε : ℂ) * Complex.I := by
  rw [raisedRectMid_def, ite_eq_right (not_le.2 ht₁), ite_eq_left ht₂]

theorem raisedRectMid_of_two_third_lt_of_le_one {R ε t : ℝ}
    (ht₁ : 2 / 3 < t) (ht₂ : t ≤ 1) :
    raisedRectMid R ε t = ((ε + (3 * t - 2) * (R - ε) : ℝ) : ℂ) + (ε : ℂ) * Complex.I := by
  rw [raisedRectMid_def, ite_eq_right (not_le.2 (lt_trans (by norm_num) ht₁)),
    ite_eq_right (not_le.2 ht₁), ite_eq_left ht₂]

theorem raisedRectMid_of_one_lt {R ε t : ℝ} (ht : 1 < t) :
    raisedRectMid R ε t = Complex.rectBoundary (-R + ε * Complex.I) (R + R * Complex.I) t := by
  rw [raisedRectMid_def, ite_eq_right (not_le.2 (lt_trans (by norm_num) ht)),
    ite_eq_right (not_le.2 (lt_trans (by norm_num) ht)), ite_eq_right (not_le.2 ht)]

@[simp]
theorem raisedRectMid_zero (R ε : ℝ) :
    raisedRectMid R ε 0 = -(R : ℂ) + (ε : ℂ) * Complex.I := by
  rw [raisedRectMid_of_le_one_third (by norm_num)]
  simp

@[simp]
theorem raisedRectMid_four (R ε : ℝ) :
    raisedRectMid R ε 4 = -(R : ℂ) + (ε : ℂ) * Complex.I := by
  rw [raisedRectMid_of_one_lt (by norm_num), Complex.rectBoundary_four]

theorem raisedRectMid_closed (R ε : ℝ) :
    raisedRectMid R ε 0 = raisedRectMid R ε 4 := by
  simp

/-- The auxiliary contour `raisedRectMid R ε` is piecewise `C¹` on `[0, 4]`. -/
theorem isPiecewiseC1On_raisedRectMid (R ε : ℝ) :
    TauCeti.IsPiecewiseC1On (raisedRectMid R ε) 0 4 := by
  have hofReal : ContDiff ℝ 1 (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  let q₁ : ℝ → ℂ := fun t => ((-R + (3 * t) * (R - ε) : ℝ) : ℂ) + (ε : ℂ) * Complex.I
  let q₂ : ℝ → ℂ := fun t => ((-ε + (3 * t - 1) * (2 * ε) : ℝ) : ℂ) + (ε : ℂ) * Complex.I
  let q₃ : ℝ → ℂ := fun t => ((ε + (3 * t - 2) * (R - ε) : ℝ) : ℂ) + (ε : ℂ) * Complex.I
  let q₄ : ℝ → ℂ := Complex.rectBoundary (-R + ε * Complex.I) (R + R * Complex.I)
  have hq₁ : TauCeti.IsPiecewiseC1On q₁ 0 (1 / 3) :=
    .of_contDiffOn ((hofReal.comp (by fun_prop)).add contDiff_const).contDiffOn
  have hq₂ : TauCeti.IsPiecewiseC1On q₂ (1 / 3) (2 / 3) :=
    .of_contDiffOn ((hofReal.comp (by fun_prop)).add contDiff_const).contDiffOn
  have hq₃ : TauCeti.IsPiecewiseC1On q₃ (2 / 3) 1 :=
    .of_contDiffOn ((hofReal.comp (by fun_prop)).add contDiff_const).contDiffOn
  have hq₄ : TauCeti.IsPiecewiseC1On q₄ 1 4 :=
    (Complex.isPiecewiseC1On_rectBoundary (-R + ε * Complex.I) (R + R * Complex.I)).mono (by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc (by norm_num) le_rfl)
  have h34 : TauCeti.IsPiecewiseC1On (fun t => if t ≤ 1 then q₃ t else q₄ t) (2 / 3) 4 :=
    hq₃.if_le hq₄ (by norm_num) (by norm_num) (by
      dsimp only [q₃, q₄]
      rw [Complex.rectBoundary_one]
      simp [add_comm]
      ring)
  have h24 : TauCeti.IsPiecewiseC1On
      (fun t => if t ≤ 2 / 3 then q₂ t else if t ≤ 1 then q₃ t else q₄ t) (1 / 3) 4 :=
    hq₂.if_le h34 (by norm_num) (by norm_num) (by
      dsimp only [q₂, q₃]
      rw [ite_eq_left (by norm_num : (2 / 3 : ℝ) ≤ 1)]
      ring_nf)
  change TauCeti.IsPiecewiseC1On
    (fun t => if t ≤ 1 / 3 then q₁ t else if t ≤ 2 / 3 then q₂ t else
      if t ≤ 1 then q₃ t else q₄ t) 0 4
  exact hq₁.if_le h24 (by norm_num) (by norm_num) (by
    dsimp only [q₁, q₂]
    rw [ite_eq_left (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)]
    ring_nf)

/-- The linear homotopy between `raisedRectMid R ε` and `rectBoundary (-R + ε * I) (R + R * I)`
remains inside the frontier of `Rectangle (-R + ε * I) (R + R * I)`. -/
private theorem linearHomotopy_raisedRectMid_mem_frontier {R ε s t : ℝ}
    (hε : 0 < ε) (hεR : ε < R) (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 4) :
    ((1 - s : ℝ) • raisedRectMid R ε t +
        s • Complex.rectBoundary (-R + ε * Complex.I) (R + R * Complex.I) t) ∈
      frontier (Complex.Rectangle (-R + ε * Complex.I) (R + R * Complex.I)) := by
  have hR : 0 < R := hε.trans hεR
  rcases le_or_gt t 1 with ht1 | ht1
  · have h_im : (raisedRectMid R ε t).im = ε := by
      rcases le_or_gt t (1 / 3) with h1 | h1
      · rw [raisedRectMid_of_le_one_third h1]
        simp
      · rcases le_or_gt t (2 / 3) with h2 | h2
        · rw [raisedRectMid_of_one_third_lt_of_le_two_third h1 h2]
          simp
        · rw [raisedRectMid_of_two_third_lt_of_le_one h2 ht1]
          simp
    have h_re : (raisedRectMid R ε t).re ∈ Set.Icc (-R) R := by
      rcases le_or_gt t (1 / 3) with h1 | h1
      · rw [raisedRectMid_of_le_one_third h1]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Set.mem_Icc]
        exact ⟨by nlinarith [ht.1], by nlinarith⟩
      · rcases le_or_gt t (2 / 3) with h2 | h2
        · rw [raisedRectMid_of_one_third_lt_of_le_two_third h1 h2]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Set.mem_Icc]
          exact ⟨by nlinarith, by nlinarith⟩
        · rw [raisedRectMid_of_two_third_lt_of_le_one h2 ht1]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Set.mem_Icc]
          exact ⟨by nlinarith, by nlinarith⟩
    have hrb := Complex.rectBoundary_of_mem_Icc_zero_one
      (z := (-R + ε * Complex.I : ℂ)) (w := R + R * Complex.I) ⟨ht.1, ht1⟩
    have hrb_im : (Complex.rectBoundary (-R + ε * Complex.I) (R + R * Complex.I) t).im = ε := by
      rw [hrb]
      simp
    have hrb_re :
        (Complex.rectBoundary (-R + ε * Complex.I) (R + R * Complex.I) t).re ∈ Set.Icc (-R) R := by
      rw [hrb]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.neg_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Set.mem_Icc]
      exact ⟨by nlinarith [ht.1], by nlinarith⟩
    rw [Complex.frontier_rectangle]
    refine Set.mem_union_left _ ?_
    rw [Complex.mem_reProdIm]
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero,
      Complex.neg_re, Complex.I_re, mul_one, Complex.I_im, zero_add, Complex.neg_im,
      neg_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, Or.inl ?_⟩
    · rw [Set.uIcc_of_le (by linarith)]
      exact ⟨by nlinarith [hs.1, hs.2, h_re.1, hrb_re.1],
        by nlinarith [hs.1, hs.2, h_re.2, hrb_re.2]⟩
    · rw [h_im, hrb_im]
      ring
  · rw [raisedRectMid_of_one_lt ht1]
    have hsum : (1 - s : ℝ) • Complex.rectBoundary (-R + ε * Complex.I) (R + R * Complex.I) t +
        s • Complex.rectBoundary (-R + ε * Complex.I) (R + R * Complex.I) t =
        Complex.rectBoundary (-R + ε * Complex.I) (R + R * Complex.I) t := by
      rw [← add_smul, sub_add_cancel, one_smul]
    rw [hsum]
    exact Complex.rectBoundary_mem_frontier t

/-- `raisedRectMid R ε` has the same winding number as
`Complex.rectBoundary (-R + ε * I) (R + R * I)` about any point not on the frontier of
`Complex.Rectangle (-R + ε * I) (R + R * I)`. -/
theorem windingNumber_raisedRectMid_eq_rectBoundary {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R)
    {p : ℂ} (hp : p ∉ frontier (Complex.Rectangle (-R + ε * Complex.I) (R + R * Complex.I))) :
    TauCeti.Contour.windingNumber (raisedRectMid R ε) 0 4 p =
      TauCeti.Contour.windingNumber
        (Complex.rectBoundary (-R + ε * Complex.I) (R + R * Complex.I)) 0 4 p := by
  let γ₁ := raisedRectMid R ε
  let γ₂ := Complex.rectBoundary (-R + ε * Complex.I) (R + R * Complex.I)
  let H : ℝ → ℝ → ℂ := fun s t => (1 - s : ℝ) • γ₁ t + s • γ₂ t
  have hpw₁ := isPiecewiseC1On_raisedRectMid R ε
  have hpw₂ := Complex.isPiecewiseC1On_rectBoundary (-R + ε * Complex.I) (R + R * Complex.I)
  have hhom := TauCeti.Contour.windingNumber_eq_of_continuousOn_uncurry (H := H) (w := p)
    isPreconnected_Icc
    (by
      have h1 : ContinuousOn (fun x : ℝ × ℝ => γ₁ x.2) (Set.Icc 0 1 ×ˢ Set.uIcc 0 4) :=
        hpw₁.continuousOn.comp continuousOn_snd fun _ hx => hx.2
      have h2 : ContinuousOn (fun x : ℝ × ℝ => γ₂ x.2) (Set.Icc 0 1 ×ˢ Set.uIcc 0 4) :=
        hpw₂.continuousOn.comp continuousOn_snd fun _ hx => hx.2
      exact (((continuous_const.sub continuous_fst).continuousOn).smul h1).add
        (continuous_fst.continuousOn.smul h2))
    (fun s _ => (hpw₁.const_smul (1 - s)).add (hpw₂.const_smul s))
    (fun s _ => by
      dsimp only [H, γ₁, γ₂]
      rw [raisedRectMid_closed, Complex.rectBoundary_zero, Complex.rectBoundary_four])
    (fun s hs t ht hEq => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      exact hp (hEq ▸ linearHomotopy_raisedRectMid_mem_frontier hε hεR hs ht))
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have h0 : H 0 = γ₁ := funext fun t => by simp [H]
  have h1 : H 1 = γ₂ := funext fun t => by simp [H]
  rwa [h0, h1] at hhom

/-- `raisedRectMid R ε` has the same winding number as
`Complex.rectBoundary (-R + ε * I) (R + R * I)` outside
`Complex.Rectangle (-R + ε * I) (R + R * I)`. -/
theorem windingNumber_raisedRectMid_eq_rectBoundary_of_notMem_rectangle {R ε : ℝ}
    (hε : 0 < ε) (hεR : ε < R) {p : ℂ}
    (hp : p ∉ Complex.Rectangle (-R + ε * Complex.I) (R + R * Complex.I)) :
    TauCeti.Contour.windingNumber (raisedRectMid R ε) 0 4 p =
      TauCeti.Contour.windingNumber
        (Complex.rectBoundary (-R + ε * Complex.I) (R + R * Complex.I)) 0 4 p :=
  windingNumber_raisedRectMid_eq_rectBoundary hε hεR
    fun h => hp ((Complex.isClosed_rectangle _ _).frontier_subset h)

/-- `raisedRectMid R ε` has the same winding number as
`Complex.rectBoundary (-R + ε * I) (R + R * I)` inside `Set.Ioo (-R) R ×ℂ Set.Ioo ε R`. -/
theorem windingNumber_raisedRectMid_eq_rectBoundary_of_mem_openRect {R ε : ℝ}
    (hε : 0 < ε) (hεR : ε < R) {p : ℂ}
    (hp : p ∈ Set.Ioo (-R) R ×ℂ Set.Ioo ε R) :
    TauCeti.Contour.windingNumber (raisedRectMid R ε) 0 4 p =
      TauCeti.Contour.windingNumber
        (Complex.rectBoundary (-R + ε * Complex.I) (R + R * Complex.I)) 0 4 p := by
  have hp' : p ∈ Set.Ioo (-R + ε * Complex.I).re (R + R * Complex.I).re ×ℂ
      Set.Ioo (-R + ε * Complex.I).im (R + R * Complex.I).im := by
    simpa using hp
  have hre_le : (-R + ε * Complex.I).re ≤ (R + R * Complex.I).re := by
    simp
    linarith [hε.trans hεR]
  rw [← Complex.interior_rectangle hre_le (by simpa using hεR.le)] at hp'
  exact windingNumber_raisedRectMid_eq_rectBoundary hε hεR
    (Set.disjoint_left.1 disjoint_interior_frontier hp')

/-- Linear homotopy from `indentedRectBoundary R ε` to `raisedRectMid R ε`. -/
private def indentedHomotopy (R ε : ℝ) (s t : ℝ) : ℂ :=
  (1 - s : ℝ) • indentedRectBoundary R ε t + s • raisedRectMid R ε t

/-- The linear homotopy from `indentedRectBoundary R ε` to `raisedRectMid R ε` stays at distance
strictly greater than `ε / 2` from the origin for `s ∈ [0, 1]` and `t ∈ [0, 4]`. -/
private theorem norm_indentedHomotopy_gt {R ε s t : ℝ} (hε : 0 < ε) (hεR : ε < R)
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 4) :
    ε / 2 < ‖indentedHomotopy R ε s t‖ := by
  have hR : 0 < R := hε.trans hεR
  dsimp only [indentedHomotopy]
  rcases le_or_gt t (1 / 3) with h1 | h1
  · rw [indentedRectBoundary_of_le_one_third h1, raisedRectMid_of_le_one_third h1]
    set z : ℂ := (1 - s : ℝ) • ((-R + (3 * t) * (R - ε) : ℝ) : ℂ) +
      s • (((-R + (3 * t) * (R - ε) : ℝ) : ℂ) + (ε : ℂ) * Complex.I)
    have hre : z.re = -R + (3 * t) * (R - ε) := by
      dsimp [z]; simp; ring
    have hle : -R + (3 * t) * (R - ε) ≤ -ε := by nlinarith
    have hnorm : ε ≤ ‖z‖ := by
      have hneg : ε ≤ -z.re := by rw [hre]; linarith
      exact le_trans hneg (le_trans (neg_le_abs z.re) (Complex.abs_re_le_norm z))
    linarith
  · rcases le_or_gt t (2 / 3) with h2 | h2
    · rw [indentedRectBoundary_of_one_third_lt_of_le_two_third h1 h2,
        raisedRectMid_of_one_third_lt_of_le_two_third h1 h2]
      let u : ℝ := 3 * t - 1
      have hu : u ∈ Set.Icc 0 1 := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
      have harg : Real.pi * (2 - 3 * t) = Real.pi - Real.pi * u := by
        dsimp [u]; ring
      have hcos_eq : Real.cos (Real.pi * (2 - 3 * t)) = -Real.cos (Real.pi * u) := by
        rw [harg, Real.cos_pi_sub]
      have hsin_eq : Real.sin (Real.pi * (2 - 3 * t)) = Real.sin (Real.pi * u) := by
        rw [harg, Real.sin_pi_sub]
      set z : ℂ := (1 - s : ℝ) •
          ((ε : ℂ) * Complex.exp ((Real.pi * (2 - 3 * t) : ℝ) * Complex.I)) +
        s • (((-ε + (3 * t - 1) * (2 * ε) : ℝ) : ℂ) + (ε : ℂ) * Complex.I)
      have hre_val : z.re = (1 - s) * (-ε * Real.cos (Real.pi * u)) + s * ((2 * u - 1) * ε) := by
        dsimp [z]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, hcos_eq,
          Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_self, add_zero]
        dsimp [u]
        ring
      have him_val : z.im = (1 - s) * (ε * Real.sin (Real.pi * u)) + s * ε := by
        dsimp [z]
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im, hsin_eq,
          Complex.I_re, Complex.I_im, mul_one, mul_zero]
        ring
      have hrt : 1 < Real.sqrt 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      have hhalf_lt_cos_pi4 : (1 / 2 : ℝ) < Real.cos (Real.pi / 4) := by
        rw [Real.cos_pi_div_four]; linarith
      rcases le_or_gt u (1 / 4) with hu1 | hu1
      · have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi * u) :=
          Real.strictAntiOn_cos.antitoneOn
            ⟨mul_nonneg Real.pi_pos.le hu.1, by nlinarith [Real.pi_pos, hu1]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            (by nlinarith [Real.pi_pos, hu1])
        have hcos_gt : 1 / 2 < Real.cos (Real.pi * u) := hhalf_lt_cos_pi4.trans_le hcos_ge
        rcases eq_or_lt_of_le hs.2 with rfl | hs1
        · have him_eq : z.im = ε := by rw [him_val]; ring
          calc ε / 2 < ε := by linarith
            _ = |z.im| := by rw [him_eq, abs_of_pos hε]
            _ ≤ ‖z‖ := Complex.abs_im_le_norm z
        · have hre_lt : z.re < -(ε / 2) := by
            rw [hre_val]
            have h1s : 0 < 1 - s := sub_pos.mpr hs1
            have hterm1 : (1 - s) * (-ε * Real.cos (Real.pi * u)) < (1 - s) * (-ε / 2) :=
              mul_lt_mul_of_pos_left (by nlinarith) h1s
            have hterm2 : s * ((2 * u - 1) * ε) ≤ s * (-ε / 2) :=
              mul_le_mul_of_nonneg_left (by nlinarith) hs.1
            linarith
          calc ε / 2 < -z.re := by linarith
            _ ≤ |z.re| := neg_le_abs z.re
            _ ≤ ‖z‖ := Complex.abs_re_le_norm z
      · rcases le_or_gt u (3 / 4) with hu2 | hu2
        · have hsin_ge : Real.sin (Real.pi / 4) ≤ Real.sin (Real.pi * u) := by
            rcases le_or_gt u (1 / 2) with hu_half | hu_half
            · exact Real.strictMonoOn_sin.monotoneOn
                ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
                ⟨by nlinarith [Real.pi_pos, hu1], by nlinarith [Real.pi_pos, hu_half]⟩
                (by nlinarith [Real.pi_pos, hu1])
            · rw [← Real.sin_pi_sub (Real.pi * u)]
              exact Real.strictMonoOn_sin.monotoneOn
                ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
                ⟨by nlinarith [Real.pi_pos, hu2], by nlinarith [Real.pi_pos, hu_half]⟩
                (by nlinarith [Real.pi_pos, hu2])
          have hsin_gt : 1 / 2 < Real.sin (Real.pi * u) := by
            rw [Real.sin_pi_div_four] at hsin_ge; linarith
          have him_gt : ε / 2 < z.im := by
            rw [him_val]
            rcases eq_or_lt_of_le hs.2 with rfl | hs1
            · linarith
            · have h1s : 0 < 1 - s := sub_pos.mpr hs1
              have hterm1 : (1 - s) * (ε / 2) < (1 - s) * (ε * Real.sin (Real.pi * u)) :=
                mul_lt_mul_of_pos_left (by nlinarith) h1s
              have hterm2 : s * (ε / 2) ≤ s * ε := mul_le_mul_of_nonneg_left (by linarith) hs.1
              linarith
          calc ε / 2 < z.im := him_gt
            _ ≤ |z.im| := le_abs_self z.im
            _ ≤ ‖z‖ := Complex.abs_im_le_norm z
        · have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi - Real.pi * u) :=
            Real.strictAntiOn_cos.antitoneOn
              ⟨by nlinarith [Real.pi_pos, hu.2], by nlinarith [Real.pi_pos, hu.1]⟩
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              (by nlinarith [Real.pi_pos, hu2])
          rw [Real.cos_pi_sub] at hcos_ge
          have hcos_gt : 1 / 2 < -Real.cos (Real.pi * u) := hhalf_lt_cos_pi4.trans_le hcos_ge
          rcases eq_or_lt_of_le hs.2 with rfl | hs1
          · have him_eq : z.im = ε := by rw [him_val]; ring
            calc ε / 2 < ε := by linarith
              _ = |z.im| := by rw [him_eq, abs_of_pos hε]
              _ ≤ ‖z‖ := Complex.abs_im_le_norm z
          · have hre_gt : ε / 2 < z.re := by
              rw [hre_val]
              have h1s : 0 < 1 - s := sub_pos.mpr hs1
              have hterm1 : (1 - s) * (ε / 2) < (1 - s) * (-ε * Real.cos (Real.pi * u)) :=
                mul_lt_mul_of_pos_left (by nlinarith) h1s
              have hterm2 : s * (ε / 2) ≤ s * ((2 * u - 1) * ε) :=
                mul_le_mul_of_nonneg_left (by nlinarith) hs.1
              linarith
            calc ε / 2 < z.re := hre_gt
              _ ≤ |z.re| := le_abs_self z.re
              _ ≤ ‖z‖ := Complex.abs_re_le_norm z
    · rcases le_or_gt t 1 with h3 | h3
      · rw [indentedRectBoundary_of_two_third_lt_of_le_one h2 h3,
          raisedRectMid_of_two_third_lt_of_le_one h2 h3]
        set z : ℂ := (1 - s : ℝ) • ((ε + (3 * t - 2) * (R - ε) : ℝ) : ℂ) +
          s • (((ε + (3 * t - 2) * (R - ε) : ℝ) : ℂ) + (ε : ℂ) * Complex.I)
        have hre : z.re = ε + (3 * t - 2) * (R - ε) := by
          dsimp [z]; simp; ring
        have hge : ε ≤ z.re := by rw [hre]; nlinarith
        have hnorm : ε ≤ ‖z‖ :=
          le_trans hge (le_trans (le_abs_self z.re) (Complex.abs_re_le_norm z))
        linarith
      · rw [indentedRectBoundary_of_one_lt h3, raisedRectMid_of_one_lt h3]
        set z : ℂ := (1 - s : ℝ) • Complex.rectBoundary (-R) (R + R * Complex.I) t +
          s • Complex.rectBoundary (-R + ε * Complex.I) (R + R * Complex.I) t
        rcases le_or_gt t 2 with h4 | h4
        · have hre : z.re = R := by
            dsimp [z]
            rw [Complex.rectBoundary_of_mem_Icc_one_two ⟨h3.le, h4⟩,
              Complex.rectBoundary_of_mem_Icc_one_two ⟨h3.le, h4⟩]
            simp; ring
          calc ε / 2 < R := by linarith
            _ = z.re := hre.symm
            _ ≤ |z.re| := le_abs_self z.re
            _ ≤ ‖z‖ := Complex.abs_re_le_norm z
        · rcases le_or_gt t 3 with h5 | h5
          · have him : z.im = R := by
              dsimp [z]
              rw [Complex.rectBoundary_of_mem_Icc_two_three ⟨h4.le, h5⟩,
                Complex.rectBoundary_of_mem_Icc_two_three ⟨h4.le, h5⟩]
              simp; ring
            calc ε / 2 < R := by linarith
              _ = z.im := him.symm
              _ ≤ |z.im| := le_abs_self z.im
              _ ≤ ‖z‖ := Complex.abs_im_le_norm z
          · have hre : z.re = -R := by
              dsimp [z]
              rw [Complex.rectBoundary_of_mem_Icc_three_four ⟨h5.le, ht.2⟩,
                Complex.rectBoundary_of_mem_Icc_three_four ⟨h5.le, ht.2⟩]
              simp; ring
            calc ε / 2 < -z.re := by rw [hre]; linarith
              _ ≤ |z.re| := neg_le_abs z.re
              _ ≤ ‖z‖ := Complex.abs_re_le_norm z

/-- The linear homotopy from `indentedRectBoundary R ε` to `raisedRectMid R ε` avoids the open
interior rectangle `Set.Ioo (-R) R ×ℂ Set.Ioo ε R` for `s ∈ [0, 1]` and `t ∈ [0, 4]`. -/
private theorem indentedHomotopy_notMem_openRect {R ε s t : ℝ} (hε : 0 < ε)
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 4) :
    indentedHomotopy R ε s t ∉ Set.Ioo (-R) R ×ℂ Set.Ioo ε R := by
  dsimp only [indentedHomotopy]
  rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo]
  intro ⟨⟨hre₁, hre₂⟩, him₁, him₂⟩
  rcases le_or_gt t 1 with ht1 | ht1
  · have him_ind : (indentedRectBoundary R ε t).im ≤ ε := by
      rcases le_or_gt t (1 / 3) with h1 | h1
      · rw [indentedRectBoundary_of_le_one_third h1]
        simpa using hε.le
      · rcases le_or_gt t (2 / 3) with h2 | h2
        · rw [indentedRectBoundary_of_one_third_lt_of_le_two_third h1 h2, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
          nlinarith [Real.sin_le_one (Real.pi * (2 - 3 * t))]
        · rw [indentedRectBoundary_of_two_third_lt_of_le_one h2 ht1]
          simpa using hε.le
    have him_mid : (raisedRectMid R ε t).im = ε := by
      rcases le_or_gt t (1 / 3) with h1 | h1
      · rw [raisedRectMid_of_le_one_third h1]; simp
      · rcases le_or_gt t (2 / 3) with h2 | h2
        · rw [raisedRectMid_of_one_third_lt_of_le_two_third h1 h2]; simp
        · rw [raisedRectMid_of_two_third_lt_of_le_one h2 ht1]; simp
    have him_le : ((1 - s : ℝ) • indentedRectBoundary R ε t + s • raisedRectMid R ε t).im ≤ ε := by
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, him_mid]
      nlinarith [hs.1, hs.2, him_ind]
    linarith
  · rw [indentedRectBoundary_of_one_lt ht1, raisedRectMid_of_one_lt ht1] at hre₁ hre₂ him₂
    rcases le_or_gt t 2 with h4 | h4
    · rw [Complex.rectBoundary_of_mem_Icc_one_two ⟨ht1.le, h4⟩,
        Complex.rectBoundary_of_mem_Icc_one_two ⟨ht1.le, h4⟩] at hre₂
      simp [Complex.real_smul] at hre₂
      linarith
    · rcases le_or_gt t 3 with h5 | h5
      · rw [Complex.rectBoundary_of_mem_Icc_two_three ⟨h4.le, h5⟩,
          Complex.rectBoundary_of_mem_Icc_two_three ⟨h4.le, h5⟩] at him₂
        simp [Complex.real_smul] at him₂
        linarith
      · rw [Complex.rectBoundary_of_mem_Icc_three_four ⟨h5.le, ht.2⟩,
          Complex.rectBoundary_of_mem_Icc_three_four ⟨h5.le, ht.2⟩] at hre₁
        simp [Complex.real_smul] at hre₁
        linarith

/-- Transfer of winding number between `indentedRectBoundary R ε` and `raisedRectMid R ε`
whenever `indentedHomotopy R ε` avoids `p` on `[0, 1] × [0, 4]`. -/
private theorem windingNumber_indentedRectBoundary_eq_raisedRectMid {R ε : ℝ} {p : ℂ}
    (havoid : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 4,
      indentedHomotopy R ε s t ≠ p) :
    TauCeti.Contour.windingNumber (indentedRectBoundary R ε) 0 4 p =
      TauCeti.Contour.windingNumber (raisedRectMid R ε) 0 4 p := by
  have hpw₁ := isPiecewiseC1On_indentedRectBoundary R ε
  have hpw₂ := isPiecewiseC1On_raisedRectMid R ε
  have hhom := TauCeti.Contour.windingNumber_eq_of_continuousOn_uncurry (H := indentedHomotopy R ε)
    (w := p) isPreconnected_Icc
    (by
      have h1 : ContinuousOn (fun x : ℝ × ℝ => indentedRectBoundary R ε x.2)
          (Set.Icc 0 1 ×ˢ Set.uIcc 0 4) :=
        hpw₁.continuousOn.comp continuousOn_snd fun _ hx => hx.2
      have h2 : ContinuousOn (fun x : ℝ × ℝ => raisedRectMid R ε x.2)
          (Set.Icc 0 1 ×ˢ Set.uIcc 0 4) :=
        hpw₂.continuousOn.comp continuousOn_snd fun _ hx => hx.2
      exact (((continuous_const.sub continuous_fst).continuousOn).smul h1).add
        (continuous_fst.continuousOn.smul h2))
    (fun s _ => (hpw₁.const_smul (1 - s)).add (hpw₂.const_smul s))
    (fun s _ => by
      dsimp only [indentedHomotopy]
      rw [indentedRectBoundary_closed, raisedRectMid_closed])
    (fun s hs t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      exact havoid s hs t ht)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have h0 : indentedHomotopy R ε 0 = indentedRectBoundary R ε :=
    funext fun t => by simp [indentedHomotopy]
  have h1 : indentedHomotopy R ε 1 = raisedRectMid R ε :=
    funext fun t => by simp [indentedHomotopy]
  rwa [h0, h1] at hhom

/-- Inside the excised closed ball `Metric.closedBall 0 (ε / 2)`, `indentedRectBoundary R ε` has
winding number `0`. -/
theorem windingNumber_indentedRectBoundary_eq_zero_of_mem_closedBall {R ε : ℝ}
    (hε : 0 < ε) (hεR : ε < R) {p : ℂ} (hp : p ∈ Metric.closedBall 0 (ε / 2)) :
    TauCeti.Contour.windingNumber (indentedRectBoundary R ε) 0 4 p = 0 := by
  have hp_norm : ‖p‖ ≤ ε / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
  have hp_notMem_rect : p ∉ Complex.Rectangle (-R + ε * Complex.I) (R + R * Complex.I) := by
    rw [Complex.Rectangle, Complex.mem_reProdIm]
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      Complex.add_im, Complex.neg_im, neg_zero, Complex.mul_im, zero_add,
      Set.uIcc_of_le hεR.le]
    intro ⟨_, him⟩
    have h_abs : |p.im| ≤ ε / 2 := (Complex.abs_im_le_norm p).trans hp_norm
    linarith [(abs_le.mp h_abs).2, him.1]
  have hp_notMem_fr : p ∉ frontier (Complex.Rectangle (-R + ε * Complex.I) (R + R * Complex.I)) :=
    fun h => hp_notMem_rect ((Complex.isClosed_rectangle _ _).frontier_subset h)
  rw [windingNumber_indentedRectBoundary_eq_raisedRectMid (fun s hs t ht hEq => by
      have hgt := norm_indentedHomotopy_gt hε hεR hs ht
      rw [hEq] at hgt
      linarith),
    windingNumber_raisedRectMid_eq_rectBoundary hε hεR hp_notMem_fr]
  exact TauCeti.Contour.windingNumber_rectBoundary_eq_zero hp_notMem_rect

/-- For `0 < ε < R`, `indentedRectBoundary R ε` is null-homologous in `indentedDomain R ε`. -/
theorem isNullHomologous_indentedRectBoundary {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R) :
    TauCeti.Contour.IsNullHomologous (indentedRectBoundary R ε) 0 4 (indentedDomain R ε) := by
  rw [TauCeti.Contour.isNullHomologous_iff]
  intro p hp
  by_cases hball : p ∈ Metric.closedBall 0 (ε / 2)
  · exact windingNumber_indentedRectBoundary_eq_zero_of_mem_closedBall hε hεR hball
  · have hp_notRect : p ∉ Complex.Rectangle (-R) (R + R * Complex.I) := by
      intro hrect
      have hR : 0 < R := hε.trans hεR
      rw [Complex.Rectangle, Complex.mem_reProdIm] at hrect
      simp only [Complex.neg_re, Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.neg_im,
        neg_zero, Complex.add_im, Complex.mul_im, zero_add] at hrect
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le hR.le, Set.mem_Icc, Set.mem_Icc] at hrect
      apply hp
      refine ⟨?_, hball⟩
      rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo]
      exact ⟨⟨by linarith [hrect.1.1], by linarith [hrect.1.2]⟩,
        ⟨by linarith [hrect.2.1], by linarith [hrect.2.2]⟩⟩
    exact windingNumber_indentedRectBoundary_eq_zero_of_notMem_rectangle hε hεR hp_notRect

/-- For `0 < ε < R`, `indentedRectBoundary R ε` has winding number `1` about every point in the open
interior rectangle `Set.Ioo (-R) R ×ℂ Set.Ioo ε R`. -/
theorem windingNumber_indentedRectBoundary_eq_one {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R)
    {p : ℂ} (hp : p ∈ Set.Ioo (-R) R ×ℂ Set.Ioo ε R) :
    TauCeti.Contour.windingNumber (indentedRectBoundary R ε) 0 4 p = 1 := by
  have hp' : p ∈ Set.Ioo (-R + ε * Complex.I).re (R + R * Complex.I).re ×ℂ
      Set.Ioo (-R + ε * Complex.I).im (R + R * Complex.I).im := by
    simpa using hp
  have hp_notMem_fr :
      p ∉ frontier (Complex.Rectangle (-R + ε * Complex.I) (R + R * Complex.I)) := by
    have hre_le : (-R + ε * Complex.I).re ≤ (R + R * Complex.I).re := by
      simp
      linarith [hε.trans hεR]
    rw [← Complex.interior_rectangle hre_le (by simpa using hεR.le)] at hp'
    exact Set.disjoint_left.1 disjoint_interior_frontier hp'
  rw [windingNumber_indentedRectBoundary_eq_raisedRectMid (fun s hs t ht hEq =>
      indentedHomotopy_notMem_openRect hε hs ht (hEq.symm ▸ hp)),
    windingNumber_raisedRectMid_eq_rectBoundary hε hεR hp_notMem_fr]
  exact TauCeti.Contour.windingNumber_rectBoundary_eq_one hp'

/-! ### Residue theorem, integral splitting, and asymptotic bounds -/

/-- **Residue theorem on the indented rectangular contour.** For `0 < ε < R`, a finite pole set
`S ⊆ Set.Ioo (-R) R ×ℂ Set.Ioo ε R`, and `f` holomorphic on `indentedDomain R ε \ S` and
meromorphic at each `s ∈ S`, the contour integral around `indentedRectBoundary R ε` equals
`2 * π * I * ∑ s ∈ S, residue f s`. -/
theorem classicalResidueTheorem_indentedRectBoundary {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R)
    {f : ℂ → ℂ} {S : Finset ℂ} (hS : (S : Set ℂ) ⊆ Set.Ioo (-R) R ×ℂ Set.Ioo ε R)
    (hf : DifferentiableOn ℂ f (indentedDomain R ε \ (S : Set ℂ)))
    (hmero : ∀ s ∈ S, MeromorphicAt f s) :
    ∫ t in (0 : ℝ)..4, deriv (indentedRectBoundary R ε) t • f (indentedRectBoundary R ε t) =
      2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, TauCeti.Contour.residue f s := by
  have hmain := TauCeti.Contour.classicalResidueTheorem_nullHomologous
    (isOpen_indentedDomain R ε) hf (fun s hs _ => hmero s hs)
    (isPiecewiseC1On_indentedRectBoundary R ε)
    (fun t ht => indentedRectBoundary_mem_indentedDomain hε hεR
      (by rwa [Set.uIcc_of_le (by norm_num)] at ht))
    (indentedRectBoundary_closed R ε)
    (fun t ht hmem => indentedRectBoundary_notMem_openRect hε
      (by rwa [Set.uIcc_of_le (by norm_num)] at ht) (hS hmem))
    (isNullHomologous_indentedRectBoundary hε hεR)
  rw [hmain]
  congr 1
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [windingNumber_indentedRectBoundary_eq_one hε hεR (hS hs), one_mul]

/-- Congruence of `∫ deriv γ • f (γ ·)` on `[a, b]` (`a ≤ b`) when `γ` and `δ` agree on `(a, b)`. -/
private theorem integral_deriv_smul_congr_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {γ δ : ℝ → ℂ} {f : ℂ → E} {a b : ℝ} (hab : a ≤ b) (h_eq : Set.EqOn γ δ (Set.Ioo a b)) :
    (∫ t in a..b, deriv γ t • f (γ t)) = ∫ t in a..b, deriv δ t • f (δ t) := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [MeasureTheory.compl_mem_ae_iff.2 (MeasureTheory.measure_singleton b)] with t ht hI
  rw [Set.uIoc_of_le hab] at hI
  have hIoo : t ∈ Set.Ioo a b := ⟨hI.1, lt_of_le_of_ne hI.2 ht⟩
  have hnhds : γ =ᶠ[𝓝 t] δ := Filter.eventuallyEq_iff_exists_mem.2
    ⟨Set.Ioo a b, isOpen_Ioo.mem_nhds hIoo, h_eq⟩
  rw [h_eq hIoo, hnhds.deriv_eq]

/-- Splitting of the contour integral along `indentedRectBoundary R ε` over `[0, 4]` into the six
explicit segment and semicircular-arc integrals. -/
theorem integral_indentedRectBoundary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {R ε : ℝ} {f : ℂ → E}
    (hf : ContinuousOn f (indentedRectBoundary R ε '' Set.Icc 0 4)) :
    ∫ t in (0 : ℝ)..4, deriv (indentedRectBoundary R ε) t • f (indentedRectBoundary R ε t) =
      (∫ x in (-R)..(-ε), f (x : ℂ)) +
        (∫ θ in Real.pi..0,
          ((ε : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) •
            f ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) +
        (∫ x in ε..R, f (x : ℂ)) +
        Complex.I • (∫ y in (0 : ℝ)..R, f ((R : ℂ) + (y : ℂ) * Complex.I)) -
        (∫ x in (-R)..R, f ((x : ℂ) + (R : ℂ) * Complex.I)) -
        Complex.I • (∫ y in (0 : ℝ)..R, f (-(R : ℂ) + (y : ℂ) * Complex.I)) := by
  let γ := indentedRectBoundary R ε
  have hγ_pc1 := isPiecewiseC1On_indentedRectBoundary R ε
  have hfγ : ContinuousOn (fun t => f (γ t)) (Set.uIcc 0 4) :=
    hf.comp hγ_pc1.continuousOn (by
      rw [Set.uIcc_of_le (by norm_num)]
      exact Set.mapsTo_image γ _)
  have hint : IntervalIntegrable (fun t => deriv γ t • f (γ t)) volume 0 4 :=
    hγ_pc1.intervalIntegrable_deriv.smul_continuousOn hfγ
  have hsub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 4 →
      IntervalIntegrable (fun t => deriv γ t • f (γ t)) volume a b := by
    intro a b ha hab hb
    refine hint.mono_set ?_
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num)]
    exact Set.Icc_subset_Icc ha hb
  have hsplit : (∫ t in (0 : ℝ)..4, deriv γ t • f (γ t)) =
      (∫ t in (0 : ℝ)..(1 / 3), deriv γ t • f (γ t)) +
        (∫ t in (1 / 3 : ℝ)..(2 / 3), deriv γ t • f (γ t)) +
        (∫ t in (2 / 3 : ℝ)..1, deriv γ t • f (γ t)) +
        (∫ t in (1 : ℝ)..2, deriv γ t • f (γ t)) +
        (∫ t in (2 : ℝ)..3, deriv γ t • f (γ t)) +
        (∫ t in (3 : ℝ)..4, deriv γ t • f (γ t)) := by
    have s1 := intervalIntegral.integral_add_adjacent_intervals
      (hsub (a := 0) (b := 1 / 3) le_rfl (by norm_num) (by norm_num))
      (hsub (a := 1 / 3) (b := 4) (by norm_num) (by norm_num) le_rfl)
    have s2 := intervalIntegral.integral_add_adjacent_intervals
      (hsub (a := 1 / 3) (b := 2 / 3) (by norm_num) (by norm_num) (by norm_num))
      (hsub (a := 2 / 3) (b := 4) (by norm_num) (by norm_num) le_rfl)
    have s3 := intervalIntegral.integral_add_adjacent_intervals
      (hsub (a := 2 / 3) (b := 1) (by norm_num) (by norm_num) (by norm_num))
      (hsub (a := 1) (b := 4) (by norm_num) (by norm_num) le_rfl)
    have s4 := intervalIntegral.integral_add_adjacent_intervals
      (hsub (a := 1) (b := 2) (by norm_num) (by norm_num) (by norm_num))
      (hsub (a := 2) (b := 4) (by norm_num) (by norm_num) le_rfl)
    have s5 := intervalIntegral.integral_add_adjacent_intervals
      (hsub (a := 2) (b := 3) (by norm_num) (by norm_num) (by norm_num))
      (hsub (a := 3) (b := 4) (by norm_num) (by norm_num) le_rfl)
    rw [← s1, ← s2, ← s3, ← s4, ← s5]
    abel
  -- Piece 1: `[0, 1/3]`
  have hp1 : (∫ t in (0 : ℝ)..(1 / 3), deriv γ t • f (γ t)) =
      ∫ x in (-R)..(-ε), f (x : ℂ) := by
    let δ : ℝ → ℂ := fun t => ((-R + (3 * t) * (R - ε) : ℝ) : ℂ)
    have hδ_deriv : ∀ t : ℝ, HasDerivAt δ ((3 * (R - ε) : ℝ) : ℂ) t := by
      intro t
      have hd : HasDerivAt (fun s : ℝ => -R + 3 * (R - ε) * s) (3 * (R - ε)) t := by
        simpa using ((hasDerivAt_id t).const_mul (3 * (R - ε))).const_add (-R)
      simpa only [δ, show ∀ s : ℝ, -R + 3 * (R - ε) * s = -R + 3 * s * (R - ε) from
        fun s => by ring] using hd.ofReal_comp
    rw [integral_deriv_smul_congr_Ioo (δ := δ) (by norm_num) (fun t ht =>
      indentedRectBoundary_of_le_one_third ht.2.le)]
    simp_rw [fun t => (hδ_deriv t).deriv, Complex.coe_smul]
    rw [intervalIntegral.integral_smul]
    have hcov := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := (1 / 3 : ℝ))
      (fun x : ℝ => f (x : ℂ)) (3 * (R - ε)) (-R)
    rw [mul_zero, add_zero, show -R + 3 * (R - ε) * (1 / 3 : ℝ) = -ε by ring] at hcov
    rw [← hcov]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp [δ]
    ring_nf
  -- Piece 2: `[1/3, 2/3]`
  have hp2 : (∫ t in (1 / 3 : ℝ)..(2 / 3), deriv γ t • f (γ t)) =
      ∫ θ in Real.pi..0,
        ((ε : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) •
          f ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    let g : ℝ → ℂ := fun θ => (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let φ : ℝ → ℝ := fun t => Real.pi * (2 - 3 * t)
    have hg_deriv : ∀ θ : ℝ,
        HasDerivAt g ((ε : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) θ := by
      intro θ
      have hd1 : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) Complex.I θ := by
        simpa using ((hasDerivAt_id θ).ofReal_comp).mul_const Complex.I
      have hd2 := ((Complex.hasDerivAt_exp ((θ : ℂ) * Complex.I)).comp θ hd1).const_mul (ε : ℂ)
      exact hd2.congr_deriv (by ring)
    have hφ_deriv : ∀ t ∈ Set.uIcc (1 / 3 : ℝ) (2 / 3), HasDerivAt φ (-3 * Real.pi) t := by
      intro t _
      have hfun : φ = fun s => 2 * Real.pi + (-3 * Real.pi) * s := by
        funext s; dsimp [φ]; ring
      rw [hfun]
      simpa using ((hasDerivAt_id t).const_mul (-3 * Real.pi)).const_add (2 * Real.pi)
    have himg : g '' (φ '' Set.uIcc (1 / 3 : ℝ) (2 / 3)) ⊆ γ '' Set.Icc 0 4 := by
      rintro _ ⟨θ, ⟨t, ht, rfl⟩, rfl⟩
      rw [Set.uIcc_of_le (by norm_num)] at ht
      refine ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      dsimp only [γ]
      exact indentedRectBoundary_of_mem_Icc_one_third_two_third ht
    have hderiv_g : deriv g = fun θ : ℝ =>
        (ε : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I) :=
      funext fun θ => (hg_deriv θ).deriv
    have hreparam := TauCeti.Contour.integral_deriv_smul_comp_reparam (γ := g) (f := f)
      (a := (1 / 3 : ℝ)) (b := (2 / 3 : ℝ)) hφ_deriv continuousOn_const
      (fun θ _ => (hg_deriv θ).differentiableAt)
      (by
        rw [hderiv_g]
        have hc : Continuous fun θ : ℝ =>
            (ε : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I) := by fun_prop
        exact hc.continuousOn)
      (hf.mono himg)
    rw [show φ (1 / 3) = Real.pi from by dsimp [φ]; ring,
      show φ (2 / 3) = 0 from by dsimp [φ]; ring] at hreparam
    rw [integral_deriv_smul_congr_Ioo (δ := g ∘ φ) (by norm_num) (fun t ht => by
      dsimp only [γ, Function.comp_apply, g, φ]
      exact indentedRectBoundary_of_one_third_lt_of_le_two_third ht.1 ht.2.le)]
    rw [hreparam]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [(hg_deriv θ).deriv]
  -- Piece 3: `[2/3, 1]`
  have hp3 : (∫ t in (2 / 3 : ℝ)..1, deriv γ t • f (γ t)) = ∫ x in ε..R, f (x : ℂ) := by
    let δ : ℝ → ℂ := fun t => ((ε + (3 * t - 2) * (R - ε) : ℝ) : ℂ)
    have hδ_deriv : ∀ t : ℝ, HasDerivAt δ ((3 * (R - ε) : ℝ) : ℂ) t := by
      intro t
      have hd : HasDerivAt (fun s : ℝ => (3 * ε - 2 * R) + 3 * (R - ε) * s) (3 * (R - ε)) t := by
        simpa using ((hasDerivAt_id t).const_mul (3 * (R - ε))).const_add (3 * ε - 2 * R)
      simpa only [δ, show ∀ s : ℝ, (3 * ε - 2 * R) + 3 * (R - ε) * s =
        ε + (3 * s - 2) * (R - ε) from fun s => by ring] using hd.ofReal_comp
    rw [integral_deriv_smul_congr_Ioo (δ := δ) (by norm_num) (fun t ht =>
      indentedRectBoundary_of_two_third_lt_of_le_one ht.1 ht.2.le)]
    simp_rw [fun t => (hδ_deriv t).deriv, Complex.coe_smul]
    rw [intervalIntegral.integral_smul]
    have hcov := intervalIntegral.smul_integral_comp_add_mul (a := (2 / 3 : ℝ)) (b := 1)
      (fun x : ℝ => f (x : ℂ)) (3 * (R - ε)) (3 * ε - 2 * R)
    rw [show (3 * ε - 2 * R) + 3 * (R - ε) * (2 / 3 : ℝ) = ε by ring,
      show (3 * ε - 2 * R) + 3 * (R - ε) * 1 = R by ring] at hcov
    rw [← hcov]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp [δ]
    ring_nf
  -- Piece 4: `[1, 2]`
  have hp4 : (∫ t in (1 : ℝ)..2, deriv γ t • f (γ t)) =
      Complex.I • (∫ y in (0 : ℝ)..R, f ((R : ℂ) + (y : ℂ) * Complex.I)) := by
    let δ : ℝ → ℂ := fun t => (R : ℂ) + ((t - 1) * R : ℝ) * Complex.I
    have h_eq : Set.EqOn γ δ (Set.Ioo 1 2) := by
      intro t ht
      dsimp only [γ]
      rw [indentedRectBoundary_of_one_lt ht.1,
        Complex.rectBoundary_of_mem_Icc_one_two (Set.Ioo_subset_Icc_self ht)]
      dsimp [δ]
      simp
    have hδ_deriv : ∀ t : ℝ, HasDerivAt δ ((R : ℂ) * Complex.I) t := by
      intro t
      have hd : HasDerivAt (fun s : ℝ => -R + R * s) R t := by
        simpa using ((hasDerivAt_id t).const_mul R).const_add (-R)
      have hd' : HasDerivAt (fun s : ℝ => (((s - 1) * R : ℝ) : ℂ)) (R : ℂ) t := by
        simpa only [show ∀ s : ℝ, -R + R * s = (s - 1) * R from fun s => by ring]
          using hd.ofReal_comp
      simpa only [δ] using (hd'.mul_const Complex.I).const_add (R : ℂ)
    rw [integral_deriv_smul_congr_Ioo (δ := δ) (by norm_num) h_eq]
    simp_rw [fun t => (hδ_deriv t).deriv, mul_comm (R : ℂ) Complex.I, mul_smul, Complex.coe_smul]
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_smul]
    congr 1
    have hcov := intervalIntegral.smul_integral_comp_add_mul (a := (1 : ℝ)) (b := 2)
      (fun y : ℝ => f ((R : ℂ) + (y : ℂ) * Complex.I)) R (-R)
    rw [show -R + R * 1 = 0 by ring, show -R + R * 2 = R by ring] at hcov
    rw [← hcov]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp [δ]
    congr 2
    push_cast
    ring
  -- Piece 5: `[2, 3]`
  have hp5 : (∫ t in (2 : ℝ)..3, deriv γ t • f (γ t)) =
      -(∫ x in (-R)..R, f ((x : ℂ) + (R : ℂ) * Complex.I)) := by
    let δ : ℝ → ℂ := fun t => ((R + (t - 2) * (-R - R) : ℝ) : ℂ) + (R : ℂ) * Complex.I
    have h_eq : Set.EqOn γ δ (Set.Ioo 2 3) := by
      intro t ht
      dsimp only [γ]
      rw [indentedRectBoundary_of_one_lt (lt_trans one_lt_two ht.1),
        Complex.rectBoundary_of_mem_Icc_two_three (Set.Ioo_subset_Icc_self ht)]
      dsimp [δ]
      simp
    have hδ_deriv : ∀ t : ℝ, HasDerivAt δ ((-2 * R : ℝ) : ℂ) t := by
      intro t
      have hd : HasDerivAt (fun s : ℝ => 5 * R + (-2 * R) * s) (-2 * R) t := by
        simpa using ((hasDerivAt_id t).const_mul (-2 * R)).const_add (5 * R)
      have hd' : HasDerivAt (fun s : ℝ => ((R + (s - 2) * (-R - R) : ℝ) : ℂ))
          ((-2 * R : ℝ) : ℂ) t := by
        simpa only [show ∀ s : ℝ, 5 * R + (-2 * R) * s = R + (s - 2) * (-R - R) from
          fun s => by ring] using hd.ofReal_comp
      simpa only [δ] using hd'.add_const ((R : ℂ) * Complex.I)
    rw [integral_deriv_smul_congr_Ioo (δ := δ) (by norm_num) h_eq]
    simp_rw [fun t => (hδ_deriv t).deriv, Complex.coe_smul]
    rw [intervalIntegral.integral_smul]
    have hcov := intervalIntegral.smul_integral_comp_add_mul (a := (2 : ℝ)) (b := 3)
      (fun x : ℝ => f ((x : ℂ) + (R : ℂ) * Complex.I)) (-2 * R) (5 * R)
    rw [show 5 * R + (-2 * R) * 2 = R by ring, show 5 * R + (-2 * R) * 3 = -R by ring,
      intervalIntegral.integral_symm (-R) R] at hcov
    rw [← hcov]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp [δ]
    congr 2
    push_cast
    ring
  -- Piece 6: `[3, 4]`
  have hp6 : (∫ t in (3 : ℝ)..4, deriv γ t • f (γ t)) =
      -(Complex.I • (∫ y in (0 : ℝ)..R, f (-(R : ℂ) + (y : ℂ) * Complex.I))) := by
    let δ : ℝ → ℂ := fun t => -(R : ℂ) + ((R + (t - 3) * (0 - R) : ℝ) : ℂ) * Complex.I
    have h_eq : Set.EqOn γ δ (Set.Ioo 3 4) := by
      intro t ht
      dsimp only [γ]
      rw [indentedRectBoundary_of_one_lt (lt_trans (by norm_num) ht.1),
        Complex.rectBoundary_of_mem_Icc_three_four (Set.Ioo_subset_Icc_self ht)]
      dsimp [δ]
      simp
    have hδ_deriv : ∀ t : ℝ, HasDerivAt δ (((-R : ℝ) : ℂ) * Complex.I) t := by
      intro t
      have hd : HasDerivAt (fun s : ℝ => 4 * R + (-R) * s) (-R) t := by
        simpa using ((hasDerivAt_id t).const_mul (-R)).const_add (4 * R)
      have hd' : HasDerivAt (fun s : ℝ => ((R + (s - 3) * (0 - R) : ℝ) : ℂ))
          ((-R : ℝ) : ℂ) t := by
        simpa only [show ∀ s : ℝ, 4 * R + (-R) * s = R + (s - 3) * (0 - R) from
          fun s => by ring] using hd.ofReal_comp
      simpa only [δ] using (hd'.mul_const Complex.I).const_add (-(R : ℂ))
    rw [integral_deriv_smul_congr_Ioo (δ := δ) (by norm_num) h_eq]
    simp_rw [fun t => (hδ_deriv t).deriv, mul_comm ((-R : ℝ) : ℂ) Complex.I, mul_smul,
      Complex.coe_smul]
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_smul]
    have hcov := intervalIntegral.smul_integral_comp_add_mul (a := (3 : ℝ)) (b := 4)
      (fun y : ℝ => f (-(R : ℂ) + (y : ℂ) * Complex.I)) (-R) (4 * R)
    rw [show 4 * R + (-R) * 3 = R by ring, show 4 * R + (-R) * 4 = 0 by ring,
      intervalIntegral.integral_symm 0 R] at hcov
    rw [← smul_neg, ← hcov]
    congr 2
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp [δ]
    congr 2
    push_cast
    ring
  rw [hsplit, hp1, hp2, hp3, hp4, hp5, hp6]
  abel

/-- Norm bound on the small upper semicircle integral over `[π, 0]` for `0 < ε ≤ ε₀`. -/
theorem norm_semicircle_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {C ε₀ ε : ℝ} (hε : 0 < ε) (hε₀ : ε ≤ ε₀)
    (hf : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ ε₀ → ‖f z‖ ≤ C) :
    ‖∫ θ in Real.pi..0,
        ((ε : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) •
          f ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ Real.pi * C * ε := by
  rw [intervalIntegral.integral_symm 0 Real.pi, norm_neg]
  have hbound : ∀ᵐ θ ∂volume, θ ∈ Set.Ioc 0 Real.pi →
      ‖((ε : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) •
          f ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ C * ε := by
    refine Filter.Eventually.of_forall fun θ _ => ?_
    have hnorm_pt : ‖(ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = ε := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hnorm_deriv : ‖(ε : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)‖ = ε := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε,
        Complex.norm_I, mul_one, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [norm_smul, hnorm_deriv, mul_comm]
    exact mul_le_mul_of_nonneg_right (hf _ (by rwa [hnorm_pt]) (by rwa [hnorm_pt])) hε.le
  have hle := intervalIntegral.norm_integral_le_of_norm_le Real.pi_pos.le hbound
    (intervalIntegrable_const)
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hle

/-- The small upper semicircle integral tends to `0` as `ε → 0⁺` whenever `f` is bounded on a
punctured neighborhood of `0`. -/
theorem tendsto_semicircle_integral_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {C ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hf : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ ε₀ → ‖f z‖ ≤ C) :
    Filter.Tendsto (fun ε : ℝ =>
        ∫ θ in Real.pi..0,
          ((ε : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) •
            f ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hb : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ‖∫ θ in Real.pi..0,
          ((ε : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) •
            f ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ Real.pi * C * ε := by
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    exact norm_semicircle_integral_le hε.1 hε.2.le hf
  have hlim : Filter.Tendsto (fun ε : ℝ => Real.pi * C * ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [id_eq, mul_zero] using
      (continuousWithinAt_id : ContinuousWithinAt (fun ε : ℝ => ε) (Set.Ioi 0) 0).tendsto.const_mul
        (Real.pi * C)
  exact squeeze_zero_norm' hb hlim

/-- Norm bound for the three outer edges (right, top, left) of `z ↦ G z / z`. -/
theorem outerEdgesIntegral_norm_le {G : ℂ → ℂ} {R C₁ C₂ : ℝ} (hR : 0 < R)
    (hright : ∀ y ∈ Set.Icc (0 : ℝ) R, ‖G ((R : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C₁)
    (hleft : ∀ y ∈ Set.Icc (0 : ℝ) R, ‖G (-(R : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C₁)
    (htop : ∀ x ∈ Set.Icc (-R) R, ‖G ((x : ℂ) + (R : ℂ) * Complex.I)‖ ≤ C₂ * Real.exp (-|x|)) :
    ‖Complex.I • (∫ y in (0 : ℝ)..R,
          G ((R : ℂ) + (y : ℂ) * Complex.I) / ((R : ℂ) + (y : ℂ) * Complex.I)) -
        (∫ x in (-R)..R,
          G ((x : ℂ) + (R : ℂ) * Complex.I) / ((x : ℂ) + (R : ℂ) * Complex.I)) -
        Complex.I • (∫ y in (0 : ℝ)..R,
          G (-(R : ℂ) + (y : ℂ) * Complex.I) / (-(R : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      2 * C₁ + 2 * C₂ / R := by
  have hC₂ : 0 ≤ C₂ := by
    have h0 := htop 0 ⟨by linarith, hR.le⟩
    simp only [abs_zero, neg_zero, Real.exp_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  have h_right_norm :
      ‖∫ y in (0 : ℝ)..R, G ((R : ℂ) + (y : ℂ) * Complex.I) / ((R : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        C₁ := by
    have hb : ∀ᵐ y ∂volume, y ∈ Set.Ioc (0 : ℝ) R →
        ‖G ((R : ℂ) + (y : ℂ) * Complex.I) / ((R : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C₁ / R := by
      refine Filter.Eventually.of_forall fun y hy => ?_
      have hre : ((R : ℂ) + (y : ℂ) * Complex.I).re = R := by simp
      have hden : R ≤ ‖(R : ℂ) + (y : ℂ) * Complex.I‖ := by
        calc R = ((R : ℂ) + (y : ℂ) * Complex.I).re := hre.symm
          _ ≤ |((R : ℂ) + (y : ℂ) * Complex.I).re| := le_abs_self _
          _ ≤ ‖(R : ℂ) + (y : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
      have hC₁ : 0 ≤ C₁ := (norm_nonneg _).trans (hright y ⟨hy.1.le, hy.2⟩)
      rw [norm_div]
      exact div_le_div₀ hC₁ (hright y ⟨hy.1.le, hy.2⟩) hR hden
    have hle := intervalIntegral.norm_integral_le_of_norm_le hR.le hb intervalIntegrable_const
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    exact hle.trans_eq (by field_simp [hR.ne'])
  have h_left_norm :
      ‖∫ y in (0 : ℝ)..R, G (-(R : ℂ) + (y : ℂ) * Complex.I) / (-(R : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        C₁ := by
    have hb : ∀ᵐ y ∂volume, y ∈ Set.Ioc (0 : ℝ) R →
        ‖G (-(R : ℂ) + (y : ℂ) * Complex.I) / (-(R : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C₁ / R := by
      refine Filter.Eventually.of_forall fun y hy => ?_
      have hre : (-(R : ℂ) + (y : ℂ) * Complex.I).re = -R := by simp
      have hden : R ≤ ‖-(R : ℂ) + (y : ℂ) * Complex.I‖ := by
        calc R = -(-(R : ℂ) + (y : ℂ) * Complex.I).re := by rw [hre, neg_neg]
          _ ≤ |(-(R : ℂ) + (y : ℂ) * Complex.I).re| := neg_le_abs _
          _ ≤ ‖-(R : ℂ) + (y : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
      have hC₁ : 0 ≤ C₁ := (norm_nonneg _).trans (hleft y ⟨hy.1.le, hy.2⟩)
      rw [norm_div]
      exact div_le_div₀ hC₁ (hleft y ⟨hy.1.le, hy.2⟩) hR hden
    have hle := intervalIntegral.norm_integral_le_of_norm_le hR.le hb intervalIntegrable_const
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    exact hle.trans_eq (by field_simp [hR.ne'])
  have h_exp_int : (∫ x in (-R)..R, Real.exp (-|x|)) ≤ 2 := by
    have hint_neg : IntervalIntegrable (fun x : ℝ => Real.exp (-|x|)) volume (-R) 0 :=
      (Continuous.intervalIntegrable (by fun_prop) (-R) 0)
    have hint_pos : IntervalIntegrable (fun x : ℝ => Real.exp (-|x|)) volume 0 R :=
      (Continuous.intervalIntegrable (by fun_prop) 0 R)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos]
    have h1 : ∫ x in (-R)..0, Real.exp (-|x|) = 1 - Real.exp (-R) := by
      have hcongr : ∫ x in (-R)..0, Real.exp (-|x|) = ∫ x in (-R)..0, Real.exp x := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le (by linarith)] at hx
        rw [abs_of_nonpos hx.2, neg_neg]
      rw [hcongr, integral_exp, Real.exp_zero]
    have h2 : ∫ x in (0 : ℝ)..R, Real.exp (-|x|) = 1 - Real.exp (-R) := by
      have hcongr : ∫ x in (0 : ℝ)..R, Real.exp (-|x|) = ∫ x in (0 : ℝ)..R, Real.exp (-x) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le hR.le] at hx
        rw [abs_of_nonneg hx.1]
      rw [hcongr, intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R) Real.exp,
        neg_zero, integral_exp, Real.exp_zero]
    rw [h1, h2]
    linarith [Real.exp_pos (-R)]
  have h_top_norm :
      ‖∫ x in (-R)..R, G ((x : ℂ) + (R : ℂ) * Complex.I) / ((x : ℂ) + (R : ℂ) * Complex.I)‖ ≤
        2 * C₂ / R := by
    have hb : ∀ᵐ x ∂volume, x ∈ Set.Ioc (-R) R →
        ‖G ((x : ℂ) + (R : ℂ) * Complex.I) / ((x : ℂ) + (R : ℂ) * Complex.I)‖ ≤
          (C₂ / R) * Real.exp (-|x|) := by
      refine Filter.Eventually.of_forall fun x hx => ?_
      have him : ((x : ℂ) + (R : ℂ) * Complex.I).im = R := by simp
      have hden : R ≤ ‖(x : ℂ) + (R : ℂ) * Complex.I‖ := by
        calc R = ((x : ℂ) + (R : ℂ) * Complex.I).im := him.symm
          _ ≤ |((x : ℂ) + (R : ℂ) * Complex.I).im| := le_abs_self _
          _ ≤ ‖(x : ℂ) + (R : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
      rw [norm_div, div_mul_eq_mul_div]
      exact div_le_div₀ (mul_nonneg hC₂ (Real.exp_pos _).le)
        (htop x ⟨hx.1.le, hx.2⟩) hR hden
    have hint_dom : IntervalIntegrable (fun x : ℝ => (C₂ / R) * Real.exp (-|x|)) volume (-R) R :=
      Continuous.intervalIntegrable (by fun_prop) (-R) R
    have hle := intervalIntegral.norm_integral_le_of_norm_le (by linarith) hb hint_dom
    rw [intervalIntegral.integral_const_mul] at hle
    calc ‖∫ x in (-R)..R, G ((x : ℂ) + (R : ℂ) * Complex.I) / ((x : ℂ) + (R : ℂ) * Complex.I)‖
        ≤ (C₂ / R) * ∫ x in (-R)..R, Real.exp (-|x|) := hle
      _ ≤ (C₂ / R) * 2 := mul_le_mul_of_nonneg_left h_exp_int (div_nonneg hC₂ hR.le)
      _ = 2 * C₂ / R := by ring
  let iR : ℂ := Complex.I • ∫ y in (0 : ℝ)..R,
    G ((R : ℂ) + (y : ℂ) * Complex.I) / ((R : ℂ) + (y : ℂ) * Complex.I)
  let iT : ℂ := ∫ x in (-R)..R,
    G ((x : ℂ) + (R : ℂ) * Complex.I) / ((x : ℂ) + (R : ℂ) * Complex.I)
  let iL : ℂ := Complex.I • ∫ y in (0 : ℝ)..R,
    G (-(R : ℂ) + (y : ℂ) * Complex.I) / (-(R : ℂ) + (y : ℂ) * Complex.I)
  have h1 : ‖iR - iT - iL‖ ≤ ‖iR - iT‖ + ‖iL‖ := norm_sub_le (iR - iT) iL
  have h2 : ‖iR - iT‖ ≤ ‖iR‖ + ‖iT‖ := norm_sub_le iR iT
  have hR_norm : ‖iR‖ ≤ C₁ := by simpa [iR, norm_smul] using h_right_norm
  have hL_norm : ‖iL‖ ≤ C₁ := by simpa [iL, norm_smul] using h_left_norm
  change ‖iR - iT - iL‖ ≤ 2 * C₁ + 2 * C₂ / R
  linarith [h1, h2, hR_norm, hL_norm, h_top_norm]

end Papers.arxiv_2308_12521

end
