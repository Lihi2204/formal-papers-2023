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

public import Papers.arxiv_2305_09469.TrigExamplesSpectral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Complex Square Root Helpers and Example 19 (`arctanh`/`arccoth`) in `Cl(3, 0)`

Formalizes the principal complex square root `cSqrt`, quadrant/argument sector lemmas used in
Examples 19–20, and the worked `mvArctanh`/`mvArccoth` evaluation and `e₃` sign check of Example 19
(`logarithm3D.tex:1603-1618`) in `arXiv:2305.09469`.

## Main declarations

* `cSqrt`, `cSqrt_def`, `cSqrt_sq`: principal complex square root.
* `example19_arctanh_arccoth`: `mvArctanh` and `mvArccoth` on `ex19A` and `e₃` sign check.

## Source correspondence

Corresponds to Section 7 Example 19 (`logarithm3D.tex:1603-1618`) of A. Acus and A. Dargys,
`arXiv:2305.09469`.
-/

public section

namespace Papers.arxiv_2305_09469

open CliffordAlgebra TauCeti

attribute [local instance] TauCeti.normedAlgebraRatOfReal instCompleteSpaceRealClifford

/-! ### Complex Square Root and Sector Helpers for Examples 19 and 20 -/

section Example19And20Helpers

/-- Principal complex square root `√z = √‖z‖ exp((arg z / 2) i)` satisfying `cSqrt z ^ 2 = z`. -/
noncomputable def cSqrt (z : ℂ) : ℂ :=
  ((Real.sqrt ‖z‖ : ℝ) : ℂ) * Complex.exp ((Complex.arg z / 2 : ℝ) * Complex.I)

theorem cSqrt_def (z : ℂ) :
    cSqrt z = ((Real.sqrt ‖z‖ : ℝ) : ℂ) * Complex.exp ((Complex.arg z / 2 : ℝ) * Complex.I) :=
  (rfl)

theorem cSqrt_sq (z : ℂ) : cSqrt z ^ 2 = z := by
  rw [cSqrt_def, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg z),
    ← Complex.exp_nat_mul]
  convert Complex.norm_mul_exp_arg_mul_I z using 2
  push_cast; ring

/-- Tight rational enclosure `8.54 < √73 < 8.55`. -/
theorem sqrt73_bounds : (8.54 : ℝ) < Real.sqrt 73 ∧ Real.sqrt 73 < 8.55 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

/-- Exponential of principal complex logarithm `log ‖w‖ + (arg w) i` equals `w`. -/
theorem cExp_log_eq {w : ℂ} (hw : w ≠ 0) :
    Complex.exp ((Real.log ‖w‖ : ℂ) + (Complex.arg w : ℂ) * Complex.I) = w := by
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hw),
    Complex.norm_mul_exp_arg_mul_I]

/-- Argument of a strictly first-quadrant complex number lies in `(0, π / 2)`. -/
theorem arg_mem_Ioo_pos_pos {w : ℂ} (hre : 0 < w.re) (him : 0 < w.im) :
    w.arg ∈ Set.Ioo 0 (Real.pi / 2) := by
  have h1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))
  have h0 : 0 ≤ w.arg := not_lt.mp fun h ↦ (Complex.arg_neg_iff.mp h).not_ge him.le
  have hne : w.arg ≠ 0 := fun h ↦ by
    have hs := Complex.sin_arg w
    rw [h, Real.sin_zero] at hs
    have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr fun hz ↦ by simp [hz] at hre
    linarith [div_pos him hnorm]
  exact ⟨lt_of_le_of_ne h0 hne.symm, h1.2⟩

/-- Argument of a strictly fourth-quadrant complex number lies in `(-π / 2, 0)`. -/
theorem arg_mem_Ioo_pos_neg {w : ℂ} (hre : 0 < w.re) (him : w.im < 0) :
    w.arg ∈ Set.Ioo (-(Real.pi / 2)) 0 :=
  ⟨(abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))).1,
    Complex.arg_neg_iff.mpr him⟩

/-- Argument of a strictly second-quadrant complex number lies in `(π / 2, π)`. -/
theorem arg_mem_Ioo_neg_pos {w : ℂ} (hre : w.re < 0) (him : 0 < w.im) :
    w.arg ∈ Set.Ioo (Real.pi / 2) Real.pi := by
  have hw : w ≠ 0 := fun h ↦ by simp [h] at hre
  have hge : Real.pi / 2 ≤ |w.arg| := by
    by_contra hlt
    rcases Complex.abs_arg_lt_pi_div_two_iff.mp (not_le.mp hlt) with hpos | hz
    · linarith
    · exact hw hz
  have h0 : 0 ≤ w.arg := not_lt.mp fun h ↦ (Complex.arg_neg_iff.mp h).not_ge him.le
  rw [abs_of_nonneg h0] at hge
  have hne_pi2 : w.arg ≠ Real.pi / 2 := fun h ↦ by
    have hc := Complex.cos_arg hw
    rw [h, Real.cos_pi_div_two] at hc
    have : w.re / ‖w‖ < 0 := div_neg_of_neg_of_pos hre (norm_pos_iff.mpr hw)
    linarith
  have hne_pi : w.arg ≠ Real.pi := fun h ↦ by
    have hs := Complex.sin_arg w
    rw [h, Real.sin_pi] at hs
    have : 0 < w.im / ‖w‖ := div_pos him (norm_pos_iff.mpr hw)
    linarith
  exact ⟨lt_of_le_of_ne hge hne_pi2.symm,
    lt_of_le_of_ne (Complex.arg_mem_Ioc w).2 hne_pi⟩

/-- Argument of a strictly third-quadrant complex number lies in `(-π, -π / 2)`. -/
theorem arg_mem_Ioo_neg_neg {w : ℂ} (hre : w.re < 0) (him : w.im < 0) :
    w.arg ∈ Set.Ioo (-Real.pi) (-(Real.pi / 2)) := by
  have hw : w ≠ 0 := fun h ↦ by simp [h] at hre
  have hge : Real.pi / 2 ≤ |w.arg| := by
    by_contra hlt
    rcases Complex.abs_arg_lt_pi_div_two_iff.mp (not_le.mp hlt) with hpos | hz
    · linarith
    · exact hw hz
  have hlt0 : w.arg < 0 := Complex.arg_neg_iff.mpr him
  rw [abs_of_neg hlt0] at hge
  have hne : w.arg ≠ -(Real.pi / 2) := fun h ↦ by
    have hc := Complex.cos_arg hw
    rw [h, Real.cos_neg, Real.cos_pi_div_two] at hc
    have : w.re / ‖w‖ < 0 := div_neg_of_neg_of_pos hre (norm_pos_iff.mpr hw)
    linarith
  exact ⟨(Complex.arg_mem_Ioc w).1, lt_of_le_of_ne (by linarith) hne⟩

/-- On `[0, π / 4]`, `sin t ≤ cos t`. -/
theorem sin_le_cos_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi / 4) :
    Real.sin t ≤ Real.cos t := by
  have hp := Real.pi_pos
  have hs := Real.strictMonoOn_sin.monotoneOn
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ht1
  have hc := Real.strictAntiOn_cos.antitoneOn
    ⟨ht0, by linarith⟩ ⟨by linarith, by linarith⟩ ht1
  rw [Real.sin_pi_div_four] at hs; rw [Real.cos_pi_div_four] at hc; linarith

/-- On `(-π / 4, π / 4)`, `|sin t| < cos t`. -/
theorem abs_sin_lt_cos_of_Ioo {t : ℝ} (ht0 : -(Real.pi / 4) < t) (ht1 : t < Real.pi / 4) :
    |Real.sin t| < Real.cos t := by
  have hp := Real.pi_pos
  rcases le_or_gt 0 t with h0 | h0
  · have hs : Real.sin t < Real.sin (Real.pi / 4) := Real.strictMonoOn_sin
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ht1
    have hc : Real.cos (Real.pi / 4) < Real.cos t := Real.strictAntiOn_cos
      ⟨h0, by linarith⟩ ⟨by linarith, by linarith⟩ ht1
    have hsn : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
    rw [abs_of_nonneg hsn]; rw [Real.sin_pi_div_four] at hs; rw [Real.cos_pi_div_four] at hc
    linarith
  · have hs : Real.sin (-t) < Real.sin (Real.pi / 4) := Real.strictMonoOn_sin
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hc : Real.cos (Real.pi / 4) < Real.cos (-t) := Real.strictAntiOn_cos
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hsn : 0 ≤ Real.sin (-t) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hsin_eq : |Real.sin t| = Real.sin (-t) := by
      rw [← abs_neg, ← Real.sin_neg, abs_of_nonneg hsn]
    rw [hsin_eq, ← Real.cos_neg t]
    rw [Real.sin_pi_div_four] at hs; rw [Real.cos_pi_div_four] at hc; linarith

/-- On `(π / 4, π / 2)`, `0 < cos t < sin t`. -/
theorem cos_lt_sin_of_Ioo {t : ℝ} (ht0 : Real.pi / 4 < t) (ht1 : t < Real.pi / 2) :
    0 < Real.cos t ∧ Real.cos t < Real.sin t := by
  have hp := Real.pi_pos
  have hc0 : Real.cos (Real.pi / 2) < Real.cos t := Real.strictAntiOn_cos
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ht1
  have hc1 : Real.cos t < Real.cos (Real.pi / 4) := Real.strictAntiOn_cos
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ht0
  have hs1 : Real.sin (Real.pi / 4) < Real.sin t := Real.strictMonoOn_sin
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ht0
  rw [Real.cos_pi_div_two] at hc0; rw [Real.cos_pi_div_four] at hc1
  rw [Real.sin_pi_div_four] at hs1; exact ⟨hc0, by linarith⟩

/-- Second-quadrant sector `w.re < 0` and `-w.re < w.im` gives `w.arg ∈ (π / 2, 3π / 4)`. -/
theorem arg_lt_three_pi_div_four {w : ℂ} (hre : w.re < 0) (hgt : -w.re < w.im) :
    w.arg ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 4) := by
  have hw : w ≠ 0 := fun h ↦ by simp [h] at hre
  have hm := arg_mem_Ioo_neg_pos hre (by linarith)
  refine ⟨hm.1, ?_⟩
  by_contra hge
  have hle : Real.sin (Real.pi - w.arg) ≤ Real.cos (Real.pi - w.arg) :=
    sin_le_cos_of_mem_Icc (by linarith [hm.2]) (by linarith [not_lt.mp hge])
  rw [Real.sin_pi_sub, Real.cos_pi_sub, Complex.sin_arg, Complex.cos_arg hw, ← neg_div,
    div_le_div_iff_of_pos_right (norm_pos_iff.mpr hw)] at hle
  linarith

/-- Third-quadrant sector `w.re < 0` and `w.im < w.re` gives `w.arg ∈ (-3π / 4, -π / 2)`. -/
theorem arg_gt_neg_three_pi_div_four {w : ℂ} (hre : w.re < 0) (hgt : w.im < w.re) :
    w.arg ∈ Set.Ioo (-(3 * Real.pi / 4)) (-(Real.pi / 2)) := by
  have hw : w ≠ 0 := fun h ↦ by simp [h] at hre
  have hm := arg_mem_Ioo_neg_neg hre (by linarith)
  refine ⟨?_, hm.2⟩
  by_contra hle
  have hsc := sin_le_cos_of_mem_Icc (t := w.arg + Real.pi)
    (by linarith [hm.1]) (by linarith [not_lt.mp hle])
  rw [Real.sin_add_pi, Real.cos_add_pi, Complex.sin_arg, Complex.cos_arg hw,
    ← neg_div, ← neg_div, div_le_div_iff_of_pos_right (norm_pos_iff.mpr hw)] at hsc
  linarith

/-- Real and imaginary parts of `cSqrt w` in polar coordinates. -/
theorem cSqrt_re_im {w : ℂ} :
    (cSqrt w).re = Real.sqrt ‖w‖ * Real.cos (w.arg / 2) ∧
      (cSqrt w).im = Real.sqrt ‖w‖ * Real.sin (w.arg / 2) := by
  rw [cSqrt_def, Complex.exp_ofReal_mul_I (w.arg / 2)]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  exact ⟨by ring, by ring⟩

/-- First-quadrant `w` gives `0 < (cSqrt w).im < (cSqrt w).re`. -/
theorem cSqrt_pos_pos {w : ℂ} (hre : 0 < w.re) (him : 0 < w.im) :
    0 < (cSqrt w).im ∧ (cSqrt w).im < (cSqrt w).re := by
  have hw : w ≠ 0 := fun h ↦ by simp [h] at hre
  have hm := arg_mem_Ioo_pos_pos hre him
  have hp := Real.pi_pos
  have hs : 0 < Real.sin (w.arg / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hm.1]) (by linarith [hm.2])
  have hlt : Real.sin (w.arg / 2) < Real.cos (w.arg / 2) := by
    have h0 := abs_sin_lt_cos_of_Ioo (t := w.arg / 2) (by linarith [hm.1]) (by linarith [hm.2])
    rwa [abs_of_pos hs] at h0
  have hr : 0 < Real.sqrt ‖w‖ := Real.sqrt_pos.mpr (norm_pos_iff.mpr hw)
  obtain ⟨hcr, hci⟩ := cSqrt_re_im (w := w)
  rw [hcr, hci]; exact ⟨mul_pos hr hs, mul_lt_mul_of_pos_left hlt hr⟩

/-- Third-quadrant `w` gives `0 < (cSqrt w).re < -(cSqrt w).im`. -/
theorem cSqrt_neg_neg {w : ℂ} (hre : w.re < 0) (him : w.im < 0) :
    0 < (cSqrt w).re ∧ (cSqrt w).re < -(cSqrt w).im := by
  have hw : w ≠ 0 := fun h ↦ by simp [h] at hre
  have hm := arg_mem_Ioo_neg_neg hre him
  have hcs := cos_lt_sin_of_Ioo (t := -(w.arg / 2)) (by linarith [hm.2]) (by linarith [hm.1])
  have hr : 0 < Real.sqrt ‖w‖ := Real.sqrt_pos.mpr (norm_pos_iff.mpr hw)
  obtain ⟨hcr, hci⟩ := cSqrt_re_im (w := w)
  rw [hcr, hci, ← Real.cos_neg (w.arg / 2), ← mul_neg, ← Real.sin_neg (w.arg / 2)]
  exact ⟨mul_pos hr hcs.1, mul_lt_mul_of_pos_left hcs.2 hr⟩

/-- Product of two `cSqrt` values in the upper-left octant lies in the same octant. -/
theorem cSqrt_prod_neg_pos_gt {w₁ w₂ : ℂ}
    (h1 : w₁.re < 0 ∧ -w₁.re < w₁.im) (h2 : w₂.re < 0 ∧ -w₂.re < w₂.im) :
    (cSqrt w₁ * cSqrt w₂).re < 0 ∧ -(cSqrt w₁ * cSqrt w₂).re < (cSqrt w₁ * cSqrt w₂).im := by
  have hw1 : w₁ ≠ 0 := fun h ↦ by simp [h] at h1
  have hw2 : w₂ ≠ 0 := fun h ↦ by simp [h] at h2
  have hm1 := arg_lt_three_pi_div_four h1.1 h1.2
  have hm2 := arg_lt_three_pi_div_four h2.1 h2.2
  set θ := w₁.arg / 2 + w₂.arg / 2
  have hθ1 : Real.pi / 2 < θ := by dsimp [θ]; linarith [hm1.1, hm2.1]
  have hθ2 : θ < 3 * Real.pi / 4 := by dsimp [θ]; linarith [hm1.2, hm2.2]
  have hcs := cos_lt_sin_of_Ioo (t := Real.pi - θ) (by linarith) (by linarith)
  have hcos : Real.cos θ < 0 := by linarith [Real.cos_pi_sub θ, hcs.1]
  have hgt : -Real.cos θ < Real.sin θ := by
    linarith [Real.sin_pi_sub θ, Real.cos_pi_sub θ, hcs.2]
  have hprod : cSqrt w₁ * cSqrt w₂ =
      ((Real.sqrt ‖w₁‖ * Real.sqrt ‖w₂‖ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [cSqrt_def, cSqrt_def, mul_mul_mul_comm, ← Complex.ofReal_mul, ← Complex.exp_add]
    congr 2; dsimp [θ]; push_cast; ring
  have hr : 0 < Real.sqrt ‖w₁‖ * Real.sqrt ‖w₂‖ :=
    mul_pos (Real.sqrt_pos.mpr (norm_pos_iff.mpr hw1)) (Real.sqrt_pos.mpr (norm_pos_iff.mpr hw2))
  have hre_eq : (cSqrt w₁ * cSqrt w₂).re =
      (Real.sqrt ‖w₁‖ * Real.sqrt ‖w₂‖) * Real.cos θ := by
    rw [hprod, Complex.exp_ofReal_mul_I θ]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have him_eq : (cSqrt w₁ * cSqrt w₂).im =
      (Real.sqrt ‖w₁‖ * Real.sqrt ‖w₂‖) * Real.sin θ := by
    rw [hprod, Complex.exp_ofReal_mul_I θ]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [hre_eq, him_eq]; exact ⟨mul_neg_of_pos_of_neg hr hcos, by nlinarith⟩

/-- Strict octant separation implies non-collinearity of two complex eigenvalues. -/
theorem hcol_of_abs_lt {u₁ u₂ : ℂ}
    (h1 : |u₁.im| < |u₁.re|) (h2 : |u₂.re| < |u₂.im|) :
    u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ u₁.re * u₂.im ≠ u₂.re * u₁.im := by
  refine ⟨fun h ↦ by simp [h] at h1, fun h ↦ by simp [h] at h2, fun heq ↦ ?_⟩
  have hmul : |u₁.im| * |u₂.re| < |u₁.re| * |u₂.im| := by
    nlinarith [abs_nonneg u₁.im, abs_nonneg u₂.re]
  have habs : |u₁.im * u₂.re| = |u₁.re * u₂.im| := by rw [heq]; ring_nf
  rw [abs_mul, abs_mul] at habs; linarith

private lemma inv_neg_inv_abs {v : ℂ} (hv : v ≠ 0) :
    |(v⁻¹).re| = |v.re| / Complex.normSq v ∧ |(v⁻¹).im| = |v.im| / Complex.normSq v ∧
      |(-(v⁻¹)).re| = |v.re| / Complex.normSq v ∧ |(-(v⁻¹)).im| = |v.im| / Complex.normSq v := by
  have hns : 0 < Complex.normSq v := Complex.normSq_pos.mpr hv
  rw [Complex.neg_re, Complex.neg_im, abs_neg, abs_neg, Complex.inv_re, Complex.inv_im,
    abs_div, abs_div, abs_neg, abs_of_pos hns]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Complex inversion and negated inversion preserve `|v.im| < |v.re|`. -/
theorem inv_preserves_im_lt_re {v : ℂ} (h : |v.im| < |v.re|) :
    |(v⁻¹).im| < |(v⁻¹).re| ∧ |(-(v⁻¹)).im| < |(-(v⁻¹)).re| := by
  have hv : v ≠ 0 := fun hz ↦ by simp [hz] at h
  have hns : 0 < Complex.normSq v := Complex.normSq_pos.mpr hv
  obtain ⟨hr1, hi1, hr2, hi2⟩ := inv_neg_inv_abs hv
  exact ⟨by rw [hi1, hr1]; exact div_lt_div_of_pos_right h hns,
    by rw [hi2, hr2]; exact div_lt_div_of_pos_right h hns⟩

/-- Complex inversion and negated inversion preserve `|v.re| < |v.im|`. -/
theorem inv_preserves_re_lt_im {v : ℂ} (h : |v.re| < |v.im|) :
    |(v⁻¹).re| < |(v⁻¹).im| ∧ |(-(v⁻¹)).re| < |(-(v⁻¹)).im| := by
  have hv : v ≠ 0 := fun hz ↦ by simp [hz] at h
  have hns : 0 < Complex.normSq v := Complex.normSq_pos.mpr hv
  obtain ⟨hr1, hi1, hr2, hi2⟩ := inv_neg_inv_abs hv
  exact ⟨by rw [hi1, hr1]; exact div_lt_div_of_pos_right h hns,
    by rw [hi2, hr2]; exact div_lt_div_of_pos_right h hns⟩

/-- Spectral splitting of `Ring.inverse ex19A`. -/
theorem ex19A_inv : Ring.inverse ex19A = split19 zP19⁻¹ zM19⁻¹ := by
  obtain ⟨hs_lo, hs_hi⟩ := sqrt73_bounds
  have hzP : zP19 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; rw [zP19_def] at this; simp at this; linarith
  have hzM : zM19 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; rw [zM19_def] at this; simp at this; linarith
  rw [ex19A_eq_split19, split19_ringInverse hzP hzM]

/-- Real and imaginary parts of `zP19` and `zM19`. -/
theorem zP19_re_im :
    zP19.re = Real.sqrt 73 - 1 ∧ zP19.im = 9 - Real.sqrt 73 ∧
      zM19.re = -Real.sqrt 73 - 1 ∧ zM19.im = 9 + Real.sqrt 73 := by
  rw [zP19_def, zM19_def]; simp

/-- If `a * b = -1` in `ℂ`, then `b = -(a⁻¹)`. -/
theorem neg_inv_eq_of_prod {a b : ℂ} (h : a * b = -1) : b = -(a⁻¹) := by
  have ha : a ≠ 0 := fun ha0 ↦ by simp [ha0] at h
  calc b = a⁻¹ * (a * b) := by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    _ = -(a⁻¹) := by rw [h]; ring

/-- If `a * b = 1` in `ℂ`, then `b = a⁻¹`. -/
theorem inv_eq_of_prod {a b : ℂ} (h : a * b = 1) : b = a⁻¹ := by
  have ha : a ≠ 0 := fun ha0 ↦ by simp [ha0] at h
  calc b = a⁻¹ * (a * b) := by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    _ = a⁻¹ := by rw [h, mul_one]

/-- Pure-real bound `-1 < -(a / (a * a + b * b))` when `1 < a`. -/
theorem real_neg_inv_gt_neg_one {a b : ℝ} (ha : 1 < a) :
    -1 < -(a / (a * a + b * b)) := by
  have hpos : 0 < a * a + b * b := by nlinarith only [ha, mul_self_nonneg b]
  have hlt : a / (a * a + b * b) < 1 := by
    rw [div_lt_one hpos]; nlinarith only [ha, mul_self_nonneg b]
  linarith only [hlt]

/-- Pure-real bounds `0 < -a / (a * a + b * b) < 1` when `a < -1`. -/
theorem real_neg_inv_bounds {a b : ℝ} (ha : a < -1) :
    0 < -a / (a * a + b * b) ∧ -a / (a * a + b * b) < 1 := by
  have hpos : 0 < a * a + b * b := by nlinarith only [ha, mul_self_nonneg b]
  exact ⟨div_pos (by linarith only [ha]) hpos,
    (div_lt_one hpos).mpr (by nlinarith only [ha, mul_self_nonneg b])⟩

/-- Norm squared lower bound `50 < Complex.normSq zP19`. -/
theorem zP19_normSq_gt : 50 < Complex.normSq zP19 := by
  obtain ⟨_, hs_hi⟩ := sqrt73_bounds
  obtain ⟨hzPr, hzPi, _, _⟩ := zP19_re_im
  have hsq73 : Real.sqrt 73 ^ 2 = 73 := Real.sq_sqrt (by norm_num)
  have h : Complex.normSq zP19 = 228 - 20 * Real.sqrt 73 := by
    rw [Complex.normSq_apply, hzPr, hzPi]; linear_combination 2 * hsq73
  linarith only [h, hs_hi]

/-- Norm squared enclosure `370 < Complex.normSq zM19 < 405`. -/
theorem zM19_normSq_bounds : 370 < Complex.normSq zM19 ∧ Complex.normSq zM19 < 405 := by
  obtain ⟨hs_lo, hs_hi⟩ := sqrt73_bounds
  obtain ⟨_, _, hzMr, hzMi⟩ := zP19_re_im
  have hsq73 : Real.sqrt 73 ^ 2 = 73 := Real.sq_sqrt (by norm_num)
  have h : Complex.normSq zM19 = 228 + 20 * Real.sqrt 73 := by
    rw [Complex.normSq_apply, hzMr, hzMi]; linear_combination 2 * hsq73
  exact ⟨by linarith only [h, hs_lo], by linarith only [h, hs_hi]⟩

private lemma log_five_thirds_ge : (0.4 : ℝ) ≤ Real.log (5 / 3) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 5)
  rw [show (3 / 5 : ℝ) = (5 / 3)⁻¹ by norm_num, Real.log_inv] at h
  linarith

/-- **Example 19 (`arctanh`, `arccoth`, `e₃` sign check)** (`logarithm3D.tex:1605-1618`):
verifies `tanh (arctanh A) = A`, `coth (arccoth A) = A`, `arctanh A - arccoth A = (π / 2) I`,
and shows `coeff3 (arctanh A) = coeff3 (arccoth A) < 0` (the L1610 `+0.0712752 e₃` sign typo). -/
theorem example19_arctanh_arccoth :
    let log30 := fun X ↦ log30Generic (p := 3) (q := 0) rfl X 0 0
    let T := mvArctanh log30 ex19A
    let C := mvArccoth rfl log30 ex19A
    gaTanh T = ex19A ∧ gaCoth C = ex19A ∧
      T - C = (Real.pi / 2) • volI (p := 3) (q := 0) rfl ∧
      coeff3 (p := 3) (q := 0) rfl C = coeff3 (p := 3) (q := 0) rfl T ∧
      coeff3 (p := 3) (q := 0) rfl T < 0 := by
  intro log30 T C
  obtain ⟨hs_lo, hs_hi⟩ := sqrt73_bounds
  obtain ⟨hzPr, hzPi, hzMr, hzMi⟩ := zP19_re_im
  have hzP_ne : zP19 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp [hzPr] at this; linarith
  have hzM_ne : zM19 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp [hzMr] at this; linarith
  have h1pP_ne : 1 + zP19 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    rw [Complex.add_re, Complex.one_re, Complex.zero_re, hzPr] at this; linarith
  have h1pM_ne : 1 + zM19 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    rw [Complex.add_re, Complex.one_re, Complex.zero_re, hzMr] at this; linarith
  have h1mP_ne : 1 - zP19 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    rw [Complex.sub_re, Complex.one_re, Complex.zero_re, hzPr] at this; linarith
  have h1mM_ne : 1 - zM19 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    rw [Complex.sub_re, Complex.one_re, Complex.zero_re, hzMr] at this; linarith
  have harg1pP := arg_mem_Ioo_pos_pos (w := 1 + zP19)
    (by rw [Complex.add_re, Complex.one_re, hzPr]; linarith)
    (by rw [Complex.add_im, Complex.one_im, hzPi]; linarith)
  have harg1pM := arg_mem_Ioo_neg_pos (w := 1 + zM19)
    (by rw [Complex.add_re, Complex.one_re, hzMr]; linarith)
    (by rw [Complex.add_im, Complex.one_im, hzMi]; linarith)
  have harg1mP := arg_mem_Ioo_neg_neg (w := 1 - zP19)
    (by rw [Complex.sub_re, Complex.one_re, hzPr]; linarith)
    (by rw [Complex.sub_im, Complex.one_im, hzPi]; linarith)
  have harg1mM := arg_mem_Ioo_pos_neg (w := 1 - zM19)
    (by rw [Complex.sub_re, Complex.one_re, hzMr]; linarith)
    (by rw [Complex.sub_im, Complex.one_im, hzMi]; linarith)
  have hlog1p : log30 (1 + ex19A) =
      split19 ((Real.log ‖1 + zP19‖ : ℂ) + ((1 + zP19).arg : ℂ) * Complex.I)
        ((Real.log ‖1 + zM19‖ : ℂ) + ((1 + zM19).arg : ℂ) * Complex.I) := by
    rw [ex19A_eq_split19, ← split19_one, split19_add]
    exact log30Generic_split19_of_arg_sub_lt_pi h1pP_ne h1pM_ne
      (by rw [Complex.add_re, Complex.add_re, Complex.one_re, hzPr, hzMr]; linarith)
      (abs_lt.mpr ⟨by linarith [harg1pP.1, harg1pM.2, Real.pi_pos],
        by linarith [harg1pP.2, harg1pM.1, Real.pi_pos]⟩)
  have hlog1m : log30 (1 - ex19A) =
      split19 ((Real.log ‖1 - zP19‖ : ℂ) + ((1 - zP19).arg : ℂ) * Complex.I)
        ((Real.log ‖1 - zM19‖ : ℂ) + ((1 - zM19).arg : ℂ) * Complex.I) := by
    rw [ex19A_eq_split19, ← split19_one, split19_sub]
    exact log30Generic_split19_of_arg_sub_lt_pi h1mP_ne h1mM_ne
      (by rw [Complex.sub_re, Complex.sub_re, Complex.one_re, hzPr, hzMr]; linarith)
      (abs_lt.mpr ⟨by linarith [harg1mP.1, harg1mM.2, Real.pi_pos],
        by linarith [harg1mP.2, harg1mM.1, Real.pi_pos]⟩)
  have hnsP : Complex.normSq zP19 = (Real.sqrt 73 - 1) ^ 2 + (9 - Real.sqrt 73) ^ 2 := by
    rw [Complex.normSq_apply, hzPr, hzPi]; ring
  have hnsM : Complex.normSq zM19 = (-Real.sqrt 73 - 1) ^ 2 + (9 + Real.sqrt 73) ^ 2 := by
    rw [Complex.normSq_apply, hzMr, hzMi]; ring
  have hnsP_pos : 0 < Complex.normSq zP19 := Complex.normSq_pos.mpr hzP_ne
  have hnsM_pos : 0 < Complex.normSq zM19 := Complex.normSq_pos.mpr hzM_ne
  have hzPi_re_lt : zP19.re < Complex.normSq zP19 := by rw [hzPr, hnsP]; nlinarith
  have hzMi_re_lt : -zM19.re < Complex.normSq zM19 := by rw [hzMr, hnsM]; nlinarith
  have h1piP_re : 1 < (1 + zP19⁻¹).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.inv_re]
    linarith [div_pos (show 0 < zP19.re by linarith [hzPr]) hnsP_pos]
  have h1piM_re_pos : 0 < (1 + zM19⁻¹).re ∧ (1 + zM19⁻¹).re < 1 := by
    simp only [Complex.add_re, Complex.one_re, Complex.inv_re]
    have hlt : -zM19.re / Complex.normSq zM19 < 1 := (div_lt_one hnsM_pos).mpr hzMi_re_lt
    have hlt' : -(zM19.re / Complex.normSq zM19) < 1 := by rwa [← neg_div]
    have hneg : zM19.re / Complex.normSq zM19 < 0 :=
      div_neg_of_neg_of_pos (by linarith [hzMr]) hnsM_pos
    exact ⟨by linarith, by linarith⟩
  have h1miP_re_pos : 0 < (1 - zP19⁻¹).re ∧ (1 - zP19⁻¹).re < 1 := by
    simp only [Complex.sub_re, Complex.one_re, Complex.inv_re]
    have hlt : zP19.re / Complex.normSq zP19 < 1 := (div_lt_one hnsP_pos).mpr hzPi_re_lt
    have hpos : 0 < zP19.re / Complex.normSq zP19 :=
      div_pos (show 0 < zP19.re by linarith [hzPr]) hnsP_pos
    exact ⟨by linarith, by linarith⟩
  have h1miM_re : 1 < (1 - zM19⁻¹).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.inv_re]
    have hneg : zM19.re / Complex.normSq zM19 < 0 :=
      div_neg_of_neg_of_pos (by linarith [hzMr]) hnsM_pos
    linarith
  have h1piP_im : (1 + zP19⁻¹).im < 0 := by
    simp only [Complex.add_im, Complex.one_im, Complex.inv_im, zero_add]
    exact div_neg_of_neg_of_pos (by linarith [hzPi]) hnsP_pos
  have h1piM_im : (1 + zM19⁻¹).im < 0 := by
    simp only [Complex.add_im, Complex.one_im, Complex.inv_im, zero_add]
    exact div_neg_of_neg_of_pos (by linarith [hzMi]) hnsM_pos
  have h1miP_im : 0 < (1 - zP19⁻¹).im := by
    simp only [Complex.sub_im, Complex.one_im, Complex.inv_im, zero_sub, neg_div, neg_neg]
    exact div_pos (by linarith [hzPi]) hnsP_pos
  have h1miM_im : 0 < (1 - zM19⁻¹).im := by
    simp only [Complex.sub_im, Complex.one_im, Complex.inv_im, zero_sub, neg_div, neg_neg]
    exact div_pos (by linarith [hzMi]) hnsM_pos
  have h1piP_ne : 1 + zP19⁻¹ ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; rw [Complex.zero_re] at this; linarith [h1piP_re]
  have h1piM_ne : 1 + zM19⁻¹ ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; rw [Complex.zero_re] at this; linarith [h1piM_re_pos.1]
  have h1miP_ne : 1 - zP19⁻¹ ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; rw [Complex.zero_re] at this; linarith [h1miP_re_pos.1]
  have h1miM_ne : 1 - zM19⁻¹ ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; rw [Complex.zero_re] at this; linarith [h1miM_re]
  have harg1piP := arg_mem_Ioo_pos_neg (by linarith) h1piP_im
  have harg1piM := arg_mem_Ioo_pos_neg h1piM_re_pos.1 h1piM_im
  have harg1miP := arg_mem_Ioo_pos_pos h1miP_re_pos.1 h1miP_im
  have harg1miM := arg_mem_Ioo_pos_pos (by linarith) h1miM_im
  have hlog1pi : log30 (1 + Ring.inverse ex19A) =
      split19 ((Real.log ‖1 + zP19⁻¹‖ : ℂ) + ((1 + zP19⁻¹).arg : ℂ) * Complex.I)
        ((Real.log ‖1 + zM19⁻¹‖ : ℂ) + ((1 + zM19⁻¹).arg : ℂ) * Complex.I) := by
    rw [ex19A_inv, ← split19_one, split19_add]
    exact log30Generic_split19_of_arg_sub_lt_pi h1piP_ne h1piM_ne
      (by linarith [h1piM_re_pos.2])
      (abs_lt.mpr ⟨by linarith [harg1piP.1, harg1piM.2, Real.pi_pos],
        by linarith [harg1piP.2, harg1piM.1, Real.pi_pos]⟩)
  have hlog1mi : log30 (1 - Ring.inverse ex19A) =
      split19 ((Real.log ‖1 - zP19⁻¹‖ : ℂ) + ((1 - zP19⁻¹).arg : ℂ) * Complex.I)
        ((Real.log ‖1 - zM19⁻¹‖ : ℂ) + ((1 - zM19⁻¹).arg : ℂ) * Complex.I) := by
    rw [ex19A_inv, ← split19_one, split19_sub]
    exact log30Generic_split19_of_arg_sub_lt_pi h1miP_ne h1miM_ne
      (by linarith [h1miP_re_pos.2])
      (abs_lt.mpr ⟨by linarith [harg1miP.1, harg1miM.2, Real.pi_pos],
        by linarith [harg1miP.2, harg1miM.1, Real.pi_pos]⟩)
  have hexp1p : NormedSpace.exp (log30 (1 + ex19A)) = 1 + ex19A := by
    rw [hlog1p, split19_exp, cExp_log_eq h1pP_ne, cExp_log_eq h1pM_ne, ex19A_eq_split19,
      ← split19_one, split19_add]
  have hexp1m : NormedSpace.exp (log30 (1 - ex19A)) = 1 - ex19A := by
    rw [hlog1m, split19_exp, cExp_log_eq h1mP_ne, cExp_log_eq h1mM_ne, ex19A_eq_split19,
      ← split19_one, split19_sub]
  have hexp1pi : NormedSpace.exp (log30 (1 + Ring.inverse ex19A)) = 1 + Ring.inverse ex19A := by
    rw [hlog1pi, split19_exp, cExp_log_eq h1piP_ne, cExp_log_eq h1piM_ne, ex19A_inv,
      ← split19_one, split19_add]
  have hexp1mi : NormedSpace.exp (log30 (1 - Ring.inverse ex19A)) = 1 - Ring.inverse ex19A := by
    rw [hlog1mi, split19_exp, cExp_log_eq h1miP_ne, cExp_log_eq h1miM_ne, ex19A_inv,
      ← split19_one, split19_sub]
  have hT_split : T = split19
      ((1 / 2 : ℂ) * (((Real.log ‖1 + zP19‖ : ℂ) + ((1 + zP19).arg : ℂ) * Complex.I) -
        ((Real.log ‖1 - zP19‖ : ℂ) + ((1 - zP19).arg : ℂ) * Complex.I)))
      ((1 / 2 : ℂ) * (((Real.log ‖1 + zM19‖ : ℂ) + ((1 + zM19).arg : ℂ) * Complex.I) -
        ((Real.log ‖1 - zM19‖ : ℂ) + ((1 - zM19).arg : ℂ) * Complex.I))) := by
    dsimp [T]; rw [mvArctanh_def, hlog1p, hlog1m, split19_sub, split19_smul]; norm_num
  have hAne : ex19A ≠ 0 := fun h ↦ by
    have := congrArg (coeff0 rfl) h; rw [ex19A_def, coeff0_ofCoeffs] at this
    simp at this
  have hC_split : C = split19
      ((1 / 2 : ℂ) * (((Real.log ‖1 + zP19⁻¹‖ : ℂ) + ((1 + zP19⁻¹).arg : ℂ) * Complex.I) -
        ((Real.log ‖1 - zP19⁻¹‖ : ℂ) + ((1 - zP19⁻¹).arg : ℂ) * Complex.I)))
      ((1 / 2 : ℂ) * (((Real.log ‖1 + zM19⁻¹‖ : ℂ) + ((1 + zM19⁻¹).arg : ℂ) * Complex.I) -
        ((Real.log ‖1 - zM19⁻¹‖ : ℂ) + ((1 - zM19⁻¹).arg : ℂ) * Complex.I))) := by
    dsimp [C]; rw [mvArccoth_def]; simp only [hAne, ↓reduceIte]
    rw [hlog1pi, hlog1mi, split19_sub, split19_smul]; norm_num
  have hblock_diff : ∀ {z : ℂ} {θp θm θpi θmi : ℝ},
      z ≠ 0 → 1 + z ≠ 0 → 1 - z ≠ 0 → 1 + z⁻¹ ≠ 0 → 1 - z⁻¹ ≠ 0 →
      Complex.exp ((Real.log ‖1 + z‖ : ℂ) + (θp : ℂ) * Complex.I) = 1 + z →
      Complex.exp ((Real.log ‖1 - z‖ : ℂ) + (θm : ℂ) * Complex.I) = 1 - z →
      Complex.exp ((Real.log ‖1 + z⁻¹‖ : ℂ) + (θpi : ℂ) * Complex.I) = 1 + z⁻¹ →
      Complex.exp ((Real.log ‖1 - z⁻¹‖ : ℂ) + (θmi : ℂ) * Complex.I) = 1 - z⁻¹ →
      Real.pi / 2 < (θp - θm) - (θpi - θmi) → (θp - θm) - (θpi - θmi) < 5 * Real.pi / 2 →
      (1 / 2 : ℂ) * (((Real.log ‖1 + z‖ : ℂ) + (θp : ℂ) * Complex.I) -
          ((Real.log ‖1 - z‖ : ℂ) + (θm : ℂ) * Complex.I)) -
        (1 / 2 : ℂ) * (((Real.log ‖1 + z⁻¹‖ : ℂ) + (θpi : ℂ) * Complex.I) -
          ((Real.log ‖1 - z⁻¹‖ : ℂ) + (θmi : ℂ) * Complex.I)) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    intro z θp θm θpi θmi hz h1p h1m h1pi h1mi ep em epi emi hlo hhi
    set d := (((Real.log ‖1 + z‖ : ℂ) + (θp : ℂ) * Complex.I) -
        ((Real.log ‖1 - z‖ : ℂ) + (θm : ℂ) * Complex.I)) -
      (((Real.log ‖1 + z⁻¹‖ : ℂ) + (θpi : ℂ) * Complex.I) -
        ((Real.log ‖1 - z⁻¹‖ : ℂ) + (θmi : ℂ) * Complex.I))
    have hexp_d : Complex.exp d = -1 := by
      dsimp [d]
      rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_sub, ep, em, epi, emi]
      have hsub : (1 + z⁻¹) / (1 - z⁻¹) = (z + 1) / (z - 1) := by
        rw [← mul_div_mul_right (1 + z⁻¹) (1 - z⁻¹) hz]
        congr 1
        · rw [add_mul, one_mul, inv_mul_cancel₀ hz]
        · rw [sub_mul, one_mul, inv_mul_cancel₀ hz]
      have hz1 : z - 1 ≠ 0 := fun h ↦ h1m (by linear_combination -h)
      have hp1 : z + 1 ≠ 0 := fun h ↦ h1p (by linear_combination h)
      rw [hsub, div_eq_iff (div_ne_zero hp1 hz1), div_eq_iff h1m]
      field_simp [hz1]; ring
    have hexp1 : Complex.exp (d - (Real.pi : ℂ) * Complex.I) = 1 := by
      rw [Complex.exp_sub, hexp_d, Complex.exp_pi_mul_I]; norm_num
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp1
    have him_eq : (θp - θm) - (θpi - θmi) - Real.pi = (n : ℝ) * (2 * Real.pi) := by
      have hi := congrArg Complex.im hn; simp [d] at hi; linarith
    have hn_lt1 : (-1 / 4 : ℝ) < (n : ℝ) := by nlinarith [Real.pi_pos]
    have hn_lt2 : (n : ℝ) < (3 / 4 : ℝ) := by nlinarith [Real.pi_pos]
    have hn0 : n = 0 := by
      have : (-1 : ℤ) < n := by exact_mod_cast (by linarith : (-1 : ℝ) < (n : ℝ))
      have : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
      omega
    have him0 : (θp - θm) - (θpi - θmi) = Real.pi := by rw [hn0] at him_eq; simp at him_eq; linarith
    have hre0 : d.re = 0 := by
      have hnorm : Real.exp d.re = 1 := by rw [← Complex.norm_exp, hexp_d]; simp
      exact Real.exp_injective (hnorm.trans Real.exp_zero.symm)
    have hd_eq : d = (Real.pi : ℂ) * Complex.I :=
      Complex.ext (by simp [hre0]) (by simp [d, him0])
    calc (1 / 2 : ℂ) * _ - (1 / 2 : ℂ) * _ = (1 / 2 : ℂ) * d := by dsimp [d]; ring
      _ = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by rw [hd_eq]; push_cast; ring
  have hTC : T - C = (Real.pi / 2) • volI (p := 3) (q := 0) rfl := by
    rw [hT_split, hC_split, split19_sub,
      hblock_diff hzP_ne h1pP_ne h1mP_ne h1piP_ne h1miP_ne
        (cExp_log_eq h1pP_ne) (cExp_log_eq h1mP_ne) (cExp_log_eq h1piP_ne)
        (cExp_log_eq h1miP_ne)
        (by linarith [harg1pP.1, harg1mP.2, harg1piP.2, harg1miP.1])
        (by linarith [harg1pP.2, harg1mP.1, harg1piP.1, harg1miP.2]),
      hblock_diff hzM_ne h1pM_ne h1mM_ne h1piM_ne h1miM_ne
        (cExp_log_eq h1pM_ne) (cExp_log_eq h1mM_ne) (cExp_log_eq h1piM_ne)
        (cExp_log_eq h1miM_ne)
        (by linarith [harg1pM.1, harg1mM.2, harg1piM.2, harg1miM.1])
        (by linarith [harg1pM.2, harg1mM.1, harg1piM.1, harg1miM.2]),
      ← split19_volI, split19_smul]
  have hc3_eq : coeff3 rfl C = coeff3 rfl T := by
    have hdiff := congrArg (coeff3 (p := 3) (q := 0) rfl) hTC
    rw [map_sub, hTC] at *
    have hv : coeff3 (p := 3) (q := 0) rfl ((Real.pi / 2) • volI (p := 3) (q := 0) rfl) = 0 := by
      rw [map_smul, volI30_ofCoeffs, coeff3_ofCoeffs, smul_zero]
    linarith
  refine ⟨gaTanh_mvArctanh hexp1p hexp1m (by rw [hlog1p, hlog1m]; exact split19_commute _ _ _ _),
    gaCoth_mvArccoth rfl (ex19A_eq_split19 ▸ split19_isUnit hzP_ne hzM_ne) hexp1pi hexp1mi
      (by rw [hlog1pi, hlog1mi]; exact split19_commute _ _ _ _), hTC, hc3_eq, ?_⟩
  set w1 : ℂ := (1 / 2 : ℂ) * (((Real.log ‖1 + zP19‖ : ℂ) + ((1 + zP19).arg : ℂ) * Complex.I) -
    ((Real.log ‖1 - zP19‖ : ℂ) + ((1 - zP19).arg : ℂ) * Complex.I))
  set w2 : ℂ := (1 / 2 : ℂ) * (((Real.log ‖1 + zM19‖ : ℂ) + ((1 + zM19).arg : ℂ) * Complex.I) -
    ((Real.log ‖1 - zM19‖ : ℂ) + ((1 - zM19).arg : ℂ) * Complex.I))
  change T = split19 w1 w2 at hT_split
  rw [hT_split, coeff3_split19]
  refine mul_neg_of_pos_of_neg (by positivity) ?_
  have hsq73 : Real.sqrt 73 ^ 2 = 73 := Real.sq_sqrt (by norm_num)
  have h1pP_ns : 73 < Complex.normSq (1 + zP19) := by
    have h : Complex.normSq (1 + zP19) = 73 + (9 - Real.sqrt 73) ^ 2 := by
      rw [Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, hzPr, hzPi]
      linear_combination hsq73
    have hgt : 0 < (9 - Real.sqrt 73) ^ 2 := sq_pos_of_pos (by linarith only [hs_hi])
    linarith only [h, hgt]
  have h1mP_ns : Complex.normSq (1 - zP19) < 43.2 := by
    have h : Complex.normSq (1 - zP19) = 231 - 22 * Real.sqrt 73 := by
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hzPr, hzPi]
      linear_combination 2 * hsq73
    linarith only [h, hs_lo]
  have h1pM_ns : Complex.normSq (1 + zM19) < Complex.normSq (1 - zM19) := by
    have h : Complex.normSq (1 - zM19) - Complex.normSq (1 + zM19) = 4 + 4 * Real.sqrt 73 := by
      rw [Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, hzMr, hzMi]
      ring
    linarith only [h, hs_lo]
  have hlog53 : (0.4 : ℝ) ≤ Real.log (5 / 3) := log_five_thirds_ge
  have hwPre : (0.1 : ℝ) < (Real.log ‖1 + zP19‖ - Real.log ‖1 - zP19‖) / 2 := by
    have hn1 : 0 < ‖1 + zP19‖ := norm_pos_iff.mpr h1pP_ne
    have hn2 : 0 < ‖1 - zP19‖ := norm_pos_iff.mpr h1mP_ne
    have hratio : (5 / 3 : ℝ) < ‖1 + zP19‖ ^ 2 / ‖1 - zP19‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, lt_div_iff₀ (Complex.normSq_pos.mpr h1mP_ne)]
      linarith only [h1pP_ns, h1mP_ns]
    have hlog_ns : (0.4 : ℝ) < 2 * (Real.log ‖1 + zP19‖ - Real.log ‖1 - zP19‖) := by
      have hl := Real.log_lt_log (by norm_num) hratio
      rw [Real.log_div (pow_ne_zero 2 hn1.ne') (pow_ne_zero 2 hn2.ne'),
        Real.log_pow, Real.log_pow] at hl
      push_cast at hl; linarith only [hl, hlog53]
    linarith only [hlog_ns]
  have hwMre : (Real.log ‖1 + zM19‖ - Real.log ‖1 - zM19‖) / 2 < 0 := by
    have hns_pos : 0 < ‖1 + zM19‖ ^ 2 := by
      rw [Complex.sq_norm]; exact Complex.normSq_pos.mpr h1pM_ne
    have hl : Real.log (‖1 + zM19‖ ^ 2) < Real.log (‖1 - zM19‖ ^ 2) := by
      refine Real.log_lt_log hns_pos ?_; rw [Complex.sq_norm, Complex.sq_norm]; exact h1pM_ns
    rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl; linarith only [hl]
  have harg_sub_lt_pi : ∀ {z : ℂ}, 0 < z.im → 1 + z ≠ 0 → 1 - z ≠ 0 →
      (1 + z).arg ∈ Set.Ioo 0 Real.pi → (1 - z).arg ∈ Set.Ioo (-Real.pi) 0 →
      (1 + z).arg - (1 - z).arg < Real.pi := by
    intro z hzim h1p h1m ha1 ha2
    set θ := (1 + z).arg - (1 - z).arg
    have h0 : 0 < θ := by linarith only [ha1.1, ha2.2]
    have h2pi : θ < 2 * Real.pi := by linarith only [ha1.2, ha2.1]
    have hsin_pos : 0 < Real.sin θ := by
      rw [show θ = (1 + z).arg - (1 - z).arg from rfl, Real.sin_sub, Complex.sin_arg,
        Complex.cos_arg h1m, Complex.cos_arg h1p, Complex.sin_arg, div_mul_div_comm,
        div_mul_div_comm, ← sub_div]
      refine div_pos ?_ (mul_pos (norm_pos_iff.mpr h1p) (norm_pos_iff.mpr h1m))
      simp; linarith only [hzim]
    by_contra hge
    have hle : Real.sin θ = -Real.sin (θ - Real.pi) := by rw [Real.sin_sub_pi]; ring
    have hn : 0 ≤ Real.sin (θ - Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [not_lt.mp hge])
        (by linarith only [h2pi])
    linarith only [hsin_pos, hle, hn]
  have hwPim_lt : ((1 + zP19).arg - (1 - zP19).arg) / 2 < Real.pi / 2 := by
    have hp := Real.pi_pos
    have hlt := harg_sub_lt_pi (by linarith only [hzPi, hs_hi]) h1pP_ne h1mP_ne
      ⟨harg1pP.1, by linarith only [harg1pP.2, hp]⟩
      ⟨harg1mP.1, by linarith only [harg1mP.2, hp]⟩
    linarith only [hlt]
  have hwMim_gt : Real.pi / 4 < ((1 + zM19).arg - (1 - zM19).arg) / 2 := by
    linarith only [harg1pM.1, harg1mM.2]
  have hw1_re : w1.re = (Real.log ‖1 + zP19‖ - Real.log ‖1 - zP19‖) / 2 := by
    dsimp [w1]
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
    ring
  have hw2_re : w2.re = (Real.log ‖1 + zM19‖ - Real.log ‖1 - zM19‖) / 2 := by
    dsimp [w2]
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
    ring
  have hw1_im : w1.im = ((1 + zP19).arg - (1 - zP19).arg) / 2 := by
    dsimp [w1]
    simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
    ring
  have hw2_im : w2.im = ((1 + zM19).arg - (1 - zM19).arg) / 2 := by
    dsimp [w2]
    simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
    ring
  rw [hw1_re, hw2_re, hw1_im, hw2_im]
  have hpi := Real.pi_lt_d2
  linarith only [hwPre, hwMre, hwPim_lt, hwMim_gt, hpi]

end Example19And20Helpers

end Papers.arxiv_2305_09469

end
