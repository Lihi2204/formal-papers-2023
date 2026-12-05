module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Costabel, "Convergence of a simple
   discretization of the finite Hilbert transformation", arXiv:2303.13693,
   https://arxiv.org/abs/2303.13693v2, DOI: https://doi.org/10.1016/j.camwa.2023.09.004. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13693.CauchyIntegral

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithmic Branch-Cut Exact Solution (Section 2.3, Example 1)

This module formalizes the first closed-form exact solution example of Section 2.3 in Martin
Costabel's *Convergence of a simple discretization of the finite Hilbert transformation*
(`arXiv:2303.13693v2`):

1. `exactCauchy0`: $w_0(z) = \log\frac{z - a}{z - b}$, holomorphic on $\mathbb{C} \setminus [a, b]$
   (`differentiableOn_exactCauchy0`) and decaying as $O(|z|^{-1})$ at infinity
   (`isBigO_exactCauchy0_inv`, using `mobius_one_add_bound`).
2. `exactCauchy0Plus`, `exactCauchy0Minus`: upper and lower boundary limits
   $w_{0,\pm}(x) = \log\frac{x - a}{b - x} \mp i\pi$ on $(a, b)$ (`tendsto_exactCauchy0_plus`,
   `tendsto_exactCauchy0_minus`), with jump relations `exactCauchy0_jump_sub` and
   `exactCauchy0_jump_add`.
3. `exactSol0`, `exactRhs0`, `finiteHilbertApply_exactSol0`, `exactSol0_satisfies_sie`:
   direct verification that $A_\Omega u_0(x) = 2\log\frac{x - a}{b - x}$ and
   $(\lambda I - A_\Omega) u_0 = f_0$ pointwise on $(a, b)$ for $u_0(x) = -2\pi i$.

## Main declarations

- `Papers.arxiv_2303_13693.mobius_one_add_bound`.
- `Papers.arxiv_2303_13693.exactCauchy0`, `Papers.arxiv_2303_13693.exactCauchy0_def`,
  `Papers.arxiv_2303_13693.differentiableOn_exactCauchy0`,
  `Papers.arxiv_2303_13693.isBigO_exactCauchy0_inv`,
  `Papers.arxiv_2303_13693.exactCauchy0Plus`, `Papers.arxiv_2303_13693.exactCauchy0Plus_def`,
  `Papers.arxiv_2303_13693.exactCauchy0Minus`,
  `Papers.arxiv_2303_13693.exactCauchy0Minus_def`,
  `Papers.arxiv_2303_13693.tendsto_exactCauchy0_plus`,
  `Papers.arxiv_2303_13693.tendsto_exactCauchy0_minus`,
  `Papers.arxiv_2303_13693.exactSol0`, `Papers.arxiv_2303_13693.exactSol0_def`,
  `Papers.arxiv_2303_13693.exactRhs0`, `Papers.arxiv_2303_13693.exactRhs0_def`,
  `Papers.arxiv_2303_13693.exactCauchy0_jump_sub`,
  `Papers.arxiv_2303_13693.exactCauchy0_jump_add`,
  `Papers.arxiv_2303_13693.finiteHilbertApply_exactSol0`,
  `Papers.arxiv_2303_13693.exactSol0_satisfies_sie`.

## Source correspondence

- `Conv1D-v2.tex` (`arXiv:2303.13693v2`), Section 2.3: Example 1 (`w_0, u_0, f_0`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal Real Interval
open Complex MeasureTheory Set Filter Topology Bornology

namespace Papers.arxiv_2303_13693

/-- Branch-cut analytic function $w_0(z) = \log\frac{z - a}{z - b}$ from Section 2.3. -/
@[expose] def exactCauchy0 (a b : ℝ) (z : ℂ) : ℂ :=
  Complex.log ((z - a) / (z - b))

/-- Unfolding lemma for `exactCauchy0`. -/
theorem exactCauchy0_def (a b : ℝ) (z : ℂ) :
    exactCauchy0 a b z = Complex.log ((z - a) / (z - b)) :=
  rfl

/-- Holomorphicity of $w_0(z) = \log\frac{z - a}{z - b}$ on $\mathbb{C} \setminus [a, b]$. -/
theorem differentiableOn_exactCauchy0 {a b : ℝ} (hab : a ≤ b) :
    DifferentiableOn ℂ (exactCauchy0 a b) (Complex.ofReal '' Icc a b)ᶜ := by
  intro z hz
  have hzb : z - b ≠ 0 := fun h0 ↦ hz ⟨b, right_mem_Icc.mpr hab, (sub_eq_zero.mp h0).symm⟩
  have hquot : DifferentiableAt ℂ (fun w : ℂ ↦ (w - a) / (w - b)) z :=
    ((differentiableAt_id.sub (differentiableAt_const _)).div
      (differentiableAt_id.sub (differentiableAt_const _)) hzb)
  exact (hquot.clog (mobius_mem_slitPlane hab hz)).differentiableWithinAt

/-- Möbius expansion $\frac{z - a}{z - b} = 1 + \frac{b - a}{z - b}$ with large-$|z|$ decay
estimates for $\|z\| \ge 4(|a| + |b| + 1)$. -/
theorem mobius_one_add_bound {a b : ℝ} {z : ℂ} (hz : 4 * (|a| + |b| + 1) ≤ ‖z‖) :
    let w : ℂ := ((b - a : ℝ) : ℂ) / (z - b)
    (z - a) / (z - b) = 1 + w ∧ ‖w‖ ≤ 3 * |b - a| * ‖z‖⁻¹ ∧ ‖w‖ ≤ 1 / 2 ∧ 1 + w ≠ 0 := by
  have hz_pos : 0 < ‖z‖ := by linarith [abs_nonneg a, abs_nonneg b]
  have hzb_lower : ‖z‖ / 2 ≤ ‖z - b‖ := by
    have hb_le : (|b| : ℝ) ≤ ‖z‖ / 2 := by linarith [abs_nonneg a]
    have htri : ‖z‖ - ‖(b : ℂ)‖ ≤ ‖z - b‖ := norm_sub_norm_le z (b : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at htri
    linarith
  have hzb_ne : z - b ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  set w : ℂ := ((b - a : ℝ) : ℂ) / (z - b)
  have hquot : (z - a) / (z - b) = 1 + w := by
    dsimp [w]; field_simp [hzb_ne]; push_cast; ring
  have hw_norm_inv : ‖w‖ ≤ 2 * |b - a| * ‖z‖⁻¹ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (by linarith)]
    calc |b - a| = (2 * |b - a| * ‖z‖⁻¹) * (‖z‖ / 2) := by
          field_simp [hz_pos.ne']
      _ ≤ (2 * |b - a| * ‖z‖⁻¹) * ‖z - b‖ :=
          mul_le_mul_of_nonneg_left hzb_lower (by positivity)
  have hw_le3 : ‖w‖ ≤ 3 * |b - a| * ‖z‖⁻¹ :=
    hw_norm_inv.trans (by nlinarith [abs_nonneg (b - a), inv_nonneg.mpr hz_pos.le])
  have hw_half : ‖w‖ ≤ 1 / 2 := by
    have hba_le : |b - a| ≤ |b| + |a| := by
      simpa [sub_eq_add_neg, abs_neg] using abs_add_le b (-a)
    have h1 : 2 * |b - a| ≤ ‖z‖ / 2 := by linarith
    calc ‖w‖ ≤ 2 * |b - a| * ‖z‖⁻¹ := hw_norm_inv
      _ ≤ (‖z‖ / 2) * ‖z‖⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hz_pos.le)
      _ = 1 / 2 := by field_simp [hz_pos.ne']
  have h1w_ne : 1 + w ≠ 0 := by
    intro h0
    have hweq : w = -1 := eq_neg_of_add_eq_zero_right h0
    have := congrArg norm hweq
    rw [norm_neg, norm_one] at this
    linarith
  exact ⟨hquot, hw_le3, hw_half, h1w_ne⟩

/-- Asymptotic decay $w_0(z) = O(|z|^{-1})$ as $|z| \to \infty$ (Section 2.3). -/
theorem isBigO_exactCauchy0_inv (a b : ℝ) :
    exactCauchy0 a b =O[cobounded ℂ] fun z : ℂ ↦ ‖z‖⁻¹ := by
  refine Asymptotics.IsBigO.of_bound (3 * |b - a|) ?_
  filter_upwards [eventually_cobounded_le_norm (4 * (|a| + |b| + 1))] with z hz
  obtain ⟨hquot, _, hw_half, _⟩ := mobius_one_add_bound hz
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)), exactCauchy0_def, hquot]
  have hlog := Complex.norm_log_one_add_half_le_self hw_half
  have hz_pos : 0 < ‖z‖ := by linarith [abs_nonneg a, abs_nonneg b]
  have hnorm_w : ‖((b - a : ℝ) : ℂ) / (z - b)‖ ≤ 2 * |b - a| * ‖z‖⁻¹ := by
    have hzb_lower : ‖z‖ / 2 ≤ ‖z - b‖ := by
      have hb_le : (|b| : ℝ) ≤ ‖z‖ / 2 := by linarith [abs_nonneg a]
      have htri : ‖z‖ - ‖(b : ℂ)‖ ≤ ‖z - b‖ := norm_sub_norm_le z (b : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at htri
      linarith
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (by linarith)]
    calc |b - a| = (2 * |b - a| * ‖z‖⁻¹) * (‖z‖ / 2) := by field_simp [hz_pos.ne']
      _ ≤ (2 * |b - a| * ‖z‖⁻¹) * ‖z - b‖ :=
          mul_le_mul_of_nonneg_left hzb_lower (by positivity)
  calc ‖Complex.log (1 + ((b - a : ℝ) : ℂ) / (z - b))‖
      ≤ (3 / 2 : ℝ) * ‖((b - a : ℝ) : ℂ) / (z - b)‖ := hlog
    _ ≤ (3 / 2 : ℝ) * (2 * |b - a| * ‖z‖⁻¹) := by gcongr
    _ = 3 * |b - a| * ‖z‖⁻¹ := by ring

/-- Upper trace $w_{0,+}(x) = \log\frac{x - a}{b - x} - i\pi$ on $(a, b)$. -/
@[expose] def exactCauchy0Plus (a b x : ℝ) : ℂ :=
  (Real.log ((x - a) / (b - x)) : ℂ) - Complex.I * Real.pi

/-- Unfolding lemma for `exactCauchy0Plus`. -/
theorem exactCauchy0Plus_def (a b x : ℝ) :
    exactCauchy0Plus a b x = (Real.log ((x - a) / (b - x)) : ℂ) - Complex.I * Real.pi :=
  rfl

/-- Lower trace $w_{0,-}(x) = \log\frac{x - a}{b - x} + i\pi$ on $(a, b)$. -/
@[expose] def exactCauchy0Minus (a b x : ℝ) : ℂ :=
  (Real.log ((x - a) / (b - x)) : ℂ) + Complex.I * Real.pi

/-- Unfolding lemma for `exactCauchy0Minus`. -/
theorem exactCauchy0Minus_def (a b x : ℝ) :
    exactCauchy0Minus a b x = (Real.log ((x - a) / (b - x)) : ℂ) + Complex.I * Real.pi :=
  rfl

/-- Upper boundary limit $\lim_{\varepsilon \to 0^+} w_0(x + i\varepsilon) = w_{0,+}(x)$ on
$(a, b)$ (Section 2.3). -/
theorem tendsto_exactCauchy0_plus {a b x : ℝ} (hx : x ∈ Ioo a b) :
    Tendsto (fun ε : ℝ ↦ exactCauchy0 a b ((x : ℂ) + Complex.I * ε))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (exactCauchy0Plus a b x)) :=
  tendsto_mobius_log_plus hx

/-- Lower boundary limit $\lim_{\varepsilon \to 0^+} w_0(x - i\varepsilon) = w_{0,-}(x)$ on
$(a, b)$ (Section 2.3). -/
theorem tendsto_exactCauchy0_minus {a b x : ℝ} (hx : x ∈ Ioo a b) :
    Tendsto (fun ε : ℝ ↦ exactCauchy0 a b ((x : ℂ) - Complex.I * ε))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (exactCauchy0Minus a b x)) :=
  tendsto_mobius_log_minus hx

/-- Constant exact solution $u_0(x) = -2\pi i$ from Section 2.3. -/
@[expose] def exactSol0 (_a _b _x : ℝ) : ℂ :=
  -2 * Real.pi * Complex.I

/-- Unfolding lemma for `exactSol0`. -/
theorem exactSol0_def (a b x : ℝ) : exactSol0 a b x = -2 * Real.pi * Complex.I :=
  rfl

/-- Right-hand side $f_0(x) = -2\pi i \lambda - 2\log\frac{x - a}{b - x}$ corresponding to
$u_0$ in Section 2.3. -/
@[expose] def exactRhs0 (lam : ℂ) (a b x : ℝ) : ℂ :=
  -2 * Real.pi * Complex.I * lam - 2 * (Real.log ((x - a) / (b - x)) : ℂ)

/-- Unfolding lemma for `exactRhs0`. -/
theorem exactRhs0_def (lam : ℂ) (a b x : ℝ) :
    exactRhs0 lam a b x =
      -2 * Real.pi * Complex.I * lam - 2 * (Real.log ((x - a) / (b - x)) : ℂ) :=
  rfl

/-- Jump relation $w_{0,+}(x) - w_{0,-}(x) = u_0(x)$. -/
theorem exactCauchy0_jump_sub (a b x : ℝ) :
    exactCauchy0Plus a b x - exactCauchy0Minus a b x = exactSol0 a b x := by
  simp only [exactCauchy0Plus_def, exactCauchy0Minus_def, exactSol0_def]
  ring

/-- Average trace relation $w_{0,+}(x) + w_{0,-}(x) = 2\log\frac{x - a}{b - x}$. -/
theorem exactCauchy0_jump_add (a b x : ℝ) :
    exactCauchy0Plus a b x + exactCauchy0Minus a b x =
      2 * (Real.log ((x - a) / (b - x)) : ℂ) := by
  simp only [exactCauchy0Plus_def, exactCauchy0Minus_def]
  ring

/-- Pointwise finite Hilbert transform of $u_0(x) = -2\pi i$ on $(a, b)$:
$(A_\Omega u_0)(x) = 2\log\frac{x - a}{b - x}$. -/
theorem finiteHilbertApply_exactSol0 {a b x : ℝ} (hx : x ∈ Ioo a b) :
    finiteHilbertApply a b (exactSol0 a b) x = 2 * (Real.log ((x - a) / (b - x)) : ℂ) := by
  have hxa : 0 < x - a := sub_pos.mpr hx.1
  have hbx : 0 < b - x := sub_pos.mpr hx.2
  have hlim : Tendsto (fun ε : ℝ ↦
      (∫ y in a..(x - ε), exactSol0 a b y / ((y : ℂ) - x)) +
        (∫ y in (x + ε)..b, exactSol0 a b y / ((y : ℂ) - x)))
      (nhdsWithin 0 (Ioi 0))
      (𝓝 ((-2 * Real.pi * Complex.I) * (Real.log ((b - x) / (x - a)) : ℂ))) := by
    have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
        (∫ y in a..(x - ε), exactSol0 a b y / ((y : ℂ) - x)) +
          (∫ y in (x + ε)..b, exactSol0 a b y / ((y : ℂ) - x)) =
        (-2 * Real.pi * Complex.I) * (Real.log ((b - x) / (x - a)) : ℂ) := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min hxa hbx)] with ε hε
      have hε0 : 0 < ε := hε.1
      have hεxa : ε < x - a := lt_of_lt_of_le hε.2 (min_le_left _ _)
      have hεbx : ε < b - x := lt_of_lt_of_le hε.2 (min_le_right _ _)
      have hL : ∫ y in a..(x - ε), exactSol0 a b y / ((y : ℂ) - x) =
          (-2 * Real.pi * Complex.I) * ((Real.log ε - Real.log (x - a) : ℝ) : ℂ) := by
        simp only [exactSol0_def, div_eq_mul_inv, intervalIntegral.integral_const_mul]
        congr 1
        have hderiv : ∀ y ∈ uIcc a (x - ε),
            HasDerivAt (fun t : ℝ ↦ (Real.log (x - t) : ℂ)) (((y : ℂ) - x)⁻¹) y := by
          intro y hy
          rw [uIcc_of_le (by linarith)] at hy
          have hxt : 0 < x - y := by linarith [hy.2]
          have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (x - t)) (-1 / (x - y)) y := by
            simpa using ((hasDerivAt_id' y).const_sub x).log hxt.ne'
          convert hd1.ofReal_comp using 1
          have hne : (y : ℂ) - x ≠ 0 := by exact_mod_cast (show y - x ≠ 0 by linarith [hy.2])
          have hne' : (x : ℂ) - y ≠ 0 := by exact_mod_cast hxt.ne'
          push_cast; field_simp [hne, hne']; ring
        have hint : IntervalIntegrable (fun y : ℝ ↦ ((y : ℂ) - x)⁻¹) volume a (x - ε) := by
          refine ContinuousOn.intervalIntegrable ?_
          intro y hy
          rw [uIcc_of_le (by linarith)] at hy
          have hne : (y : ℂ) - x ≠ 0 := by exact_mod_cast (show y - x ≠ 0 by linarith [hy.2])
          exact ((Complex.continuous_ofReal.sub continuous_const).continuousAt.inv₀
            hne).continuousWithinAt
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
        simp only [sub_sub_cancel, ← Complex.ofReal_sub]
      have hR : ∫ y in (x + ε)..b, exactSol0 a b y / ((y : ℂ) - x) =
          (-2 * Real.pi * Complex.I) * ((Real.log (b - x) - Real.log ε : ℝ) : ℂ) := by
        simp only [exactSol0_def, div_eq_mul_inv, intervalIntegral.integral_const_mul]
        congr 1
        have hderiv : ∀ y ∈ uIcc (x + ε) b,
            HasDerivAt (fun t : ℝ ↦ (Real.log (t - x) : ℂ)) (((y : ℂ) - x)⁻¹) y := by
          intro y hy
          rw [uIcc_of_le (by linarith)] at hy
          have htx : 0 < y - x := by linarith [hy.1]
          have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (t - x)) (1 / (y - x)) y := by
            simpa using ((hasDerivAt_id' y).sub_const x).log htx.ne'
          convert hd1.ofReal_comp using 1
          have hne : (y : ℂ) - x ≠ 0 := by exact_mod_cast htx.ne'
          push_cast; field_simp [hne]
        have hint : IntervalIntegrable (fun y : ℝ ↦ ((y : ℂ) - x)⁻¹) volume (x + ε) b := by
          refine ContinuousOn.intervalIntegrable ?_
          intro y hy
          rw [uIcc_of_le (by linarith)] at hy
          have hne : (y : ℂ) - x ≠ 0 := by exact_mod_cast (show y - x ≠ 0 by linarith [hy.1])
          exact ((Complex.continuous_ofReal.sub continuous_const).continuousAt.inv₀
            hne).continuousWithinAt
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
        simp only [add_sub_cancel_left, ← Complex.ofReal_sub]
      rw [hL, hR, ← mul_add, ← Complex.ofReal_add]
      congr 2
      rw [Real.log_div hbx.ne' hxa.ne']
      ring
    exact tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hev)
  rw [finiteHilbertApply_def, cauchyPV_def, hlim.limUnder_eq,
    Real.log_div hbx.ne' hxa.ne', Real.log_div hxa.ne' hbx.ne']
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [Complex.I_ne_zero, hpi]
  ring

/-- Exact solution verification for Example 1: $(\lambda I - A_\Omega) u_0 = f_0$ on $(a, b)$. -/
theorem exactSol0_satisfies_sie (lam : ℂ) {a b x : ℝ} (hx : x ∈ Ioo a b) :
    lam * exactSol0 a b x - finiteHilbertApply a b (exactSol0 a b) x = exactRhs0 lam a b x := by
  rw [finiteHilbertApply_exactSol0 hx]
  simp only [exactSol0_def, exactRhs0_def]
  ring

end Papers.arxiv_2303_13693
