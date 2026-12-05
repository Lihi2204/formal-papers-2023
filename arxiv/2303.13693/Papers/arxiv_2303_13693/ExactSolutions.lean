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
public import Papers.arxiv_2303_13693.ExactSolutionsLog
public import Papers.arxiv_2303_13693.ExactSolutionsSqrt
public import Papers.arxiv_2303_13693.LpSpectrumPV

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Exact Analytic Solutions and Cauchy Integrals (Section 2.3)

This module completes Section 2.3 (, Eq. `\eqref{E:jump}`) of Martin Costabel's
*Convergence of a simple discretization of the finite Hilbert transformation*
(`arXiv:2303.13693v2`), re-exporting Examples 1 (`ExactSolutionsLog.lean`) and 2
(`ExactSolutionsSqrt.lean`) together with `CauchyIntegral.lean` and `LpSpectrumPV.lean`, and
formalizing Example 3:

- **Example 3 (`exactCauchy2`, `exactSol2`, `exactHilbertSol2`, `exactRhs2`)**:
  power-law branch-cut function $w_2(z) = \left(\frac{z - a}{z - b}\right)^\alpha - 1$,
  holomorphicity on $\mathbb{C} \setminus [a, b]$ (`differentiableOn_exactCauchy2`),
  $O(|z|^{-1})$ decay at infinity (`isBigO_exactCauchy2_inv`), boundary traces
  (`tendsto_exactCauchy2_plus`, `tendsto_exactCauchy2_minus`), $L^2(a, b)$ membership for
  $\alpha \in (-1/2, 1/2)$ (`memLp_exactSol2_two`), pointwise finite Hilbert transform for
  $-1 < \mathrm{Re}\,\alpha < 1$ (`tendsto_cauchyPV_exactSol2_of_re_pos`,
  `finiteHilbertApply_exactSol2`, `exactSol2_satisfies_sie`), and constant right-hand side
  $f_2 \equiv 2$ when $\lambda = i \cot(\pi\alpha)$ (`exactRhs2_eq_two_of_eq_I_mul_cot`).

## Main declarations

- `Papers.arxiv_2303_13693.exactCauchy2`, `Papers.arxiv_2303_13693.exactCauchy2_def`,
  `Papers.arxiv_2303_13693.differentiableOn_exactCauchy2`,
  `Papers.arxiv_2303_13693.isBigO_exactCauchy2_inv`,
  `Papers.arxiv_2303_13693.exactCauchy2Plus`, `Papers.arxiv_2303_13693.exactCauchy2Plus_def`,
  `Papers.arxiv_2303_13693.exactCauchy2Minus`,
  `Papers.arxiv_2303_13693.exactCauchy2Minus_def`,
  `Papers.arxiv_2303_13693.tendsto_exactCauchy2_plus`,
  `Papers.arxiv_2303_13693.tendsto_exactCauchy2_minus`,
  `Papers.arxiv_2303_13693.exactSol2`, `Papers.arxiv_2303_13693.exactSol2_def`,
  `Papers.arxiv_2303_13693.exactHilbertSol2`,
  `Papers.arxiv_2303_13693.exactHilbertSol2_def`,
  `Papers.arxiv_2303_13693.exactRhs2`, `Papers.arxiv_2303_13693.exactRhs2_def`,
  `Papers.arxiv_2303_13693.exactCauchy2_jump_sub`,
  `Papers.arxiv_2303_13693.exactCauchy2_jump_add`,
  `Papers.arxiv_2303_13693.memLp_exactSol2_two`,
  `Papers.arxiv_2303_13693.exactRhs2_eq_two_of_eq_I_mul_cot`,
  `Papers.arxiv_2303_13693.integral_Ioo_lpEigenfun_one_sub`,
  `Papers.arxiv_2303_13693.tendsto_cauchyPV_exactSol2_of_re_pos`,
  `Papers.arxiv_2303_13693.finiteHilbertApply_exactSol2`,
  `Papers.arxiv_2303_13693.exactSol2_satisfies_sie`.

## Source correspondence

- `Conv1D-v2.tex` (`arXiv:2303.13693v2`), Section 2.3
  (, Eq. `\eqref{E:jump}`): Example 3 (`w_2, u_2, f_2`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal Real Interval
open Complex MeasureTheory Set Filter Topology Bornology

namespace Papers.arxiv_2303_13693

/-! ### 1. Example 3: Power-Law Branch Cut ($w_2, u_2, f_2$) -/

/-- Power-law branch-cut analytic function $w_2(z) = \left(\frac{z - a}{z - b}\right)^\alpha - 1$
from Section 2.3. -/
@[expose] def exactCauchy2 (a b : ℝ) (α : ℂ) (z : ℂ) : ℂ :=
  ((z - a) / (z - b)) ^ α - 1

/-- Unfolding lemma for `exactCauchy2`. -/
theorem exactCauchy2_def (a b : ℝ) (α : ℂ) (z : ℂ) :
    exactCauchy2 a b α z = ((z - a) / (z - b)) ^ α - 1 :=
  rfl

/-- Holomorphicity of $w_2(z) = \left(\frac{z - a}{z - b}\right)^\alpha - 1$ on
$\mathbb{C} \setminus [a, b]$. -/
theorem differentiableOn_exactCauchy2 {a b : ℝ} (hab : a ≤ b) (α : ℂ) :
    DifferentiableOn ℂ (exactCauchy2 a b α) (Complex.ofReal '' Icc a b)ᶜ := by
  intro z hz
  have hzb : z - b ≠ 0 := fun h0 ↦ hz ⟨b, right_mem_Icc.mpr hab, (sub_eq_zero.mp h0).symm⟩
  have hquot : DifferentiableAt ℂ (fun w : ℂ ↦ (w - a) / (w - b)) z :=
    ((differentiableAt_id.sub (differentiableAt_const _)).div
      (differentiableAt_id.sub (differentiableAt_const _)) hzb)
  have hpow : DifferentiableAt ℂ (fun w : ℂ ↦ ((w - a) / (w - b)) ^ α) z :=
    DifferentiableAt.cpow_const hquot (mobius_mem_slitPlane hab hz)
  exact (hpow.sub (differentiableAt_const _)).differentiableWithinAt

/-- Asymptotic decay $w_2(z) = O(|z|^{-1})$ as $|z| \to \infty$ (Section 2.3). -/
theorem isBigO_exactCauchy2_inv (a b : ℝ) (α : ℂ) :
    exactCauchy2 a b α =O[cobounded ℂ] fun z : ℂ ↦ ‖z‖⁻¹ := by
  set C : ℝ := 3 * |b - a| * ‖α‖ * Real.exp (‖α‖ * (3 / 4))
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_cobounded_le_norm (4 * (|a| + |b| + 1))] with z hz
  obtain ⟨hquot, hw_le3, hw_half, h1w_ne⟩ := mobius_one_add_bound hz
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)), exactCauchy2_def, hquot,
    Complex.cpow_def_of_ne_zero h1w_ne]
  set L : ℂ := Complex.log (1 + ((b - a : ℝ) : ℂ) / (z - b))
  have hL_bd : ‖L‖ ≤ (3 / 2 : ℝ) * ‖((b - a : ℝ) : ℂ) / (z - b)‖ :=
    Complex.norm_log_one_add_half_le_self hw_half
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
  have hL_half : ‖L‖ ≤ 3 / 4 := hL_bd.trans (by linarith)
  have hL_inv : ‖L‖ ≤ 3 * |b - a| * ‖z‖⁻¹ := hL_bd.trans (by linarith)
  have hexp_le := norm_complex_exp_sub_one_le (L * α)
  have hnorm_prod : ‖L * α‖ ≤ ‖α‖ * (3 / 4) := by
    rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hL_half (norm_nonneg _)
  calc ‖Complex.exp (L * α) - 1‖
      ≤ ‖L * α‖ * Real.exp ‖L * α‖ := hexp_le
    _ = ‖L‖ * ‖α‖ * Real.exp ‖L * α‖ := by rw [norm_mul]
    _ ≤ (3 * |b - a| * ‖z‖⁻¹) * ‖α‖ * Real.exp (‖α‖ * (3 / 4)) := by
        gcongr
    _ = C * ‖z‖⁻¹ := by simp only [C]; ring

/-- Upper trace $w_{2,+}(x) = (x - a)^\alpha (b - x)^{-\alpha} e^{-i\pi\alpha} - 1$ on $(a, b)$. -/
@[expose] def exactCauchy2Plus (a b : ℝ) (α : ℂ) (x : ℝ) : ℂ :=
  ((x - a : ℝ) : ℂ) ^ α * ((b - x : ℝ) : ℂ) ^ (-α) * Complex.exp (-Complex.I * Real.pi * α) - 1

/-- Unfolding lemma for `exactCauchy2Plus`. -/
theorem exactCauchy2Plus_def (a b : ℝ) (α : ℂ) (x : ℝ) :
    exactCauchy2Plus a b α x =
      ((x - a : ℝ) : ℂ) ^ α * ((b - x : ℝ) : ℂ) ^ (-α) *
        Complex.exp (-Complex.I * Real.pi * α) - 1 :=
  rfl

/-- Lower trace $w_{2,-}(x) = (x - a)^\alpha (b - x)^{-\alpha} e^{i\pi\alpha} - 1$ on $(a, b)$. -/
@[expose] def exactCauchy2Minus (a b : ℝ) (α : ℂ) (x : ℝ) : ℂ :=
  ((x - a : ℝ) : ℂ) ^ α * ((b - x : ℝ) : ℂ) ^ (-α) * Complex.exp (Complex.I * Real.pi * α) - 1

/-- Unfolding lemma for `exactCauchy2Minus`. -/
theorem exactCauchy2Minus_def (a b : ℝ) (α : ℂ) (x : ℝ) :
    exactCauchy2Minus a b α x =
      ((x - a : ℝ) : ℂ) ^ α * ((b - x : ℝ) : ℂ) ^ (-α) *
        Complex.exp (Complex.I * Real.pi * α) - 1 :=
  rfl

/-- Power-law exact solution $u_2(x) = -2i\sin(\pi\alpha)\left(\frac{x - a}{b - x}\right)^\alpha$
from Section 2.3. -/
@[expose] def exactSol2 (a b : ℝ) (α : ℂ) (x : ℝ) : ℂ :=
  -2 * Complex.I * Complex.sin (Real.pi * α) * (((x - a) / (b - x) : ℝ) : ℂ) ^ α

/-- Unfolding lemma for `exactSol2`. -/
theorem exactSol2_def (a b : ℝ) (α : ℂ) (x : ℝ) :
    exactSol2 a b α x =
      -2 * Complex.I * Complex.sin (Real.pi * α) * (((x - a) / (b - x) : ℝ) : ℂ) ^ α :=
  rfl

/-- Exact finite Hilbert transform $A_\Omega u_2(x) =
2\cos(\pi\alpha)\left(\frac{x - a}{b - x}\right)^\alpha - 2$ from Section 2.3. -/
@[expose] def exactHilbertSol2 (a b : ℝ) (α : ℂ) (x : ℝ) : ℂ :=
  2 * Complex.cos (Real.pi * α) * (((x - a) / (b - x) : ℝ) : ℂ) ^ α - 2

/-- Unfolding lemma for `exactHilbertSol2`. -/
theorem exactHilbertSol2_def (a b : ℝ) (α : ℂ) (x : ℝ) :
    exactHilbertSol2 a b α x =
      2 * Complex.cos (Real.pi * α) * (((x - a) / (b - x) : ℝ) : ℂ) ^ α - 2 :=
  rfl

/-- Right-hand side $f_2 = \lambda u_2 - A_\Omega u_2$ corresponding to $u_2$ in Section 2.3. -/
@[expose] def exactRhs2 (lam : ℂ) (a b : ℝ) (α : ℂ) (x : ℝ) : ℂ :=
  lam * exactSol2 a b α x - exactHilbertSol2 a b α x

/-- Unfolding lemma for `exactRhs2`. -/
theorem exactRhs2_def (lam : ℂ) (a b : ℝ) (α : ℂ) (x : ℝ) :
    exactRhs2 lam a b α x = lam * exactSol2 a b α x - exactHilbertSol2 a b α x :=
  rfl

private lemma ofReal_div_cpow_eq {a b x : ℝ} (hx : x ∈ Ioo a b) (α : ℂ) :
    (((x - a) / (b - x) : ℝ) : ℂ) ^ α =
      ((x - a : ℝ) : ℂ) ^ α * ((b - x : ℝ) : ℂ) ^ (-α) := by
  have hxa : 0 < x - a := sub_pos.mpr hx.1
  have hbx : 0 < b - x := sub_pos.mpr hx.2
  have hpos : 0 < (x - a) / (b - x) := div_pos hxa hbx
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hxa.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hbx.ne'),
    ← Complex.exp_add, ← Complex.ofReal_log hpos.le, ← Complex.ofReal_log hxa.le,
    ← Complex.ofReal_log hbx.le, Real.log_div hxa.ne' hbx.ne']
  congr 1; push_cast; ring

/-- Upper boundary limit $\lim_{\varepsilon \to 0^+} w_2(x + i\varepsilon) = w_{2,+}(x)$ on
$(a, b)$ (Section 2.3). -/
theorem tendsto_exactCauchy2_plus {a b x : ℝ} (hx : x ∈ Ioo a b) (α : ℂ) :
    Tendsto (fun ε : ℝ ↦ exactCauchy2 a b α ((x : ℂ) + Complex.I * ε))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (exactCauchy2Plus a b α x)) := by
  have hab : a < b := hx.1.trans hx.2
  have hxa : 0 < x - a := sub_pos.mpr hx.1
  have hbx : 0 < b - x := sub_pos.mpr hx.2
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
      exactCauchy2 a b α ((x : ℂ) + Complex.I * ε) =
        Complex.exp (Complex.log (((x : ℂ) + Complex.I * ε - a) /
          ((x : ℂ) + Complex.I * ε - b)) * α) - 1 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    set z : ℂ := (x : ℂ) + Complex.I * ε
    have hz_not : z ∉ Complex.ofReal '' Icc a b := by
      rintro ⟨y, _, hy⟩
      have him := congrArg Complex.im hy
      simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, zero_add, zero_mul, one_mul] at him
      linarith
    have hne := (Complex.mem_slitPlane_iff_arg.mp (mobius_mem_slitPlane hab.le hz_not)).2
    rw [exactCauchy2_def, Complex.cpow_def_of_ne_zero hne]
  have hlim : Tendsto (fun ε : ℝ ↦
        Complex.exp (Complex.log (((x : ℂ) + Complex.I * ε - a) /
          ((x : ℂ) + Complex.I * ε - b)) * α) - 1)
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (Complex.exp (((Real.log ((x - a) / (b - x)) : ℂ) - Complex.I * Real.pi) * α) - 1)) :=
    (Complex.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_mobius_log_plus hx).mul tendsto_const_nhds)).sub tendsto_const_nhds
  have hval : Complex.exp (((Real.log ((x - a) / (b - x)) : ℂ) - Complex.I * Real.pi) * α) - 1 =
      exactCauchy2Plus a b α x := by
    have hpos : 0 < (x - a) / (b - x) := div_pos hxa hbx
    rw [exactCauchy2Plus_def, ← ofReal_div_cpow_eq hx,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
      ← Complex.exp_add, ← Complex.ofReal_log hpos.le]
    congr 2; ring
  rw [hval] at hlim
  exact hlim.congr' (Filter.EventuallyEq.symm hev)

/-- Lower boundary limit $\lim_{\varepsilon \to 0^+} w_2(x - i\varepsilon) = w_{2,-}(x)$ on
$(a, b)$ (Section 2.3). -/
theorem tendsto_exactCauchy2_minus {a b x : ℝ} (hx : x ∈ Ioo a b) (α : ℂ) :
    Tendsto (fun ε : ℝ ↦ exactCauchy2 a b α ((x : ℂ) - Complex.I * ε))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (exactCauchy2Minus a b α x)) := by
  have hab : a < b := hx.1.trans hx.2
  have hxa : 0 < x - a := sub_pos.mpr hx.1
  have hbx : 0 < b - x := sub_pos.mpr hx.2
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
      exactCauchy2 a b α ((x : ℂ) - Complex.I * ε) =
        Complex.exp (Complex.log (((x : ℂ) - Complex.I * ε - a) /
          ((x : ℂ) - Complex.I * ε - b)) * α) - 1 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    set z : ℂ := (x : ℂ) - Complex.I * ε
    have hz_not : z ∉ Complex.ofReal '' Icc a b := by
      rintro ⟨y, _, hy⟩
      have him := congrArg Complex.im hy
      simp only [z, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, zero_sub, zero_mul, one_mul] at him
      linarith
    have hne := (Complex.mem_slitPlane_iff_arg.mp (mobius_mem_slitPlane hab.le hz_not)).2
    rw [exactCauchy2_def, Complex.cpow_def_of_ne_zero hne]
  have hlim : Tendsto (fun ε : ℝ ↦
        Complex.exp (Complex.log (((x : ℂ) - Complex.I * ε - a) /
          ((x : ℂ) - Complex.I * ε - b)) * α) - 1)
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (Complex.exp (((Real.log ((x - a) / (b - x)) : ℂ) + Complex.I * Real.pi) * α) - 1)) :=
    (Complex.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_mobius_log_minus hx).mul tendsto_const_nhds)).sub tendsto_const_nhds
  have hval : Complex.exp (((Real.log ((x - a) / (b - x)) : ℂ) + Complex.I * Real.pi) * α) - 1 =
      exactCauchy2Minus a b α x := by
    have hpos : 0 < (x - a) / (b - x) := div_pos hxa hbx
    rw [exactCauchy2Minus_def, ← ofReal_div_cpow_eq hx,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
      ← Complex.exp_add, ← Complex.ofReal_log hpos.le]
    congr 2; ring
  rw [hval] at hlim
  exact hlim.congr' (Filter.EventuallyEq.symm hev)

/-- Jump relation $w_{2,+}(x) - w_{2,-}(x) = u_2(x)$ on $(a, b)$. -/
theorem exactCauchy2_jump_sub {a b x : ℝ} (hx : x ∈ Ioo a b) (α : ℂ) :
    exactCauchy2Plus a b α x - exactCauchy2Minus a b α x = exactSol2 a b α x := by
  simp only [exactCauchy2Plus_def, exactCauchy2Minus_def, exactSol2_def, ofReal_div_cpow_eq hx]
  have hsin : Complex.exp (-Complex.I * Real.pi * α) - Complex.exp (Complex.I * Real.pi * α) =
      -2 * Complex.I * Complex.sin (Real.pi * α) := by
    rw [Complex.sin]
    have h1 : (Real.pi : ℂ) * α * Complex.I = Complex.I * Real.pi * α := by ring
    have h2 : -((Real.pi : ℂ) * α) * Complex.I = -Complex.I * Real.pi * α := by ring
    rw [h1, h2]; field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  linear_combination ((x - a : ℝ) : ℂ) ^ α * ((b - x : ℝ) : ℂ) ^ (-α) * hsin

/-- Average trace relation $w_{2,+}(x) + w_{2,-}(x) = A_\Omega u_2(x)$ on $(a, b)$. -/
theorem exactCauchy2_jump_add {a b x : ℝ} (hx : x ∈ Ioo a b) (α : ℂ) :
    exactCauchy2Plus a b α x + exactCauchy2Minus a b α x = exactHilbertSol2 a b α x := by
  simp only [exactCauchy2Plus_def, exactCauchy2Minus_def, exactHilbertSol2_def,
    ofReal_div_cpow_eq hx]
  have hcos : Complex.exp (-Complex.I * Real.pi * α) + Complex.exp (Complex.I * Real.pi * α) =
      2 * Complex.cos (Real.pi * α) := by
    rw [Complex.cos]
    have h1 : (Real.pi : ℂ) * α * Complex.I = Complex.I * Real.pi * α := by ring
    have h2 : -((Real.pi : ℂ) * α) * Complex.I = -Complex.I * Real.pi * α := by ring
    rw [h1, h2]; ring
  linear_combination ((x - a : ℝ) : ℂ) ^ α * ((b - x : ℝ) : ℂ) ^ (-α) * hcos

/-- Square-integrability of $u_2$ on $(a, b)$ for $\alpha \in (-1/2, 1/2)$ (Section 2.3). -/
theorem memLp_exactSol2_two {a b : ℝ} (hab : a < b) {α : ℝ} (hα1 : -1 / 2 < α) (hα2 : α < 1 / 2) :
    MemLp (exactSol2 a b α) 2 (volume.restrict (Ioo a b)) := by
  have hp_ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hmeas : AEStronglyMeasurable (exactSol2 a b α) (volume.restrict (Ioo a b)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    intro x hx
    have hpow : ContinuousAt (fun t : ℝ ↦ (((t - a) / (b - t) : ℝ) : ℂ) ^ (α : ℂ)) x := by
      have hpos : 0 < (x - a) / (b - x) := div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
      have hd : DifferentiableAt ℂ (fun w : ℂ ↦ ((w - a) / (b - w)) ^ (α : ℂ)) (x : ℂ) :=
        DifferentiableAt.cpow_const
          ((differentiableAt_id.sub (differentiableAt_const _)).div
            ((differentiableAt_const _).sub differentiableAt_id)
            (by exact_mod_cast (sub_pos.mpr hx.2).ne'))
          (Complex.mem_slitPlane_iff.mpr (Or.inl (by exact_mod_cast hpos)))
      have hcomp := hd.continuousAt.comp Complex.continuous_ofReal.continuousAt
      convert hcomp using 2 with t
      push_cast; rfl
    exact (continuousAt_const.mul hpow).continuousWithinAt
  rw [← integrable_norm_rpow_iff hmeas hp_ne0 hp_top]
  change IntegrableOn (fun x : ℝ ↦ ‖exactSol2 a b α x‖ ^ (2 : ℝ)) (Ioo a b)
  set m : ℝ := (a + b) / 2
  have ham : a < m := by simp only [m]; linarith
  have hmb : m < b := by simp only [m]; linarith
  rw [(Ioo_union_Ico_eq_Ioo ham hmb.le).symm, integrableOn_union]
  set C0 : ℝ := ‖-2 * Complex.I * Complex.sin (Real.pi * α)‖ ^ (2 : ℝ)
  have hC0_nn : 0 ≤ C0 := Real.rpow_nonneg (norm_nonneg _) _
  have hnorm_formula : ∀ x ∈ Ioo a b,
      ‖exactSol2 a b α x‖ ^ (2 : ℝ) = C0 * ((x - a) ^ (2 * α) * (b - x) ^ (-2 * α)) := by
    intro x hx
    have hpos : 0 < (x - a) / (b - x) := div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
    have hxa : 0 ≤ x - a := (sub_pos.mpr hx.1).le
    have hbx : 0 ≤ b - x := (sub_pos.mpr hx.2).le
    rw [exactSol2_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.ofReal_re,
      Real.mul_rpow (norm_nonneg _) (Real.rpow_nonneg hpos.le _), ← Real.rpow_mul hpos.le,
      Real.div_rpow hxa hbx, div_eq_mul_inv, ← Real.rpow_neg hbx]
    congr 1; congr 1 <;> ring_nf
  have hpowL : IntegrableOn (fun x : ℝ ↦ (x - a) ^ (2 * α)) (Ioo a m) := by
    have hmp : MeasurePreserving (fun u : ℝ ↦ u + a) volume volume :=
      measurePreserving_add_right volume a
    have hpre : (fun u : ℝ ↦ u + a) ⁻¹' Ioo a m = Ioo (0 : ℝ) (m - a) := by
      ext u; simp only [mem_preimage, mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [← hmp.integrableOn_comp_preimage (Homeomorph.addRight a).measurableEmbedding, hpre]
    have hcong : IntegrableOn (fun u : ℝ ↦ u ^ (2 * α)) (Ioo (0 : ℝ) (m - a)) ↔
        IntegrableOn (fun x : ℝ ↦ ((fun y : ℝ ↦ (y - a) ^ (2 * α)) ∘ fun u : ℝ ↦ u + a) x)
          (Ioo (0 : ℝ) (m - a)) :=
      integrableOn_congr_fun (fun u _ ↦ by simp) measurableSet_Ioo
    rw [← hcong, intervalIntegral.integrableOn_Ioo_rpow_iff (sub_pos.mpr ham)]; linarith
  have hpowR : IntegrableOn (fun x : ℝ ↦ (b - x) ^ (-2 * α)) (Ioo m b) := by
    have hmp : MeasurePreserving (fun u : ℝ ↦ b - u) volume volume :=
      Measure.measurePreserving_sub_left volume b
    have hpre : (fun u : ℝ ↦ b - u) ⁻¹' Ioo m b = Ioo (0 : ℝ) (b - m) := by
      ext u; simp only [mem_preimage, mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [← hmp.integrableOn_comp_preimage (Homeomorph.subLeft b).measurableEmbedding, hpre]
    have hcong : IntegrableOn (fun u : ℝ ↦ u ^ (-2 * α)) (Ioo (0 : ℝ) (b - m)) ↔
        IntegrableOn (fun x : ℝ ↦ ((fun y : ℝ ↦ (b - y) ^ (-2 * α)) ∘ fun u : ℝ ↦ b - u) x)
          (Ioo (0 : ℝ) (b - m)) :=
      integrableOn_congr_fun (fun u _ ↦ by simp) measurableSet_Ioo
    rw [← hcong, intervalIntegral.integrableOn_Ioo_rpow_iff (sub_pos.mpr hmb)]; linarith
  constructor
  · set CL : ℝ := C0 * max ((b - a) ^ (-2 * α)) ((b - m) ^ (-2 * α))
    refine (hpowL.const_mul CL).mono' ?_ ?_
    · exact (continuous_id.rpow_const (fun _ ↦ Or.inr (by norm_num))).comp_aestronglyMeasurable
        (hmeas.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hmb.le) le_rfl)).norm
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hxb : x < b := hx.2.trans hmb
      have hxa_nn : 0 ≤ (x - a) ^ (2 * α) := Real.rpow_nonneg (sub_pos.mpr hx.1).le _
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hnorm_formula x ⟨hx.1, hxb⟩]
      have hbound : (b - x) ^ (-2 * α) ≤ max ((b - a) ^ (-2 * α)) ((b - m) ^ (-2 * α)) := by
        rcases le_total 0 (-2 * α) with hpow | hpow
        · exact (Real.rpow_le_rpow (sub_pos.mpr hxb).le (by linarith [hx.1]) hpow).trans
            (le_max_left _ _)
        · exact (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hmb) (by linarith [hx.2]) hpow).trans
            (le_max_right _ _)
      calc C0 * ((x - a) ^ (2 * α) * (b - x) ^ (-2 * α))
          ≤ C0 * ((x - a) ^ (2 * α) * max ((b - a) ^ (-2 * α)) ((b - m) ^ (-2 * α))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbound hxa_nn) hC0_nn
        _ = CL * (x - a) ^ (2 * α) := by simp only [CL]; ring
  · rw [integrableOn_Ico_iff_integrableOn_Ioo]
    set CR : ℝ := C0 * max ((b - a) ^ (2 * α)) ((m - a) ^ (2 * α))
    refine (hpowR.const_mul CR).mono' ?_ ?_
    · exact (continuous_id.rpow_const (fun _ ↦ Or.inr (by norm_num))).comp_aestronglyMeasurable
        (hmeas.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_left ham.le) le_rfl)).norm
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hax : a < x := ham.trans hx.1
      have hbx_nn : 0 ≤ (b - x) ^ (-2 * α) := Real.rpow_nonneg (sub_pos.mpr hx.2).le _
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hnorm_formula x ⟨hax, hx.2⟩]
      have hbound : (x - a) ^ (2 * α) ≤ max ((b - a) ^ (2 * α)) ((m - a) ^ (2 * α)) := by
        rcases le_total 0 (2 * α) with hpow | hpow
        · exact (Real.rpow_le_rpow (sub_pos.mpr hax).le (by linarith [hx.2]) hpow).trans
            (le_max_left _ _)
        · exact (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ham) (by linarith [hx.1]) hpow).trans
            (le_max_right _ _)
      calc C0 * ((x - a) ^ (2 * α) * (b - x) ^ (-2 * α))
          ≤ C0 * (max ((b - a) ^ (2 * α)) ((m - a) ^ (2 * α)) * (b - x) ^ (-2 * α)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbound hbx_nn) hC0_nn
        _ = CR * (b - x) ^ (-2 * α) := by simp only [CR]; ring

/-- When $\lambda = i\cot(\pi\alpha)$ (with $\sin(\pi\alpha) \ne 0$), the right-hand side
$f_2 = \lambda u_2 - A_\Omega u_2$ reduces to the constant function $2$ (Section 2.3). -/
theorem exactRhs2_eq_two_of_eq_I_mul_cot {lam : ℂ} {a b : ℝ} {α : ℂ}
    (hsin : Complex.sin (Real.pi * α) ≠ 0)
    (hlam : lam = Complex.I * Complex.cot (Real.pi * α)) (x : ℝ) :
    exactRhs2 lam a b α x = 2 := by
  simp only [exactRhs2_def, exactSol2_def, exactHilbertSol2_def, hlam, Complex.cot_eq_cos_div_sin]
  have hprod : Complex.I * (Complex.cos (Real.pi * α) / Complex.sin (Real.pi * α)) *
      (-2 * Complex.I * Complex.sin (Real.pi * α)) = 2 * Complex.cos (Real.pi * α) := by
    field_simp [hsin]
    linear_combination -Complex.cos (Real.pi * α) * Complex.I_sq
  linear_combination (((x - a) / (b - x) : ℝ) : ℂ) ^ α * hprod

/-- Integrability and Beta reflection integral
$\int_a^b (y - a)^{\alpha - 1} (b - y)^{-\alpha}\,dy = \frac{\pi}{\sin(\pi\alpha)}$
for $0 < \mathrm{Re}\,\alpha < 1$. -/
theorem integral_Ioo_lpEigenfun_one_sub {a b : ℝ} (hab : a < b) {α : ℂ}
    (h0 : 0 < α.re) (h1 : α.re < 1) :
    IntegrableOn (lpEigenfun a b (1 - α)) (Ioo a b) volume ∧
      (∫ y in Ioo a b, lpEigenfun a b (1 - α) y) = Real.pi / Complex.sin (Real.pi * α) := by
  have hβ0 : 0 < (1 - α).re := by simp; linarith
  have hβ1 : (1 - α).re < 1 := by simp; linarith
  have hmem : MemLp (lpEigenfun a b (1 - α)) 1 (volume.restrict (Ioo a b)) :=
    (memLp_lpEigenfun_iff hab le_rfl ENNReal.one_ne_top (1 - α)).mpr
      (by simp only [ENNReal.toReal_one, div_one, sub_self]; exact ⟨hβ0, hβ1⟩)
  have hint : IntegrableOn (lpEigenfun a b (1 - α)) (Ioo a b) volume :=
    memLp_one_iff_integrable.mp hmem
  refine ⟨hint, ?_⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  let φ : ℝ → ℝ := fun t ↦ (a + b * t) / (1 + t)
  let φ' : ℝ → ℝ := fun t ↦ (b - a) / (1 + t) ^ 2
  have hφ_deriv : ∀ {t : ℝ}, 0 < t → HasDerivAt φ (φ' t) t := fun {t} ht ↦ by
    have h1t : 1 + t ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun s : ℝ ↦ a + b * s) b t := by
      simpa using ((hasDerivAt_id' t).const_mul b).const_add a
    have hd2 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id' t).const_add 1
    convert hd1.div hd2 h1t using 1
    dsimp [φ']; ring
  have hφ_mono : StrictMonoOn φ (Ici (0 : ℝ)) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    have hd1 : 0 < 1 + t₁ := by linarith [mem_Ici.mp ht₁]
    have hd2 : 0 < 1 + t₂ := by linarith [mem_Ici.mp ht₂]
    have hsub : φ t₂ - φ t₁ = (b - a) * (t₂ - t₁) / ((1 + t₁) * (1 + t₂)) := by
      dsimp [φ]; field_simp [hd1.ne', hd2.ne']; ring
    have hpos : 0 < φ t₂ - φ t₁ := by
      rw [hsub]
      exact div_pos (mul_pos hba (sub_pos.mpr hlt)) (mul_pos hd1 hd2)
    linarith
  have him : φ '' Ioi (0 : ℝ) = Ioo a b := by
    ext y; simp only [mem_image, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hd : 0 < 1 + t := by linarith
      constructor
      · rw [lt_div_iff₀ hd]; nlinarith
      · rw [div_lt_iff₀ hd]; nlinarith
    · rintro ⟨hay, hyb⟩
      have hby : 0 < b - y := sub_pos.mpr hyb
      refine ⟨(y - a) / (b - y), div_pos (sub_pos.mpr hay) hby, ?_⟩
      have hd : 1 + (y - a) / (b - y) = (b - a) / (b - y) := by field_simp [hby.ne']; ring
      dsimp [φ]; rw [hd]; field_simp [hby.ne', hba.ne']; ring
  rw [← him, MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
    measurableSet_Ioi
    (fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ (hφ_deriv ht).hasDerivWithinAt)
    ((hφ_mono.mono fun t (ht : t ∈ Ioi (0 : ℝ)) ↦
      (show 0 ≤ t by linarith [mem_Ioi.mp ht])).monotoneOn)]
  have hcongr : (∫ t in Ioi (0 : ℝ), φ' t • lpEigenfun a b (1 - α) (φ t)) =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) / (1 + (t : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have h1t : 0 < 1 + t := by linarith
    have hφa : φ t - a = (b - a) * t / (1 + t) := by dsimp [φ]; field_simp [h1t.ne']; ring
    have hbφ : b - φ t = (b - a) / (1 + t) := by dsimp [φ]; field_simp [h1t.ne']; ring
    have hexp1 : -(1 - α) = α - 1 := by ring
    have hexp2 : (1 - α) - 1 = -α := by ring
    have hpa : ((φ t - a : ℝ) : ℂ) ^ (-(1 - α)) =
        ((b - a : ℝ) : ℂ) ^ (α - 1) * (t : ℂ) ^ (α - 1) / ((1 + t : ℝ) : ℂ) ^ (α - 1) := by
      rw [hexp1, hφa, Complex.ofReal_div,
        Complex.div_cpow_ofReal_nonneg (mul_nonneg hba.le ht.le) h1t.le,
        Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hba.le ht.le]
    have hpb : ((b - φ t : ℝ) : ℂ) ^ ((1 - α) - 1) =
        ((b - a : ℝ) : ℂ) ^ (-α) / ((1 + t : ℝ) : ℂ) ^ (-α) := by
      rw [hexp2, hbφ, Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hba.le h1t.le]
    have hbaC : ((b - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hba.ne'
    have h1tC : ((1 + t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1t.ne'
    have hba_cpow : ((b - a : ℝ) : ℂ) ^ (α - 1) * ((b - a : ℝ) : ℂ) ^ (-α) =
        ((b - a : ℝ) : ℂ)⁻¹ := by
      rw [← Complex.cpow_add _ _ hbaC, show (α - 1) + -α = -1 by ring, Complex.cpow_neg_one]
    have h1t_cpow : ((1 + t : ℝ) : ℂ) ^ (α - 1) * ((1 + t : ℝ) : ℂ) ^ (-α) =
        ((1 + t : ℝ) : ℂ)⁻¹ := by
      rw [← Complex.cpow_add _ _ h1tC, show (α - 1) + -α = -1 by ring, Complex.cpow_neg_one]
    rw [Complex.real_smul, lpEigenfun_def, hpa, hpb]
    calc (φ' t : ℂ) * ((((b - a : ℝ) : ℂ) ^ (α - 1) * (t : ℂ) ^ (α - 1) /
            ((1 + t : ℝ) : ℂ) ^ (α - 1)) *
          (((b - a : ℝ) : ℂ) ^ (-α) / ((1 + t : ℝ) : ℂ) ^ (-α)))
        = (φ' t : ℂ) * (((((b - a : ℝ) : ℂ) ^ (α - 1) * ((b - a : ℝ) : ℂ) ^ (-α)) *
            (t : ℂ) ^ (α - 1)) /
            (((1 + t : ℝ) : ℂ) ^ (α - 1) * ((1 + t : ℝ) : ℂ) ^ (-α))) := by ring
      _ = (φ' t : ℂ) * ((((b - a : ℝ) : ℂ)⁻¹ * (t : ℂ) ^ (α - 1)) /
            ((1 + t : ℝ) : ℂ)⁻¹) := by rw [hba_cpow, h1t_cpow]
      _ = (t : ℂ) ^ (α - 1) / (1 + (t : ℂ)) := by
          have hbaC' : (b : ℂ) - a ≠ 0 := by exact_mod_cast hba.ne'
          have h1tC' : (1 : ℂ) + (t : ℂ) ≠ 0 := by exact_mod_cast h1t.ne'
          dsimp [φ']; push_cast; field_simp [hbaC', h1tC']
  rw [hcongr, integral_Ioi_rpow_div_one_add h0 h1]

/-- Principal-value limit for `exactSol2` when $0 < \mathrm{Re}\,\alpha < 1$ (Section 2.3):
$\mathrm{p.v.}\int_a^b \frac{u_2(y)}{y - x}\,dy = i\pi (A_\Omega u_2)(x)$. -/
theorem tendsto_cauchyPV_exactSol2_of_re_pos {a b x : ℝ} (hx : x ∈ Ioo a b) {α : ℂ}
    (h0 : 0 < α.re) (h1 : α.re < 1) :
    Tendsto (fun ε : ℝ ↦
      (∫ y in a..(x - ε), exactSol2 a b α y / ((y : ℂ) - x)) +
        (∫ y in (x + ε)..b, exactSol2 a b α y / ((y : ℂ) - x)))
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (Complex.I * Real.pi * exactHilbertSol2 a b α x)) := by
  have hab : a < b := hx.1.trans hx.2
  have hxa : 0 < x - a := sub_pos.mpr hx.1
  have hbx : 0 < b - x := sub_pos.mpr hx.2
  obtain ⟨hint_oo, hint_val⟩ := integral_Ioo_lpEigenfun_one_sub hab h0 h1
  set u : ℝ → ℂ := lpEigenfun a b (1 - α)
  have hint_ab : IntervalIntegrable u volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hint_oo
  have hlim_u : Tendsto (fun ε : ℝ ↦ (∫ y in a..(x - ε), u y) + ∫ y in (x + ε)..b, u y)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (Real.pi / Complex.sin (Real.pi * α))) := by
    have hint_icc : IntegrableOn u (Icc a b) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp hint_ab
    have hcont_prim : ContinuousOn (fun z : ℝ ↦ ∫ y in a..z, u y) (Icc a b) :=
      (intervalIntegral.continuousOn_primitive (μ := volume) hint_icc).congr
        fun z hz ↦ intervalIntegral.integral_of_le hz.1
    have hcont_x : ContinuousAt (fun z : ℝ ↦ ∫ y in a..z, u y) x :=
      hcont_prim.continuousAt (Icc_mem_nhds hx.1 hx.2)
    have hid : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hL : Tendsto (fun ε : ℝ ↦ ∫ y in a..(x - ε), u y)
        (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ y in a..x, u y)) :=
      hcont_x.tendsto.comp (by simpa using (tendsto_const_nhds (x := x)).sub hid)
    have hR : Tendsto (fun ε : ℝ ↦ ∫ y in (x + ε)..b, u y)
        (nhdsWithin 0 (Ioi 0)) (𝓝 ((∫ y in a..b, u y) - (∫ y in a..x, u y))) := by
      have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
          (∫ y in (x + ε)..b, u y) = (∫ y in a..b, u y) - ∫ y in a..(x + ε), u y := by
        filter_upwards [Ioo_mem_nhdsGT (lt_min hxa hbx)] with ε hε
        have hε2 : ε < b - x := lt_of_lt_of_le hε.2 (min_le_right _ _)
        have h1' : a ≤ x + ε := by linarith [hε.1]
        have h2' : x + ε ≤ b := by linarith
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hint_ab.mono_set
            (by rw [uIcc_of_le h1', uIcc_of_le hab.le]; exact Icc_subset_Icc_right h2'))
          (hint_ab.mono_set
            (by rw [uIcc_of_le h2', uIcc_of_le hab.le]; exact Icc_subset_Icc_left h1'))
        exact eq_sub_of_add_eq' hadd
      exact ((tendsto_const_nhds.sub (hcont_x.tendsto.comp
        (by simpa using (tendsto_const_nhds (x := x)).add hid))).congr'
        (Filter.EventuallyEq.symm hev))
    have hsum := hL.add hR
    have hval : (∫ y in a..x, u y) + ((∫ y in a..b, u y) - ∫ y in a..x, u y) =
        Real.pi / Complex.sin (Real.pi * α) := by
      rw [add_sub_cancel, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
        hint_val]
    rwa [hval] at hsum
  have hβ0 : 0 < (1 - α).re := by simp; linarith
  have hβ1 : (1 - α).re < 1 := by simp; linarith
  have hlim_pv : Tendsto (fun ε : ℝ ↦
        (∫ y in a..(x - ε), u y / ((y : ℂ) - x)) + ∫ y in (x + ε)..b, u y / ((y : ℂ) - x))
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (u x * (Real.pi * Complex.cot (Real.pi * (1 - α))))) :=
    tendsto_cauchyPV_lpEigenfun hab hβ0 hβ1 hx
  have hev_split : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
      (∫ y in a..(x - ε), exactSol2 a b α y / ((y : ℂ) - x)) +
        (∫ y in (x + ε)..b, exactSol2 a b α y / ((y : ℂ) - x)) =
      (-2 * Complex.I * Complex.sin (Real.pi * α)) *
        (((∫ y in a..(x - ε), u y) + ∫ y in (x + ε)..b, u y) +
          ((x : ℂ) - a) * ((∫ y in a..(x - ε), u y / ((y : ℂ) - x)) +
            ∫ y in (x + ε)..b, u y / ((y : ℂ) - x))) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hxa hbx)] with ε hε
    have hε1 : ε < x - a := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε2 : ε < b - x := lt_of_lt_of_le hε.2 (min_le_right _ _)
    have hid_fun : ∀ {y : ℝ}, y ∈ Ioo a b → y ≠ x →
        (((y - a) / (b - y) : ℝ) : ℂ) ^ α / ((y : ℂ) - x) =
          u y + ((x : ℂ) - a) * (u y / ((y : ℂ) - x)) := by
      intro y hy hyx
      have hya : 0 < y - a := sub_pos.mpr hy.1
      have hyaC : ((y - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hya.ne'
      have hyxC : (y : ℂ) - x ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hyx
      have hu_mul : ((y - a : ℝ) : ℂ) * u y = (((y - a) / (b - y) : ℝ) : ℂ) ^ α := by
        rw [ofReal_div_cpow_eq hy]
        dsimp [u]
        rw [lpEigenfun_def, show -(1 - α) = α - 1 by ring, show (1 - α) - 1 = -α by ring]
        have hpow1 : ((y - a : ℝ) : ℂ) ^ (1 : ℂ) * ((y - a : ℝ) : ℂ) ^ (α - 1) =
            ((y - a : ℝ) : ℂ) ^ α := by
          rw [← Complex.cpow_add _ _ hyaC, show (1 : ℂ) + (α - 1) = α by ring]
        rw [Complex.cpow_one] at hpow1
        calc ((y - a : ℝ) : ℂ) * (((y - a : ℝ) : ℂ) ^ (α - 1) * ((b - y : ℝ) : ℂ) ^ (-α))
            = (((y - a : ℝ) : ℂ) * ((y - a : ℝ) : ℂ) ^ (α - 1)) *
                ((b - y : ℝ) : ℂ) ^ (-α) := by ring
          _ = ((y - a : ℝ) : ℂ) ^ α * ((b - y : ℝ) : ℂ) ^ (-α) := by rw [hpow1]
      rw [← hu_mul]
      have hy_diff : ((y - a : ℝ) : ℂ) = ((y : ℂ) - x) + ((x : ℂ) - a) := by
        push_cast; ring
      rw [hy_diff]
      field_simp [hyxC]
    have hint_uL : IntervalIntegrable u volume a (x - ε) :=
      hint_ab.mono_set
        (by rw [uIcc_of_le (by linarith), uIcc_of_le hab.le]
            exact Icc_subset_Icc_right (by linarith [hε.1]))
    have hint_uR : IntervalIntegrable u volume (x + ε) b :=
      hint_ab.mono_set
        (by rw [uIcc_of_le (by linarith), uIcc_of_le hab.le]
            exact Icc_subset_Icc_left (by linarith [hε.1]))
    have hint_uvL : IntervalIntegrable (fun y : ℝ ↦ u y / ((y : ℂ) - x)) volume a (x - ε) := by
      rw [show (fun y : ℝ ↦ u y / ((y : ℂ) - x)) =
          fun y : ℝ ↦ u y * ((y : ℂ) - x)⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _]
      refine hint_uL.mul_continuousOn (ContinuousOn.inv₀
        (Complex.continuous_ofReal.sub continuous_const).continuousOn fun y hy ↦ ?_)
      rw [uIcc_of_le (by linarith)] at hy
      exact sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith [hy.2, hε.1]))
    have hint_uvR : IntervalIntegrable (fun y : ℝ ↦ u y / ((y : ℂ) - x)) volume (x + ε) b := by
      rw [show (fun y : ℝ ↦ u y / ((y : ℂ) - x)) =
          fun y : ℝ ↦ u y * ((y : ℂ) - x)⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _]
      refine hint_uR.mul_continuousOn (ContinuousOn.inv₀
        (Complex.continuous_ofReal.sub continuous_const).continuousOn fun y hy ↦ ?_)
      rw [uIcc_of_le (by linarith)] at hy
      exact sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith [hy.1, hε.1]))
    have hL : ∫ y in a..(x - ε), exactSol2 a b α y / ((y : ℂ) - x) =
        (-2 * Complex.I * Complex.sin (Real.pi * α)) *
          ((∫ y in a..(x - ε), u y) + ((x : ℂ) - a) * ∫ y in a..(x - ε), u y / ((y : ℂ) - x)) := by
      rw [← intervalIntegral.integral_const_mul ((x : ℂ) - a),
        ← intervalIntegral.integral_add hint_uL (hint_uvL.const_mul _),
        ← intervalIntegral.integral_const_mul (-2 * Complex.I * Complex.sin (Real.pi * α)),
        intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      have hy_oo : y ∈ Ioo a b := ⟨hy.1, by linarith [hy.2, hε.1, hx.2]⟩
      rw [exactSol2_def, mul_div_assoc, hid_fun hy_oo (by linarith [hy.2, hε.1])]
    have hR : ∫ y in (x + ε)..b, exactSol2 a b α y / ((y : ℂ) - x) =
        (-2 * Complex.I * Complex.sin (Real.pi * α)) *
          ((∫ y in (x + ε)..b, u y) + ((x : ℂ) - a) * ∫ y in (x + ε)..b, u y / ((y : ℂ) - x)) := by
      rw [← intervalIntegral.integral_const_mul ((x : ℂ) - a),
        ← intervalIntegral.integral_add hint_uR (hint_uvR.const_mul _),
        ← intervalIntegral.integral_const_mul (-2 * Complex.I * Complex.sin (Real.pi * α)),
        intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      have hy_oo : y ∈ Ioo a b := ⟨by linarith [hy.1, hε.1, hx.1], hy.2⟩
      rw [exactSol2_def, mul_div_assoc, hid_fun hy_oo (by linarith [hy.1, hε.1])]
    rw [hL, hR]; ring
  have hcomb := (hlim_u.add ((tendsto_const_nhds (x := (x : ℂ) - a)).mul hlim_pv)).const_mul
    (-2 * Complex.I * Complex.sin (Real.pi * α))
  have hfull := hcomb.congr' (Filter.EventuallyEq.symm hev_split)
  have hsin : Complex.sin (Real.pi * α) ≠ 0 := sin_pi_mul_ne_zero_of_re_Ioo h0 h1
  have hcot_sub : Complex.cot (Real.pi * (1 - α)) = -Complex.cot (Real.pi * α) := by
    rw [show (Real.pi : ℂ) * (1 - α) = Real.pi - Real.pi * α by ring, Complex.cot_eq_cos_div_sin,
      Complex.cos_pi_sub, Complex.sin_pi_sub, Complex.cot_eq_cos_div_sin, neg_div]
  have hxu : ((x : ℂ) - a) * u x = (((x - a) / (b - x) : ℝ) : ℂ) ^ α := by
    have hxaC : ((x - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxa.ne'
    rw [ofReal_div_cpow_eq hx]
    dsimp [u]
    rw [lpEigenfun_def, show -(1 - α) = α - 1 by ring, show (1 - α) - 1 = -α by ring]
    have hpow1 : ((x - a : ℝ) : ℂ) ^ (1 : ℂ) * ((x - a : ℝ) : ℂ) ^ (α - 1) =
        ((x - a : ℝ) : ℂ) ^ α := by
      rw [← Complex.cpow_add _ _ hxaC, show (1 : ℂ) + (α - 1) = α by ring]
    rw [Complex.cpow_one] at hpow1
    rw [← Complex.ofReal_sub x a]
    calc ((x - a : ℝ) : ℂ) * (((x - a : ℝ) : ℂ) ^ (α - 1) * ((b - x : ℝ) : ℂ) ^ (-α))
        = (((x - a : ℝ) : ℂ) * ((x - a : ℝ) : ℂ) ^ (α - 1)) * ((b - x : ℝ) : ℂ) ^ (-α) := by ring
      _ = ((x - a : ℝ) : ℂ) ^ α * ((b - x : ℝ) : ℂ) ^ (-α) := by rw [hpow1]
  have htarget : (-2 * Complex.I * Complex.sin (Real.pi * α)) *
      (Real.pi / Complex.sin (Real.pi * α) +
        ((x : ℂ) - a) * (u x * (Real.pi * Complex.cot (Real.pi * (1 - α))))) =
      Complex.I * Real.pi * exactHilbertSol2 a b α x := by
    rw [← mul_assoc ((x : ℂ) - a), hxu, hcot_sub, exactHilbertSol2_def, Complex.cot_eq_cos_div_sin]
    field_simp [hsin]
    ring
  rwa [htarget] at hfull

private lemma finiteHilbertApply_exactSol2_of_re_pos {a b x : ℝ} (hx : x ∈ Ioo a b) {α : ℂ}
    (h0 : 0 < α.re) (h1 : α.re < 1) :
    finiteHilbertApply a b (exactSol2 a b α) x = exactHilbertSol2 a b α x := by
  rw [finiteHilbertApply_def, cauchyPV_def,
    (tendsto_cauchyPV_exactSol2_of_re_pos hx h0 h1).limUnder_eq]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [Complex.I_ne_zero, hpi]

private lemma finiteHilbertApply_exactSol2_of_re_neg {a b x : ℝ} (hx : x ∈ Ioo a b) {α : ℂ}
    (h0 : -1 < α.re) (h1 : α.re < 0) :
    finiteHilbertApply a b (exactSol2 a b α) x = exactHilbertSol2 a b α x := by
  set x' : ℝ := a + b - x
  have hx' : x' ∈ Ioo a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hneg0 : 0 < (-α).re := by simp; linarith
  have hneg1 : (-α).re < 1 := by simp; linarith
  have hsym_sol : ∀ {y : ℝ}, y ∈ Ioo a b →
      exactSol2 a b α y = -exactSol2 a b (-α) (a + b - y) := by
    intro y hy
    have hpos1 : 0 < (y - a) / (b - y) := div_pos (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)
    have hpow : (((y - a) / (b - y) : ℝ) : ℂ) ^ α =
        ((((a + b - y) - a) / (b - (a + b - y)) : ℝ) : ℂ) ^ (-α) := by
      have hnum : a + b - y - a = b - y := by ring
      have hden : b - (a + b - y) = y - a := by ring
      have hinv : (a + b - y - a) / (b - (a + b - y)) = ((y - a) / (b - y))⁻¹ := by
        rw [hnum, hden, inv_div]
      have harg : (((y - a) / (b - y) : ℝ) : ℂ).arg ≠ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg hpos1.le]; exact Real.pi_ne_zero.symm
      rw [hinv, Complex.ofReal_inv, Complex.inv_cpow _ _ harg, Complex.cpow_neg, inv_inv]
    simp only [exactSol2_def, hpow, mul_neg, Complex.sin_neg]
    ring
  have hpv_eq : cauchyPV a b (exactSol2 a b α) x = cauchyPV a b (exactSol2 a b (-α)) x' := by
    rw [cauchyPV_def, cauchyPV_def]
    have hcongr : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
        (∫ y in a..(x - ε), exactSol2 a b α y / ((y : ℂ) - x)) +
          (∫ y in (x + ε)..b, exactSol2 a b α y / ((y : ℂ) - x)) =
        (∫ t in a..(x' - ε), exactSol2 a b (-α) t / ((t : ℂ) - x')) +
          (∫ t in (x' + ε)..b, exactSol2 a b (-α) t / ((t : ℂ) - x')) := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))] with ε hε
      have hε1 : ε < x - a := lt_of_lt_of_le hε.2 (min_le_left _ _)
      have hε2 : ε < b - x := lt_of_lt_of_le hε.2 (min_le_right _ _)
      have hL : ∫ y in a..(x - ε), exactSol2 a b α y / ((y : ℂ) - x) =
          ∫ t in (x' + ε)..b, exactSol2 a b (-α) t / ((t : ℂ) - x') := by
        have hsub := intervalIntegral.integral_comp_sub_left
          (fun t : ℝ ↦ exactSol2 a b (-α) t / ((t : ℂ) - x')) (a + b) (a := a) (b := x - ε)
        have ha1 : a + b - (x - ε) = x' + ε := by dsimp [x']; ring
        have ha2 : a + b - a = b := by ring
        rw [ha1, ha2] at hsub
        rw [← hsub, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
          intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
        have hy_oo : y ∈ Ioo a b := ⟨hy.1, by linarith [hy.2, hε.1, hx.2]⟩
        rw [hsym_sol hy_oo]
        have hden : ((a + b - y : ℝ) : ℂ) - (x' : ℂ) = -((y : ℂ) - x) := by
          dsimp [x']; push_cast; ring
        rw [hden, neg_div, div_neg]
      have hR : ∫ y in (x + ε)..b, exactSol2 a b α y / ((y : ℂ) - x) =
          ∫ t in a..(x' - ε), exactSol2 a b (-α) t / ((t : ℂ) - x') := by
        have hsub := intervalIntegral.integral_comp_sub_left
          (fun t : ℝ ↦ exactSol2 a b (-α) t / ((t : ℂ) - x')) (a + b) (a := x + ε) (b := b)
        have ha1 : a + b - b = a := by ring
        have ha2 : a + b - (x + ε) = x' - ε := by dsimp [x']; ring
        rw [ha1, ha2] at hsub
        rw [← hsub, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
          intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
        have hy_oo : y ∈ Ioo a b := ⟨by linarith [hy.1, hε.1, hx.1], hy.2⟩
        rw [hsym_sol hy_oo]
        have hden : ((a + b - y : ℝ) : ℂ) - (x' : ℂ) = -((y : ℂ) - x) := by
          dsimp [x']; push_cast; ring
        rw [hden, neg_div, div_neg]
      rw [hL, hR, add_comm]
    exact congrArg Filter.lim (Filter.map_congr hcongr)
  have hres := finiteHilbertApply_exactSol2_of_re_pos hx' hneg0 hneg1
  rw [finiteHilbertApply_def, hpv_eq, ← finiteHilbertApply_def, hres, exactHilbertSol2_def,
    exactHilbertSol2_def]
  have hpos : 0 < (x - a) / (b - x) := div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  have hpow : (((x' - a) / (b - x') : ℝ) : ℂ) ^ (-α) = (((x - a) / (b - x) : ℝ) : ℂ) ^ α := by
    have hnum : x' - a = b - x := by dsimp [x']; ring
    have hden : b - x' = x - a := by dsimp [x']; ring
    have hinv : (x' - a) / (b - x') = ((x - a) / (b - x))⁻¹ := by
      rw [hnum, hden, inv_div]
    have harg : (((x - a) / (b - x) : ℝ) : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hpos.le]; exact Real.pi_ne_zero.symm
    rw [hinv, Complex.ofReal_inv, Complex.inv_cpow _ _ harg, Complex.cpow_neg, inv_inv]
  rw [hpow, mul_neg, Complex.cos_neg]

private lemma cpow_ofReal_div_bound {a b y : ℝ} (hy : y ∈ Ioo a b) {γ : ℂ}
    (hγ0 : 0 ≤ γ.re) (hγ1 : γ.re ≤ 1 / 2) :
    ‖(((y - a) / (b - y) : ℝ) : ℂ) ^ γ‖ ≤ 1 + Real.sqrt (b - a) * (b - y) ^ (-1 / 2 : ℝ) := by
  have hpos : 0 < (y - a) / (b - y) := div_pos (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  rcases le_or_gt ((y - a) / (b - y)) 1 with hle | hgt
  · have h1 : ((y - a) / (b - y)) ^ γ.re ≤ 1 := Real.rpow_le_one hpos.le hle hγ0
    have h2 : 0 ≤ Real.sqrt (b - a) * (b - y) ^ (-1 / 2 : ℝ) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (sub_pos.mpr hy.2).le _)
    linarith
  · have h1 : ((y - a) / (b - y)) ^ γ.re ≤ ((y - a) / (b - y)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hgt.le hγ1
    have h2 : ((y - a) / (b - y)) ^ (1 / 2 : ℝ) ≤
        Real.sqrt (b - a) * (b - y) ^ (-1 / 2 : ℝ) := by
      have hya : 0 ≤ y - a := (sub_pos.mpr hy.1).le
      have hbx : 0 < b - y := sub_pos.mpr hy.2
      rw [Real.div_rpow hya hbx.le, div_eq_mul_inv, ← Real.rpow_neg hbx.le, Real.sqrt_eq_rpow]
      have hpow : (y - a) ^ (1 / 2 : ℝ) ≤ (b - a) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hya (by linarith [hy.2]) (by norm_num)
      rw [show -(1 / 2 : ℝ) = -1 / 2 by norm_num]
      exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hbx.le _)
    linarith

private lemma norm_complex_sin_le (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin]
  have h1 : (-z * Complex.I).re ≤ |z.im| := by simp [le_abs_self]
  have h2 : (z * Complex.I).re ≤ |z.im| := by simp [neg_le_abs]
  calc ‖(Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2‖
      = ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖ / 2 := by
        rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (-z * Complex.I)‖ + ‖Complex.exp (z * Complex.I)‖) / 2 := by
        gcongr; exact norm_sub_le _ _
    _ = (Real.exp (-z * Complex.I).re + Real.exp (z * Complex.I).re) / 2 := by
        rw [Complex.norm_exp, Complex.norm_exp]
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 := by
        gcongr
    _ = Real.exp |z.im| := by ring

private lemma symm_inv_integral_eq_zero' (x r ε : ℝ) :
    (∫ y in (x - r)..(x - ε), (1 : ℂ) / ((y : ℂ) - x)) +
      (∫ y in (x + ε)..(x + r), (1 : ℂ) / ((y : ℂ) - x)) = 0 := by
  have hl : (∫ y in (x - r)..(x - ε), (1 : ℂ) / ((y : ℂ) - x)) =
      -(∫ t in ε..r, (1 : ℂ) / (t : ℂ)) := by
    have hc := intervalIntegral.integral_comp_sub_left
      (fun y : ℝ ↦ (1 : ℂ) / ((y : ℂ) - x)) x (a := ε) (b := r)
    rw [← hc, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [Complex.ofReal_sub]; ring
  have hr : (∫ y in (x + ε)..(x + r), (1 : ℂ) / ((y : ℂ) - x)) =
      ∫ t in ε..r, (1 : ℂ) / (t : ℂ) := by
    have hc := intervalIntegral.integral_comp_add_left
      (fun y : ℝ ↦ (1 : ℂ) / ((y : ℂ) - x)) x (a := ε) (b := r)
    rw [← hc]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [Complex.ofReal_add, add_sub_cancel_left]
  rw [hl, hr, neg_add_cancel]

private lemma hasDerivAt_exactSol2_pow {a b y : ℝ} (hy : y ∈ Ioo a b) (γ : ℂ) :
    HasDerivAt (fun t : ℝ ↦ (((t - a) / (b - t) : ℝ) : ℂ) ^ γ)
      (γ * (((b - a : ℝ) : ℂ) / ((y - a : ℝ) * (b - y : ℝ))) *
        (((y - a) / (b - y) : ℝ) : ℂ) ^ γ) y := by
  have hya : 0 < y - a := sub_pos.mpr hy.1
  have hby : 0 < b - y := sub_pos.mpr hy.2
  have hpos : 0 < (y - a) / (b - y) := div_pos hya hby
  have hL : HasDerivAt (fun t : ℝ ↦ Real.log ((t - a) / (b - t)))
      ((b - a) / ((y - a) * (b - y))) y := by
    have hd_q : HasDerivAt (fun t : ℝ ↦ (t - a) / (b - t))
        ((1 * (b - y) - (y - a) * (-1)) / (b - y) ^ 2) y :=
      ((hasDerivAt_id' y).sub_const a).div ((hasDerivAt_id' y).const_sub b) hby.ne'
    convert hd_q.log hpos.ne' using 1
    field_simp [hya.ne', hby.ne']; ring
  have hd_exp := (hL.ofReal_comp.const_mul γ).cexp
  have hcongr : ∀ᶠ t in 𝓝 y,
      Complex.exp (γ * (Real.log ((t - a) / (b - t)) : ℂ)) =
        (((t - a) / (b - t) : ℝ) : ℂ) ^ γ := by
    filter_upwards [(isOpen_Ioo.mem_nhds hy)] with t ht
    have ht_pos : 0 < (t - a) / (b - t) := div_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne'),
      ← Complex.ofReal_log ht_pos.le, mul_comm]
  refine (hd_exp.congr_of_eventuallyEq (Filter.EventuallyEq.symm hcongr)).congr_deriv ?_
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
    ← Complex.ofReal_log hpos.le, mul_comm γ]
  push_cast; ring

private lemma exactSol2_mid_bound {a b x : ℝ} (hx : x ∈ Ioo a b) {γ : ℂ}
    (hγ0 : 0 ≤ γ.re) (hγ1 : γ.re ≤ 1 / 2) :
    let δ := min (x - a) (b - x) / 2
    let d_a := (x - δ) - a
    let d_b := b - (x + δ)
    let M_pow := 1 + Real.sqrt (b - a) * d_b ^ (-1 / 2 : ℝ)
    ∀ y ∈ Icc (x - δ) (x + δ),
      ‖if y = x then (0 : ℂ) else (exactSol2 a b γ y - exactSol2 a b γ x) / ((y : ℂ) - x)‖ ≤
        ‖-2 * Complex.I * Complex.sin (Real.pi * γ)‖ *
          (‖γ‖ * ((b - a) / (d_a * d_b)) * M_pow) := by
  intro δ d_a d_b M_pow y hy
  have hδa : δ ≤ (x - a) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hδb : δ ≤ (b - x) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hδ : 0 < δ := half_pos (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
  have hxL : a < x - δ := by linarith [hx.1]
  have hxR : x + δ < b := by linarith [hx.2]
  have hab : a < b := hx.1.trans hx.2
  have hda : 0 < d_a := sub_pos.mpr hxL
  have hdb : 0 < d_b := sub_pos.mpr hxR
  by_cases hyx : y = x
  · subst hyx; simp only [↓reduceIte, norm_zero]; positivity
  · have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := fun t : ℝ ↦ (((t - a) / (b - t) : ℝ) : ℂ) ^ γ) (s := Icc (x - δ) (x + δ))
      (C := ‖γ‖ * ((b - a) / (d_a * d_b)) * M_pow)
      (fun t ht ↦
        (hasDerivAt_exactSol2_pow ⟨by linarith [ht.1], by linarith [ht.2]⟩ γ).differentiableAt)
      (fun t ht ↦ by
        have ht_oo : t ∈ Ioo a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [(hasDerivAt_exactSol2_pow ht_oo γ).deriv, norm_mul, norm_mul, norm_div]
        have hta : d_a ≤ t - a := by linarith [ht.1]
        have hbt : d_b ≤ b - t := by linarith [ht.2]
        have hnum_eq : ‖((b - a : ℝ) : ℂ)‖ = b - a := by
          rw [Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hab).le]
        have hden_eq : ‖((t - a : ℝ) * (b - t : ℝ) : ℂ)‖ = (t - a) * (b - t) := by
          rw [← Complex.ofReal_mul, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (sub_pos.mpr ht_oo.1).le (sub_pos.mpr ht_oo.2).le)]
        have hq_le : (b - a) / ((t - a) * (b - t)) ≤ (b - a) / (d_a * d_b) :=
          div_le_div_of_nonneg_left (sub_pos.mpr hab).le (mul_pos hda hdb)
            (mul_le_mul hta hbt hdb.le (sub_pos.mpr ht_oo.1).le)
        have hp_le : ‖(((t - a) / (b - t) : ℝ) : ℂ) ^ γ‖ ≤ M_pow := by
          refine (cpow_ofReal_div_bound ht_oo hγ0 hγ1).trans ?_
          have hrpow : (b - t) ^ (-1 / 2 : ℝ) ≤ d_b ^ (-1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos hdb hbt (by norm_num)
          dsimp [M_pow]; gcongr
        rw [hnum_eq, hden_eq]; gcongr)
      (convex_Icc _ _) (x := x) (y := y) ⟨by linarith [hδ], by linarith [hδ]⟩ hy
    have hnorm_yx : ‖(y : ℂ) - x‖ = |y - x| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyx, norm_div, exactSol2_def, exactSol2_def,
      ← mul_sub, norm_mul, hnorm_yx]
    rw [Real.norm_eq_abs] at hmv
    have hpos_abs : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hyx)
    rw [div_le_iff₀ hpos_abs]
    calc ‖-2 * Complex.I * Complex.sin (Real.pi * γ)‖ *
          ‖(((y - a) / (b - y) : ℝ) : ℂ) ^ γ - (((x - a) / (b - x) : ℝ) : ℂ) ^ γ‖
        ≤ ‖-2 * Complex.I * Complex.sin (Real.pi * γ)‖ *
            ((‖γ‖ * ((b - a) / (d_a * d_b)) * M_pow) * |y - x|) :=
          mul_le_mul_of_nonneg_left hmv (norm_nonneg _)
      _ = ‖-2 * Complex.I * Complex.sin (Real.pi * γ)‖ *
            (‖γ‖ * ((b - a) / (d_a * d_b)) * M_pow) * |y - x| := by ring

private lemma exactSol2_pieces_integrable_and_split {a b x : ℝ} (hx : x ∈ Ioo a b) {γ : ℂ}
    (hγ0 : 0 ≤ γ.re) (hγ1 : γ.re ≤ 1 / 2) :
    let δ := min (x - a) (b - x) / 2
    IntegrableOn (fun y : ℝ ↦ exactSol2 a b γ y / ((y : ℂ) - x)) (Ioc a (x - δ)) volume ∧
      IntegrableOn (fun y : ℝ ↦ exactSol2 a b γ y / ((y : ℂ) - x)) (Ioc (x + δ) b) volume ∧
      IntegrableOn (fun y : ℝ ↦
        if y = x then 0 else (exactSol2 a b γ y - exactSol2 a b γ x) / ((y : ℂ) - x))
        (Ioc (x - δ) (x + δ)) volume ∧
      cauchyPV a b (exactSol2 a b γ) x =
        (∫ y in Ioc a (x - δ), exactSol2 a b γ y / ((y : ℂ) - x)) +
          (∫ y in Ioc (x + δ) b, exactSol2 a b γ y / ((y : ℂ) - x)) +
          (∫ y in Ioc (x - δ) (x + δ),
            if y = x then 0 else (exactSol2 a b γ y - exactSol2 a b γ x) / ((y : ℂ) - x)) := by
  intro δ
  have hδ : 0 < δ := half_pos (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
  have hδa : δ ≤ (x - a) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hδb : δ ≤ (b - x) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hxL : a < x - δ := by linarith [hx.1]
  have hxR : x + δ < b := by linarith [hx.2]
  have hab : a < b := hx.1.trans hx.2
  set d_a : ℝ := (x - δ) - a
  set d_b : ℝ := b - (x + δ)
  set M_pow : ℝ := 1 + Real.sqrt (b - a) * d_b ^ (-1 / 2 : ℝ)
  set C_mid : ℝ := ‖-2 * Complex.I * Complex.sin (Real.pi * γ)‖ *
    (‖γ‖ * ((b - a) / (d_a * d_b)) * M_pow)
  have hmid_bd := exactSol2_mid_bound hx hγ0 hγ1
  set q : ℝ → ℂ := fun y ↦ if y = x then 0
    else (exactSol2 a b γ y - exactSol2 a b γ x) / ((y : ℂ) - x)
  have hq_meas : AEStronglyMeasurable q (volume.restrict (Ioc (x - δ) (x + δ))) := by
    have hcont : ContinuousOn q (Icc (x - δ) (x + δ) \ {x}) := by
      intro y hy
      have hy_oo : y ∈ Ioo a b := ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩
      have hev_nhds : (fun t : ℝ ↦ (exactSol2 a b γ t - exactSol2 a b γ x) / ((t : ℂ) - x)) =ᶠ[𝓝 y]
          q := by
        filter_upwards [eventually_ne_nhds hy.2] with t ht; simp [q, ht]
      refine ContinuousAt.continuousWithinAt (ContinuousAt.congr ?_ hev_nhds)
      have hd_y : DifferentiableAt ℝ (exactSol2 a b γ) y :=
        (hasDerivAt_exactSol2_pow hy_oo γ).differentiableAt.const_mul
          (-2 * Complex.I * Complex.sin (Real.pi * γ))
      exact (hd_y.continuousAt.sub continuousAt_const).div
        (Complex.continuous_ofReal.continuousAt.sub continuousAt_const)
        (sub_ne_zero.mpr (Complex.ofReal_injective.ne hy.2))
    have hae : (Ioc (x - δ) (x + δ) \ {x} : Set ℝ) =ᵐ[volume] Ioc (x - δ) (x + δ) := by
      rw [ae_eq_set]
      exact ⟨by rw [sdiff_eq_empty.mpr sdiff_subset, measure_empty],
        measure_mono_null (fun y hy ↦ by_contra fun hne ↦ hy.2 ⟨hy.1, hne⟩)
          (measure_singleton x)⟩
    rw [← Measure.restrict_congr_set hae]
    exact (hcont.mono (sdiff_subset_sdiff_left Ioc_subset_Icc_self)).aestronglyMeasurable
      (measurableSet_Ioc.diff (measurableSet_singleton x))
  have hq_ioc : IntegrableOn q (Ioc (x - δ) (x + δ)) volume := by
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := C_mid)).mono' hq_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact hmid_bd y (Ioc_subset_Icc_self hy)
  have hq_int : IntervalIntegrable q volume (x - δ) (x + δ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr hq_ioc
  have hrpow_int : IntegrableOn (fun y : ℝ ↦ (b - y) ^ (-1 / 2 : ℝ)) (Ioo a b) volume := by
    have hmp : MeasurePreserving (fun u : ℝ ↦ b - u) volume volume :=
      Measure.measurePreserving_sub_left volume b
    have hpre : (fun u : ℝ ↦ b - u) ⁻¹' Ioo a b = Ioo (0 : ℝ) (b - a) := by
      ext u; simp only [mem_preimage, mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [← hmp.integrableOn_comp_preimage (Homeomorph.subLeft b).measurableEmbedding, hpre]
    have hcong : IntegrableOn (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) (Ioo (0 : ℝ) (b - a)) ↔
        IntegrableOn (fun x : ℝ ↦ ((fun y : ℝ ↦ (b - y) ^ (-1 / 2 : ℝ)) ∘ fun u : ℝ ↦ b - u) x)
          (Ioo (0 : ℝ) (b - a)) :=
      integrableOn_congr_fun (fun u _ ↦ by simp) measurableSet_Ioo
    rw [← hcong, intervalIntegral.integrableOn_Ioo_rpow_iff (sub_pos.mpr hab)]
    norm_num
  set C_γ : ℝ := ‖-2 * Complex.I * Complex.sin (Real.pi * γ)‖ * δ⁻¹
  have hdom_int : IntegrableOn
      (fun y : ℝ ↦ C_γ * (1 + Real.sqrt (b - a) * (b - y) ^ (-1 / 2 : ℝ))) (Ioo a b) volume :=
    ((integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).add
      (hrpow_int.const_mul (Real.sqrt (b - a)))).const_mul C_γ
  have hcont_ioo :
      ContinuousOn (fun y : ℝ ↦ exactSol2 a b γ y / ((y : ℂ) - x)) (Ioo a b \ {x}) := by
    intro y hy
    have hd_y : DifferentiableAt ℝ (exactSol2 a b γ) y :=
      (hasDerivAt_exactSol2_pow hy.1 γ).differentiableAt.const_mul
        (-2 * Complex.I * Complex.sin (Real.pi * γ))
    exact (hd_y.continuousAt.div (Complex.continuous_ofReal.continuousAt.sub continuousAt_const)
      (sub_ne_zero.mpr (Complex.ofReal_injective.ne hy.2))).continuousWithinAt
  have hL_ioc : IntegrableOn (fun y : ℝ ↦ exactSol2 a b γ y / ((y : ℂ) - x))
      (Ioc a (x - δ)) volume := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    have hsub : Ioo a (x - δ) ⊆ Ioo a b \ {x} := fun y hy ↦
      ⟨⟨hy.1, by linarith [hy.2, hxR]⟩, (by linarith [hy.2] : y < x).ne⟩
    refine (hdom_int.mono_set (Ioo_subset_Ioo_right (by linarith [hxR]))).mono'
      ((hcont_ioo.mono hsub).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hy_oo : y ∈ Ioo a b := ⟨hy.1, by linarith [hy.2, hxR]⟩
    have hden_ge : δ ≤ ‖(y : ℂ) - x‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonpos (by linarith [hy.2])]
      linarith [hy.2]
    rw [norm_div, exactSol2_def, norm_mul, div_eq_mul_inv]
    calc ‖-2 * Complex.I * Complex.sin (Real.pi * γ)‖ * ‖(((y - a) / (b - y) : ℝ) : ℂ) ^ γ‖ *
          ‖(y : ℂ) - x‖⁻¹
        ≤ ‖-2 * Complex.I * Complex.sin (Real.pi * γ)‖ *
            (1 + Real.sqrt (b - a) * (b - y) ^ (-1 / 2 : ℝ)) * ‖(y : ℂ) - x‖⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (cpow_ofReal_div_bound hy_oo hγ0 hγ1) (norm_nonneg _))
            (inv_nonneg.mpr (norm_nonneg _))
      _ ≤ ‖-2 * Complex.I * Complex.sin (Real.pi * γ)‖ *
            (1 + Real.sqrt (b - a) * (b - y) ^ (-1 / 2 : ℝ)) * δ⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hδ hden_ge)
            (mul_nonneg (norm_nonneg _)
              (add_nonneg zero_le_one
                (mul_nonneg (Real.sqrt_nonneg _)
                  (Real.rpow_nonneg (sub_pos.mpr hy_oo.2).le _))))
      _ = C_γ * (1 + Real.sqrt (b - a) * (b - y) ^ (-1 / 2 : ℝ)) := by simp only [C_γ]; ring
  have hR_ioc : IntegrableOn (fun y : ℝ ↦ exactSol2 a b γ y / ((y : ℂ) - x))
      (Ioc (x + δ) b) volume := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    have hsub : Ioo (x + δ) b ⊆ Ioo a b \ {x} := fun y hy ↦
      ⟨⟨by linarith [hy.1, hxL], hy.2⟩, (by linarith [hy.1] : x < y).ne'⟩
    refine (hdom_int.mono_set (Ioo_subset_Ioo_left (by linarith [hxL]))).mono'
      ((hcont_ioo.mono hsub).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hy_oo : y ∈ Ioo a b := ⟨by linarith [hy.1, hxL], hy.2⟩
    have hden_ge : δ ≤ ‖(y : ℂ) - x‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith [hy.1])]
      linarith [hy.1]
    rw [norm_div, exactSol2_def, norm_mul, div_eq_mul_inv]
    calc ‖-2 * Complex.I * Complex.sin (Real.pi * γ)‖ * ‖(((y - a) / (b - y) : ℝ) : ℂ) ^ γ‖ *
          ‖(y : ℂ) - x‖⁻¹
        ≤ ‖-2 * Complex.I * Complex.sin (Real.pi * γ)‖ *
            (1 + Real.sqrt (b - a) * (b - y) ^ (-1 / 2 : ℝ)) * ‖(y : ℂ) - x‖⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (cpow_ofReal_div_bound hy_oo hγ0 hγ1) (norm_nonneg _))
            (inv_nonneg.mpr (norm_nonneg _))
      _ ≤ ‖-2 * Complex.I * Complex.sin (Real.pi * γ)‖ *
            (1 + Real.sqrt (b - a) * (b - y) ^ (-1 / 2 : ℝ)) * δ⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hδ hden_ge)
            (mul_nonneg (norm_nonneg _)
              (add_nonneg zero_le_one
                (mul_nonneg (Real.sqrt_nonneg _)
                  (Real.rpow_nonneg (sub_pos.mpr hy_oo.2).le _))))
      _ = C_γ * (1 + Real.sqrt (b - a) * (b - y) ^ (-1 / 2 : ℝ)) := by simp only [C_γ]; ring
  refine ⟨hL_ioc, hR_ioc, hq_ioc, ?_⟩
  have hcont_prim : ContinuousAt (fun z : ℝ ↦ ∫ y in (x - δ)..z, q y) x := by
    have hcp : ContinuousOn (fun z : ℝ ↦ ∫ y in (x - δ)..z, q y) (Icc (x - δ) (x + δ)) :=
      (intervalIntegral.continuousOn_primitive (μ := volume)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp hq_int)).congr
        fun z hz ↦ intervalIntegral.integral_of_le hz.1
    exact hcp.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hid : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hq_lim : Tendsto (fun ε : ℝ ↦
        (∫ y in (x - δ)..(x - ε), q y) + (∫ y in (x + ε)..(x + δ), q y))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ y in Ioc (x - δ) (x + δ), q y)) := by
    have hL : Tendsto (fun ε : ℝ ↦ ∫ y in (x - δ)..(x - ε), q y)
        (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ y in (x - δ)..x, q y)) :=
      hcont_prim.tendsto.comp (by simpa using (tendsto_const_nhds (x := x)).sub hid)
    have hR : Tendsto (fun ε : ℝ ↦ ∫ y in (x + ε)..(x + δ), q y)
        (nhdsWithin 0 (Ioi 0))
        (𝓝 ((∫ y in (x - δ)..(x + δ), q y) - (∫ y in (x - δ)..x, q y))) := by
      have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
          (∫ y in (x + ε)..(x + δ), q y) =
            (∫ y in (x - δ)..(x + δ), q y) - ∫ y in (x - δ)..(x + ε), q y := by
        filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
        have h1' : x - δ ≤ x + ε := by linarith [hε.1]
        have h2' : x + ε ≤ x + δ := by linarith [hε.2]
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hq_int.mono_set
            (by rw [uIcc_of_le h1', uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right h2'))
          (hq_int.mono_set
            (by rw [uIcc_of_le h2', uIcc_of_le (by linarith)]; exact Icc_subset_Icc_left h1'))
        exact eq_sub_of_add_eq' hadd
      exact (tendsto_const_nhds.sub (hcont_prim.tendsto.comp
        (by simpa using (tendsto_const_nhds (x := x)).add hid))).congr'
        (Filter.EventuallyEq.symm hev)
    have hsum := hL.add hR
    rwa [add_sub_cancel, intervalIntegral.integral_of_le (by linarith)] at hsum
  have hL_ii : IntervalIntegrable (fun y : ℝ ↦ exactSol2 a b γ y / ((y : ℂ) - x))
      volume a (x - δ) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hxL.le).mpr hL_ioc
  have hR_ii : IntervalIntegrable (fun y : ℝ ↦ exactSol2 a b γ y / ((y : ℂ) - x))
      volume (x + δ) b := (intervalIntegrable_iff_integrableOn_Ioc_of_le hxR.le).mpr hR_ioc
  have hev_pv : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
      (∫ y in a..(x - ε), exactSol2 a b γ y / ((y : ℂ) - x)) +
        (∫ y in (x + ε)..b, exactSol2 a b γ y / ((y : ℂ) - x)) =
      ((∫ y in Ioc a (x - δ), exactSol2 a b γ y / ((y : ℂ) - x)) +
        (∫ y in Ioc (x + δ) b, exactSol2 a b γ y / ((y : ℂ) - x))) +
        ((∫ y in (x - δ)..(x - ε), q y) + (∫ y in (x + ε)..(x + δ), q y)) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have h_mid_L : IntervalIntegrable (fun y : ℝ ↦ exactSol2 a b γ y / ((y : ℂ) - x))
        volume (x - δ) (x - ε) := by
      refine (hcont_ioo.mono fun y hy ↦ ?_).intervalIntegrable_of_Icc (by linarith [hε.2])
      exact ⟨⟨by linarith [hy.1], by linarith [hy.2, hε.1, hx.2]⟩,
        (by linarith [hy.2, hε.1] : y < x).ne⟩
    have h_mid_R : IntervalIntegrable (fun y : ℝ ↦ exactSol2 a b γ y / ((y : ℂ) - x))
        volume (x + ε) (x + δ) := by
      refine (hcont_ioo.mono fun y hy ↦ ?_).intervalIntegrable_of_Icc (by linarith [hε.2])
      exact ⟨⟨by linarith [hy.1, hε.1, hx.1], by linarith [hy.2]⟩,
        (by linarith [hy.1, hε.1] : x < y).ne'⟩
    have hq_L : IntervalIntegrable q volume (x - δ) (x - ε) :=
      hq_int.mono_set (by
        rw [uIcc_of_le (by linarith [hε.2]), uIcc_of_le (by linarith)]
        exact Icc_subset_Icc_right (by linarith [hε.1]))
    have hq_R : IntervalIntegrable q volume (x + ε) (x + δ) :=
      hq_int.mono_set (by
        rw [uIcc_of_le (by linarith [hε.2]), uIcc_of_le (by linarith)]
        exact Icc_subset_Icc_left (by linarith [hε.1]))
    have hinv_L : IntervalIntegrable (fun y : ℝ ↦ (1 : ℂ) / ((y : ℂ) - x))
        volume (x - δ) (x - ε) :=
      (continuousOn_const.div (Complex.continuous_ofReal.sub continuous_const).continuousOn
        fun y hy ↦ by
          rw [uIcc_of_le (by linarith [hε.2])] at hy
          exact sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith [hy.2, hε.1]))
        ).intervalIntegrable
    have hinv_R : IntervalIntegrable (fun y : ℝ ↦ (1 : ℂ) / ((y : ℂ) - x))
        volume (x + ε) (x + δ) :=
      (continuousOn_const.div (Complex.continuous_ofReal.sub continuous_const).continuousOn
        fun y hy ↦ by
          rw [uIcc_of_le (by linarith [hε.2])] at hy
          exact sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith [hy.1, hε.1]))
        ).intervalIntegrable
    have hsplit_L : ∫ y in (x - δ)..(x - ε), exactSol2 a b γ y / ((y : ℂ) - x) =
        (∫ y in (x - δ)..(x - ε), q y) +
          exactSol2 a b γ x * ∫ y in (x - δ)..(x - ε), (1 : ℂ) / ((y : ℂ) - x) := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hq_L (hinv_L.const_mul _)]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le (by linarith [hε.2])] at hy
      have hyx : y ≠ x := by linarith [hy.2, hε.1]
      simp only [q, ite_eq_right_iff.mpr fun h ↦ absurd h hyx]
      ring
    have hsplit_R : ∫ y in (x + ε)..(x + δ), exactSol2 a b γ y / ((y : ℂ) - x) =
        (∫ y in (x + ε)..(x + δ), q y) +
          exactSol2 a b γ x * ∫ y in (x + ε)..(x + δ), (1 : ℂ) / ((y : ℂ) - x) := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hq_R (hinv_R.const_mul _)]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le (by linarith [hε.2])] at hy
      have hyx : y ≠ x := by linarith [hy.1, hε.1]
      simp only [q, ite_eq_right_iff.mpr fun h ↦ absurd h hyx]
      ring
    rw [← intervalIntegral.integral_add_adjacent_intervals hL_ii h_mid_L,
      ← intervalIntegral.integral_add_adjacent_intervals h_mid_R hR_ii,
      intervalIntegral.integral_of_le hxL.le, intervalIntegral.integral_of_le hxR.le,
      hsplit_L, hsplit_R]
    calc ((∫ y in Ioc a (x - δ), exactSol2 a b γ y / ((y : ℂ) - x)) +
            ((∫ y in (x - δ)..(x - ε), q y) +
              exactSol2 a b γ x * ∫ y in (x - δ)..(x - ε), (1 : ℂ) / ((y : ℂ) - x))) +
          (((∫ y in (x + ε)..(x + δ), q y) +
              exactSol2 a b γ x * ∫ y in (x + ε)..(x + δ), (1 : ℂ) / ((y : ℂ) - x)) +
            ∫ y in Ioc (x + δ) b, exactSol2 a b γ y / ((y : ℂ) - x))
        = (∫ y in Ioc a (x - δ), exactSol2 a b γ y / ((y : ℂ) - x)) +
            (∫ y in Ioc (x + δ) b, exactSol2 a b γ y / ((y : ℂ) - x)) +
            ((∫ y in (x - δ)..(x - ε), q y) + (∫ y in (x + ε)..(x + δ), q y)) +
            exactSol2 a b γ x *
              ((∫ y in (x - δ)..(x - ε), (1 : ℂ) / ((y : ℂ) - x)) +
                (∫ y in (x + ε)..(x + δ), (1 : ℂ) / ((y : ℂ) - x))) := by ring
      _ = _ := by rw [symm_inv_integral_eq_zero', mul_zero, add_zero]
  have hfull_lim := ((tendsto_const_nhds.add tendsto_const_nhds).add hq_lim).congr'
    (Filter.EventuallyEq.symm hev_pv)
  rw [cauchyPV_def, hfull_lim.limUnder_eq]

private lemma continuous_exactSol2_param {a b y : ℝ} (hy : y ∈ Ioo a b) :
    Continuous (fun γ : ℂ ↦ exactSol2 a b γ y) := by
  have hpos : 0 < (y - a) / (b - y) := div_pos (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)
  have hne : (((y - a) / (b - y) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have heq : (fun γ : ℂ ↦ exactSol2 a b γ y) = fun γ : ℂ ↦
      -2 * Complex.I * Complex.sin (Real.pi * γ) *
        Complex.exp (Complex.log (((y - a) / (b - y) : ℝ) : ℂ) * γ) := by
    ext γ; rw [exactSol2_def, Complex.cpow_def_of_ne_zero hne]
  rw [heq]
  exact ((continuous_const.mul (Complex.continuous_sin.comp
    (continuous_const.mul continuous_id)))).mul
    (Complex.continuous_exp.comp (continuous_const.mul continuous_id))

private lemma finiteHilbertApply_exactSol2_of_re_zero {a b x : ℝ} (hx : x ∈ Ioo a b) {α : ℂ}
    (hα0 : α.re = 0) :
    finiteHilbertApply a b (exactSol2 a b α) x = exactHilbertSol2 a b α x := by
  let αn : ℕ → ℂ := fun n ↦ α + (((n + 2 : ℝ)⁻¹ : ℝ) : ℂ)
  have hαn_bounds : ∀ n : ℕ, 0 < (αn n).re ∧ (αn n).re ≤ 1 / 2 := fun n ↦ by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    simp only [αn, Complex.add_re, Complex.ofReal_re, hα0, zero_add]
    exact ⟨inv_pos.mpr (by linarith),
      (inv_anti₀ (by norm_num) hn).trans (by norm_num)⟩
  have hαn_tend : Tendsto αn atTop (𝓝 α) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    simpa [αn] using tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp h0)
  set δ : ℝ := min (x - a) (b - x) / 2
  have hδ : 0 < δ := half_pos (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
  have hδa : δ ≤ (x - a) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hδb : δ ≤ (b - x) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hxL : a < x - δ := by linarith [hx.1]
  have hxR : x + δ < b := by linarith [hx.2]
  have hab : a < b := hx.1.trans hx.2
  have hsin_bd : ∀ n : ℕ, ‖-2 * Complex.I * Complex.sin (Real.pi * αn n)‖ ≤
      2 * Real.exp (Real.pi * |α.im|) := fun n ↦ by
    have him : (Real.pi * αn n).im = Real.pi * α.im := by
      simp [αn, Complex.mul_im]
    calc ‖-2 * Complex.I * Complex.sin (Real.pi * αn n)‖
        = 2 * ‖Complex.sin (Real.pi * αn n)‖ := by
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one]
      _ ≤ 2 * Real.exp |(Real.pi * αn n).im| := by gcongr; exact norm_complex_sin_le _
      _ = 2 * Real.exp (Real.pi * |α.im|) := by
          rw [him, abs_mul, abs_of_pos Real.pi_pos]
  obtain ⟨hL_int0, hR_int0, hq_int0, hsplit0⟩ :=
    exactSol2_pieces_integrable_and_split hx (by linarith) (by linarith)
  have hpieces_n : ∀ n : ℕ,
      IntegrableOn (fun y : ℝ ↦ exactSol2 a b (αn n) y / ((y : ℂ) - x)) (Ioc a (x - δ)) volume ∧
        IntegrableOn (fun y : ℝ ↦ exactSol2 a b (αn n) y / ((y : ℂ) - x)) (Ioc (x + δ) b) volume ∧
        IntegrableOn (fun y : ℝ ↦
          if y = x then 0 else (exactSol2 a b (αn n) y - exactSol2 a b (αn n) x) / ((y : ℂ) - x))
          (Ioc (x - δ) (x + δ)) volume ∧
        cauchyPV a b (exactSol2 a b (αn n)) x =
          (∫ y in Ioc a (x - δ), exactSol2 a b (αn n) y / ((y : ℂ) - x)) +
            (∫ y in Ioc (x + δ) b, exactSol2 a b (αn n) y / ((y : ℂ) - x)) +
            (∫ y in Ioc (x - δ) (x + δ),
              if y = x then 0
              else (exactSol2 a b (αn n) y - exactSol2 a b (αn n) x) / ((y : ℂ) - x)) := fun n ↦
    exactSol2_pieces_integrable_and_split hx (hαn_bounds n).1.le (hαn_bounds n).2
  have hrpow_int : IntegrableOn (fun y : ℝ ↦ (b - y) ^ (-1 / 2 : ℝ)) (Ioo a b) volume := by
    have hmp : MeasurePreserving (fun u : ℝ ↦ b - u) volume volume :=
      Measure.measurePreserving_sub_left volume b
    have hpre : (fun u : ℝ ↦ b - u) ⁻¹' Ioo a b = Ioo (0 : ℝ) (b - a) := by
      ext u; simp only [mem_preimage, mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [← hmp.integrableOn_comp_preimage (Homeomorph.subLeft b).measurableEmbedding, hpre]
    have hcong : IntegrableOn (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) (Ioo (0 : ℝ) (b - a)) ↔
        IntegrableOn (fun x : ℝ ↦ ((fun y : ℝ ↦ (b - y) ^ (-1 / 2 : ℝ)) ∘ fun u : ℝ ↦ b - u) x)
          (Ioo (0 : ℝ) (b - a)) :=
      integrableOn_congr_fun (fun u _ ↦ by simp) measurableSet_Ioo
    rw [← hcong, intervalIntegral.integrableOn_Ioo_rpow_iff (sub_pos.mpr hab)]
    norm_num
  set C_u : ℝ := 2 * Real.exp (Real.pi * |α.im|) * δ⁻¹
  have hdom_int : IntegrableOn
      (fun y : ℝ ↦ C_u * (1 + Real.sqrt (b - a) * (b - y) ^ (-1 / 2 : ℝ))) (Ioo a b) volume :=
    ((integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).add
      (hrpow_int.const_mul (Real.sqrt (b - a)))).const_mul C_u
  have hL_lim : Tendsto (fun n : ℕ ↦
        ∫ y in Ioc a (x - δ), exactSol2 a b (αn n) y / ((y : ℂ) - x))
      atTop (𝓝 (∫ y in Ioc a (x - δ), exactSol2 a b α y / ((y : ℂ) - x))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y : ℝ ↦ C_u * (1 + Real.sqrt (b - a) * (b - y) ^ (-1 / 2 : ℝ)))
      (fun n ↦ (hpieces_n n).1.aestronglyMeasurable)
      (show IntegrableOn
          (fun y : ℝ ↦ C_u * (1 + Real.sqrt (b - a) * (b - y) ^ (-1 / 2 : ℝ)))
          (Ioc a (x - δ)) volume by
        rw [integrableOn_Ioc_iff_integrableOn_Ioo]
        exact hdom_int.mono_set (Ioo_subset_Ioo_right (by linarith [hxR])))
      (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hy_oo : y ∈ Ioo a b := ⟨hy.1, by linarith [hy.2, hxR]⟩
      have hden_ge : δ ≤ ‖(y : ℂ) - x‖ := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonpos (by linarith [hy.2])]
        linarith [hy.2]
      rw [norm_div, exactSol2_def, norm_mul, div_eq_mul_inv]
      calc ‖-2 * Complex.I * Complex.sin (Real.pi * αn n)‖ *
            ‖(((y - a) / (b - y) : ℝ) : ℂ) ^ αn n‖ * ‖(y : ℂ) - x‖⁻¹
          ≤ (2 * Real.exp (Real.pi * |α.im|)) *
              (1 + Real.sqrt (b - a) * (b - y) ^ (-1 / 2 : ℝ)) * ‖(y : ℂ) - x‖⁻¹ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hsin_bd n)
                (cpow_ofReal_div_bound hy_oo (hαn_bounds n).1.le (hαn_bounds n).2)
                (norm_nonneg _) (by positivity))
              (inv_nonneg.mpr (norm_nonneg _))
        _ ≤ (2 * Real.exp (Real.pi * |α.im|)) *
              (1 + Real.sqrt (b - a) * (b - y) ^ (-1 / 2 : ℝ)) * δ⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ hδ hden_ge)
              (mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le)
                (add_nonneg zero_le_one
                  (mul_nonneg (Real.sqrt_nonneg _)
                    (Real.rpow_nonneg (sub_pos.mpr hy_oo.2).le _))))
        _ = C_u * (1 + Real.sqrt (b - a) * (b - y) ^ (-1 / 2 : ℝ)) := by simp only [C_u]; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hy_oo : y ∈ Ioo a b := ⟨hy.1, by linarith [hy.2, hxR]⟩
      exact ((continuous_exactSol2_param hy_oo).continuousAt.tendsto.comp hαn_tend).div_const _
  have hR_lim : Tendsto (fun n : ℕ ↦
        ∫ y in Ioc (x + δ) b, exactSol2 a b (αn n) y / ((y : ℂ) - x))
      atTop (𝓝 (∫ y in Ioc (x + δ) b, exactSol2 a b α y / ((y : ℂ) - x))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y : ℝ ↦ C_u * (1 + Real.sqrt (b - a) * (b - y) ^ (-1 / 2 : ℝ)))
      (fun n ↦ (hpieces_n n).2.1.aestronglyMeasurable)
      (show IntegrableOn
          (fun y : ℝ ↦ C_u * (1 + Real.sqrt (b - a) * (b - y) ^ (-1 / 2 : ℝ)))
          (Ioc (x + δ) b) volume by
        rw [integrableOn_Ioc_iff_integrableOn_Ioo]
        exact hdom_int.mono_set (Ioo_subset_Ioo_left (by linarith [hxL])))
      (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (Measure.ae_ne volume b)] with y hy hyb
      have hy_oo : y ∈ Ioo a b := ⟨by linarith [hy.1, hxL], lt_of_le_of_ne hy.2 hyb⟩
      have hden_ge : δ ≤ ‖(y : ℂ) - x‖ := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith [hy.1])]
        linarith [hy.1]
      rw [norm_div, exactSol2_def, norm_mul, div_eq_mul_inv]
      calc ‖-2 * Complex.I * Complex.sin (Real.pi * αn n)‖ *
            ‖(((y - a) / (b - y) : ℝ) : ℂ) ^ αn n‖ * ‖(y : ℂ) - x‖⁻¹
          ≤ (2 * Real.exp (Real.pi * |α.im|)) *
              (1 + Real.sqrt (b - a) * (b - y) ^ (-1 / 2 : ℝ)) * ‖(y : ℂ) - x‖⁻¹ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hsin_bd n)
                (cpow_ofReal_div_bound hy_oo (hαn_bounds n).1.le (hαn_bounds n).2)
                (norm_nonneg _) (by positivity))
              (inv_nonneg.mpr (norm_nonneg _))
        _ ≤ (2 * Real.exp (Real.pi * |α.im|)) *
              (1 + Real.sqrt (b - a) * (b - y) ^ (-1 / 2 : ℝ)) * δ⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ hδ hden_ge)
              (mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le)
                (add_nonneg zero_le_one
                  (mul_nonneg (Real.sqrt_nonneg _)
                    (Real.rpow_nonneg (sub_pos.mpr hy_oo.2).le _))))
        _ = C_u * (1 + Real.sqrt (b - a) * (b - y) ^ (-1 / 2 : ℝ)) := by simp only [C_u]; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (Measure.ae_ne volume b)] with y hy hyb
      have hy_oo : y ∈ Ioo a b := ⟨by linarith [hy.1, hxL], lt_of_le_of_ne hy.2 hyb⟩
      exact ((continuous_exactSol2_param hy_oo).continuousAt.tendsto.comp hαn_tend).div_const _
  set d_a : ℝ := (x - δ) - a
  set d_b : ℝ := b - (x + δ)
  set M_pow : ℝ := 1 + Real.sqrt (b - a) * d_b ^ (-1 / 2 : ℝ)
  set C_mid_u : ℝ := (2 * Real.exp (Real.pi * |α.im|)) *
    ((‖α‖ + 1) * ((b - a) / (d_a * d_b)) * M_pow)
  have hmid_lim : Tendsto (fun n : ℕ ↦
        ∫ y in Ioc (x - δ) (x + δ),
          if y = x then 0
          else (exactSol2 a b (αn n) y - exactSol2 a b (αn n) x) / ((y : ℂ) - x))
      atTop (𝓝 (∫ y in Ioc (x - δ) (x + δ),
        if y = x then 0 else (exactSol2 a b α y - exactSol2 a b α x) / ((y : ℂ) - x))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ C_mid_u)
      (fun n ↦ (hpieces_n n).2.2.1.aestronglyMeasurable)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hαn_norm : ‖αn n‖ ≤ ‖α‖ + 1 := by
        have hstep : ‖(((n + 2 : ℝ)⁻¹ : ℝ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans le_rfl
        linarith [norm_add_le α (((n + 2 : ℝ)⁻¹ : ℝ) : ℂ), hstep]
      have hbd := exactSol2_mid_bound hx (hαn_bounds n).1.le (hαn_bounds n).2 y
        (Ioc_subset_Icc_self hy)
      have hda : 0 < d_a := sub_pos.mpr hxL
      have hdb : 0 < d_b := sub_pos.mpr hxR
      have hM : 0 ≤ M_pow := by dsimp [M_pow]; positivity
      have hq : 0 ≤ (b - a) / (d_a * d_b) := div_nonneg (sub_pos.mpr hab).le (mul_pos hda hdb).le
      refine hbd.trans ?_
      dsimp only [C_mid_u]
      exact mul_le_mul (hsin_bd n)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hαn_norm hq) hM)
        (by positivity) (by positivity)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      by_cases hyx : y = x
      · simp [hyx]
      · have hy_oo : y ∈ Ioo a b := ⟨by linarith [hy.1], by linarith [hy.2]⟩
        simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hyx]
        exact ((((continuous_exactSol2_param hy_oo).continuousAt.tendsto.comp hαn_tend).sub
          ((continuous_exactSol2_param hx).continuousAt.tendsto.comp hαn_tend)).div_const _)
  have hpv_lim : Tendsto (fun n : ℕ ↦ finiteHilbertApply a b (exactSol2 a b (αn n)) x)
      atTop (𝓝 (finiteHilbertApply a b (exactSol2 a b α) x)) := by
    have hsum_lim := (hL_lim.add hR_lim).add hmid_lim
    have hcongr : ∀ n : ℕ, finiteHilbertApply a b (exactSol2 a b (αn n)) x =
        (1 / (Complex.I * Real.pi)) *
          ((∫ y in Ioc a (x - δ), exactSol2 a b (αn n) y / ((y : ℂ) - x)) +
            (∫ y in Ioc (x + δ) b, exactSol2 a b (αn n) y / ((y : ℂ) - x)) +
            (∫ y in Ioc (x - δ) (x + δ),
              if y = x then 0
              else (exactSol2 a b (αn n) y - exactSol2 a b (αn n) x) / ((y : ℂ) - x))) :=
      fun n ↦ by rw [finiteHilbertApply_def, (hpieces_n n).2.2.2]
    simp_rw [hcongr]
    rw [finiteHilbertApply_def, hsplit0]
    exact hsum_lim.const_mul _
  have hrhs_lim : Tendsto (fun n : ℕ ↦ exactHilbertSol2 a b (αn n) x)
      atTop (𝓝 (exactHilbertSol2 a b α x)) := by
    have hpos : 0 < (x - a) / (b - x) := div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
    have hne : (((x - a) / (b - x) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hcont : Continuous (fun γ : ℂ ↦ exactHilbertSol2 a b γ x) := by
      have heq : (fun γ : ℂ ↦ exactHilbertSol2 a b γ x) = fun γ : ℂ ↦
          2 * Complex.cos (Real.pi * γ) *
            Complex.exp (Complex.log (((x - a) / (b - x) : ℝ) : ℂ) * γ) - 2 := by
        ext γ; rw [exactHilbertSol2_def, Complex.cpow_def_of_ne_zero hne]
      rw [heq]
      exact (((continuous_const.mul (Complex.continuous_cos.comp
        (continuous_const.mul continuous_id)))).mul
        (Complex.continuous_exp.comp (continuous_const.mul continuous_id))).sub continuous_const
    exact hcont.continuousAt.tendsto.comp hαn_tend
  have hpv_eq_rhs : ∀ n : ℕ, finiteHilbertApply a b (exactSol2 a b (αn n)) x =
      exactHilbertSol2 a b (αn n) x := fun n ↦
    finiteHilbertApply_exactSol2_of_re_pos hx (hαn_bounds n).1
      ((hαn_bounds n).2.trans_lt (by norm_num))
  have hrhs_lim' : Tendsto (fun n : ℕ ↦ finiteHilbertApply a b (exactSol2 a b (αn n)) x)
      atTop (𝓝 (exactHilbertSol2 a b α x)) := by
    simpa only [hpv_eq_rhs] using hrhs_lim
  exact tendsto_nhds_unique hpv_lim hrhs_lim'

/-- Pointwise finite Hilbert transform of $u_2(x) = -2i\sin(\pi\alpha)
\left(\frac{x - a}{b - x}\right)^\alpha$ for $-1 < \mathrm{Re}\,\alpha < 1$ and $x \in (a, b)$:
$(A_\Omega u_2)(x) = 2\cos(\pi\alpha)\left(\frac{x - a}{b - x}\right)^\alpha - 2$ (Section 2.3). -/
theorem finiteHilbertApply_exactSol2 {a b x : ℝ} (hx : x ∈ Ioo a b) {α : ℂ}
    (h0 : -1 < α.re) (h1 : α.re < 1) :
    finiteHilbertApply a b (exactSol2 a b α) x = exactHilbertSol2 a b α x := by
  rcases lt_trichotomy α.re 0 with hneg | hzero | hpos
  · exact finiteHilbertApply_exactSol2_of_re_neg hx h0 hneg
  · exact finiteHilbertApply_exactSol2_of_re_zero hx hzero
  · exact finiteHilbertApply_exactSol2_of_re_pos hx hpos h1

/-- Exact solution verification for Example 3: $(\lambda I - A_\Omega) u_2 = f_2$ pointwise on
$(a, b)$ for $-1 < \mathrm{Re}\,\alpha < 1$. -/
theorem exactSol2_satisfies_sie (lam : ℂ) {a b x : ℝ} (hx : x ∈ Ioo a b) {α : ℂ}
    (h0 : -1 < α.re) (h1 : α.re < 1) :
    lam * exactSol2 a b α x - finiteHilbertApply a b (exactSol2 a b α) x =
      exactRhs2 lam a b α x := by
  rw [finiteHilbertApply_exactSol2 hx h0 h1, exactRhs2_def]

end Papers.arxiv_2303_13693
