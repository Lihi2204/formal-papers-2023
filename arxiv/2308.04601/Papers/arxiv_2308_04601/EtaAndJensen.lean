module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subham Roy, "Generalized Mahler measures of
   Laurent polynomials", arXiv:2308.04601, https://arxiv.org/abs/2308.04601, DOI:
   https://doi.org/10.1007/s11139-023-00814-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Papers.arxiv_2308_04601.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Jensen's Formula, the Bloch–Wigner Dilogarithm, and the 1-Form $\eta(f, g)$

This module formalizes Section 2 of the paper: Jensen's formula on circles of arbitrary radius,
the bridge between `UnitAddCircle` Haar integrals and `Real.circleAverage`, basic properties of
the Bloch–Wigner dilogarithm $D(z)$ via `TauCeti.Polylog.blochWigner`, the real differential
1-form $\eta(f, g) = \log|f|\,d\arg g - \log|g|\,d\arg f$ together with its pullback along curves
and all five parts of Lemma 2.1 (antisymmetry, bilinearity under multiplication, vanishing on
constants, closedness, and $\eta(f, 1 - f) = dD(f)$) as well as Remark 2.2, and the Jensen /
$\eta$-form reductions of standard and generalized two-variable Mahler measures on circles.

## Source correspondence

* `Main_Article_Subham_Roy.tex`:
  - §2.1 (`\label{jensen}`, L248–250): `jensen_circleAverage_sub`,
    `jensen_circleAverage_sub_posLog`, `jensen_circleAverage_sub_radius`,
    `jensen_circleAverage_add_radius`, `integral_unitAddCircle_eq_circleAverage`.
  - §2.2 (`\label{Bloch-Wigner}`, L252–264):
    `blochWigner_conj_eq_neg`, `blochWigner_ofReal_eq_zero`, `blochWigner_zero_eq`,
    `blochWigner_one_eq`, `continuous_blochWigner_paper`, `tendsto_blochWigner_cocompact`.
  - §2.3 (`\label{eq:eta}`, Lemma 2.1 `\label{lem:eta}`, Remark 2.2 `\label{remark2}`,
    L266–309): `dArgForm`, `etaForm`, `dArgPullback`, `etaPullback`, `etaForm_antisymm`,
    `etaForm_mul`, `etaForm_const`, `etaForm_closed`, `etaForm_self_one_sub`,
    `hasDerivAt_blochWigner_comp_etaPullback`, `etaForm_const_left`, `etaForm_unit_const_left`,
    `etaForm_unit_const_right`.
  - §2.3–2.4 (`\label{stndrd mm}`, L286–326): `circleAverage_log_norm_eval_poly`,
    `generalizedMahlerMeasure2_sub_leadingCoeff`, `etaPullback_div_circleMap`,
    `etaForm_div_consts`, `generalizedMahlerMeasure2_sub_of_factorization`.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_04601

open MeasureTheory AddCircle Real UnitAddTorus TauCeti.Polylog
open scoped ComplexConjugate

/-! ### §2.1 Jensen's Formula and Circle Average Bridge -/

/-- **Jensen's formula**, positive-logarithm form:
$\frac{1}{2\pi i}\int_{|z|=1} \log|z - z_0|\,\frac{dz}{z} = \log^+|z_0|$. -/
theorem jensen_circleAverage_sub_posLog (z₀ : ℂ) :
    circleAverage (fun z ↦ Real.log ‖z - z₀‖) 0 1 = Real.posLog ‖z₀‖ := by
  have h := Polynomial.logMahlerMeasure_X_sub_C z₀
  rw [Polynomial.logMahlerMeasure_def] at h
  simpa only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using h

/-- **Jensen's formula**, piecewise form:
$\frac{1}{2\pi i}\int_{|z|=1} \log|z - z_0|\,\frac{dz}{z} = \log|z_0|$ if $|z_0| \ge 1$ and $0$
otherwise. -/
theorem jensen_circleAverage_sub (z₀ : ℂ) :
    circleAverage (fun z ↦ Real.log ‖z - z₀‖) 0 1 =
      if 1 ≤ ‖z₀‖ then Real.log ‖z₀‖ else 0 := by
  rw [jensen_circleAverage_sub_posLog, Real.posLog_def]
  simp only [Pi.sup_apply, Pi.zero_apply]
  split_ifs with h
  · exact sup_eq_right.mpr (Real.log_nonneg h)
  · push Not at h
    exact sup_eq_left.mpr (Real.log_nonpos (norm_nonneg z₀) h.le)

/-- Scaled Jensen's formula on the circle $|z| = R$ ($R > 0$), in $\log R + \log^+(|z_0|/R)$ form.
-/
theorem jensen_circleAverage_sub_radius_eq_add_posLog {R : ℝ} (hR : 0 < R) (z₀ : ℂ) :
    circleAverage (fun z ↦ Real.log ‖z - z₀‖) 0 R = Real.log R + Real.posLog (‖z₀‖ / R) := by
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have h := Polynomial.logMahlerMeasure_C_mul_X_add_C hR_ne (-z₀)
  rw [Polynomial.logMahlerMeasure_def] at h
  rw [Real.circleAverage_eq_circleAverage_zero_one]
  have heq : (fun z : ℂ ↦ Real.log ‖(R : ℂ) * z + 0 - z₀‖) =
      fun x : ℂ ↦ Real.log ‖Polynomial.eval x (Polynomial.C (R : ℂ) * Polynomial.X +
        Polynomial.C (-z₀))‖ := by
    ext z
    simp [sub_eq_add_neg]
  rw [heq, h, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul, norm_inv, norm_neg,
    Complex.norm_real, Real.norm_of_nonneg hR.le, inv_mul_eq_div]

/-- Scaled Jensen's formula on the circle $|z| = R$ ($R > 0$):
$\frac{1}{2\pi i}\int_{|z|=R} \log|z - z_0|\,\frac{dz}{z} = \log \max(|z_0|, R)$ for all
$z_0 \in \mathbb{C}$ (including $z_0 = 0$). -/
theorem jensen_circleAverage_sub_radius {R : ℝ} (hR : 0 < R) (z₀ : ℂ) :
    circleAverage (fun z ↦ Real.log ‖z - z₀‖) 0 R = Real.log (max ‖z₀‖ R) := by
  rw [jensen_circleAverage_sub_radius_eq_add_posLog hR z₀, Real.posLog_def]
  simp only [Pi.sup_apply, Pi.zero_apply]
  by_cases h : R ≤ ‖z₀‖
  · have hdiv : 1 ≤ ‖z₀‖ / R := (one_le_div hR).mpr h
    have hz0 : 0 < ‖z₀‖ := lt_of_lt_of_le hR h
    rw [sup_eq_right.mpr (Real.log_nonneg hdiv), max_eq_left h, Real.log_div hz0.ne' hR.ne']
    ring
  · push Not at h
    have hdiv : ‖z₀‖ / R ≤ 1 := (div_le_one hR).mpr h.le
    rw [sup_eq_left.mpr (Real.log_nonpos (div_nonneg (norm_nonneg z₀) hR.le) hdiv), add_zero,
      max_eq_right h.le]

/-- Scaled Jensen's formula on $|z| = R$ ($R > 0$) in piecewise form. -/
theorem jensen_circleAverage_sub_radius_eq_ite {R : ℝ} (hR : 0 < R) (z₀ : ℂ) :
    circleAverage (fun z ↦ Real.log ‖z - z₀‖) 0 R =
      if R ≤ ‖z₀‖ then Real.log ‖z₀‖ else Real.log R := by
  rw [jensen_circleAverage_sub_radius hR z₀]
  split_ifs with h
  · rw [max_eq_left h]
  · rw [max_eq_right (le_of_not_ge h)]

/-- Scaled Jensen's formula on $|z| = R$ ($R > 0$) in $\max(\log|z_0|, \log R)$ form for
$z_0 \neq 0$. -/
theorem jensen_circleAverage_sub_radius_of_ne_zero {R : ℝ} (hR : 0 < R) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    circleAverage (fun z ↦ Real.log ‖z - z₀‖) 0 R = max (Real.log ‖z₀‖) (Real.log R) := by
  rw [jensen_circleAverage_sub_radius hR z₀]
  by_cases h : R ≤ ‖z₀‖
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hR h)]
  · push Not at h
    rw [max_eq_right h.le, max_eq_right (Real.log_le_log (norm_pos_iff.mpr hz₀) h.le)]

/-- Scaled Jensen's formula for $z + z_0$ on $|z| = R$ ($R > 0$). -/
theorem jensen_circleAverage_add_radius {R : ℝ} (hR : 0 < R) (z₀ : ℂ) :
    circleAverage (fun z ↦ Real.log ‖z + z₀‖) 0 R = Real.log (max ‖z₀‖ R) := by
  have h := jensen_circleAverage_sub_radius hR (-z₀)
  simpa [sub_neg_eq_add, norm_neg] using h

/-- Scaled Jensen's formula for $z + z_0$ on $|z| = R$ ($R > 0$) for $z_0 \neq 0$. -/
theorem jensen_circleAverage_add_radius_of_ne_zero {R : ℝ} (hR : 0 < R) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    circleAverage (fun z ↦ Real.log ‖z + z₀‖) 0 R = max (Real.log ‖z₀‖) (Real.log R) := by
  have h := jensen_circleAverage_sub_radius_of_ne_zero hR (neg_ne_zero.mpr hz₀)
  simpa [sub_neg_eq_add, norm_neg] using h

private lemma fourier_one_eq_toCircle (θ : UnitAddCircle) :
    (fourier 1 θ : ℂ) = (AddCircle.toCircle θ : ℂ) := by
  induction θ using QuotientAddGroup.induction_on with
  | H t =>
    rw [fourier_coe_apply, AddCircle.toCircle_apply_mk, Circle.coe_exp]
    congr 1
    push_cast
    ring

/-- Bridge between the Haar integral over `UnitAddCircle` and `Real.circleAverage` on the circle
of radius $R$ centered at $0$. -/
theorem integral_unitAddCircle_eq_circleAverage {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {R : ℝ} (f : ℂ → E) :
    (∫ θ : UnitAddCircle, f ((R : ℂ) * fourier 1 θ)) = circleAverage f 0 R := by
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)), ENNReal.ofReal_one, one_smul]
  rw [hvol]
  have h := AddCircle.integral_haarAddCircle_comp_toCircle (T := (1 : ℝ)) f 0 R
  simpa only [add_zero, ← fourier_one_eq_toCircle] using h

/-! ### §2.2 Bloch–Wigner Dilogarithm -/

/-- Reflection symmetry $D(\bar z) = -D(z)$. -/
theorem blochWigner_conj_eq_neg (z : ℂ) :
    blochWigner (starRingEnd ℂ z) = -blochWigner z :=
  TauCeti.Polylog.blochWigner_conj z

/-- Vanishing on the real line: $D(r) = 0$ for all $r \in \mathbb{R}$. -/
theorem blochWigner_ofReal_eq_zero (r : ℝ) : blochWigner (r : ℂ) = 0 :=
  TauCeti.Polylog.blochWigner_ofReal r

/-- $D(0) = 0$. -/
theorem blochWigner_zero_eq : blochWigner 0 = 0 :=
  TauCeti.Polylog.blochWigner_zero

/-- $D(1) = 0$. -/
theorem blochWigner_one_eq : blochWigner 1 = 0 :=
  TauCeti.Polylog.blochWigner_one

/-- Global continuity of the Bloch–Wigner dilogarithm on $\mathbb{C}$. -/
theorem continuous_blochWigner_paper : Continuous blochWigner :=
  TauCeti.Polylog.continuous_blochWigner

/-- Continuous extension to $\infty$: $D(z) \to 0$ as $|z| \to \infty$. -/
theorem tendsto_blochWigner_cocompact :
    Filter.Tendsto blochWigner (Filter.cocompact ℂ) (nhds 0) := by
  have heq : blochWigner = fun z : ℂ ↦ -blochWigner z⁻¹ := by
    ext z; linarith [TauCeti.Polylog.blochWigner_inv z]
  rw [heq]
  have hinv : Filter.Tendsto (fun z : ℂ ↦ z⁻¹) (Filter.cocompact ℂ) (nhds 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact Filter.tendsto_inv₀_cobounded
  have h0 : Filter.Tendsto (fun z : ℂ ↦ -blochWigner z) (nhds 0) (nhds 0) := by
    have hc : ContinuousAt (fun z : ℂ ↦ -blochWigner z) 0 :=
      TauCeti.Polylog.continuous_blochWigner.continuousAt.neg
    simpa [ContinuousAt, TauCeti.Polylog.blochWigner_zero] using hc
  exact h0.comp hinv

/-! ### §2.3 Differential Form $\eta(f, g)$, Lemma 2.1, and Remark 2.2 -/

/-- The real differential 1-form $d\arg g$ at $z \in \mathbb{C}$, defined by
$(d\arg g)_z(v) = \mathrm{Im}\left(\frac{g'(z)}{g(z)}\,v\right)$. -/
def dArgForm (g : ℂ → ℂ) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ (deriv g z / g z))

/-- The real differential 1-form $\eta(f, g) := \log|f|\,d\arg g - \log|g|\,d\arg f$. -/
def etaForm (f g : ℂ → ℂ) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  Real.log ‖f z‖ • dArgForm g z - Real.log ‖g z‖ • dArgForm f z

/-- Pullback of $d\arg g$ along a curve $\gamma : \mathbb{R} \to \mathbb{C}$ at $t \in \mathbb{R}$.
-/
def dArgPullback (g : ℂ → ℂ) (γ : ℝ → ℂ) (t : ℝ) : ℝ :=
  dArgForm g (γ t) (deriv γ t)

/-- Pullback of $\eta(f, g)$ along a curve $\gamma : \mathbb{R} \to \mathbb{C}$ at
$t \in \mathbb{R}$. -/
def etaPullback (f g : ℂ → ℂ) (γ : ℝ → ℂ) (t : ℝ) : ℝ :=
  etaForm f g (γ t) (deriv γ t)

theorem dArgForm_def (g : ℂ → ℂ) (z : ℂ) :
    dArgForm g z = Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ (deriv g z / g z)) := by rfl

@[simp] theorem dArgForm_apply (g : ℂ → ℂ) (z v : ℂ) :
    dArgForm g z v = (deriv g z / g z * v).im := by rfl

theorem etaForm_def (f g : ℂ → ℂ) (z : ℂ) :
    etaForm f g z = Real.log ‖f z‖ • dArgForm g z - Real.log ‖g z‖ • dArgForm f z := by rfl

@[simp] theorem etaForm_apply (f g : ℂ → ℂ) (z v : ℂ) :
    etaForm f g z v =
      Real.log ‖f z‖ * (deriv g z / g z * v).im - Real.log ‖g z‖ * (deriv f z / f z * v).im := by
  simp [etaForm_def]

theorem dArgPullback_def (g : ℂ → ℂ) (γ : ℝ → ℂ) (t : ℝ) :
    dArgPullback g γ t = dArgForm g (γ t) (deriv γ t) := by rfl

theorem etaPullback_def (f g : ℂ → ℂ) (γ : ℝ → ℂ) (t : ℝ) :
    etaPullback f g γ t = etaForm f g (γ t) (deriv γ t) := by rfl

/-- $d\arg$ vanishes on any constant function. -/
@[simp] theorem dArgForm_const (c z : ℂ) : dArgForm (fun _ ↦ c) z = 0 := by
  ext v
  simp [dArgForm_apply]

/-- Additivity of $d\arg$ on products of complex-differentiable nonzero functions. -/
theorem dArgForm_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z)
    (hg : DifferentiableAt ℂ g z) (hf0 : f z ≠ 0) (hg0 : g z ≠ 0) :
    dArgForm (fun w ↦ f w * g w) z = dArgForm f z + dArgForm g z := by
  ext v
  simp only [dArgForm_apply, FunLike.coe_add, Pi.add_apply]
  have hd : deriv (fun w ↦ f w * g w) z = deriv f z * g z + f z * deriv g z :=
    deriv_fun_mul hf hg
  rw [hd]
  have hq : (deriv f z * g z + f z * deriv g z) / (f z * g z) =
      deriv f z / f z + deriv g z / g z := by
    field_simp [hf0, hg0]
  rw [hq, add_mul, Complex.add_im]

/-- $d\arg(f^{-1}) = -d\arg f$ for a complex-differentiable nonzero function. -/
theorem dArgForm_inv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) (hf0 : f z ≠ 0) :
    dArgForm (fun w ↦ (f w)⁻¹) z = -dArgForm f z := by
  ext v
  simp only [dArgForm_apply, FunLike.coe_neg, Pi.neg_apply]
  have hd : deriv (fun w ↦ (f w)⁻¹) z = -deriv f z / (f z) ^ 2 := deriv_fun_inv'' hf hf0
  rw [hd]
  have hq : (-deriv f z / (f z) ^ 2) / (f z)⁻¹ = -(deriv f z / f z) := by
    field_simp [hf0]
  rw [hq, neg_mul, Complex.neg_im]

/-- $d\arg(f / g) = d\arg f - d\arg g$ for complex-differentiable nonzero functions. -/
theorem dArgForm_div {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z)
    (hg : DifferentiableAt ℂ g z) (hf0 : f z ≠ 0) (hg0 : g z ≠ 0) :
    dArgForm (fun w ↦ f w / g w) z = dArgForm f z - dArgForm g z := by
  have heq : (fun w ↦ f w / g w) = fun w ↦ f w * (g w)⁻¹ := by
    ext w; exact div_eq_mul_inv _ _
  have hg_inv : DifferentiableAt ℂ (fun w ↦ (g w)⁻¹) z := hg.fun_inv hg0
  rw [heq, dArgForm_mul hf hg_inv hf0 (inv_ne_zero hg0), dArgForm_inv hg hg0, sub_eq_add_neg]

/-- **Lemma 2.1 (1)**: antisymmetry $\eta(f, g) = -\eta(g, f)$. -/
theorem etaForm_antisymm (f g : ℂ → ℂ) (z : ℂ) : etaForm f g z = -etaForm g f z := by
  simp [etaForm_def, neg_sub]

/-- Antisymmetry of the pullback $\eta(f, g)$ along any curve $\gamma$. -/
theorem etaPullback_antisymm (f g : ℂ → ℂ) (γ : ℝ → ℂ) (t : ℝ) :
    etaPullback f g γ t = -etaPullback g f γ t := by
  rw [etaPullback_def, etaPullback_def, etaForm_antisymm f g]
  simp

/-- **Lemma 2.1 (2)**: bilinearity under multiplication,
$\eta(fg, hv) = \eta(f, h) + \eta(g, h) + \eta(f, v) + \eta(g, v)$. -/
theorem etaForm_mul {f g h v : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z)
    (hh : DifferentiableAt ℂ h z) (hv : DifferentiableAt ℂ v z)
    (hf0 : f z ≠ 0) (hg0 : g z ≠ 0) (hh0 : h z ≠ 0) (hv0 : v z ≠ 0) :
    etaForm (fun w ↦ f w * g w) (fun w ↦ h w * v w) z =
      etaForm f h z + etaForm g h z + etaForm f v z + etaForm g v z := by
  simp only [etaForm_def, dArgForm_mul hf hg hf0 hg0, dArgForm_mul hh hv hh0 hv0, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hf0) (norm_ne_zero_iff.mpr hg0),
    Real.log_mul (norm_ne_zero_iff.mpr hh0) (norm_ne_zero_iff.mpr hv0)]
  ext u
  simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- Multiplicativity of $\eta$ in the first argument. -/
theorem etaForm_mul_left {f g h : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z)
    (hg : DifferentiableAt ℂ g z) (hh : DifferentiableAt ℂ h z)
    (hf0 : f z ≠ 0) (hg0 : g z ≠ 0) (hh0 : h z ≠ 0) :
    etaForm (fun w ↦ f w * g w) h z = etaForm f h z + etaForm g h z := by
  have h1 := etaForm_mul hf hg hh (differentiableAt_const (1 : ℂ)) hf0 hg0 hh0 one_ne_zero
  simp only [mul_one] at h1
  have h0f : etaForm f (fun _ ↦ (1 : ℂ)) z = 0 := by simp [etaForm_def]
  have h0g : etaForm g (fun _ ↦ (1 : ℂ)) z = 0 := by simp [etaForm_def]
  rw [h1, h0f, h0g, add_zero, add_zero]

/-- Multiplicativity of $\eta$ in the second argument. -/
theorem etaForm_mul_right {f h v : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z)
    (hh : DifferentiableAt ℂ h z) (hv : DifferentiableAt ℂ v z)
    (hf0 : f z ≠ 0) (hh0 : h z ≠ 0) (hv0 : v z ≠ 0) :
    etaForm f (fun w ↦ h w * v w) z = etaForm f h z + etaForm f v z := by
  rw [etaForm_antisymm, etaForm_mul_left hh hv hf hh0 hv0 hf0, etaForm_antisymm h f,
    etaForm_antisymm v f]
  abel

/-- **Lemma 2.1 (3)**: $\eta(a, b) = 0$ for constant functions. -/
@[simp] theorem etaForm_const (a b z : ℂ) : etaForm (fun _ ↦ a) (fun _ ↦ b) z = 0 := by
  simp [etaForm_def]

/-- **Remark 2.2**: $\eta(c, g) = \log|c|\,d\arg g$ for any constant $c$. -/
theorem etaForm_const_left (c : ℂ) (g : ℂ → ℂ) (z : ℂ) :
    etaForm (fun _ ↦ c) g z = Real.log ‖c‖ • dArgForm g z := by
  simp [etaForm_def]

/-- $\eta(f, c) = -\log|c|\,d\arg f$ for any constant $c$. -/
theorem etaForm_const_right (f : ℂ → ℂ) (c : ℂ) (z : ℂ) :
    etaForm f (fun _ ↦ c) z = -(Real.log ‖c‖ • dArgForm f z) := by
  simp [etaForm_def]

/-- **Remark 2.2**: $\eta(\nu, g) = 0$ for any unit-modulus constant $\nu$. -/
theorem etaForm_unit_const_left {ν : ℂ} (hν : ‖ν‖ = 1) (g : ℂ → ℂ) (z : ℂ) :
    etaForm (fun _ ↦ ν) g z = 0 := by
  rw [etaForm_const_left, hν, Real.log_one, zero_smul]

/-- **Remark 2.2**: $\eta(f, \nu) = 0$ for any unit-modulus constant $\nu$. -/
theorem etaForm_unit_const_right (f : ℂ → ℂ) {ν : ℂ} (hν : ‖ν‖ = 1) (z : ℂ) :
    etaForm f (fun _ ↦ ν) z = 0 := by
  rw [etaForm_const_right, hν, Real.log_one, zero_smul, neg_zero]

/-- Quotient rule for $\eta$ with nonzero constant denominators (used in §2.4):
$\eta(f/a, g/b) = \eta(f, g) - \eta(a, g) - \eta(f, b)$. -/
theorem etaForm_div_consts {f g : ℂ → ℂ} {a b z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z)
    (hf0 : f z ≠ 0) (hg0 : g z ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    etaForm (fun w ↦ f w / a) (fun w ↦ g w / b) z =
      etaForm f g z - etaForm (fun _ ↦ a) g z - etaForm f (fun _ ↦ b) z := by
  have heq1 : (fun w ↦ f w / a) = fun w ↦ f w * a⁻¹ := by ext w; exact div_eq_mul_inv _ _
  have heq2 : (fun w ↦ g w / b) = fun w ↦ g w * b⁻¹ := by ext w; exact div_eq_mul_inv _ _
  rw [heq1, heq2, etaForm_mul hf (differentiableAt_const a⁻¹) hg (differentiableAt_const b⁻¹)
    hf0 (inv_ne_zero ha) hg0 (inv_ne_zero hb), etaForm_const, add_zero]
  rw [etaForm_const_left a⁻¹, etaForm_const_left a, etaForm_const_right f b⁻¹,
    etaForm_const_right f b, norm_inv, norm_inv, Real.log_inv, Real.log_inv]
  ext u
  simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_neg, FunLike.coe_smul, Pi.add_apply,
    Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_log_norm {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ ↦ Real.log ‖w‖)
      (Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ z⁻¹)) z := by
  have hre : HasFDerivAt (fun w : ℂ ↦ w.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt (fun w : ℂ ↦ w.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have hsq : HasFDerivAt (fun w : ℂ ↦ w.re ^ 2 + w.im ^ 2)
      ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z := by
    have h1 := (hre.pow 2).fun_add (him.pow 2)
    refine h1.congr_fderiv ?_
    ext v; simp [pow_one]
  have hns_pos : 0 < z.re ^ 2 + z.im ^ 2 := by
    have h := Complex.normSq_pos.mpr hz
    rwa [Complex.normSq_apply, ← sq, ← sq] at h
  have hfun : (fun w : ℂ ↦ Real.log ‖w‖) =
      fun w : ℂ ↦ (2 : ℝ)⁻¹ * Real.log (w.re ^ 2 + w.im ^ 2) := by
    ext w
    rw [← div_eq_inv_mul, ← Real.log_sqrt (by positivity), Complex.norm_def,
      Complex.normSq_apply, ← sq, ← sq]
  rw [hfun]
  have hlog : HasFDerivAt (fun w : ℂ ↦ (2 : ℝ)⁻¹ * Real.log (w.re ^ 2 + w.im ^ 2))
      ((2 : ℝ)⁻¹ • ((z.re ^ 2 + z.im ^ 2)⁻¹ •
        ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM))) z := by
    have h1 : HasFDerivAt (Real.log ∘ fun w : ℂ ↦ w.re ^ 2 + w.im ^ 2)
        ((z.re ^ 2 + z.im ^ 2)⁻¹ •
          ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM)) z :=
      (Real.hasDerivAt_log hns_pos.ne').comp_hasFDerivAt z hsq
    simpa [Function.comp_def] using h1.const_mul (2 : ℝ)⁻¹
  refine hlog.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, FunLike.coe_add, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply', Complex.reCLM_apply, Complex.imCLM_apply, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, Complex.mul_re, Complex.inv_re, Complex.inv_im,
    Complex.normSq_apply, ← sq]
  field_simp [hns_pos.ne']
  ring

private lemma hasFDerivAt_log_norm_comp {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hf0 : f z ≠ 0) :
    HasFDerivAt (fun w : ℂ ↦ Real.log ‖f w‖)
      (Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (deriv f z / f z))) z := by
  have hfR : HasFDerivAt f (ContinuousLinearMap.mul ℝ ℂ (deriv f z)) z := by
    refine (hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
    ext v; simp [mul_comm]
  have hcomp := (hasFDerivAt_log_norm hf0).comp z hfR
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', Complex.reCLM_apply]
  congr 1
  rw [div_eq_mul_inv]
  ring

private def imMulCLM : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.imCLM).comp (ContinuousLinearMap.mul ℝ ℂ)

private lemma imMulCLM_apply (a v : ℂ) : imMulCLM a v = (a * v).im := rfl

private lemma hasFDerivAt_dArgForm {g : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (hU : IsOpen U) (hz : z ∈ U) (hg : DifferentiableOn ℂ g U) (hg0 : ∀ w ∈ U, g w ≠ 0) :
    HasFDerivAt (dArgForm g)
      (imMulCLM.comp (ContinuousLinearMap.mul ℝ ℂ (deriv (fun w ↦ deriv g w / g w) z))) z := by
  have hg_an : AnalyticAt ℂ g z := hg.analyticAt (hU.mem_nhds hz)
  have hdg : DifferentiableAt ℂ (deriv g) z := hg_an.deriv.differentiableAt
  have hq : DifferentiableAt ℂ (fun w ↦ deriv g w / g w) z :=
    hdg.fun_div (hg.differentiableAt (hU.mem_nhds hz)) (hg0 z hz)
  have hqR : HasFDerivAt (fun w ↦ deriv g w / g w)
      (ContinuousLinearMap.mul ℝ ℂ (deriv (fun w ↦ deriv g w / g w) z)) z := by
    refine (hq.hasDerivAt.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
    ext v; simp [mul_comm]
  have heq : dArgForm g = fun w ↦ imMulCLM (deriv g w / g w) := by
    ext w v; rfl
  rw [heq]
  exact imMulCLM.hasFDerivAt.comp z hqR

/-- **Lemma 2.1 (4)**: for holomorphic nowhere-vanishing functions $f, g$ on an
open neighborhood $U$ of $z$, the 1-form $\eta(f, g)$ is closed at $z$, i.e., its exterior
derivative $d\eta(f, g)_z(v, w) = (D\eta(f, g)_z v)(w) - (D\eta(f, g)_z w)(v)$ vanishes identically.
-/
theorem etaForm_closed {f g : ℂ → ℂ} {U : Set ℂ} {z : ℂ} (hU : IsOpen U) (hz : z ∈ U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hf0 : ∀ w ∈ U, f w ≠ 0) (hg0 : ∀ w ∈ U, g w ≠ 0) (v w : ℂ) :
    fderiv ℝ (etaForm f g) z v w = fderiv ℝ (etaForm f g) z w v := by
  have hf_at : DifferentiableAt ℂ f z := hf.differentiableAt (hU.mem_nhds hz)
  have hg_at : DifferentiableAt ℂ g z := hg.differentiableAt (hU.mem_nhds hz)
  have hlf := hasFDerivAt_log_norm_comp hf_at (hf0 z hz)
  have hlg := hasFDerivAt_log_norm_comp hg_at (hg0 z hz)
  have hdf := hasFDerivAt_dArgForm hU hz hf hf0
  have hdg := hasFDerivAt_dArgForm hU hz hg hg0
  have heta : HasFDerivAt (etaForm f g)
      ((Real.log ‖f z‖ • (imMulCLM.comp (ContinuousLinearMap.mul ℝ ℂ
            (deriv (fun u ↦ deriv g u / g u) z))) +
          (Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (deriv f z / f z))).smulRight
            (dArgForm g z)) -
        (Real.log ‖g z‖ • (imMulCLM.comp (ContinuousLinearMap.mul ℝ ℂ
            (deriv (fun u ↦ deriv f u / f u) z))) +
          (Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (deriv g z / g z))).smulRight
            (dArgForm f z))) z := by
    have h1 := (hlf.fun_smul hdg).fun_sub (hlg.fun_smul hdf)
    have hfun : (fun u ↦ Real.log ‖f u‖ • dArgForm g u - Real.log ‖g u‖ • dArgForm f u) =
        etaForm f g := by ext u x; rfl
    rwa [hfun] at h1
  rw [heta.fderiv]
  set F := deriv f z / f z
  set G := deriv g z / g z
  set F' := deriv (fun u ↦ deriv f u / f u) z
  set G' := deriv (fun u ↦ deriv g u / g u) z
  simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.mul_apply', Complex.reCLM_apply,
    imMulCLM_apply, dArgForm_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hG' : (G' * v * w).im = (G' * w * v).im := by rw [mul_right_comm]
  have hF' : (F' * v * w).im = (F' * w * v).im := by rw [mul_right_comm]
  have hcross : (F * v).re * (G * w).im - (G * v).re * (F * w).im =
      (F * w).re * (G * v).im - (G * w).re * (F * v).im := by
    have hmul : ((F * v) * (G * w)).im = ((F * w) * (G * v)).im := by congr 1; ring
    rw [Complex.mul_im (F * v) (G * w), Complex.mul_im (F * w) (G * v)] at hmul
    linarith
  rw [hG', hF']
  linarith

private lemma inv_one_sub_mem_slitPlane_of_not_slit {z : ℂ} (hz1 : z ≠ 1)
    (h1z : 1 - z ∉ Complex.slitPlane) : 1 - z⁻¹ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at h1z ⊢
  push Not at h1z
  have hz_im : z.im = 0 := by
    have := h1z.2
    simp only [Complex.sub_im, Complex.one_im, zero_sub, neg_eq_zero] at this
    exact this
  have hz_re : 1 < z.re := by
    have hle : 1 ≤ z.re := by
      have := h1z.1
      simp only [Complex.sub_re, Complex.one_re, sub_nonpos] at this
      exact this
    refine lt_of_le_of_ne hle ?_
    intro heq
    exact hz1 (Complex.ext heq.symm hz_im)
  left
  have hinv_re : (z⁻¹).re = z.re⁻¹ := by
    have hne : z.re ≠ 0 := by linarith
    rw [Complex.inv_re, Complex.normSq_apply, hz_im, mul_zero, add_zero]
    field_simp [hne]
  simp only [Complex.sub_re, Complex.one_re, hinv_re, sub_pos]
  exact inv_lt_one_of_one_lt₀ hz_re

private lemma hasFDerivAt_blochWigner_of_slit {z : ℂ} (hz0 : z ≠ 0)
    (h1z : 1 - z ∈ Complex.slitPlane) :
    HasFDerivAt blochWigner (etaForm id (fun w ↦ 1 - w) z) z := by
  have hd_poly : HasFDerivAt (polylog 2)
      (ContinuousLinearMap.mul ℝ ℂ (-Complex.log (1 - z) / z)) z := by
    refine ((hasDerivAt_polylog_two h1z hz0).hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
    ext v; simp [mul_comm]
  have hd_im : HasFDerivAt (fun w : ℂ ↦ (polylog 2 w).im)
      (Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ (-Complex.log (1 - z) / z))) z :=
    Complex.imCLM.hasFDerivAt.comp z hd_poly
  have hd_sub : HasFDerivAt (fun w : ℂ ↦ 1 - w) (-ContinuousLinearMap.id ℝ ℂ) z := by
    simpa using (hasFDerivAt_const (1 : ℂ) z).fun_sub (hasFDerivAt_id (𝕜 := ℝ) z)
  have hd_log : HasFDerivAt (fun w : ℂ ↦ Complex.log (1 - w))
      ((ContinuousLinearMap.mul ℝ ℂ (1 - z)⁻¹).comp (-ContinuousLinearMap.id ℝ ℂ)) z := by
    have hlogC : HasFDerivAt Complex.log (ContinuousLinearMap.mul ℝ ℂ (1 - z)⁻¹) (1 - z) := by
      refine ((Complex.hasDerivAt_log h1z).hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
      ext v; simp [mul_comm]
    exact hlogC.comp z hd_sub
  have hd_arg : HasFDerivAt (fun w : ℂ ↦ Complex.arg (1 - w))
      (Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (1 - z)⁻¹).comp
        (-ContinuousLinearMap.id ℝ ℂ))) z := by
    have heq : (fun w : ℂ ↦ Complex.arg (1 - w)) = fun w : ℂ ↦ (Complex.log (1 - w)).im := by
      ext w; exact (Complex.log_im _).symm
    rw [heq]
    exact Complex.imCLM.hasFDerivAt.comp z hd_log
  have hbw : blochWigner =
      fun w : ℂ ↦ (polylog 2 w).im + Complex.arg (1 - w) * Real.log ‖w‖ := by
    ext w; exact blochWigner_def w
  rw [hbw]
  refine (hd_im.fun_add (hd_arg.fun_mul (hasFDerivAt_log_norm hz0))).congr_fderiv ?_
  ext v
  have h1 : deriv (fun w : ℂ ↦ 1 - w) z = -1 := by
    simp
  simp only [FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply', FunLike.coe_neg, ContinuousLinearMap.id_apply,
    Complex.imCLM_apply, Complex.reCLM_apply, etaForm_apply, deriv_id, id_eq, h1, Pi.add_apply,
    Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  have hprod : -Complex.log (1 - z) / z * v = -(Complex.log (1 - z) * (z⁻¹ * v)) := by
    field_simp [hz0]
  rw [hprod, Complex.neg_im, Complex.mul_im, Complex.log_re, Complex.log_im]
  have h2 : (1 - z)⁻¹ * -v = -1 / (1 - z) * v := by ring
  have h3 : (1 : ℂ) / z * v = z⁻¹ * v := by ring
  rw [h2, h3]
  ring

/-- Global real Fréchet differentiability of the Bloch–Wigner dilogarithm on
$\mathbb{C} \setminus \{0, 1\}$: $dD_z = \eta(\mathrm{id}, 1 - \mathrm{id})_z$. -/
theorem hasFDerivAt_blochWigner {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    HasFDerivAt blochWigner (etaForm id (fun w ↦ 1 - w) z) z := by
  by_cases h1z : 1 - z ∈ Complex.slitPlane
  · exact hasFDerivAt_blochWigner_of_slit hz0 h1z
  · have heq : blochWigner = fun w : ℂ ↦ -blochWigner w⁻¹ := by
      ext w; linarith [blochWigner_inv w]
    rw [heq]
    have hinv : HasFDerivAt (fun w : ℂ ↦ w⁻¹)
        (ContinuousLinearMap.mul ℝ ℂ (-(z ^ 2)⁻¹)) z := by
      refine ((hasDerivAt_inv hz0).hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
      ext v; simp [mul_comm]
    have hcomp :=
      ((hasFDerivAt_blochWigner_of_slit (inv_ne_zero hz0)
        (inv_one_sub_mem_slitPlane_of_not_slit hz1 h1z)).comp z hinv).neg
    refine hcomp.congr_fderiv ?_
    ext v
    have h1 : deriv (fun w : ℂ ↦ 1 - w) z = -1 := by simp
    have h2 : deriv (fun w : ℂ ↦ 1 - w) z⁻¹ = -1 := by simp
    simp only [FunLike.coe_neg, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', etaForm_apply, deriv_id, id_eq, h1, h2, Pi.neg_apply]
    have h1z0 : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    have hsub_ne : 1 - z⁻¹ ≠ 0 := fun h ↦
      hz1 (by simpa using congrArg Inv.inv (eq_of_sub_eq_zero h).symm)
    have hq1 : (1 : ℂ) / z⁻¹ * (-(z ^ 2)⁻¹ * v) = -(1 / z * v) := by
      field_simp [hz0]
    have hq2 : -1 / (1 - z⁻¹) * (-(z ^ 2)⁻¹ * v) = -(1 / z * v) + (-1 / (1 - z) * v) := by
      field_simp [hz0, h1z0, hsub_ne]; ring
    have hlog2 : Real.log ‖1 - z⁻¹‖ = Real.log ‖1 - z‖ - Real.log ‖z‖ := by
      rw [show 1 - z⁻¹ = -(1 - z) / z by field_simp [hz0]; ring, norm_div, norm_neg,
        Real.log_div (norm_ne_zero_iff.mpr h1z0) (norm_ne_zero_iff.mpr hz0)]
    rw [hq1, hq2, norm_inv, Real.log_inv, hlog2]
    simp only [Complex.add_im, Complex.neg_im]
    ring

/-- **Lemma 2.1 (5)**: for $f$ complex-differentiable at $z$ with
$f(z) \notin \{0, 1\}$, $d(D \circ f)_z = \eta(f, 1 - f)_z$. -/
theorem etaForm_self_one_sub {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z)
    (hf0 : f z ≠ 0) (hf1 : f z ≠ 1) :
    HasFDerivAt (fun w ↦ blochWigner (f w)) (etaForm f (fun w ↦ 1 - f w) z) z := by
  have hfR : HasFDerivAt f (ContinuousLinearMap.mul ℝ ℂ (deriv f z)) z := by
    refine (hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
    ext v; simp [mul_comm]
  refine ((hasFDerivAt_blochWigner hf0 hf1).comp z hfR).congr_fderiv ?_
  ext v
  have h1 : deriv (fun w : ℂ ↦ 1 - w) (f z) = -1 := by simp
  have h2 : deriv (fun w : ℂ ↦ 1 - f w) z = -deriv f z := by
    have := (hf.hasDerivAt.const_sub (1 : ℂ)).deriv
    simp [this]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', etaForm_apply,
    deriv_id, id_eq, h1, h2]
  have ha : -1 / (1 - f z) * (deriv f z * v) = -deriv f z / (1 - f z) * v := by ring
  have hb : (1 : ℂ) / f z * (deriv f z * v) = deriv f z / f z * v := by ring
  rw [ha, hb]

/-- Curve-pullback form of **Lemma 2.1 (5)**: along any differentiable path
$\gamma : \mathbb{R} \to \mathbb{C}$, $\frac{d}{dt} D(f(\gamma(t))) = \eta(f, 1 - f)(\gamma'(t))$.
-/
theorem hasDerivAt_blochWigner_comp_etaPullback {f : ℂ → ℂ} {γ : ℝ → ℂ} {t : ℝ}
    (hf : DifferentiableAt ℂ f (γ t)) (hγ : DifferentiableAt ℝ γ t)
    (hf0 : f (γ t) ≠ 0) (hf1 : f (γ t) ≠ 1) :
    HasDerivAt (fun s ↦ blochWigner (f (γ s)))
      (etaPullback f (fun w ↦ 1 - f w) γ t) t := by
  have h := (etaForm_self_one_sub hf hf0 hf1).comp_hasDerivAt t hγ.hasDerivAt
  simpa [Function.comp_def, etaPullback_def] using h

/-! ### §2.3–2.4 Jensen and $\eta$-Form Reductions on Circles -/

/-- Pullback of $d\arg(w / a)$ along `circleMap 0 a` equals $1$. -/
theorem dArgPullback_div_const_circleMap {a : ℝ} (ha : 0 < a) (t : ℝ) :
    dArgPullback (fun w ↦ w / (a : ℂ)) (circleMap 0 a) t = 1 := by
  rw [dArgPullback_def, dArgForm_apply]
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hd1 : deriv (fun w : ℂ ↦ w / (a : ℂ)) (circleMap 0 a t) = (a : ℂ)⁻¹ := by
    simp [one_div]
  have hd2 : deriv (circleMap 0 a) t = circleMap 0 a t * Complex.I := by
    simp [circleMap_zero]
  have hne : circleMap 0 a t ≠ 0 := circleMap_ne_center ha.ne'
  rw [hd1, hd2]
  have hcalc : (a : ℂ)⁻¹ / (circleMap 0 a t / (a : ℂ)) * (circleMap 0 a t * Complex.I) =
      Complex.I := by
    field_simp [ha_ne, hne]
  rw [hcalc, Complex.I_im]

/-- Pullback of $d\arg(\mathrm{id})$ along `circleMap 0 a` equals $1$. -/
theorem dArgPullback_id_circleMap {a : ℝ} (ha : 0 < a) (t : ℝ) :
    dArgPullback id (circleMap 0 a) t = 1 := by
  rw [dArgPullback_def, dArgForm_apply]
  have hd2 : deriv (circleMap 0 a) t = circleMap 0 a t * Complex.I := by
    simp [circleMap_zero]
  have hne : circleMap 0 a t ≠ 0 := circleMap_ne_center ha.ne'
  rw [deriv_id, id_eq, hd2]
  have hcalc : (1 : ℂ) / circleMap 0 a t * (circleMap 0 a t * Complex.I) = Complex.I := by
    field_simp [hne]
  rw [hcalc, Complex.I_im]

/-- Pullback identity on the circle $|x| = a$ (used in `\label{ATMM}`):
$\eta(x/a, y/b)(\gamma'(t)) = -\log(|y(a e^{it})|/b)$. -/
theorem etaPullback_div_circleMap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y : ℂ → ℂ) (t : ℝ) :
    etaPullback (fun w ↦ w / (a : ℂ)) (fun w ↦ y w / (b : ℂ)) (circleMap 0 a) t =
      -Real.log (‖y (circleMap 0 a t)‖ / b) := by
  rw [etaPullback_def, etaForm_def]
  simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hnorm1 : ‖circleMap 0 a t / (a : ℂ)‖ = 1 := by
    rw [norm_div, norm_circleMap_zero, abs_of_pos ha, Complex.norm_real,
      Real.norm_of_nonneg ha.le, div_self ha.ne']
  have hnorm2 : ‖y (circleMap 0 a t) / (b : ℂ)‖ = ‖y (circleMap 0 a t)‖ / b := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hb.le]
  have hdarg : dArgForm (fun w ↦ w / (a : ℂ)) (circleMap 0 a t) (deriv (circleMap 0 a) t) = 1 :=
    dArgPullback_div_const_circleMap ha t
  rw [hnorm1, Real.log_one, zero_mul, zero_sub, hnorm2, hdarg, mul_one]

/-- Unit-circle pullback identity (used in `\label{stndrd mm}`):
$\eta(x, y)(\gamma'(t)) = -\log|y(e^{it})|$. -/
theorem etaPullback_id_unitCircleMap (y : ℂ → ℂ) (t : ℝ) :
    etaPullback id y (circleMap 0 1) t = -Real.log ‖y (circleMap 0 1 t)‖ := by
  have h := etaPullback_div_circleMap zero_lt_one zero_lt_one y t
  have h1 : (fun w : ℂ ↦ w / ((1 : ℝ) : ℂ)) = id := by ext w; simp
  have h2 : (fun w : ℂ ↦ y w / ((1 : ℝ) : ℂ)) = y := by ext w; simp
  rw [h1, h2] at h
  simpa [div_one] using h

private lemma poly_multiset_prod_comp (s : Multiset (Polynomial ℂ)) (q : Polynomial ℂ) :
    s.prod.comp q = (s.map fun f ↦ f.comp q).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons f s ih => rw [Multiset.prod_cons, Polynomial.mul_comp, ih, Multiset.map_cons,
      Multiset.prod_cons]

private lemma multiset_map_add_const_sum (s : Multiset ℂ) (c : ℝ) (f : ℂ → ℝ) :
    (s.map fun r ↦ c + f r).sum = (s.card : ℝ) * c + (s.map f).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons r s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.map_cons,
      Multiset.sum_cons, ih]
    push_cast
    ring

/-- Jensen's formula for a general complex polynomial $p \in \mathbb{C}[X]$ on $|z| = R$ ($R > 0$):
$\frac{1}{2\pi i}\int_{|z|=R} \log|p(z)|\,\frac{dz}{z} =
\log|a_d| + \sum_{p(r)=0} \log \max(|r|, R)$. -/
theorem circleAverage_log_norm_eval_poly {R : ℝ} (hR : 0 < R) (p : Polynomial ℂ) :
    circleAverage (fun z ↦ Real.log ‖p.eval z‖) 0 R =
      Real.log ‖p.leadingCoeff‖ + (p.roots.map fun r ↦ Real.log (max ‖r‖ R)).sum := by
  by_cases hp : p = 0
  · subst hp; simp [Real.circleAverage_const]
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  rw [Real.circleAverage_eq_circleAverage_zero_one]
  set q : Polynomial ℂ := p.comp (Polynomial.C (R : ℂ) * Polynomial.X)
  have heval : (fun z : ℂ ↦ Real.log ‖p.eval ((R : ℂ) * z + 0)‖) =
      fun z : ℂ ↦ Real.log ‖q.eval z‖ := by
    ext z; simp [q, Polynomial.eval_comp]
  rw [heval, ← Polynomial.logMahlerMeasure_def]
  have hsplit : p = Polynomial.C p.leadingCoeff *
      (p.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod :=
    (IsAlgClosed.splits p).eq_prod_roots
  have hq_eq : q = Polynomial.C p.leadingCoeff *
      (p.roots.map fun r ↦ Polynomial.C (R : ℂ) * Polynomial.X + Polynomial.C (-r)).prod := by
    have hcomp := congrArg (fun f : Polynomial ℂ ↦ f.comp (Polynomial.C (R : ℂ) * Polynomial.X))
      hsplit
    rw [Polynomial.mul_comp, Polynomial.C_comp, poly_multiset_prod_comp, Multiset.map_map] at hcomp
    simpa [q, Function.comp_def, sub_eq_add_neg, map_neg] using hcomp
  have hlin_ne : ∀ r : ℂ, Polynomial.C (R : ℂ) * Polynomial.X + Polynomial.C (-r) ≠ 0 := by
    intro r h0
    have hc := congrArg (fun g : Polynomial ℂ ↦ g.coeff 1) h0
    simp [hR_ne] at hc
  have hprod_ne : (p.roots.map fun r ↦
      Polynomial.C (R : ℂ) * Polynomial.X + Polynomial.C (-r)).prod ≠ 0 := by
    refine Multiset.prod_ne_zero fun hmem ↦ ?_
    rw [Multiset.mem_map] at hmem
    rcases hmem with ⟨r, _, hr⟩
    exact hlin_ne r hr
  rw [hq_eq, Polynomial.logMahlerMeasure_C_mul (Polynomial.leadingCoeff_ne_zero.mpr hp) hprod_ne]
  congr 1
  have hmult : ∀ s : Multiset ℂ,
      (s.map fun r ↦ Polynomial.C (R : ℂ) * Polynomial.X + Polynomial.C (-r)).prod.logMahlerMeasure
        = (s.map fun r ↦ Real.log (max ‖r‖ R)).sum := by
    intro s
    induction s using Multiset.induction with
    | empty => simp [Polynomial.logMahlerMeasure_one]
    | cons r s ih =>
      have hs_ne : (s.map fun a ↦
          Polynomial.C (R : ℂ) * Polynomial.X + Polynomial.C (-a)).prod ≠ 0 := by
        refine Multiset.prod_ne_zero fun hmem ↦ ?_
        rw [Multiset.mem_map] at hmem
        rcases hmem with ⟨a, _, ha⟩
        exact hlin_ne a ha
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
        Polynomial.logMahlerMeasure_mul_eq_add_logMahlerMeasure (mul_ne_zero (hlin_ne r) hs_ne),
        ih]
      congr 1
      have hj := jensen_circleAverage_sub_radius hR r
      rw [jensen_circleAverage_sub_radius_eq_add_posLog hR r] at hj
      rw [Polynomial.logMahlerMeasure_C_mul_X_add_C hR_ne (-r), Complex.norm_real,
        Real.norm_of_nonneg hR.le, norm_mul, norm_inv, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hR.le, inv_mul_eq_div, ← hj]
  exact hmult p.roots

/-- Positive-logarithm form of Jensen's formula for a complex polynomial $p$ on $|z| = R$ ($R > 0$).
-/
theorem circleAverage_log_norm_eval_poly_eq_posLog {R : ℝ} (hR : 0 < R) (p : Polynomial ℂ) :
    circleAverage (fun z ↦ Real.log ‖p.eval z‖) 0 R =
      Real.log ‖p.leadingCoeff‖ + (p.natDegree : ℝ) * Real.log R +
        (p.roots.map fun r ↦ Real.posLog (‖r‖ / R)).sum := by
  by_cases hp : p = 0
  · subst hp; simp [Real.circleAverage_const]
  rw [circleAverage_log_norm_eval_poly hR p]
  have hcard : p.roots.card = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hpt : ∀ r : ℂ, Real.log (max ‖r‖ R) = Real.log R + Real.posLog (‖r‖ / R) := fun r ↦ by
    rw [← jensen_circleAverage_sub_radius hR r, jensen_circleAverage_sub_radius_eq_add_posLog hR r]
  simp_rw [hpt]
  rw [multiset_map_add_const_sum, hcard]
  ring

private lemma pairRadii_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ i : Fin 2, 0 < pairRadii a b i := by
  intro i
  fin_cases i
  · simpa only [Fin.zero_eta, pairRadii_zero] using ha
  · simpa only [Fin.mk_one, pairRadii_one] using hb

private lemma fin1_radius_pos {a : ℝ} (ha : 0 < a) : ∀ i : Fin 1, 0 < (![a] : Fin 1 → ℝ) i := by
  intro i; fin_cases i; exact ha

private lemma torusParam_fin1_eq (a : ℝ) (θ : UnitAddTorus (Fin 1)) :
    torusParam ![a] θ =
      ![(a : ℂ) * fourier 1 ((MeasurableEquiv.funUnique (Fin 1) UnitAddCircle) θ)] := by
  ext i; fin_cases i; simp [torusParam_apply, MeasurableEquiv.funUnique_apply]

private lemma torusParam_fin2_symm_eq (a b : ℝ) (θ₁ : UnitAddCircle) (θ' : UnitAddTorus (Fin 1)) :
    torusParam (pairRadii a b)
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ UnitAddCircle) 1).symm (θ₁, θ')) =
      ![(a : ℂ) * fourier 1 ((MeasurableEquiv.funUnique (Fin 1) UnitAddCircle) θ'),
        (b : ℂ) * fourier 1 θ₁] := by
  ext i
  fin_cases i
  · have h0 : Fin.insertNth (α := fun _ : Fin 2 ↦ UnitAddCircle) (1 : Fin 2) θ₁ θ' 0 = θ' 0 := rfl
    simp [torusParam_apply, pairRadii_zero, MeasurableEquiv.piFinSuccAbove_symm_apply,
      MeasurableEquiv.funUnique_apply, h0]
  · simp [torusParam_apply, pairRadii_one, MeasurableEquiv.piFinSuccAbove_symm_apply]

private lemma generalizedMahlerMeasure_fin1_eq_circleAverage (a : ℝ) (Q : LaurentPoly 1) :
    generalizedMahlerMeasure ![a] Q =
      circleAverage (fun x ↦ Real.log ‖evalLaurent Q ![x]‖) 0 a := by
  rw [generalizedMahlerMeasure_def]
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle)
      (volume : Measure (UnitAddTorus (Fin 1))) (volume : Measure UnitAddCircle) :=
    volume_preserving_funUnique (Fin 1) UnitAddCircle
  rw [← integral_unitAddCircle_eq_circleAverage,
    ← hmp.integral_comp' (fun θ₀ ↦ Real.log ‖evalLaurent Q ![(a : ℂ) * fourier 1 θ₀]‖)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only [Function.comp_def]
  rw [torusParam_fin1_eq]

private lemma integrable_circleAverage_evalLaurent {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {P : LaurentPoly 2} (hP : P ≠ 0) :
    Integrable (fun θ₀ : UnitAddCircle ↦
      circleAverage (fun w ↦ Real.log ‖evalLaurent P ![(a : ℂ) * fourier 1 θ₀, w]‖) 0 b)
      volume := by
  have hmp1 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ UnitAddCircle) 1).symm
      ((volume : Measure UnitAddCircle).prod (volume : Measure (UnitAddTorus (Fin 1))))
      (volume : Measure (UnitAddTorus (Fin 2))) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 2 ↦ UnitAddCircle) 1).symm
  have hint_prod : Integrable
      (fun p : UnitAddCircle × UnitAddTorus (Fin 1) ↦
        Real.log ‖evalLaurent P (torusParam (pairRadii a b)
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ UnitAddCircle) 1).symm p))‖)
      ((volume : Measure UnitAddCircle).prod (volume : Measure (UnitAddTorus (Fin 1)))) :=
    (hmp1.integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove _ 1).symm.measurableEmbedding).mpr
      (integrable_log_norm_evalLaurent (pairRadii_pos ha hb) hP)
  have hmp2 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle).symm
      (volume : Measure UnitAddCircle) (volume : Measure (UnitAddTorus (Fin 1))) :=
    (volume_preserving_funUnique (Fin 1) UnitAddCircle).symm
  refine ((hmp2.integrable_comp_emb
    (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle).symm.measurableEmbedding).mpr
    hint_prod.integral_prod_right).congr (Filter.Eventually.of_forall fun θ₀ ↦ ?_)
  dsimp only [Function.comp_def]
  rw [← integral_unitAddCircle_eq_circleAverage]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ₁ ↦ ?_)
  dsimp only
  rw [torusParam_fin2_symm_eq]
  simp

private lemma integrable_log_norm_evalLaurent_fin1 {a : ℝ} (ha : 0 < a) {Q : LaurentPoly 1}
    (hQ : Q ≠ 0) :
    Integrable (fun θ₀ : UnitAddCircle ↦ Real.log ‖evalLaurent Q ![(a : ℂ) * fourier 1 θ₀]‖)
      volume := by
  have hmp2 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle).symm
      (volume : Measure UnitAddCircle) (volume : Measure (UnitAddTorus (Fin 1))) :=
    (volume_preserving_funUnique (Fin 1) UnitAddCircle).symm
  refine ((hmp2.integrable_comp_emb
    (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle).symm.measurableEmbedding).mpr
    (integrable_log_norm_evalLaurent (fin1_radius_pos ha) hQ)).congr
    (Filter.Eventually.of_forall fun θ₀ ↦ ?_)
  dsimp only [Function.comp_def]
  rw [torusParam_fin1_eq]
  simp

private lemma ae_evalLaurent_fin1_ne_zero {a : ℝ} (ha : 0 < a) {Q : LaurentPoly 1} (hQ : Q ≠ 0) :
    ∀ᵐ θ₀ : UnitAddCircle, evalLaurent Q ![(a : ℂ) * fourier 1 θ₀] ≠ 0 := by
  have hvol := volume_evalLaurent_eq_zero (fin1_radius_pos ha) hQ
  have hmp2 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle).symm
      (volume : Measure UnitAddCircle) (volume : Measure (UnitAddTorus (Fin 1))) :=
    (volume_preserving_funUnique (Fin 1) UnitAddCircle).symm
  have h0 : volume {θ₀ : UnitAddCircle | evalLaurent Q ![(a : ℂ) * fourier 1 θ₀] = 0} = 0 := by
    have hpre : {θ₀ : UnitAddCircle | evalLaurent Q ![(a : ℂ) * fourier 1 θ₀] = 0} =
        (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle).symm ⁻¹'
          {θ : UnitAddTorus (Fin 1) | evalLaurent Q (torusParam ![a] θ) = 0} := by
      ext θ₀
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      rw [torusParam_fin1_eq]
      simp
    rw [hpre, hmp2.measure_preimage (NullMeasurableSet.of_null hvol), hvol]
  exact compl_mem_ae_iff.mpr h0

private lemma generalizedMahlerMeasure2_eq_iterated_circleAverage {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {P : LaurentPoly 2} (hP : P ≠ 0) :
    generalizedMahlerMeasure2 a b P =
      circleAverage (fun x ↦ circleAverage (fun y ↦ Real.log ‖evalLaurent P ![x, y]‖) 0 b) 0 a := by
  have hint := integrable_log_norm_evalLaurent (pairRadii_pos ha hb) hP
  have hmp1 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ UnitAddCircle) 1).symm
      ((volume : Measure UnitAddCircle).prod (volume : Measure (UnitAddTorus (Fin 1))))
      (volume : Measure (UnitAddTorus (Fin 2))) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 2 ↦ UnitAddCircle) 1).symm
  have hint_prod : Integrable
      (fun p : UnitAddCircle × UnitAddTorus (Fin 1) ↦
        Real.log ‖evalLaurent P (torusParam (pairRadii a b)
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ UnitAddCircle) 1).symm p))‖)
      ((volume : Measure UnitAddCircle).prod (volume : Measure (UnitAddTorus (Fin 1)))) :=
    (hmp1.integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove _ 1).symm.measurableEmbedding).mpr hint
  rw [generalizedMahlerMeasure2_def, generalizedMahlerMeasure_def,
    ← hmp1.integral_comp' (fun θ ↦ Real.log ‖evalLaurent P (torusParam (pairRadii a b) θ)‖),
    integral_prod_symm _ hint_prod]
  have hmp2 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle)
      (volume : Measure (UnitAddTorus (Fin 1))) (volume : Measure UnitAddCircle) :=
    volume_preserving_funUnique (Fin 1) UnitAddCircle
  rw [← integral_unitAddCircle_eq_circleAverage,
    ← hmp2.integral_comp' (fun θ₀ ↦
      circleAverage (fun y ↦ Real.log ‖evalLaurent P ![(a : ℂ) * fourier 1 θ₀, y]‖) 0 b)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ' ↦ ?_)
  dsimp only [Function.comp_def]
  rw [← integral_unitAddCircle_eq_circleAverage]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ₁ ↦ ?_)
  dsimp only
  rw [torusParam_fin2_symm_eq]

private lemma circleAverage_log_norm_slice_eq {b : ℝ} (hb : 0 < b) (P : LaurentPoly 2)
    (x : ℂ) (hx : slicePoly 1 ![x] P ≠ 0) :
    circleAverage (fun y ↦ Real.log ‖evalLaurent P ![x, y]‖) 0 b =
      circleAverage (fun y ↦ Real.log ‖(slicePoly 1 ![x] P).eval y‖) 0 b -
        (poleOrderVar 1 P : ℝ) * Real.log b := by
  have hfin : Set.Finite {y : ℂ | (slicePoly 1 ![x] P).eval y = 0} :=
    Polynomial.finite_setOfPred_isRoot hx
  have hcod : (fun y : ℂ ↦ Real.log ‖evalLaurent P ![x, y]‖)
      =ᶠ[Filter.codiscreteWithin (Metric.sphere 0 |b|)]
      fun y : ℂ ↦ Real.log ‖(slicePoly 1 ![x] P).eval y‖ - (poleOrderVar 1 P : ℝ) * Real.log b := by
    have hdiff : {y : ℂ | (slicePoly 1 ![x] P).eval y = 0}ᶜ ∈
        Filter.codiscreteWithin (Metric.sphere (0 : ℂ) |b|) := by
      rw [mem_codiscreteWithin]
      intro z _
      rw [Filter.disjoint_principal_right, mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨({y : ℂ | (slicePoly 1 ![x] P).eval y = 0} \ {z})ᶜ,
        hfin.sdiff.isClosed.isOpen_compl.mem_nhds (by simp), ?_⟩
      rintro y ⟨hy, hyz⟩
      simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_and,
        not_not] at hy hyz ⊢
      intro _ hroot
      exact hyz (hy hroot)
    filter_upwards [hdiff, Filter.self_mem_codiscreteWithin (Metric.sphere (0 : ℂ) |b|)]
      with y hy hyS
    have hy_norm : ‖y‖ = b := by
      simpa [Metric.mem_sphere, dist_zero_right, abs_of_pos hb] using hyS
    have hy_ne : y ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hy_norm; linarith
    have heval := eval_slicePoly 1 ![x] P hy_ne
    have hins : (1 : Fin 2).insertNth y ![x] = ![x, y] := by
      ext i; fin_cases i <;> rfl
    rw [hins] at heval
    have hslice_ne : (slicePoly 1 ![x] P).eval y ≠ 0 := hy
    have hP_ne : evalLaurent P ![x, y] ≠ 0 := by
      intro h0; rw [h0, mul_zero] at heval; exact hslice_ne heval
    have hpow_ne : ‖y ^ (poleOrderVar 1 P)‖ ≠ 0 := by
      rw [norm_pow, hy_norm]; exact pow_ne_zero _ hb.ne'
    have hlog := congrArg (fun z : ℂ ↦ Real.log ‖z‖) heval
    rw [norm_mul, Real.log_mul hpow_ne (norm_ne_zero_iff.mpr hP_ne), norm_pow, hy_norm,
      Real.log_pow] at hlog
    linarith
  rw [Real.circleAverage_congr_codiscreteWithin hcod hb.ne']
  have hint1 : CircleIntegrable (fun y ↦ Real.log ‖(slicePoly 1 ![x] P).eval y‖) 0 b := by
    have h1 := Polynomial.intervalIntegrable_mahlerMeasure
      (p := (slicePoly 1 ![x] P).comp (Polynomial.C (b : ℂ) * Polynomial.X))
    simpa [CircleIntegrable, circleMap_zero, Polynomial.eval_comp] using h1
  have hint2 : CircleIntegrable (fun _ : ℂ ↦ (poleOrderVar 1 P : ℝ) * Real.log b) 0 b :=
    circleIntegrable_const _ _ _
  rw [Real.circleAverage_fun_sub hint1 hint2, Real.circleAverage_const]

/-- **Jensen reduction for bivariate generalized Mahler measure** (§2.3–2.4):
for any nonzero $P \in \mathbb{C}[x^{\pm 1}, y^{\pm 1}]$ with nonzero $y$-leading coefficient
$P_F^y$ and $a, b > 0$,
$\mathrm{m}_{a, b}(P) - \mathrm{m}_a(P_F^y) = -v_y \log b + \frac{1}{2\pi i}\int_{|x|=a}
\sum_{r \in \text{roots}(y^{v_y}P(x, y))} \log \max(|r|, b)\,\frac{dx}{x}$. -/
theorem generalizedMahlerMeasure2_sub_leadingCoeff {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {P : LaurentPoly 2} (hP : P ≠ 0) (hlc : leadingCoeffVar 1 P ≠ 0) :
    generalizedMahlerMeasure2 a b P - generalizedMahlerMeasure ![a] (leadingCoeffVar 1 P) =
      -(poleOrderVar 1 P : ℝ) * Real.log b +
        circleAverage (fun x ↦
          ((slicePoly 1 ![x] P).roots.map fun r ↦ Real.log (max ‖r‖ b)).sum) 0 a := by
  have hint_P := integrable_circleAverage_evalLaurent ha hb hP
  have hint_lc := integrable_log_norm_evalLaurent_fin1 ha hlc
  have hae_lc := ae_evalLaurent_fin1_ne_zero ha hlc
  rw [generalizedMahlerMeasure2_eq_iterated_circleAverage ha hb hP,
    generalizedMahlerMeasure_fin1_eq_circleAverage,
    ← integral_unitAddCircle_eq_circleAverage, ← integral_unitAddCircle_eq_circleAverage,
    ← integral_unitAddCircle_eq_circleAverage, ← integral_sub hint_P hint_lc]
  have hconst : -(poleOrderVar 1 P : ℝ) * Real.log b =
      ∫ _ : UnitAddCircle, (-(poleOrderVar 1 P : ℝ) * Real.log b) := by
    simp [MeasureTheory.integral_const, MeasureTheory.probReal_univ]
  have hsub_ae : (fun θ₀ : UnitAddCircle ↦
      circleAverage (fun y ↦ Real.log ‖evalLaurent P ![(a : ℂ) * fourier 1 θ₀, y]‖) 0 b -
        Real.log ‖evalLaurent (leadingCoeffVar 1 P) ![(a : ℂ) * fourier 1 θ₀]‖) =ᵐ[volume]
      fun θ₀ : UnitAddCircle ↦
        -(poleOrderVar 1 P : ℝ) * Real.log b +
          ((slicePoly 1 ![(a : ℂ) * fourier 1 θ₀] P).roots.map
            fun r ↦ Real.log (max ‖r‖ b)).sum := by
    filter_upwards [hae_lc] with θ₀ hθ₀
    set x := (a : ℂ) * fourier 1 θ₀
    have hcoeff : (slicePoly 1 ![x] P).coeff (degVar 1 P) ≠ 0 := by
      rwa [coeff_degVar_slicePoly]
    have hslice_ne : slicePoly 1 ![x] P ≠ 0 := fun h0 ↦ hcoeff (by simp [h0])
    have hdeg : (slicePoly 1 ![x] P).natDegree = degVar 1 P :=
      le_antisymm (natDegree_slicePoly_le 1 ![x] P) (Polynomial.le_natDegree_of_ne_zero hcoeff)
    have hlead : (slicePoly 1 ![x] P).leadingCoeff = evalLaurent (leadingCoeffVar 1 P) ![x] := by
      rw [Polynomial.leadingCoeff, hdeg, coeff_degVar_slicePoly]
    rw [circleAverage_log_norm_slice_eq hb P x hslice_ne,
      circleAverage_log_norm_eval_poly hb (slicePoly 1 ![x] P), hlead]
    ring
  have hint_roots : Integrable (fun θ₀ : UnitAddCircle ↦
      ((slicePoly 1 ![(a : ℂ) * fourier 1 θ₀] P).roots.map
        fun r ↦ Real.log (max ‖r‖ b)).sum) volume := by
    refine (((hint_P.sub hint_lc).congr hsub_ae).sub
      (integrable_const (-(poleOrderVar 1 P : ℝ) * Real.log b))).congr
      (Filter.Eventually.of_forall fun θ₀ ↦ by dsimp only [Pi.sub_apply]; ring)
  rw [integral_congr_ae hsub_ae,
    integral_add (integrable_const (-(poleOrderVar 1 P : ℝ) * Real.log b)) hint_roots, ← hconst]

/-- Positive-logarithm form of the Jensen reduction for `generalizedMahlerMeasure2`, matching
`\label{ATMM}` (L320) and `\label{stndrd mm}` (L292):
$\mathrm{m}_{a, b}(P) - \mathrm{m}_a(P_F^y) = (d_y - v_y)\log b +
\frac{1}{2\pi i}\int_{|x|=a} \sum_{r \in \text{roots}(y^{v_y}P(x, y))} \log^+(|r|/b)\,\frac{dx}{x}$.
-/
theorem generalizedMahlerMeasure2_sub_leadingCoeff_posLog {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {P : LaurentPoly 2} (hP : P ≠ 0) (hlc : leadingCoeffVar 1 P ≠ 0) :
    generalizedMahlerMeasure2 a b P - generalizedMahlerMeasure ![a] (leadingCoeffVar 1 P) =
      ((degVar 1 P : ℝ) - (poleOrderVar 1 P : ℝ)) * Real.log b +
        circleAverage (fun x ↦
          ((slicePoly 1 ![x] P).roots.map fun r ↦ Real.posLog (‖r‖ / b)).sum) 0 a := by
  have hint_P := integrable_circleAverage_evalLaurent ha hb hP
  have hint_lc := integrable_log_norm_evalLaurent_fin1 ha hlc
  have hae_lc := ae_evalLaurent_fin1_ne_zero ha hlc
  rw [generalizedMahlerMeasure2_sub_leadingCoeff ha hb hP hlc,
    ← integral_unitAddCircle_eq_circleAverage, ← integral_unitAddCircle_eq_circleAverage]
  have hpt_ae : (fun θ₀ : UnitAddCircle ↦
      ((slicePoly 1 ![(a : ℂ) * fourier 1 θ₀] P).roots.map
        fun r ↦ Real.log (max ‖r‖ b)).sum) =ᵐ[volume]
      fun θ₀ : UnitAddCircle ↦
        (degVar 1 P : ℝ) * Real.log b +
          ((slicePoly 1 ![(a : ℂ) * fourier 1 θ₀] P).roots.map
            fun r ↦ Real.posLog (‖r‖ / b)).sum := by
    filter_upwards [hae_lc] with θ₀ hθ₀
    set x := (a : ℂ) * fourier 1 θ₀
    have hcoeff : (slicePoly 1 ![x] P).coeff (degVar 1 P) ≠ 0 := by
      rwa [coeff_degVar_slicePoly]
    have hdeg : (slicePoly 1 ![x] P).natDegree = degVar 1 P :=
      le_antisymm (natDegree_slicePoly_le 1 ![x] P) (Polynomial.le_natDegree_of_ne_zero hcoeff)
    have hcard : (slicePoly 1 ![x] P).roots.card = degVar 1 P := by
      rw [← hdeg]; exact IsAlgClosed.card_roots_eq_natDegree
    have hpt : ∀ r : ℂ, Real.log (max ‖r‖ b) = Real.log b + Real.posLog (‖r‖ / b) := fun r ↦ by
      rw [← jensen_circleAverage_sub_radius hb r,
        jensen_circleAverage_sub_radius_eq_add_posLog hb r]
    simp_rw [hpt]
    rw [multiset_map_add_const_sum, hcard]
  have hsub_ae : (fun θ₀ : UnitAddCircle ↦
      circleAverage (fun y ↦ Real.log ‖evalLaurent P ![(a : ℂ) * fourier 1 θ₀, y]‖) 0 b -
        Real.log ‖evalLaurent (leadingCoeffVar 1 P) ![(a : ℂ) * fourier 1 θ₀]‖) =ᵐ[volume]
      fun θ₀ : UnitAddCircle ↦
        -(poleOrderVar 1 P : ℝ) * Real.log b +
          ((slicePoly 1 ![(a : ℂ) * fourier 1 θ₀] P).roots.map
            fun r ↦ Real.log (max ‖r‖ b)).sum := by
    filter_upwards [hae_lc] with θ₀ hθ₀
    set x := (a : ℂ) * fourier 1 θ₀
    have hcoeff : (slicePoly 1 ![x] P).coeff (degVar 1 P) ≠ 0 := by
      rwa [coeff_degVar_slicePoly]
    have hslice_ne : slicePoly 1 ![x] P ≠ 0 := fun h0 ↦ hcoeff (by simp [h0])
    have hdeg : (slicePoly 1 ![x] P).natDegree = degVar 1 P :=
      le_antisymm (natDegree_slicePoly_le 1 ![x] P) (Polynomial.le_natDegree_of_ne_zero hcoeff)
    have hlead : (slicePoly 1 ![x] P).leadingCoeff = evalLaurent (leadingCoeffVar 1 P) ![x] := by
      rw [Polynomial.leadingCoeff, hdeg, coeff_degVar_slicePoly]
    rw [circleAverage_log_norm_slice_eq hb P x hslice_ne,
      circleAverage_log_norm_eval_poly hb (slicePoly 1 ![x] P), hlead]
    ring
  have hint_max : Integrable (fun θ₀ : UnitAddCircle ↦
      ((slicePoly 1 ![(a : ℂ) * fourier 1 θ₀] P).roots.map
        fun r ↦ Real.log (max ‖r‖ b)).sum) volume :=
    (((hint_P.sub hint_lc).congr hsub_ae).sub
      (integrable_const (-(poleOrderVar 1 P : ℝ) * Real.log b))).congr
      (Filter.Eventually.of_forall fun θ₀ ↦ by dsimp only [Pi.sub_apply]; ring)
  have hint_pos : Integrable (fun θ₀ : UnitAddCircle ↦
      ((slicePoly 1 ![(a : ℂ) * fourier 1 θ₀] P).roots.map
        fun r ↦ Real.posLog (‖r‖ / b)).sum) volume :=
    ((hint_max.congr hpt_ae).sub (integrable_const ((degVar 1 P : ℝ) * Real.log b))).congr
      (Filter.Eventually.of_forall fun θ₀ ↦ by dsimp only [Pi.sub_apply]; ring)
  rw [integral_congr_ae hpt_ae,
    integral_add (integrable_const ((degVar 1 P : ℝ) * Real.log b)) hint_pos]
  simp only [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  ring

/-- **Equations `\label{stndrd mm}` and `\label{ATMM}` (L292–293, L320)**: if a nonzero Laurent
polynomial $P(x, y)$ factors over the circle $|x| = a$ as
$P(x, y) = P^*(x) \prod_{j=1}^d (y - y_j(x))$ for root branches $y_j : \mathbb{C} \to \mathbb{C}$,
then
$$\mathrm{m}_{a, b}(P) - \mathrm{m}_a(P^*) = d \log b - \frac{1}{2\pi}\int_0^{2\pi}
\sum_{j=1}^d \mathbf{1}_{|y_j(a e^{it})| \ge b}\,\eta(x/a, y_j/b)(\gamma'(t))\,dt.$$ -/
theorem generalizedMahlerMeasure2_sub_of_factorization {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {d : ℕ} {P : LaurentPoly 2} {Pstar : LaurentPoly 1} {y : Fin d → ℂ → ℂ}
    (hP : P ≠ 0) (hPstar : Pstar ≠ 0)
    (hfac : ∀ x ∈ Metric.sphere (0 : ℂ) a, ∀ w ∈ Metric.sphere (0 : ℂ) b,
      evalLaurent P ![x, w] = evalLaurent Pstar ![x] * ∏ j : Fin d, (w - y j x)) :
    generalizedMahlerMeasure2 a b P - generalizedMahlerMeasure ![a] Pstar =
      (d : ℝ) * Real.log b - (2 * Real.pi)⁻¹ *
        ∫ t in (0 : ℝ)..2 * Real.pi, ∑ j : Fin d,
          if b ≤ ‖y j (circleMap 0 a t)‖ then
            etaPullback (fun w ↦ w / (a : ℂ)) (fun w ↦ y j w / (b : ℂ)) (circleMap 0 a) t
          else 0 := by
  have hint_P := integrable_circleAverage_evalLaurent ha hb hP
  have hint_star := integrable_log_norm_evalLaurent_fin1 ha hPstar
  have hae_star := ae_evalLaurent_fin1_ne_zero ha hPstar
  have hinner : ∀ x ∈ Metric.sphere (0 : ℂ) a, evalLaurent Pstar ![x] ≠ 0 →
      circleAverage (fun w ↦ Real.log ‖evalLaurent P ![x, w]‖) 0 b -
        Real.log ‖evalLaurent Pstar ![x]‖ =
        (d : ℝ) * Real.log b + ∑ j : Fin d, Real.posLog (‖y j x‖ / b) := by
    intro x hx hx_ne
    let q : Polynomial ℂ :=
      Polynomial.C (evalLaurent Pstar ![x]) * ∏ j : Fin d, (Polynomial.X - Polynomial.C (y j x))
    have hcongr : Set.EqOn (fun w ↦ Real.log ‖evalLaurent P ![x, w]‖)
        (fun w ↦ Real.log ‖q.eval w‖) (Metric.sphere 0 |b|) := by
      intro w hw
      rw [abs_of_pos hb] at hw
      simp [q, hfac x hx w hw, Polynomial.eval_prod]
    rw [Real.circleAverage_congr_sphere hcongr]
    have hmonic : (∏ j : Fin d, (Polynomial.X - Polynomial.C (y j x))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (y j x)
    have hq_lead : q.leadingCoeff = evalLaurent Pstar ![x] := by
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmonic.leadingCoeff, mul_one]
    have hq_deg : q.natDegree = d := by
      rw [Polynomial.natDegree_C_mul hx_ne,
        Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (y j x)]
      simp
    have hq_roots : q.roots = (Finset.univ : Finset (Fin d)).val.map fun j ↦ y j x := by
      rw [Polynomial.roots_C_mul _ hx_ne]
      have hprod_ne : (∏ j : Fin d, (Polynomial.X - Polynomial.C (y j x))) ≠ 0 := hmonic.ne_zero
      rw [Polynomial.roots_prod _ _ hprod_ne]
      simp [Polynomial.roots_X_sub_C]
    rw [circleAverage_log_norm_eval_poly_eq_posLog hb q, hq_lead, hq_deg, hq_roots,
      Multiset.map_map]
    change Real.log ‖evalLaurent Pstar ![x]‖ + (d : ℝ) * Real.log b +
        ∑ j : Fin d, Real.posLog (‖y j x‖ / b) - Real.log ‖evalLaurent Pstar ![x]‖ = _
    ring
  rw [generalizedMahlerMeasure2_eq_iterated_circleAverage ha hb hP,
    generalizedMahlerMeasure_fin1_eq_circleAverage,
    ← integral_unitAddCircle_eq_circleAverage, ← integral_unitAddCircle_eq_circleAverage,
    ← integral_sub hint_P hint_star]
  have hsub_ae : (fun θ₀ : UnitAddCircle ↦
      circleAverage (fun w ↦ Real.log ‖evalLaurent P ![(a : ℂ) * fourier 1 θ₀, w]‖) 0 b -
        Real.log ‖evalLaurent Pstar ![(a : ℂ) * fourier 1 θ₀]‖) =ᵐ[volume]
      fun θ₀ : UnitAddCircle ↦
        (d : ℝ) * Real.log b + ∑ j : Fin d, Real.posLog (‖y j ((a : ℂ) * fourier 1 θ₀)‖ / b) := by
    filter_upwards [hae_star] with θ₀ hθ₀
    have hxS : (a : ℂ) * fourier 1 θ₀ ∈ Metric.sphere (0 : ℂ) a := by
      rw [Metric.mem_sphere, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ha.le, fourier_one_eq_toCircle, Circle.norm_coe, mul_one]
    exact hinner _ hxS hθ₀
  have hint_pos : Integrable (fun θ₀ : UnitAddCircle ↦
      ∑ j : Fin d, Real.posLog (‖y j ((a : ℂ) * fourier 1 θ₀)‖ / b)) volume :=
    (((hint_P.sub hint_star).congr hsub_ae).sub
      (integrable_const ((d : ℝ) * Real.log b))).congr
      (Filter.Eventually.of_forall fun θ₀ ↦ by dsimp only [Pi.sub_apply]; ring)
  rw [integral_congr_ae hsub_ae,
    integral_add (integrable_const ((d : ℝ) * Real.log b)) hint_pos]
  simp only [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  rw [integral_unitAddCircle_eq_circleAverage (fun x ↦ ∑ j : Fin d, Real.posLog (‖y j x‖ / b)),
    Real.circleAverage_def, smul_eq_mul]
  have hneg : (∫ t in (0 : ℝ)..2 * Real.pi,
        ∑ j : Fin d, Real.posLog (‖y j (circleMap 0 a t)‖ / b)) =
      -(∫ t in (0 : ℝ)..2 * Real.pi, ∑ j : Fin d,
          if b ≤ ‖y j (circleMap 0 a t)‖ then
            etaPullback (fun w ↦ w / (a : ℂ)) (fun w ↦ y j w / (b : ℂ)) (circleMap 0 a) t
          else 0) := by
    rw [← intervalIntegral.integral_neg]
    congr 1
    ext t
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.posLog_def]
    simp only [Pi.sup_apply, Pi.zero_apply]
    split_ifs with h
    · have hdiv : 1 ≤ ‖y j (circleMap 0 a t)‖ / b := (one_le_div hb).mpr h
      rw [sup_eq_right.mpr (Real.log_nonneg hdiv), etaPullback_div_circleMap ha hb (y j) t, neg_neg]
    · push Not at h
      have hdiv : ‖y j (circleMap 0 a t)‖ / b ≤ 1 := (div_le_one hb).mpr h.le
      rw [sup_eq_left.mpr (Real.log_nonpos (div_nonneg (norm_nonneg _) hb.le) hdiv), neg_zero]
  rw [hneg]
  ring

end Papers.arxiv_2308_04601
