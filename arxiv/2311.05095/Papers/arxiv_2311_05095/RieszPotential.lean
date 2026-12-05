module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Fischbacher, Fritz Gesztesy,
   Roger Nichols, "A Bessel Analog of the Riesz Composition Formula", arXiv:2311.05095,
   https://arxiv.org/abs/2311.05095. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05095.BesselKernel
public import Papers.arxiv_2311_05095.Convolution
public import TauCeti.MeasureTheory.Integral.RieszPotential

import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Riesz Potential Kernel, Bochner Subordination, and $L^p$ Mapping Theory

This module formalizes the Riesz potential kernel $r_\alpha(x) = \gamma_{\alpha,n}^{-1}
|x|^{2\alpha - n}$, its Bochner subordination formula `(4.13)` via `TauCeti.heatKernel`, and
the $L^p$ integrability and Hardy–Littlewood–Sobolev boundedness properties from Theorem 3.1
`(i)`–`(ii)` of Christoph Fischbacher, Fritz Gesztesy, and Roger Nichols,
*"A Bessel Analog of the Riesz Composition Formula"* (`arXiv:2311.05095v1`,
`main.tex`), together with repaired hypotheses and compiling
counterexamples for the printed exponent/range discrepancies in `(i)` and `(ii)`.

## Main declarations

* Riesz potential kernel and integral operator: `rieszPotentialKernel`, `rieszPotentialIntegral`,
  `norm_rieszPotentialKernel`, `measurable_rieszPotentialKernel`,
  `enorm_rieszPotentialIntegral_le_rieszPotential`,
  `aestronglyMeasurable_rieszPotentialIntegral`.
* Bochner subordination `(4.13)`: `rieszPotentialKernel_eq_integral_heatKernel`.
* Theorem 3.1 `(i)` (repaired) and counterexample:
  `ae_integrable_rieszPotentialKernel_mul`, `not_integrable_rieszPotential_of_ge_threshold`.
* Theorem 3.1 `(ii)` (repaired) and counterexamples:
  `eLpNorm_rieszPotentialIntegral_le`, `rieszPotentialOp`, `rieszPotentialOp_apply_ae`,
  `not_bounded_rieszPotential_printed_exponent`, `not_bounded_rieszPotential_endpoint`.

## Source correspondence

All references are to `main.tex` (`arXiv:2311.05095v1`):

* Section 3, Theorem 3.1 (eq. `(3.1)` and items `(i)`–`(ii)`, lines 877–895):
  `rieszPotentialKernel`, `rieszPotentialIntegral`, `ae_integrable_rieszPotentialKernel_mul`,
  `eLpNorm_rieszPotentialIntegral_le`, `rieszPotentialOp`.
* Section 4, Remark 4.4 (eq. `(4.13)`, lines 1208–1214):
  `rieszPotentialKernel_eq_integral_heatKernel`.

## Formalization notes

* Theorem 3.1 `(i)` (line 886): states $p \in [1, \infty)$ without the upper
  bound $p < n / (2 \mathrm{Re}(\alpha))$. For $p \ge n / (2 \mathrm{Re}(\alpha))$ the
  integral need not converge (witnessed by `not_integrable_rieszPotential_of_ge_threshold`).
* Theorem 3.1 `(ii)` (line 887): prints
  $p(\alpha, n, q) := n q / [2 + 2 q \mathrm{Re}(\alpha)]$ with $2$ in place of $n$, and
  assumes $q \in (1, \infty)$ instead of $q \in (n / (n - 2 \mathrm{Re}(\alpha)), \infty)$
  (equivalently $1 < p$). Counterexamples are given in
  `not_bounded_rieszPotential_printed_exponent` and `not_bounded_rieszPotential_endpoint`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Set Topology SchwartzMap
open scoped ComplexConjugate ContDiff Convolution ENNReal FourierTransform InnerProductSpace
  LineDeriv NNReal

namespace Papers.arxiv_2311_05095

/-! ### 1. Riesz Potential Kernel, Bochner Subordination, and $L^p$ Properties -/

section RieszKernelAndLp

/-- The Riesz potential kernel `x ↦ γ_{α,n}⁻¹ * ‖x‖ ^ (2 * α - n)` on `ℝⁿ`. -/
def rieszPotentialKernel (n : ℕ) (α : ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (rieszGamma α n)⁻¹ * ((‖x‖ : ℂ) ^ (2 * α - (n : ℂ)))

/-- Definitional unfolding of `rieszPotentialKernel`. -/
theorem rieszPotentialKernel_def (n : ℕ) (α : ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotentialKernel n α x = (rieszGamma α n)⁻¹ * ((‖x‖ : ℂ) ^ (2 * α - (n : ℂ))) :=
  rfl

/-- Evaluation formula for `rieszPotentialKernel`. -/
@[simp, grind =]
theorem rieszPotentialKernel_apply (n : ℕ) (α : ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotentialKernel n α x = (rieszGamma α n)⁻¹ * ((‖x‖ : ℂ) ^ (2 * α - (n : ℂ))) :=
  rfl

/-- Modulus of `rieszPotentialKernel` away from the origin. -/
theorem norm_rieszPotentialKernel (n : ℕ) (α : ℂ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ‖rieszPotentialKernel n α x‖ = ‖rieszGamma α n‖⁻¹ * ‖x‖ ^ (2 * α.re - (n : ℝ)) := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [rieszPotentialKernel_apply, norm_mul, norm_inv,
    Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero, Complex.natCast_re]

/-- Measurability of `rieszPotentialKernel n α`. -/
theorem measurable_rieszPotentialKernel (n : ℕ) (α : ℂ) :
    Measurable (rieszPotentialKernel n α) := by
  have hbase : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ : ℂ)) :=
    (Complex.continuous_ofReal.comp continuous_norm).measurable
  have hcpow : Measurable (fun z : ℂ ↦ z ^ (2 * α - (n : ℂ))) := by
    simp_rw [Complex.cpow_def]
    refine Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const ?_
    exact (measurable_id.clog.mul_const _).cexp
  exact measurable_const.mul (hcpow.comp hbase)

/-- The Riesz potential integral `(R_{α,n} f)(x) = ∫ rieszPotentialKernel n α (x - y) * f(y)`. -/
def rieszPotentialIntegral (n : ℕ) (α : ℂ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ y : EuclideanSpace ℝ (Fin n), rieszPotentialKernel n α (x - y) * f y

/-- Definitional unfolding of `rieszPotentialIntegral`. -/
theorem rieszPotentialIntegral_def (n : ℕ) (α : ℂ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotentialIntegral n α f x =
      ∫ y : EuclideanSpace ℝ (Fin n), rieszPotentialKernel n α (x - y) * f y :=
  rfl

/-- Evaluation formula for `rieszPotentialIntegral`. -/
@[simp, grind =]
theorem rieszPotentialIntegral_apply (n : ℕ) (α : ℂ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotentialIntegral n α f x =
      ∫ y : EuclideanSpace ℝ (Fin n), rieszPotentialKernel n α (x - y) * f y :=
  rfl

/-- Pointwise extended-norm bound for `rieszPotentialIntegral` via `TauCeti.rieszPotential`. -/
theorem enorm_rieszPotentialIntegral_le_rieszPotential (n : ℕ) {α : ℂ} (hαn : α.re < (n : ℝ) / 2)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖rieszPotentialIntegral n α f x‖ₑ ≤
      ‖(rieszGamma α n)⁻¹‖ₑ *
        TauCeti.rieszPotential (volume : Measure (EuclideanSpace ℝ (Fin n))) (2 * α.re) f x := by
  rw [rieszPotentialIntegral_def, TauCeti.rieszPotential_def, ← lintegral_const_mul' _ _
    eNorm_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
  rw [rieszPotentialKernel_apply, mul_assoc, eNorm_mul, eNorm_mul]
  gcongr
  rw [finrank_euclideanSpace_fin]
  have hlt : 2 * α.re - (n : ℝ) < 0 := by linarith
  by_cases hxy : x - y = 0
  · simp [hxy, Complex.zero_cpow (show 2 * α - (n : ℂ) ≠ 0 by
      intro h; have hre := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
        sub_zero, Complex.natCast_re, Complex.zero_re] at hre
      linarith), ENNReal.zero_rpow_of_neg hlt]
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr hxy
    rw [← eNorm_norm (x - y), Real.eNorm_of_nonneg hpos.le, ← ofReal_norm,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos, ENNReal.ofReal_rpow_of_pos hpos]
    simp

/-- Measurability of `rieszPotentialIntegral n α f` when `f` is `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_rieszPotentialIntegral (n : ℕ) (α : ℂ)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (rieszPotentialIntegral n α f) volume := by
  have hk : Measurable fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      rieszPotentialKernel n α (z.1 - z.2) :=
    (measurable_rieszPotentialKernel n α).comp (measurable_fst.sub measurable_snd)
  exact AEStronglyMeasurable.integral_prod_right'
    (f := fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      rieszPotentialKernel n α (z.1 - z.2) * f z.2)
    (hk.aestronglyMeasurable.mul hf.comp_snd)

/-! ### Bochner Subordination Formula `(4.13)` for the Riesz Kernel -/

private lemma ofReal_mul_cpow_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℂ) :
    ((a * b : ℝ) : ℂ) ^ s = (a : ℂ) ^ s * (b : ℂ) ^ s := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have habC : ((a * b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos ha hb).ne'
  rw [Complex.cpow_def_of_ne_zero habC, Complex.cpow_def_of_ne_zero haC,
    Complex.cpow_def_of_ne_zero hbC, ← Complex.ofReal_log (mul_pos ha hb).le,
    ← Complex.ofReal_log ha.le, ← Complex.ofReal_log hb.le, Real.log_mul ha.ne' hb.ne',
    Complex.ofReal_add, add_mul, Complex.exp_add]

/-- **Bochner subordination for the Riesz potential kernel** (`(4.13)`): for `0 < α.re < n / 2`
and `x ≠ 0`, `γ_{α,n}⁻¹ ‖x‖^{2α - n} = Γ(α)⁻¹ ∫₀^∞ t^{α - 1} W(x, t) dt`. -/
theorem rieszPotentialKernel_eq_integral_heatKernel {n : ℕ} {α : ℂ}
    (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    rieszPotentialKernel n α x =
      (Complex.Gamma α)⁻¹ *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) * (TauCeti.heatKernel t x : ℂ) := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hb : (0 : ℝ) < ‖x‖ ^ 2 / 4 := by positivity
  have hnu : 0 < ((n : ℂ) / 2 - α).re := by simp; linarith
  have hGnu : Complex.Gamma ((n : ℂ) / 2 - α) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hnu
  have hGa : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hα0
  have hint_g :
      ∫ s in Ioi (0 : ℝ), Complex.exp (-(s : ℂ)) * (s : ℂ) ^ (((n : ℂ) / 2 - α) - 1) =
        Complex.Gamma ((n : ℂ) / 2 - α) := by
    simpa [Complex.GammaIntegral] using (Complex.Gamma_eq_integral hnu).symm
  have hsub1 :
      ∫ s in Ioi (0 : ℝ), Complex.exp (-(s : ℂ)) * (s : ℂ) ^ (((n : ℂ) / 2 - α) - 1) =
        ∫ t in Ioi (0 : ℝ),
          ((‖x‖ ^ 2 / 4 : ℝ) : ℂ) ^ ((n : ℂ) / 2 - α) *
            Complex.exp (-((‖x‖ ^ 2 / 4 : ℝ) : ℂ) / (t : ℂ)) *
            (t : ℂ) ^ (α - (n : ℂ) / 2 - 1) := by
    have himg : (fun t : ℝ ↦ (‖x‖ ^ 2 / 4) * t⁻¹) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext s; simp only [mem_image, mem_Ioi]
      refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ mul_pos hb (inv_pos.mpr ht), fun hs ↦
        ⟨(‖x‖ ^ 2 / 4) / s, div_pos hb hs, by field_simp [hs.ne']⟩⟩
    have hderiv : ∀ t ∈ Ioi (0 : ℝ),
        HasDerivWithinAt (fun u : ℝ ↦ (‖x‖ ^ 2 / 4) * u⁻¹)
          (-(‖x‖ ^ 2 / 4) * (t ^ 2)⁻¹) (Ioi 0) t := fun t (ht : 0 < t) ↦ by
      simpa [neg_mul] using ((hasDerivAt_inv ht.ne').const_mul (‖x‖ ^ 2 / 4)).hasDerivWithinAt
    have hinj : InjOn (fun t : ℝ ↦ (‖x‖ ^ 2 / 4) * t⁻¹) (Ioi (0 : ℝ)) := fun t₁ _ t₂ _ h ↦
      inv_injective (mul_left_cancel₀ hb.ne' h)
    have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
      (fun s : ℝ ↦ Complex.exp (-(s : ℂ)) * (s : ℂ) ^ (((n : ℂ) / 2 - α) - 1))
    rw [himg] at hcv
    rw [hcv]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hbC : ((‖x‖ ^ 2 / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    have htinv : ((t⁻¹ : ℝ) : ℂ) ^ ((n : ℂ) / 2 - α - 1) = (t : ℂ) ^ (1 + α - (n : ℂ) / 2) := by
      rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite,
        ite_eq_right (Complex.slitPlane_arg_ne_pi (Complex.ofReal_mem_slitPlane.mpr ht)),
        ← Complex.cpow_neg]
      congr 1; ring
    have hmul : (((‖x‖ ^ 2 / 4 : ℝ) * t⁻¹ : ℝ) : ℂ) ^ ((n : ℂ) / 2 - α - 1) =
        ((‖x‖ ^ 2 / 4 : ℝ) : ℂ) ^ ((n : ℂ) / 2 - α - 1) *
          ((t⁻¹ : ℝ) : ℂ) ^ ((n : ℂ) / 2 - α - 1) :=
      ofReal_mul_cpow_of_pos hb (inv_pos.mpr ht) _
    have hpowb : ((‖x‖ ^ 2 / 4 : ℝ) : ℂ) ^ ((n : ℂ) / 2 - α - 1) * ((‖x‖ ^ 2 / 4 : ℝ) : ℂ) =
        ((‖x‖ ^ 2 / 4 : ℝ) : ℂ) ^ ((n : ℂ) / 2 - α) := by
      conv_rhs => rw [show (n : ℂ) / 2 - α = ((n : ℂ) / 2 - α - 1) + 1 by ring,
        Complex.cpow_add _ _ hbC, Complex.cpow_one]
    have ht2 : (((t ^ 2)⁻¹ : ℝ) : ℂ) = (t : ℂ) ^ (-2 : ℂ) := by
      rw [show (-2 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast, zpow_neg,
        zpow_two, Complex.ofReal_inv, Complex.ofReal_pow, sq]
    have hpowt : (t : ℂ) ^ (-2 : ℂ) * (t : ℂ) ^ (1 + α - (n : ℂ) / 2) =
        (t : ℂ) ^ (α - (n : ℂ) / 2 - 1) := by
      rw [← Complex.cpow_add _ _ htC]; congr 1; ring
    have hexp : Complex.exp (-((‖x‖ ^ 2 / 4 * t⁻¹ : ℝ) : ℂ)) =
        Complex.exp (-((‖x‖ ^ 2 / 4 : ℝ) : ℂ) / (t : ℂ)) := by
      congr 1; push_cast; ring
    have habs : |-(‖x‖ ^ 2 / 4) * (t ^ 2)⁻¹| = (‖x‖ ^ 2 / 4) * (t ^ 2)⁻¹ := by
      rw [neg_mul, abs_neg, abs_of_pos (by positivity)]
    rw [Complex.real_smul, habs, Complex.ofReal_mul, ht2, hmul, htinv, hexp]
    calc (((‖x‖ ^ 2 / 4 : ℝ) : ℂ) * (t : ℂ) ^ (-2 : ℂ)) *
          (Complex.exp (-((‖x‖ ^ 2 / 4 : ℝ) : ℂ) / (t : ℂ)) *
            (((‖x‖ ^ 2 / 4 : ℝ) : ℂ) ^ ((n : ℂ) / 2 - α - 1) *
              (t : ℂ) ^ (1 + α - (n : ℂ) / 2)))
        = (((‖x‖ ^ 2 / 4 : ℝ) : ℂ) ^ ((n : ℂ) / 2 - α - 1) * ((‖x‖ ^ 2 / 4 : ℝ) : ℂ)) *
            Complex.exp (-((‖x‖ ^ 2 / 4 : ℝ) : ℂ) / (t : ℂ)) *
            ((t : ℂ) ^ (-2 : ℂ) * (t : ℂ) ^ (1 + α - (n : ℂ) / 2)) := by ring
      _ = _ := by rw [hpowb, hpowt]
  have hheat :
      (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) * (TauCeti.heatKernel t x : ℂ)) =
        ((4 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) *
          ∫ t in Ioi (0 : ℝ),
            Complex.exp (-((‖x‖ ^ 2 / 4 : ℝ) : ℂ) / (t : ℂ)) *
              (t : ℂ) ^ (α - (n : ℂ) / 2 - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
      show 4 * Real.pi * t = (4 * Real.pi) * t by ring,
      Real.mul_rpow (by positivity) ht.le, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_exp]
    have hspow : (t : ℂ) ^ (α - 1) * ((t ^ (-(n : ℝ) / 2) : ℝ) : ℂ) =
        (t : ℂ) ^ (α - (n : ℂ) / 2 - 1) := by
      rw [Complex.ofReal_cpow ht.le, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne')]
      congr 1; push_cast; ring
    have hexp : Complex.exp ((-‖x‖ ^ 2 / (4 * t) : ℝ) : ℂ) =
        Complex.exp (-((‖x‖ ^ 2 / 4 : ℝ) : ℂ) / (t : ℂ)) := by
      congr 1; push_cast; ring
    rw [hexp]
    calc (t : ℂ) ^ (α - 1) *
          ((((4 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * ((t ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (-((‖x‖ ^ 2 / 4 : ℝ) : ℂ) / (t : ℂ)))
        = (((4 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
            (Complex.exp (-((‖x‖ ^ 2 / 4 : ℝ) : ℂ) / (t : ℂ)) *
              ((t : ℂ) ^ (α - 1) * ((t ^ (-(n : ℝ) / 2) : ℝ) : ℂ))) := by ring
      _ = _ := by rw [hspow]
  have hbpow : ((‖x‖ ^ 2 / 4 : ℝ) : ℂ) ^ ((n : ℂ) / 2 - α) =
      (‖x‖ : ℂ) ^ ((n : ℂ) - 2 * α) * (4 : ℂ) ^ (α - (n : ℂ) / 2) := by
    have hxC : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    have hlogx : ((‖x‖ ^ 2 : ℝ) : ℂ) ^ ((n : ℂ) / 2 - α) = (‖x‖ : ℂ) ^ ((n : ℂ) - 2 * α) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hx0.ne')),
        Complex.cpow_def_of_ne_zero hxC, ← Complex.ofReal_log (sq_nonneg ‖x‖),
        ← Complex.ofReal_log hx0.le, Real.log_pow, Nat.cast_ofNat, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      congr 1; ring
    have h4inv : (((4⁻¹ : ℝ) : ℂ)) ^ ((n : ℂ) / 2 - α) = (4 : ℂ) ^ (α - (n : ℂ) / 2) := by
      rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite,
        ite_eq_right (Complex.slitPlane_arg_ne_pi (Complex.ofReal_mem_slitPlane.mpr (by norm_num))),
        ← Complex.cpow_neg]
      congr 1; ring
    rw [show ‖x‖ ^ 2 / 4 = (‖x‖ ^ 2) * 4⁻¹ by ring,
      ofReal_mul_cpow_of_pos (pow_pos hx0 2) (by positivity), hlogx, h4inv]
  have hint_const :
      ((‖x‖ ^ 2 / 4 : ℝ) : ℂ) ^ ((n : ℂ) / 2 - α) *
        ∫ t in Ioi (0 : ℝ),
          Complex.exp (-((‖x‖ ^ 2 / 4 : ℝ) : ℂ) / (t : ℂ)) *
            (t : ℂ) ^ (α - (n : ℂ) / 2 - 1) =
        Complex.Gamma ((n : ℂ) / 2 - α) := by
    rw [← integral_const_mul]
    simpa [mul_assoc] using hsub1.symm.trans hint_g
  have hbne : ((‖x‖ ^ 2 / 4 : ℝ) : ℂ) ^ ((n : ℂ) / 2 - α) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hb.ne'))
  have hint_t :
      ∫ t in Ioi (0 : ℝ),
          Complex.exp (-((‖x‖ ^ 2 / 4 : ℝ) : ℂ) / (t : ℂ)) *
            (t : ℂ) ^ (α - (n : ℂ) / 2 - 1) =
        Complex.Gamma ((n : ℂ) / 2 - α) * (‖x‖ : ℂ) ^ (2 * α - (n : ℂ)) *
          (4 : ℂ) ^ ((n : ℂ) / 2 - α) := by
    apply mul_left_cancel₀ hbne
    rw [hint_const, hbpow]
    have hx_cancel : (‖x‖ : ℂ) ^ ((n : ℂ) - 2 * α) * (‖x‖ : ℂ) ^ (2 * α - (n : ℂ)) = 1 := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx0.ne'),
        show (n : ℂ) - 2 * α + (2 * α - (n : ℂ)) = 0 by ring, Complex.cpow_zero]
    have h4_cancel : (4 : ℂ) ^ (α - (n : ℂ) / 2) * (4 : ℂ) ^ ((n : ℂ) / 2 - α) = 1 := by
      rw [← Complex.cpow_add _ _ (by norm_num : (4 : ℂ) ≠ 0),
        show α - (n : ℂ) / 2 + ((n : ℂ) / 2 - α) = 0 by ring, Complex.cpow_zero]
    symm
    calc (‖x‖ : ℂ) ^ ((n : ℂ) - 2 * α) * (4 : ℂ) ^ (α - (n : ℂ) / 2) *
          (Complex.Gamma ((n : ℂ) / 2 - α) * (‖x‖ : ℂ) ^ (2 * α - (n : ℂ)) *
            (4 : ℂ) ^ ((n : ℂ) / 2 - α))
        = Complex.Gamma ((n : ℂ) / 2 - α) *
            ((‖x‖ : ℂ) ^ ((n : ℂ) - 2 * α) * (‖x‖ : ℂ) ^ (2 * α - (n : ℂ))) *
            ((4 : ℂ) ^ (α - (n : ℂ) / 2) * (4 : ℂ) ^ ((n : ℂ) / 2 - α)) := by ring
      _ = Complex.Gamma ((n : ℂ) / 2 - α) := by rw [hx_cancel, h4_cancel, mul_one, mul_one]
  rw [hheat, hint_t, rieszPotentialKernel_apply, rieszGamma_apply]
  have hpi4 : (((4 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) =
      (Real.pi : ℂ) ^ (-(n : ℂ) / 2) * (4 : ℂ) ^ (-(n : ℂ) / 2) := by
    rw [show (4 * Real.pi : ℝ) = Real.pi * 4 by ring, Real.mul_rpow Real.pi_pos.le (by norm_num),
      Complex.ofReal_mul, Complex.ofReal_cpow Real.pi_pos.le, Complex.ofReal_cpow (by norm_num)]
    congr 1 <;> (push_cast; ring)
  have h4pow : (4 : ℂ) ^ (-(n : ℂ) / 2) * (4 : ℂ) ^ ((n : ℂ) / 2 - α) = (2 : ℂ) ^ (-2 * α) := by
    rw [← Complex.cpow_add _ _ (by norm_num : (4 : ℂ) ≠ 0),
      show -(n : ℂ) / 2 + ((n : ℂ) / 2 - α) = -α by ring,
      show (4 : ℂ) = ((2 : ℕ) : ℂ) ^ (2 : ℕ) by norm_num,
      ← Complex.natCast_cpow_natCast_mul 2 2 (-α)]
    congr 1; push_cast; ring
  have h2neg : ((2 : ℂ) ^ (2 * α))⁻¹ = (2 : ℂ) ^ (-2 * α) := by
    rw [← Complex.cpow_neg]; congr 1; ring
  have hpineg : ((Real.pi : ℂ) ^ ((n : ℂ) / 2))⁻¹ = (Real.pi : ℂ) ^ (-(n : ℂ) / 2) := by
    rw [← Complex.cpow_neg]; congr 1; ring
  rw [hpi4]
  calc ((Real.pi : ℂ) ^ ((n : ℂ) / 2) * (2 : ℂ) ^ (2 * α) * Complex.Gamma α /
          Complex.Gamma ((n : ℂ) / 2 - α))⁻¹ * (‖x‖ : ℂ) ^ (2 * α - (n : ℂ))
      = Complex.Gamma ((n : ℂ) / 2 - α) *
          ((Real.pi : ℂ) ^ ((n : ℂ) / 2))⁻¹ * ((2 : ℂ) ^ (2 * α))⁻¹ *
          (Complex.Gamma α)⁻¹ * (‖x‖ : ℂ) ^ (2 * α - (n : ℂ)) := by
          field_simp [hGa, hGnu]
    _ = (Complex.Gamma α)⁻¹ *
          (((Real.pi : ℂ) ^ (-(n : ℂ) / 2) * (4 : ℂ) ^ (-(n : ℂ) / 2)) *
            (Complex.Gamma ((n : ℂ) / 2 - α) * (‖x‖ : ℂ) ^ (2 * α - (n : ℂ)) *
              (4 : ℂ) ^ ((n : ℂ) / 2 - α))) := by
          rw [hpineg, h2neg, ← h4pow]; ring

/-! ### Theorem 3.1: `(i)` and `(ii)` (Repaired) and Counterexamples -/

/-- **Theorem 3.1 `(i)` (repaired)**: for `0 < n`, `0 < α.re < n / 2`, `1 ≤ p < n / (2 * α.re)`,
and `f ∈ L^p(ℝⁿ)`, the Riesz potential integral `∫ rieszPotentialKernel n α (x - y) * f y`
converges absolutely for almost every `x ∈ ℝⁿ`. -/
theorem ae_integrable_rieszPotentialKernel_mul {n : ℕ} (hn : 0 < n) {α : ℂ}
    (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 2) {p : ℝ≥0} (hp1 : 1 ≤ p)
    (hp_lt : (p : ℝ) < (n : ℝ) / (2 * α.re)) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f (p : ℝ≥0∞) volume) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume,
      Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ rieszPotentialKernel n α (x - y) * f y)
        volume := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact inferInstance
  set C₀ : ℝ := ‖rieszGamma α n‖⁻¹
  have hC₀ : 0 ≤ C₀ := inv_nonneg.mpr (norm_nonneg _)
  let K₀ : EuclideanSpace ℝ (Fin n) → ℝ :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2).indicator fun z ↦ C₀ * ‖z‖ ^ (2 * α.re - n)
  let K_inf : EuclideanSpace ℝ (Fin n) → ℝ :=
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ.indicator
      fun z ↦ C₀ * ‖z‖ ^ (2 * α.re - n)
  have hK₀_int : Integrable K₀ volume := by
    rw [integrable_indicator_iff measurableSet_ball]
    have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < 2 * α.re - n := by
      rw [finrank_euclideanSpace_fin]; linarith
    exact (TauCeti.integrableOn_norm_rpow_ball (mu := volume) hs).const_mul C₀
  have hK₀_ae_int : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume,
      Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ (K₀ (x - y) : ℂ) * f y) volume := by
    have : Fact ((1 : ℝ≥0∞) ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast hp1⟩
    exact (ae_integrable_convOpLp n (p : ℝ≥0∞) (fun z ↦ (K₀ z : ℂ))
      hK₀_int.ofReal (hf.toLp f)).mono fun x hx ↦ by
        refine hx.congr ?_
        filter_upwards [hf.coeFn_toLp] with y hy
        rw [hy]
  have hK_inf_holder : ∀ x : EuclideanSpace ℝ (Fin n),
      Integrable (fun y ↦ K_inf (x - y) * ‖f y‖) volume := by
    intro x
    have hK_inf_meas : AEStronglyMeasurable K_inf volume :=
      ((by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin n) ↦
          C₀ * ‖z‖ ^ (2 * α.re - n)).indicator
        isClosed_closedBall.measurableSet.compl).aestronglyMeasurable
    rcases hp1.eq_or_lt with rfl | hp1_lt
    · have hf1 : Integrable (fun y ↦ ‖f y‖) volume :=
        (memLp_one_iff_integrable.mp hf).norm
      refine (hf1.const_mul C₀).mono'
        ((hK_inf_meas.comp_measurePreserving
          (Measure.measurePreserving_sub_left volume x)).mul hf.norm.aestronglyMeasurable)
        (.of_forall fun y ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (norm_nonneg (f y))]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      dsimp only [K_inf]
      by_cases hy : x - y ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ
      · rw [indicator_of_mem hy,
          Real.norm_of_nonneg (mul_nonneg hC₀ (Real.rpow_nonneg (norm_nonneg _) _))]
        have h1 : 1 ≤ ‖x - y‖ :=
          le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
        exact mul_le_of_le_one_right hC₀ (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith))
      · rw [indicator_of_notMem hy, norm_zero]; exact hC₀
    · set q_nn : ℝ≥0 := p.conjExponent
      have hconj_nn : p.HolderConjugate q_nn := NNReal.HolderConjugate.conjExponent hp1_lt
      have hconj : ENNReal.HolderConjugate (p : ℝ≥0∞) (q_nn : ℝ≥0∞) := hconj_nn.coe_ennreal
      have hq0 : (q_nn : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hconj_nn.symm.ne_zero
      have hq_top : (q_nn : ℝ≥0∞) ≠ (∞ : ℝ≥0∞) := ENNReal.coe_ne_top
      have hq_real : (q_nn : ℝ≥0∞).toReal = (p : ℝ) / ((p : ℝ) - 1) := by
        rw [ENNReal.coe_toReal]
        simp only [q_nn, NNReal.conjExponent, NNReal.coe_div, NNReal.coe_sub hp1_lt.le,
          NNReal.coe_one]
      have hpow_lt : (2 * α.re - (n : ℝ)) * (q_nn : ℝ≥0∞).toReal < -(n : ℝ) := by
        have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp1_lt
        rw [hq_real]
        have h1 : (p : ℝ) * (2 * α.re) < n := (lt_div_iff₀ (by positivity)).mp hp_lt
        rw [mul_div_assoc', div_lt_iff₀ (sub_pos.mpr hp_gt1)]
        nlinarith
      have hK_inf_q : MemLp K_inf (q_nn : ℝ≥0∞) volume := by
        rw [← integrable_norm_rpow_iff hK_inf_meas hq0 hq_top]
        have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖K_inf z‖ ^ (q_nn : ℝ≥0∞).toReal) =
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ.indicator
              (fun z ↦ C₀ ^ (q_nn : ℝ≥0∞).toReal *
                ‖z‖ ^ ((2 * α.re - n) * (q_nn : ℝ≥0∞).toReal)) := by
          ext z
          by_cases hz : z ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ
          · rw [indicator_of_mem hz,
              show K_inf z = C₀ * ‖z‖ ^ (2 * α.re - n) from indicator_of_mem hz _,
              Real.norm_of_nonneg (mul_nonneg hC₀ (Real.rpow_nonneg (norm_nonneg _) _)),
              Real.mul_rpow hC₀ (Real.rpow_nonneg (norm_nonneg _) _),
              ← Real.rpow_mul (norm_nonneg _)]
          · have hq_real_ne : (q_nn : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hconj_nn.symm.ne_zero
            simp [K_inf, hz, Real.zero_rpow hq_real_ne]
        rw [heq, integrable_indicator_iff isClosed_closedBall.measurableSet.compl]
        have hint := (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
          (E := EuclideanSpace ℝ (Fin n)) (mu := volume) zero_lt_one).mpr
          (by rw [finrank_euclideanSpace_fin]; exact hpow_lt)
        exact hint.const_mul (C₀ ^ (q_nn : ℝ≥0∞).toReal)
      have hK_inf_shift : MemLp (fun y ↦ K_inf (x - y)) (q_nn : ℝ≥0∞) volume :=
        hK_inf_q.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
      have := hconj.symm
      exact hK_inf_shift.integrable_mul hf.norm
  filter_upwards [hK₀_ae_int] with x hx_int
  have hmeas_int : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ rieszPotentialKernel n α (x - y) * f y) volume :=
    (((measurable_rieszPotentialKernel n α).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable).mul hf.aestronglyMeasurable
  have hK₀_int_x : Integrable (fun y ↦ K₀ (x - y) * ‖f y‖) volume := by
    refine hx_int.norm.congr (.of_forall fun y ↦ ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (indicator_nonneg (fun _ _ ↦ mul_nonneg hC₀ (Real.rpow_nonneg (norm_nonneg _) _)) _)]
  refine (hK₀_int_x.add (hK_inf_holder x)).mono' hmeas_int (.of_forall fun y ↦ ?_)
  rw [norm_mul]
  by_cases hxy : x - y = 0
  · rw [hxy, rieszPotentialKernel_apply, norm_zero, Complex.ofReal_zero,
      Complex.zero_cpow (show 2 * α - (n : ℂ) ≠ 0 by
        intro h; have hre := congrArg Complex.re h
        simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
          sub_zero, Complex.natCast_re, Complex.zero_re] at hre
        linarith), mul_zero, norm_zero, zero_mul]
    exact add_nonneg (mul_nonneg (indicator_nonneg (fun _ _ ↦ by positivity) _) (norm_nonneg _))
      (mul_nonneg (indicator_nonneg (fun _ _ ↦ by positivity) _) (norm_nonneg _))
  · rw [norm_rieszPotentialKernel n α hxy]
    by_cases hball : x - y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2
    · have hKinf_nn : 0 ≤ K_inf (x - y) * ‖f y‖ :=
        mul_nonneg (indicator_nonneg (fun _ _ ↦ by positivity) _) (norm_nonneg _)
      calc C₀ * ‖x - y‖ ^ (2 * α.re - (n : ℝ)) * ‖f y‖
          = K₀ (x - y) * ‖f y‖ := by simp only [K₀, indicator_of_mem hball]
        _ ≤ K₀ (x - y) * ‖f y‖ + K_inf (x - y) * ‖f y‖ := le_add_of_nonneg_right hKinf_nn
    · have hnorm2 : 2 ≤ ‖x - y‖ := by
        simpa [Metric.mem_ball, dist_zero_right] using hball
      have hnb : x - y ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ := by
        simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]; linarith
      have hK₀_nn : 0 ≤ K₀ (x - y) * ‖f y‖ :=
        mul_nonneg (indicator_nonneg (fun _ _ ↦ by positivity) _) (norm_nonneg _)
      calc C₀ * ‖x - y‖ ^ (2 * α.re - (n : ℝ)) * ‖f y‖
          = K_inf (x - y) * ‖f y‖ := by simp only [K_inf, indicator_of_mem hnb]
        _ ≤ K₀ (x - y) * ‖f y‖ + K_inf (x - y) * ‖f y‖ := le_add_of_nonneg_left hK₀_nn

/-- **Counterexample to printed Theorem 3.1 `(i)`** (`p ∈ [1, ∞)` without `p < n / (2 α.re)`):
for `n = 3`, `α = 1`, `p = 2` (so `0 < α.re < 3 / 2` and `p ≥ 3 / 2 = n / (2 α.re)`), there exists
`f ∈ L²(ℝ³)` such that `y ↦ rieszPotentialKernel 3 1 (x - y) * f y` fails to be integrable at
EVERY `x ∈ ℝ³`. -/
theorem not_integrable_rieszPotential_of_ge_threshold :
    let f : EuclideanSpace ℝ (Fin 3) → ℂ := fun y ↦
      if 1 ≤ ‖y‖ then ((‖y‖ ^ (-2 : ℝ) : ℝ) : ℂ) else 0
    MemLp f 2 volume ∧
      ∀ x : EuclideanSpace ℝ (Fin 3),
        ¬ Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦
          rieszPotentialKernel 3 (1 : ℂ) (x - y) * f y) volume := by
  dsimp only
  let f : EuclideanSpace ℝ (Fin 3) → ℂ := fun y ↦
    if 1 ≤ ‖y‖ then ((‖y‖ ^ (-2 : ℝ) : ℝ) : ℂ) else 0
  have hf_meas : AEStronglyMeasurable f volume :=
    (Measurable.ite (measurableSet_le measurable_const continuous_norm.measurable)
      (Complex.continuous_ofReal.measurable.comp (continuous_norm.measurable.pow_const _))
      measurable_const).aestronglyMeasurable
  have hf2 : MemLp f 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hf_meas]
    have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖f y‖ ^ 2) =
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ.indicator (fun y ↦ ‖y‖ ^ (-4 : ℝ)) +
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator (fun _ ↦ (1 : ℝ)) := by
      ext y
      dsimp only [Pi.add_apply]
      by_cases h1 : 1 ≤ ‖y‖
      · rcases eq_or_lt_of_le h1 with h | h
        · have hy_c : y ∉ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ := by
            simp [Metric.mem_closedBall, dist_zero_right, h]
          have hy_s : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
            simpa [Metric.mem_sphere, dist_zero_right] using h.symm
          rw [indicator_of_notMem hy_c, indicator_of_mem hy_s, zero_add]
          simp [f, ← h]
        · have hy_c : y ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ := by
            simpa [Metric.mem_closedBall, dist_zero_right] using h
          have hy_s : y ∉ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
            simp [h.ne']
          rw [indicator_of_mem hy_c, indicator_of_notMem hy_s, add_zero]
          have hif : f y = ((‖y‖ ^ (-2 : ℝ) : ℝ) : ℂ) := by dsimp [f]; split_ifs; rfl
          rw [hif, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
            ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
          norm_num
      · have hy_c : y ∉ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ := by
          simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_not]; linarith
        have hy_s : y ∉ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
          simp only [Metric.mem_sphere, dist_zero_right]; linarith
        rw [indicator_of_notMem hy_c, indicator_of_notMem hy_s, add_zero]
        simp [f, h1]
    rw [heq]
    have h1 : Integrable ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ.indicator
        (fun y ↦ ‖y‖ ^ (-4 : ℝ))) volume := by
      rw [integrable_indicator_iff isClosed_closedBall.measurableSet.compl]
      exact (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
        (E := EuclideanSpace ℝ (Fin 3)) (mu := volume) zero_lt_one).mpr
        (by rw [finrank_euclideanSpace_fin]; norm_num)
    have h2 : Integrable ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator
        (fun _ ↦ (1 : ℝ))) volume := by
      rw [integrable_indicator_iff isClosed_sphere.measurableSet]
      exact integrableOn_const (hs := (isCompact_sphere 0 1).measure_lt_top.ne)
    exact h1.add h2
  refine ⟨hf2, fun x hint ↦ ?_⟩
  set R : ℝ := max 1 (2 * ‖x‖)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRx : 2 * ‖x‖ ≤ R := le_max_right _ _
  have hc : 0 < ‖rieszGamma (1 : ℂ) 3‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (rieszGamma_ne_zero (by norm_num) (by norm_num)))
  have hdiv : ¬ IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ (-3 : ℝ))
      (Metric.closedBall 0 R)ᶜ volume := by
    rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hR, finrank_euclideanSpace_fin]
    norm_num
  apply hdiv
  refine ((hint.norm.div_const (‖rieszGamma (1 : ℂ) 3‖⁻¹ * (3 / 2) ^ (-1 : ℝ))).integrableOn
    ).mono' (Measurable.pow_const continuous_norm.measurable _).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with y hy
  have hyR : R < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hy1 : 1 ≤ ‖y‖ := le_trans hR1 hyR.le
  have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le zero_lt_one hy1
  have hxy_le : ‖x - y‖ ≤ 3 / 2 * ‖y‖ := by
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ 1 / 2 * R + ‖y‖ := by linarith
      _ ≤ 1 / 2 * ‖y‖ + ‖y‖ := by linarith
      _ = 3 / 2 * ‖y‖ := by ring
  have hxy_pos : 0 < ‖x - y‖ := by
    have hlow : 1 / 2 * ‖y‖ ≤ ‖x - y‖ := by
      have h1 : ‖y‖ - ‖x‖ ≤ ‖y - x‖ := norm_sub_norm_le y x
      rw [norm_sub_rev] at h1
      linarith
    linarith
  have hxy_ne : x - y ≠ 0 := norm_pos_iff.mp hxy_pos
  have hrpow : (3 / 2 : ℝ) ^ (-1 : ℝ) * ‖y‖ ^ (-1 : ℝ) ≤ ‖x - y‖ ^ (-1 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) hy_pos.le]
    exact Real.rpow_le_rpow_of_nonpos hxy_pos hxy_le (by norm_num)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖y‖ ^ (-3 : ℝ)),
    le_div_iff₀ (by positivity), norm_mul, norm_rieszPotentialKernel 3 (1 : ℂ) hxy_ne]
  have hif : f y = ((‖y‖ ^ (-2 : ℝ) : ℝ) : ℂ) := by dsimp [f]; split_ifs; rfl
  change ‖y‖ ^ (-3 : ℝ) * (‖rieszGamma (1 : ℂ) 3‖⁻¹ * (3 / 2) ^ (-1 : ℝ)) ≤
    ‖rieszGamma (1 : ℂ) 3‖⁻¹ * ‖x - y‖ ^ (2 * (1 : ℂ).re - 3) * ‖f y‖
  rw [hif, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hy_pos.le _),
    show 2 * (1 : ℂ).re - 3 = (-1 : ℝ) by norm_num]
  have hmul_le : ‖rieszGamma (1 : ℂ) 3‖⁻¹ * (3 / 2 : ℝ) ^ (-1 : ℝ) * ‖y‖ ^ (-3 : ℝ) ≤
      ‖rieszGamma (1 : ℂ) 3‖⁻¹ * ‖x - y‖ ^ (-1 : ℝ) * ‖y‖ ^ (-2 : ℝ) := by
    have h3 : ‖y‖ ^ (-3 : ℝ) = ‖y‖ ^ (-1 : ℝ) * ‖y‖ ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hy_pos]; norm_num
    rw [h3]
    calc ‖rieszGamma (1 : ℂ) 3‖⁻¹ * (3 / 2 : ℝ) ^ (-1 : ℝ) * (‖y‖ ^ (-1 : ℝ) * ‖y‖ ^ (-2 : ℝ))
        = ‖rieszGamma (1 : ℂ) 3‖⁻¹ * ((3 / 2 : ℝ) ^ (-1 : ℝ) * ‖y‖ ^ (-1 : ℝ)) *
            ‖y‖ ^ (-2 : ℝ) := by ring
      _ ≤ ‖rieszGamma (1 : ℂ) 3‖⁻¹ * ‖x - y‖ ^ (-1 : ℝ) * ‖y‖ ^ (-2 : ℝ) := by
          gcongr
  linarith

/-- **Theorem 3.1 `(ii)` (repaired, `eLpNorm` inequality)**: for `0 < n`, `0 < α.re < n / 2`,
`q > n / (n - 2 α.re)`, and `p = n q / (n + 2 q α.re)` (equivalently `1 < p` and
`1 / q = 1 / p - 2 α.re / n`), there exists `0 < C` such that
`eLpNorm (rieszPotentialIntegral n α f) q volume ≤ C * eLpNorm f p volume` for all `f`. -/
theorem eLpNorm_rieszPotentialIntegral_le {n : ℕ} {α : ℂ}
    (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 2) {p q : ℝ≥0} (hp : 1 < p)
    (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - 2 * α.re / n) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℂ,
      eLpNorm (rieszPotentialIntegral n α f) (q : ℝ≥0∞) volume ≤
        C * eLpNorm f (p : ℝ≥0∞) volume := by
  have h2α : 0 < 2 * α.re := by positivity
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_eLpNorm_rieszPotential_le
    (E := EuclideanSpace ℝ (Fin n)) (F := ℂ) volume h2α hp
    (by rw [finrank_euclideanSpace_fin]; exact hpq)
  set Cg : ℝ≥0 := ‖(rieszGamma α n)⁻¹‖₊
  refine ⟨Cg * C₀ + 1, by positivity, fun f ↦ ?_⟩
  by_cases hf : AEStronglyMeasurable f volume
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.mul_top (by simp)]
    exact le_top
  have hmeas := aestronglyMeasurable_rieszPotentialIntegral n α hf
  rcases eq_or_ne (q : ℝ≥0∞) 0 with hq0 | hq0
  · rw [hq0, eLpNorm_exponent_zero hmeas]; simp
  have hq_pos : (0 : ℝ≥0∞) < (q : ℝ≥0∞) := pos_iff_ne_zero.mpr hq0
  calc eLpNorm (rieszPotentialIntegral n α f) (q : ℝ≥0∞) volume
      ≤ eLpNorm (fun x ↦ ‖(rieszGamma α n)⁻¹‖ₑ *
          TauCeti.rieszPotential volume (2 * α.re) f x) (q : ℝ≥0∞) volume := by
        refine eLpNorm_mono_eNorm hmeas fun x ↦ ?_
        rw [eNorm_eq_self]
        exact enorm_rieszPotentialIntegral_le_rieszPotential n hαn f x
    _ = ‖(rieszGamma α n)⁻¹‖ₑ *
          eLpNorm (TauCeti.rieszPotential volume (2 * α.re) f) (q : ℝ≥0∞) volume :=
        eLpNorm_const_mul_ennreal_of_pos hq_pos
    _ ≤ (Cg : ℝ≥0∞) * ((C₀ : ℝ≥0∞) * eLpNorm f (p : ℝ≥0∞) volume) := by
        gcongr
        · exact le_rfl
        · exact hC₀ f
    _ ≤ ((Cg * C₀ + 1 : ℝ≥0) : ℝ≥0∞) * eLpNorm f (p : ℝ≥0∞) volume := by
        rw [← mul_assoc]
        gcongr
        norm_cast
        exact le_self_add

/-- **Theorem 3.1 `(ii)` (bounded linear operator on $L^p \to L^q$)**:
`rieszPotentialOp` realizes `R_{α,n}` as a continuous linear map `L^p(ℝⁿ) →L[ℂ] L^q(ℝⁿ)`. -/
def rieszPotentialOp {n : ℕ} (hn : 0 < n) {α : ℂ} (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 2)
    {p q : ℝ≥0} [Fact ((1 : ℝ≥0∞) ≤ (p : ℝ≥0∞))] [Fact ((1 : ℝ≥0∞) ≤ (q : ℝ≥0∞))]
    (hp : 1 < p) (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - 2 * α.re / n) (hq_pos : 0 < q) :
    Lp ℂ (p : ℝ≥0∞) (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ (q : ℝ≥0∞) (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  let hEx := eLpNorm_rieszPotentialIntegral_le hα0 hαn hp hpq
  let C : ℝ≥0 := hEx.choose
  have hC : ∀ f : EuclideanSpace ℝ (Fin n) → ℂ,
      eLpNorm (rieszPotentialIntegral n α f) (q : ℝ≥0∞) volume ≤
        (C : ℝ≥0∞) * eLpNorm f (p : ℝ≥0∞) volume := hEx.choose_spec.2
  have hmem : ∀ f : Lp ℂ (p : ℝ≥0∞) (volume : Measure (EuclideanSpace ℝ (Fin n))),
      MemLp (rieszPotentialIntegral n α f) (q : ℝ≥0∞) volume := fun f ↦
    memLp_iff.mpr <| (hC f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.eLpNorm_lt_top f))
  have hp_lt : (p : ℝ) < (n : ℝ) / (2 * α.re) := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq_pos
    have h1 : 2 * α.re / n < (p : ℝ)⁻¹ := by linarith [inv_pos.mpr hq0]
    have hp0 : (0 : ℝ) < p := lt_trans zero_lt_one hp
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [lt_div_iff₀ (by positivity)]
    have h2 : 2 * α.re < (p : ℝ)⁻¹ * n := (div_lt_iff₀ hn0).mp h1
    have h5 : (p : ℝ) * ((p : ℝ)⁻¹ * n) = n := by field_simp [hp0.ne']
    nlinarith [mul_lt_mul_of_pos_left h2 hp0]
  LinearMap.mkContinuous
    { toFun := fun f ↦ (hmem f).toLp (rieszPotentialIntegral n α f)
      map_add' := fun f g ↦ by
        apply Lp.ext
        have h1 := ae_integrable_rieszPotentialKernel_mul hn hα0 hαn hp.le hp_lt (Lp.memLp f)
        have h2 := ae_integrable_rieszPotentialKernel_mul hn hα0 hαn hp.le hp_lt (Lp.memLp g)
        filter_upwards [(hmem (f + g)).coeFn_toLp,
          Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _),
          (hmem f).coeFn_toLp, (hmem g).coeFn_toLp, h1, h2] with x hfg hadd hf hg hi1 hi2
        rw [hfg, hadd, Pi.add_apply, hf, hg, rieszPotentialIntegral_def, rieszPotentialIntegral_def,
          rieszPotentialIntegral_def, ← integral_add hi1 hi2]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with y hy
        rw [hy, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [(hmem (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((hmem f).toLp _), (hmem f).coeFn_toLp] with x hcf hsmul hf
        rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, smul_eq_mul, hf,
          rieszPotentialIntegral_def, rieszPotentialIntegral_def, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul]; ring }
    (C : ℝ) fun f ↦ by
      rw [Lp.norm_def, Lp.norm_def]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [eLpNorm_congr_ae (hmem f).coeFn_toLp]
      have htop : (C : ℝ≥0∞) * eLpNorm f (p : ℝ≥0∞) volume ≠ (∞ : ℝ≥0∞) :=
        ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_lt_top f).ne
      exact (ENNReal.toReal_mono htop (hC f)).trans_eq (by
        rw [ENNReal.toReal_mul, ENNReal.coe_toReal])

/-- Almost-everywhere evaluation of `rieszPotentialOp`. -/
theorem rieszPotentialOp_apply_ae {n : ℕ} (hn : 0 < n) {α : ℂ} (hα0 : 0 < α.re)
    (hαn : α.re < (n : ℝ) / 2) {p q : ℝ≥0} [Fact ((1 : ℝ≥0∞) ≤ (p : ℝ≥0∞))]
    [Fact ((1 : ℝ≥0∞) ≤ (q : ℝ≥0∞))] (hp : 1 < p)
    (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - 2 * α.re / n) (hq_pos : 0 < q)
    (f : Lp ℂ (p : ℝ≥0∞) (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (rieszPotentialOp hn hα0 hαn hp hpq hq_pos f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      rieszPotentialIntegral n α f := by
  dsimp only [rieszPotentialOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

/-- **Counterexample 1 to printed Theorem 3.1 `(ii)`**: for `n = 3`, `α = 1 / 2`, `q = 2`,
the printed exponent `p(α, n, q) := n * q / (2 + 2 * q * α.re) = 3 / 2` does not satisfy the
boundedness inequality `‖R_{1/2, 3} f‖_{L²} ≤ C ‖f‖_{L^{3/2}}`. -/
theorem not_bounded_rieszPotential_printed_exponent :
    let p_printed : ℝ≥0 := 3 * 2 / (2 + 2 * 2 * (1 / 2 : ℝ≥0))
    ¬ ∃ C : ℝ≥0, ∀ f : EuclideanSpace ℝ (Fin 3) → ℂ,
      eLpNorm (rieszPotentialIntegral 3 (1 / 2 : ℂ) f) 2 volume ≤
        C * eLpNorm f (p_printed : ℝ≥0∞) volume := by
  intro p_printed ⟨C, hC⟩
  have hp_val : (p_printed : ℝ) = 3 / 2 := by dsimp [p_printed]; norm_num
  let f₀ : EuclideanSpace ℝ (Fin 3) → ℂ :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator fun _ ↦ 1
  have hgam : 0 < rieszGammaReal (1 / 2) 3 := rieszGammaReal_pos (by norm_num) (by norm_num)
  have hgam_eq : rieszGamma (1 / 2 : ℂ) 3 = (rieszGammaReal (1 / 2) 3 : ℂ) := by
    simpa [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; rfl] using rieszGamma_ofReal (1 / 2) 3
  have hf₀_meas : AEStronglyMeasurable f₀ volume :=
    (aestronglyMeasurable_const.indicator measurableSet_ball)
  have hf₀_p : 0 < eLpNorm f₀ (p_printed : ℝ≥0∞) volume ∧
      eLpNorm f₀ (p_printed : ℝ≥0∞) volume < (∞ : ℝ≥0∞) := by
    have hball : eLpNorm f₀ (p_printed : ℝ≥0∞) volume =
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ^ (1 / (p_printed : ℝ)) := by
      have hp0 : (p_printed : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (show (0 : ℝ) < p_printed by rw [hp_val]; norm_num).ne'
      rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet,
        eLpNorm_const' (c := (1 : ℂ)) hp0 ENNReal.coe_ne_top]
      simp [one_div]
    rw [hball]
    have hm_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩
    have hm_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) < (∞ : ℝ≥0∞) :=
      measure_ball_lt_top
    have hpow_pos : 0 < (1 / (p_printed : ℝ)) := by rw [hp_val]; norm_num
    refine ⟨ENNReal.rpow_pos hm_pos hm_top.ne,
      ENNReal.rpow_lt_top_of_nonneg hpow_pos.le hm_top.ne⟩
  have hkernel_nonneg : ∀ z : EuclideanSpace ℝ (Fin 3), z ≠ 0 →
      (rieszPotentialKernel 3 (1 / 2 : ℂ) z).im = 0 ∧
        (rieszPotentialKernel 3 (1 / 2 : ℂ) z).re =
          (rieszGammaReal (1 / 2) 3)⁻¹ * ‖z‖ ^ (-2 : ℝ) := fun z hz ↦ by
    have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [rieszPotentialKernel_apply, hgam_eq,
      show (2 * (1 / 2 : ℂ) - ((3 : ℕ) : ℂ)) = ((-2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hz0.le]
    norm_cast
  have hf₀_int : Integrable f₀ volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
  have hR_pos : 0 < eLpNorm (rieszPotentialIntegral 3 (1 / 2 : ℂ) f₀) 2 volume := by
    have hm_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩
    set c_low : ℝ := (rieszGammaReal (1 / 2) 3)⁻¹ * (2 : ℝ) ^ (-2 : ℝ) *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
    have hc_low : 0 < c_low := by
      have hm_real : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
        ENNReal.toReal_pos hm_pos.ne' measure_ball_lt_top.ne
      exact mul_pos (mul_pos (inv_pos.mpr hgam) (by positivity)) hm_real
    have hlow : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        c_low ≤ ‖rieszPotentialIntegral 3 (1 / 2 : ℂ) f₀ x‖ := by
      intro x hx
      have hx1 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have hint_x : Integrable
          (fun y ↦ rieszPotentialKernel 3 (1 / 2 : ℂ) (x - y) * f₀ y) volume := by
        have hloc : IntegrableOn (fun y ↦ (rieszGammaReal (1 / 2) 3)⁻¹ * ‖x - y‖ ^ (-2 : ℝ))
            (Metric.ball 0 1) volume := by
          have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) < (-2 : ℝ) := by
            rw [finrank_euclideanSpace_fin]; norm_num
          exact ((TauCeti.locallyIntegrable_norm_sub_rpow hs x).integrableOn_isCompact
            (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall |>.const_mul _
        refine (hloc.integrable_indicator measurableSet_ball).mono' ?_ (.of_forall fun y ↦ ?_)
        · exact ((measurable_rieszPotentialKernel 3 (1 / 2)).comp
            (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
            hf₀_meas
        · by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1
          · rw [indicator_of_mem hy]
            by_cases hxy : x - y = 0
            · rw [hxy, rieszPotentialKernel_apply, norm_zero, Complex.ofReal_zero,
                Complex.zero_cpow (by norm_num : (2 * (1 / 2 : ℂ) - ((3 : ℕ) : ℂ)) ≠ 0),
                mul_zero, zero_mul, norm_zero, Real.zero_rpow (by norm_num), mul_zero]
            · rw [norm_mul, norm_rieszPotentialKernel 3 (1 / 2) hxy]
              simp only [f₀, indicator_of_mem hy, norm_one, mul_one, hgam_eq, Complex.norm_real,
                Real.norm_of_nonneg hgam.le, Nat.cast_ofNat]
              have hre2 : 2 * ((1 / 2 : ℂ)).re - 3 = (-2 : ℝ) := by norm_num
              rw [hre2]
          · simp [f₀, hy]
      have hre_ge : c_low ≤ (rieszPotentialIntegral 3 (1 / 2 : ℂ) f₀ x).re := by
        rw [rieszPotentialIntegral_def, ← Complex.reCLM_apply,
          ← Complex.reCLM.integral_comp_comm hint_x]
        have hconst_int : ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
            (rieszGammaReal (1 / 2) 3)⁻¹ * (2 : ℝ) ^ (-2 : ℝ) = c_low := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
        rw [← hconst_int]
        have hint_re : Integrable (fun y ↦
            (rieszPotentialKernel 3 (1 / 2 : ℂ) (x - y) * f₀ y).re) volume :=
          Complex.reCLM.integrable_comp hint_x
        rw [← integral_indicator measurableSet_ball]
        refine integral_mono_ae ((integrableOn_const (hs := measure_ball_lt_top.ne)
          ).integrable_indicator measurableSet_ball) hint_re ?_
        have hne_ae : ∀ᵐ y : EuclideanSpace ℝ (Fin 3) ∂volume, y ≠ x :=
          compl_mem_ae_iff.mpr (measure_singleton x)
        filter_upwards [hne_ae] with y hyx
        by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1
        · have hy1 : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
          have hxy : x - y ≠ 0 := sub_ne_zero.mpr hyx.symm
          have hxy0 : 0 < ‖x - y‖ := norm_pos_iff.mpr hxy
          have hxy2 : ‖x - y‖ ≤ 2 := by
            calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
              _ ≤ 1 + 1 := add_le_add hx1.le hy1.le
              _ = 2 := by norm_num
          have hrp : (2 : ℝ) ^ (-2 : ℝ) ≤ ‖x - y‖ ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos hxy0 hxy2 (by norm_num)
          have hk := hkernel_nonneg (x - y) hxy
          rw [indicator_of_mem hy]
          simp only [Complex.reCLM_apply, f₀, indicator_of_mem hy, mul_one]
          rw [hk.2]
          exact mul_le_mul_of_nonneg_left hrp (inv_nonneg.mpr hgam.le)
        · simp [indicator_of_notMem hy, f₀]
      exact hre_ge.trans (Complex.re_le_norm _)
    have hmeas_R := aestronglyMeasurable_rieszPotentialIntegral 3 (1 / 2) hf₀_meas
    have heLp_low : ENNReal.ofReal c_low *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ^ (1 / (2 : ℝ)) ≤
        eLpNorm (rieszPotentialIntegral 3 (1 / 2 : ℂ) f₀) 2 volume := by
      have hconst_ball : eLpNorm ((Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator
          fun _ ↦ (c_low : ℂ)) 2 volume =
          ENNReal.ofReal c_low *
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ^ (1 / (2 : ℝ)) := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet,
          eLpNorm_const' (c := (c_low : ℂ)) (by norm_num) (by norm_num),
          ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc_low.le]
        simp
      rw [← hconst_ball]
      refine eLpNorm_mono_ae
        (aestronglyMeasurable_const.indicator measurableSet_ball) (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1
      · simp only [indicator_of_mem hx, Complex.norm_real, Real.norm_of_nonneg hc_low.le]
        exact hlow x hx
      · simp [indicator_of_notMem hx]
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_low).ne'
      (ENNReal.rpow_pos hm_pos measure_ball_lt_top.ne).ne') heLp_low
  set A : ℝ≥0∞ := eLpNorm (rieszPotentialIntegral 3 (1 / 2 : ℂ) f₀) 2 volume
  set B : ℝ≥0∞ := eLpNorm f₀ (p_printed : ℝ≥0∞) volume
  have hA_top : A < (∞ : ℝ≥0∞) := by
    have h1 := hC f₀
    exact h1.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf₀_p.2)
  let r_real : ℝ := ((A.toReal) / (2 * ((C : ℝ) * B.toReal + 1))) ^ 2
  have hr_pos : 0 < r_real := by
    have hA_pos : 0 < A.toReal := ENNReal.toReal_pos hR_pos.ne' hA_top.ne
    positivity
  let fr : EuclideanSpace ℝ (Fin 3) → ℂ := fun y ↦ f₀ ((r_real⁻¹)⁻¹ • y)
  have hfr_eq : ∀ y, fr y = f₀ (r_real • y) := fun y ↦ by simp [fr]
  have hfr_norm : eLpNorm fr (p_printed : ℝ≥0∞) volume =
      ENNReal.ofReal (r_real ^ (-2 : ℝ)) * B := by
    have hcomp := MeasureTheory.Measure.eLpNorm_comp_inv_smul (μ := (volume : Measure
      (EuclideanSpace ℝ (Fin 3)))) f₀ (inv_ne_zero hr_pos.ne') (p_printed : ℝ≥0∞)
    rw [hcomp]
    congr 2
    rw [finrank_euclideanSpace_fin, Nat.cast_ofNat, ENNReal.coe_toReal, hp_val, abs_inv,
      abs_of_pos hr_pos, Real.inv_rpow hr_pos.le, Real.rpow_neg hr_pos.le]
    norm_num
  have hR_fr_eq : ∀ x : EuclideanSpace ℝ (Fin 3),
      rieszPotentialIntegral 3 (1 / 2 : ℂ) fr x =
        ((r_real⁻¹ : ℝ) : ℂ) * rieszPotentialIntegral 3 (1 / 2 : ℂ) f₀ ((r_real⁻¹)⁻¹ • x) := by
    intro x
    simp only [rieszPotentialIntegral_def, hfr_eq, inv_inv]
    have hsub : ∫ y : EuclideanSpace ℝ (Fin 3),
        rieszPotentialKernel 3 (1 / 2 : ℂ) (x - y) * f₀ (r_real • y) =
        |(r_real ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))⁻¹| •
          ∫ u : EuclideanSpace ℝ (Fin 3),
            rieszPotentialKernel 3 (1 / 2 : ℂ) (x - r_real⁻¹ • u) * f₀ u := by
      have hcv := Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ (Fin 3)))
        (fun u : EuclideanSpace ℝ (Fin 3) ↦
          rieszPotentialKernel 3 (1 / 2 : ℂ) (x - r_real⁻¹ • u) * f₀ u) r_real
      simpa only [smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul] using hcv
    rw [hsub, finrank_euclideanSpace_fin, abs_of_pos (by positivity), Complex.real_smul,
      ← integral_const_mul]
    have heq_int : ∫ u : EuclideanSpace ℝ (Fin 3),
        ((r_real ^ 3)⁻¹ : ℂ) * (rieszPotentialKernel 3 (1 / 2 : ℂ) (x - r_real⁻¹ • u) * f₀ u) =
        ((r_real⁻¹ : ℝ) : ℂ) * ∫ u : EuclideanSpace ℝ (Fin 3),
          rieszPotentialKernel 3 (1 / 2 : ℂ) (r_real • x - u) * f₀ u := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      have hkx : rieszPotentialKernel 3 (1 / 2 : ℂ) (x - r_real⁻¹ • u) =
          ((r_real ^ 2 : ℝ) : ℂ) * rieszPotentialKernel 3 (1 / 2 : ℂ) (r_real • x - u) := by
        have hvec : x - r_real⁻¹ • u = r_real⁻¹ • (r_real • x - u) := by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
        rw [hvec, rieszPotentialKernel_apply, rieszPotentialKernel_apply, norm_smul,
          Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos,
          show (2 * (1 / 2 : ℂ) - ((3 : ℕ) : ℂ)) = ((-2 : ℝ) : ℂ) by norm_num]
        by_cases hzu : r_real • x - u = 0
        · simp [hzu]
        · have hzu0 : 0 < ‖r_real • x - u‖ := norm_pos_iff.mpr hzu
          rw [ofReal_mul_cpow_of_pos (inv_pos.mpr hr_pos) hzu0,
            ← Complex.ofReal_cpow (inv_pos.mpr hr_pos).le, Real.inv_rpow hr_pos.le,
            Real.rpow_neg hr_pos.le, inv_inv, Complex.ofReal_cpow hr_pos.le,
            show ((2 : ℝ) : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
            ← Complex.ofReal_pow]
          ring
      dsimp only
      rw [hkx]
      push_cast
      have hr0 : (r_real : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      field_simp [hr0]
    simpa [Complex.ofReal_inv, Complex.ofReal_pow] using heq_int
  have hR_fr_norm : eLpNorm (rieszPotentialIntegral 3 (1 / 2 : ℂ) fr) 2 volume =
      ENNReal.ofReal (r_real ^ (-(5 / 2 : ℝ))) * A := by
    have heq_fun : rieszPotentialIntegral 3 (1 / 2 : ℂ) fr =
        ((r_real⁻¹ : ℝ) : ℂ) •
          fun x ↦ rieszPotentialIntegral 3 (1 / 2 : ℂ) f₀ ((r_real⁻¹)⁻¹ • x) :=
      funext hR_fr_eq
    rw [heq_fun, eLpNorm_const_smul,
      MeasureTheory.Measure.eLpNorm_comp_inv_smul (μ := (volume : Measure
        (EuclideanSpace ℝ (Fin 3)))) _ (inv_ne_zero hr_pos.ne') 2]
    rw [finrank_euclideanSpace_fin, Nat.cast_ofNat, ENNReal.toReal_ofNat, abs_inv,
      abs_of_pos hr_pos, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr_pos), ← mul_assoc,
      ← ENNReal.ofReal_mul (inv_pos.mpr hr_pos).le]
    congr 2
    rw [Real.inv_rpow hr_pos.le, ← Real.rpow_neg_one r_real, ← Real.rpow_neg hr_pos.le,
      ← Real.rpow_add hr_pos]
    congr 1; norm_num
  have hbound := hC fr
  rw [hR_fr_norm, hfr_norm] at hbound
  have hfin_eq : r_real ^ (-(5 / 2 : ℝ)) * A.toReal ≤
      (C : ℝ) * (r_real ^ (-2 : ℝ) * B.toReal) := by
    have hl := ENNReal.toReal_mono (by
      exact (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        hf₀_p.2)).ne) hbound
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (by positivity), ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal] at hl
    exact hl
  have hscale_mul : A.toReal ≤ (C : ℝ) * B.toReal * Real.sqrt r_real := by
    have hmul := mul_le_mul_of_nonneg_left hfin_eq (Real.rpow_pos_of_pos hr_pos (5 / 2 : ℝ)).le
    have h1 : r_real ^ (5 / 2 : ℝ) * (r_real ^ (-(5 / 2 : ℝ)) * A.toReal) = A.toReal := by
      rw [← mul_assoc, ← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    have h2 : r_real ^ (5 / 2 : ℝ) * ((C : ℝ) * (r_real ^ (-2 : ℝ) * B.toReal)) =
        (C : ℝ) * B.toReal * Real.sqrt r_real := by
      rw [Real.sqrt_eq_rpow]
      calc r_real ^ (5 / 2 : ℝ) * ((C : ℝ) * (r_real ^ (-2 : ℝ) * B.toReal))
          = (C : ℝ) * B.toReal * (r_real ^ (5 / 2 : ℝ) * r_real ^ (-2 : ℝ)) := by ring
        _ = (C : ℝ) * B.toReal * r_real ^ (5 / 2 + (-2 : ℝ)) := by rw [← Real.rpow_add hr_pos]
        _ = (C : ℝ) * B.toReal * r_real ^ (1 / 2 : ℝ) := by norm_num
    linarith
  have hsqrt : Real.sqrt r_real = A.toReal / (2 * ((C : ℝ) * B.toReal + 1)) := by
    dsimp only [r_real]
    rw [Real.sqrt_sq (by positivity)]
  rw [hsqrt] at hscale_mul
  have hA_pos : 0 < A.toReal := ENNReal.toReal_pos hR_pos.ne' hA_top.ne
  have hden : 0 < 2 * ((C : ℝ) * B.toReal + 1) := by positivity
  have hcb_le : (C : ℝ) * B.toReal < 2 * ((C : ℝ) * B.toReal + 1) := by
    have hB_nn : 0 ≤ B.toReal := ENNReal.toReal_nonneg
    nlinarith
  have hcontra : (C : ℝ) * B.toReal * (A.toReal / (2 * ((C : ℝ) * B.toReal + 1))) < A.toReal := by
    calc (C : ℝ) * B.toReal * (A.toReal / (2 * ((C : ℝ) * B.toReal + 1)))
        = ((C : ℝ) * B.toReal / (2 * ((C : ℝ) * B.toReal + 1))) * A.toReal := by ring
      _ < 1 * A.toReal := mul_lt_mul_of_pos_right ((div_lt_one hden).mpr hcb_le) hA_pos
      _ = A.toReal := one_mul _
  linarith

/-- **Counterexample 2 to printed Theorem 3.1 `(ii)`** (endpoint `q = n / (n - 2 α.re)`, `p = 1`):
for `n = 3`, `α = 1`, `q = 3` (`q = 3 / (3 - 2) = 3`), the corrected formula gives `p = 1`, and
taking `f = indicator (ball 0 1) 1 ∈ L¹(ℝ³)` yields `R_{1,3} f ∉ L³(ℝ³)`. -/
theorem not_bounded_rieszPotential_endpoint :
    let f : EuclideanSpace ℝ (Fin 3) → ℂ :=
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator fun _ ↦ 1
    MemLp f 1 volume ∧ eLpNorm (rieszPotentialIntegral 3 (1 : ℂ) f) 3 volume = (∞ : ℝ≥0∞) := by
  dsimp only
  let f : EuclideanSpace ℝ (Fin 3) → ℂ :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator fun _ ↦ 1
  have hf_int : Integrable f volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
  refine ⟨memLp_one_iff_integrable.mpr hf_int, ?_⟩
  have hgam : 0 < rieszGammaReal 1 3 := rieszGammaReal_pos (by norm_num) (by norm_num)
  have hgam_eq : rieszGamma (1 : ℂ) 3 = (rieszGammaReal 1 3 : ℂ) := by
    simpa using rieszGamma_ofReal 1 3
  have hm_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩).ne'
      measure_ball_lt_top.ne
  set c_low : ℝ := (rieszGammaReal 1 3)⁻¹ * 2⁻¹ *
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hc_low : 0 < c_low := by positivity
  have hlow : ∀ x ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2)ᶜ,
      c_low * ‖x‖ ^ (-1 : ℝ) ≤ ‖rieszPotentialIntegral 3 (1 : ℂ) f x‖ := by
    intro x hx
    have hx2 : 2 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hx0 : 0 < ‖x‖ := by linarith
    have hint_x : Integrable (fun y ↦ rieszPotentialKernel 3 (1 : ℂ) (x - y) * f y) volume := by
      refine (hf_int.norm.const_mul ((rieszGammaReal 1 3)⁻¹ * 1⁻¹)).mono' ?_
        (.of_forall fun y ↦ ?_)
      · exact ((measurable_rieszPotentialKernel 3 1).comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hf_int.aestronglyMeasurable
      · by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1
        · have hy1 : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
          have hxy1 : 1 < ‖x - y‖ := by
            have h1 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
            linarith
          have hxy : x - y ≠ 0 := norm_pos_iff.mp (by linarith)
          rw [norm_mul, norm_rieszPotentialKernel 3 (1 : ℂ) hxy, hgam_eq, Complex.norm_real,
            Real.norm_of_nonneg hgam.le]
          simp only [Complex.one_re, mul_one, Nat.cast_ofNat, f, indicator_of_mem hy, norm_one]
          have hrp : ‖x - y‖ ^ (2 * (1 : ℝ) - 3) ≤ 1 := by
            rw [show 2 * (1 : ℝ) - 3 = -1 by norm_num]
            exact Real.rpow_le_one_of_one_le_of_nonpos hxy1.le (by norm_num)
          simpa [inv_one, mul_one] using mul_le_mul_of_nonneg_left hrp (inv_nonneg.mpr hgam.le)
        · simp [f, hy]
    have hre_ge : c_low * ‖x‖ ^ (-1 : ℝ) ≤ (rieszPotentialIntegral 3 (1 : ℂ) f x).re := by
      rw [rieszPotentialIntegral_def, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm hint_x]
      have hconst_int : ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
          (rieszGammaReal 1 3)⁻¹ * 2⁻¹ * ‖x‖ ^ (-1 : ℝ) = c_low * ‖x‖ ^ (-1 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul]; dsimp only [c_low]; ring
      rw [← hconst_int, ← integral_indicator measurableSet_ball]
      refine integral_mono ((integrableOn_const (hs := measure_ball_lt_top.ne)
        ).integrable_indicator measurableSet_ball) (Complex.reCLM.integrable_comp hint_x) fun y ↦ ?_
      by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1
      · have hy1 : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
        have hxy1 : 1 < ‖x - y‖ := by
          have h1 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
          linarith
        have hxy_pos : 0 < ‖x - y‖ := by linarith
        have hxy_le : ‖x - y‖ ≤ 2 * ‖x‖ := by
          calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
            _ ≤ ‖x‖ + 1 := by linarith
            _ ≤ ‖x‖ + ‖x‖ := by linarith
            _ = 2 * ‖x‖ := by ring
        have hrp : 2⁻¹ * ‖x‖ ^ (-1 : ℝ) ≤ ‖x - y‖ ^ (-1 : ℝ) := by
          rw [show (2⁻¹ : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
            ← Real.mul_rpow zero_le_two hx0.le]
          exact Real.rpow_le_rpow_of_nonpos hxy_pos hxy_le (by norm_num)
        rw [indicator_of_mem hy]
        simp only [Complex.reCLM_apply, f, indicator_of_mem hy, mul_one, rieszPotentialKernel_apply,
          hgam_eq]
        have hexp : ((2 : ℂ) - ((3 : ℕ) : ℂ)) = ((-1 : ℝ) : ℂ) := by norm_num
        rw [hexp, ← Complex.ofReal_cpow hxy_pos.le, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
          Complex.ofReal_re]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hrp (inv_nonneg.mpr hgam.le)
      · simp [indicator_of_notMem hy, f]
    exact hre_ge.trans (Complex.re_le_norm _)
  by_contra hne_top
  have hlt_top : eLpNorm (rieszPotentialIntegral 3 (1 : ℂ) f) 3 volume < (∞ : ℝ≥0∞) :=
    lt_top_iff_ne_top.mpr hne_top
  have hmem3 : MemLp (rieszPotentialIntegral 3 (1 : ℂ) f) 3 volume :=
    memLp_iff.mpr hlt_top
  have hint3 : Integrable (fun x ↦ ‖rieszPotentialIntegral 3 (1 : ℂ) f x‖ ^ (3 : ℝ)) volume :=
    (integrable_norm_rpow_iff hmem3.aestronglyMeasurable (p := 3) (by norm_num) (by norm_num)).mpr
      (by simpa using hmem3)
  have hdiv : ¬ IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ (-3 : ℝ))
      (Metric.closedBall 0 2)ᶜ volume := by
    rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (by norm_num),
      finrank_euclideanSpace_fin]
    norm_num
  apply hdiv
  refine (hint3.div_const (c_low ^ (3 : ℝ))).integrableOn.mono'
    (Measurable.pow_const continuous_norm.measurable _).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with x hx
  have hx2 : 2 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hx0 : 0 < ‖x‖ := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ (-3 : ℝ)),
    le_div_iff₀ (by positivity)]
  calc ‖x‖ ^ (-3 : ℝ) * c_low ^ (3 : ℝ)
      = (c_low * ‖x‖ ^ (-1 : ℝ)) ^ (3 : ℝ) := by
        rw [Real.mul_rpow hc_low.le (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul hx0.le, mul_comm]
        norm_num
    _ ≤ ‖rieszPotentialIntegral 3 (1 : ℂ) f x‖ ^ (3 : ℝ) :=
        Real.rpow_le_rpow (mul_nonneg hc_low.le (Real.rpow_nonneg (norm_nonneg _) _))
          (hlow x hx) (by norm_num)

end RieszKernelAndLp

end Papers.arxiv_2311_05095

end

