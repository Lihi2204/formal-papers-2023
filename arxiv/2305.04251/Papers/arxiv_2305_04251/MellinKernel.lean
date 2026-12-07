module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianni Pagnini and Claudio Runfola,
   "Mellin definition of the fractional Laplacian", arXiv:2305.04251v2 (main.tex, 2023-05-07),
   https://arxiv.org/abs/2305.04251v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import PaperLib.Analysis.Complex.HilbertTransform.Basic
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# Mellin Inversion Kernel `\mathcal{E}(\xi)` (`\eqref{eq:E}`) and Mellin Identity (`\eqref{eq:ME}`)

This module defines the multiplicative-convolution kernel operator `\mathcal{K}_\alpha` associated
with `\mathcal{E}(\xi) = \frac{2}{\pi}\frac{\sin(\pi\alpha/2)}{1 - \xi^2} -
\cos(\frac{\pi\alpha}{2}) \xi \delta(\xi - 1)` (`\eqref{eq:E}`) and proves its Mellin transform
law `\mathcal{M}(\mathcal{K}_\alpha g)(s) = -\frac{\sin[\pi(s - \alpha)/2]}{\sin(\pi s / 2)}
\mathcal{M} g(s)` (`\eqref{eq:ME}`, `0 < \mathrm{Re}(s) < 1`) via the cotangent integral
`\int_0^1 \frac{x^{w - 1} - x^{-w}}{1 - x} \, dx = \pi \cot(\pi w)` from Gianni Pagnini and
Claudio Runfola, *Mellin definition of the fractional Laplacian* (`arXiv:2305.04251`,
`main.tex`, Sections 2, 3.2, and Appendix).

## Main declarations

- `Papers.«arxiv-2305.04251».mellinKernelOp` and `Papers.«arxiv-2305.04251».mellinKernelOp_def`:
  kernel operator `\mathcal{K}_\alpha` (`\eqref{eq:E}`) expressed via `Complex.hilbertTransformPV`.
- `Papers.«arxiv-2305.04251».mellinKernelOp_one` and `Papers.«arxiv-2305.04251».mellinKernelOp_two`:
  specializations at `\alpha = 1` and `\alpha = 2`.
- `Papers.«arxiv-2305.04251».mellin_kernel_trig_identity`: trigonometric decomposition
  `-\frac{\sin[\pi(s - \alpha)/2]}{\sin(\pi s / 2)} =
    \sin(\frac{\pi\alpha}{2})\cot(\frac{\pi s}{2}) - \cos(\frac{\pi\alpha}{2})`.
- `Papers.«arxiv-2305.04251».integral_rpow_sub_rpow_div_one_sub_Ioo`: folded cotangent integral
  `\int_0^1 \frac{x^{w - 1} - x^{-w}}{1 - x}\,dx = \pi \cot(\pi w)` for `0 < \mathrm{Re}(w) < 1`.
- `Papers.«arxiv-2305.04251».mellin_mellinKernelOp`: Mellin-convolution identity (`\eqref{eq:ME}`)
  `\mathcal{M}(\mathcal{K}_\alpha g)(s) = -\frac{\sin[\pi(s - \alpha)/2]}{\sin(\pi s / 2)}
  \mathcal{M} g(s)` on `0 < \mathrm{Re}(s) < 1`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2305_04251

/-! ### Mellin kernel operator (`\eqref{eq:E}`) and trigonometric decomposition -/

section KernelOperator

/-- Action of the Mellin inversion kernel
`\mathcal{E}(\xi) = \frac{2}{\pi}\frac{\sin(\pi\alpha/2)}{1 - \xi^2}
  - \cos(\frac{\pi\alpha}{2}) \xi \delta(\xi - 1)` (`\eqref{eq:E}`) on a function `g : ℝ → ℂ`
on `(0, ∞)` via multiplicative convolution, written in terms of the canonical Cauchy
principal-value Hilbert transform `Complex.hilbertTransformPV`:
`(\mathcal{K}_\alpha g)(r) =
  -\sin(\pi\alpha/2)\,\mathcal{H}(y \mapsto \mathrm{sgn}(y) g(|y|))(r)
  - \cos(\pi\alpha/2)\,g(r)`. -/
@[expose]
noncomputable def mellinKernelOp (α : ℝ) (g : ℝ → ℂ) (r : ℝ) : ℂ :=
  -((Real.sin (Real.pi * α / 2) : ℝ) : ℂ) *
      Complex.hilbertTransformPV (fun y : ℝ ↦ (Real.sign y : ℂ) * g |y|) r -
    ((Real.cos (Real.pi * α / 2) : ℝ) : ℂ) * g r

/-- Definitional formula for `mellinKernelOp`. -/
theorem mellinKernelOp_def (α : ℝ) (g : ℝ → ℂ) (r : ℝ) :
    mellinKernelOp α g r =
      -((Real.sin (Real.pi * α / 2) : ℝ) : ℂ) *
          Complex.hilbertTransformPV (fun y : ℝ ↦ (Real.sign y : ℂ) * g |y|) r -
        ((Real.cos (Real.pi * α / 2) : ℝ) : ℂ) * g r := rfl

/-- Trigonometric identity (`\eqref{eq:ME}` and Appendix):
`-\frac{\sin[\pi(s - \alpha)/2]}{\sin(\pi s / 2)} =
  \sin(\frac{\pi\alpha}{2})\frac{\cos(\pi s / 2)}{\sin(\pi s / 2)}
  - \cos(\frac{\pi\alpha}{2})`. -/
theorem mellin_kernel_trig_identity (α : ℝ) {s : ℂ}
    (hsin_s : Complex.sin ((Real.pi : ℂ) / 2 * s) ≠ 0) :
    -(Complex.sin ((Real.pi : ℂ) / 2 * (s - (α : ℂ))) /
        Complex.sin ((Real.pi : ℂ) / 2 * s)) =
      ((Real.sin (Real.pi * α / 2) : ℝ) : ℂ) *
        (Complex.cos ((Real.pi : ℂ) / 2 * s) / Complex.sin ((Real.pi : ℂ) / 2 * s)) -
      ((Real.cos (Real.pi * α / 2) : ℝ) : ℂ) := by
  have harg : (Real.pi : ℂ) / 2 * (s - (α : ℂ)) =
      (Real.pi : ℂ) / 2 * s - ((Real.pi * α / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [harg, Complex.sin_sub, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    sub_div, mul_comm (Complex.sin _), mul_div_assoc, div_self hsin_s, mul_one]
  ring

/-- At `α = 1`, `mellinKernelOp 1 g r` reduces to the negative principal-value Hilbert transform
of the odd extension `y ↦ \mathrm{sgn}(y) g(|y|)`. -/
theorem mellinKernelOp_one (g : ℝ → ℂ) (r : ℝ) :
    mellinKernelOp 1 g r =
      -Complex.hilbertTransformPV (fun y : ℝ ↦ (Real.sign y : ℂ) * g |y|) r := by
  rw [mellinKernelOp_def, mul_one, Real.sin_pi_div_two, Real.cos_pi_div_two]
  simp

/-- At `α = 2`, `mellinKernelOp 2 g r` reduces to `g r` (`\eqref{eq:DRDC2}`). -/
theorem mellinKernelOp_two (g : ℝ → ℂ) (r : ℝ) :
    mellinKernelOp 2 g r = g r := by
  rw [mellinKernelOp_def, show Real.pi * 2 / 2 = Real.pi by ring, Real.sin_pi, Real.cos_pi]
  simp

end KernelOperator

/-! ### Cotangent integral (`\cite[formula (2.24)]{marichev-1983}`) and `\eqref{eq:ME}` -/

section CotangentAndMellinKernel

private lemma integral_cpow_sub_one_Ioo {z : ℂ} (hz : 0 < z.re) :
    (∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (z - 1)) = 1 / z := by
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hF_deriv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ z / z) ((x : ℂ) ^ (z - 1)) x := fun x hx ↦ by
    have hd := ((Complex.hasStrictDerivAt_cpow_const (x := (x : ℂ)) (c := z)
      (Or.inl (by simpa using hx.1))).hasDerivAt.comp_ofReal).div_const z
    convert hd using 1
    field_simp [hz_ne]
  have hF_bot : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ z / z) (𝓝[>] 0) (𝓝 0) := by
    have hnorm : Tendsto (fun t : ℝ ↦ ‖(t : ℂ) ^ z / z‖) (𝓝[>] 0) (𝓝 0) := by
      have hrew : (fun t : ℝ ↦ ‖(t : ℂ) ^ z / z‖) =ᶠ[𝓝[>] 0]
          fun t : ℝ ↦ t ^ z.re * ‖z‖⁻¹ := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos ht, div_eq_mul_inv]
      rw [tendsto_congr' hrew]
      have hcont : ContinuousAt (fun t : ℝ ↦ t ^ z.re * ‖z‖⁻¹) 0 :=
        ((Real.continuous_rpow_const hz.le).continuousAt.mul_const _)
      have h0 : (0 : ℝ) ^ z.re * ‖z‖⁻¹ = 0 := by rw [Real.zero_rpow hz.ne', zero_mul]
      have hlim : Tendsto (fun t : ℝ ↦ t ^ z.re * ‖z‖⁻¹) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ z.re * ‖z‖⁻¹)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      rwa [h0] at hlim
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hF_top : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ z / z) (𝓝[<] 1) (𝓝 (1 / z)) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ (t : ℂ) ^ z / z) 1 :=
      ((Complex.continuousAt_ofReal_cpow_const 1 z (Or.inl hz)).div_const z)
    have hval : ((1 : ℝ) : ℂ) ^ z / z = 1 / z := by simp
    have hlim : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ z / z) (𝓝[<] 1) (𝓝 (((1 : ℝ) : ℂ) ^ z / z)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    rwa [hval] at hlim
  have hint_dom : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (z - 1)) (Ioo 0 1) := by
    have hreal : IntegrableOn (fun x : ℝ ↦ x ^ (z.re - 1)) (Ioo 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    refine hreal.mono' ?_ ?_
    · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo)
      exact Complex.continuous_ofReal.continuousOn.cpow_const fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦
        Or.inl (by simpa using hx.1)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x (hx : x ∈ Ioo (0 : ℝ) 1)
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.sub_re, Complex.one_re]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hF_deriv
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint_dom) hF_bot hF_top
  simpa using hsub

/-- **Folded cotangent integral (`\cite[formula (2.24)]{marichev-1983}`)**: for `0 < w.re < 1`,
`\int_0^1 \frac{x^{w - 1} - x^{-w}}{1 - x} \, dx = \pi \cot(\pi w)`. -/
theorem integral_rpow_sub_rpow_div_one_sub_Ioo {w : ℂ} (hw0 : 0 < w.re) (hw1 : w.re < 1) :
    (∫ x in Ioo (0 : ℝ) 1,
      ((x : ℂ) ^ (w - 1) - (x : ℂ) ^ (-w)) / (1 - (x : ℂ))) =
      (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * w) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 1)
  let term : ℕ → ℝ → ℂ := fun n x ↦ (x : ℂ) ^ (w + (n : ℂ) - 1) - (x : ℂ) ^ ((n : ℂ) - w)
  have hterm_int1 : ∀ n : ℕ, IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (w + (n : ℂ) - 1)) (Ioo 0 1) :=
    fun n ↦ by
      have hreal : IntegrableOn (fun x : ℝ ↦ x ^ ((w + (n : ℂ)).re - 1)) (Ioo 0 1) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
        exact intervalIntegral.intervalIntegrable_rpow' (by simp; linarith)
      refine hreal.mono' ?_ ?_
      · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo)
        exact Complex.continuous_ofReal.continuousOn.cpow_const fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦
          Or.inl (by simpa using hx.1)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x (hx : x ∈ Ioo (0 : ℝ) 1)
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.sub_re, Complex.one_re]
  have hterm_int2 : ∀ n : ℕ, IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ ((n : ℂ) - w)) (Ioo 0 1) :=
    fun n ↦ by
      have hrew : (fun x : ℝ ↦ (x : ℂ) ^ ((n : ℂ) - w)) =
          fun x : ℝ ↦ (x : ℂ) ^ ((1 - w + (n : ℂ)) - 1) := by
        ext x; congr 1; ring
      rw [hrew]
      have hreal : IntegrableOn (fun x : ℝ ↦ x ^ ((1 - w + (n : ℂ)).re - 1)) (Ioo 0 1) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
        exact intervalIntegral.intervalIntegrable_rpow' (by simp; linarith)
      refine hreal.mono' ?_ ?_
      · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo)
        exact Complex.continuous_ofReal.continuousOn.cpow_const fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦
          Or.inl (by simpa using hx.1)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x (hx : x ∈ Ioo (0 : ℝ) 1)
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.sub_re, Complex.one_re]
  have hterm_int : ∀ n : ℕ, Integrable (term n) μ := fun n ↦ (hterm_int1 n).sub (hterm_int2 n)
  have hterm_val : ∀ n : ℕ, (∫ x, term n x ∂μ) = 1 / (w + n) - 1 / (1 - w + n) := fun n ↦ by
    have h1 := integral_cpow_sub_one_Ioo (z := w + (n : ℂ)) (by simp; linarith)
    have h2 := integral_cpow_sub_one_Ioo (z := 1 - w + (n : ℂ)) (by simp; linarith)
    have h2' : (∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ ((n : ℂ) - w)) = 1 / (1 - w + n) := by
      convert h2 using 2 with x
      ring_nf
    rw [integral_sub (hterm_int1 n) (hterm_int2 n)]
    exact congrArg₂ (· - ·) h1 h2'
  have hsum_pw : ∀ᵐ x ∂μ,
      HasSum (fun n : ℕ ↦ term n x) (((x : ℂ) ^ (w - 1) - (x : ℂ) ^ (-w)) / (1 - (x : ℂ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x (hx : x ∈ Ioo (0 : ℝ) 1)
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
    have hnorm_lt : ‖(x : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hx.1.le]; exact hx.2
    have hgeom := (hasSum_geometric_of_norm_lt_one hnorm_lt).mul_left
      ((x : ℂ) ^ (w - 1) - (x : ℂ) ^ (-w))
    rw [div_eq_mul_inv]
    refine hgeom.congr_fun fun n ↦ ?_
    dsimp only [term]
    have hp1 : (x : ℂ) ^ (w + (n : ℂ) - 1) = (x : ℂ) ^ (w - 1) * (x : ℂ) ^ n := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hx_ne]
      congr 1; ring
    have hp2 : (x : ℂ) ^ ((n : ℂ) - w) = (x : ℂ) ^ (-w) * (x : ℂ) ^ n := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hx_ne]
      congr 1; ring
    rw [hp1, hp2]
    ring
  have hsum_norm : ∀ᵐ x ∂μ, Summable fun n : ℕ ↦ ‖term n x‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x (hx : x ∈ Ioo (0 : ℝ) 1)
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
    have hrew : (fun n : ℕ ↦ ‖term n x‖) =
        fun n : ℕ ↦ ‖(x : ℂ) ^ (w - 1) - (x : ℂ) ^ (-w)‖ * x ^ n := by
      ext n
      dsimp only [term]
      have hp1 : (x : ℂ) ^ (w + (n : ℂ) - 1) = (x : ℂ) ^ (w - 1) * (x : ℂ) ^ n := by
        rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hx_ne]; congr 1; ring
      have hp2 : (x : ℂ) ^ ((n : ℂ) - w) = (x : ℂ) ^ (-w) * (x : ℂ) ^ n := by
        rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hx_ne]; congr 1; ring
      rw [hp1, hp2, ← sub_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hx.1.le]
    rw [hrew]
    exact (summable_geometric_of_lt_one hx.1.le hx.2).mul_left _
  have htsum_norm_int : Integrable (fun x : ℝ ↦ ∑' n : ℕ, ‖term n x‖) μ := by
    have hae : (fun x : ℝ ↦ ∑' n : ℕ, ‖term n x‖) =ᶠ[ae μ]
        fun x : ℝ ↦ ‖(x : ℂ) ^ (w - 1) - (x : ℂ) ^ (-w)‖ / (1 - x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x (hx : x ∈ Ioo (0 : ℝ) 1)
      have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
      have hrew : (fun n : ℕ ↦ ‖term n x‖) =
          fun n : ℕ ↦ ‖(x : ℂ) ^ (w - 1) - (x : ℂ) ^ (-w)‖ * x ^ n := by
        ext n
        dsimp only [term]
        have hp1 : (x : ℂ) ^ (w + (n : ℂ) - 1) = (x : ℂ) ^ (w - 1) * (x : ℂ) ^ n := by
          rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hx_ne]; congr 1; ring
        have hp2 : (x : ℂ) ^ ((n : ℂ) - w) = (x : ℂ) ^ (-w) * (x : ℂ) ^ n := by
          rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hx_ne]; congr 1; ring
        rw [hp1, hp2, ← sub_mul, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hx.1.le]
      rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one hx.1.le hx.2, div_eq_mul_inv]
    rw [integrable_congr hae]
    have hsplit : Ioo (0 : ℝ) 1 = Ioc 0 (1 / 2) ∪ Ioo (1 / 2) 1 := by
      ext x; simp only [mem_Ioo, mem_union, mem_Ioc]; constructor
      · rintro ⟨h0, h1⟩; rcases le_or_gt x (1 / 2) with hx | hx
        · exact Or.inl ⟨h0, hx⟩
        · exact Or.inr ⟨hx, h1⟩
      · rintro (⟨h0, hx⟩ | ⟨hx, h1⟩)
        · exact ⟨h0, by linarith⟩
        · exact ⟨by linarith, h1⟩
    change IntegrableOn (fun x : ℝ ↦ ‖(x : ℂ) ^ (w - 1) - (x : ℂ) ^ (-w)‖ / (1 - x)) (Ioo 0 1)
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · have hdom : IntegrableOn (fun x : ℝ ↦ 2 * (x ^ (w.re - 1) + x ^ (-w.re)))
          (Ioc 0 (1 / 2)) := by
        have h1 : IntegrableOn (fun x : ℝ ↦ x ^ (w.re - 1)) (Ioc 0 (1 / 2)) := by
          rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
          exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
        have h2 : IntegrableOn (fun x : ℝ ↦ x ^ (-w.re)) (Ioc 0 (1 / 2)) := by
          rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
          exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
        exact (h1.add h2).const_mul 2
      refine hdom.mono' ?_ ?_
      · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc)
        have hcont : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ (w - 1) - (x : ℂ) ^ (-w))
            (Ioc 0 (1 / 2)) :=
          (Complex.continuous_ofReal.continuousOn.cpow_const fun x (hx : x ∈ Ioc (0 : ℝ) (1 / 2)) ↦
            Or.inl (by simpa using hx.1)).sub
            (Complex.continuous_ofReal.continuousOn.cpow_const
              fun x (hx : x ∈ Ioc (0 : ℝ) (1 / 2)) ↦ Or.inl (by simpa using hx.1))
        exact hcont.norm.div (continuousOn_const.sub continuousOn_id)
          fun x (hx : x ∈ Ioc (0 : ℝ) (1 / 2)) ↦ by linarith [hx.2]
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x (hx : x ∈ Ioc (0 : ℝ) (1 / 2))
        have hnn : 0 ≤ ‖(x : ℂ) ^ (w - 1) - (x : ℂ) ^ (-w)‖ / (1 - x) :=
          div_nonneg (norm_nonneg _) (by linarith [hx.2])
        rw [Real.norm_of_nonneg hnn, div_le_iff₀ (by linarith [hx.2])]
        have htri : ‖(x : ℂ) ^ (w - 1) - (x : ℂ) ^ (-w)‖ ≤ x ^ (w.re - 1) + x ^ (-w.re) := by
          calc ‖(x : ℂ) ^ (w - 1) - (x : ℂ) ^ (-w)‖
              ≤ ‖(x : ℂ) ^ (w - 1)‖ + ‖(x : ℂ) ^ (-w)‖ := norm_sub_le _ _
            _ = x ^ (w.re - 1) + x ^ (-w.re) := by
                rw [Complex.norm_cpow_eq_rpow_re_of_pos hx.1,
                  Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.sub_re, Complex.one_re,
                  Complex.neg_re]
        have hnonneg_sum : 0 ≤ x ^ (w.re - 1) + x ^ (-w.re) :=
          add_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg hx.1.le _)
        calc ‖(x : ℂ) ^ (w - 1) - (x : ℂ) ^ (-w)‖
            ≤ x ^ (w.re - 1) + x ^ (-w.re) := htri
          _ = 2 * (x ^ (w.re - 1) + x ^ (-w.re)) * (1 / 2) := by ring
          _ ≤ 2 * (x ^ (w.re - 1) + x ^ (-w.re)) * (1 - x) := by
              gcongr; linarith [hx.2]
    · let g_hol : ℝ → ℂ := fun x ↦ (x : ℂ) ^ (w - 1) - (x : ℂ) ^ (-w)
      let g_hol' : ℝ → ℂ := fun x ↦
        (w - 1) * (x : ℂ) ^ (w - 2) - (-w) * (x : ℂ) ^ (-w - 1)
      have hg_cont : ContinuousOn g_hol' (Icc (1 / 2 : ℝ) 1) := by
        refine (continuousOn_const.mul
          (Complex.continuous_ofReal.continuousOn.cpow_const fun x (hx : x ∈ Icc (1 / 2 : ℝ) 1) ↦
            Or.inl (by have := hx.1; simp; linarith))).sub
          (continuousOn_const.mul
            (Complex.continuous_ofReal.continuousOn.cpow_const fun x (hx : x ∈ Icc (1 / 2 : ℝ) 1) ↦
              Or.inl (by have := hx.1; simp; linarith)))
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 (right_mem_Icc.mpr (by norm_num)))
      have hg_deriv : ∀ x ∈ Icc (1 / 2 : ℝ) 1,
          HasDerivWithinAt g_hol (g_hol' x) (Icc (1 / 2) 1) x := by
        intro x (hx : x ∈ Icc (1 / 2 : ℝ) 1)
        have hx_pos : 0 < x := by linarith [hx.1]
        have hd1 := ((Complex.hasStrictDerivAt_cpow_const (x := (x : ℂ)) (c := w - 1)
          (Or.inl (by simpa using hx_pos))).hasDerivAt.comp_ofReal).hasDerivWithinAt
          (s := Icc (1 / 2) 1)
        have hd2 := ((Complex.hasStrictDerivAt_cpow_const (x := (x : ℂ)) (c := -w)
          (Or.inl (by simpa using hx_pos))).hasDerivAt.comp_ofReal).hasDerivWithinAt
          (s := Icc (1 / 2) 1)
        convert hd1.sub hd2 using 1
        dsimp only [g_hol']
        congr 2; ring_nf
      refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := M)).mono' ?_ ?_
      · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo)
        have hcont : ContinuousOn g_hol (Ioo (1 / 2) 1) :=
          (Complex.continuous_ofReal.continuousOn.cpow_const fun x (hx : x ∈ Ioo (1 / 2 : ℝ) 1) ↦
            Or.inl (by have := hx.1; simp; linarith)).sub
            (Complex.continuous_ofReal.continuousOn.cpow_const fun x (hx : x ∈ Ioo (1 / 2 : ℝ) 1) ↦
              Or.inl (by have := hx.1; simp; linarith))
        exact hcont.norm.div (continuousOn_const.sub continuousOn_id)
          fun x (hx : x ∈ Ioo (1 / 2 : ℝ) 1) ↦ by linarith [hx.2]
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x (hx : x ∈ Ioo (1 / 2 : ℝ) 1)
        have hnn : 0 ≤ ‖g_hol x‖ / (1 - x) := div_nonneg (norm_nonneg _) (by linarith [hx.2])
        rw [Real.norm_of_nonneg hnn, div_le_iff₀ (by linarith [hx.2])]
        have hmvt := (convex_Icc (1 / 2 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
          hg_deriv hM ⟨hx.1.le, hx.2.le⟩ (right_mem_Icc.mpr (by norm_num))
        have hg1 : g_hol 1 = 0 := by simp [g_hol]
        rw [hg1, zero_sub, norm_neg, Real.norm_of_nonneg (by linarith [hx.2] : 0 ≤ 1 - x)] at hmvt
        exact hmvt
  have hhasSum := MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun n x ↦ ‖term n x‖)
    (fun n ↦ (hterm_int n).aestronglyMeasurable)
    (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
    hsum_norm htsum_norm_int hsum_pw
  have htsum_eq := hhasSum.tsum_eq
  simp_rw [hterm_val] at htsum_eq
  rw [← htsum_eq]
  have hw_ne_nat : ∀ m : ℕ, w ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm; simp at hre
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
  have h1w_ne_nat : ∀ m : ℕ, 1 - w ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm; simp at hre
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
  have hw_ne_int : ∀ n : ℤ, w ≠ (n : ℂ) := fun n hn ↦ by
    have hre := congrArg Complex.re hn; simp at hre
    rcases le_or_gt n 0 with hn0 | hn0
    · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn0
      linarith
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
      linarith
  have hd1 := Complex.digamma_eq_gaussSeries hw_ne_nat
  have hd2 := Complex.digamma_eq_gaussSeries h1w_ne_nat
  have hrefl := Complex.digamma_one_sub hw_ne_int
  have hsum1 := Complex.summable_gaussSeries (1 - w)
  have hsum2 := Complex.summable_gaussSeries w
  have hdiff_sum : (∑' n : ℕ, (1 / (w + n) - 1 / (1 - w + n))) =
      (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (1 - w + n))) -
        (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (w + n))) := by
    rw [← Summable.tsum_sub hsum1 hsum2]
    congr 1 with n; ring
  rw [hdiff_sum]
  calc (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (1 - w + n))) -
        (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (w + n)))
      = (-Real.eulerMascheroniConstant + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (1 - w + n))) -
          (-Real.eulerMascheroniConstant + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (w + n))) := by ring
    _ = (1 - w).digamma - w.digamma := by rw [← hd2, ← hd1]
    _ = (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * w) := by rw [hrefl]; ring

/-- Key Beta/digamma-reflection contour integral identity on `(0, 1)` used in the Mellin
convolution proof of `\eqref{eq:ME}`. -/
theorem integral_Ioo_one_sub_cpow_sub_one_add_cpow_div_id {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    (∫ x in Ioo (0 : ℝ) 1,
      (((1 - x : ℝ) : ℂ) ^ (-s) - ((1 + x : ℝ) : ℂ) ^ (-s)) / (x : ℂ)) -
    (∫ x in Ioo (0 : ℝ) 1,
      (x : ℂ) ^ (s - 1) * (((1 - x : ℝ) : ℂ) ^ (-s) + ((1 + x : ℝ) : ℂ) ^ (-s))) =
    -(Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) / 2 * s) := by
  have hbeta : (∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (s - 1) * ((1 - x : ℝ) : ℂ) ^ (-s)) =
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s) := by
    have hb := Complex.betaIntegral_eq_Gamma_mul_div s (1 - s) hs0 (by simp; linarith)
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo] at hb
    have heq_f : (∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (s - 1) * ((1 - x : ℝ) : ℂ) ^ (-s)) =
        ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (1 - s - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      rw [Complex.ofReal_sub, Complex.ofReal_one]
      congr 2; ring
    rw [heq_f, hb, add_sub_cancel, Complex.Gamma_one, div_one,
      Complex.Gamma_mul_Gamma_one_sub s]
  have hint_1m : IntegrableOn (fun x : ℝ ↦ (((1 - x : ℝ) : ℂ) ^ (-s) - 1) / (x : ℂ))
      (Ioo 0 1) := by
    have h1 := integral_rpow_sub_rpow_div_one_sub_Ioo (w := 1 - s)
      (by simp; linarith) (by simp; linarith)
    have hdom : IntegrableOn (fun y : ℝ ↦ ‖(y : ℂ) ^ (-s) - 1‖ / (1 - y)) (Ioo 0 1) := by
      rw [← Ioc_union_Ioo_eq_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      refine IntegrableOn.union ?_ ?_
      · have h2 : IntegrableOn (fun y : ℝ ↦ 2 * (y ^ (-s.re) + 1)) (Ioc 0 (1 / 2)) := by
          have hr : IntegrableOn (fun y : ℝ ↦ y ^ (-s.re)) (Ioc 0 (1 / 2)) := by
            rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
            exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
          exact (hr.add (integrableOn_const (hs := measure_Ioc_lt_top.ne))).const_mul 2
        refine h2.mono' ?_ ?_
        · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc)
          have hc : ContinuousOn (fun y : ℝ ↦ (y : ℂ) ^ (-s) - 1) (Ioc 0 (1 / 2)) :=
            (Complex.continuous_ofReal.continuousOn.cpow_const
              fun y (hy : y ∈ Ioc (0 : ℝ) (1 / 2)) ↦ Or.inl (by simpa using hy.1)).sub
              continuousOn_const
          exact hc.norm.div (continuousOn_const.sub continuousOn_id)
            fun y (hy : y ∈ Ioc (0 : ℝ) (1 / 2)) ↦ by linarith [hy.2]
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y (hy : y ∈ Ioc (0 : ℝ) (1 / 2))
          have hnn : 0 ≤ ‖(y : ℂ) ^ (-s) - 1‖ / (1 - y) :=
            div_nonneg (norm_nonneg _) (by linarith [hy.2])
          rw [Real.norm_of_nonneg hnn, div_le_iff₀ (by linarith [hy.2])]
          have htri : ‖(y : ℂ) ^ (-s) - 1‖ ≤ y ^ (-s.re) + 1 := by
            calc ‖(y : ℂ) ^ (-s) - 1‖ ≤ ‖(y : ℂ) ^ (-s)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
              _ = y ^ (-s.re) + 1 := by
                  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy.1, Complex.neg_re, norm_one]
          have hnn2 : 0 ≤ y ^ (-s.re) + 1 := add_nonneg (Real.rpow_nonneg hy.1.le _) zero_le_one
          calc ‖(y : ℂ) ^ (-s) - 1‖ ≤ y ^ (-s.re) + 1 := htri
            _ = 2 * (y ^ (-s.re) + 1) * (1 / 2) := by ring
            _ ≤ 2 * (y ^ (-s.re) + 1) * (1 - y) := by gcongr; linarith [hy.2]
      · let gh : ℝ → ℂ := fun y ↦ (y : ℂ) ^ (-s) - 1
        let gh' : ℝ → ℂ := fun y ↦ (-s) * (y : ℂ) ^ (-s - 1)
        have hgc : ContinuousOn gh' (Icc (1 / 2 : ℝ) 1) :=
          continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.cpow_const
            fun y (hy : y ∈ Icc (1 / 2 : ℝ) 1) ↦ Or.inl (by have := hy.1; simp; linarith))
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
        have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 (right_mem_Icc.mpr (by norm_num)))
        have hgd : ∀ y ∈ Icc (1 / 2 : ℝ) 1, HasDerivWithinAt gh (gh' y) (Icc (1 / 2) 1) y := by
          intro y (hy : y ∈ Icc (1 / 2 : ℝ) 1)
          have hy0 : 0 < y := by linarith [hy.1]
          have hd :=
            (((Complex.hasStrictDerivAt_cpow_const (x := (y : ℂ)) (c := -s)
              (Or.inl (by simpa using hy0))).hasDerivAt.comp_ofReal).sub_const
              (1 : ℂ)).hasDerivWithinAt (s := Icc (1 / 2) 1)
          convert hd using 1
        refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := M)).mono' ?_ ?_
        · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo)
          have hc : ContinuousOn gh (Ioo (1 / 2) 1) :=
            (Complex.continuous_ofReal.continuousOn.cpow_const
              fun y (hy : y ∈ Ioo (1 / 2 : ℝ) 1) ↦
                Or.inl (by have := hy.1; simp; linarith)).sub continuousOn_const
          exact hc.norm.div (continuousOn_const.sub continuousOn_id)
            fun y (hy : y ∈ Ioo (1 / 2 : ℝ) 1) ↦ by linarith [hy.2]
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y (hy : y ∈ Ioo (1 / 2 : ℝ) 1)
          have hnn : 0 ≤ ‖gh y‖ / (1 - y) := div_nonneg (norm_nonneg _) (by linarith [hy.2])
          rw [Real.norm_of_nonneg hnn, div_le_iff₀ (by linarith [hy.2])]
          have hmvt := (convex_Icc (1 / 2 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
            hgd hM ⟨hy.1.le, hy.2.le⟩ (right_mem_Icc.mpr (by norm_num))
          have hg1 : gh 1 = 0 := by simp [gh]
          rw [hg1, zero_sub, norm_neg,
            Real.norm_of_nonneg (by linarith [hy.2] : 0 ≤ 1 - y)] at hmvt
          exact hmvt
    have hdom_x : IntegrableOn (fun x : ℝ ↦ ‖((1 - x : ℝ) : ℂ) ^ (-s) - 1‖ / x) (Ioo 0 1) := by
      have hmp := (Measure.measurePreserving_sub_left volume (1 : ℝ)).integrableOn_comp_preimage
        (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding
        (s := Ioo 0 1) (f := fun y : ℝ ↦ ‖(y : ℂ) ^ (-s) - 1‖ / (1 - y))
      have hpre : (fun t : ℝ ↦ 1 - t) ⁻¹' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
        ext x; simp only [mem_preimage, mem_Ioo]
        constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
      rw [hpre] at hmp
      exact (hmp.mpr hdom).congr_fun (fun x _ ↦ by simp) measurableSet_Ioo
    refine hdom_x.mono' ?_ ?_
    · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo)
      have hc : ContinuousOn (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) ^ (-s) - 1) (Ioo 0 1) :=
        ((Complex.continuous_ofReal.comp
          (continuous_const.sub continuous_id)).continuousOn.cpow_const
          (fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ Or.inl (by simp; linarith [hx.2]))).sub
          continuousOn_const
      exact hc.div Complex.continuous_ofReal.continuousOn fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦
        Complex.ofReal_ne_zero.mpr hx.1.ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x (hx : x ∈ Ioo (0 : ℝ) 1)
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
  have hint_1p : IntegrableOn (fun x : ℝ ↦ (1 - ((1 + x : ℝ) : ℂ) ^ (-s)) / (x : ℂ))
      (Ioo 0 1) := by
    let gh : ℝ → ℂ := fun x ↦ 1 - ((1 + x : ℝ) : ℂ) ^ (-s)
    let gh' : ℝ → ℂ := fun x ↦ -((-s) * ((1 + x : ℝ) : ℂ) ^ (-s - 1))
    have hgc : ContinuousOn gh' (Icc (0 : ℝ) 1) :=
      (continuousOn_const.mul
        ((Complex.continuous_ofReal.comp
          (continuous_const.add continuous_id)).continuousOn.cpow_const
          fun x (hx : x ∈ Icc (0 : ℝ) 1) ↦ Or.inl (by simp; linarith [hx.1]))).neg
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (left_mem_Icc.mpr zero_le_one))
    have hgd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt gh (gh' x) (Icc 0 1) x := by
      intro x (hx : x ∈ Icc (0 : ℝ) 1)
      have hx0 : 0 < 1 + x := by linarith [hx.1]
      have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
        simpa using (hasDerivAt_id x).const_add (1 : ℝ)
      have hd := (((Complex.hasStrictDerivAt_cpow_const (x := ((1 + x : ℝ) : ℂ)) (c := -s)
        (Or.inl (by simpa using hx0))).hasDerivAt.comp_ofReal.scomp x hadd).const_sub
        (1 : ℂ)).hasDerivWithinAt (s := Icc 0 1)
      convert hd using 1
      · ext t; simp [gh]
      · dsimp only [gh']; rw [one_smul]
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := M)).mono' ?_ ?_
    · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo)
      have hc : ContinuousOn gh (Ioo 0 1) :=
        continuousOn_const.sub
          ((Complex.continuous_ofReal.comp
            (continuous_const.add continuous_id)).continuousOn.cpow_const
            fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ Or.inl (by simp; linarith [hx.1]))
      exact hc.div Complex.continuous_ofReal.continuousOn fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦
        Complex.ofReal_ne_zero.mpr hx.1.ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x (hx : x ∈ Ioo (0 : ℝ) 1)
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx.1.le, div_le_iff₀ hx.1]
      have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        hgd hM ⟨hx.1.le, hx.2.le⟩ (left_mem_Icc.mpr zero_le_one)
      have hg0 : gh 0 = 0 := by simp [gh]
      rw [hg0, zero_sub, norm_neg,
        Real.norm_of_nonpos (by linarith [hx.1] : 0 - x ≤ 0)] at hmvt
      linarith
  have hev_split : (∫ x in Ioo (0 : ℝ) 1,
      (((1 - x : ℝ) : ℂ) ^ (-s) - ((1 + x : ℝ) : ℂ) ^ (-s)) / (x : ℂ)) =
      (∫ x in Ioo (0 : ℝ) 1, (((1 - x : ℝ) : ℂ) ^ (-s) - 1) / (x : ℂ)) +
        (∫ x in Ioo (0 : ℝ) 1, (1 - ((1 + x : ℝ) : ℂ) ^ (-s)) / (x : ℂ)) := by
    rw [← integral_add hint_1m hint_1p]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    ring
  have hsub_1m : (∫ x in Ioo (0 : ℝ) 1, (((1 - x : ℝ) : ℂ) ^ (-s) - 1) / (x : ℂ)) =
      ∫ y in Ioo (0 : ℝ) 1, ((y : ℂ) ^ (-s) - 1) / (1 - (y : ℂ)) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun y : ℝ ↦ ((y : ℂ) ^ (-s) - 1) / (1 - (y : ℂ))) (1 : ℝ) (a := 0) (b := 1)
    simp only [sub_self, sub_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    congr 2; ring
  have hint_prod_1m : IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * ((1 - x : ℝ) : ℂ) ^ (-s)) (Ioo 0 1) := by
    have hb := Complex.betaIntegral_convergent hs0 (by simp; linarith : 0 < (1 - s).re)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hb
    refine hb.congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    ring_nf
  have hint_prod_1p : IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * ((1 + x : ℝ) : ℂ) ^ (-s)) (Ioo 0 1) := by
    have hdom : IntegrableOn (fun x : ℝ ↦ x ^ (s.re - 1)) (Ioo 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    refine hdom.mono' ?_ ?_
    · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo)
      refine (Complex.continuous_ofReal.continuousOn.cpow_const
        fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ Or.inl (by simpa using hx.1)).mul
        ((Complex.continuous_ofReal.comp
          (continuous_const.add continuous_id)).continuousOn.cpow_const
          fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ Or.inl (by simp; linarith [hx.1]))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x (hx : x ∈ Ioo (0 : ℝ) 1)
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1,
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hx.1] : 0 < 1 + x),
        Complex.sub_re, Complex.one_re, Complex.neg_re]
      have hle : (1 + x) ^ (-s.re) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hx.1]) (by linarith)
      exact mul_le_of_le_one_right (Real.rpow_nonneg hx.1.le _) hle
  have hprod_split : (∫ x in Ioo (0 : ℝ) 1,
      (x : ℂ) ^ (s - 1) * (((1 - x : ℝ) : ℂ) ^ (-s) + ((1 + x : ℝ) : ℂ) ^ (-s))) =
      (∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (s - 1) * ((1 - x : ℝ) : ℂ) ^ (-s)) +
        (∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (s - 1) * ((1 + x : ℝ) : ℂ) ^ (-s)) := by
    rw [← integral_add hint_prod_1m hint_prod_1p]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    ring
  have hsub_prod_1p : (∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (s - 1) * ((1 + x : ℝ) : ℂ) ^ (-s)) =
      ∫ y in Ioo (0 : ℝ) (1 / 2), (y : ℂ) ^ (s - 1) / (1 - (y : ℂ)) := by
    let φ : ℝ → ℝ := fun x ↦ x / (1 + x)
    have hφ_inj : InjOn φ (Ioo 0 1) := by
      intro x₁ hx₁ x₂ hx₂ h
      dsimp only [φ] at h
      have h1 : 0 < 1 + x₁ := by linarith [hx₁.1]
      have h2 : 0 < 1 + x₂ := by linarith [hx₂.1]
      rw [div_eq_div_iff h1.ne' h2.ne'] at h
      linarith
    have hφ_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt φ ((1 + x)⁻¹ ^ 2) (Ioo 0 1) x := by
      intro x (hx : x ∈ Ioo (0 : ℝ) 1)
      have hx0 : 1 + x ≠ 0 := by linarith [hx.1]
      have hd := (hasDerivAt_id x).div ((hasDerivAt_id x).const_add (1 : ℝ)) hx0
      convert hd.hasDerivWithinAt (s := Ioo 0 1) using 1
      · ext t; simp [φ]
      · simp
    have hφ_img : φ '' Ioo 0 1 = Ioo 0 (1 / 2) := by
      ext y
      simp only [mem_image, mem_Ioo, φ]
      constructor
      · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
        have h1 : 0 < 1 + x := by linarith
        refine ⟨div_pos hx0 h1, ?_⟩
        rw [div_lt_div_iff₀ h1 zero_lt_two]
        linarith
      · rintro ⟨hy0, hy1⟩
        refine ⟨y / (1 - y), ⟨div_pos hy0 (by linarith), ?_⟩, ?_⟩
        · rw [div_lt_one (by linarith)]; linarith
        · field_simp [show (1 : ℝ) - y ≠ 0 by linarith]; ring
    rw [← hφ_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioo hφ_deriv hφ_inj]
    refine setIntegral_congr_fun measurableSet_Ioo fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ ?_
    have hx_pos : 0 < x := hx.1
    have h1x_pos : 0 < 1 + x := by linarith
    have h1x_c : ((1 + x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1x_pos.ne'
    have habs : |(1 + x)⁻¹ ^ 2| = (1 + x)⁻¹ ^ 2 := abs_of_nonneg (sq_nonneg _)
    rw [habs, Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_inv]
    symm
    dsimp only [φ]
    rw [Complex.ofReal_div]
    have hcpow_div : ((x : ℂ) / ((1 + x : ℝ) : ℂ)) ^ (s - 1) =
        (x : ℂ) ^ (s - 1) * ((1 + x : ℝ) : ℂ) ^ (-(s - 1)) := by
      have hmul : (x : ℂ) ^ (s - 1) =
          (((x / (1 + x) : ℝ) * (1 + x) : ℝ) : ℂ) ^ (s - 1) := by
        rw [div_mul_cancel₀ x h1x_pos.ne']
      rw [Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (div_nonneg hx_pos.le h1x_pos.le) h1x_pos.le,
        Complex.ofReal_div] at hmul
      calc ((x : ℂ) / ((1 + x : ℝ) : ℂ)) ^ (s - 1)
          = (((x : ℂ) / ((1 + x : ℝ) : ℂ)) ^ (s - 1) * ((1 + x : ℝ) : ℂ) ^ (s - 1)) *
              ((1 + x : ℝ) : ℂ) ^ (-(s - 1)) := by
            rw [mul_assoc, ← Complex.cpow_add _ _ h1x_c, add_neg_cancel, Complex.cpow_zero,
              mul_one]
        _ = (x : ℂ) ^ (s - 1) * ((1 + x : ℝ) : ℂ) ^ (-(s - 1)) := by rw [← hmul]
    have h1m_φ : (1 : ℂ) - (x : ℂ) / ((1 + x : ℝ) : ℂ) = ((1 + x : ℝ) : ℂ)⁻¹ := by
      rw [one_sub_div h1x_c]
      push_cast; field_simp [h1x_c]; ring
    have hcpow_comb : ((1 + x : ℝ) : ℂ) ^ (-(s - 1)) * ((1 + x : ℝ) : ℂ) *
        ((1 + x : ℝ) : ℂ)⁻¹ ^ 2 = ((1 + x : ℝ) : ℂ) ^ (-s) := by
      have h1 : ((1 + x : ℝ) : ℂ) * ((1 + x : ℝ) : ℂ)⁻¹ ^ 2 = ((1 + x : ℝ) : ℂ) ^ (-1 : ℂ) := by
        rw [Complex.cpow_neg_one]
        field_simp [h1x_c]
      rw [mul_assoc, h1, ← Complex.cpow_add _ _ h1x_c]
      congr 1; ring
    rw [hcpow_div, h1m_φ, div_inv_eq_mul]
    calc (((1 + x : ℝ) : ℂ)⁻¹ ^ 2) *
            ((x : ℂ) ^ (s - 1) * ((1 + x : ℝ) : ℂ) ^ (-(s - 1)) * ((1 + x : ℝ) : ℂ))
        = (x : ℂ) ^ (s - 1) *
            (((1 + x : ℝ) : ℂ) ^ (-(s - 1)) * ((1 + x : ℝ) : ℂ) *
              ((1 + x : ℝ) : ℂ)⁻¹ ^ 2) := by ring
      _ = (x : ℂ) ^ (s - 1) * ((1 + x : ℝ) : ℂ) ^ (-s) := by rw [hcpow_comb]
  have hsub_1p : (∫ x in Ioo (0 : ℝ) 1, (1 - ((1 + x : ℝ) : ℂ) ^ (-s)) / (x : ℂ)) =
      (∫ y in Ioo (1 / 2 : ℝ) 1, (1 - (y : ℂ) ^ (s - 1)) / (1 - (y : ℂ))) +
        (∫ y in Ioo (1 / 2 : ℝ) 1, (y : ℂ)⁻¹) := by
    have hint_a : IntegrableOn (fun y : ℝ ↦ (1 - (y : ℂ) ^ (s - 1)) / (1 - (y : ℂ)))
        (Ioo (1 / 2) 1) := by
      let gh : ℝ → ℂ := fun y ↦ 1 - (y : ℂ) ^ (s - 1)
      let gh' : ℝ → ℂ := fun y ↦ -((s - 1) * (y : ℂ) ^ (s - 2))
      have hgc : ContinuousOn gh' (Icc (1 / 2 : ℝ) 1) :=
        (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.cpow_const
          fun y (hy : y ∈ Icc (1 / 2 : ℝ) 1) ↦ Or.inl (by have := hy.1; simp; linarith))).neg
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 (right_mem_Icc.mpr (by norm_num)))
      have hgd : ∀ y ∈ Icc (1 / 2 : ℝ) 1, HasDerivWithinAt gh (gh' y) (Icc (1 / 2) 1) y := by
        intro y (hy : y ∈ Icc (1 / 2 : ℝ) 1)
        have hy0 : 0 < y := by linarith [hy.1]
        have hd := (((Complex.hasStrictDerivAt_cpow_const (x := (y : ℂ)) (c := s - 1)
          (Or.inl (by simpa using hy0))).hasDerivAt.comp_ofReal).const_sub (1 : ℂ)).hasDerivWithinAt
          (s := Icc (1 / 2) 1)
        convert hd using 1
        dsimp only [gh']; ring_nf
      refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := M)).mono' ?_ ?_
      · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo)
        have hc : ContinuousOn gh (Ioo (1 / 2) 1) :=
          continuousOn_const.sub (Complex.continuous_ofReal.continuousOn.cpow_const
            fun y (hy : y ∈ Ioo (1 / 2 : ℝ) 1) ↦ Or.inl (by have := hy.1; simp; linarith))
        exact hc.div (continuousOn_const.sub Complex.continuous_ofReal.continuousOn)
          fun y (hy : y ∈ Ioo (1 / 2 : ℝ) 1) ↦ by
            intro h
            have hre := congrArg Complex.re h; simp at hre; linarith [hy.2]
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y (hy : y ∈ Ioo (1 / 2 : ℝ) 1)
        rw [norm_div, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hy.2]), div_le_iff₀ (by linarith [hy.2])]
        have hmvt := (convex_Icc (1 / 2 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
          hgd hM ⟨hy.1.le, hy.2.le⟩ (right_mem_Icc.mpr (by norm_num))
        have hg1 : gh 1 = 0 := by simp [gh]
        rw [hg1, zero_sub, norm_neg,
          Real.norm_of_nonneg (by linarith [hy.2] : 0 ≤ 1 - y)] at hmvt
        exact hmvt
    have hint_b : IntegrableOn (fun y : ℝ ↦ (y : ℂ)⁻¹) (Ioo (1 / 2) 1) := by
      refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := 2)).mono' ?_ ?_
      · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo)
        exact Complex.continuous_ofReal.continuousOn.inv₀
          fun y (hy : y ∈ Ioo (1 / 2 : ℝ) 1) ↦ Complex.ofReal_ne_zero.mpr (by linarith [hy.1])
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y (hy : y ∈ Ioo (1 / 2 : ℝ) 1)
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith [hy.1])]
        exact inv_le_of_inv_le₀ (by norm_num) (by linarith [hy.1])
    rw [← integral_add hint_a hint_b]
    let ψ : ℝ → ℝ := fun x ↦ (1 + x)⁻¹
    have hψ_inj : InjOn ψ (Ioo 0 1) := by
      intro x₁ hx₁ x₂ hx₂ h
      dsimp only [ψ] at h
      have h1 : 0 < 1 + x₁ := by linarith [hx₁.1]
      have h2 : 0 < 1 + x₂ := by linarith [hx₂.1]
      have := inv_inj.mp h
      linarith
    have hψ_deriv : ∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivWithinAt ψ (-((1 + x)⁻¹ ^ 2)) (Ioo 0 1) x := by
      intro x (hx : x ∈ Ioo (0 : ℝ) 1)
      have hx0 : 1 + x ≠ 0 := by linarith [hx.1]
      have hd := ((hasDerivAt_id x).const_add (1 : ℝ)).inv hx0
      convert hd.hasDerivWithinAt (s := Ioo 0 1) using 1
      · ext t; simp [ψ]
      · simp; field_simp [hx0]
    have hψ_img : ψ '' Ioo 0 1 = Ioo (1 / 2) 1 := by
      ext y
      simp only [mem_image, mem_Ioo, ψ]
      constructor
      · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
        have h1 : 0 < 1 + x := by linarith
        refine ⟨?_, inv_lt_one_of_one_lt₀ (by linarith)⟩
        rw [one_div, inv_lt_inv₀ zero_lt_two h1]
        linarith
      · rintro ⟨hy0, hy1⟩
        have hy_pos : 0 < y := by linarith
        refine ⟨y⁻¹ - 1, ⟨sub_pos.mpr ((one_lt_inv₀ hy_pos).mpr hy1), ?_⟩, ?_⟩
        · have : y⁻¹ < 2 := by
            have hy0' : (2 : ℝ)⁻¹ < y := by linarith
            have hinv : y⁻¹ < (2⁻¹ : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hy0'
            simpa using hinv
          linarith
        · simp [inv_inv]
    rw [← hψ_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioo hψ_deriv hψ_inj]
    refine setIntegral_congr_fun measurableSet_Ioo fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ ?_
    have hx_pos : 0 < x := hx.1
    have h1x_pos : 0 < 1 + x := by linarith
    have habs : |-((1 + x)⁻¹ ^ 2)| = (1 + x)⁻¹ ^ 2 := by
      rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
    rw [habs, Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_inv]
    change (1 - ((1 + x : ℝ) : ℂ) ^ (-s)) / (x : ℂ) =
      (((1 + x : ℝ) : ℂ)⁻¹ ^ 2) *
        ((1 - (((1 + x : ℝ) : ℂ)⁻¹) ^ (s - 1)) / (1 - ((1 + x : ℝ) : ℂ)⁻¹) +
          (((1 + x : ℝ) : ℂ)⁻¹)⁻¹)
    symm
    rw [inv_inv]
    have h1x_c : ((1 + x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1x_pos.ne'
    have hx_c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    have hinv_cpow : (((1 + x : ℝ) : ℂ)⁻¹) ^ (s - 1) = ((1 + x : ℝ) : ℂ) ^ (-s + 1) := by
      have hmul : (((1 + x : ℝ) : ℂ)⁻¹) ^ (s - 1) * ((1 + x : ℝ) : ℂ) ^ (s - 1) = 1 := by
        rw [← Complex.ofReal_inv,
          ← Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr h1x_pos.le) h1x_pos.le,
          ← Complex.ofReal_mul]
        have hinv1 : (1 + x)⁻¹ * (1 + x) = 1 := inv_mul_cancel₀ h1x_pos.ne'
        rw [hinv1, Complex.ofReal_one, Complex.one_cpow]
      calc (((1 + x : ℝ) : ℂ)⁻¹) ^ (s - 1)
          = (((1 + x : ℝ) : ℂ)⁻¹ ^ (s - 1) * ((1 + x : ℝ) : ℂ) ^ (s - 1)) *
              ((1 + x : ℝ) : ℂ) ^ (-(s - 1)) := by
            rw [mul_assoc, ← Complex.cpow_add _ _ h1x_c, add_neg_cancel, Complex.cpow_zero,
              mul_one]
        _ = ((1 + x : ℝ) : ℂ) ^ (-s + 1) := by
            rw [hmul, one_mul]; congr 1; ring
    have h1m_ψ : (1 : ℂ) - ((1 + x : ℝ) : ℂ)⁻¹ = (x : ℂ) / ((1 + x : ℝ) : ℂ) := by
      have h1x_c' : (1 : ℂ) + (x : ℂ) ≠ 0 := by exact_mod_cast h1x_pos.ne'
      push_cast; field_simp [h1x_c']; ring
    rw [hinv_cpow, h1m_ψ]
    have hcpow_step : ((1 + x : ℝ) : ℂ) ^ (-s + 1) * ((1 + x : ℝ) : ℂ) =
        ((1 + x : ℝ) : ℂ) ^ (-s) * ((1 + x : ℝ) : ℂ) ^ 2 := by
      have h1 : ((1 + x : ℝ) : ℂ) ^ (-s + 1) * ((1 + x : ℝ) : ℂ) =
          ((1 + x : ℝ) : ℂ) ^ (-s + 1) * ((1 + x : ℝ) : ℂ) ^ (1 : ℂ) := by rw [Complex.cpow_one]
      have h2 : ((1 + x : ℝ) : ℂ) ^ 2 = ((1 + x : ℝ) : ℂ) ^ (2 : ℂ) := by norm_cast
      rw [h1, h2, ← Complex.cpow_add _ _ h1x_c, ← Complex.cpow_add _ _ h1x_c]
      congr 1; ring
    have h1x_c' : (1 : ℂ) + (x : ℂ) ≠ 0 := by exact_mod_cast h1x_pos.ne'
    calc (((1 + x : ℝ) : ℂ)⁻¹ ^ 2) *
            ((1 - ((1 + x : ℝ) : ℂ) ^ (-s + 1)) / ((x : ℂ) / ((1 + x : ℝ) : ℂ)) +
              ((1 + x : ℝ) : ℂ))
        = (((1 + x : ℝ) : ℂ)⁻¹ ^ 2) *
            ((((1 + x : ℝ) : ℂ) - ((1 + x : ℝ) : ℂ) ^ (-s + 1) * ((1 + x : ℝ) : ℂ)) / (x : ℂ) +
              ((1 + x : ℝ) : ℂ)) := by
            congr 1; push_cast; field_simp [h1x_c', hx_c]
      _ = (((1 + x : ℝ) : ℂ)⁻¹ ^ 2) *
            ((((1 + x : ℝ) : ℂ) - ((1 + x : ℝ) : ℂ) ^ (-s) * ((1 + x : ℝ) : ℂ) ^ 2) / (x : ℂ) +
              ((1 + x : ℝ) : ℂ)) := by rw [hcpow_step]
      _ = (1 - ((1 + x : ℝ) : ℂ) ^ (-s)) / (x : ℂ) := by
            push_cast; field_simp [h1x_c', hx_c]; ring
  have hsym_log : (∫ y in Ioo (1 / 2 : ℝ) 1, (y : ℂ)⁻¹) =
      ∫ y in Ioo (0 : ℝ) (1 / 2), (1 - (y : ℂ))⁻¹ := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun y : ℝ ↦ (y : ℂ)⁻¹) (1 : ℝ) (a := 0) (b := 1 / 2)
    norm_num at hcomp
    rw [← hcomp]
  have hint_left : IntegrableOn (fun y : ℝ ↦ (1 - (y : ℂ) ^ (s - 1)) / (1 - (y : ℂ)))
      (Ioo 0 (1 / 2)) := by
    have h1 : IntegrableOn (fun y : ℝ ↦ (1 : ℂ) / (1 - (y : ℂ))) (Ioo 0 (1 / 2)) := by
      refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := 2)).mono' ?_ ?_
      · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo)
        exact continuousOn_const.div (continuousOn_const.sub Complex.continuous_ofReal.continuousOn)
          fun y (hy : y ∈ Ioo (0 : ℝ) (1 / 2)) ↦ by
            intro h
            have hre := congrArg Complex.re h; simp at hre; linarith [hy.2]
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y (hy : y ∈ Ioo (0 : ℝ) (1 / 2))
        rw [one_div, norm_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hy.2])]
        exact inv_le_of_inv_le₀ (by norm_num) (by linarith [hy.2])
    have h2 : IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) / (1 - (y : ℂ))) (Ioo 0 (1 / 2)) := by
      have hr : IntegrableOn (fun y : ℝ ↦ 2 * y ^ (s.re - 1)) (Ioo 0 (1 / 2)) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
        exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul 2
      refine hr.mono' ?_ ?_
      · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo)
        exact (Complex.continuous_ofReal.continuousOn.cpow_const
          fun y (hy : y ∈ Ioo (0 : ℝ) (1 / 2)) ↦ Or.inl (by simpa using hy.1)).div
          (continuousOn_const.sub Complex.continuous_ofReal.continuousOn)
          fun y (hy : y ∈ Ioo (0 : ℝ) (1 / 2)) ↦ by
            intro h
            have hre := congrArg Complex.re h; simp at hre; linarith [hy.2]
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y (hy : y ∈ Ioo (0 : ℝ) (1 / 2))
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy.1, Complex.sub_re, Complex.one_re,
          ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hy.2]), div_le_iff₀ (by linarith [hy.2])]
        have hnn : 0 ≤ y ^ (s.re - 1) := Real.rpow_nonneg hy.1.le _
        calc y ^ (s.re - 1) = 2 * y ^ (s.re - 1) * (1 / 2) := by ring
          _ ≤ 2 * y ^ (s.re - 1) * (1 - y) := by gcongr; linarith [hy.2]
    refine (h1.sub h2).congr_fun (fun y _ ↦ ?_) measurableSet_Ioo
    dsimp only [Pi.sub_apply]
    ring_nf
  have hint_right : IntegrableOn (fun y : ℝ ↦ (1 - (y : ℂ) ^ (s - 1)) / (1 - (y : ℂ)))
      (Ioo (1 / 2) 1) := by
    let gh : ℝ → ℂ := fun y ↦ 1 - (y : ℂ) ^ (s - 1)
    let gh' : ℝ → ℂ := fun y ↦ -((s - 1) * (y : ℂ) ^ (s - 2))
    have hgc : ContinuousOn gh' (Icc (1 / 2 : ℝ) 1) :=
      (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.cpow_const
        fun y (hy : y ∈ Icc (1 / 2 : ℝ) 1) ↦ Or.inl (by have := hy.1; simp; linarith))).neg
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 (right_mem_Icc.mpr (by norm_num)))
    have hgd : ∀ y ∈ Icc (1 / 2 : ℝ) 1, HasDerivWithinAt gh (gh' y) (Icc (1 / 2) 1) y := by
      intro y (hy : y ∈ Icc (1 / 2 : ℝ) 1)
      have hy0 : 0 < y := by linarith [hy.1]
      have hd := (((Complex.hasStrictDerivAt_cpow_const (x := (y : ℂ)) (c := s - 1)
        (Or.inl (by simpa using hy0))).hasDerivAt.comp_ofReal).const_sub (1 : ℂ)).hasDerivWithinAt
        (s := Icc (1 / 2) 1)
      convert hd using 1
      dsimp only [gh']; ring_nf
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := M)).mono' ?_ ?_
    · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo)
      have hc : ContinuousOn gh (Ioo (1 / 2) 1) :=
        continuousOn_const.sub (Complex.continuous_ofReal.continuousOn.cpow_const
          fun y (hy : y ∈ Ioo (1 / 2 : ℝ) 1) ↦ Or.inl (by have := hy.1; simp; linarith))
      exact hc.div (continuousOn_const.sub Complex.continuous_ofReal.continuousOn)
        fun y (hy : y ∈ Ioo (1 / 2 : ℝ) 1) ↦ by
          intro h
          have hre := congrArg Complex.re h; simp at hre; linarith [hy.2]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y (hy : y ∈ Ioo (1 / 2 : ℝ) 1)
      rw [norm_div, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hy.2]), div_le_iff₀ (by linarith [hy.2])]
      have hmvt := (convex_Icc (1 / 2 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        hgd hM ⟨hy.1.le, hy.2.le⟩ (right_mem_Icc.mpr (by norm_num))
      have hg1 : gh 1 = 0 := by simp [gh]
      rw [hg1, zero_sub, norm_neg,
        Real.norm_of_nonneg (by linarith [hy.2] : 0 ≤ 1 - y)] at hmvt
      exact hmvt
  have hlog_cancel : (∫ y in Ioo (0 : ℝ) (1 / 2), (1 - (y : ℂ))⁻¹) -
      (∫ y in Ioo (0 : ℝ) (1 / 2), (y : ℂ) ^ (s - 1) / (1 - (y : ℂ))) =
      ∫ y in Ioo (0 : ℝ) (1 / 2), (1 - (y : ℂ) ^ (s - 1)) / (1 - (y : ℂ)) := by
    have h1 : IntegrableOn (fun y : ℝ ↦ (1 - (y : ℂ))⁻¹) (Ioo 0 (1 / 2)) := by
      refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := 2)).mono' ?_ ?_
      · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo)
        exact (continuousOn_const.sub Complex.continuous_ofReal.continuousOn).inv₀
          fun y (hy : y ∈ Ioo (0 : ℝ) (1 / 2)) ↦ by
            intro h
            have hre := congrArg Complex.re h; simp at hre; linarith [hy.2]
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y (hy : y ∈ Ioo (0 : ℝ) (1 / 2))
        rw [norm_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hy.2])]
        exact inv_le_of_inv_le₀ (by norm_num) (by linarith [hy.2])
    have h2 : IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) / (1 - (y : ℂ))) (Ioo 0 (1 / 2)) := by
      refine (h1.sub hint_left).congr_fun (fun y _ ↦ ?_) measurableSet_Ioo
      dsimp only [Pi.sub_apply]
      ring_nf
    rw [← integral_sub h1 h2]
    refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
    ring_nf
  have hfull_01 : (∫ y in Ioo (0 : ℝ) (1 / 2), (1 - (y : ℂ) ^ (s - 1)) / (1 - (y : ℂ))) +
      (∫ y in Ioo (1 / 2 : ℝ) 1, (1 - (y : ℂ) ^ (s - 1)) / (1 - (y : ℂ))) =
      ∫ y in Ioo (0 : ℝ) 1, (1 - (y : ℂ) ^ (s - 1)) / (1 - (y : ℂ)) := by
    have hsplit : Ioo (0 : ℝ) 1 = Ioc 0 (1 / 2) ∪ Ioo (1 / 2) 1 := by
      ext y; simp only [mem_Ioo, mem_union, mem_Ioc]; constructor
      · rintro ⟨h0, h1⟩; rcases le_or_gt y (1 / 2) with hy | hy
        · exact Or.inl ⟨h0, hy⟩
        · exact Or.inr ⟨hy, h1⟩
      · rintro (⟨h0, hy⟩ | ⟨hy, h1⟩)
        · exact ⟨h0, by linarith⟩
        · exact ⟨by linarith, h1⟩
    have hdisj : Disjoint (Ioc (0 : ℝ) (1 / 2)) (Ioo (1 / 2) 1) :=
      disjoint_left.mpr fun _ hy1 hy2 ↦ not_lt_of_ge hy1.2 hy2.1
    have hint_ioc : IntegrableOn (fun y : ℝ ↦ (1 - (y : ℂ) ^ (s - 1)) / (1 - (y : ℂ)))
        (Ioc 0 (1 / 2)) := by
      rw [← Ioo_union_right (by norm_num : (0 : ℝ) < 1 / 2)]
      exact hint_left.union
        (integrableOn_singleton (x := 1 / 2) (hfx := by norm_num) (hx := by simp))
    rw [hsplit, MeasureTheory.setIntegral_union hdisj measurableSet_Ioo
      hint_ioc hint_right, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hcot_comb : (∫ y in Ioo (0 : ℝ) 1, ((y : ℂ) ^ (-s) - 1) / (1 - (y : ℂ))) +
      (∫ y in Ioo (0 : ℝ) 1, (1 - (y : ℂ) ^ (s - 1)) / (1 - (y : ℂ))) =
      (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (1 - s)) := by
    have hi1 : IntegrableOn (fun y : ℝ ↦ ((y : ℂ) ^ (-s) - 1) / (1 - (y : ℂ))) (Ioo 0 1) := by
      have hdom : IntegrableOn (fun y : ℝ ↦ ‖(y : ℂ) ^ (-s) - 1‖ / (1 - y)) (Ioo 0 1) := by
        rw [← Ioc_union_Ioo_eq_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
        refine IntegrableOn.union ?_ ?_
        · have h2 : IntegrableOn (fun y : ℝ ↦ 2 * (y ^ (-s.re) + 1)) (Ioc 0 (1 / 2)) := by
            have hr : IntegrableOn (fun y : ℝ ↦ y ^ (-s.re)) (Ioc 0 (1 / 2)) := by
              rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
              exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
            exact (hr.add (integrableOn_const (hs := measure_Ioc_lt_top.ne))).const_mul 2
          refine h2.mono' ?_ ?_
          · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc)
            have hc : ContinuousOn (fun y : ℝ ↦ (y : ℂ) ^ (-s) - 1) (Ioc 0 (1 / 2)) :=
              (Complex.continuous_ofReal.continuousOn.cpow_const
                fun y (hy : y ∈ Ioc (0 : ℝ) (1 / 2)) ↦ Or.inl (by simpa using hy.1)).sub
                continuousOn_const
            exact hc.norm.div (continuousOn_const.sub continuousOn_id)
              fun y (hy : y ∈ Ioc (0 : ℝ) (1 / 2)) ↦ by linarith [hy.2]
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y (hy : y ∈ Ioc (0 : ℝ) (1 / 2))
            have hnn : 0 ≤ ‖(y : ℂ) ^ (-s) - 1‖ / (1 - y) :=
              div_nonneg (norm_nonneg _) (by linarith [hy.2])
            rw [Real.norm_of_nonneg hnn, div_le_iff₀ (by linarith [hy.2])]
            have htri : ‖(y : ℂ) ^ (-s) - 1‖ ≤ y ^ (-s.re) + 1 := by
              calc ‖(y : ℂ) ^ (-s) - 1‖ ≤ ‖(y : ℂ) ^ (-s)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
                _ = y ^ (-s.re) + 1 := by
                    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy.1, Complex.neg_re, norm_one]
            have hnn2 : 0 ≤ y ^ (-s.re) + 1 := add_nonneg (Real.rpow_nonneg hy.1.le _) zero_le_one
            calc ‖(y : ℂ) ^ (-s) - 1‖ ≤ y ^ (-s.re) + 1 := htri
              _ = 2 * (y ^ (-s.re) + 1) * (1 / 2) := by ring
              _ ≤ 2 * (y ^ (-s.re) + 1) * (1 - y) := by gcongr; linarith [hy.2]
        · let gh : ℝ → ℂ := fun y ↦ (y : ℂ) ^ (-s) - 1
          let gh' : ℝ → ℂ := fun y ↦ (-s) * (y : ℂ) ^ (-s - 1)
          have hgc : ContinuousOn gh' (Icc (1 / 2 : ℝ) 1) :=
            continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.cpow_const
              fun y (hy : y ∈ Icc (1 / 2 : ℝ) 1) ↦ Or.inl (by have := hy.1; simp; linarith))
          obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
          have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 (right_mem_Icc.mpr (by norm_num)))
          have hgd : ∀ y ∈ Icc (1 / 2 : ℝ) 1, HasDerivWithinAt gh (gh' y) (Icc (1 / 2) 1) y := by
            intro y (hy : y ∈ Icc (1 / 2 : ℝ) 1)
            have hy0 : 0 < y := by linarith [hy.1]
            have hd :=
              (((Complex.hasStrictDerivAt_cpow_const (x := (y : ℂ)) (c := -s)
                (Or.inl (by simpa using hy0))).hasDerivAt.comp_ofReal).sub_const
                (1 : ℂ)).hasDerivWithinAt (s := Icc (1 / 2) 1)
            convert hd using 1
          refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := M)).mono' ?_ ?_
          · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo)
            have hc : ContinuousOn gh (Ioo (1 / 2) 1) :=
              (Complex.continuous_ofReal.continuousOn.cpow_const
                fun y (hy : y ∈ Ioo (1 / 2 : ℝ) 1) ↦
                  Or.inl (by have := hy.1; simp; linarith)).sub continuousOn_const
            exact hc.norm.div (continuousOn_const.sub continuousOn_id)
              fun y (hy : y ∈ Ioo (1 / 2 : ℝ) 1) ↦ by linarith [hy.2]
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y (hy : y ∈ Ioo (1 / 2 : ℝ) 1)
            have hnn : 0 ≤ ‖gh y‖ / (1 - y) := div_nonneg (norm_nonneg _) (by linarith [hy.2])
            rw [Real.norm_of_nonneg hnn, div_le_iff₀ (by linarith [hy.2])]
            have hmvt := (convex_Icc (1 / 2 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
              hgd hM ⟨hy.1.le, hy.2.le⟩ (right_mem_Icc.mpr (by norm_num))
            have hg1 : gh 1 = 0 := by simp [gh]
            rw [hg1, zero_sub, norm_neg,
              Real.norm_of_nonneg (by linarith [hy.2] : 0 ≤ 1 - y)] at hmvt
            exact hmvt
      refine hdom.mono' ?_ ?_
      · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo)
        have hc : ContinuousOn (fun y : ℝ ↦ (y : ℂ) ^ (-s) - 1) (Ioo 0 1) :=
          (Complex.continuous_ofReal.continuousOn.cpow_const
            fun y (hy : y ∈ Ioo (0 : ℝ) 1) ↦ Or.inl (by simpa using hy.1)).sub
            continuousOn_const
        exact hc.div (continuousOn_const.sub Complex.continuous_ofReal.continuousOn)
          fun y (hy : y ∈ Ioo (0 : ℝ) 1) ↦ by
            intro h
            have hre := congrArg Complex.re h; simp at hre; linarith [hy.2]
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y (hy : y ∈ Ioo (0 : ℝ) 1)
        rw [norm_div, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hy.2])]
    have hi2 : IntegrableOn (fun y : ℝ ↦ (1 - (y : ℂ) ^ (s - 1)) / (1 - (y : ℂ))) (Ioo 0 1) := by
      have hsplit : Ioo (0 : ℝ) 1 = Ioc 0 (1 / 2) ∪ Ioo (1 / 2) 1 := by
        ext y; simp only [mem_Ioo, mem_union, mem_Ioc]; constructor
        · rintro ⟨h0, h1⟩; rcases le_or_gt y (1 / 2) with hy | hy
          · exact Or.inl ⟨h0, hy⟩
          · exact Or.inr ⟨hy, h1⟩
        · rintro (⟨h0, hy⟩ | ⟨hy, h1⟩)
          · exact ⟨h0, by linarith⟩
          · exact ⟨by linarith, h1⟩
      have hint_ioc : IntegrableOn (fun y : ℝ ↦ (1 - (y : ℂ) ^ (s - 1)) / (1 - (y : ℂ)))
          (Ioc 0 (1 / 2)) := by
        rw [← Ioo_union_right (by norm_num : (0 : ℝ) < 1 / 2)]
        exact hint_left.union
          (integrableOn_singleton (x := 1 / 2) (hfx := by norm_num) (hx := by simp))
      rw [hsplit]
      exact hint_ioc.union hint_right
    have hcot := integral_rpow_sub_rpow_div_one_sub_Ioo (w := 1 - s)
      (by simp; linarith) (by simp; linarith)
    rw [← integral_add hi1 hi2, ← hcot]
    refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
    have he1 : (1 - s) - 1 = -s := by ring
    have he2 : -(1 - s) = s - 1 := by ring
    rw [he1, he2]; ring
  have htrig : (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (1 - s)) -
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s) =
      -(Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) / 2 * s) := by
    let θ : ℂ := (Real.pi : ℂ) / 2 * s
    have h2θ : (Real.pi : ℂ) * s = 2 * θ := by dsimp only [θ]; ring
    have hsin_pis_ne : Complex.sin ((Real.pi : ℂ) * s) ≠ 0 := by
      rw [Complex.sin_ne_zero_iff]
      intro k hk
      have hre := congrArg Complex.re hk
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.intCast_re] at hre
      have hk_eq : s.re = (k : ℝ) :=
        mul_left_cancel₀ Real.pi_pos.ne' (by linarith : Real.pi * s.re = Real.pi * (k : ℝ))
      rcases lt_trichotomy k 0 with hk0 | rfl | hk0
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
        linarith
      · rw [Int.cast_zero] at hk_eq; linarith
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hk0
        linarith
    have hsin_θ_ne : Complex.sin θ ≠ 0 := by
      intro h0
      apply hsin_pis_ne
      rw [h2θ, Complex.sin_two_mul, h0]; ring
    have hcos_θ_ne : Complex.cos θ ≠ 0 := by
      intro h0
      apply hsin_pis_ne
      rw [h2θ, Complex.sin_two_mul, h0]; ring
    have hcot_pi : Complex.cot ((Real.pi : ℂ) * (1 - s)) =
        -Complex.cos ((Real.pi : ℂ) * s) / Complex.sin ((Real.pi : ℂ) * s) := by
      rw [Complex.cot_eq_cos_div_sin,
        show (Real.pi : ℂ) * (1 - s) = (Real.pi : ℂ) - (Real.pi : ℂ) * s by ring,
        Complex.cos_pi_sub, Complex.sin_pi_sub]
    have hsin_θ_ne' : Complex.sin ((Real.pi : ℂ) * s / 2) ≠ 0 := by
      convert hsin_θ_ne using 2; dsimp only [θ]; ring
    have hcos_θ_ne'' : Complex.cos ((Real.pi : ℂ) * s / 2) ≠ 0 := by
      convert hcos_θ_ne using 2; dsimp only [θ]; ring
    rw [hcot_pi, Complex.cot_eq_cos_div_sin, h2θ, Complex.cos_two_mul, Complex.sin_two_mul]
    dsimp only [θ]
    field_simp [hsin_θ_ne', hcos_θ_ne'']
    ring
  calc (∫ x in Ioo (0 : ℝ) 1,
        (((1 - x : ℝ) : ℂ) ^ (-s) - ((1 + x : ℝ) : ℂ) ^ (-s)) / (x : ℂ)) -
      (∫ x in Ioo (0 : ℝ) 1,
        (x : ℂ) ^ (s - 1) * (((1 - x : ℝ) : ℂ) ^ (-s) + ((1 + x : ℝ) : ℂ) ^ (-s)))
      = ((∫ y in Ioo (0 : ℝ) 1, ((y : ℂ) ^ (-s) - 1) / (1 - (y : ℂ))) +
          ((∫ y in Ioo (1 / 2 : ℝ) 1, (1 - (y : ℂ) ^ (s - 1)) / (1 - (y : ℂ))) +
            (∫ y in Ioo (0 : ℝ) (1 / 2), (1 - (y : ℂ))⁻¹))) -
        ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s) +
          ∫ y in Ioo (0 : ℝ) (1 / 2), (y : ℂ) ^ (s - 1) / (1 - (y : ℂ))) := by
          rw [hev_split, hsub_1m, hsub_1p, hsym_log, hprod_split, hbeta, hsub_prod_1p]
    _ = ((∫ y in Ioo (0 : ℝ) 1, ((y : ℂ) ^ (-s) - 1) / (1 - (y : ℂ))) +
          ((∫ y in Ioo (0 : ℝ) (1 / 2), (1 - (y : ℂ) ^ (s - 1)) / (1 - (y : ℂ))) +
            (∫ y in Ioo (1 / 2 : ℝ) 1, (1 - (y : ℂ) ^ (s - 1)) / (1 - (y : ℂ))))) -
          (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s) := by
          rw [← hlog_cancel]; ring
    _ = ((∫ y in Ioo (0 : ℝ) 1, ((y : ℂ) ^ (-s) - 1) / (1 - (y : ℂ))) +
          (∫ y in Ioo (0 : ℝ) 1, (1 - (y : ℂ) ^ (s - 1)) / (1 - (y : ℂ)))) -
          (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s) := by
          rw [hfull_01]
    _ = -(Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) / 2 * s) := by
          rw [hcot_comb, htrig]

end CotangentAndMellinKernel

end Papers.arxiv_2305_04251
