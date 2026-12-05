module

public import PaperLib.Analysis.SectorialCalculus.Generation
public import PaperLib.Analysis.Semigroups.Constructions
public import Papers.arxiv_2303_10061.NladDiffusion
public import TauCeti.Analysis.PDE.HeatKernel.Semigroup

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Holomorphic Extension of the Complexified One-Dimensional Diffusion Semigroup

This module formalizes the holomorphicity (analyticity) of the one-dimensional diffusion
semigroup $T_\sigma(t)$ ($t \ge 0$, $\sigma > 0$) on $L^1(\mathbb{R})$ stated in Section 3.1
of Glenn Webb, *"The nonlocal advection diffusion equation and the two-slit experiment in
quantum mechanics"* (`arXiv:2303.10061v1`), via its complexification on
$L^1(\mathbb{R}; \mathbb{C})$.

For every $\sigma > 0$, the time-rescaled heat contraction semigroup
$T_\sigma^{\mathbb{C}}(t) = T_{\mathrm{heat}}(\sigma t)$ on $L^1(\mathbb{R}; \mathbb{C})$ is
complex-linear, agrees on real-valued $L^1(\mathbb{R})$ functions with `nladDiffusionSemigroup σ`,
and extends analytically to the right half-plane $\{z \in \mathbb{C} : \mathrm{Re}\, z > 0\}$ by
convolution with the complex Gaussian diffusion kernel
$$K_\sigma(z, x) = (4\pi\sigma z)^{-1/2} \exp\Bigl(-\frac{x^2}{4\sigma z}\Bigr).$$
On every open sector $\Sigma_\alpha = \{z \in \mathbb{C} \setminus \{0\} : |\arg z| < \alpha\}$
with $\alpha \in (0, \pi/2)$, the kernel $L^1$-norm satisfies
$\int_{\mathbb{R}} |K_\sigma(z, x)|\,dx = \sqrt{|z| / \mathrm{Re}\, z} \le (\cos\alpha)^{-1/2}$,
giving uniform operator-norm boundedness, while complex differentiation under the convolution
integral establishes holomorphicity in operator norm. Consequently, $T_\sigma^{\mathbb{C}}$ is a
bounded analytic (and hence analytic) $C_0$-semigroup on $L^1(\mathbb{R}; \mathbb{C})$.

## Main declarations

* `Papers.«arxiv-2303.10061».nladDiffusionSemigroupComplex`,
  `Papers.«arxiv-2303.10061».isComplexLinear_nladDiffusionSemigroupComplex`,
  `Papers.«arxiv-2303.10061».nladDiffusionSemigroupComplex_ae_eq_ofReal`:
  complexified one-dimensional diffusion contraction semigroup on $L^1(\mathbb{R}; \mathbb{C})$,
  its complex linearity, and its compatibility with the real semigroup `nladDiffusionSemigroup`.
* `Papers.«arxiv-2303.10061».nladDiffusionKernelComplex`,
  `Papers.«arxiv-2303.10061».norm_nladDiffusionKernelComplex`,
  `Papers.«arxiv-2303.10061».integrable_nladDiffusionKernelComplex`,
  `Papers.«arxiv-2303.10061».integral_norm_nladDiffusionKernelComplex`,
  `Papers.«arxiv-2303.10061».integral_norm_nladDiffusionKernelComplex_le_of_mem_openSector`:
  complex Gaussian diffusion kernel, exact $L^1$-norm $\sqrt{|z| / \mathrm{Re}\, z}$, and
  uniform sector bound $(\cos\alpha)^{-1/2}$.
* `Papers.«arxiv-2303.10061».nladDiffusionSemigroupComplexExt`,
  `Papers.«arxiv-2303.10061».norm_nladDiffusionSemigroupComplexExt_le`,
  `Papers.«arxiv-2303.10061».norm_nladDiffusionSemigroupComplexExt_le_of_mem_openSector`,
  `Papers.«arxiv-2303.10061».nladDiffusionSemigroupComplexExt_ofReal`,
  `Papers.«arxiv-2303.10061».differentiableOn_nladDiffusionSemigroupComplexExt`:
  complex convolution operator extension on the right half-plane, operator-norm bounds, agreement
  with $T_\sigma^{\mathbb{C}}$ on $(0, \infty)$, and holomorphicity on every sector
  $\Sigma_\alpha$ ($\alpha \in (0, \pi/2)$).
* `Papers.«arxiv-2303.10061».isBoundedAnalyticExtension_nladDiffusionSemigroupComplex`,
  `Papers.«arxiv-2303.10061».isBoundedAnalyticSemigroup_nladDiffusionSemigroupComplex`,
  `Papers.«arxiv-2303.10061».isAnalyticSemigroup_nladDiffusionSemigroupComplex`:
  bounded analytic extension on every sector $\Sigma_\alpha$ ($\alpha \in (0, \pi/2)$),
  bounded analytic semigroup property, and analytic semigroup property.

## Source correspondence

* `QM-November21,2022.tex`, Section 3.1, line 268:
  $T_\sigma(t)$, $t \ge 0$, is a strongly continuous holomorphic semigroup in $L^1(\mathbb{R})$.

## Verification

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open scoped Topology NNReal ENNReal Convolution
open Filter Set ContinuousLinearMap MeasureTheory TauCeti TauCeti.Semigroups

namespace Papers.arxiv_2303_10061

/-! ### 1. Complexified One-Dimensional Diffusion Semigroup -/

/-- Translation on `L¹(ℝ; ℂ)` commutes with complex scalar multiplication. -/
private theorem translateLp_smul_complex (h : ℝ) (c : ℂ)
    (f : Lp ℂ 1 (volume : Measure ℝ)) :
    (volume : Measure ℝ).translateLp 1 h (c • f) =
      c • (volume : Measure ℝ).translateLp 1 h f := by
  rw [Lp.ext_iff]
  have h1 := Measure.coeFn_translateLp (mu := (volume : Measure ℝ)) (p := 1) h (c • f)
  have h2 := Measure.coeFn_translateLp (mu := (volume : Measure ℝ)) (p := 1) h f
  have h3 : (⇑(c • f) : ℝ → ℂ) =ᵐ[volume] fun x ↦ c • f x := Lp.coeFn_smul c f
  have h4 : (⇑(c • (volume : Measure ℝ).translateLp 1 h f) : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ c • ((volume : Measure ℝ).translateLp 1 h f) x :=
    Lp.coeFn_smul c ((volume : Measure ℝ).translateLp 1 h f)
  have h3' : (⇑(c • f) ∘ (· + h)) =ᵐ[volume] fun x ↦ c • f (x + h) :=
    (measurePreserving_add_right (volume : Measure ℝ) h).quasiMeasurePreserving.ae_eq_comp h3
  filter_upwards [h1, h2, h3', h4] with x hx1 hx2 hx3 hx4
  rw [hx1, hx3, hx4, hx2]
  rfl

/-- The complexified one-dimensional diffusion contraction semigroup `T_σ(t)` on `L¹(ℝ; ℂ)`,
obtained by rescaling the complex-valued `L¹(ℝ; ℂ)` heat semigroup by `σ : ℝ≥0`. -/
def nladDiffusionSemigroupComplex (σ : ℝ≥0) :
    ContractionSemigroup (Lp ℂ 1 (volume : Measure ℝ)) :=
  (TauCeti.heatSemigroup (E := ℝ) (F := ℂ) (p := 1) ENNReal.one_ne_top).rescale σ

/-- Function-level unfolding of `nladDiffusionSemigroupComplex`. -/
theorem nladDiffusionSemigroupComplex_def (σ : ℝ≥0) :
    nladDiffusionSemigroupComplex σ =
      (TauCeti.heatSemigroup (E := ℝ) (F := ℂ) (p := 1) ENNReal.one_ne_top).rescale σ := by
  rw [nladDiffusionSemigroupComplex]

/-- Operator of `nladDiffusionSemigroupComplex σ` at nonnegative time `t`. -/
@[simp, grind =]
theorem nladDiffusionSemigroupComplex_apply (σ t : ℝ≥0) :
    nladDiffusionSemigroupComplex σ t =
      TauCeti.heatSemigroup (E := ℝ) (F := ℂ) (p := 1) ENNReal.one_ne_top (σ * t) := by
  rw [nladDiffusionSemigroupComplex, ContractionSemigroup.rescale_apply]

/-- The complexified one-dimensional diffusion semigroup is complex-linear at every time `t ≥ 0`. -/
theorem isComplexLinear_nladDiffusionSemigroupComplex (σ : ℝ≥0) :
    (nladDiffusionSemigroupComplex σ).toStronglyContinuousSemigroup.IsComplexLinear := by
  refine (StronglyContinuousSemigroup.isComplexLinear_iff _).mpr fun t c f ↦ ?_
  change nladDiffusionSemigroupComplex σ t (c • f) = c • nladDiffusionSemigroupComplex σ t f
  rw [nladDiffusionSemigroupComplex_apply]
  rcases eq_or_ne (σ * t) 0 with h0 | hne
  · rw [h0, TauCeti.heatSemigroup_zero, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.id_apply]
  · rw [TauCeti.heatSemigroup_apply_apply ENNReal.one_ne_top hne (c • f),
      TauCeti.heatSemigroup_apply_apply ENNReal.one_ne_top hne f, ← integral_smul]
    congr 1
    ext y
    rw [translateLp_smul_complex, smul_comm]

/-- Compatibility with the real diffusion semigroup: on any real-valued `f ∈ L¹(ℝ; ℝ)` embedded
into `L¹(ℝ; ℂ)`, `nladDiffusionSemigroupComplex σ t` agrees almost everywhere with the coercion of
`nladDiffusionSemigroup σ t f`. -/
theorem nladDiffusionSemigroupComplex_ae_eq_ofReal (σ t : ℝ≥0)
    (f : Lp ℝ 1 (volume : Measure ℝ)) (fℂ : Lp ℂ 1 (volume : Measure ℝ))
    (hf : fℂ =ᵐ[volume] fun x : ℝ ↦ (f x : ℂ)) :
    nladDiffusionSemigroupComplex σ t fℂ =ᵐ[volume]
      fun x : ℝ ↦ ((nladDiffusionSemigroup σ t f x : ℝ) : ℂ) := by
  rw [nladDiffusionSemigroupComplex_apply, nladDiffusionSemigroup_apply]
  rcases eq_or_ne (σ * t) 0 with h0 | hne
  · rw [h0, TauCeti.heatSemigroup_zero, TauCeti.heatSemigroup_zero,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]
    exact hf
  · filter_upwards
      [TauCeti.heatSemigroup_ae_eq_convolution_coeFn ENNReal.one_ne_top hne fℂ,
        TauCeti.heatSemigroup_ae_eq_convolution_coeFn ENNReal.one_ne_top hne f] with x hxC hxR
    rw [hxC, hxR, convolution_lsmul, convolution_lsmul]
    have hshift : (fun y : ℝ ↦ fℂ (x - y)) =ᵐ[volume] fun y : ℝ ↦ (f (x - y) : ℂ) :=
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) x).quasiMeasurePreserving.ae_eq_comp
        hf
    have hcongr : (∫ y : ℝ, TauCeti.heatKernel ((σ * t : ℝ≥0) : ℝ) y • fℂ (x - y)) =
        ∫ y : ℝ, algebraMap ℝ ℂ (TauCeti.heatKernel ((σ * t : ℝ≥0) : ℝ) y • f (x - y)) := by
      refine integral_congr_ae ?_
      filter_upwards [hshift] with y hy
      rw [hy, Complex.coe_algebraMap, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
    rw [hcongr, integral_ofReal]
    rfl

/-! ### 2. Complex Gaussian Diffusion Kernel and Exact `L¹` Norm -/

/-- Complex Gaussian diffusion kernel `(4 π σ z)^(-1/2) * exp(-x² / (4 σ z))` for diffusion
coefficient `σ : ℝ`, complex time `z : ℂ`, and spatial variable `x : ℝ`. -/
def nladDiffusionKernelComplex (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  ((4 * Real.pi * σ * z) ^ ((1 : ℂ) / 2))⁻¹ *
    Complex.exp (-((x : ℂ) ^ 2) / (4 * (σ : ℂ) * z))

/-- Function-level unfolding of `nladDiffusionKernelComplex`. -/
theorem nladDiffusionKernelComplex_def (σ : ℝ) (z : ℂ) :
    nladDiffusionKernelComplex σ z = fun x : ℝ ↦
      ((4 * Real.pi * σ * z) ^ ((1 : ℂ) / 2))⁻¹ *
        Complex.exp (-((x : ℂ) ^ 2) / (4 * (σ : ℂ) * z)) := by
  funext x
  rw [nladDiffusionKernelComplex]

/-- Pointwise evaluation of `nladDiffusionKernelComplex`. -/
@[simp, grind =]
theorem nladDiffusionKernelComplex_apply (σ : ℝ) (z : ℂ) (x : ℝ) :
    nladDiffusionKernelComplex σ z x =
      ((4 * Real.pi * σ * z) ^ ((1 : ℂ) / 2))⁻¹ *
        Complex.exp (-((x : ℂ) ^ 2) / (4 * (σ : ℂ) * z)) := by
  rw [nladDiffusionKernelComplex]

/-- Real part of the Gaussian exponent `-x² / (4 σ z)`. -/
private theorem re_neg_sq_div_four_mul (σ : ℝ) (z : ℂ) (x : ℝ) :
    (-((x : ℂ) ^ 2) / (4 * (σ : ℂ) * z)).re =
      -(z.re / (4 * σ * ‖z‖ ^ 2)) * x ^ 2 := by
  have h1 : -((x : ℂ) ^ 2) / (4 * (σ : ℂ) * z) =
      ((-x ^ 2 / (4 * σ) : ℝ) : ℂ) * z⁻¹ := by
    push_cast
    ring
  rw [h1, Complex.re_ofReal_mul, Complex.inv_re, Complex.normSq_eq_norm_sq]
  ring

/-- Pointwise modulus of `nladDiffusionKernelComplex σ z x` for `σ > 0`. -/
theorem norm_nladDiffusionKernelComplex {σ : ℝ} (hσ : 0 < σ) (z : ℂ) (x : ℝ) :
    ‖nladDiffusionKernelComplex σ z x‖ =
      (4 * Real.pi * σ * ‖z‖) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(z.re / (4 * σ * ‖z‖ ^ 2)) * x ^ 2) := by
  rw [nladDiffusionKernelComplex_apply, norm_mul, norm_inv, Complex.norm_exp,
    re_neg_sq_div_four_mul]
  have hhalf : ((1 : ℂ) / 2) = (((1 : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hhalf, Complex.norm_cpow_real]
  have hmul : ‖(4 : ℂ) * Real.pi * σ * z‖ = 4 * Real.pi * σ * ‖z‖ := by
    have hpos : 0 < 4 * Real.pi * σ := by positivity
    calc
      ‖(4 : ℂ) * Real.pi * σ * z‖ = ‖(((4 * Real.pi * σ : ℝ) : ℂ)) * z‖ := by
        push_cast; ring_nf
      _ = ‖(((4 * Real.pi * σ : ℝ) : ℂ))‖ * ‖z‖ := norm_mul _ _
      _ = 4 * Real.pi * σ * ‖z‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
  rw [hmul, ← Real.rpow_neg (by positivity)]
  ring_nf

/-- Continuity of `x ↦ nladDiffusionKernelComplex σ z x`. -/
private theorem continuous_nladDiffusionKernelComplex (σ : ℝ) (z : ℂ) :
    Continuous (nladDiffusionKernelComplex σ z) := by
  rw [nladDiffusionKernelComplex_def]
  exact continuous_const.mul (Complex.continuous_exp.comp
    (((Complex.continuous_ofReal.pow 2).neg).div_const _))

/-- Integrability of `nladDiffusionKernelComplex σ z` on `ℝ` for `σ > 0` and `Re z > 0`. -/
theorem integrable_nladDiffusionKernelComplex {σ : ℝ} (hσ : 0 < σ) {z : ℂ} (hz : 0 < z.re) :
    Integrable (nladDiffusionKernelComplex σ z) volume := by
  have hznorm : 0 < ‖z‖ := lt_of_lt_of_le hz (Complex.re_le_norm z)
  have hb : 0 < z.re / (4 * σ * ‖z‖ ^ 2) := by positivity
  have hgauss : Integrable (fun x : ℝ ↦ (4 * Real.pi * σ * ‖z‖) ^ (-(1 : ℝ) / 2) *
      Real.exp (-(z.re / (4 * σ * ‖z‖ ^ 2)) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  refine hgauss.mono' (continuous_nladDiffusionKernelComplex σ z).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x ↦ (norm_nladDiffusionKernelComplex hσ z x).le

/-- Exact `L¹(ℝ)` norm of the complex Gaussian diffusion kernel:
`∫ x, ‖K_σ(z, x)‖ = √(‖z‖ / Re z)`. -/
theorem integral_norm_nladDiffusionKernelComplex {σ : ℝ} (hσ : 0 < σ) {z : ℂ} (hz : 0 < z.re) :
    ∫ x : ℝ, ‖nladDiffusionKernelComplex σ z x‖ = Real.sqrt (‖z‖ / z.re) := by
  have hznorm : 0 < ‖z‖ := lt_of_lt_of_le hz (Complex.re_le_norm z)
  have h1 : (fun x : ℝ ↦ ‖nladDiffusionKernelComplex σ z x‖) =
      fun x : ℝ ↦ (4 * Real.pi * σ * ‖z‖) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(z.re / (4 * σ * ‖z‖ ^ 2)) * x ^ 2) :=
    funext (norm_nladDiffusionKernelComplex hσ z)
  rw [h1, integral_const_mul, integral_gaussian]
  have hpow : (4 * Real.pi * σ * ‖z‖) ^ (-(1 : ℝ) / 2) =
      (Real.sqrt (4 * Real.pi * σ * ‖z‖))⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow]
  rw [hpow, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

/-- On the open sector `Σ_α` (`0 < α < π/2`), `‖z‖ * cos α ≤ Re z`. -/
private theorem norm_mul_cos_le_re_of_mem_openSector {α : ℝ} (hα0 : 0 < α)
    (hα : α < Real.pi / 2) {z : ℂ} (hz : z ∈ Complex.openSector α) :
    ‖z‖ * Real.cos α ≤ z.re := by
  rcases (Complex.mem_openSector_iff).mp hz with ⟨hz0, harg⟩
  have hcos : Real.cos α ≤ Real.cos z.arg := by
    rw [← Real.cos_abs z.arg]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, (harg.le.trans hα.le).trans (by linarith [Real.pi_pos])⟩
      ⟨hα0.le, hα.le.trans (by linarith [Real.pi_pos])⟩ harg.le
  have hre : z.re = ‖z‖ * Real.cos z.arg := by
    rw [Complex.cos_arg hz0]
    field_simp [norm_ne_zero_iff.mpr hz0]
  rw [hre]
  exact mul_le_mul_of_nonneg_left hcos (norm_nonneg z)

/-- Every point of the open sector `Σ_α` (`0 < α < π/2`) has strictly positive real part. -/
private theorem re_pos_of_mem_openSector {α : ℝ} (hα0 : 0 < α) (hα : α < Real.pi / 2)
    {z : ℂ} (hz : z ∈ Complex.openSector α) : 0 < z.re := by
  have hz0 : z ≠ 0 := ((Complex.mem_openSector_iff).mp hz).1
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα⟩
  exact lt_of_lt_of_le (mul_pos (norm_pos_iff.mpr hz0) hcos_pos)
    (norm_mul_cos_le_re_of_mem_openSector hα0 hα hz)

/-- Uniform sector bound on the `L¹(ℝ)` norm of the complex Gaussian diffusion kernel:
for `z ∈ Σ_α` (`0 < α < π/2`), `∫ x, ‖K_σ(z, x)‖ ≤ (cos α)^(-1/2)`. -/
theorem integral_norm_nladDiffusionKernelComplex_le_of_mem_openSector {σ α : ℝ}
    (hσ : 0 < σ) (hα0 : 0 < α) (hα : α < Real.pi / 2) {z : ℂ}
    (hz : z ∈ Complex.openSector α) :
    ∫ x : ℝ, ‖nladDiffusionKernelComplex σ z x‖ ≤ (Real.cos α) ^ (-(1 : ℝ) / 2) := by
  have hzre : 0 < z.re := re_pos_of_mem_openSector hα0 hα hz
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα⟩
  have hle : ‖z‖ * Real.cos α ≤ z.re := norm_mul_cos_le_re_of_mem_openSector hα0 hα hz
  rw [integral_norm_nladDiffusionKernelComplex hσ hzre]
  have hdiv : ‖z‖ / z.re ≤ (Real.cos α)⁻¹ := by
    rw [div_le_iff₀ hzre]
    calc
      ‖z‖ = (Real.cos α)⁻¹ * (‖z‖ * Real.cos α) := by field_simp [hcos_pos.ne']
      _ ≤ (Real.cos α)⁻¹ * z.re := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hcos_pos.le)
  calc
    Real.sqrt (‖z‖ / z.re) ≤ Real.sqrt ((Real.cos α)⁻¹) := Real.sqrt_le_sqrt hdiv
    _ = (Real.cos α) ^ (-(1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring,
        Real.rpow_neg hcos_pos.le, Real.inv_rpow hcos_pos.le]

/-- Agreement of the complex Gaussian diffusion kernel on `(0, ∞)` with the real heat kernel. -/
private theorem nladDiffusionKernelComplex_ofReal {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (x : ℝ) :
    nladDiffusionKernelComplex σ (t : ℂ) x = (TauCeti.heatKernel (σ * t) x : ℂ) := by
  rw [nladDiffusionKernelComplex_apply, TauCeti.heatKernel_apply]
  have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  rw [hfin, Real.norm_eq_abs, sq_abs]
  have hpos : 0 < 4 * Real.pi * (σ * t) := by positivity
  have hpre : ((4 * Real.pi * σ * (t : ℂ)) ^ ((1 : ℂ) / 2))⁻¹ =
      (((4 * Real.pi * (σ * t)) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) := by
    have hmul : (4 : ℂ) * Real.pi * σ * (t : ℂ) = ((4 * Real.pi * (σ * t) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hmul, show ((1 : ℂ) / 2) = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hpos.le, ← Complex.ofReal_inv,
      show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hpos.le]
  have hexp : Complex.exp (-((x : ℂ) ^ 2) / (4 * (σ : ℂ) * (t : ℂ))) =
      ((Real.exp (-(x ^ 2) / (4 * (σ * t))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hpre, hexp, ← Complex.ofReal_mul]

/-! ### 3. Complex Convolution Operator on `L¹(ℝ; ℂ)` -/

/-- Bochner integrability of `y ↦ k y • translateLp 1 (-y) f` for an integrable complex kernel. -/
private theorem integrable_smul_translateLp_complex {k : ℝ → ℂ} (hk : Integrable k volume)
    (f : Lp ℂ 1 (volume : Measure ℝ)) :
    Integrable (fun y : ℝ ↦ k y • (volume : Measure ℝ).translateLp 1 (-y) f) volume :=
  hk.smul_of_top_left <| memLp_top_of_bound
    ((Measure.continuous_translateLp ENNReal.one_ne_top f).comp continuous_neg).aestronglyMeasurable
    ‖f‖ (ae_of_all _ fun _ ↦ (LinearIsometryEquiv.norm_map _ f).le)

/-- Complex-linear convolution operator on `L¹(ℝ; ℂ)` with an integrable complex kernel `k`.
Defined as `0` when `k` is not integrable. -/
private def complexConvolutionLp (k : ℝ → ℂ) :
    Lp ℂ 1 (volume : Measure ℝ) →L[ℂ] Lp ℂ 1 (volume : Measure ℝ) := by
  classical
  exact if hk : Integrable k volume then
    LinearMap.mkContinuous
      { toFun f := ∫ y : ℝ, k y • (volume : Measure ℝ).translateLp 1 (-y) f
        map_add' f g := by
          simp only [map_add, smul_add]
          exact integral_add (integrable_smul_translateLp_complex hk f)
            (integrable_smul_translateLp_complex hk g)
        map_smul' c f := by
          simp only [translateLp_smul_complex, smul_comm _ c, integral_smul, RingHom.id_apply] }
      (∫ y : ℝ, ‖k y‖) fun f ↦ by
        refine (norm_integral_le_of_norm_le (hk.norm.mul_const ‖f‖)
          (ae_of_all _ fun y ↦ ?_)).trans (integral_mul_const _ _).le
        rw [norm_smul, LinearIsometryEquiv.norm_map]
  else 0

/-- Evaluation of `complexConvolutionLp` for an integrable complex kernel. -/
private theorem complexConvolutionLp_apply {k : ℝ → ℂ} (hk : Integrable k volume)
    (f : Lp ℂ 1 (volume : Measure ℝ)) :
    complexConvolutionLp k f =
      ∫ y : ℝ, k y • (volume : Measure ℝ).translateLp 1 (-y) f := by
  simp only [complexConvolutionLp, hk, ↓reduceDIte, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk]

/-- Operator-norm bound `‖complexConvolutionLp k‖ ≤ ∫ ‖k‖`. -/
private theorem norm_complexConvolutionLp_le (k : ℝ → ℂ) :
    ‖complexConvolutionLp k‖ ≤ ∫ y : ℝ, ‖k y‖ := by
  by_cases hk : Integrable k volume
  · simp only [complexConvolutionLp, hk, ↓reduceDIte]
    exact LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ norm_nonneg _) _
  · simp only [complexConvolutionLp, hk, ↓reduceDIte, norm_zero]
    exact integral_nonneg fun _ ↦ norm_nonneg _

/-- Subtraction linearity of `complexConvolutionLp` on integrable kernels. -/
private theorem complexConvolutionLp_sub {k₁ k₂ : ℝ → ℂ}
    (hk₁ : Integrable k₁ volume) (hk₂ : Integrable k₂ volume) :
    complexConvolutionLp (fun y ↦ k₁ y - k₂ y) =
      complexConvolutionLp k₁ - complexConvolutionLp k₂ := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hksub : Integrable (fun y ↦ k₁ y - k₂ y) volume := hk₁.sub hk₂
  rw [sub_apply, complexConvolutionLp_apply hksub,
    complexConvolutionLp_apply hk₁, complexConvolutionLp_apply hk₂]
  simp_rw [sub_smul]
  exact integral_sub (integrable_smul_translateLp_complex hk₁ f)
    (integrable_smul_translateLp_complex hk₂ f)

/-- Scalar linearity of `complexConvolutionLp` on integrable kernels. -/
private theorem complexConvolutionLp_smul (c : ℂ) {k : ℝ → ℂ} (hk : Integrable k volume) :
    complexConvolutionLp (fun y ↦ c * k y) = c • complexConvolutionLp k := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [smul_apply, complexConvolutionLp_apply (hk.const_mul c),
    complexConvolutionLp_apply hk, ← integral_smul]
  congr 1
  ext y
  rw [mul_smul]

/-- Analytic extension of the complexified one-dimensional diffusion semigroup `T_σ(z)` to
`{z : ℂ | 0 < z.re}` (extended by `0` elsewhere) for `σ : ℝ≥0`. -/
def nladDiffusionSemigroupComplexExt (σ : ℝ≥0) (z : ℂ) :
    Lp ℂ 1 (volume : Measure ℝ) →L[ℂ] Lp ℂ 1 (volume : Measure ℝ) :=
  if 0 < σ ∧ 0 < z.re then complexConvolutionLp (nladDiffusionKernelComplex σ z) else 0

/-- Function-level unfolding of `nladDiffusionSemigroupComplexExt σ z`. -/
theorem nladDiffusionSemigroupComplexExt_def (σ : ℝ≥0) (z : ℂ) :
    ⇑(nladDiffusionSemigroupComplexExt σ z) = fun f ↦
      if 0 < σ ∧ 0 < z.re then
        ∫ y : ℝ, nladDiffusionKernelComplex σ z y • (volume : Measure ℝ).translateLp 1 (-y) f
      else 0 := by
  funext f
  rw [nladDiffusionSemigroupComplexExt]
  split_ifs with h
  · exact complexConvolutionLp_apply
      (integrable_nladDiffusionKernelComplex (NNReal.coe_pos.mpr h.1) h.2) f
  · rfl

/-- Pointwise Bochner-integral formula for `nladDiffusionSemigroupComplexExt σ z f` when `σ > 0`
and `Re z > 0`. -/
theorem nladDiffusionSemigroupComplexExt_apply {σ : ℝ≥0} (hσ : 0 < σ) {z : ℂ} (hz : 0 < z.re)
    (f : Lp ℂ 1 (volume : Measure ℝ)) :
    nladDiffusionSemigroupComplexExt σ z f =
      ∫ y : ℝ, nladDiffusionKernelComplex σ z y • (volume : Measure ℝ).translateLp 1 (-y) f := by
  rw [nladDiffusionSemigroupComplexExt_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hσ, hz⟩ h

/-- Operator-norm bound on the right half-plane: `‖T_σ(z)‖ ≤ √(‖z‖ / Re z)`. -/
theorem norm_nladDiffusionSemigroupComplexExt_le {σ : ℝ≥0} (hσ : 0 < σ) {z : ℂ} (hz : 0 < z.re) :
    ‖nladDiffusionSemigroupComplexExt σ z‖ ≤ Real.sqrt (‖z‖ / z.re) := by
  have heq : nladDiffusionSemigroupComplexExt σ z =
      complexConvolutionLp (nladDiffusionKernelComplex σ z) := by
    rw [nladDiffusionSemigroupComplexExt]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hσ, hz⟩ h
  rw [heq]
  exact (norm_complexConvolutionLp_le _).trans
    (integral_norm_nladDiffusionKernelComplex (NNReal.coe_pos.mpr hσ) hz).le

/-- Uniform operator-norm bound on every open sector `Σ_α` (`0 < α < π/2`):
`‖T_σ(z)‖ ≤ (cos α)^(-1/2)`. -/
theorem norm_nladDiffusionSemigroupComplexExt_le_of_mem_openSector {σ : ℝ≥0} (hσ : 0 < σ)
    {α : ℝ} (hα0 : 0 < α) (hα : α < Real.pi / 2) {z : ℂ} (hz : z ∈ Complex.openSector α) :
    ‖nladDiffusionSemigroupComplexExt σ z‖ ≤ (Real.cos α) ^ (-(1 : ℝ) / 2) := by
  have hzre : 0 < z.re := re_pos_of_mem_openSector hα0 hα hz
  have heq : nladDiffusionSemigroupComplexExt σ z =
      complexConvolutionLp (nladDiffusionKernelComplex σ z) := by
    rw [nladDiffusionSemigroupComplexExt]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hσ, hzre⟩ h
  rw [heq]
  exact (norm_complexConvolutionLp_le _).trans
    (integral_norm_nladDiffusionKernelComplex_le_of_mem_openSector
      (NNReal.coe_pos.mpr hσ) hα0 hα hz)

/-- On `(0, ∞)`, `nladDiffusionSemigroupComplexExt σ` agrees with the complexified diffusion
semigroup `nladDiffusionSemigroupComplex σ`. -/
theorem nladDiffusionSemigroupComplexExt_ofReal {σ : ℝ≥0} (hσ : 0 < σ) {t : ℝ} (ht : 0 < t) :
    nladDiffusionSemigroupComplexExt σ (t : ℂ) =
      (nladDiffusionSemigroupComplex σ).toStronglyContinuousSemigroup.complexLinearOperator
        (isComplexLinear_nladDiffusionSemigroupComplex σ) t.toNNReal := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hzre : 0 < (t : ℂ).re := by simpa using ht
  have hrhs :
      (nladDiffusionSemigroupComplex σ).toStronglyContinuousSemigroup.complexLinearOperator
        (isComplexLinear_nladDiffusionSemigroupComplex σ) t.toNNReal f =
      nladDiffusionSemigroupComplex σ t.toNNReal f :=
    StronglyContinuousSemigroup.complexLinearOperator_apply
      (nladDiffusionSemigroupComplex σ).toStronglyContinuousSemigroup
      (isComplexLinear_nladDiffusionSemigroupComplex σ) t.toNNReal f
  rw [nladDiffusionSemigroupComplexExt_apply hσ hzre f, hrhs,
    nladDiffusionSemigroupComplex_apply]
  have ht0 : t.toNNReal ≠ 0 := by
    intro h
    have : t ≤ 0 := Real.toNNReal_eq_zero.mp h
    linarith
  have hne : σ * t.toNNReal ≠ 0 := mul_ne_zero hσ.ne' ht0
  rw [TauCeti.heatSemigroup_apply_apply ENNReal.one_ne_top hne f]
  congr 1
  ext y
  have hcoe : ((σ * t.toNNReal : ℝ≥0) : ℝ) = (σ : ℝ) * t := by
    simp [Real.coe_toNNReal t ht.le]
  rw [hcoe, nladDiffusionKernelComplex_ofReal (NNReal.coe_pos.mpr hσ) ht y]
  filter_upwards [Lp.coeFn_smul (TauCeti.heatKernel ((σ : ℝ) * t) y : ℂ)
      ((volume : Measure ℝ).translateLp 1 (-y) f),
    Lp.coeFn_smul (TauCeti.heatKernel ((σ : ℝ) * t) y)
      ((volume : Measure ℝ).translateLp 1 (-y) f)] with x h1 h2
  rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.coe_smul]

/-! ### 4. Holomorphicity in Operator Norm on Open Sectors -/

/-- Complex `z`-derivative of the complex Gaussian diffusion kernel `K_σ(z, y)`. -/
private def nladDiffusionKernelComplexDeriv (σ : ℝ) (z : ℂ) (y : ℝ) : ℂ :=
  (((y : ℂ) ^ 2 / (4 * (σ : ℂ) * z ^ 2)) - (1 / (2 * z))) *
    nladDiffusionKernelComplex σ z y

/-- Complex differentiability of `z ↦ nladDiffusionKernelComplex σ z y` on `{z : ℂ | 0 < z.re}`. -/
private theorem hasDerivAt_nladDiffusionKernelComplex {σ : ℝ} (hσ : 0 < σ) {z : ℂ}
    (hz : 0 < z.re) (y : ℝ) :
    HasDerivAt (fun w : ℂ ↦ nladDiffusionKernelComplex σ w y)
      (nladDiffusionKernelComplexDeriv σ z y) z := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have h4σ : (4 : ℂ) * (σ : ℂ) ≠ 0 := by
    have : (4 * σ : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have h4πσ_pos : 0 < 4 * Real.pi * σ := by positivity
  have h4πσ : ((4 * Real.pi * σ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h4πσ_pos.ne'
  have hre_mul : 0 < (((4 * Real.pi * σ : ℝ) : ℂ) * z).re := by
    rw [Complex.re_ofReal_mul]
    positivity
  have hmul_slit : ((4 * Real.pi * σ : ℝ) : ℂ) * z ∈ Complex.slitPlane :=
    Or.inl hre_mul
  -- Differentiate the prefactor `(4πσw)^(-1/2) = exp(-(1/2) * log(4πσw))` near `z`.
  have hpre_eq : ∀ᶠ w : ℂ in 𝓝 z,
      (((4 : ℂ) * Real.pi * σ * w) ^ ((1 : ℂ) / 2))⁻¹ =
        Complex.exp (-((1 : ℂ) / 2) * Complex.log (((4 * Real.pi * σ : ℝ) : ℂ) * w)) := by
    have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hz] with w hw
    have hw0 : w ≠ 0 := by intro h; rw [h] at hw; simp at hw
    have hmw : ((4 * Real.pi * σ : ℝ) : ℂ) * w ≠ 0 := mul_ne_zero h4πσ hw0
    have hcast : (4 : ℂ) * Real.pi * σ * w = ((4 * Real.pi * σ : ℝ) : ℂ) * w := by
      push_cast; ring
    rw [hcast, Complex.cpow_def_of_ne_zero hmw, ← Complex.exp_neg]
    congr 1
    ring
  have hlin : HasDerivAt (fun w : ℂ ↦ ((4 * Real.pi * σ : ℝ) : ℂ) * w)
      ((4 * Real.pi * σ : ℝ) : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul ((4 * Real.pi * σ : ℝ) : ℂ)
  have hlog : HasDerivAt (fun w : ℂ ↦ Complex.log (((4 * Real.pi * σ : ℝ) : ℂ) * w))
      (((4 * Real.pi * σ : ℝ) : ℂ) / (((4 * Real.pi * σ : ℝ) : ℂ) * z)) z :=
    hlin.clog hmul_slit
  have hpre_exp : HasDerivAt
      (fun w : ℂ ↦ Complex.exp (-((1 : ℂ) / 2) * Complex.log (((4 * Real.pi * σ : ℝ) : ℂ) * w)))
      (Complex.exp (-((1 : ℂ) / 2) * Complex.log (((4 * Real.pi * σ : ℝ) : ℂ) * z)) *
        (-((1 : ℂ) / 2) * (((4 * Real.pi * σ : ℝ) : ℂ) / (((4 * Real.pi * σ : ℝ) : ℂ) * z))))
      z := (hlog.const_mul (-((1 : ℂ) / 2))).cexp
  have hpre_at : Complex.exp (-((1 : ℂ) / 2) * Complex.log (((4 * Real.pi * σ : ℝ) : ℂ) * z)) =
      (((4 : ℂ) * Real.pi * σ * z) ^ ((1 : ℂ) / 2))⁻¹ :=
    (hpre_eq.self_of_nhds).symm
  have hpre : HasDerivAt (fun w : ℂ ↦ (((4 : ℂ) * Real.pi * σ * w) ^ ((1 : ℂ) / 2))⁻¹)
      ((((4 : ℂ) * Real.pi * σ * z) ^ ((1 : ℂ) / 2))⁻¹ * (-(1 / (2 * z)))) z := by
    have h1 := hpre_exp.congr_of_eventuallyEq hpre_eq
    convert h1 using 1
    rw [hpre_at]
    field_simp [h4πσ, hz0]
  -- Differentiate the exponential factor `exp(-y² / (4σw))`.
  have hden : HasDerivAt (fun w : ℂ ↦ 4 * (σ : ℂ) * w) (4 * (σ : ℂ)) z := by
    simpa using (hasDerivAt_id z).const_mul (4 * (σ : ℂ))
  have harg : HasDerivAt (fun w : ℂ ↦ -((y : ℂ) ^ 2) / (4 * (σ : ℂ) * w))
      ((y : ℂ) ^ 2 / (4 * (σ : ℂ) * z ^ 2)) z := by
    have hinv := hden.inv (mul_ne_zero h4σ hz0)
    have hmul := hinv.const_mul (-((y : ℂ) ^ 2))
    convert hmul using 1
    · ext w
      exact div_eq_mul_inv _ _
    · field_simp [h4σ, hz0]
  have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-((y : ℂ) ^ 2) / (4 * (σ : ℂ) * w)))
      (Complex.exp (-((y : ℂ) ^ 2) / (4 * (σ : ℂ) * z)) *
        ((y : ℂ) ^ 2 / (4 * (σ : ℂ) * z ^ 2))) z := harg.cexp
  -- Combine by the product rule.
  have hprod := hpre.mul hexp
  have heq : (fun w : ℂ ↦ nladDiffusionKernelComplex σ w y) =
      fun w : ℂ ↦ (((4 : ℂ) * Real.pi * σ * w) ^ ((1 : ℂ) / 2))⁻¹ *
        Complex.exp (-((y : ℂ) ^ 2) / (4 * (σ : ℂ) * w)) := by
    ext w
    rw [nladDiffusionKernelComplex_apply]
  rw [heq]
  convert hprod using 1
  rw [nladDiffusionKernelComplexDeriv, nladDiffusionKernelComplex_apply]
  ring

/-- Uniform integrable Gaussian majorant for `nladDiffusionKernelComplexDeriv σ w y` on a small
ball around `z₀` (`Re z₀ > 0`). -/
private theorem exists_ball_dominating_deriv {σ : ℝ} (hσ : 0 < σ) {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    ∃ r > 0, ∃ B : ℝ → ℝ, Integrable B volume ∧
      (∀ w ∈ Metric.ball z₀ r, 0 < w.re) ∧
      ∀ w ∈ Metric.ball z₀ r, ∀ y : ℝ, ‖nladDiffusionKernelComplexDeriv σ w y‖ ≤ B y := by
  have hz₀_norm : 0 < ‖z₀‖ := lt_of_lt_of_le hz₀ (Complex.re_le_norm z₀)
  let r : ℝ := min (z₀.re / 2) ‖z₀‖
  have hr : 0 < r := lt_min (half_pos hz₀) hz₀_norm
  have hball_bounds : ∀ w ∈ Metric.ball z₀ r,
      z₀.re / 2 < w.re ∧ z₀.re / 2 < ‖w‖ ∧ ‖w‖ < 2 * ‖z₀‖ := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hre_diff : |w.re - z₀.re| ≤ ‖w - z₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z₀)
    have hre : z₀.re / 2 < w.re := by
      have h1 : ‖w - z₀‖ < z₀.re / 2 := lt_of_lt_of_le hw (min_le_left _ _)
      have h2 := (abs_lt.mp (lt_of_le_of_lt hre_diff h1)).1
      linarith
    have hnorm_low : z₀.re / 2 < ‖w‖ := lt_of_lt_of_le hre (Complex.re_le_norm w)
    have hnorm_hi : ‖w‖ < 2 * ‖z₀‖ := by
      have h1 : ‖w - z₀‖ < ‖z₀‖ := lt_of_lt_of_le hw (min_le_right _ _)
      have htri : ‖w‖ ≤ ‖w - z₀‖ + ‖z₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (w - z₀) z₀
      linarith
    exact ⟨hre, hnorm_low, hnorm_hi⟩
  -- Decay rate `c = z₀.re / (32 σ ‖z₀‖²)` and uniform Gaussian majorant `C * exp(-(c/2) y²)`.
  let c : ℝ := z₀.re / (32 * σ * ‖z₀‖ ^ 2)
  have hc : 0 < c := by positivity
  let Mpre : ℝ := (2 * Real.pi * σ * z₀.re) ^ (-(1 : ℝ) / 2)
  let C₁ : ℝ := 1 / (σ * z₀.re ^ 2)
  let C₂ : ℝ := 1 / z₀.re
  let C : ℝ := Mpre * (C₁ * (2 / c) + C₂)
  refine ⟨r, hr, fun y ↦ C * Real.exp (-(c / 2) * y ^ 2),
    (integrable_exp_neg_mul_sq (half_pos hc)).const_mul C, ?_, ?_⟩
  · intro w hw
    linarith [(hball_bounds w hw).1]
  · intro w hw y
    obtain ⟨hw_re, hw_low, hw_hi⟩ := hball_bounds w hw
    have hw_re_pos : 0 < w.re := by linarith
    have hw_norm_pos : 0 < ‖w‖ := by linarith
    -- Bound the prefactor `‖y²/(4σw²) - 1/(2w)‖`.
    have hfac : ‖((y : ℂ) ^ 2 / (4 * (σ : ℂ) * w ^ 2)) - (1 / (2 * w))‖ ≤
        C₁ * y ^ 2 + C₂ := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg hσ.le]
        have hsq : z₀.re ^ 2 ≤ 4 * ‖w‖ ^ 2 := by nlinarith
        have hden : σ * z₀.re ^ 2 ≤ 4 * σ * ‖w‖ ^ 2 := by nlinarith
        calc
          y ^ 2 / (4 * σ * ‖w‖ ^ 2) ≤ y ^ 2 / (σ * z₀.re ^ 2) :=
            div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) hden
          _ = C₁ * y ^ 2 := by simp [C₁]; ring
      · rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat]
        have hden : z₀.re ≤ 2 * ‖w‖ := by linarith
        exact div_le_div_of_nonneg_left zero_le_one hz₀ hden
    -- Bound the kernel modulus `‖K_σ(w, y)‖`.
    have hK : ‖nladDiffusionKernelComplex σ w y‖ ≤ Mpre * Real.exp (-c * y ^ 2) := by
      rw [norm_nladDiffusionKernelComplex hσ w y]
      refine mul_le_mul ?_ ?_ (Real.exp_nonneg _) (by positivity)
      · have hbase : 2 * Real.pi * σ * z₀.re ≤ 4 * Real.pi * σ * ‖w‖ := by
          have : 0 < Real.pi * σ := by positivity
          nlinarith
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by norm_num)
      · refine Real.exp_le_exp.mpr ?_
        have hsq : ‖w‖ ^ 2 ≤ 4 * ‖z₀‖ ^ 2 := by nlinarith
        have hrate : c ≤ w.re / (4 * σ * ‖w‖ ^ 2) := by
          dsimp [c]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc
            z₀.re * (4 * σ * ‖w‖ ^ 2) ≤ z₀.re * (4 * σ * (4 * ‖z₀‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) hz₀.le
            _ = (z₀.re / 2) * (32 * σ * ‖z₀‖ ^ 2) := by ring
            _ ≤ w.re * (32 * σ * ‖z₀‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hw_re.le (by positivity)
        nlinarith [sq_nonneg y]
    -- Absorb `y²` into half the Gaussian decay using `x ≤ exp x`.
    have hy2_exp : y ^ 2 * Real.exp (-c * y ^ 2) ≤ (2 / c) * Real.exp (-(c / 2) * y ^ 2) := by
      have hexp_le : (c / 2) * y ^ 2 ≤ Real.exp ((c / 2) * y ^ 2) := by
        linarith [Real.add_one_le_exp ((c / 2) * y ^ 2)]
      have h1 : y ^ 2 ≤ (2 / c) * Real.exp ((c / 2) * y ^ 2) := by
        rw [show (2 / c) * Real.exp ((c / 2) * y ^ 2) =
            (c / 2)⁻¹ * Real.exp ((c / 2) * y ^ 2) by field_simp]
        rw [← div_eq_inv_mul, le_div_iff₀ (half_pos hc)]
        linarith
      calc
        y ^ 2 * Real.exp (-c * y ^ 2)
            ≤ (2 / c) * Real.exp ((c / 2) * y ^ 2) * Real.exp (-c * y ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
        _ = (2 / c) * (Real.exp ((c / 2) * y ^ 2) * Real.exp (-c * y ^ 2)) := by ring
        _ = (2 / c) * Real.exp (-(c / 2) * y ^ 2) := by
          rw [← Real.exp_add]
          congr 2
          ring
    have hexp_mono : Real.exp (-c * y ^ 2) ≤ Real.exp (-(c / 2) * y ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y])
    -- Combine bounds.
    rw [nladDiffusionKernelComplexDeriv, norm_mul]
    calc
      ‖((y : ℂ) ^ 2 / (4 * (σ : ℂ) * w ^ 2)) - (1 / (2 * w))‖ *
          ‖nladDiffusionKernelComplex σ w y‖
          ≤ (C₁ * y ^ 2 + C₂) * (Mpre * Real.exp (-c * y ^ 2)) :=
        mul_le_mul hfac hK (norm_nonneg _) (by positivity)
      _ = Mpre * (C₁ * (y ^ 2 * Real.exp (-c * y ^ 2)) + C₂ * Real.exp (-c * y ^ 2)) := by ring
      _ ≤ Mpre * (C₁ * ((2 / c) * Real.exp (-(c / 2) * y ^ 2)) +
            C₂ * Real.exp (-(c / 2) * y ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact mul_le_mul_of_nonneg_left hy2_exp (by positivity)
        · exact mul_le_mul_of_nonneg_left hexp_mono (by positivity)
      _ = C * Real.exp (-(c / 2) * y ^ 2) := by dsimp [C]; ring

/-- Complex differentiability of `nladDiffusionSemigroupComplexExt σ` at every `z₀` with
`0 < z₀.re` for `σ > 0`. -/
private theorem hasDerivAt_nladDiffusionSemigroupComplexExt {σ : ℝ≥0} (hσ : 0 < σ)
    {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    HasDerivAt (nladDiffusionSemigroupComplexExt σ)
      (complexConvolutionLp (nladDiffusionKernelComplexDeriv σ z₀)) z₀ := by
  have hσR : 0 < (σ : ℝ) := NNReal.coe_pos.mpr hσ
  obtain ⟨r, hr, B, hB_int, hball_re, hball_bound⟩ :=
    exists_ball_dominating_deriv hσR hz₀
  have hz₀_ball : z₀ ∈ Metric.ball z₀ r := Metric.mem_ball_self hr
  -- Integrability of the derivative kernel `K'(z₀, ·)`.
  have hK'_cont : Continuous (nladDiffusionKernelComplexDeriv σ z₀) := by
    refine Continuous.mul ?_ (continuous_nladDiffusionKernelComplex σ z₀)
    exact (((Complex.continuous_ofReal.pow 2).div_const _).sub continuous_const)
  have hK'_int : Integrable (nladDiffusionKernelComplexDeriv σ z₀) volume :=
    hB_int.mono' hK'_cont.aestronglyMeasurable
      (Eventually.of_forall (hball_bound z₀ hz₀_ball))
  -- Pointwise MVT bound on the difference quotient of the kernel in `Metric.ball z₀ r`.
  have hslope_bound : ∀ z ∈ Metric.ball z₀ r, z ≠ z₀ → ∀ y : ℝ,
      ‖(z - z₀)⁻¹ * (nladDiffusionKernelComplex σ z y - nladDiffusionKernelComplex σ z₀ y) -
        nladDiffusionKernelComplexDeriv σ z₀ y‖ ≤ 2 * B y := by
    intro z hz hne y
    have hmvt : ‖nladDiffusionKernelComplex σ z y - nladDiffusionKernelComplex σ z₀ y‖ ≤
        B y * ‖z - z₀‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun w hw ↦ (hasDerivAt_nladDiffusionKernelComplex hσR (hball_re w hw) y).hasDerivWithinAt)
        (fun w hw ↦ hball_bound w hw y) (convex_ball z₀ r) hz₀_ball hz
    have hdiv : ‖(z - z₀)⁻¹ *
        (nladDiffusionKernelComplex σ z y - nladDiffusionKernelComplex σ z₀ y)‖ ≤ B y := by
      rw [norm_mul, norm_inv]
      have hpos : 0 < ‖z - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      rw [← div_eq_inv_mul, div_le_iff₀ hpos]
      exact hmvt
    have h0 : ‖nladDiffusionKernelComplexDeriv σ z₀ y‖ ≤ B y := hball_bound z₀ hz₀_ball y
    calc
      ‖(z - z₀)⁻¹ * (nladDiffusionKernelComplex σ z y - nladDiffusionKernelComplex σ z₀ y) -
          nladDiffusionKernelComplexDeriv σ z₀ y‖
          ≤ ‖(z - z₀)⁻¹ *
              (nladDiffusionKernelComplex σ z y - nladDiffusionKernelComplex σ z₀ y)‖ +
            ‖nladDiffusionKernelComplexDeriv σ z₀ y‖ := norm_sub_le _ _
      _ ≤ B y + B y := add_le_add hdiv h0
      _ = 2 * B y := by ring
  -- Dominated convergence for the `L¹`-norm of the kernel difference quotient error.
  let F : ℂ → ℝ → ℝ := fun z y ↦
    ‖(z - z₀)⁻¹ * (nladDiffusionKernelComplex σ z y - nladDiffusionKernelComplex σ z₀ y) -
      nladDiffusionKernelComplexDeriv σ z₀ y‖
  have hmem_nhds : Metric.ball z₀ r \ {z₀} ∈ 𝓝[≠] z₀ := by
    simpa [Set.sdiff_eq, Set.inter_comm] using
      inter_mem_nhdsWithin ({z₀}ᶜ : Set ℂ) (Metric.ball_mem_nhds z₀ hr)
  have hF_tendsto : Tendsto (fun z ↦ ∫ y : ℝ, F z y) (𝓝[≠] z₀) (𝓝 0) := by
    have h0 : ∫ _ : ℝ, (0 : ℝ) = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ 2 * B y) ?_ ?_
      (hB_int.const_mul 2) ?_
    · filter_upwards [hmem_nhds] with z _
      refine (Continuous.norm ?_).aestronglyMeasurable
      exact (continuous_const.mul ((continuous_nladDiffusionKernelComplex σ z).sub
        (continuous_nladDiffusionKernelComplex σ z₀))).sub hK'_cont
    · filter_upwards [hmem_nhds] with z hz
      refine Eventually.of_forall fun y ↦ ?_
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hslope_bound z hz.1 hz.2 y
    · refine Eventually.of_forall fun y ↦ ?_
      have hd := (hasDerivAt_iff_tendsto_slope).mp
        (hasDerivAt_nladDiffusionKernelComplex hσR hz₀ y)
      have hsub := hd.sub_const (nladDiffusionKernelComplexDeriv σ z₀ y)
      rw [sub_self] at hsub
      simpa [F, slope_def_field, div_eq_inv_mul] using hsub.norm
  -- Conclude `HasDerivAt` in operator norm via Young's inequality.
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hF_tendsto
  filter_upwards [hmem_nhds] with z hz
  have hz_re : 0 < z.re := hball_re z hz.1
  have hK_z : Integrable (nladDiffusionKernelComplex σ z) volume :=
    integrable_nladDiffusionKernelComplex hσR hz_re
  have hK_z0 : Integrable (nladDiffusionKernelComplex σ z₀) volume :=
    integrable_nladDiffusionKernelComplex hσR hz₀
  have hExt_z : nladDiffusionSemigroupComplexExt σ z =
      complexConvolutionLp (nladDiffusionKernelComplex σ z) := by
    rw [nladDiffusionSemigroupComplexExt]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hσ, hz_re⟩ h
  have hExt_z0 : nladDiffusionSemigroupComplexExt σ z₀ =
      complexConvolutionLp (nladDiffusionKernelComplex σ z₀) := by
    rw [nladDiffusionSemigroupComplexExt]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hσ, hz₀⟩ h
  have hK_sub : Integrable (fun y ↦ nladDiffusionKernelComplex σ z y -
      nladDiffusionKernelComplex σ z₀ y) volume := hK_z.sub hK_z0
  have hK_smul : Integrable (fun y ↦ (z - z₀)⁻¹ *
      (nladDiffusionKernelComplex σ z y - nladDiffusionKernelComplex σ z₀ y)) volume :=
    hK_sub.const_mul (z - z₀)⁻¹
  have hslope_eq : slope (nladDiffusionSemigroupComplexExt σ) z₀ z -
      complexConvolutionLp (nladDiffusionKernelComplexDeriv σ z₀) =
      complexConvolutionLp (fun y ↦
        (z - z₀)⁻¹ * (nladDiffusionKernelComplex σ z y - nladDiffusionKernelComplex σ z₀ y) -
          nladDiffusionKernelComplexDeriv σ z₀ y) := by
    rw [slope_def_module, hExt_z, hExt_z0,
      ← complexConvolutionLp_sub hK_z hK_z0,
      ← complexConvolutionLp_smul (z - z₀)⁻¹ hK_sub,
      ← complexConvolutionLp_sub hK_smul hK'_int]
  rw [Real.norm_of_nonneg (norm_nonneg _), hslope_eq]
  exact norm_complexConvolutionLp_le _

/-- Holomorphicity of `nladDiffusionSemigroupComplexExt σ` on every open sector `Σ_α` with
`0 < α < π/2` (for `σ > 0`). -/
theorem differentiableOn_nladDiffusionSemigroupComplexExt {σ : ℝ≥0} (hσ : 0 < σ)
    {α : ℝ} (hα0 : 0 < α) (hα : α < Real.pi / 2) :
    DifferentiableOn ℂ (nladDiffusionSemigroupComplexExt σ) (Complex.openSector α) := by
  intro z hz
  have hzre : 0 < z.re := re_pos_of_mem_openSector hα0 hα hz
  exact (hasDerivAt_nladDiffusionSemigroupComplexExt hσ hzre).differentiableAt
    |>.differentiableWithinAt

/-! ### 5. Bounded Analytic and Analytic Semigroup Properties -/

/-- For every `σ > 0` and every `α ∈ (0, π/2)`, `nladDiffusionSemigroupComplexExt σ` is a bounded
analytic extension of `nladDiffusionSemigroupComplex σ` on the open sector `Σ_α`. -/
theorem isBoundedAnalyticExtension_nladDiffusionSemigroupComplex {σ : ℝ≥0} (hσ : 0 < σ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    (nladDiffusionSemigroupComplex σ).toStronglyContinuousSemigroup.IsBoundedAnalyticExtension
      (isComplexLinear_nladDiffusionSemigroupComplex σ) α
      (nladDiffusionSemigroupComplexExt σ) := by
  refine (StronglyContinuousSemigroup.isBoundedAnalyticExtension_iff _ _ _ _).mpr ?_
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  refine ⟨hα.1, differentiableOn_nladDiffusionSemigroupComplexExt hσ hα.1 hα.2,
    fun t ht ↦ nladDiffusionSemigroupComplexExt_ofReal hσ ht,
    (Real.cos α) ^ (-(1 : ℝ) / 2), Real.rpow_nonneg hcos_pos.le _,
    fun z hz ↦ norm_nladDiffusionSemigroupComplexExt_le_of_mem_openSector hσ hα.1 hα.2 hz⟩

/-- For every `σ > 0`, the complexified one-dimensional diffusion semigroup
`nladDiffusionSemigroupComplex σ` is a bounded analytic `C₀`-semigroup on `L¹(ℝ; ℂ)`. -/
theorem isBoundedAnalyticSemigroup_nladDiffusionSemigroupComplex {σ : ℝ≥0} (hσ : 0 < σ) :
    (nladDiffusionSemigroupComplex σ).toStronglyContinuousSemigroup.IsBoundedAnalyticSemigroup
      (isComplexLinear_nladDiffusionSemigroupComplex σ) := by
  have hα : Real.pi / 4 ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  exact StronglyContinuousSemigroup.isBoundedAnalyticSemigroup_of_isBoundedAnalyticExtension
    (isBoundedAnalyticExtension_nladDiffusionSemigroupComplex hσ hα)

/-- For every `σ > 0`, the complexified one-dimensional diffusion semigroup
`nladDiffusionSemigroupComplex σ` is an analytic (holomorphic) `C₀`-semigroup on `L¹(ℝ; ℂ)`. -/
theorem isAnalyticSemigroup_nladDiffusionSemigroupComplex {σ : ℝ≥0} (hσ : 0 < σ) :
    (nladDiffusionSemigroupComplex σ).toStronglyContinuousSemigroup.IsAnalyticSemigroup
      (isComplexLinear_nladDiffusionSemigroupComplex σ) :=
  (isBoundedAnalyticSemigroup_nladDiffusionSemigroupComplex hσ).isAnalyticSemigroup

end Papers.arxiv_2303_10061
