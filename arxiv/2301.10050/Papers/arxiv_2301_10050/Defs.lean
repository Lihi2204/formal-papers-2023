module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Rothermel, Thomas Schuster,
   "Development of a photothermal measurement model to determine layer thickness of
   multi-layered coating systems with unknown thermal properties", arXiv:2301.10050v1,
   https://arxiv.org/abs/2301.10050. Original paper Copyright (c) 2023 Dimitri Rothermel,
   Thomas Schuster, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties of any kind (Section 5 of CC BY 4.0; legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Thermophysical Parameters, Interfacial Reflection, and Unit-Disk Transfer

Formalization of the thermophysical material parameters, complex thermal wavenumber, interfacial
thermal reflection and transmission coefficients, and unit-disk / right-half-plane complex transfer
maps from Sections 1, 3.1, and 3.2 of Dimitri Rothermel and Thomas Schuster, *"Development of a
photothermal measurement model to determine layer thickness of multi-layered coating systems with
unknown thermal properties"* (`arXiv:2301.10050v1`):

1. **Thermophysical parameters and complex thermal wavenumber**:
   angular modulation frequency $\omega = 2\pi f$ (`angularFrequency`), thermal diffusivity
   $\alpha = k / c$ (`diffusivity`), thermal effusivity $e = \sqrt{k c}$ (`effusivity`), thermal
   diffusion length $\mu = \sqrt{2\alpha / \omega}$ (`diffusionLength`) with strict monotonicity in
   $\alpha$ and strict antitonicity in $\omega$, and complex thermal wavenumber
   $\sigma = (1 + i)\sqrt{\omega / (2\alpha)}$ (`waveNumber`).
2. **Interfacial transmission, reflection, and Möbius transfer**:
   thermal refraction index $b = \tilde{e} / e$ (`refractionIndex`), interfacial reflection
   $R = (1 - b)/(1 + b)$ (`reflectionCoeff`), transmission $T = 1 + R = 2/(1 + b)$
   (`transmissionCoeff`), unit-disk Möbius reflection `mobiusReflect` (via
   `TauCeti.Analysis.Complex.Conformal.Moebius`), right-half-plane transfer `surfaceTransfer`, and
   principal-argument polar decomposition.

## Main declarations

* `Papers.arxiv_2301_10050.angularFrequency`, `Papers.arxiv_2301_10050.diffusivity`,
  `Papers.arxiv_2301_10050.effusivity`, `Papers.arxiv_2301_10050.diffusionLength`,
  `Papers.arxiv_2301_10050.waveNumber`.
* `Papers.arxiv_2301_10050.refractionIndex`, `Papers.arxiv_2301_10050.reflectionCoeff`,
  `Papers.arxiv_2301_10050.transmissionCoeff`,
  `Papers.arxiv_2301_10050.reflection_zero_iff`,
  `Papers.arxiv_2301_10050.reflection_upward_eq_neg`,
  `Papers.arxiv_2301_10050.transmission_reciprocity`,
  `Papers.arxiv_2301_10050.abs_reflection_lt_one`.
* `Papers.arxiv_2301_10050.mobiusReflect`, `Papers.arxiv_2301_10050.surfaceTransfer`,
  `Papers.arxiv_2301_10050.norm_mobiusReflect_lt_one`,
  `Papers.arxiv_2301_10050.mobiusReflect_inj_on_unitBall`,
  `Papers.arxiv_2301_10050.mobiusReflect_eq_tsum`,
  `Papers.arxiv_2301_10050.re_surfaceTransfer_pos`,
  `Papers.arxiv_2301_10050.polar_eq_of_re_pos`.

## Source correspondence

* `thermography_multi_layers_arXiv.tex` (`arXiv:2301.10050v1`):
  - Section 1: positive material parameters $\alpha_i, e_i$.
  - Section 3.1: `angularFrequency`, `diffusivity`, `effusivity`,
    `diffusionLength`, `diffusionLength_strictMono_left`, `diffusionLength_strictAnti_right`,
    `waveNumber`.
  - Section 3.2: `refractionIndex`, `reflectionCoeff`, `transmissionCoeff`,
    `transmissionCoeff_eq_two_div`, `reflection_zero_iff`, `reflection_upward_eq_neg`,
    `transmission_reciprocity`, `abs_reflection_lt_one`, `mobiusReflect`, `surfaceTransfer`.

## Formalization Notes

None in Sections 1 and 3.2.
-/

public section

open Filter Topology

namespace Papers.arxiv_2301_10050

section MaterialParameters

/-- Angular modulation frequency $\omega = 2\pi f$ associated with linear excitation frequency
$f$. -/
noncomputable def angularFrequency (f : ℝ) : ℝ := 2 * Real.pi * f

/-- Definitional unfolding for `angularFrequency`. -/
theorem angularFrequency_def (f : ℝ) : angularFrequency f = 2 * Real.pi * f := by rfl

/-- Positivity of `angularFrequency` for positive frequency $f > 0$. -/
@[simp]
theorem angularFrequency_pos {f : ℝ} (hf : 0 < f) : 0 < angularFrequency f := by
  rw [angularFrequency_def]
  positivity

/-- Thermal diffusivity $\alpha = k / c$ of a homogeneous medium with thermal conductivity $k$ and
volumetric heat capacity $c$. -/
noncomputable def diffusivity (k c : ℝ) : ℝ := k / c

/-- Definitional unfolding for `diffusivity`. -/
theorem diffusivity_def (k c : ℝ) : diffusivity k c = k / c := by rfl

/-- Positivity of thermal diffusivity $\alpha = k / c$ for positive $k$ and $c$. -/
@[simp]
theorem diffusivity_pos {k c : ℝ} (hk : 0 < k) (hc : 0 < c) : 0 < diffusivity k c :=
  div_pos hk hc

/-- Non-vanishing of thermal diffusivity $\alpha = k / c$ for positive $k$ and $c$. -/
theorem diffusivity_ne_zero {k c : ℝ} (hk : 0 < k) (hc : 0 < c) : diffusivity k c ≠ 0 :=
  (diffusivity_pos hk hc).ne'

/-- Thermal effusivity $e = \sqrt{k c}$ characterizing interfacial thermal impedance. -/
noncomputable def effusivity (k c : ℝ) : ℝ := Real.sqrt (k * c)

/-- Definitional unfolding for `effusivity`. -/
theorem effusivity_def (k c : ℝ) : effusivity k c = Real.sqrt (k * c) := by rfl

/-- Positivity of thermal effusivity $e = \sqrt{k c}$ for positive $k$ and $c$. -/
@[simp]
theorem effusivity_pos {k c : ℝ} (hk : 0 < k) (hc : 0 < c) : 0 < effusivity k c :=
  Real.sqrt_pos.mpr (mul_pos hk hc)

/-- Non-vanishing of thermal effusivity $e = \sqrt{k c}$ for positive $k$ and $c$. -/
theorem effusivity_ne_zero {k c : ℝ} (hk : 0 < k) (hc : 0 < c) : effusivity k c ≠ 0 :=
  (effusivity_pos hk hc).ne'

/-- Algebraic identity $\sqrt{\alpha} / k = e^{-1}$ linking diffusivity $\alpha = k / c$ and
effusivity $e = \sqrt{k c}$ for $k, c > 0$. -/
theorem sqrt_diffusivity_div_eq_inv_effusivity {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    Real.sqrt (diffusivity k c) / k = (effusivity k c)⁻¹ := by
  rw [diffusivity_def, effusivity_def, Real.sqrt_div hk.le, Real.sqrt_mul hk.le, mul_inv]
  have hsk : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  calc
    Real.sqrt k / Real.sqrt c / k
        = Real.sqrt k / Real.sqrt c / (Real.sqrt k * Real.sqrt k) := by
            rw [Real.mul_self_sqrt hk.le]
    _ = (Real.sqrt k)⁻¹ * (Real.sqrt c)⁻¹ := by field_simp

/-- Thermal diffusion length $\mu = \sqrt{2\alpha / \omega}$ controlling the spatial penetration
depth of a thermal wave at diffusivity $\alpha$ and angular frequency $\omega$. -/
noncomputable def diffusionLength (α ω : ℝ) : ℝ := Real.sqrt (2 * α / ω)

/-- Definitional unfolding for `diffusionLength`. -/
theorem diffusionLength_def (α ω : ℝ) : diffusionLength α ω = Real.sqrt (2 * α / ω) := by rfl

/-- Positivity of `diffusionLength` for positive $\alpha$ and $\omega$. -/
@[simp]
theorem diffusionLength_pos {α ω : ℝ} (hα : 0 < α) (hω : 0 < ω) : 0 < diffusionLength α ω :=
  Real.sqrt_pos.mpr (by positivity)

/-- Non-vanishing of `diffusionLength` for positive $\alpha$ and $\omega$. -/
theorem diffusionLength_ne_zero {α ω : ℝ} (hα : 0 < α) (hω : 0 < ω) :
    diffusionLength α ω ≠ 0 :=
  (diffusionLength_pos hα hω).ne'

/-- Square of the thermal diffusion length: $\mu^2 = 2\alpha / \omega$. -/
theorem diffusionLength_sq {α ω : ℝ} (hα : 0 < α) (hω : 0 < ω) :
    diffusionLength α ω ^ 2 = 2 * α / ω :=
  Real.sq_sqrt (by positivity)

/-- Increasing thermal diffusivity strictly increases the thermal penetration depth $\mu$. -/
theorem diffusionLength_strictMono_left {α₁ α₂ ω : ℝ}
    (hα₁ : 0 ≤ α₁) (hω : 0 < ω) (h : α₁ < α₂) :
    diffusionLength α₁ ω < diffusionLength α₂ ω := by
  rw [diffusionLength_def, diffusionLength_def]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  exact div_lt_div_of_pos_right (by linarith) hω

/-- Decreasing the modulation frequency $\omega$ strictly increases the thermal penetration depth
$\mu = \sqrt{2\alpha / \omega}$. -/
theorem diffusionLength_strictAnti_right {α ω₁ ω₂ : ℝ}
    (hα : 0 < α) (hω₁ : 0 < ω₁) (h : ω₁ < ω₂) :
    diffusionLength α ω₂ < diffusionLength α ω₁ := by
  rw [diffusionLength_def, diffusionLength_def]
  have hω₂ : 0 < ω₂ := hω₁.trans h
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  exact div_lt_div_of_pos_left (by positivity) hω₁ h

/-- Complex thermal wavenumber $\sigma(\alpha, \omega) = (1 + i)\sqrt{\omega / (2\alpha)}$. -/
noncomputable def waveNumber (α ω : ℝ) : ℂ :=
  ((1 : ℂ) + Complex.I) * ((Real.sqrt (ω / (2 * α)) : ℝ) : ℂ)

/-- Definitional unfolding for `waveNumber`. -/
theorem waveNumber_def (α ω : ℝ) :
    waveNumber α ω = ((1 : ℂ) + Complex.I) * ((Real.sqrt (ω / (2 * α)) : ℝ) : ℂ) := by rfl

/-- Expression of the complex thermal wavenumber via the inverse diffusion length:
$\sigma(\alpha, \omega) = (1 + i) \mu(\alpha, \omega)^{-1}$. -/
theorem waveNumber_eq_inv_diffusionLength (α ω : ℝ) :
    waveNumber α ω = ((1 : ℂ) + Complex.I) * ((diffusionLength α ω : ℝ) : ℂ)⁻¹ := by
  rw [waveNumber_def, diffusionLength_def, ← Complex.ofReal_inv, ← Real.sqrt_inv, inv_div]

@[simp]
theorem waveNumber_re (α ω : ℝ) : (waveNumber α ω).re = Real.sqrt (ω / (2 * α)) := by
  simp [waveNumber_def]

@[simp]
theorem waveNumber_im (α ω : ℝ) : (waveNumber α ω).im = Real.sqrt (ω / (2 * α)) := by
  simp [waveNumber_def]

/-- Cartesian decomposition $\sigma = \mu^{-1} + i \mu^{-1}$ of the complex thermal wavenumber. -/
theorem waveNumber_eq_re_add_im (α ω : ℝ) :
    waveNumber α ω =
      (((diffusionLength α ω)⁻¹ : ℝ) : ℂ) + Complex.I * (((diffusionLength α ω)⁻¹ : ℝ) : ℂ) := by
  rw [waveNumber_eq_inv_diffusionLength, Complex.ofReal_inv]
  ring

/-- Dispersion identity $\sigma(\alpha, \omega)^2 = i \omega / \alpha$ for $\alpha, \omega > 0$. -/
theorem waveNumber_sq {α ω : ℝ} (hα : 0 < α) (hω : 0 < ω) :
    waveNumber α ω ^ 2 = Complex.I * (ω : ℂ) / (α : ℂ) := by
  rw [waveNumber_def, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  have hI : ((1 : ℂ) + Complex.I) ^ 2 = 2 * Complex.I := by ring_nf; simp
  rw [hI]
  push_cast
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  field_simp

/-- Non-vanishing of `waveNumber` for $\alpha, \omega > 0$. -/
theorem waveNumber_ne_zero {α ω : ℝ} (hα : 0 < α) (hω : 0 < ω) : waveNumber α ω ≠ 0 := by
  intro h
  have hre : (waveNumber α ω).re = 0 := by rw [h, Complex.zero_re]
  rw [waveNumber_re] at hre
  exact (Real.sqrt_pos.mpr (by positivity)).ne' hre

/-- Spatial scaling law $\sigma(\alpha, \omega) s = \sigma(\alpha / s^2, \omega)$ for $s > 0$. -/
theorem waveNumber_mul_scale {α ω s : ℝ} (hs : 0 < s) :
    waveNumber α ω * (s : ℂ) = waveNumber (α / s ^ 2) ω := by
  rw [waveNumber_def, waveNumber_def, mul_assoc, ← Complex.ofReal_mul]
  congr 2
  have hdiv : ω / (2 * (α / s ^ 2)) = s ^ 2 * (ω / (2 * α)) := by
    have hs2 : s ^ 2 ≠ 0 := (sq_pos_of_pos hs).ne'
    field_simp
  rw [hdiv, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le, mul_comm]

/-- Modulus of the round-trip slab propagation factor $\exp(-2\sigma L)$. -/
theorem norm_exp_neg_two_mul_waveNumber (α ω L : ℝ) :
    ‖Complex.exp (-2 * waveNumber α ω * (L : ℂ))‖ =
      Real.exp (-2 * Real.sqrt (ω / (2 * α)) * L) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

/-- Strict unit-disk damping $\|\exp(-2\sigma L)\| < 1$ for $\alpha, \omega, L > 0$. -/
theorem norm_exp_neg_two_mul_waveNumber_lt_one {α ω L : ℝ}
    (hα : 0 < α) (hω : 0 < ω) (hL : 0 < L) :
    ‖Complex.exp (-2 * waveNumber α ω * (L : ℂ))‖ < 1 := by
  rw [norm_exp_neg_two_mul_waveNumber, Real.exp_lt_one_iff]
  have hs : 0 < Real.sqrt (ω / (2 * α)) := Real.sqrt_pos.mpr (by positivity)
  nlinarith

/-- Thick-layer decay $\exp(-2\sigma L) \to 0$ as $L \to +\infty$ for $\alpha, \omega > 0$. -/
theorem tendsto_exp_neg_two_mul_waveNumber {α ω : ℝ} (hα : 0 < α) (hω : 0 < ω) :
    Tendsto (fun L : ℝ ↦ Complex.exp (-2 * waveNumber α ω * (L : ℂ))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_exp_neg_two_mul_waveNumber]
  have hrate : 0 < 2 * Real.sqrt (ω / (2 * α)) := by
    have hs : 0 < Real.sqrt (ω / (2 * α)) := Real.sqrt_pos.mpr (by positivity)
    linarith
  have hlin : Tendsto (fun L : ℝ ↦ -2 * Real.sqrt (ω / (2 * α)) * L) atTop atBot := by
    have hfn : (fun L : ℝ ↦ -2 * Real.sqrt (ω / (2 * α)) * L) =
        fun L : ℝ ↦ -(2 * Real.sqrt (ω / (2 * α)) * L) := by ext L; ring
    rw [hfn]
    exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hrate)
  exact Real.tendsto_exp_atBot.comp hlin

end MaterialParameters

section InterfacialAndTransfer

/-- Thermal refraction index $b = \tilde{e} / e$ characterizing interfacial thermal contrast from
medium $M$ (effusivity $e$) toward medium $\tilde{M}$ (effusivity $\tilde{e}$). -/
noncomputable def refractionIndex (e e' : ℝ) : ℝ := e' / e

/-- Definitional unfolding for `refractionIndex`. -/
theorem refractionIndex_def (e e' : ℝ) : refractionIndex e e' = e' / e := by rfl

/-- Interfacial thermal-wave reflection coefficient $R = (1 - b) / (1 + b)$. -/
noncomputable def reflectionCoeff (e e' : ℝ) : ℝ :=
  (1 - refractionIndex e e') / (1 + refractionIndex e e')

/-- Definitional unfolding for `reflectionCoeff`. -/
theorem reflectionCoeff_def (e e' : ℝ) :
    reflectionCoeff e e' = (1 - refractionIndex e e') / (1 + refractionIndex e e') := by rfl

/-- Symmetric quotient form $R(e, \tilde{e}) = (e - \tilde{e}) / (e + \tilde{e})$ for $e \neq 0$. -/
theorem reflectionCoeff_eq_div {e e' : ℝ} (he : e ≠ 0) :
    reflectionCoeff e e' = (e - e') / (e + e') := by
  rw [reflectionCoeff_def, refractionIndex_def]
  field_simp

/-- Zero-reflection characterization $R(e, \tilde{e}) = 0 \iff e = \tilde{e}$ for
$e, \tilde{e} > 0$, expressing that zero thermal contrast produces a transparent interface. -/
theorem reflection_zero_iff {e e' : ℝ} (he : 0 < e) (he' : 0 < e') :
    reflectionCoeff e e' = 0 ↔ e = e' := by
  rw [reflectionCoeff_eq_div he.ne', div_eq_zero_iff]
  have hsum : e + e' ≠ 0 := (add_pos he he').ne'
  simp [hsum, sub_eq_zero]

/-- Antisymmetry $R(\tilde{e}, e) = -R(e, \tilde{e})$ under propagation direction reversal. -/
theorem reflection_upward_eq_neg {e e' : ℝ} (he : e ≠ 0) (he' : e' ≠ 0) :
    reflectionCoeff e' e = -reflectionCoeff e e' := by
  rw [reflectionCoeff_eq_div he', reflectionCoeff_eq_div he]
  ring

/-- Vanishing of reflection at a matched interface $e = \tilde{e} \neq 0$. -/
theorem reflectionCoeff_self {e : ℝ} (he : e ≠ 0) : reflectionCoeff e e = 0 := by
  rw [reflectionCoeff_eq_div he, sub_self, zero_div]

/-- Strict sub-unitary bound $|R(e, \tilde{e})| < 1$ for positive effusivities
$e, \tilde{e} > 0$. -/
theorem abs_reflection_lt_one {e e' : ℝ} (he : 0 < e) (he' : 0 < e') :
    |reflectionCoeff e e'| < 1 := by
  rw [reflectionCoeff_eq_div he.ne', abs_div, abs_of_pos (add_pos he he'),
    div_lt_one (add_pos he he'), abs_sub_lt_iff]
  constructor <;> linarith

/-- Scale invariance $R(s e, s \tilde{e}) = R(e, \tilde{e})$ for $s \neq 0$. -/
theorem reflectionCoeff_scale {s e e' : ℝ} (hs : s ≠ 0) :
    reflectionCoeff (s * e) (s * e') = reflectionCoeff e e' := by
  rw [reflectionCoeff_def, reflectionCoeff_def, refractionIndex_def, refractionIndex_def,
    mul_div_mul_left e' e hs]

/-- Strict monotonicity of $R(e, \tilde{e})$ in the first effusivity $e > 0$. -/
theorem reflectionCoeff_strictMono_left {e₁ e₂ e' : ℝ}
    (he₁ : 0 < e₁) (he' : 0 < e') (h : e₁ < e₂) :
    reflectionCoeff e₁ e' < reflectionCoeff e₂ e' := by
  have he₂ : 0 < e₂ := he₁.trans h
  rw [reflectionCoeff_eq_div he₁.ne', reflectionCoeff_eq_div he₂.ne', ← sub_pos]
  have hdiff : (e₂ - e') / (e₂ + e') - (e₁ - e') / (e₁ + e') =
      2 * e' * (e₂ - e₁) / ((e₂ + e') * (e₁ + e')) := by
    have h1 : e₂ + e' ≠ 0 := (add_pos he₂ he').ne'
    have h2 : e₁ + e' ≠ 0 := (add_pos he₁ he').ne'
    field_simp; ring
  rw [hdiff]
  exact div_pos (mul_pos (mul_pos two_pos he') (sub_pos.mpr h))
    (mul_pos (add_pos he₂ he') (add_pos he₁ he'))

/-- Strict antitonicity of $R(e, \tilde{e})$ in the second effusivity $\tilde{e} > 0$. -/
theorem reflectionCoeff_strictAnti_right {e e₁' e₂' : ℝ}
    (he : 0 < e) (he₁' : 0 < e₁') (h : e₁' < e₂') :
    reflectionCoeff e e₂' < reflectionCoeff e e₁' := by
  have he₂' : 0 < e₂' := he₁'.trans h
  rw [reflectionCoeff_eq_div he.ne', reflectionCoeff_eq_div he.ne', ← sub_pos]
  have hdiff : (e - e₁') / (e + e₁') - (e - e₂') / (e + e₂') =
      2 * e * (e₂' - e₁') / ((e + e₁') * (e + e₂')) := by
    have h1 : e + e₁' ≠ 0 := (add_pos he he₁').ne'
    have h2 : e + e₂' ≠ 0 := (add_pos he he₂').ne'
    field_simp; ring
  rw [hdiff]
  exact div_pos (mul_pos (mul_pos two_pos he) (sub_pos.mpr h))
    (mul_pos (add_pos he he₁') (add_pos he he₂'))

/-- Interfacial thermal-wave transmission coefficient $T = 1 + R$. -/
noncomputable def transmissionCoeff (e e' : ℝ) : ℝ := 1 + reflectionCoeff e e'

/-- Definitional unfolding for `transmissionCoeff`. -/
theorem transmissionCoeff_def (e e' : ℝ) :
    transmissionCoeff e e' = 1 + reflectionCoeff e e' := by rfl

/-- Refraction-index quotient form $T = 2 / (1 + b)$ for $e, \tilde{e} > 0$. -/
theorem transmissionCoeff_eq_two_div {e e' : ℝ} (he : 0 < e) (he' : 0 < e') :
    transmissionCoeff e e' = 2 / (1 + refractionIndex e e') := by
  rw [transmissionCoeff_def, reflectionCoeff_def]
  have hb : 1 + refractionIndex e e' ≠ 0 := by rw [refractionIndex_def]; positivity
  field_simp; ring

/-- Symmetric quotient form $T(e, \tilde{e}) = 2 e / (e + \tilde{e})$ for $e, \tilde{e} > 0$. -/
theorem transmissionCoeff_eq_div {e e' : ℝ} (he : 0 < e) (he' : 0 < e') :
    transmissionCoeff e e' = (2 * e) / (e + e') := by
  rw [transmissionCoeff_def, reflectionCoeff_eq_div he.ne']
  have hsum : e + e' ≠ 0 := (add_pos he he').ne'
  field_simp; ring

/-- Stokes transmission reciprocity $T(e, \tilde{e}) T(\tilde{e}, e) = 1 - R(e, \tilde{e})^2$. -/
theorem transmission_reciprocity {e e' : ℝ} (he : e ≠ 0) (he' : e' ≠ 0) :
    transmissionCoeff e e' * transmissionCoeff e' e = 1 - reflectionCoeff e e' ^ 2 := by
  rw [transmissionCoeff_def, transmissionCoeff_def, reflection_upward_eq_neg he he']
  ring

/-- Strict positivity $T(e, \tilde{e}) > 0$ for $e, \tilde{e} > 0$. -/
theorem transmissionCoeff_pos {e e' : ℝ} (he : 0 < e) (he' : 0 < e') :
    0 < transmissionCoeff e e' := by
  rw [transmissionCoeff_eq_div he he']
  positivity

/-- Scale invariance $T(s e, s \tilde{e}) = T(e, \tilde{e})$ for $s \neq 0$. -/
theorem transmissionCoeff_scale {s e e' : ℝ} (hs : s ≠ 0) :
    transmissionCoeff (s * e) (s * e') = transmissionCoeff e e' := by
  rw [transmissionCoeff_def, transmissionCoeff_def, reflectionCoeff_scale hs]

/-- Unit-disk Möbius reflection transformation $M_r(z) = \frac{r + z}{1 + r z}$ governing
effective reflection across a slab with front reflection $r \in \mathbb{R}$ and subsurface
feedback $z \in \mathbb{C}$. -/
noncomputable def mobiusReflect (r : ℝ) (z : ℂ) : ℂ := ((r : ℂ) + z) / (1 + (r : ℂ) * z)

/-- Definitional unfolding for `mobiusReflect`. -/
theorem mobiusReflect_def (r : ℝ) (z : ℂ) :
    mobiusReflect r z = ((r : ℂ) + z) / (1 + (r : ℂ) * z) := by rfl

@[simp]
theorem mobiusReflect_zero (r : ℝ) : mobiusReflect r 0 = (r : ℂ) := by
  simp [mobiusReflect_def]

private lemma mobiusReflect_eq_unitDiscFormula (r : ℝ) (z : ℂ) :
    mobiusReflect r z = (z - -(r : ℂ)) / (1 - (starRingEnd ℂ) (-(r : ℂ)) * z) := by
  rw [mobiusReflect_def, map_neg, Complex.conj_ofReal]
  ring

/-- Non-vanishing of the Möbius denominator $1 + r z \neq 0$ for $|r| < 1$ and $\|z\| < 1$. -/
theorem one_add_mul_ne_zero_of_lt_one {r : ℝ} {z : ℂ} (hr : |r| < 1) (hz : ‖z‖ < 1) :
    1 + (r : ℂ) * z ≠ 0 := by
  intro h
  have hnorm : ‖(r : ℂ) * z‖ = 1 := by
    have hmul : (r : ℂ) * z = -1 := eq_neg_of_add_eq_zero_right h
    rw [hmul, norm_neg, norm_one]
  have hlt : ‖(r : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real]
    calc
      |r| * ‖z‖ ≤ |r| * 1 := mul_le_mul_of_nonneg_left hz.le (abs_nonneg r)
      _ = |r| := mul_one |r|
      _ < 1 := hr
  exact hlt.ne hnorm

/-- Strict unit-disk contraction $\|M_r(z)\| < 1$ for $|r| < 1$ and $\|z\| < 1$, proved via the
unit-disk Möbius automorphism in `TauCeti.Analysis.Complex.Conformal.Moebius`. -/
theorem norm_mobiusReflect_lt_one {r : ℝ} {z : ℂ} (hr : |r| < 1) (hz : ‖z‖ < 1) :
    ‖mobiusReflect r z‖ < 1 := by
  have ha : ‖-(r : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hr
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball] using hz
  have hmem := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha hz_ball
  dsimp only at hmem
  rw [← mobiusReflect_eq_unitDiscFormula] at hmem
  simpa [Metric.mem_ball] using hmem

/-- Injectivity of `mobiusReflect r` on the open complex unit disk $\|z\| < 1$ for $|r| < 1$,
proved via `TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one`. -/
theorem mobiusReflect_inj_on_unitBall {r : ℝ} {z z' : ℂ}
    (hr : |r| < 1) (hz : ‖z‖ < 1) (hz' : ‖z'‖ < 1)
    (heq : mobiusReflect r z = mobiusReflect r z') : z = z' := by
  have ha : ‖-(r : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hr
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball] using hz
  have hz'_ball : z' ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball] using hz'
  have hinj := (TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha).injOn
  apply hinj hz_ball hz'_ball
  simpa only [← mobiusReflect_eq_unitDiscFormula] using heq

/-- Multiple-reflection geometric series expansion
$M_r(z) = r + (1 - r^2) \sum_{n=0}^{\infty} (-r)^n z^{n+1}$ for $|r| < 1$ and $\|z\| < 1$. -/
theorem mobiusReflect_eq_tsum {r : ℝ} {z : ℂ} (hr : |r| < 1) (hz : ‖z‖ < 1) :
    mobiusReflect r z =
      (r : ℂ) + (1 - (r : ℂ) ^ 2) * ∑' n : ℕ, (-(r : ℂ)) ^ n * z ^ (n + 1) := by
  have hw_norm : ‖-(r : ℂ) * z‖ < 1 := by
    rw [norm_mul, norm_neg, Complex.norm_real]
    calc
      |r| * ‖z‖ ≤ |r| * 1 := mul_le_mul_of_nonneg_left hz.le (abs_nonneg r)
      _ = |r| := mul_one |r|
      _ < 1 := hr
  have hgeom : ∑' n : ℕ, (-(r : ℂ) * z) ^ n = (1 + (r : ℂ) * z)⁻¹ := by
    rw [tsum_geometric_of_norm_lt_one hw_norm]
    congr 1; ring
  have hterm : (fun n : ℕ ↦ (-(r : ℂ)) ^ n * z ^ (n + 1)) =
      fun n : ℕ ↦ z * (-(r : ℂ) * z) ^ n := by ext n; ring
  rw [hterm, tsum_mul_left, hgeom, mobiusReflect_def]
  have hne : 1 + (r : ℂ) * z ≠ 0 := one_add_mul_ne_zero_of_lt_one hr hz
  field_simp; ring

/-- Normalized surface temperature transfer factor $H(r_0, w) = \frac{1 + w}{1 - r_0 w}$. -/
noncomputable def surfaceTransfer (r₀ : ℝ) (w : ℂ) : ℂ := (1 + w) / (1 - (r₀ : ℂ) * w)

/-- Definitional unfolding for `surfaceTransfer`. -/
theorem surfaceTransfer_def (r₀ : ℝ) (w : ℂ) :
    surfaceTransfer r₀ w = (1 + w) / (1 - (r₀ : ℂ) * w) := by rfl

@[simp]
theorem surfaceTransfer_zero (r₀ : ℝ) : surfaceTransfer r₀ 0 = 1 := by
  simp [surfaceTransfer_def]

/-- Non-vanishing of $1 - r_0 w$ whenever $|r_0| \le 1$ and $\|w\| < 1$. -/
theorem one_sub_mul_ne_zero_of_le_one {r₀ : ℝ} {w : ℂ} (hr₀ : |r₀| ≤ 1) (hw : ‖w‖ < 1) :
    1 - (r₀ : ℂ) * w ≠ 0 := by
  intro h
  have hnorm : ‖(r₀ : ℂ) * w‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
  have hlt : ‖(r₀ : ℂ) * w‖ < 1 := by
    rw [norm_mul, Complex.norm_real]
    calc
      |r₀| * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hr₀ (norm_nonneg w)
      _ = ‖w‖ := one_mul ‖w‖
      _ < 1 := hw
  exact hlt.ne hnorm

/-- Non-vanishing of $1 - r_0 w$ whenever $|r_0| < 1$ and $\|w\| < 1$. -/
theorem one_sub_mul_ne_zero_of_lt_one {r₀ : ℝ} {w : ℂ} (hr₀ : |r₀| < 1) (hw : ‖w‖ < 1) :
    1 - (r₀ : ℂ) * w ≠ 0 :=
  one_sub_mul_ne_zero_of_le_one hr₀.le hw

/-- Strict right-half-plane positivity $\mathrm{Re}(H(r_0, w)) > 0$ for $|r_0| \le 1$ and
$\|w\| < 1$. -/
theorem re_surfaceTransfer_pos_of_le_one {r₀ : ℝ} {w : ℂ} (hr₀ : |r₀| ≤ 1) (hw : ‖w‖ < 1) :
    0 < (surfaceTransfer r₀ w).re := by
  have hne : 1 - (r₀ : ℂ) * w ≠ 0 := one_sub_mul_ne_zero_of_le_one hr₀ hw
  rw [surfaceTransfer_def, Complex.div_re, ← add_div]
  have hnsq : 0 < Complex.normSq (1 - (r₀ : ℂ) * w) := Complex.normSq_pos.mpr hne
  have hnum : (1 + w).re * (1 - (r₀ : ℂ) * w).re + (1 + w).im * (1 - (r₀ : ℂ) * w).im =
      1 - r₀ * ‖w‖ ^ 2 + (1 - r₀) * w.re := by
    simp only [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.one_im, zero_add,
      Complex.sub_im, Complex.mul_im, add_zero]
    ring
  have hr₀_le : r₀ ≤ 1 := (abs_le.mp hr₀).2
  have hr₀_ge : -1 ≤ r₀ := (abs_le.mp hr₀).1
  have h1r₀ : 0 ≤ 1 - r₀ := sub_nonneg.mpr hr₀_le
  have hw_re : -‖w‖ ≤ w.re := (neg_le_neg (Complex.abs_re_le_norm w)).trans (neg_abs_le w.re)
  have hterm : -(1 - r₀) * ‖w‖ ≤ (1 - r₀) * w.re := by
    have := mul_le_mul_of_nonneg_left hw_re h1r₀
    linarith
  have hfac : 1 - r₀ * ‖w‖ ^ 2 + (1 - r₀) * w.re ≥ (1 - ‖w‖) * (1 + r₀ * ‖w‖) := by linarith
  have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr hw
  have h1rw : 0 < 1 + r₀ * ‖w‖ := by
    have hw_nn : 0 ≤ ‖w‖ := norm_nonneg w
    have hle : -‖w‖ ≤ r₀ * ‖w‖ := by nlinarith
    linarith
  rw [hnum]
  exact div_pos (lt_of_lt_of_le (mul_pos h1w h1rw) hfac) hnsq

/-- Strict right-half-plane positivity $\mathrm{Re}(H(r_0, w)) > 0$ for $|r_0| < 1$ and
$\|w\| < 1$. -/
theorem re_surfaceTransfer_pos {r₀ : ℝ} {w : ℂ} (hr₀ : |r₀| < 1) (hw : ‖w‖ < 1) :
    0 < (surfaceTransfer r₀ w).re :=
  re_surfaceTransfer_pos_of_le_one hr₀.le hw

/-- Principal argument identity $\arg(z) = \arctan(\mathrm{Im}(z) / \mathrm{Re}(z))$ on the open
right half-plane $\mathrm{Re}(z) > 0$. -/
theorem arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have habs : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have hlt := abs_lt.mp habs
  rw [← Complex.tan_arg z, Real.arctan_tan hlt.1 hlt.2]

/-- Polar decomposition $z = \|z\| \exp\bigl(i \arctan(\mathrm{Im}(z) / \mathrm{Re}(z))\bigr)$ on
the open right half-plane $\mathrm{Re}(z) > 0$. -/
theorem polar_eq_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z = (‖z‖ : ℂ) * Complex.exp ((Real.arctan (z.im / z.re) : ℝ) * Complex.I) := by
  rw [← arg_eq_arctan_of_re_pos hz, Complex.norm_mul_exp_arg_mul_I]

end InterfacialAndTransfer

end Papers.arxiv_2301_10050
