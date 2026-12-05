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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2301_10050.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semi-Infinite Medium Thermal Wave Generation

Formalization of the one-dimensional time-harmonic heat diffusion boundary-value problem in a
homogeneous semi-infinite medium from Section 3.1 (`\label{wavegeneration}`,
`\eqref{eq1}`–`\eqref{phaseshift}`) of Dimitri Rothermel and Thomas Schuster, *"Development of a
photothermal measurement model to determine layer thickness of multi-layered coating systems with
unknown thermal properties"* (`arXiv:2301.10050v1`):

* Complex AC temperature phasor `semiInfinitePhasor`, complex time-harmonic thermal wave
  `semiInfiniteComplexWave`, and physical real-valued AC temperature field `semiInfiniteTemp`.
* Spatial Helmholtz diffusion ODE `semiInfinitePhasor_helmholtz` and 1D Fourier heat diffusion PDE
  `semiInfinite_heatEq`.
* AC conduction surface flux boundary condition `semiInfinite_boundaryFlux` and full periodic
  DC+AC surface flux boundary condition `semiInfinite_totalSurfaceFlux`.
* Far-field spatial decay `semiInfinite_tendsto_zero`, damped polar representations
  `semiInfiniteComplexWave_polarForm` and `semiInfinite_polarForm`, and progressive phase shift
  `progressivePhaseShift` (`-45°` at $x = 0$).

## Main declarations

* `Papers.arxiv_2301_10050.semiInfinitePhasor`,
  `Papers.arxiv_2301_10050.semiInfiniteComplexWave`,
  `Papers.arxiv_2301_10050.semiInfiniteTemp`.
* `Papers.arxiv_2301_10050.semiInfinitePhasor_helmholtz`,
  `Papers.arxiv_2301_10050.semiInfinite_heatEq`,
  `Papers.arxiv_2301_10050.semiInfinite_boundaryFlux`,
  `Papers.arxiv_2301_10050.semiInfinite_totalSurfaceFlux`,
  `Papers.arxiv_2301_10050.semiInfinite_tendsto_zero`.
* `Papers.arxiv_2301_10050.semiInfiniteComplexWave_polarForm`,
  `Papers.arxiv_2301_10050.semiInfinite_polarForm`,
  `Papers.arxiv_2301_10050.progressivePhaseShift`,
  `Papers.arxiv_2301_10050.progressivePhaseShift_zero`.

## Source correspondence

* `thermography_multi_layers_arXiv.tex` (`arXiv:2301.10050v1`):
  - Section 3.1 (`\label{wavegeneration}`, `\eqref{eq1}`–`\eqref{phaseshift}`):
    `semiInfinitePhasor`, `semiInfiniteComplexWave`, `semiInfiniteComplexWave_eq_exp`,
    `semiInfiniteTemp`, `semiInfinitePhasor_helmholtz`, `semiInfinite_heatEq`,
    `semiInfinite_boundaryFlux`, `semiInfinite_totalSurfaceFlux`, `semiInfinite_tendsto_zero`,
    `semiInfiniteComplexWave_polarForm`, `semiInfinite_polarForm`, `progressivePhaseShift`,
    `progressivePhaseShift_zero`.

## Formalization Notes

None in Section 3.1.
-/

public section

open Filter Topology

namespace Papers.arxiv_2301_10050

/-- Complex AC temperature phasor
$\hat{T}_{\mathrm{ac}}(x) = \frac{Q_0}{2 k \sigma} \exp(-\sigma x)$ in a homogeneous semi-infinite
medium ($x \ge 0$) under modulated surface heating $\frac{Q_0}{2}[1 + \cos(\omega t)]$. -/
noncomputable def semiInfinitePhasor (Q₀ k c ω x : ℝ) : ℂ :=
  ((Q₀ : ℂ) / (2 * (k : ℂ) * waveNumber (diffusivity k c) ω)) *
    Complex.exp (-waveNumber (diffusivity k c) ω * (x : ℂ))

/-- Definitional unfolding for `semiInfinitePhasor`. -/
theorem semiInfinitePhasor_def (Q₀ k c ω x : ℝ) :
    semiInfinitePhasor Q₀ k c ω x =
      ((Q₀ : ℂ) / (2 * (k : ℂ) * waveNumber (diffusivity k c) ω)) *
        Complex.exp (-waveNumber (diffusivity k c) ω * (x : ℂ)) := by rfl

/-- Complex time-harmonic thermal wave
$T_{\mathbb{C}}(x, t) = \frac{Q_0}{2 k \sigma} \exp(-\sigma x + i \omega t)$ in a homogeneous
semi-infinite medium. -/
noncomputable def semiInfiniteComplexWave (Q₀ k c ω x t : ℝ) : ℂ :=
  semiInfinitePhasor Q₀ k c ω x * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))

/-- Definitional unfolding for `semiInfiniteComplexWave`. -/
theorem semiInfiniteComplexWave_def (Q₀ k c ω x t : ℝ) :
    semiInfiniteComplexWave Q₀ k c ω x t =
      semiInfinitePhasor Q₀ k c ω x * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by rfl

/-- Combined exponential representation
$T_{\mathbb{C}}(x, t) = \frac{Q_0}{2 k \sigma} \exp(-\sigma x + i\omega t)$. -/
theorem semiInfiniteComplexWave_eq_exp (Q₀ k c ω x t : ℝ) :
    semiInfiniteComplexWave Q₀ k c ω x t =
      ((Q₀ : ℂ) / (2 * (k : ℂ) * waveNumber (diffusivity k c) ω)) *
        Complex.exp (-waveNumber (diffusivity k c) ω * (x : ℂ) +
          Complex.I * (ω : ℂ) * (t : ℂ)) := by
  rw [semiInfiniteComplexWave_def, semiInfinitePhasor_def, mul_assoc, ← Complex.exp_add]

/-- Physical real-valued AC temperature field
$T_{\mathrm{ac}}(x, t) = \mathrm{Re}[\hat{T}_{\mathrm{ac}}(x)\exp(i\omega t)]$. -/
noncomputable def semiInfiniteTemp (Q₀ k c ω x t : ℝ) : ℝ :=
  (semiInfiniteComplexWave Q₀ k c ω x t).re

/-- Definitional unfolding for `semiInfiniteTemp`. -/
theorem semiInfiniteTemp_def (Q₀ k c ω x t : ℝ) :
    semiInfiniteTemp Q₀ k c ω x t = (semiInfiniteComplexWave Q₀ k c ω x t).re := by rfl

/-- Spatial derivative of `semiInfinitePhasor`:
$\frac{d \hat{T}_{\mathrm{ac}}}{dx}(x) = -\sigma \hat{T}_{\mathrm{ac}}(x)$. -/
theorem hasDerivAt_semiInfinitePhasor (Q₀ k c ω x : ℝ) :
    HasDerivAt (semiInfinitePhasor Q₀ k c ω)
      (-waveNumber (diffusivity k c) ω * semiInfinitePhasor Q₀ k c ω x) x := by
  let σ : ℂ := waveNumber (diffusivity k c) ω
  let A : ℂ := (Q₀ : ℂ) / (2 * (k : ℂ) * σ)
  have hx : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℂ) x := (hasDerivAt_id x).ofReal_comp
  have harg : HasDerivAt (fun y : ℝ ↦ -σ * (y : ℂ)) (-σ) x := by simpa using hx.const_mul (-σ)
  have hexp : HasDerivAt (fun y : ℝ ↦ Complex.exp (-σ * (y : ℂ)))
      (Complex.exp (-σ * (x : ℂ)) * (-σ)) x := harg.cexp
  have hfull : HasDerivAt (fun y : ℝ ↦ A * Complex.exp (-σ * (y : ℂ)))
      (A * (Complex.exp (-σ * (x : ℂ)) * (-σ))) x := hexp.const_mul A
  have hfun : (fun y : ℝ ↦ A * Complex.exp (-σ * (y : ℂ))) = semiInfinitePhasor Q₀ k c ω := by
    ext y; rfl
  have hval : A * (Complex.exp (-σ * (x : ℂ)) * (-σ)) =
      -waveNumber (diffusivity k c) ω * semiInfinitePhasor Q₀ k c ω x := by
    simp only [semiInfinitePhasor_def, σ, A]
    ring
  rw [hfun, hval] at hfull
  exact hfull

/-- Spatial Helmholtz diffusion ODE
$\frac{d^2 \hat{T}_{\mathrm{ac}}}{dx^2}(x) - \frac{i\omega}{\alpha} \hat{T}_{\mathrm{ac}}(x) = 0$
satisfied by `semiInfinitePhasor`. -/
theorem semiInfinitePhasor_helmholtz {Q₀ k c ω x : ℝ} (hk : 0 < k) (hc : 0 < c) (hω : 0 < ω) :
    deriv (deriv (semiInfinitePhasor Q₀ k c ω)) x -
      (Complex.I * (ω : ℂ) / ((diffusivity k c : ℝ) : ℂ)) * semiInfinitePhasor Q₀ k c ω x = 0 := by
  set σ : ℂ := waveNumber (diffusivity k c) ω
  have hfirst : deriv (semiInfinitePhasor Q₀ k c ω) =
      fun y : ℝ ↦ -σ * semiInfinitePhasor Q₀ k c ω y := by
    ext y
    exact (hasDerivAt_semiInfinitePhasor Q₀ k c ω y).deriv
  have hsecond : HasDerivAt (fun y : ℝ ↦ -σ * semiInfinitePhasor Q₀ k c ω y)
      (-σ * (-σ * semiInfinitePhasor Q₀ k c ω x)) x :=
    (hasDerivAt_semiInfinitePhasor Q₀ k c ω x).const_mul (-σ)
  rw [hfirst, hsecond.deriv]
  have hsq : σ ^ 2 = Complex.I * (ω : ℂ) / ((diffusivity k c : ℝ) : ℂ) :=
    waveNumber_sq (diffusivity_pos hk hc) hω
  calc
    -σ * (-σ * semiInfinitePhasor Q₀ k c ω x) -
        (Complex.I * (ω : ℂ) / ((diffusivity k c : ℝ) : ℂ)) * semiInfinitePhasor Q₀ k c ω x
        = (σ ^ 2 - Complex.I * (ω : ℂ) / ((diffusivity k c : ℝ) : ℂ)) *
            semiInfinitePhasor Q₀ k c ω x := by ring
    _ = 0 := by rw [hsq, sub_self, zero_mul]

private lemma hasDerivAt_semiInfiniteTemp_time (Q₀ k c ω x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ semiInfiniteTemp Q₀ k c ω x s)
      ((Complex.I * (ω : ℂ) * semiInfinitePhasor Q₀ k c ω x *
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))).re) t := by
  have ht : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := (hasDerivAt_id t).ofReal_comp
  have harg : HasDerivAt (fun s : ℝ ↦ Complex.I * (ω : ℂ) * (s : ℂ))
      (Complex.I * (ω : ℂ)) t := by simpa using ht.const_mul (Complex.I * (ω : ℂ))
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)))
      (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (Complex.I * (ω : ℂ))) t := harg.cexp
  have hprod : HasDerivAt (fun s : ℝ ↦ semiInfiniteComplexWave Q₀ k c ω x s)
      (semiInfinitePhasor Q₀ k c ω x *
        (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (Complex.I * (ω : ℂ)))) t :=
    hexp.const_mul (semiInfinitePhasor Q₀ k c ω x)
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hprod
  have hval : Complex.reCLM (semiInfinitePhasor Q₀ k c ω x *
      (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (Complex.I * (ω : ℂ)))) =
      (Complex.I * (ω : ℂ) * semiInfinitePhasor Q₀ k c ω x *
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))).re := by
    change (semiInfinitePhasor Q₀ k c ω x *
      (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (Complex.I * (ω : ℂ)))).re = _
    congr 1; ring
  rw [hval] at hre
  exact hre

private lemma hasDerivAt_semiInfiniteTemp_space (Q₀ k c ω y t : ℝ) :
    HasDerivAt (fun z : ℝ ↦ semiInfiniteTemp Q₀ k c ω z t)
      ((-waveNumber (diffusivity k c) ω * semiInfinitePhasor Q₀ k c ω y *
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))).re) y := by
  have hp := hasDerivAt_semiInfinitePhasor Q₀ k c ω y
  have hprod := hp.mul_const (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hprod

/-- Exact satisfaction of the 1D Fourier heat diffusion equation
$\frac{\partial^2 T_{\mathrm{ac}}}{\partial x^2} =
\frac{1}{\alpha} \frac{\partial T_{\mathrm{ac}}}{\partial t}$ by `semiInfiniteTemp`. -/
theorem semiInfinite_heatEq {Q₀ k c ω x t : ℝ} (hk : 0 < k) (hc : 0 < c) (hω : 0 < ω) :
    deriv (deriv (fun y ↦ semiInfiniteTemp Q₀ k c ω y t)) x =
      (1 / diffusivity k c) * deriv (fun s ↦ semiInfiniteTemp Q₀ k c ω x s) t := by
  set α : ℝ := diffusivity k c
  have hα : 0 < α := diffusivity_pos hk hc
  set σ : ℂ := waveNumber α ω
  let E : ℂ := Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
  have ht : deriv (fun s ↦ semiInfiniteTemp Q₀ k c ω x s) t =
      (Complex.I * (ω : ℂ) * semiInfinitePhasor Q₀ k c ω x * E).re :=
    (hasDerivAt_semiInfiniteTemp_time Q₀ k c ω x t).deriv
  have hfirst : deriv (fun y ↦ semiInfiniteTemp Q₀ k c ω y t) =
      fun y : ℝ ↦ (-σ * semiInfinitePhasor Q₀ k c ω y * E).re := by
    ext y
    exact (hasDerivAt_semiInfiniteTemp_space Q₀ k c ω y t).deriv
  have hp2 : HasDerivAt (fun y : ℝ ↦ -σ * semiInfinitePhasor Q₀ k c ω y)
      (-σ * (-σ * semiInfinitePhasor Q₀ k c ω x)) x :=
    (hasDerivAt_semiInfinitePhasor Q₀ k c ω x).const_mul (-σ)
  have hsecond : HasDerivAt (fun y : ℝ ↦ (-σ * semiInfinitePhasor Q₀ k c ω y * E).re)
      ((σ ^ 2 * semiInfinitePhasor Q₀ k c ω x * E).re) x := by
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hp2.mul_const E)
    have hval : Complex.reCLM (-σ * (-σ * semiInfinitePhasor Q₀ k c ω x) * E) =
        (σ ^ 2 * semiInfinitePhasor Q₀ k c ω x * E).re := by
      change (-σ * (-σ * semiInfinitePhasor Q₀ k c ω x) * E).re = _
      congr 1; ring
    rw [hval] at hre
    exact hre
  rw [hfirst, hsecond.deriv, ht]
  have hsq : σ ^ 2 = Complex.I * (ω : ℂ) / (α : ℂ) := waveNumber_sq hα hω
  have hre_scale : (1 / α) * (Complex.I * (ω : ℂ) * semiInfinitePhasor Q₀ k c ω x * E).re =
      (((1 / α : ℝ) : ℂ) * (Complex.I * (ω : ℂ) * semiInfinitePhasor Q₀ k c ω x * E)).re := by
    simp
  rw [hre_scale]
  congr 1
  rw [hsq]
  push_cast; ring

/-- AC surface heat-flux boundary condition at $x = 0$:
$-k \, \frac{\partial T_{\mathrm{ac}}}{\partial x}(0, t) = \frac{Q_0}{2} \cos(\omega t)$. -/
theorem semiInfinite_boundaryFlux {Q₀ k c ω t : ℝ} (hk : 0 < k) (hc : 0 < c) (hω : 0 < ω) :
    -k * deriv (fun x ↦ semiInfiniteTemp Q₀ k c ω x t) 0 = (Q₀ / 2) * Real.cos (ω * t) := by
  rw [(hasDerivAt_semiInfiniteTemp_space Q₀ k c ω 0 t).deriv]
  set σ : ℂ := waveNumber (diffusivity k c) ω
  have hσ : σ ≠ 0 := waveNumber_ne_zero (diffusivity_pos hk hc) hω
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hp0 : -σ * semiInfinitePhasor Q₀ k c ω 0 = -(Q₀ : ℂ) / (2 * (k : ℂ)) := by
    rw [semiInfinitePhasor_def]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    change -σ * ((Q₀ : ℂ) / (2 * (k : ℂ) * σ)) = -(Q₀ : ℂ) / (2 * (k : ℂ))
    field_simp
  rw [hp0]
  have hdiv : -(Q₀ : ℂ) / (2 * (k : ℂ)) = (((-Q₀ / (2 * k) : ℝ)) : ℂ) := by push_cast; rfl
  have hexp : Complex.I * (ω : ℂ) * (t : ℂ) = (((ω * t : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hdiv, hexp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, sub_self, add_zero]
  have hk0 : k ≠ 0 := hk.ne'
  field_simp

/-- Full periodic DC+AC surface heat-flux boundary condition at $x = 0$:
$\frac{Q_0}{2} - k \, \frac{\partial T_{\mathrm{ac}}}{\partial x}(0, t) =
\mathrm{Re}\left\{\frac{Q_0}{2}[1 + \exp(i\omega t)]\right\} =
\frac{Q_0}{2}[1 + \cos(\omega t)]$. -/
theorem semiInfinite_totalSurfaceFlux {Q₀ k c ω t : ℝ} (hk : 0 < k) (hc : 0 < c) (hω : 0 < ω) :
    Q₀ / 2 - k * deriv (fun x ↦ semiInfiniteTemp Q₀ k c ω x t) 0 =
        (((Q₀ / 2 : ℝ) : ℂ) * (1 + Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))).re ∧
      (((Q₀ / 2 : ℝ) : ℂ) * (1 + Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))).re =
        (Q₀ / 2) * (1 + Real.cos (ω * t)) := by
  have hac := semiInfinite_boundaryFlux (Q₀ := Q₀) hk hc hω (t := t)
  have hexp : Complex.I * (ω : ℂ) * (t : ℂ) = (((ω * t : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  have hre : (((Q₀ / 2 : ℝ) : ℂ) * (1 + Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))).re =
      (Q₀ / 2) * (1 + Real.cos (ω * t)) := by
    rw [hexp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero]
  refine ⟨?_, hre⟩
  linarith

/-- Far-field spatial decay $T_{\mathrm{ac}}(x, t) \to 0$ as $x \to +\infty$. -/
theorem semiInfinite_tendsto_zero (Q₀ : ℝ) {k c ω : ℝ}
    (hk : 0 < k) (hc : 0 < c) (hω : 0 < ω) (t : ℝ) :
    Tendsto (fun x : ℝ ↦ semiInfiniteTemp Q₀ k c ω x t) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  set α : ℝ := diffusivity k c
  have hα : 0 < α := diffusivity_pos hk hc
  set σ : ℂ := waveNumber α ω
  set A : ℂ := (Q₀ : ℂ) / (2 * (k : ℂ) * σ)
  have hbound : ∀ x : ℝ,
      ‖semiInfiniteTemp Q₀ k c ω x t‖ ≤ ‖A‖ * Real.exp (-Real.sqrt (ω / (2 * α)) * x) := by
    intro x
    rw [semiInfiniteTemp_def, semiInfiniteComplexWave_def, Real.norm_eq_abs]
    calc
      |(semiInfinitePhasor Q₀ k c ω x * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))).re|
          ≤ ‖semiInfinitePhasor Q₀ k c ω x * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖ :=
            Complex.abs_re_le_norm _
      _ = ‖semiInfinitePhasor Q₀ k c ω x‖ *
            ‖Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖ := norm_mul _ _
      _ = ‖semiInfinitePhasor Q₀ k c ω x‖ * 1 := by
            have hexp : Complex.I * (ω : ℂ) * (t : ℂ) = (((ω * t : ℝ) : ℂ) * Complex.I) := by
              push_cast; ring
            rw [hexp, Complex.norm_exp_ofReal_mul_I]
      _ = ‖A‖ * ‖Complex.exp (-σ * (x : ℂ))‖ := by
            rw [mul_one, semiInfinitePhasor_def]
            exact norm_mul A _
      _ = ‖A‖ * Real.exp (-Real.sqrt (ω / (2 * α)) * x) := by
            congr 1; rw [Complex.norm_exp]; congr 1; dsimp only [σ]; simp [Complex.mul_re]
  have hrate : 0 < Real.sqrt (ω / (2 * α)) := Real.sqrt_pos.mpr (by positivity)
  have hlin : Tendsto (fun x : ℝ ↦ -Real.sqrt (ω / (2 * α)) * x) atTop atBot := by
    have hfn : (fun x : ℝ ↦ -Real.sqrt (ω / (2 * α)) * x) =
        fun x : ℝ ↦ -(Real.sqrt (ω / (2 * α)) * x) := by ext x; ring
    rw [hfn]
    exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hrate)
  have hexp0 : Tendsto (fun x : ℝ ↦ ‖A‖ * Real.exp (-Real.sqrt (ω / (2 * α)) * x))
      atTop (𝓝 (‖A‖ * 0)) :=
    (Real.tendsto_exp_atBot.comp hlin).const_mul ‖A‖
  rw [mul_zero] at hexp0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp0
    (fun _ ↦ norm_nonneg _) hbound

/-- Polar representation of the complex semi-infinite thermal wave:
$T_{\mathbb{C}}(x, t) =
\frac{Q_0}{2 e \sqrt{\omega}} \exp(-x / \mu) \exp\bigl[i(\omega t - x / \mu - \pi / 4)\bigr]$. -/
theorem semiInfiniteComplexWave_polarForm {Q₀ k c ω x t : ℝ}
    (hk : 0 < k) (hc : 0 < c) (hω : 0 < ω) :
    semiInfiniteComplexWave Q₀ k c ω x t =
      ((Q₀ / (2 * effusivity k c * Real.sqrt ω) *
          Real.exp (-x / diffusionLength (diffusivity k c) ω) : ℝ) : ℂ) *
        Complex.exp
          (((ω * t - x / diffusionLength (diffusivity k c) ω - Real.pi / 4 : ℝ) : ℂ) *
            Complex.I) := by
  set α : ℝ := diffusivity k c
  set μ : ℝ := diffusionLength α ω
  set e : ℝ := effusivity k c
  have hα : 0 < α := diffusivity_pos hk hc
  have hμ : 0 < μ := diffusionLength_pos hα hω
  have he : 0 < e := effusivity_pos hk hc
  have hω_pos : 0 < Real.sqrt ω := Real.sqrt_pos.mpr hω
  have hs2_sq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hpi4 : Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) =
      (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
    rw [Complex.exp_ofReal_mul_I]
    simp only [Real.cos_neg, Real.cos_pi_div_four, Real.sin_neg, Real.sin_pi_div_four]
    have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    apply (eq_div_iff hs2).mpr
    push_cast
    simp only [← sub_eq_add_neg, neg_mul]
    calc
      ((Real.sqrt 2 : ℂ) / 2 - (Real.sqrt 2 : ℂ) / 2 * Complex.I) * (Real.sqrt 2 : ℂ)
          = (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) / 2 -
              (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) / 2 * Complex.I := by ring
      _ = 2 / 2 - 2 / 2 * Complex.I := by rw [hs2_sq]
      _ = 1 - Complex.I := by ring
  have hsigma : waveNumber α ω = ((1 : ℂ) + Complex.I) / (μ : ℂ) := by
    rw [waveNumber_eq_inv_diffusionLength, div_eq_mul_inv]
  have hspatial : Complex.exp (-waveNumber α ω * (x : ℂ)) =
      ((Real.exp (-x / μ) : ℝ) : ℂ) * Complex.exp (((-x / μ : ℝ) : ℂ) * Complex.I) := by
    rw [hsigma, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
    push_cast; field_simp; ring
  have hk_div_μ : k / μ = e * Real.sqrt ω / Real.sqrt 2 := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, div_pow, mul_pow, diffusionLength_sq hα hω]
    dsimp only [α, e]
    rw [diffusivity_def, effusivity_def, Real.sq_sqrt (mul_pos hk hc).le, Real.sq_sqrt hω.le,
      Real.sq_sqrt (by norm_num)]
    have hk_ne : k ≠ 0 := hk.ne'
    have hc_ne : c ≠ 0 := hc.ne'
    have hω_ne : ω ≠ 0 := hω.ne'
    field_simp
  have hamp : (Q₀ : ℂ) / (2 * (k : ℂ) * waveNumber α ω) =
      ((Q₀ / (2 * e * Real.sqrt ω) : ℝ) : ℂ) *
        Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by
    have hk_div_μc : (k : ℂ) / (μ : ℂ) = (e : ℂ) * (Real.sqrt ω : ℂ) / (Real.sqrt 2 : ℂ) := by
      exact_mod_cast hk_div_μ
    have hec : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
    have hωsc : (Real.sqrt ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω_pos.ne'
    have hs2c : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have h1I : ((1 : ℂ) + Complex.I) * ((1 : ℂ) - Complex.I) = 2 := by
      apply Complex.ext <;> simp
      norm_num
    have h1Ip : (1 : ℂ) + Complex.I ≠ 0 := by
      intro h
      have hre : ((1 : ℂ) + Complex.I).re = 0 := by rw [h, Complex.zero_re]
      simp at hre
    have hs2_pow : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    calc
      (Q₀ : ℂ) / (2 * (k : ℂ) * waveNumber α ω)
          = (Q₀ : ℂ) / (2 * ((1 : ℂ) + Complex.I) *
              ((e : ℂ) * (Real.sqrt ω : ℂ) / (Real.sqrt 2 : ℂ))) := by
                rw [hsigma, show 2 * (k : ℂ) * (((1 : ℂ) + Complex.I) / (μ : ℂ)) =
                  2 * ((1 : ℂ) + Complex.I) * ((k : ℂ) / (μ : ℂ)) from by ring, hk_div_μc]
      _ = ((Q₀ / (2 * e * Real.sqrt ω) : ℝ) : ℂ) * ((1 - Complex.I) / (Real.sqrt 2 : ℂ)) := by
            push_cast; field_simp; rw [hs2_pow, ← h1I]; ring
      _ = ((Q₀ / (2 * e * Real.sqrt ω) : ℝ) : ℂ) *
            Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by rw [← hpi4]
  rw [semiInfiniteComplexWave_def, semiInfinitePhasor_def, hamp, hspatial]
  have hexp_sum : Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((-x / μ : ℝ) : ℂ) * Complex.I) *
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) =
      Complex.exp (((ω * t - x / μ - Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  calc
    (Q₀ : ℂ) / (2 * (e : ℂ) * (Real.sqrt ω : ℂ)) *
        Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) *
        (((Real.exp (-x / μ) : ℝ) : ℂ) * Complex.exp (((-x / μ : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
        = ((Q₀ : ℂ) / (2 * (e : ℂ) * (Real.sqrt ω : ℂ)) * ((Real.exp (-x / μ) : ℝ) : ℂ)) *
            (Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((-x / μ : ℝ) : ℂ) * Complex.I) *
              Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) := by ring
    _ = ((Q₀ : ℂ) / (2 * (e : ℂ) * (Real.sqrt ω : ℂ)) * ((Real.exp (-x / μ) : ℝ) : ℂ)) *
          Complex.exp (((ω * t - x / μ - Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
          rw [hexp_sum]

/-- Explicit damped traveling-wave cosine form of the semi-infinite AC temperature field:
$T_{\mathrm{ac}}(x, t) =
\frac{Q_0}{2 e \sqrt{\omega}} \exp(-x / \mu) \cos(\omega t - x / \mu - \pi / 4)$. -/
theorem semiInfinite_polarForm {Q₀ k c ω x t : ℝ} (hk : 0 < k) (hc : 0 < c) (hω : 0 < ω) :
    semiInfiniteTemp Q₀ k c ω x t =
      Q₀ / (2 * effusivity k c * Real.sqrt ω) *
        Real.exp (-x / diffusionLength (diffusivity k c) ω) *
        Real.cos (ω * t - x / diffusionLength (diffusivity k c) ω - Real.pi / 4) := by
  rw [semiInfiniteTemp_def, semiInfiniteComplexWave_polarForm hk hc hω,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, sub_self, add_zero]

/-- Progressive thermal-wave phase shift $\varphi(x) = -x / \mu - \pi / 4$ at depth $x$. -/
noncomputable def progressivePhaseShift (α ω x : ℝ) : ℝ :=
  -x / diffusionLength α ω - Real.pi / 4

/-- Definitional unfolding for `progressivePhaseShift`. -/
theorem progressivePhaseShift_def (α ω x : ℝ) :
    progressivePhaseShift α ω x = -x / diffusionLength α ω - Real.pi / 4 := by rfl

/-- At the surface $x = 0$, the progressive thermal-wave phase shift equals $-\pi / 4$
($-45^\circ$). -/
@[simp]
theorem progressivePhaseShift_zero (α ω : ℝ) :
    progressivePhaseShift α ω 0 = -Real.pi / 4 := by
  simp [progressivePhaseShift_def]
  ring

end Papers.arxiv_2301_10050
