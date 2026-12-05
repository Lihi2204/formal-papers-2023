module

public import Papers.arxiv_2303_10061.SchrodingerPropagator

/-!
# Free Schrödinger Probability Density, Cosine-Sine Representation, and Conservation

This module formalizes the position probability density $\rho(x, t)$ of the one-dimensional free
Schrödinger equation (`SE`) from Section 2 of Glenn Webb, *"The nonlocal advection diffusion
equation and the two-slit experiment in quantum mechanics"* (`arXiv:2303.10061v1`):

1. **Probability density and cosine-sine formula**:
   $$\rho(x, t) = (\mathrm{Re}\,\psi(x, t))^2 + (\mathrm{Im}\,\psi(x, t))^2
     = \frac{1}{2\pi t}\left[
       \left(\int_{-\infty}^\infty \left(\cos\frac{(x-y)^2}{2t}\,\mathrm{Re}\,\psi_0(y)
         - \sin\frac{(x-y)^2}{2t}\,\mathrm{Im}\,\psi_0(y)\right)dy\right)^2
       + \left(\int_{-\infty}^\infty \left(\sin\frac{(x-y)^2}{2t}\,\mathrm{Re}\,\psi_0(y)
         + \cos\frac{(x-y)^2}{2t}\,\mathrm{Im}\,\psi_0(y)\right)dy\right)^2\right].$$
2. **$L^2$ propagator equivalence and initial-data limit**: for $\psi_0 \in L^1(\mathbb{R};
   \mathbb{C}) \cap L^2(\mathbb{R}; \mathbb{C})$ and $t \neq 0$, `freeSchrodingerWave1D ψ₀ · t`
   agrees almost everywhere with `TauCeti.schrodingerPropagator ℂ (t / 2)` applied to $\psi_0$,
   and converges in $L^2(\mathbb{R}; \mathbb{C})$ to $\psi_0$ as $t \to 0$.
3. **Conservation of total probability**: for all $t \ge 0$,
   $\int_{-\infty}^\infty \rho(x, t)\,dx = \int_{-\infty}^\infty \rho(x, 0)\,dx$, and in
   particular unit-normalized initial data satisfies $\int_{-\infty}^\infty \rho(x, t)\,dx = 1$.

## Main declarations

* `Papers.«arxiv-2303.10061».freeSchrodingerDensity1D`: the position probability density
  $\rho(x, t) = (\mathrm{Re}\,\psi(x, t))^2 + (\mathrm{Im}\,\psi(x, t))^2 = \|\psi(x, t)\|^2$.
* `Papers.«arxiv-2303.10061».freeSchrodingerDensityTrig1D`: the explicit cosine-sine oscillatory
  integral formula for $\rho(x, t)$.
* `Papers.«arxiv-2303.10061».freeSchrodingerDensity1D_eq_trig`: equality of
  `freeSchrodingerDensity1D` and `freeSchrodingerDensityTrig1D` for $t > 0$ and
  $\psi_0 \in L^1(\mathbb{R}; \mathbb{C})$.
* `Papers.«arxiv-2303.10061».schrodingerPropagator_ae_eq_freeSchrodingerWave1D`,
  `Papers.«arxiv-2303.10061».tendsto_freeSchrodingerWave1D_zero_L2`: $L^2$ propagator
  identification and strong $L^2$ continuity at $t = 0$.
* `Papers.«arxiv-2303.10061».integrable_freeSchrodingerDensity1D`,
  `Papers.«arxiv-2303.10061».integral_freeSchrodingerDensity1D_eq`,
  `Papers.«arxiv-2303.10061».integral_freeSchrodingerDensity1D_eq_one`: integrability and
  time-invariance of $\int_{\mathbb{R}} \rho(x, t)\,dx$.

## Source correspondence

* `QM-November21,2022.tex`:
  - Section 2 (`\label{s:SE}`), Eq. (`\label{Eq2.2}`):
    `schrodingerPropagator_ae_eq_freeSchrodingerWave1D`, `memLp_freeSchrodingerWave1D`,
    `tendsto_freeSchrodingerWave1D_zero_L2`, `tendsto_toLp_freeSchrodingerWave1D_zero`.
  - Section 2, Eq. (`\label{Eq2.3}`): `freeSchrodingerDensity1D`,
    `freeSchrodingerDensity1D_eq_norm_sq`, `freeSchrodingerDensity1D_nonneg`,
    `freeSchrodingerDensity1D_zero`, `freeSchrodingerDensity1D_of_pos`,
    `freeSchrodingerDensityTrig1D`, `freeSchrodingerDensity1D_eq_trig`.
  - Section 2, unnumbered probability conservation display (lines 122–126):
    `integrable_freeSchrodingerDensity1D`, `integral_freeSchrodingerDensity1D_eq`,
    `integral_freeSchrodingerDensity1D_eq_one`.
-/

public section

noncomputable section

open scoped ENNReal Topology
open Filter Complex MeasureTheory

namespace Papers.arxiv_2303_10061

/-! ### 1. Probability Density and Cosine-Sine Representation -/

/-- The position probability density $\rho(x, t) = (\mathrm{Re}\,\psi(x, t))^2 +
(\mathrm{Im}\,\psi(x, t))^2$ of the one-dimensional free Schrödinger evolution. -/
def freeSchrodingerDensity1D (ψ₀ : ℝ → ℂ) (x t : ℝ) : ℝ :=
  (freeSchrodingerWave1D ψ₀ x t).re ^ 2 + (freeSchrodingerWave1D ψ₀ x t).im ^ 2

/-- Function-level unfolding of `freeSchrodingerDensity1D`. -/
theorem freeSchrodingerDensity1D_def (ψ₀ : ℝ → ℂ) (x t : ℝ) :
    freeSchrodingerDensity1D ψ₀ x t =
      (freeSchrodingerWave1D ψ₀ x t).re ^ 2 + (freeSchrodingerWave1D ψ₀ x t).im ^ 2 :=
  (rfl)

/-- Pointwise evaluation of `freeSchrodingerDensity1D`. -/
@[simp, grind =]
theorem freeSchrodingerDensity1D_apply (ψ₀ : ℝ → ℂ) (x t : ℝ) :
    freeSchrodingerDensity1D ψ₀ x t =
      (freeSchrodingerWave1D ψ₀ x t).re ^ 2 + (freeSchrodingerWave1D ψ₀ x t).im ^ 2 :=
  (rfl)

/-- The position probability density $\rho(x, t)$ equals $\|\psi(x, t)\|^2$. -/
theorem freeSchrodingerDensity1D_eq_norm_sq (ψ₀ : ℝ → ℂ) (x t : ℝ) :
    freeSchrodingerDensity1D ψ₀ x t = ‖freeSchrodingerWave1D ψ₀ x t‖ ^ 2 := by
  rw [freeSchrodingerDensity1D_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- The position probability density $\rho(x, t)$ is everywhere non-negative. -/
theorem freeSchrodingerDensity1D_nonneg (ψ₀ : ℝ → ℂ) (x t : ℝ) :
    0 ≤ freeSchrodingerDensity1D ψ₀ x t := by
  rw [freeSchrodingerDensity1D_eq_norm_sq]
  positivity

/-- At $t = 0$, the position probability density $\rho(x, 0)$ equals $\|\psi_0(x)\|^2$. -/
theorem freeSchrodingerDensity1D_zero (ψ₀ : ℝ → ℂ) (x : ℝ) :
    freeSchrodingerDensity1D ψ₀ x 0 = ‖ψ₀ x‖ ^ 2 := by
  rw [freeSchrodingerDensity1D_eq_norm_sq, freeSchrodingerWave1D_zero]

/-- For $t > 0$, the probability density factors as $(2\pi t)^{-1}$ times the squared modulus of
the oscillatory integral $\int_{\mathbb{R}} e^{i(x - y)^2 / (2t)} \psi_0(y)\,dy$. -/
theorem freeSchrodingerDensity1D_of_pos (ψ₀ : ℝ → ℂ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    freeSchrodingerDensity1D ψ₀ x t =
      (1 / (2 * Real.pi * t)) *
        ‖∫ y : ℝ, Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) ^ 2 / (2 * (t : ℂ))) * ψ₀ y‖ ^ 2 := by
  rw [freeSchrodingerDensity1D_eq_norm_sq, freeSchrodingerWave1D_of_ne_zero ψ₀ x ht.ne']
  have hpull : (∫ y : ℝ, freeSchrodingerKernel1D t x y * ψ₀ y) =
      ((2 * Real.pi * t * Complex.I) ^ ((1 : ℂ) / 2))⁻¹ *
        ∫ y : ℝ, Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) ^ 2 / (2 * (t : ℂ))) * ψ₀ y := by
    rw [← integral_const_mul]
    congr 1
    ext y
    rw [freeSchrodingerKernel1D_apply, mul_assoc]
  rw [hpull, norm_mul, mul_pow]
  congr 1
  have hnorm : ‖((2 * Real.pi * t * Complex.I) ^ ((1 : ℂ) / 2))⁻¹‖ =
      ‖freeSchrodingerKernel1D t 0 0‖ := by
    rw [freeSchrodingerKernel1D_apply]
    simp
  rw [hnorm, norm_freeSchrodingerKernel1D_sq_of_pos ht 0 0]

/-- The cosine-sine oscillatory integral expression for the 1D free Schrödinger probability
density $\rho(x, t)$. -/
def freeSchrodingerDensityTrig1D (ψ₀ : ℝ → ℂ) (x t : ℝ) : ℝ :=
  if t = 0 then (ψ₀ x).re ^ 2 + (ψ₀ x).im ^ 2
  else
    (1 / (2 * Real.pi * t)) *
      ((∫ y : ℝ, Real.cos ((x - y) ^ 2 / (2 * t)) * (ψ₀ y).re -
          Real.sin ((x - y) ^ 2 / (2 * t)) * (ψ₀ y).im) ^ 2 +
       (∫ y : ℝ, Real.sin ((x - y) ^ 2 / (2 * t)) * (ψ₀ y).re +
          Real.cos ((x - y) ^ 2 / (2 * t)) * (ψ₀ y).im) ^ 2)

/-- Function-level unfolding of `freeSchrodingerDensityTrig1D`. -/
theorem freeSchrodingerDensityTrig1D_def (ψ₀ : ℝ → ℂ) (x t : ℝ) :
    freeSchrodingerDensityTrig1D ψ₀ x t =
      if t = 0 then (ψ₀ x).re ^ 2 + (ψ₀ x).im ^ 2
      else
        (1 / (2 * Real.pi * t)) *
          ((∫ y : ℝ, Real.cos ((x - y) ^ 2 / (2 * t)) * (ψ₀ y).re -
              Real.sin ((x - y) ^ 2 / (2 * t)) * (ψ₀ y).im) ^ 2 +
           (∫ y : ℝ, Real.sin ((x - y) ^ 2 / (2 * t)) * (ψ₀ y).re +
              Real.cos ((x - y) ^ 2 / (2 * t)) * (ψ₀ y).im) ^ 2) :=
  (rfl)

/-- Pointwise evaluation of `freeSchrodingerDensityTrig1D`. -/
@[simp, grind =]
theorem freeSchrodingerDensityTrig1D_apply (ψ₀ : ℝ → ℂ) (x t : ℝ) :
    freeSchrodingerDensityTrig1D ψ₀ x t =
      if t = 0 then (ψ₀ x).re ^ 2 + (ψ₀ x).im ^ 2
      else
        (1 / (2 * Real.pi * t)) *
          ((∫ y : ℝ, Real.cos ((x - y) ^ 2 / (2 * t)) * (ψ₀ y).re -
              Real.sin ((x - y) ^ 2 / (2 * t)) * (ψ₀ y).im) ^ 2 +
           (∫ y : ℝ, Real.sin ((x - y) ^ 2 / (2 * t)) * (ψ₀ y).re +
              Real.cos ((x - y) ^ 2 / (2 * t)) * (ψ₀ y).im) ^ 2) :=
  (rfl)

/-- For integrable initial data $\psi_0 \in L^1(\mathbb{R}; \mathbb{C})$, the oscillatory integrand
$y \mapsto \exp(i (x - y)^2 / (2t)) \psi_0(y)$ is integrable. -/
theorem integrable_exp_phase_mul {ψ₀ : ℝ → ℂ} (hψ₀ : Integrable ψ₀ volume) (x t : ℝ) :
    Integrable (fun y : ℝ ↦
      Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) ^ 2 / (2 * (t : ℂ))) * ψ₀ y) volume := by
  have hcont : Continuous (fun y : ℝ ↦
      Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) ^ 2 / (2 * (t : ℂ)))) := by
    fun_prop
  refine hψ₀.norm.mono' (hcont.aestronglyMeasurable.mul hψ₀.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  have hphase : Complex.I * ((x - y : ℝ) : ℂ) ^ 2 / (2 * (t : ℂ)) =
      ((((x - y) ^ 2 / (2 * t) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [norm_mul, hphase, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- For $t > 0$ and integrable initial data $\psi_0 \in L^1(\mathbb{R}; \mathbb{C})$, the
probability density $\rho(x, t)$ coincides with the explicit cosine-sine oscillatory integral
formula `freeSchrodingerDensityTrig1D`. -/
theorem freeSchrodingerDensity1D_eq_trig {ψ₀ : ℝ → ℂ} (hψ₀ : Integrable ψ₀ volume)
    (x : ℝ) {t : ℝ} (ht : 0 < t) :
    freeSchrodingerDensity1D ψ₀ x t = freeSchrodingerDensityTrig1D ψ₀ x t := by
  rw [freeSchrodingerDensity1D_of_pos ψ₀ x ht, freeSchrodingerDensityTrig1D_def,
    ite_eq_right_iff.2 fun h0 ↦ (ht.ne' h0).elim]
  congr 1
  set F : ℝ → ℂ := fun y ↦
    Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) ^ 2 / (2 * (t : ℂ))) * ψ₀ y
  have hF : Integrable F volume := integrable_exp_phase_mul hψ₀ x t
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : (∫ y : ℝ, F y).re =
      ∫ y : ℝ, (Real.cos ((x - y) ^ 2 / (2 * t)) * (ψ₀ y).re -
        Real.sin ((x - y) ^ 2 / (2 * t)) * (ψ₀ y).im) := by
    change Complex.reCLM (∫ y : ℝ, F y) = _
    rw [← Complex.reCLM.integral_comp_comm hF]
    congr 1
    ext y
    have hphase : Complex.I * ((x - y : ℝ) : ℂ) ^ 2 / (2 * (t : ℂ)) =
        ((((x - y) ^ 2 / (2 * t) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    simp only [Complex.reCLM_apply, F, hphase, Complex.exp_mul_I, Complex.mul_re,
      Complex.mul_im, Complex.add_re, Complex.add_im, Complex.cos_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
    ring
  have him : (∫ y : ℝ, F y).im =
      ∫ y : ℝ, (Real.sin ((x - y) ^ 2 / (2 * t)) * (ψ₀ y).re +
        Real.cos ((x - y) ^ 2 / (2 * t)) * (ψ₀ y).im) := by
    change Complex.imCLM (∫ y : ℝ, F y) = _
    rw [← Complex.imCLM.integral_comp_comm hF]
    congr 1
    ext y
    have hphase : Complex.I * ((x - y : ℝ) : ℂ) ^ 2 / (2 * (t : ℂ)) =
        ((((x - y) ^ 2 / (2 * t) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    simp only [Complex.imCLM_apply, F, hphase, Complex.exp_mul_I, Complex.mul_im,
      Complex.mul_re, Complex.add_re, Complex.add_im, Complex.cos_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
    ring
  rw [hre, him]
  ring

/-! ### 2. `L²` Propagator Identification, Initial-Condition Limit, and Conservation -/

/-- For $\psi_0 \in L^1(\mathbb{R}; \mathbb{C}) \cap L^2(\mathbb{R}; \mathbb{C})$ and $t \neq 0$,
the convolutional wave `freeSchrodingerWave1D ψ₀ · t` agrees almost everywhere with the unitary
Schrödinger propagator `TauCeti.schrodingerPropagator ℂ (t / 2)` applied to `hL2.toLp ψ₀`. -/
theorem schrodingerPropagator_ae_eq_freeSchrodingerWave1D {ψ₀ : ℝ → ℂ}
    (hL1 : Integrable ψ₀ volume) (hL2 : MemLp ψ₀ 2 volume) {t : ℝ} (ht : t ≠ 0) :
    TauCeti.schrodingerPropagator ℂ (t / 2) (hL2.toLp ψ₀) =ᵐ[volume]
      fun x : ℝ ↦ freeSchrodingerWave1D ψ₀ x t := by
  have hf_ae : (hL2.toLp ψ₀ : ℝ → ℂ) =ᵐ[volume] ψ₀ := hL2.coeFn_toLp
  have hf_int : Integrable (hL2.toLp ψ₀) volume := hL1.congr hf_ae.symm
  filter_upwards [TauCeti.schrodingerPropagator_ae_eq_integral (div_ne_zero ht two_ne_zero)
    (hL2.toLp ψ₀) hf_int] with x hx
  rw [hx, freeSchrodingerWave1D_of_ne_zero ψ₀ x ht]
  refine integral_congr_ae ?_
  filter_upwards [hf_ae] with y hy
  rw [smul_eq_mul, hy, ← freeSchrodingerKernel1D_eq_schrodingerKernel]

/-- For $\psi_0 \in L^1(\mathbb{R}; \mathbb{C}) \cap L^2(\mathbb{R}; \mathbb{C})$ and every
$t \in \mathbb{R}$, the wavefunction $x \mapsto \mathrm{freeSchrodingerWave1D}\,\psi_0\,x\,t$
belongs to $L^2(\mathbb{R}; \mathbb{C})$. -/
theorem memLp_freeSchrodingerWave1D {ψ₀ : ℝ → ℂ}
    (hL1 : Integrable ψ₀ volume) (hL2 : MemLp ψ₀ 2 volume) (t : ℝ) :
    MemLp (fun x : ℝ ↦ freeSchrodingerWave1D ψ₀ x t) 2 volume := by
  by_cases ht : t = 0
  · subst ht
    simpa only [freeSchrodingerWave1D_zero] using hL2
  · exact (Lp.memLp (TauCeti.schrodingerPropagator ℂ (t / 2) (hL2.toLp ψ₀))).ae_eq
      (schrodingerPropagator_ae_eq_freeSchrodingerWave1D hL1 hL2 ht)

/-- Bundled $L^2(\mathbb{R}; \mathbb{C})$ convergence of `memLp_freeSchrodingerWave1D` to
`hL2.toLp ψ₀` as $t \to 0$. -/
theorem tendsto_toLp_freeSchrodingerWave1D_zero {ψ₀ : ℝ → ℂ}
    (hL1 : Integrable ψ₀ volume) (hL2 : MemLp ψ₀ 2 volume) :
    Tendsto
      (fun t : ℝ ↦ (memLp_freeSchrodingerWave1D hL1 hL2 t).toLp
        (fun x : ℝ ↦ freeSchrodingerWave1D ψ₀ x t))
      (𝓝 0) (𝓝 (hL2.toLp ψ₀)) := by
  set f : Lp ℂ 2 (volume : Measure ℝ) := hL2.toLp ψ₀
  have hcont : Continuous fun t : ℝ ↦ TauCeti.schrodingerPropagator ℂ (t / 2) f :=
    (TauCeti.continuous_phasePropagator_apply (E := ℝ) (F := ℂ) TauCeti.laplacianSymbol f).comp
      (continuous_id.div_const 2)
  have hlim : Tendsto (fun t : ℝ ↦ TauCeti.schrodingerPropagator ℂ (t / 2) f) (𝓝 0) (𝓝 f) := by
    have h0 : TauCeti.schrodingerPropagator ℂ ((0 : ℝ) / 2) f = f := by
      rw [zero_div, TauCeti.schrodingerPropagator, TauCeti.phasePropagator_zero,
        ContinuousLinearMap.id_apply]
    simpa only [h0] using hcont.tendsto 0
  refine hlim.congr fun t ↦ Lp.ext ?_
  by_cases ht : t = 0
  · subst ht
    rw [zero_div, TauCeti.schrodingerPropagator, TauCeti.phasePropagator_zero,
      ContinuousLinearMap.id_apply]
    filter_upwards [(memLp_freeSchrodingerWave1D hL1 hL2 0).coeFn_toLp, hL2.coeFn_toLp]
      with x h1 h2
    rw [h1, freeSchrodingerWave1D_zero, h2]
  · filter_upwards [schrodingerPropagator_ae_eq_freeSchrodingerWave1D hL1 hL2 ht,
      (memLp_freeSchrodingerWave1D hL1 hL2 t).coeFn_toLp] with x h1 h2
    rw [h1, h2]

/-- Strong $L^2(\mathbb{R}; \mathbb{C})$ continuity at $t = 0$: for
$\psi_0 \in L^1(\mathbb{R}; \mathbb{C}) \cap L^2(\mathbb{R}; \mathbb{C})$, the $L^2$-distance
between $\mathrm{freeSchrodingerWave1D}\,\psi_0\,\cdot\,t$ and $\psi_0$ converges to $0$ as
$t \to 0$. -/
theorem tendsto_freeSchrodingerWave1D_zero_L2 {ψ₀ : ℝ → ℂ}
    (hL1 : Integrable ψ₀ volume) (hL2 : MemLp ψ₀ 2 volume) :
    Tendsto (fun t : ℝ ↦ eLpNorm (fun x : ℝ ↦ freeSchrodingerWave1D ψ₀ x t - ψ₀ x) 2 volume)
      (𝓝 0) (𝓝 0) := by
  have hnorm : Tendsto
      (fun t : ℝ ↦ ENNReal.ofReal ‖(memLp_freeSchrodingerWave1D hL1 hL2 t).toLp
        (fun x : ℝ ↦ freeSchrodingerWave1D ψ₀ x t) - hL2.toLp ψ₀‖)
      (𝓝 0) (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_toLp_freeSchrodingerWave1D_zero hL1 hL2))
  refine hnorm.congr fun t ↦ ?_
  have hsub_mem : MemLp (fun x : ℝ ↦ freeSchrodingerWave1D ψ₀ x t - ψ₀ x) 2 volume :=
    (memLp_freeSchrodingerWave1D hL1 hL2 t).sub hL2
  have heq_lp : (memLp_freeSchrodingerWave1D hL1 hL2 t).toLp
      (fun x : ℝ ↦ freeSchrodingerWave1D ψ₀ x t) - hL2.toLp ψ₀ =
      hsub_mem.toLp (fun x : ℝ ↦ freeSchrodingerWave1D ψ₀ x t - ψ₀ x) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub
        ((memLp_freeSchrodingerWave1D hL1 hL2 t).toLp
          (fun x : ℝ ↦ freeSchrodingerWave1D ψ₀ x t))
        (hL2.toLp ψ₀),
      (memLp_freeSchrodingerWave1D hL1 hL2 t).coeFn_toLp, hL2.coeFn_toLp,
      hsub_mem.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4]
  rw [heq_lp, Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top _).ne]
  exact eLpNorm_congr_ae hsub_mem.coeFn_toLp

/-- For $\psi_0 \in L^1(\mathbb{R}; \mathbb{C}) \cap L^2(\mathbb{R}; \mathbb{C})$ and any
$t \in \mathbb{R}$, the position probability density $x \mapsto \rho(x, t)$ is integrable on
$\mathbb{R}$. -/
theorem integrable_freeSchrodingerDensity1D {ψ₀ : ℝ → ℂ}
    (hL1 : Integrable ψ₀ volume) (hL2 : MemLp ψ₀ 2 volume) (t : ℝ) :
    Integrable (fun x : ℝ ↦ freeSchrodingerDensity1D ψ₀ x t) volume := by
  by_cases ht : t = 0
  · subst ht
    have h0 : (fun x : ℝ ↦ freeSchrodingerDensity1D ψ₀ x 0) = fun x : ℝ ↦ ‖ψ₀ x‖ ^ 2 := by
      ext x
      exact freeSchrodingerDensity1D_zero ψ₀ x
    rw [h0]
    exact hL2.integrable_norm_pow (by norm_num)
  · set g : Lp ℂ 2 (volume : Measure ℝ) :=
      TauCeti.schrodingerPropagator ℂ (t / 2) (hL2.toLp ψ₀)
    have hg : Integrable (fun x : ℝ ↦ ‖g x‖ ^ 2) volume :=
      (Lp.memLp g).integrable_norm_pow (by norm_num)
    refine hg.congr ?_
    filter_upwards [schrodingerPropagator_ae_eq_freeSchrodingerWave1D hL1 hL2 ht] with x hx
    rw [freeSchrodingerDensity1D_eq_norm_sq, hx]

/-- **Conservation of total probability**: for $\psi_0 \in L^1(\mathbb{R}; \mathbb{C}) \cap
L^2(\mathbb{R}; \mathbb{C})$ and $t \ge 0$, the total spatial integral of the probability density
$\rho(x, t)$ is constant in time. -/
theorem integral_freeSchrodingerDensity1D_eq {ψ₀ : ℝ → ℂ}
    (hL1 : Integrable ψ₀ volume) (hL2 : MemLp ψ₀ 2 volume) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : ℝ, freeSchrodingerDensity1D ψ₀ x t =
      ∫ x : ℝ, freeSchrodingerDensity1D ψ₀ x 0 := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rfl
  · set f : Lp ℂ 2 (volume : Measure ℝ) := hL2.toLp ψ₀
    set g : Lp ℂ 2 (volume : Measure ℝ) := TauCeti.schrodingerPropagator ℂ (t / 2) f
    have hnorm_sq : ∀ h : Lp ℂ 2 (volume : Measure ℝ),
        ∫ x : ℝ, ‖h x‖ ^ 2 = ‖h‖ ^ 2 := fun h ↦ by
      have h1 : ‖h‖ ^ 2 = RCLike.re (inner ℂ h h) := by rw [inner_self_eq_norm_sq]
      rw [h1, L2.inner_def]
      symm
      change Complex.reCLM (∫ x : ℝ, inner ℂ (h x) (h x)) = _
      have hint : Integrable (fun x : ℝ ↦ inner ℂ (h x) (h x)) volume := L2.integrable_inner h h
      rw [← Complex.reCLM.integral_comp_comm hint]
      congr 1
      ext x
      simp only [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap,
        ← Complex.ofReal_pow, Complex.ofReal_re]
    have hg_eq : (∫ x : ℝ, freeSchrodingerDensity1D ψ₀ x t) = ∫ x : ℝ, ‖g x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [schrodingerPropagator_ae_eq_freeSchrodingerWave1D hL1 hL2 ht_pos.ne']
        with x hx
      rw [freeSchrodingerDensity1D_eq_norm_sq, hx]
    have hf_eq : (∫ x : ℝ, freeSchrodingerDensity1D ψ₀ x 0) = ∫ x : ℝ, ‖f x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hL2.coeFn_toLp] with x hx
      rw [freeSchrodingerDensity1D_zero, hx]
    rw [hg_eq, hf_eq, hnorm_sq g, hnorm_sq f, TauCeti.norm_phasePropagator_apply]

/-- If the initial probability density $\rho(x, 0)$ of $\psi_0 \in L^1(\mathbb{R}; \mathbb{C})
\cap L^2(\mathbb{R}; \mathbb{C})$ is unit-normalized, then
$\int_{-\infty}^\infty \rho(x, t)\,dx = 1$ for all $t \ge 0$. -/
theorem integral_freeSchrodingerDensity1D_eq_one {ψ₀ : ℝ → ℂ}
    (hL1 : Integrable ψ₀ volume) (hL2 : MemLp ψ₀ 2 volume)
    (hnorm : ∫ x : ℝ, freeSchrodingerDensity1D ψ₀ x 0 = 1) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : ℝ, freeSchrodingerDensity1D ψ₀ x t = 1 := by
  rw [integral_freeSchrodingerDensity1D_eq hL1 hL2 ht, hnorm]

end Papers.arxiv_2303_10061
