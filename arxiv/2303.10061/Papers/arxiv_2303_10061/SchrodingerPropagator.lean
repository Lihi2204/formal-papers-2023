module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import TauCeti.Analysis.PDE.Schrodinger.Dispersive

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# One-Dimensional Free Schrödinger Propagator and Wavefunction

This module formalizes the one-dimensional free Schrödinger equation and its convolutional
propagator from Section 2 of Glenn Webb, *"The nonlocal advection diffusion equation and the
two-slit experiment in quantum mechanics"* (`arXiv:2303.10061v1`), using the mass-normalized
scaling $\hbar / m = 1$:
$$\frac{\partial}{\partial t}\psi(x, t) = \frac{i}{2}\frac{\partial^2}{\partial x^2}\psi(x, t),
  \qquad \psi(x, t) = \frac{1}{\sqrt{2\pi i t}} \int_{-\infty}^\infty
  e^{\frac{i(x - y)^2}{2t}} \psi_0(y)\,dy.$$

## Main declarations

* `Papers.«arxiv-2303.10061».freeSchrodingerKernel1D`: the 1D free Schrödinger propagator kernel
  $K(t, x, y) = (2\pi i t)^{-1/2} \exp(i(x - y)^2 / (2t))$.
* `Papers.«arxiv-2303.10061».freeSchrodingerKernel1D_eq_schrodingerKernel`: identification of
  `freeSchrodingerKernel1D t x y` with `TauCeti.schrodingerKernel (t / 2) (x - y)`.
* `Papers.«arxiv-2303.10061».deriv_time_freeSchrodingerKernel1D_eq`: for $t > 0$, the propagator
  kernel satisfies $\partial_t K = \frac{i}{2}\partial_x^2 K$.
* `Papers.«arxiv-2303.10061».freeSchrodingerWave1D`: the 1D free Schrödinger wave evolution
  $\psi(x, t)$ associated with initial data $\psi_0 : \mathbb{R} \to \mathbb{C}$.
* `Papers.«arxiv-2303.10061».MemSchrodingerWeightedDomain1D`: the weighted initial-data domain
  $L^1((\mathbb{R}; \mathbb{C}), y^2\,dy) \cap L^2(\mathbb{R}; \mathbb{C})$.
* `Papers.«arxiv-2303.10061».MemSchrodingerWeightedDomain1D.integrable`: embedding
  $L^1(y^2\,dy) \cap L^2(\mathbb{R}) \subseteq L^1(\mathbb{R})$.
* `Papers.«arxiv-2303.10061».deriv_time_freeSchrodingerWave1D_eq`: for
  $\psi_0 \in L^1(y^2\,dy) \cap L^2(\mathbb{R})$ and $t > 0$, the wavefunction $\psi(x, t)$
  satisfies $\partial_t \psi(x, t) = \frac{i}{2}\partial_x^2 \psi(x, t)$ everywhere on
  $\mathbb{R}$.

## Source correspondence

* `QM-November21,2022.tex`:
  - Section 2 (`\label{s:SE}`), Eq. (`\label{Eq2.1}`):
    `deriv_time_freeSchrodingerKernel1D_eq`, `hasDerivAt_spatial_freeSchrodingerWave1D`,
    `hasDerivAt_spatial_second_freeSchrodingerWave1D`, `hasDerivAt_time_freeSchrodingerWave1D`,
    `deriv_time_freeSchrodingerWave1D_eq`.
  - Section 2, Eq. (`\label{Eq2.2}`): `freeSchrodingerKernel1D`, `freeSchrodingerWave1D`,
    `MemSchrodingerWeightedDomain1D`, `MemSchrodingerWeightedDomain1D.integrable`.
-/

public section

noncomputable section

open scoped ENNReal Topology
open Filter Complex MeasureTheory

namespace Papers.arxiv_2303_10061

/-! ### 1. 1D Free Schrödinger Propagator Kernel -/

/-- The one-dimensional free Schrödinger propagator kernel
$K(t, x, y) = (2\pi i t)^{-1/2} \exp(i (x - y)^2 / (2t))$ under the scaling $\hbar / m = 1$,
using the principal complex square root. -/
def freeSchrodingerKernel1D (t x y : ℝ) : ℂ :=
  ((2 * Real.pi * t * Complex.I) ^ ((1 : ℂ) / 2))⁻¹ *
    Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) ^ 2 / (2 * (t : ℂ)))

/-- Function-level unfolding of `freeSchrodingerKernel1D`. -/
theorem freeSchrodingerKernel1D_def (t x y : ℝ) :
    freeSchrodingerKernel1D t x y =
      ((2 * Real.pi * t * Complex.I) ^ ((1 : ℂ) / 2))⁻¹ *
        Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) ^ 2 / (2 * (t : ℂ))) :=
  (rfl)

/-- Pointwise evaluation of `freeSchrodingerKernel1D`. -/
@[simp, grind =]
theorem freeSchrodingerKernel1D_apply (t x y : ℝ) :
    freeSchrodingerKernel1D t x y =
      ((2 * Real.pi * t * Complex.I) ^ ((1 : ℂ) / 2))⁻¹ *
        Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) ^ 2 / (2 * (t : ℂ))) :=
  (rfl)

/-- The 1D free Schrödinger kernel with $\hbar / m = 1$ coincides with the general
`TauCeti.schrodingerKernel` on $\mathbb{R}$ evaluated at time $t / 2$ and displacement $x - y$. -/
theorem freeSchrodingerKernel1D_eq_schrodingerKernel (t x y : ℝ) :
    freeSchrodingerKernel1D t x y = TauCeti.schrodingerKernel (t / 2) (x - y) := by
  rw [freeSchrodingerKernel1D_apply, TauCeti.schrodingerKernel_apply]
  have hfin : (Module.finrank ℝ ℝ : ℂ) = 1 := by simp
  rw [hfin, Real.norm_eq_abs, sq_abs]
  congr 1
  · congr 2
    push_cast
    ring
  · congr 1
    push_cast
    ring

/-- The modulus of the 1D free Schrödinger kernel is $(2\pi |t|)^{-1/2}$. -/
theorem norm_freeSchrodingerKernel1D (t x y : ℝ) :
    ‖freeSchrodingerKernel1D t x y‖ = (2 * Real.pi * |t|) ^ (-(1 : ℝ) / 2) := by
  rw [freeSchrodingerKernel1D_eq_schrodingerKernel, TauCeti.norm_schrodingerKernel]
  have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  have h4 : 4 * Real.pi * |t / 2| = 2 * Real.pi * |t| := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    ring
  rw [hfin, h4]

/-- For $t > 0$, the modulus of the 1D free Schrödinger kernel is $1 / \sqrt{2\pi t}$. -/
theorem norm_freeSchrodingerKernel1D_of_pos {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ‖freeSchrodingerKernel1D t x y‖ = 1 / Real.sqrt (2 * Real.pi * t) := by
  have hpos : 0 < 2 * Real.pi * t := by positivity
  rw [norm_freeSchrodingerKernel1D, abs_of_pos ht, neg_div, Real.rpow_neg hpos.le,
    ← Real.sqrt_eq_rpow, one_div]

/-- For $t > 0$, the squared modulus of the 1D free Schrödinger kernel is $1 / (2\pi t)$. -/
theorem norm_freeSchrodingerKernel1D_sq_of_pos {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ‖freeSchrodingerKernel1D t x y‖ ^ 2 = 1 / (2 * Real.pi * t) := by
  have hpos : 0 < 2 * Real.pi * t := by positivity
  rw [norm_freeSchrodingerKernel1D_of_pos ht, div_pow, one_pow, Real.sq_sqrt hpos.le]

private theorem continuous_freeSchrodingerKernel1D (t : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ freeSchrodingerKernel1D t p.1 p.2) := by
  have hfun : (fun p : ℝ × ℝ ↦ freeSchrodingerKernel1D t p.1 p.2) =
      fun p : ℝ × ℝ ↦ ((2 * Real.pi * t * Complex.I) ^ ((1 : ℂ) / 2))⁻¹ *
        Complex.exp (Complex.I * ((p.1 - p.2 : ℝ) : ℂ) ^ 2 / (2 * (t : ℂ))) :=
    rfl
  rw [hfun]
  fun_prop

/-- First spatial derivative of the 1D free Schrödinger kernel with respect to $x$. -/
theorem hasDerivAt_spatial_freeSchrodingerKernel1D {t : ℝ} (ht : t ≠ 0) (x y : ℝ) :
    HasDerivAt (fun w : ℝ ↦ freeSchrodingerKernel1D t w y)
      ((Complex.I * ((x - y : ℝ) : ℂ) / (t : ℂ)) * freeSchrodingerKernel1D t x y) x := by
  have hsub : HasDerivAt (fun w : ℝ ↦ ((w - y : ℝ) : ℂ)) 1 x := by
    simpa using ((hasDerivAt_id x).sub_const y).ofReal_comp
  have hpow : HasDerivAt (fun w : ℝ ↦ ((w - y : ℝ) : ℂ) ^ 2) (2 * ((x - y : ℝ) : ℂ)) x := by
    convert hsub.pow 2 using 1
    ring
  have hphase : HasDerivAt (fun w : ℝ ↦ Complex.I * ((w - y : ℝ) : ℂ) ^ 2 / (2 * (t : ℂ)))
      (Complex.I * ((x - y : ℝ) : ℂ) / (t : ℂ)) x := by
    convert (hpow.const_mul Complex.I).div_const (2 * (t : ℂ)) using 1
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht
    field_simp
  have hexp := (hphase.cexp).const_mul (((2 * Real.pi * t * Complex.I) ^ ((1 : ℂ) / 2))⁻¹)
  have hfun : (fun w : ℝ ↦ freeSchrodingerKernel1D t w y) =
      fun w : ℝ ↦ ((2 * Real.pi * t * Complex.I) ^ ((1 : ℂ) / 2))⁻¹ *
        Complex.exp (Complex.I * ((w - y : ℝ) : ℂ) ^ 2 / (2 * (t : ℂ))) :=
    rfl
  rw [hfun]
  convert hexp using 1
  rw [freeSchrodingerKernel1D_apply]
  ring

/-- First spatial `deriv` of the 1D free Schrödinger kernel with respect to $x$. -/
theorem deriv_spatial_freeSchrodingerKernel1D {t : ℝ} (ht : t ≠ 0) (x y : ℝ) :
    deriv (fun w : ℝ ↦ freeSchrodingerKernel1D t w y) x =
      (Complex.I * ((x - y : ℝ) : ℂ) / (t : ℂ)) * freeSchrodingerKernel1D t x y :=
  (hasDerivAt_spatial_freeSchrodingerKernel1D ht x y).deriv

/-- Second spatial derivative of the 1D free Schrödinger kernel with respect to $x$. -/
theorem hasDerivAt_spatial_second_freeSchrodingerKernel1D {t : ℝ} (ht : t ≠ 0) (x y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ deriv (fun w : ℝ ↦ freeSchrodingerKernel1D t w y) z)
      ((Complex.I / (t : ℂ) - ((x - y : ℝ) : ℂ) ^ 2 / (t : ℂ) ^ 2) *
        freeSchrodingerKernel1D t x y) x := by
  have heq : (fun z : ℝ ↦ deriv (fun w : ℝ ↦ freeSchrodingerKernel1D t w y) z) =
      fun z : ℝ ↦ (Complex.I * ((z - y : ℝ) : ℂ) / (t : ℂ)) * freeSchrodingerKernel1D t z y := by
    ext z
    exact deriv_spatial_freeSchrodingerKernel1D ht z y
  rw [heq]
  have h1 : HasDerivAt (fun z : ℝ ↦ Complex.I * ((z - y : ℝ) : ℂ) / (t : ℂ))
      (Complex.I / (t : ℂ)) x := by
    have hsub : HasDerivAt (fun z : ℝ ↦ ((z - y : ℝ) : ℂ)) 1 x := by
      simpa using ((hasDerivAt_id x).sub_const y).ofReal_comp
    convert (hsub.const_mul Complex.I).div_const (t : ℂ) using 1
    ring
  have h2 := hasDerivAt_spatial_freeSchrodingerKernel1D ht x y
  convert h1.mul h2 using 1
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Time derivative of the 1D free Schrödinger kernel for $t > 0$. -/
theorem hasDerivAt_time_freeSchrodingerKernel1D (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ freeSchrodingerKernel1D s x y)
      ((-1 / (2 * (t : ℂ)) - Complex.I * ((x - y : ℝ) : ℂ) ^ 2 / (2 * (t : ℂ) ^ 2)) *
        freeSchrodingerKernel1D t x y) t := by
  set c0 : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hc0 : c0 ≠ 0 := by simp [c0, Real.pi_ne_zero]
  set c : ℂ := (c0 ^ ((1 : ℂ) / 2))⁻¹
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hfactor : ∀ {s : ℝ}, 0 < s →
      ((2 * (Real.pi : ℂ) * (s : ℂ) * Complex.I) ^ ((1 : ℂ) / 2))⁻¹ =
        c * ((s ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) := fun {s} hs ↦ by
    have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
    have h1 : 2 * (Real.pi : ℂ) * (s : ℂ) * Complex.I = (s : ℂ) * c0 := by
      simp [c0]
      ring
    have hmul : ((s : ℂ) * c0) ^ ((1 : ℂ) / 2) =
        (s : ℂ) ^ ((1 : ℂ) / 2) * c0 ^ ((1 : ℂ) / 2) := by
      rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hs' hc0), Complex.log_ofReal_mul hs hc0,
        Complex.ofReal_log hs.le, add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero hs',
        ← Complex.cpow_def_of_ne_zero hc0]
    have h2 : ((1 : ℂ) / 2) = (((1 : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, hmul, mul_inv, mul_comm _ c, h2, ← Complex.ofReal_cpow hs.le,
      ← Complex.ofReal_inv, ← Real.rpow_neg hs.le, neg_div]
  have hrpow : HasDerivAt (fun s : ℝ ↦ c * ((s ^ (-(1 : ℝ) / 2) : ℝ) : ℂ))
      ((-1 / (2 * (t : ℂ))) * (c * ((t ^ (-(1 : ℝ) / 2) : ℝ) : ℂ))) t := by
    have h1 :=
      ((Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl ht.ne')).ofReal_comp).const_mul c
    convert h1 using 1
    have hsplit : t ^ (-(1 : ℝ) / 2 - 1) = t ^ (-(1 : ℝ) / 2) * t⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one]
    rw [hsplit]
    push_cast
    field_simp [ht']
  have hinv : HasDerivAt
      (fun s : ℝ ↦ ((2 * (Real.pi : ℂ) * (s : ℂ) * Complex.I) ^ ((1 : ℂ) / 2))⁻¹)
      ((-1 / (2 * (t : ℂ))) *
        ((2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I) ^ ((1 : ℂ) / 2))⁻¹) t := by
    rw [hfactor ht]
    refine hrpow.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hfactor hs
  have h2t : HasDerivAt (fun s : ℝ ↦ 2 * (s : ℂ)) 2 t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (2 : ℂ)
  have h2t_ne : 2 * (t : ℂ) ≠ 0 := mul_ne_zero two_ne_zero ht'
  have hphase : HasDerivAt (fun s : ℝ ↦ (Complex.I * ((x - y : ℝ) : ℂ) ^ 2) * (2 * (s : ℂ))⁻¹)
      (-Complex.I * ((x - y : ℝ) : ℂ) ^ 2 / (2 * (t : ℂ) ^ 2)) t := by
    convert ((h2t.inv h2t_ne).const_mul (Complex.I * ((x - y : ℝ) : ℂ) ^ 2)) using 1
    field_simp [ht']
  have hfun : (fun s : ℝ ↦ freeSchrodingerKernel1D s x y) =
      fun s : ℝ ↦ ((2 * (Real.pi : ℂ) * (s : ℂ) * Complex.I) ^ ((1 : ℂ) / 2))⁻¹ *
        Complex.exp ((Complex.I * ((x - y : ℝ) : ℂ) ^ 2) * (2 * (s : ℂ))⁻¹) := by
    ext s
    rw [freeSchrodingerKernel1D_apply]
    simp only [div_eq_mul_inv]
  rw [hfun]
  convert hinv.mul hphase.cexp using 1
  rw [freeSchrodingerKernel1D_apply]
  simp only [div_eq_mul_inv]
  ring

/-- For fixed $y \in \mathbb{R}$ and $t > 0$, the 1D free Schrödinger kernel
$K(t, x, y) = \mathrm{freeSchrodingerKernel1D}\,t\,x\,y$ satisfies the one-dimensional free
Schrödinger equation $\partial_t K = \frac{i}{2}\,\partial_x^2 K$ with scaling $\hbar / m = 1$. -/
theorem deriv_time_freeSchrodingerKernel1D_eq (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ freeSchrodingerKernel1D s x y) t =
      (Complex.I / 2) *
        deriv (fun z : ℝ ↦ deriv (fun w : ℝ ↦ freeSchrodingerKernel1D t w y) z) x := by
  rw [(hasDerivAt_time_freeSchrodingerKernel1D x y ht).deriv,
    (hasDerivAt_spatial_second_freeSchrodingerKernel1D ht.ne' x y).deriv]
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  field_simp [ht']
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ### 2. 1D Free Schrödinger Wavefunction and Weighted Domain -/

/-- The one-dimensional free Schrödinger wave evolution $\psi(x, t)$ associated with initial data
$\psi_0 : \mathbb{R} \to \mathbb{C}$, defined by $\psi_0(x)$ at $t = 0$ and by convolution with
`freeSchrodingerKernel1D` for $t \neq 0$. -/
def freeSchrodingerWave1D (ψ₀ : ℝ → ℂ) (x t : ℝ) : ℂ :=
  if t = 0 then ψ₀ x else ∫ y : ℝ, freeSchrodingerKernel1D t x y * ψ₀ y

/-- Function-level unfolding of `freeSchrodingerWave1D`. -/
theorem freeSchrodingerWave1D_def (ψ₀ : ℝ → ℂ) (x t : ℝ) :
    freeSchrodingerWave1D ψ₀ x t =
      if t = 0 then ψ₀ x else ∫ y : ℝ, freeSchrodingerKernel1D t x y * ψ₀ y :=
  (rfl)

/-- At $t = 0$, `freeSchrodingerWave1D ψ₀ x 0` reduces to the initial datum `ψ₀ x`. -/
@[simp, grind =]
theorem freeSchrodingerWave1D_zero (ψ₀ : ℝ → ℂ) (x : ℝ) :
    freeSchrodingerWave1D ψ₀ x 0 = ψ₀ x := by
  simp [freeSchrodingerWave1D_def]

/-- For $t \neq 0$, `freeSchrodingerWave1D ψ₀ x t` is the kernel integral
$\int_{\mathbb{R}} K(t, x, y)\,\psi_0(y)\,dy$. -/
theorem freeSchrodingerWave1D_of_ne_zero (ψ₀ : ℝ → ℂ) (x : ℝ) {t : ℝ} (ht : t ≠ 0) :
    freeSchrodingerWave1D ψ₀ x t = ∫ y : ℝ, freeSchrodingerKernel1D t x y * ψ₀ y := by
  simp [freeSchrodingerWave1D_def, ht]

/-- The weighted initial-data domain $L^1((\mathbb{R};\mathbb{C}), y^2\,dy) \cap
L^2(\mathbb{R};\mathbb{C})$ for the 1D free Schrödinger representation and far-field dilation
estimate. -/
def MemSchrodingerWeightedDomain1D (ψ₀ : ℝ → ℂ) : Prop :=
  Integrable (fun y : ℝ ↦ (y ^ 2 : ℝ) • ψ₀ y) volume ∧ MemLp ψ₀ 2 volume

/-- Unfolding of `MemSchrodingerWeightedDomain1D`. -/
theorem memSchrodingerWeightedDomain1D_def (ψ₀ : ℝ → ℂ) :
    MemSchrodingerWeightedDomain1D ψ₀ =
      (Integrable (fun y : ℝ ↦ (y ^ 2 : ℝ) • ψ₀ y) volume ∧ MemLp ψ₀ 2 volume) :=
  (rfl)

/-- Characterization of `MemSchrodingerWeightedDomain1D`. -/
@[simp, grind =]
theorem memSchrodingerWeightedDomain1D_iff (ψ₀ : ℝ → ℂ) :
    MemSchrodingerWeightedDomain1D ψ₀ ↔
      Integrable (fun y : ℝ ↦ (y ^ 2 : ℝ) • ψ₀ y) volume ∧ MemLp ψ₀ 2 volume :=
  Iff.rfl

/-- Every wavefunction $\psi_0 \in L^1((\mathbb{R};\mathbb{C}), y^2\,dy) \cap
L^2(\mathbb{R};\mathbb{C})$ is automatically integrable on $\mathbb{R}$. -/
theorem MemSchrodingerWeightedDomain1D.integrable {ψ₀ : ℝ → ℂ}
    (hψ₀ : MemSchrodingerWeightedDomain1D ψ₀) : Integrable ψ₀ volume := by
  set S : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hS_meas : MeasurableSet S := measurableSet_Icc
  have hS_on : IntegrableOn ψ₀ S volume := by
    have hfin : Fact (volume S < ⊤) := ⟨by simp [S, Real.volume_Icc]⟩
    exact (hψ₀.2.restrict S).integrable one_le_two
  have hSc_on : IntegrableOn ψ₀ Sᶜ volume := by
    have h1 : Integrable (fun y : ℝ ↦ (y ^ 2 : ℝ) • ψ₀ y) (volume.restrict Sᶜ) :=
      hψ₀.1.restrict
    refine h1.mono hψ₀.2.aestronglyMeasurable.restrict ?_
    refine (ae_restrict_iff' hS_meas.compl).2 (Eventually.of_forall fun y hy ↦ ?_)
    have hy1 : 1 ≤ y ^ 2 := by
      simp only [S, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hy
      rcases hy with hlt | hgt
      · nlinarith
      · nlinarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg y)]
    exact le_mul_of_one_le_left (norm_nonneg _) hy1
  rw [← integrableOn_univ, ← Set.union_compl_self S]
  exact hS_on.union hSc_on

/-- For $\psi_0 \in L^1((\mathbb{R}; \mathbb{C}), y^2\,dy) \cap L^2(\mathbb{R}; \mathbb{C})$,
the second-moment weight $y \mapsto y^2 \|\psi_0(y)\|$ is integrable on $\mathbb{R}$. -/
theorem MemSchrodingerWeightedDomain1D.integrable_sq_mul_norm {ψ₀ : ℝ → ℂ}
    (hψ₀ : MemSchrodingerWeightedDomain1D ψ₀) :
    Integrable (fun y : ℝ ↦ y ^ 2 * ‖ψ₀ y‖) volume := by
  refine hψ₀.1.norm.congr (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg y)]

/-- For $\psi_0 \in L^1((\mathbb{R}; \mathbb{C}), y^2\,dy) \cap L^2(\mathbb{R}; \mathbb{C})$,
the first-moment weight $y \mapsto |y| \|\psi_0(y)\|$ is integrable on $\mathbb{R}$. -/
theorem MemSchrodingerWeightedDomain1D.integrable_abs_mul_norm {ψ₀ : ℝ → ℂ}
    (hψ₀ : MemSchrodingerWeightedDomain1D ψ₀) :
    Integrable (fun y : ℝ ↦ |y| * ‖ψ₀ y‖) volume := by
  refine (hψ₀.integrable.norm.add hψ₀.integrable_sq_mul_norm).mono'
    (continuous_abs.aestronglyMeasurable.mul hψ₀.integrable.aestronglyMeasurable.norm)
    (Eventually.of_forall fun y ↦ ?_)
  have hy1 : |y| ≤ 1 + y ^ 2 := by
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]; nlinarith [sq_nonneg (y - 1)]
    · rw [abs_of_nonpos hy]; nlinarith [sq_nonneg (y + 1)]
  rw [Real.norm_of_nonneg (by positivity)]
  calc |y| * ‖ψ₀ y‖ ≤ (1 + y ^ 2) * ‖ψ₀ y‖ := mul_le_mul_of_nonneg_right hy1 (norm_nonneg _)
    _ = ‖ψ₀ y‖ + y ^ 2 * ‖ψ₀ y‖ := by ring

/-! ### 3. Full Wavefunction PDE Satisfaction -/

private theorem integrable_freeSchrodingerKernel1D_mul {ψ₀ : ℝ → ℂ}
    (hL1 : Integrable ψ₀ volume) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun y : ℝ ↦ freeSchrodingerKernel1D t x y * ψ₀ y) volume := by
  have hcont : Continuous (fun y : ℝ ↦ freeSchrodingerKernel1D t x y) :=
    (continuous_freeSchrodingerKernel1D t).comp (Continuous.prodMk_right x)
  refine (hL1.norm.const_mul (1 / Real.sqrt (2 * Real.pi * t))).mono'
    (hcont.aestronglyMeasurable.mul hL1.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, norm_freeSchrodingerKernel1D_of_pos ht x y]

private theorem norm_I_mul_sub_div_le {t : ℝ} (ht : 0 < t) (w y : ℝ) :
    ‖Complex.I * ((w - y : ℝ) : ℂ) / (t : ℂ)‖ ≤ (|w| + |y|) / t := by
  rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_of_nonneg ht.le]
  exact div_le_div_of_nonneg_right (abs_sub w y) ht.le

private theorem abs_ball_le {x w : ℝ} (hw : w ∈ Metric.ball x 1) : |w| ≤ |x| + 1 := by
  rw [Metric.mem_ball, Real.dist_eq] at hw
  calc |w| = |(w - x) + x| := by ring_nf
    _ ≤ |w - x| + |x| := abs_add_le _ _
    _ ≤ 1 + |x| := add_le_add hw.le le_rfl
    _ = |x| + 1 := by ring

private theorem spatial_deriv_dominated_pair {ψ₀ : ℝ → ℂ}
    (hψ₀ : MemSchrodingerWeightedDomain1D ψ₀) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : ℝ ↦ ((Complex.I * ((x - y : ℝ) : ℂ) / (t : ℂ)) *
        freeSchrodingerKernel1D t x y) * ψ₀ y) volume ∧
      HasDerivAt (fun w : ℝ ↦ ∫ y : ℝ, freeSchrodingerKernel1D t w y * ψ₀ y)
        (∫ y : ℝ, ((Complex.I * ((x - y : ℝ) : ℂ) / (t : ℂ)) *
          freeSchrodingerKernel1D t x y) * ψ₀ y) x := by
  have hL1 := hψ₀.integrable
  set cK : ℝ := 1 / Real.sqrt (2 * Real.pi * t)
  set bound : ℝ → ℝ := fun y ↦ ((|x| + 1) / t * ‖ψ₀ y‖ + (1 / t) * (|y| * ‖ψ₀ y‖)) * cK
  have hbound : Integrable bound volume :=
    ((hL1.norm.const_mul _).add (hψ₀.integrable_abs_mul_norm.const_mul _)).mul_const cK
  have haesF : ∀ w : ℝ, AEStronglyMeasurable
      (fun y : ℝ ↦ freeSchrodingerKernel1D t w y * ψ₀ y) volume := fun w ↦
    (((continuous_freeSchrodingerKernel1D t).comp
      (Continuous.prodMk_right w)).aestronglyMeasurable).mul hL1.aestronglyMeasurable
  have haesF' : AEStronglyMeasurable (fun y : ℝ ↦
      ((Complex.I * ((x - y : ℝ) : ℂ) / (t : ℂ)) * freeSchrodingerKernel1D t x y) * ψ₀ y)
      volume :=
    (((by fun_prop : Continuous fun y : ℝ ↦ Complex.I * ((x - y : ℝ) : ℂ) / (t : ℂ)).mul
      ((continuous_freeSchrodingerKernel1D t).comp
        (Continuous.prodMk_right x))).aestronglyMeasurable).mul hL1.aestronglyMeasurable
  have hdom : ∀ᵐ y : ℝ ∂volume, ∀ w ∈ Metric.ball x 1,
      ‖((Complex.I * ((w - y : ℝ) : ℂ) / (t : ℂ)) *
        freeSchrodingerKernel1D t w y) * ψ₀ y‖ ≤ bound y := by
    refine Eventually.of_forall fun y w hw ↦ ?_
    have hw_abs : |w| ≤ |x| + 1 := abs_ball_le hw
    have hpn : ‖Complex.I * ((w - y : ℝ) : ℂ) / (t : ℂ)‖ ≤
        (|x| + 1) / t + (1 / t) * |y| := by
      refine (norm_I_mul_sub_div_le ht w y).trans ?_
      calc (|w| + |y|) / t ≤ ((|x| + 1) + |y|) / t :=
            div_le_div_of_nonneg_right (add_le_add hw_abs le_rfl) ht.le
        _ = (|x| + 1) / t + (1 / t) * |y| := by ring
    rw [norm_mul, norm_mul, norm_freeSchrodingerKernel1D_of_pos ht w y]
    calc ‖Complex.I * ((w - y : ℝ) : ℂ) / (t : ℂ)‖ * cK * ‖ψ₀ y‖
        ≤ ((|x| + 1) / t + (1 / t) * |y|) * cK * ‖ψ₀ y‖ := by gcongr
      _ = bound y := by simp only [bound]; ring
  have hderiv : ∀ᵐ y : ℝ ∂volume, ∀ w ∈ Metric.ball x 1,
      HasDerivAt (fun z : ℝ ↦ freeSchrodingerKernel1D t z y * ψ₀ y)
        (((Complex.I * ((w - y : ℝ) : ℂ) / (t : ℂ)) *
          freeSchrodingerKernel1D t w y) * ψ₀ y) w :=
    Eventually.of_forall fun y w _ ↦
      (hasDerivAt_spatial_freeSchrodingerKernel1D ht.ne' w y).mul_const (ψ₀ y)
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x zero_lt_one) (Eventually.of_forall haesF)
    (integrable_freeSchrodingerKernel1D_mul hL1 ht x) haesF' hdom hbound hderiv

/-- First spatial derivative of the 1D free Schrödinger wavefunction $\psi(x, t)$ for $t > 0$ and
$\psi_0 \in L^1((\mathbb{R}; \mathbb{C}), y^2\,dy) \cap L^2(\mathbb{R}; \mathbb{C})$. -/
theorem hasDerivAt_spatial_freeSchrodingerWave1D {ψ₀ : ℝ → ℂ}
    (hψ₀ : MemSchrodingerWeightedDomain1D ψ₀) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun w : ℝ ↦ freeSchrodingerWave1D ψ₀ w t)
      (∫ y : ℝ, ((Complex.I * ((x - y : ℝ) : ℂ) / (t : ℂ)) *
        freeSchrodingerKernel1D t x y) * ψ₀ y) x :=
  (spatial_deriv_dominated_pair hψ₀ x ht).2.congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ freeSchrodingerWave1D_of_ne_zero ψ₀ w ht.ne')

/-- First spatial `deriv` of `freeSchrodingerWave1D ψ₀ · t` for $t > 0$ and
$\psi_0 \in L^1((\mathbb{R}; \mathbb{C}), y^2\,dy) \cap L^2(\mathbb{R}; \mathbb{C})$. -/
theorem deriv_spatial_freeSchrodingerWave1D {ψ₀ : ℝ → ℂ}
    (hψ₀ : MemSchrodingerWeightedDomain1D ψ₀) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun w : ℝ ↦ freeSchrodingerWave1D ψ₀ w t) x =
      ∫ y : ℝ, ((Complex.I * ((x - y : ℝ) : ℂ) / (t : ℂ)) *
        freeSchrodingerKernel1D t x y) * ψ₀ y :=
  (hasDerivAt_spatial_freeSchrodingerWave1D hψ₀ x ht).deriv

/-- Second spatial derivative of `freeSchrodingerWave1D ψ₀ · t` for $t > 0$ and
$\psi_0 \in L^1((\mathbb{R}; \mathbb{C}), y^2\,dy) \cap L^2(\mathbb{R}; \mathbb{C})$. -/
theorem hasDerivAt_spatial_second_freeSchrodingerWave1D {ψ₀ : ℝ → ℂ}
    (hψ₀ : MemSchrodingerWeightedDomain1D ψ₀) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun z : ℝ ↦ deriv (fun w : ℝ ↦ freeSchrodingerWave1D ψ₀ w t) z)
      (∫ y : ℝ, ((Complex.I / (t : ℂ) - ((x - y : ℝ) : ℂ) ^ 2 / (t : ℂ) ^ 2) *
        freeSchrodingerKernel1D t x y) * ψ₀ y) x := by
  have hL1 := hψ₀.integrable
  set cK : ℝ := 1 / Real.sqrt (2 * Real.pi * t)
  set F : ℝ → ℝ → ℂ := fun z y ↦
    ((Complex.I * ((z - y : ℝ) : ℂ) / (t : ℂ)) * freeSchrodingerKernel1D t z y) * ψ₀ y
  set F' : ℝ → ℝ → ℂ := fun z y ↦
    ((Complex.I / (t : ℂ) - ((z - y : ℝ) : ℂ) ^ 2 / (t : ℂ) ^ 2) *
      freeSchrodingerKernel1D t z y) * ψ₀ y
  set bound : ℝ → ℝ := fun y ↦
    ((1 / t + 2 * (|x| + 1) ^ 2 / t ^ 2) * ‖ψ₀ y‖ + (2 / t ^ 2) * (y ^ 2 * ‖ψ₀ y‖)) * cK
  have hbound : Integrable bound volume :=
    ((hL1.norm.const_mul _).add (hψ₀.integrable_sq_mul_norm.const_mul _)).mul_const cK
  have haesF : ∀ z : ℝ, AEStronglyMeasurable (F z) volume := fun z ↦
    (((by fun_prop : Continuous fun y : ℝ ↦ Complex.I * ((z - y : ℝ) : ℂ) / (t : ℂ)).mul
      ((continuous_freeSchrodingerKernel1D t).comp
        (Continuous.prodMk_right z))).aestronglyMeasurable).mul hL1.aestronglyMeasurable
  have haesF' : AEStronglyMeasurable (F' x) volume :=
    (((by fun_prop : Continuous fun y : ℝ ↦
        Complex.I / (t : ℂ) - ((x - y : ℝ) : ℂ) ^ 2 / (t : ℂ) ^ 2).mul
      ((continuous_freeSchrodingerKernel1D t).comp
        (Continuous.prodMk_right x))).aestronglyMeasurable).mul hL1.aestronglyMeasurable
  have hdom : ∀ᵐ y : ℝ ∂volume, ∀ z ∈ Metric.ball x 1, ‖F' z y‖ ≤ bound y := by
    refine Eventually.of_forall fun y z hz ↦ ?_
    have hz_abs : |z| ≤ |x| + 1 := abs_ball_le hz
    have hzy_sq : (z - y) ^ 2 ≤ 2 * (|x| + 1) ^ 2 + 2 * y ^ 2 := by
      have h0 : 0 ≤ (z + y) ^ 2 := sq_nonneg (z + y)
      have hx1 : 0 ≤ |x| + 1 := by positivity
      have h1 : z ^ 2 ≤ (|x| + 1) ^ 2 := by rw [sq_le_sq, abs_of_nonneg hx1]; exact hz_abs
      nlinarith
    have hcoef : ‖Complex.I / (t : ℂ) - ((z - y : ℝ) : ℂ) ^ 2 / (t : ℂ) ^ 2‖ ≤
        1 / t + (2 * (|x| + 1) ^ 2 + 2 * y ^ 2) / t ^ 2 := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg ht.le]
      · rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_real, Real.norm_of_nonneg ht.le, sq_abs]
        exact div_le_div_of_nonneg_right hzy_sq (sq_nonneg t)
    simp only [F']
    rw [norm_mul, norm_mul, norm_freeSchrodingerKernel1D_of_pos ht z y]
    calc ‖Complex.I / (t : ℂ) - ((z - y : ℝ) : ℂ) ^ 2 / (t : ℂ) ^ 2‖ * cK * ‖ψ₀ y‖
        ≤ (1 / t + (2 * (|x| + 1) ^ 2 + 2 * y ^ 2) / t ^ 2) * cK * ‖ψ₀ y‖ := by gcongr
      _ = bound y := by simp only [bound]; ring
  have hderiv : ∀ᵐ y : ℝ ∂volume, ∀ z ∈ Metric.ball x 1,
      HasDerivAt (fun w : ℝ ↦ F w y) (F' z y) z := by
    refine Eventually.of_forall fun y z _ ↦ ?_
    have hker := (hasDerivAt_spatial_second_freeSchrodingerKernel1D ht.ne' z y).mul_const (ψ₀ y)
    have hrew : (fun w : ℝ ↦ deriv (fun u : ℝ ↦ freeSchrodingerKernel1D t u y) w * ψ₀ y) =
        fun w : ℝ ↦ F w y := funext fun w ↦ by rw [deriv_spatial_freeSchrodingerKernel1D ht.ne' w y]
    rwa [hrew] at hker
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x zero_lt_one) (Eventually.of_forall haesF)
    (spatial_deriv_dominated_pair hψ₀ x ht).1 haesF' hdom hbound hderiv).2
  have heq : (fun z : ℝ ↦ deriv (fun w : ℝ ↦ freeSchrodingerWave1D ψ₀ w t) z) =
      fun z : ℝ ↦ ∫ y : ℝ, F z y := funext fun z ↦ deriv_spatial_freeSchrodingerWave1D hψ₀ z ht
  rwa [heq]

/-- Time derivative of the 1D free Schrödinger wavefunction $\psi(x, t)$ for $t > 0$ and
$\psi_0 \in L^1((\mathbb{R}; \mathbb{C}), y^2\,dy) \cap L^2(\mathbb{R}; \mathbb{C})$. -/
theorem hasDerivAt_time_freeSchrodingerWave1D {ψ₀ : ℝ → ℂ}
    (hψ₀ : MemSchrodingerWeightedDomain1D ψ₀) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ freeSchrodingerWave1D ψ₀ x s)
      (∫ y : ℝ, ((-1 / (2 * (t : ℂ)) - Complex.I * ((x - y : ℝ) : ℂ) ^ 2 / (2 * (t : ℂ) ^ 2)) *
        freeSchrodingerKernel1D t x y) * ψ₀ y) t := by
  have hL1 := hψ₀.integrable
  set cK : ℝ := 1 / Real.sqrt (Real.pi * t)
  set F : ℝ → ℝ → ℂ := fun s y ↦ freeSchrodingerKernel1D s x y * ψ₀ y
  set F' : ℝ → ℝ → ℂ := fun s y ↦
    ((-1 / (2 * (s : ℂ)) - Complex.I * ((x - y : ℝ) : ℂ) ^ 2 / (2 * (s : ℂ) ^ 2)) *
      freeSchrodingerKernel1D s x y) * ψ₀ y
  set bound : ℝ → ℝ := fun y ↦
    ((1 / t + (4 * x ^ 2) / t ^ 2) * ‖ψ₀ y‖ + (4 / t ^ 2) * (y ^ 2 * ‖ψ₀ y‖)) * cK
  have hbound : Integrable bound volume :=
    ((hL1.norm.const_mul _).add (hψ₀.integrable_sq_mul_norm.const_mul _)).mul_const cK
  have hball : ∀ s ∈ Metric.ball t (t / 2), t / 2 < s := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs; linarith [hs.1]
  have haesF : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume := by
    filter_upwards [Metric.ball_mem_nhds t (half_pos ht)] with s _
    exact ((continuous_freeSchrodingerKernel1D s).comp
      (Continuous.prodMk_right x)).aestronglyMeasurable.mul hL1.aestronglyMeasurable
  have haesF' : AEStronglyMeasurable (F' t) volume :=
    (((by fun_prop : Continuous fun y : ℝ ↦
        -1 / (2 * (t : ℂ)) - Complex.I * ((x - y : ℝ) : ℂ) ^ 2 / (2 * (t : ℂ) ^ 2)).mul
      ((continuous_freeSchrodingerKernel1D t).comp
        (Continuous.prodMk_right x))).aestronglyMeasurable).mul hL1.aestronglyMeasurable
  have hdom : ∀ᵐ y : ℝ ∂volume, ∀ s ∈ Metric.ball t (t / 2), ‖F' s y‖ ≤ bound y := by
    refine Eventually.of_forall fun y s hs ↦ ?_
    have hs_gt : t / 2 < s := hball s hs
    have hs_pos : 0 < s := lt_trans (half_pos ht) hs_gt
    have hcK_le : 1 / Real.sqrt (2 * Real.pi * s) ≤ cK :=
      one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos]))
    have hxy_sq : (x - y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by nlinarith [sq_nonneg (x + y)]
    have hcoef : ‖-1 / (2 * (s : ℂ)) -
        Complex.I * ((x - y : ℝ) : ℂ) ^ 2 / (2 * (s : ℂ) ^ 2)‖ ≤
        1 / t + (4 * x ^ 2 + 4 * y ^ 2) / t ^ 2 := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_div, norm_neg, norm_one, norm_mul, Complex.norm_two,
          Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
        exact one_div_le_one_div_of_le ht (by linarith)
      · rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_I, one_mul,
          Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_real, Real.norm_of_nonneg hs_pos.le, sq_abs]
        calc (x - y) ^ 2 / (2 * s ^ 2)
            ≤ (2 * x ^ 2 + 2 * y ^ 2) / (t ^ 2 / 2) :=
              div_le_div₀ (by positivity) hxy_sq (by positivity) (by nlinarith)
          _ = (4 * x ^ 2 + 4 * y ^ 2) / t ^ 2 := by ring
    simp only [F']
    rw [norm_mul, norm_mul, norm_freeSchrodingerKernel1D_of_pos hs_pos x y]
    calc ‖-1 / (2 * (s : ℂ)) - Complex.I * ((x - y : ℝ) : ℂ) ^ 2 / (2 * (s : ℂ) ^ 2)‖ *
          (1 / Real.sqrt (2 * Real.pi * s)) * ‖ψ₀ y‖
        ≤ (1 / t + (4 * x ^ 2 + 4 * y ^ 2) / t ^ 2) * cK * ‖ψ₀ y‖ := by gcongr
      _ = bound y := by simp only [bound]; ring
  have hderiv : ∀ᵐ y : ℝ ∂volume, ∀ s ∈ Metric.ball t (t / 2),
      HasDerivAt (fun r : ℝ ↦ F r y) (F' s y) s :=
    Eventually.of_forall fun y s hs ↦
      (hasDerivAt_time_freeSchrodingerKernel1D x y (lt_trans (half_pos ht) (hball s hs))).mul_const
        (ψ₀ y)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t (half_pos ht)) haesF
    (integrable_freeSchrodingerKernel1D_mul hL1 ht x) haesF' hdom hbound hderiv).2
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds t (half_pos ht)] with s hs
  exact freeSchrodingerWave1D_of_ne_zero ψ₀ x (lt_trans (half_pos ht) (hball s hs)).ne'

/-- For initial data $\psi_0 \in L^1((\mathbb{R}; \mathbb{C}), y^2\,dy) \cap
L^2(\mathbb{R}; \mathbb{C})$ and every $t > 0$, the wavefunction
$\psi(x, t) = \mathrm{freeSchrodingerWave1D}\,\psi_0\,x\,t$ satisfies the one-dimensional free
Schrödinger equation $\partial_t \psi(x, t) = \frac{i}{2}\,\partial_x^2 \psi(x, t)$ everywhere
on $\mathbb{R}$. -/
theorem deriv_time_freeSchrodingerWave1D_eq {ψ₀ : ℝ → ℂ}
    (hψ₀ : MemSchrodingerWeightedDomain1D ψ₀) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ freeSchrodingerWave1D ψ₀ x s) t =
      (Complex.I / 2) *
        deriv (fun z : ℝ ↦ deriv (fun w : ℝ ↦ freeSchrodingerWave1D ψ₀ w t) z) x := by
  rw [(hasDerivAt_time_freeSchrodingerWave1D hψ₀ x ht).deriv,
    (hasDerivAt_spatial_second_freeSchrodingerWave1D hψ₀ x ht).deriv,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  field_simp [ht']
  ring_nf
  rw [Complex.I_sq]
  ring

end Papers.arxiv_2303_10061
