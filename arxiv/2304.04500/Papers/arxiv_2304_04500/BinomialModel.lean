module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Mullahasanoglu, "Liouville
   integrable binomial Hamiltonian system", arXiv:2304.04500 (v1),
   https://arxiv.org/abs/2304.04500. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-!
# Binomial Hamiltonian System, Equations of Motion, and Conservation Laws

This module formalizes the binomial Hamiltonian density $W = c \pi \phi' + a \pi + b \phi'$,
the infinite family of conserved integrals $I_n = \int_{x_0}^{x_1} W^n\,dx$ with Hamiltonian
$H = I_2$, the canonical equations of motion
$\dot{\pi} = 2[(c\pi + b) W]'$, $\dot{\phi'} = 2[(c\phi' + a) W]'$ (and their hydrodynamic and
$a = b = c = 1$ forms), the exact pointwise conservation-law identity
$\partial_t (W^n) = \partial_x \big[\frac{6nc}{n+1} W^{n+1} + 4ab W^n\big]$, integral
conservation $\frac{d}{dt} I_n(t) = 0$ under matching boundary flux, and a non-trivial periodic
traveling-wave witness.

## Main declarations

- `Papers.arxiv_2304_04500.binomialWeight`,
  `Papers.arxiv_2304_04500.binomialHamiltonianDensity`,
  `Papers.arxiv_2304_04500.binomialIntegral`,
  `Papers.arxiv_2304_04500.binomialHamiltonian`: binomial weight $W = c\pi\phi' + a\pi + b\phi'$,
  integrals of motion $I_n$, and Hamiltonian $H = I_2$.
- `Papers.arxiv_2304_04500.IsBinomialEOM`,
  `Papers.arxiv_2304_04500.hasDerivAt_binomialEOM_pi_expanded`,
  `Papers.arxiv_2304_04500.hasDerivAt_binomialEOM_phi'_expanded`,
  `Papers.arxiv_2304_04500.binomialEOM_one_pi_flux`,
  `Papers.arxiv_2304_04500.binomialEOM_one_phi'_flux`: equations of motion in canonical,
  hydrodynamic $(u, v)$, and $a = b = c = 1$ coordinates.
- `Papers.arxiv_2304_04500.binomialConservationFlux`,
  `Papers.arxiv_2304_04500.hasDerivAt_binomialWeight_time`,
  `Papers.arxiv_2304_04500.hasDerivAt_binomialWeight_pow_flux`: pointwise time evolution of $W$
  and exact conservation-law flux for $W^n$ for every $n \in \mathbb{N}$.
- `Papers.arxiv_2304_04500.hasDerivAt_binomialIntegral_zero`,
  `Papers.arxiv_2304_04500.binomialIntegral_const`: conservation $\frac{d}{dt} I_n(t) = 0$
  and $I_n(t) = I_n(t_0)$ along solutions with matching boundary flux.
- `Papers.arxiv_2304_04500.travelingWave_isBinomialEOM`,
  `Papers.arxiv_2304_04500.travelingWave_hamiltonian_pos`: non-constant smooth $2\pi$-periodic
  traveling-wave witness jointly satisfying all conservation-law hypotheses.

## Source correspondence

Source file: `main.tex` (`arXiv:2304.04500v1`, Sections 1–2):

- Eqs. (8)–(11) (`\label{iombinomial}`, lines 103–114, 146–152): `binomialWeight`,
  `binomialHamiltonianDensity`, `binomialWeight_one`, `binomialIntegral`,
  `binomialHamiltonian`, `binomialIntegral_two_eq_binomialHamiltonian`.
- Eqs. (12)–(14) (`\label{eomb}`, lines 154–176): `binomialHamiltonian_dPi`,
  `binomialHamiltonian_dPhi'`, `IsBinomialEOM`, `hasDerivAt_binomialEOM_pi_expanded`,
  `hasDerivAt_binomialEOM_phi'_expanded`, `binomialEOM_one_pi_flux`,
  `binomialEOM_one_phi'_flux`.
- Eq. (15) (`main.tex`, lines 178–183): `binomialConservationFlux`,
  `hasDerivAt_binomialWeight_time`, `hasDerivAt_binomialWeight_pow_flux`,
  `hasDerivAt_binomialIntegral_zero`, `binomialIntegral_const`.
-/

public section

namespace Papers.arxiv_2304_04500

/-! ### Binomial weight, integrals of motion, and Hamiltonian -/

/-- The fundamental binomial combination $W = c \pi \phi' + a \pi + b \phi'$ over a commutative
ring `R`. -/
def binomialWeight {R : Type*} [CommRing R] (a b c π φ' : R) : R :=
  c * π * φ' + a * π + b * φ'

/-- Unfolding lemma for `binomialWeight`. -/
theorem binomialWeight_def {R : Type*} [CommRing R] (a b c π φ' : R) :
    binomialWeight a b c π φ' = c * π * φ' + a * π + b * φ' := by
  rw [binomialWeight]

/-- The binomial Hamiltonian density $\mathcal{H} = (c \pi \phi' + a \pi + b \phi')^2$. -/
def binomialHamiltonianDensity {R : Type*} [CommRing R] (a b c π φ' : R) : R :=
  binomialWeight a b c π φ' ^ 2

/-- Unfolding lemma for `binomialHamiltonianDensity`. -/
theorem binomialHamiltonianDensity_def {R : Type*} [CommRing R] (a b c π φ' : R) :
    binomialHamiltonianDensity a b c π φ' = binomialWeight a b c π φ' ^ 2 := by
  rw [binomialHamiltonianDensity]

/-- At $a = b = c = 1$, $W = \pi \phi' + \pi + \phi' = \alpha + \beta$ under $\alpha = \pi \phi'$
and $\beta = \pi + \phi'$. -/
theorem binomialWeight_one {R : Type*} [CommRing R] (π φ' : R) :
    binomialWeight (1 : R) 1 1 π φ' = π * φ' + (π + φ') := by
  rw [binomialWeight_def]
  ring

/-- The `n`-th binomial integral of motion
$I_n = \int_{x_0}^{x_1} (c \pi(x) \phi'(x) + a \pi(x) + b \phi'(x))^n\,dx$. -/
noncomputable def binomialIntegral (a b c : ℝ) (π φ' : ℝ → ℝ) (x₀ x₁ : ℝ) (n : ℕ) : ℝ :=
  ∫ x in x₀..x₁, binomialWeight a b c (π x) (φ' x) ^ n

/-- Unfolding lemma for `binomialIntegral`. -/
theorem binomialIntegral_def (a b c : ℝ) (π φ' : ℝ → ℝ) (x₀ x₁ : ℝ) (n : ℕ) :
    binomialIntegral a b c π φ' x₀ x₁ n =
      ∫ x in x₀..x₁, binomialWeight a b c (π x) (φ' x) ^ n := by
  rw [binomialIntegral]

/-- The binomial Hamiltonian
$H = \int_{x_0}^{x_1} (c \pi(x) \phi'(x) + a \pi(x) + b \phi'(x))^2\,dx$. -/
noncomputable def binomialHamiltonian (a b c : ℝ) (π φ' : ℝ → ℝ) (x₀ x₁ : ℝ) : ℝ :=
  ∫ x in x₀..x₁, binomialHamiltonianDensity a b c (π x) (φ' x)

/-- Unfolding lemma for `binomialHamiltonian`. -/
theorem binomialHamiltonian_def (a b c : ℝ) (π φ' : ℝ → ℝ) (x₀ x₁ : ℝ) :
    binomialHamiltonian a b c π φ' x₀ x₁ =
      ∫ x in x₀..x₁, binomialHamiltonianDensity a b c (π x) (φ' x) := by
  rw [binomialHamiltonian]

/-- The second integral of motion $I_2$ equals the Hamiltonian $H$. -/
theorem binomialIntegral_two_eq_binomialHamiltonian (a b c : ℝ) (π φ' : ℝ → ℝ) (x₀ x₁ : ℝ) :
    binomialIntegral a b c π φ' x₀ x₁ 2 = binomialHamiltonian a b c π φ' x₀ x₁ := by
  simp only [binomialIntegral, binomialHamiltonian, binomialHamiltonianDensity_def]

/-! ### Equations of motion and hydrodynamic forms -/

/-- Partial derivative $\partial_\pi (W^2) = 2 (c \phi' + a) W$ of the binomial Hamiltonian
density. -/
def binomialHamiltonian_dPi {R : Type*} [CommRing R] (a b c π φ' : R) : R :=
  2 * (c * φ' + a) * binomialWeight a b c π φ'

/-- Partial derivative $\partial_{\phi'} (W^2) = 2 (c \pi + b) W$ of the binomial Hamiltonian
density. -/
def binomialHamiltonian_dPhi' {R : Type*} [CommRing R] (a b c π φ' : R) : R :=
  2 * (c * π + b) * binomialWeight a b c π φ'

/-- Analytic verification that `binomialHamiltonian_dPi` is the derivative of
$\pi \mapsto W(a, b, c, \pi, \phi')^2$. -/
theorem hasDerivAt_binomialHamiltonian_pi (a b c π₀ φ' : ℝ) :
    HasDerivAt (fun p ↦ binomialHamiltonianDensity a b c p φ')
      (binomialHamiltonian_dPi a b c π₀ φ') π₀ := by
  have hw : HasDerivAt (fun p ↦ binomialWeight a b c p φ') (c * φ' + a) π₀ := by
    have h1 : HasDerivAt (fun p ↦ (c * φ' + a) * p + b * φ') (c * φ' + a) π₀ := by
      simpa using ((hasDerivAt_id π₀).const_mul (c * φ' + a)).add_const (b * φ')
    convert h1 using 1
    ext p
    rw [binomialWeight_def]
    ring
  convert hw.pow 2 using 1
  · ext p
    simp [binomialHamiltonianDensity_def, binomialWeight_def]
  · dsimp [binomialHamiltonian_dPi, binomialWeight]
    ring

/-- Analytic verification that `binomialHamiltonian_dPhi'` is the derivative of
$\phi' \mapsto W(a, b, c, \pi, \phi')^2$. -/
theorem hasDerivAt_binomialHamiltonian_phi' (a b c π φ'₀ : ℝ) :
    HasDerivAt (fun q ↦ binomialHamiltonianDensity a b c π q)
      (binomialHamiltonian_dPhi' a b c π φ'₀) φ'₀ := by
  have hw : HasDerivAt (fun q ↦ binomialWeight a b c π q) (c * π + b) φ'₀ := by
    have h1 : HasDerivAt (fun q ↦ (c * π + b) * q + a * π) (c * π + b) φ'₀ := by
      simpa using ((hasDerivAt_id φ'₀).const_mul (c * π + b)).add_const (a * π)
    convert h1 using 1
    ext q
    rw [binomialWeight_def]
    ring
  convert hw.pow 2 using 1
  · ext q
    simp [binomialHamiltonianDensity_def, binomialWeight_def]
  · dsimp [binomialHamiltonian_dPhi', binomialWeight]
    ring

/-- Predicate asserting that time-dependent fields $(\pi, \phi')$ solve the binomial equations of
motion $\dot{\pi} = 2[(c\pi + b) W]'$, $\dot{\phi'} = 2[(c\phi' + a) W]'$ on $I_t \times I_x$. -/
def IsBinomialEOM (a b c : ℝ) (π φ' : ℝ → ℝ → ℝ) (I_t I_x : Set ℝ) : Prop :=
  ∀ t ∈ I_t, ∀ x ∈ I_x,
    ∃ π_t φ'_t π_x φ'_x : ℝ,
      HasDerivAt (fun s ↦ π s x) π_t t ∧
      HasDerivAt (fun s ↦ φ' s x) φ'_t t ∧
      HasDerivAt (fun y ↦ π t y) π_x x ∧
      HasDerivAt (fun y ↦ φ' t y) φ'_x x ∧
      HasDerivAt (fun y ↦ 2 * (c * π t y + b) * binomialWeight a b c (π t y) (φ' t y)) π_t x ∧
      HasDerivAt (fun y ↦ 2 * (c * φ' t y + a) * binomialWeight a b c (π t y) (φ' t y)) φ'_t x

private lemma hasDerivAt_binomialWeight_comp (a b c : ℝ) {u v : ℝ → ℝ} {x ux vx : ℝ}
    (hu : HasDerivAt u ux x) (hv : HasDerivAt v vx x) :
    HasDerivAt (fun y ↦ binomialWeight a b c (u y) (v y))
      (c * ux * v x + c * u x * vx + a * ux + b * vx) x := by
  convert ((hu.const_mul c).mul hv).add ((hu.const_mul a).add (hv.const_mul b)) using 1
  · ext y
    simp only [Pi.add_apply, Pi.mul_apply, binomialWeight_def]
    ring
  · ring

/-- Expanded spatial derivative of the $\dot{\pi}$ (or $u_t$) flux
$2[(c u + b)(c u v + a u + b v)]_x$. -/
theorem hasDerivAt_binomialEOM_pi_expanded (a b c : ℝ) {u v : ℝ → ℝ} {x ux vx : ℝ}
    (hu : HasDerivAt u ux x) (hv : HasDerivAt v vx x) :
    HasDerivAt (fun y ↦ 2 * (c * u y + b) * binomialWeight a b c (u y) (v y))
      (2 * (c * ux * binomialWeight a b c (u x) (v x) +
        (c * u x + b) * (c * ux * v x + c * u x * vx + a * ux + b * vx))) x := by
  have h1 : HasDerivAt (fun y ↦ 2 * (c * u y + b)) (2 * (c * ux)) x :=
    ((hu.const_mul c).add_const b).const_mul 2
  have hw := hasDerivAt_binomialWeight_comp a b c hu hv
  convert h1.mul hw using 1
  ring

/-- Expanded spatial derivative of the $\dot{\phi'}$ (or $v_t$) flux
$2[(c v + a)(c u v + a u + b v)]_x$. -/
theorem hasDerivAt_binomialEOM_phi'_expanded (a b c : ℝ) {u v : ℝ → ℝ} {x ux vx : ℝ}
    (hu : HasDerivAt u ux x) (hv : HasDerivAt v vx x) :
    HasDerivAt (fun y ↦ 2 * (c * v y + a) * binomialWeight a b c (u y) (v y))
      (2 * (c * vx * binomialWeight a b c (u x) (v x) +
        (c * v x + a) * (c * ux * v x + c * u x * vx + a * ux + b * vx))) x := by
  have h1 : HasDerivAt (fun y ↦ 2 * (c * v y + a)) (2 * (c * vx)) x :=
    ((hv.const_mul c).add_const a).const_mul 2
  have hw := hasDerivAt_binomialWeight_comp a b c hu hv
  convert h1.mul hw using 1
  ring

/-- Algebraic specialization of the $u$-flux at $a = b = c = 1$:
$2(u + 1)(u v + u + v) = 2(u^2 v + u^2 + 2 u v + u + v)$. -/
theorem binomialEOM_one_pi_flux {R : Type*} [CommRing R] (u v : R) :
    2 * ((1 : R) * u + 1) * binomialWeight 1 1 1 u v =
      2 * (u ^ 2 * v + u ^ 2 + 2 * u * v + u + v) := by
  rw [binomialWeight_def]
  ring

/-- Algebraic specialization of the $v$-flux at $a = b = c = 1$:
$2(v + 1)(u v + u + v) = 2(v^2 u + v^2 + 2 u v + u + v)$. -/
theorem binomialEOM_one_phi'_flux {R : Type*} [CommRing R] (u v : R) :
    2 * ((1 : R) * v + 1) * binomialWeight 1 1 1 u v =
      2 * (v ^ 2 * u + v ^ 2 + 2 * u * v + u + v) := by
  rw [binomialWeight_def]
  ring

/-! ### Conservation-law flux identity and integral conservation -/

/-- The spatial conservation-law flux
$F_n(w) = \frac{6 n c}{n + 1} w^{n + 1} + 4 a b w^n$ in $\partial_t (W^n) = \partial_x F_n(W)$. -/
noncomputable def binomialConservationFlux (a b c : ℝ) (n : ℕ) (w : ℝ) : ℝ :=
  6 * (n : ℝ) * c / ((n : ℝ) + 1) * w ^ (n + 1) + 4 * a * b * w ^ n

/-- Pointwise time-evolution law $\partial_t W(t, x) = (6 c W(t, x) + 4 a b) \partial_x W(t, x)$
along any solution of the binomial equations of motion. -/
theorem hasDerivAt_binomialWeight_time {a b c : ℝ} {π φ' : ℝ → ℝ → ℝ} {I_t I_x : Set ℝ}
    (heom : IsBinomialEOM a b c π φ' I_t I_x) {t : ℝ} (ht : t ∈ I_t) {x : ℝ} (hx : x ∈ I_x) :
    ∃ w_x : ℝ,
      HasDerivAt (fun y ↦ binomialWeight a b c (π t y) (φ' t y)) w_x x ∧
      HasDerivAt (fun s ↦ binomialWeight a b c (π s x) (φ' s x))
        ((6 * c * binomialWeight a b c (π t x) (φ' t x) + 4 * a * b) * w_x) t := by
  obtain ⟨π_t, φ'_t, π_x, φ'_x, hπt, hφ't, hπx, hφ'x, hfluxπ, hfluxφ'⟩ := heom t ht x hx
  have hw_x := hasDerivAt_binomialWeight_comp a b c hπx hφ'x
  have hw_t := hasDerivAt_binomialWeight_comp a b c hπt hφ't
  have hfluxπ' := hasDerivAt_binomialEOM_pi_expanded a b c hπx hφ'x
  have hfluxφ'' := hasDerivAt_binomialEOM_phi'_expanded a b c hπx hφ'x
  have hπt_eq : π_t = 2 * (c * π_x * binomialWeight a b c (π t x) (φ' t x) +
      (c * π t x + b) * (c * π_x * φ' t x + c * π t x * φ'_x + a * π_x + b * φ'_x)) :=
    hfluxπ.unique hfluxπ'
  have hφ't_eq : φ'_t = 2 * (c * φ'_x * binomialWeight a b c (π t x) (φ' t x) +
      (c * φ' t x + a) * (c * π_x * φ' t x + c * π t x * φ'_x + a * π_x + b * φ'_x)) :=
    hfluxφ'.unique hfluxφ''
  refine ⟨c * π_x * φ' t x + c * π t x * φ'_x + a * π_x + b * φ'_x, hw_x, ?_⟩
  convert hw_t using 1
  rw [hπt_eq, hφ't_eq, binomialWeight_def]
  ring

/-- Pointwise conservation-law identity for every $n \in \mathbb{N}$:
$\partial_t (W(t, x)^n) = \partial_x \big[\frac{6 n c}{n + 1} W(t, x)^{n + 1} +
4 a b W(t, x)^n\big]$. -/
theorem hasDerivAt_binomialWeight_pow_flux {a b c : ℝ} {π φ' : ℝ → ℝ → ℝ} {I_t I_x : Set ℝ}
    (heom : IsBinomialEOM a b c π φ' I_t I_x) (n : ℕ) {t : ℝ} (ht : t ∈ I_t)
    {x : ℝ} (hx : x ∈ I_x) :
    ∃ d_tx : ℝ,
      HasDerivAt (fun s ↦ binomialWeight a b c (π s x) (φ' s x) ^ n) d_tx t ∧
      HasDerivAt (fun y ↦ binomialConservationFlux a b c n
        (binomialWeight a b c (π t y) (φ' t y))) d_tx x := by
  obtain ⟨w_x, hw_x, hw_t⟩ := hasDerivAt_binomialWeight_time heom ht hx
  set W0 := binomialWeight a b c (π t x) (φ' t x)
  have hpow_t : HasDerivAt (fun s ↦ binomialWeight a b c (π s x) (φ' s x) ^ n)
      ((n : ℝ) * W0 ^ (n - 1) * ((6 * c * W0 + 4 * a * b) * w_x)) t := by
    convert hw_t.pow n using 1
  have hpow1_x : HasDerivAt (fun y ↦ binomialWeight a b c (π t y) (φ' t y) ^ (n + 1))
      (((n + 1 : ℕ) : ℝ) * W0 ^ n * w_x) x := by
    convert hw_x.pow (n + 1) using 1
    simp [W0]
  have hpow0_x : HasDerivAt (fun y ↦ binomialWeight a b c (π t y) (φ' t y) ^ n)
      ((n : ℝ) * W0 ^ (n - 1) * w_x) x := by
    convert hw_x.pow n using 1
  have hflux_x : HasDerivAt
      (fun y ↦ binomialConservationFlux a b c n (binomialWeight a b c (π t y) (φ' t y)))
      (6 * (n : ℝ) * c / ((n : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) * W0 ^ n * w_x) +
        4 * a * b * ((n : ℝ) * W0 ^ (n - 1) * w_x)) x :=
    (hpow1_x.const_mul (6 * (n : ℝ) * c / ((n : ℝ) + 1))).add (hpow0_x.const_mul (4 * a * b))
  refine ⟨(n : ℝ) * W0 ^ (n - 1) * ((6 * c * W0 + 4 * a * b) * w_x), hpow_t, ?_⟩
  convert hflux_x using 1
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  cases n with
  | zero => simp
  | succ k =>
    push_cast
    field_simp [hn1]
    ring

/-- Integral conservation law $\frac{d}{dt} I_n(t) = 0$ on $x \in [x_0, x_1]$ whenever $I_n(t)$ can
be differentiated under the integral sign and the boundary flux matches at $x_0$ and $x_1$
(in particular under periodic or vanishing boundary conditions). -/
theorem hasDerivAt_binomialIntegral_zero {a b c : ℝ} {π φ' : ℝ → ℝ → ℝ} {I_t : Set ℝ}
    {x₀ x₁ : ℝ} (hx₀₁ : x₀ ≤ x₁)
    (heom : IsBinomialEOM a b c π φ' I_t (Set.Icc x₀ x₁)) (n : ℕ) {t : ℝ} (ht : t ∈ I_t)
    {dW : ℝ → ℝ}
    (hderiv_int : HasDerivAt (fun s ↦ binomialIntegral a b c (π s) (φ' s) x₀ x₁ n)
      (∫ x in x₀..x₁, dW x) t)
    (hdW_spec : ∀ x ∈ Set.Icc x₀ x₁,
      HasDerivAt (fun s ↦ binomialWeight a b c (π s x) (φ' s x) ^ n) (dW x) t)
    (hdW_int : IntervalIntegrable dW MeasureTheory.volume x₀ x₁)
    (hbc : binomialConservationFlux a b c n (binomialWeight a b c (π t x₁) (φ' t x₁)) =
      binomialConservationFlux a b c n (binomialWeight a b c (π t x₀) (φ' t x₀))) :
    HasDerivAt (fun s ↦ binomialIntegral a b c (π s) (φ' s) x₀ x₁ n) 0 t := by
  have hflux_deriv : ∀ x ∈ Set.uIcc x₀ x₁,
      HasDerivAt (fun y ↦ binomialConservationFlux a b c n
        (binomialWeight a b c (π t y) (φ' t y))) (dW x) x := by
    intro x hx
    rw [Set.uIcc_of_le hx₀₁] at hx
    obtain ⟨d_tx, hd1, hd2⟩ := hasDerivAt_binomialWeight_pow_flux heom n ht hx
    have heq : d_tx = dW x := hd1.unique (hdW_spec x hx)
    rwa [← heq]
  have hint_zero : ∫ x in x₀..x₁, dW x = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hflux_deriv hdW_int, hbc, sub_self]
  rwa [hint_zero] at hderiv_int

/-- Global constancy $I_n(t) = I_n(t_0)$ across any time interval $[t_0, t_1]$ along a conserved
evolution. -/
theorem binomialIntegral_const {a b c : ℝ} {π φ' : ℝ → ℝ → ℝ} {x₀ x₁ t₀ t₁ : ℝ}
    (ht₀₁ : t₀ ≤ t₁) (n : ℕ)
    (hzero : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt (fun s ↦ binomialIntegral a b c (π s) (φ' s) x₀ x₁ n) 0 t) :
    binomialIntegral a b c (π t₁) (φ' t₁) x₀ x₁ n =
      binomialIntegral a b c (π t₀) (φ' t₀) x₀ x₁ n := by
  have hderiv : ∀ t ∈ Set.uIcc t₀ t₁,
      HasDerivAt (fun s ↦ binomialIntegral a b c (π s) (φ' s) x₀ x₁ n) 0 t := by
    rwa [Set.uIcc_of_le ht₀₁]
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hsub
  exact sub_eq_zero.mp hsub.symm

/-! ### Non-trivial traveling-wave witness -/

/-- Traveling-wave field $\pi_{\mathrm{tw}}(t, x) = \sin(x + 4t)$ for the $(a, b, c) = (1, 1, 0)$
binomial system. -/
noncomputable def travelingWaveField (t x : ℝ) : ℝ :=
  Real.sin (x + 4 * t)

/-- The smooth $2\pi$-periodic traveling-wave pair
$(\pi, \phi') = (\mathrm{travelingWaveField}, \mathrm{travelingWaveField})$ solves the
$(a, b, c) = (1, 1, 0)$ binomial equations of motion everywhere on $\mathbb{R} \times \mathbb{R}$.
-/
theorem travelingWave_isBinomialEOM :
    IsBinomialEOM 1 1 0 travelingWaveField travelingWaveField Set.univ Set.univ := by
  intro t _ x _
  refine ⟨4 * Real.cos (x + 4 * t), 4 * Real.cos (x + 4 * t),
    Real.cos (x + 4 * t), Real.cos (x + 4 * t), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hlin : HasDerivAt (fun s ↦ x + 4 * s) 4 t := by
      simpa using ((hasDerivAt_id t).const_mul 4).const_add x
    simpa [travelingWaveField, mul_comm] using hlin.sin
  · have hlin : HasDerivAt (fun s ↦ x + 4 * s) 4 t := by
      simpa using ((hasDerivAt_id t).const_mul 4).const_add x
    simpa [travelingWaveField, mul_comm] using hlin.sin
  · have hlin : HasDerivAt (fun y ↦ y + 4 * t) 1 x := by
      simpa using (hasDerivAt_id x).add_const (4 * t)
    simpa [travelingWaveField] using hlin.sin
  · have hlin : HasDerivAt (fun y ↦ y + 4 * t) 1 x := by
      simpa using (hasDerivAt_id x).add_const (4 * t)
    simpa [travelingWaveField] using hlin.sin
  · have hlin : HasDerivAt (fun y ↦ y + 4 * t) 1 x := by
      simpa using (hasDerivAt_id x).add_const (4 * t)
    have hsin : HasDerivAt (fun y ↦ Real.sin (y + 4 * t)) (Real.cos (x + 4 * t)) x := by
      simpa using hlin.sin
    convert hsin.const_mul 4 using 1
    ext y
    simp only [binomialWeight_def, travelingWaveField]
    ring
  · have hlin : HasDerivAt (fun y ↦ y + 4 * t) 1 x := by
      simpa using (hasDerivAt_id x).add_const (4 * t)
    have hsin : HasDerivAt (fun y ↦ Real.sin (y + 4 * t)) (Real.cos (x + 4 * t)) x := by
      simpa using hlin.sin
    convert hsin.const_mul 4 using 1
    ext y
    simp only [binomialWeight_def, travelingWaveField]
    ring

/-- On $[0, 2\pi]$, the traveling-wave Hamiltonian $I_2(0) = \int_0^{2\pi} 4 \sin^2 x\,dx = 4\pi$
is strictly positive (confirming non-triviality of the solution). -/
theorem travelingWave_hamiltonian_pos :
    0 < binomialHamiltonian 1 1 0 (travelingWaveField 0) (travelingWaveField 0)
      0 (2 * Real.pi) := by
  have hint :
      binomialHamiltonian 1 1 0 (travelingWaveField 0) (travelingWaveField 0) 0 (2 * Real.pi) =
        4 * Real.pi := by
    simp only [binomialHamiltonian, binomialHamiltonianDensity_def, binomialWeight_def,
      travelingWaveField, mul_zero, add_zero, zero_mul, zero_add, one_mul]
    have hfn : (fun x ↦ (Real.sin x + Real.sin x) ^ 2) = fun x ↦ 4 * Real.sin x ^ 2 := by
      ext x
      ring
    rw [hfn, intervalIntegral.integral_const_mul, integral_sin_sq]
    simp only [Real.sin_zero, Real.cos_zero, Real.sin_two_pi, Real.cos_two_pi]
    ring
  rw [hint]
  positivity

end Papers.arxiv_2304_04500
