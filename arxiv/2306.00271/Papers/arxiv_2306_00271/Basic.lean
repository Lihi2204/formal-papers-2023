module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuhei Kudo, Yusaku Yamamoto, Takeo Hoshi,
   "A fast and accurate computation method for reflective diffraction simulations",
   arXiv:2306.00271, https://arxiv.org/abs/2306.00271. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Reflective Diffraction BVP, Wave Decomposition, and First-Order Scattering System

Formalizes the physical and numerical boundary value problem for reflection high-energy electron
diffraction (RHEED) and total-reflection high-energy positron diffraction (TRHEPD) from
Sections 2.1, 2.2, and 4 of Kudo, Yamamoto, and Hoshi (`arXiv:2306.00271`).

## Main declarations

- `coupledSchrodingerResidual`, `coupledSchrodingerResidual_apply`: coupled second-order ODE
  residual $\frac{\mathrm{d}^2}{\mathrm{d}z^2}\mathbf{c}(z) + (U(z) + \Gamma^2)\mathbf{c}(z)$
  along the surface normal $z$.
- `incidentWave`, `reflectedWave`, `incidentWave_add_reflectedWave`,
  `reflectedWave_sub_incidentWave`, `recoverCoeff_of_waves`, `recoverDeriv_of_waves`:
  decomposition of the Fourier coefficient vector $\mathbf{c}(z)$ and its $z$-derivative into
  incident waves $\boldsymbol{\tau}(z) = (-\mathrm{i}\frac{\mathrm{d}}{\mathrm{d}z} + \Gamma)
  \mathbf{c}(z)$ and reflected waves $\boldsymbol{\rho}(z) = (\mathrm{i}\frac{\mathrm{d}}
  {\mathrm{d}z} + \Gamma)\mathbf{c}(z)$.
- `HasTopIncidentBC`, `HasBottomReflectedBC`, `diffractionIntensity`,
  `diffractionIntensity_nonneg`, `diffractionIntensity_eq_zero_of_evanescent`: Robin boundary
  conditions at $z = 0$ and $z = z_e$ and the diffraction intensity formula.
- `scatteringGen`, `waveState`, `deriv_incidentWave_of_secondOrderODE`,
  `deriv_reflectedWave_of_secondOrderODE`, `deriv_waveState_eq_scatteringGen_mulVec`:
  equivalence between the coupled second-order system and the first-order $2n \times 2n$
  block scattering ODE $\frac{\mathrm{d}}{\mathrm{d}z}(\boldsymbol{\tau}, \boldsymbol{\rho})^\top
  = A(z)(\boldsymbol{\tau}, \boldsymbol{\rho})^\top$.
- `rockingCurveRelError`, `rockingCurveRelError_nonneg`, `rockingCurveRelError_self_eq_zero`:
  relative maximum-norm rocking-curve discrepancy metrics `eorig` and `eacc`.

## Source correspondence

- `trhepd3.tex` (`arXiv:2306.00271`):
  - Section 2.1: `coupledSchrodingerResidual`,
    `coupledSchrodingerResidual_apply`, `coupledSchrodingerResidual_diagonal_apply`.
  - Section 2.1:
    `incidentWave`, `reflectedWave`, `incidentWave_add_reflectedWave`,
    `reflectedWave_sub_incidentWave`, `recoverCoeff_of_waves`, `recoverDeriv_of_waves`,
    `HasTopIncidentBC`, `HasBottomReflectedBC`, `diffractionIntensity`.
  - Section 2.2: `scatteringGen`, `waveState`,
    `deriv_incidentWave_of_secondOrderODE`, `deriv_reflectedWave_of_secondOrderODE`,
    `deriv_waveState_eq_scatteringGen_mulVec`.
  - Section 4 (performance error metrics): `rockingCurveRelError`,
    `rockingCurveRelError_nonneg`, `rockingCurveRelError_self_eq_zero`.

## Formalization Notes

None in the sections formalized here; see `README.md#formalization-notes` for a variable-index
swap in the explicit Runge–Kutta stage equations of Section 3.4.
-/

public section

namespace Papers.arxiv_2306_00271

open Complex Matrix

/-! ### 1. Coupled Second-Order Schrödinger System and Wave Decomposition -/

section CoupledSchrodinger

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Coupled second-order ODE residual
$\frac{\mathrm{d}^2}{\mathrm{d}z^2}\mathbf{c}(z) + (U(z) + \Gamma^2)\mathbf{c}(z)$
obtained after truncating the in-plane Fourier expansion to `n` reciprocal rods. -/
@[expose] noncomputable def coupledSchrodingerResidual (U : ℝ → Matrix n n ℂ) (Γ : Matrix n n ℂ)
    (c : ℝ → n → ℂ) (z : ℝ) : n → ℂ :=
  deriv (deriv c) z + (U z + Γ ^ 2) *ᵥ c z

/-- Definitional expansion of `coupledSchrodingerResidual`. -/
lemma coupledSchrodingerResidual_def (U : ℝ → Matrix n n ℂ) (Γ : Matrix n n ℂ)
    (c : ℝ → n → ℂ) (z : ℝ) :
    coupledSchrodingerResidual U Γ c z = deriv (deriv c) z + (U z + Γ ^ 2) *ᵥ c z := rfl

/-- Componentwise expansion of `coupledSchrodingerResidual`. -/
@[simp, grind =]
lemma coupledSchrodingerResidual_apply (U : ℝ → Matrix n n ℂ) (Γ : Matrix n n ℂ)
    (c : ℝ → n → ℂ) (z : ℝ) (j : n) :
    coupledSchrodingerResidual U Γ c z j =
      deriv (deriv c) z j + ∑ k : n, (U z + Γ ^ 2) j k * c z k := by
  simp [coupledSchrodingerResidual_def, Matrix.mulVec, dotProduct]

/-- Componentwise residual when `Γ = Matrix.diagonal γDiag` is diagonal with
`γDiag j ^ 2 = γ ^ 2 - ‖b₀ + k j‖ ^ 2`, recovering the truncated frequency-domain
Schrödinger equation. -/
theorem coupledSchrodingerResidual_diagonal_apply {d : ℕ}
    (U : ℝ → Matrix n n ℂ) (γDiag : n → ℂ) (γ : ℝ)
    (b₀ : EuclideanSpace ℝ (Fin d)) (k : n → EuclideanSpace ℝ (Fin d))
    (hγ : ∀ j, γDiag j ^ 2 = (γ ^ 2 - ‖b₀ + k j‖ ^ 2 : ℝ))
    (c : ℝ → n → ℂ) (z : ℝ) (j : n) :
    coupledSchrodingerResidual U (Matrix.diagonal γDiag) c z j =
      deriv (deriv c) z j + ((γ ^ 2 - ‖b₀ + k j‖ ^ 2 : ℝ) : ℂ) * c z j +
        ∑ l : n, U z j l * c z l := by
  rw [coupledSchrodingerResidual_apply]
  have hdiag : (Matrix.diagonal γDiag ^ 2) = Matrix.diagonal (fun i ↦ γDiag i ^ 2) := by
    rw [sq, Matrix.diagonal_mul_diagonal]
    ext i l
    by_cases hil : i = l <;> simp [hil, sq]
  have hsum : ∑ l : n, (U z + Matrix.diagonal γDiag ^ 2) j l * c z l =
      ∑ l : n, U z j l * c z l + ((γ ^ 2 - ‖b₀ + k j‖ ^ 2 : ℝ) : ℂ) * c z j := by
    rw [hdiag]
    simp [Matrix.add_apply, add_mul, Finset.sum_add_distrib, Matrix.diagonal_apply, hγ]
  rw [hsum]
  ring

end CoupledSchrodinger

section WaveDecomposition

variable {n : Type*} [Fintype n]

/-- Incident wave vector $\boldsymbol{\tau}(z) = (-\mathrm{i}\frac{\mathrm{d}}{\mathrm{d}z} +
\Gamma)\mathbf{c}(z)$. -/
@[expose] noncomputable def incidentWave (Γ : Matrix n n ℂ) (c : ℝ → n → ℂ) (z : ℝ) : n → ℂ :=
  (-I) • deriv c z + Γ *ᵥ c z

/-- Definitional expansion of `incidentWave`. -/
lemma incidentWave_def (Γ : Matrix n n ℂ) (c : ℝ → n → ℂ) (z : ℝ) :
    incidentWave Γ c z = (-I) • deriv c z + Γ *ᵥ c z := rfl

/-- Reflected wave vector $\boldsymbol{\rho}(z) = (\mathrm{i}\frac{\mathrm{d}}{\mathrm{d}z} +
\Gamma)\mathbf{c}(z)$. -/
@[expose] noncomputable def reflectedWave (Γ : Matrix n n ℂ) (c : ℝ → n → ℂ) (z : ℝ) : n → ℂ :=
  I • deriv c z + Γ *ᵥ c z

/-- Definitional expansion of `reflectedWave`. -/
lemma reflectedWave_def (Γ : Matrix n n ℂ) (c : ℝ → n → ℂ) (z : ℝ) :
    reflectedWave Γ c z = I • deriv c z + Γ *ᵥ c z := rfl

/-- Sum identity $\boldsymbol{\tau}(z) + \boldsymbol{\rho}(z) = 2\Gamma \mathbf{c}(z)$. -/
theorem incidentWave_add_reflectedWave (Γ : Matrix n n ℂ) (c : ℝ → n → ℂ) (z : ℝ) :
    incidentWave Γ c z + reflectedWave Γ c z = ((2 : ℂ) • Γ) *ᵥ c z := by
  ext j
  simp only [incidentWave_def, reflectedWave_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.smul_mulVec]
  ring

/-- Difference identity $\boldsymbol{\rho}(z) - \boldsymbol{\tau}(z) =
2\mathrm{i}\frac{\mathrm{d}}{\mathrm{d}z}\mathbf{c}(z)$. -/
theorem reflectedWave_sub_incidentWave (Γ : Matrix n n ℂ) (c : ℝ → n → ℂ) (z : ℝ) :
    reflectedWave Γ c z - incidentWave Γ c z = (2 * I) • deriv c z := by
  ext j
  simp only [incidentWave_def, reflectedWave_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- Recovery of $\mathbf{c}(z) = \frac{1}{2}\Gamma^{-1}(\boldsymbol{\tau}(z) +
\boldsymbol{\rho}(z))$ when $\Gamma$ is invertible. -/
theorem recoverCoeff_of_waves [DecidableEq n] {Γ : Matrix n n ℂ} (hΓ : IsUnit Γ)
    (c : ℝ → n → ℂ) (z : ℝ) :
    c z = ((1 / 2 : ℂ) • Γ⁻¹) *ᵥ (incidentWave Γ c z + reflectedWave Γ c z) := by
  have hdet : IsUnit Γ.det := (Matrix.isUnit_iff_isUnit_det Γ).mp hΓ
  rw [incidentWave_add_reflectedWave, Matrix.mulVec_mulVec, Matrix.smul_mul, mul_smul_comm,
    Matrix.nonsing_inv_mul _ hdet, smul_smul]
  norm_num

/-- Recovery of $\frac{\mathrm{d}}{\mathrm{d}z}\mathbf{c}(z) =
-\frac{\mathrm{i}}{2}(\boldsymbol{\rho}(z) - \boldsymbol{\tau}(z))$. -/
theorem recoverDeriv_of_waves (Γ : Matrix n n ℂ) (c : ℝ → n → ℂ) (z : ℝ) :
    deriv c z = (-(I / 2)) • (reflectedWave Γ c z - incidentWave Γ c z) := by
  rw [reflectedWave_sub_incidentWave, smul_smul]
  have h : -(I / 2) * (2 * I) = 1 := by
    calc -(I / 2) * (2 * I) = -(I * I) := by ring
      _ = 1 := by simp
  rw [h, one_smul]

/-- Top Robin boundary condition $\boldsymbol{\tau}(0) = e_{j_0}$ representing a unit-amplitude
incident plane wave in channel `j₀`. -/
@[expose] def HasTopIncidentBC [DecidableEq n] (Γ : Matrix n n ℂ) (c : ℝ → n → ℂ) (j₀ : n) : Prop :=
  incidentWave Γ c 0 = Pi.single j₀ 1

/-- Definitional expansion of `HasTopIncidentBC`. -/
lemma hasTopIncidentBC_def [DecidableEq n] (Γ : Matrix n n ℂ) (c : ℝ → n → ℂ) (j₀ : n) :
    HasTopIncidentBC Γ c j₀ = (incidentWave Γ c 0 = Pi.single j₀ 1) := rfl

/-- Bottom Robin boundary condition $\boldsymbol{\rho}(z_e) = \mathbf{0}$ encoding no upward
incoming wave from the bottom boundary $z = z_e$. -/
@[expose] def HasBottomReflectedBC (Γ : Matrix n n ℂ) (c : ℝ → n → ℂ) (zₑ : ℝ) : Prop :=
  reflectedWave Γ c zₑ = 0

/-- Definitional expansion of `HasBottomReflectedBC`. -/
lemma hasBottomReflectedBC_def (Γ : Matrix n n ℂ) (c : ℝ → n → ℂ) (zₑ : ℝ) :
    HasBottomReflectedBC Γ c zₑ = (reflectedWave Γ c zₑ = 0) := rfl

end WaveDecomposition

/-! ### 2. Diffraction Intensity / Rocking Curve -/

section DiffractionIntensity

/-- RHEED/TRHEPD reflected diffraction intensity $(\boldsymbol{\eta})_i$ in reciprocal rod `i`
at incident wavenumber `γ`, altitude `θ₀`, projected incident wavevector `b₀`, and top reflected
amplitude vector `ρ₀`. Vanishes for evanescent channels where `γ ^ 2 ≤ ‖b₀ + k i‖ ^ 2`. -/
@[expose] noncomputable def diffractionIntensity {d : ℕ} {n : Type*}
    (γ θ₀ : ℝ) (b₀ : EuclideanSpace ℝ (Fin d)) (k : n → EuclideanSpace ℝ (Fin d))
    (ρ₀ : n → ℂ) (i : n) : ℝ :=
  if γ ^ 2 > ‖b₀ + k i‖ ^ 2 then
    ‖ρ₀ i‖ ^ 2 * (Real.sin θ₀ * Real.sqrt (γ ^ 2 - ‖b₀‖ ^ 2)) /
      Real.sqrt (γ ^ 2 - ‖b₀ + k i‖ ^ 2)
  else 0

/-- Definitional expansion of `diffractionIntensity`. -/
lemma diffractionIntensity_def {d : ℕ} {n : Type*}
    (γ θ₀ : ℝ) (b₀ : EuclideanSpace ℝ (Fin d)) (k : n → EuclideanSpace ℝ (Fin d))
    (ρ₀ : n → ℂ) (i : n) :
    diffractionIntensity γ θ₀ b₀ k ρ₀ i =
      if γ ^ 2 > ‖b₀ + k i‖ ^ 2 then
        ‖ρ₀ i‖ ^ 2 * (Real.sin θ₀ * Real.sqrt (γ ^ 2 - ‖b₀‖ ^ 2)) /
          Real.sqrt (γ ^ 2 - ‖b₀ + k i‖ ^ 2)
      else 0 := rfl

/-- Evanescent reciprocal rods (`γ ^ 2 ≤ ‖b₀ + k i‖ ^ 2`) carry zero diffraction intensity. -/
@[simp, grind =]
theorem diffractionIntensity_eq_zero_of_evanescent {d : ℕ} {n : Type*}
    (γ θ₀ : ℝ) (b₀ : EuclideanSpace ℝ (Fin d)) (k : n → EuclideanSpace ℝ (Fin d))
    (ρ₀ : n → ℂ) {i : n} (hi : γ ^ 2 ≤ ‖b₀ + k i‖ ^ 2) :
    diffractionIntensity γ θ₀ b₀ k ρ₀ i = 0 := by
  simp [diffractionIntensity_def, not_lt.mpr hi]

/-- Diffraction intensity is nonnegative whenever `0 ≤ Real.sin θ₀`. -/
theorem diffractionIntensity_nonneg {d : ℕ} {n : Type*}
    (γ θ₀ : ℝ) (hθ₀ : 0 ≤ Real.sin θ₀) (b₀ : EuclideanSpace ℝ (Fin d))
    (k : n → EuclideanSpace ℝ (Fin d)) (ρ₀ : n → ℂ) (i : n) :
    0 ≤ diffractionIntensity γ θ₀ b₀ k ρ₀ i := by
  rw [diffractionIntensity_def]
  split_ifs with hi
  · refine div_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hθ₀ (Real.sqrt_nonneg _)))
      (Real.sqrt_nonneg _)
  · exact le_rfl

end DiffractionIntensity

/-! ### 3. First-Order Scattering-Wave Matrix ODE -/

section ScatteringODE

variable {n : Type*} [Fintype n]

/-- First-order $2n \times 2n$ block generator matrix $A$ in the $(\boldsymbol{\tau},
\boldsymbol{\rho})^\top$ scattering basis:
$A = \begin{pmatrix} \frac{\mathrm{i}}{2}U\Gamma^{-1} + \mathrm{i}\Gamma &
\frac{\mathrm{i}}{2}U\Gamma^{-1} \\ -\frac{\mathrm{i}}{2}U\Gamma^{-1} &
-\frac{\mathrm{i}}{2}U\Gamma^{-1} - \mathrm{i}\Gamma \end{pmatrix}$. -/
@[expose] noncomputable def scatteringGen [DecidableEq n] (U Γ : Matrix n n ℂ) :
    Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  let M := (I / 2) • (U * Γ⁻¹)
  Matrix.fromBlocks (M + I • Γ) M (-M) (-M - I • Γ)

/-- Definitional expansion of `scatteringGen`. -/
lemma scatteringGen_def [DecidableEq n] (U Γ : Matrix n n ℂ) :
    scatteringGen U Γ =
      Matrix.fromBlocks ((I / 2) • (U * Γ⁻¹) + I • Γ) ((I / 2) • (U * Γ⁻¹))
        (-((I / 2) • (U * Γ⁻¹))) (-((I / 2) • (U * Γ⁻¹)) - I • Γ) := rfl

/-- Joint scattering-wave state vector $(\boldsymbol{\tau}(z), \boldsymbol{\rho}(z))^\top \in
\mathbb{C}^{n \oplus n}$. -/
@[expose] noncomputable def waveState (Γ : Matrix n n ℂ) (c : ℝ → n → ℂ) (z : ℝ) : n ⊕ n → ℂ :=
  Sum.elim (incidentWave Γ c z) (reflectedWave Γ c z)

/-- Definitional expansion of `waveState`. -/
lemma waveState_def (Γ : Matrix n n ℂ) (c : ℝ → n → ℂ) (z : ℝ) :
    waveState Γ c z = Sum.elim (incidentWave Γ c z) (reflectedWave Γ c z) := rfl

@[simp, grind =]
lemma waveState_inl (Γ : Matrix n n ℂ) (c : ℝ → n → ℂ) (z : ℝ) (j : n) :
    waveState Γ c z (Sum.inl j) = incidentWave Γ c z j := rfl

@[simp, grind =]
lemma waveState_inr (Γ : Matrix n n ℂ) (c : ℝ → n → ℂ) (z : ℝ) (j : n) :
    waveState Γ c z (Sum.inr j) = reflectedWave Γ c z j := rfl

private lemma deriv_pi_apply {ι : Type*} {f : ℝ → ι → ℂ} {z : ℝ}
    (hf : DifferentiableAt ℝ f z) (j : ι) :
    deriv f z j = deriv (fun t ↦ f t j) z :=
  congr_fun (deriv_pi fun i ↦ differentiableAt_pi.mp hf i) j

private lemma deriv_mulVec_const (Γ : Matrix n n ℂ) {c : ℝ → n → ℂ} {z : ℝ}
    (hc : DifferentiableAt ℝ c z) :
    deriv (fun t ↦ Γ *ᵥ c t) z = Γ *ᵥ deriv c z := by
  have hdiff : DifferentiableAt ℝ (fun t ↦ Γ *ᵥ c t) z := by
    rw [differentiableAt_pi]
    intro i
    simp only [Matrix.mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun k _ ↦
      (differentiableAt_pi.mp hc k).const_mul (Γ i k)
  ext j
  rw [deriv_pi_apply hdiff j]
  simp only [Matrix.mulVec, dotProduct]
  rw [deriv_fun_sum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [deriv_const_mul (Γ j k) (differentiableAt_pi.mp hc k), ← deriv_pi_apply hc k]
  · intro k _
    exact (differentiableAt_pi.mp hc k).const_mul (Γ j k)

private lemma deriv_incidentWave_eq (Γ : Matrix n n ℂ) {c : ℝ → n → ℂ} {z : ℝ}
    (hc : DifferentiableAt ℝ c z) (hc' : DifferentiableAt ℝ (deriv c) z) :
    deriv (incidentWave Γ c) z = (-I) • deriv (deriv c) z + Γ *ᵥ deriv c z := by
  have h1 : DifferentiableAt ℝ ((-I) • deriv c) z := hc'.const_smul (-I)
  have h2 : DifferentiableAt ℝ (fun t ↦ Γ *ᵥ c t) z := by
    rw [differentiableAt_pi]
    intro j
    simp only [Matrix.mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun k _ ↦
      (differentiableAt_pi.mp hc k).const_mul (Γ j k)
  change deriv ((-I) • deriv c + fun t ↦ Γ *ᵥ c t) z = _
  rw [deriv_add h1 h2, deriv_const_smul (-I) hc', deriv_mulVec_const Γ hc]

private lemma deriv_reflectedWave_eq (Γ : Matrix n n ℂ) {c : ℝ → n → ℂ} {z : ℝ}
    (hc : DifferentiableAt ℝ c z) (hc' : DifferentiableAt ℝ (deriv c) z) :
    deriv (reflectedWave Γ c) z = I • deriv (deriv c) z + Γ *ᵥ deriv c z := by
  have h1 : DifferentiableAt ℝ (I • deriv c) z := hc'.const_smul I
  have h2 : DifferentiableAt ℝ (fun t ↦ Γ *ᵥ c t) z := by
    rw [differentiableAt_pi]
    intro j
    simp only [Matrix.mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun k _ ↦
      (differentiableAt_pi.mp hc k).const_mul (Γ j k)
  change deriv (I • deriv c + fun t ↦ Γ *ᵥ c t) z = _
  rw [deriv_add h1 h2, deriv_const_smul I hc', deriv_mulVec_const Γ hc]

/-- First-order ODE for the incident wave $\boldsymbol{\tau}(z)$ along solutions of the coupled
second-order Schrödinger equation. -/
theorem deriv_incidentWave_of_secondOrderODE [DecidableEq n]
    {U : ℝ → Matrix n n ℂ} {Γ : Matrix n n ℂ}
    (hΓ : IsUnit Γ) {c : ℝ → n → ℂ} {z : ℝ}
    (hc : DifferentiableAt ℝ c z) (hc' : DifferentiableAt ℝ (deriv c) z)
    (hode : coupledSchrodingerResidual U Γ c z = 0) :
    deriv (incidentWave Γ c) z =
      ((I / 2) • (U z * Γ⁻¹)) *ᵥ (incidentWave Γ c z + reflectedWave Γ c z) +
        (I • Γ) *ᵥ incidentWave Γ c z := by
  have hdet : IsUnit Γ.det := (Matrix.isUnit_iff_isUnit_det Γ).mp hΓ
  have hc'' : deriv (deriv c) z = -((U z + Γ ^ 2) *ᵥ c z) :=
    eq_neg_of_add_eq_zero_left hode
  have hΓ2 : (Γ ^ 2) * ((1 / 2 : ℂ) • Γ⁻¹) = (1 / 2 : ℂ) • Γ := by
    rw [sq, mul_smul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  set w := incidentWave Γ c z + reflectedWave Γ c z
  rw [deriv_incidentWave_eq Γ hc hc', hc'', recoverCoeff_of_waves hΓ c z,
    recoverDeriv_of_waves Γ c z, Matrix.add_mulVec,
    Matrix.mulVec_mulVec w (Γ ^ 2) ((1 / 2 : ℂ) • Γ⁻¹),
    Matrix.mulVec_mulVec w (U z) ((1 / 2 : ℂ) • Γ⁻¹),
    mul_smul_comm, hΓ2, Matrix.mulVec_smul]
  ext j
  simp only [w, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Matrix.smul_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_sub, Pi.sub_apply, smul_eq_mul]
  ring_nf

/-- First-order ODE for the reflected wave $\boldsymbol{\rho}(z)$ along solutions of the coupled
second-order Schrödinger equation. -/
theorem deriv_reflectedWave_of_secondOrderODE [DecidableEq n]
    {U : ℝ → Matrix n n ℂ} {Γ : Matrix n n ℂ}
    (hΓ : IsUnit Γ) {c : ℝ → n → ℂ} {z : ℝ}
    (hc : DifferentiableAt ℝ c z) (hc' : DifferentiableAt ℝ (deriv c) z)
    (hode : coupledSchrodingerResidual U Γ c z = 0) :
    deriv (reflectedWave Γ c) z =
      (-((I / 2) • (U z * Γ⁻¹))) *ᵥ (incidentWave Γ c z + reflectedWave Γ c z) -
        (I • Γ) *ᵥ reflectedWave Γ c z := by
  have hdet : IsUnit Γ.det := (Matrix.isUnit_iff_isUnit_det Γ).mp hΓ
  have hc'' : deriv (deriv c) z = -((U z + Γ ^ 2) *ᵥ c z) :=
    eq_neg_of_add_eq_zero_left hode
  have hΓ2 : (Γ ^ 2) * ((1 / 2 : ℂ) • Γ⁻¹) = (1 / 2 : ℂ) • Γ := by
    rw [sq, mul_smul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  set w := incidentWave Γ c z + reflectedWave Γ c z
  rw [deriv_reflectedWave_eq Γ hc hc', hc'', recoverCoeff_of_waves hΓ c z,
    recoverDeriv_of_waves Γ c z, Matrix.add_mulVec,
    Matrix.mulVec_mulVec w (Γ ^ 2) ((1 / 2 : ℂ) • Γ⁻¹),
    Matrix.mulVec_mulVec w (U z) ((1 / 2 : ℂ) • Γ⁻¹),
    mul_smul_comm, hΓ2, Matrix.mulVec_smul]
  ext j
  simp only [w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Matrix.smul_mulVec,
    Matrix.neg_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub, smul_eq_mul]
  ring_nf

/-- Equivalence of the coupled second-order ODE (`eq:sch3`) and the $2n \times 2n$ block
scattering ODE $\frac{\mathrm{d}}{\mathrm{d}z}\begin{pmatrix} \boldsymbol{\tau}(z) \\
\boldsymbol{\rho}(z) \end{pmatrix} = A(z)\begin{pmatrix} \boldsymbol{\tau}(z) \\
\boldsymbol{\rho}(z) \end{pmatrix}$ (`eq:tr1`). -/
theorem deriv_waveState_eq_scatteringGen_mulVec [DecidableEq n]
    {U : ℝ → Matrix n n ℂ} {Γ : Matrix n n ℂ}
    (hΓ : IsUnit Γ) {c : ℝ → n → ℂ} {z : ℝ}
    (hc : DifferentiableAt ℝ c z) (hc' : DifferentiableAt ℝ (deriv c) z)
    (hode : coupledSchrodingerResidual U Γ c z = 0) :
    deriv (waveState Γ c) z = scatteringGen (U z) Γ *ᵥ waveState Γ c z := by
  have hτ_diff : DifferentiableAt ℝ (incidentWave Γ c) z := by
    refine (hc'.const_smul (-I)).add ?_
    rw [differentiableAt_pi]
    intro j
    simp only [Matrix.mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun k _ ↦
      (differentiableAt_pi.mp hc k).const_mul (Γ j k)
  have hρ_diff : DifferentiableAt ℝ (reflectedWave Γ c) z := by
    refine (hc'.const_smul I).add ?_
    rw [differentiableAt_pi]
    intro j
    simp only [Matrix.mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun k _ ↦
      (differentiableAt_pi.mp hc k).const_mul (Γ j k)
  have hw_diff : DifferentiableAt ℝ (waveState Γ c) z := by
    rw [differentiableAt_pi]
    rintro (j | j)
    · exact differentiableAt_pi.mp hτ_diff j
    · exact differentiableAt_pi.mp hρ_diff j
  rw [scatteringGen_def, waveState_def, Matrix.fromBlocks_mulVec]
  ext (j | j)
  · rw [deriv_pi_apply hw_diff (Sum.inl j)]
    have hcomp : (fun t ↦ waveState Γ c t (Sum.inl j)) = fun t ↦ incidentWave Γ c t j := rfl
    rw [hcomp, ← deriv_pi_apply hτ_diff j,
      deriv_incidentWave_of_secondOrderODE hΓ hc hc' hode]
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_def, Matrix.mulVec_add,
      Matrix.add_mulVec, Pi.add_apply]
    ring
  · rw [deriv_pi_apply hw_diff (Sum.inr j)]
    have hcomp : (fun t ↦ waveState Γ c t (Sum.inr j)) = fun t ↦ reflectedWave Γ c t j := rfl
    rw [hcomp, ← deriv_pi_apply hρ_diff j,
      deriv_reflectedWave_of_secondOrderODE hΓ hc hc' hode]
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_def, Matrix.mulVec_add,
      Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.add_mulVec, Pi.sub_apply, Pi.neg_apply,
      Pi.add_apply]
    ring

end ScatteringODE

/-! ### 4. Rocking-Curve Relative Error Metrics -/

section RockingCurveError

/-- Relative maximum-norm rocking-curve discrepancy
$\frac{\max_{\mathbf{b}_0 \in B_0} \|\hat{\boldsymbol{\eta}}(\mathbf{b}_0) -
\boldsymbol{\eta}_{\mathrm{ref}}(\mathbf{b}_0)\|}
{\max_{\mathbf{b}_0 \in B_0} \|\boldsymbol{\eta}_{\mathrm{ref}}(\mathbf{b}_0)\|}$
(`eorig` / `eacc` in Section 4) over a nonempty finite set `B₀` of incident wavevectors. -/
@[expose] noncomputable def rockingCurveRelError {W E : Type*} [SeminormedAddCommGroup E]
    (B₀ : Finset W) (hB₀ : B₀.Nonempty) (ηHat ηRef : W → E) : ℝ :=
  (B₀.sup' hB₀ fun b₀ ↦ ‖ηHat b₀ - ηRef b₀‖) / (B₀.sup' hB₀ fun b₀ ↦ ‖ηRef b₀‖)

/-- Definitional expansion of `rockingCurveRelError`. -/
lemma rockingCurveRelError_def {W E : Type*} [SeminormedAddCommGroup E]
    (B₀ : Finset W) (hB₀ : B₀.Nonempty) (ηHat ηRef : W → E) :
    rockingCurveRelError B₀ hB₀ ηHat ηRef =
      (B₀.sup' hB₀ fun b₀ ↦ ‖ηHat b₀ - ηRef b₀‖) / (B₀.sup' hB₀ fun b₀ ↦ ‖ηRef b₀‖) := rfl

/-- Nonnegativity of `rockingCurveRelError`. -/
theorem rockingCurveRelError_nonneg {W E : Type*} [SeminormedAddCommGroup E]
    (B₀ : Finset W) (hB₀ : B₀.Nonempty) (ηHat ηRef : W → E) :
    0 ≤ rockingCurveRelError B₀ hB₀ ηHat ηRef := by
  obtain ⟨b₀, hb₀⟩ := hB₀
  refine div_nonneg ?_ ?_
  · exact le_trans (norm_nonneg _) (Finset.le_sup' (fun b ↦ ‖ηHat b - ηRef b‖) hb₀)
  · exact le_trans (norm_nonneg _) (Finset.le_sup' (fun b ↦ ‖ηRef b‖) hb₀)

/-- Exact recovery (`ηHat = ηRef`) yields zero relative rocking-curve error. -/
@[simp, grind =]
theorem rockingCurveRelError_self_eq_zero {W E : Type*} [SeminormedAddCommGroup E]
    (B₀ : Finset W) (hB₀ : B₀.Nonempty) (ηRef : W → E) :
    rockingCurveRelError B₀ hB₀ ηRef ηRef = 0 := by
  rw [rockingCurveRelError_def]
  have hnum : (B₀.sup' hB₀ fun b₀ ↦ ‖ηRef b₀ - ηRef b₀‖) = 0 := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro b _
      simp
    · obtain ⟨b₀, hb₀⟩ := hB₀
      exact le_trans (norm_nonneg _) (Finset.le_sup' (fun b ↦ ‖ηRef b - ηRef b‖) hb₀)
  rw [hnum, zero_div]

end RockingCurveError

end Papers.arxiv_2306_00271
