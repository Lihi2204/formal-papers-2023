module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingtian Liu, Élie Awwad, Yves Jaouën,
   "Multi-dimensional Energy Limitation in Sphere Shaping for Nonlinear Interference Noise
   Mitigation", arXiv:2311.17726 (v1), https://arxiv.org/abs/2311.17726v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SphereShaping.Basic
public import PaperLib.InformationTheory.Coding.SphereShaping.Dispersion
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coupled Manakov Fiber Propagation, SSFM Operators, and Finite-Length $\mathrm{AIR}_N$

This module formalizes the continuous dual-polarization optical fiber propagation model,
Split-Step Fourier Method (SSFM) operators, link dispersion and SNR conversions, and
finite-block-length Achievable Information Rate ($\mathrm{AIR}_N$) trade-offs studied in
`arXiv:2311.17726v1` (Sections III.A and III.B), proved under standard Lean axioms:

1. **Coupled Manakov / Nonlinear Schrödinger PDE** (`manakovKerrTerm`, `manakovResidual`,
   `IsManakovSolution`): dual-polarization optical field envelope
   $A : \mathbb{R} \times \mathbb{R} \to \mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`), exact
   skew-Hermitian cancellation of the Kerr nonlinearity (`re_inner_manakovKerrTerm_eq_zero`),
   instantaneous $4$-dimensional power balance (`hasDerivAt_normSq_of_isManakovSolution`), and
   pure exponential power decay $e^{-\alpha z} \|A(0, t)\|^2$ in the zero-dispersion limit
   $\beta_2 = 0$ (`normSq_eq_exp_neg_mul_of_zeroDispersion`) as well as total pulse energy
   decay (`integral_normSq_eq_exp_neg_mul_of_zeroDispersion`).
2. **Split-Step Fourier Method (SSFM) Operators** (`ssfmNonlinearStep`, `ssfmAttenuationStep`):
   exact preservation of instantaneous $4$-dimensional optical power under the nonlinear Kerr
   substep (`normSq_ssfmNonlinearStep`) and exact exponential attenuation under the linear loss
   substep (`normSq_ssfmAttenuationStep`).
3. **Fiber Dispersion Conversion and Link Capacity** (`groupVelocityDispersion`,
   `linearSNRFromDb`, `awgnShannonCapacity4D`): sign characterization of anomalous dispersion
   $\beta_2 = -\lambda_0^2 D / (2 \pi c) < 0$ for standard single-mode fiber ($D > 0$), linear
   SNR conversion from decibels, and strict monotonicity of $4$-dimensional AWGN capacity
   $2 \log_2(1 + \mathrm{SNR})$.
4. **Finite-Block-Length Achievable Information Rate** (`finiteLengthAIR4D`): coupling of
   $4$-dimensional GMI with the finite-length shaping rate loss
   `SphereShaping.finiteLengthRateLoss`, proving the upper bound
   $\mathrm{AIR}_N \le \mathrm{GMI}_{4\mathrm{D}}$ (`finiteLengthAIR4D_le_gmi4D`) and the exact
   GMI-gain vs. rate-loss threshold (`finiteLengthAIR4D_lt_iff`).
5. **Non-Vacuity Witnesses** (`manakovNonlinearPlaneWave`, `manakov_nonvacuity_witness`,
   `manakov_damped_nonlinear_witness`): explicit smooth constant-envelope plane-wave solutions of
   the full nonlinear Manakov PDE with nonzero Kerr coefficient $\gamma$ and dispersion $\beta_2$.

## Main declarations

* `Papers.arxiv_2311_17726.manakovKerrTerm`, `Papers.arxiv_2311_17726.manakovResidual`,
  `Papers.arxiv_2311_17726.IsManakovSolution`,
  `Papers.arxiv_2311_17726.re_inner_manakovKerrTerm_eq_zero`,
  `Papers.arxiv_2311_17726.hasDerivAt_normSq_of_isManakovSolution`,
  `Papers.arxiv_2311_17726.hasDerivAt_normSq_of_isManakovSolution_zeroDispersion`,
  `Papers.arxiv_2311_17726.normSq_eq_exp_neg_mul_of_zeroDispersion`,
  `Papers.arxiv_2311_17726.integral_normSq_eq_exp_neg_mul_of_zeroDispersion`.
* `Papers.arxiv_2311_17726.ssfmNonlinearStep`, `Papers.arxiv_2311_17726.ssfmAttenuationStep`,
  `Papers.arxiv_2311_17726.normSq_ssfmNonlinearStep`,
  `Papers.arxiv_2311_17726.normSq_ssfmAttenuationStep`,
  `Papers.arxiv_2311_17726.normSq_ssfmAttenuationStep_ssfmNonlinearStep`.
* `Papers.arxiv_2311_17726.groupVelocityDispersion`,
  `Papers.arxiv_2311_17726.groupVelocityDispersion_neg_of_pos`,
  `Papers.arxiv_2311_17726.linearSNRFromDb`, `Papers.arxiv_2311_17726.linearSNRFromDb_pos`,
  `Papers.arxiv_2311_17726.awgnShannonCapacity4D`,
  `Papers.arxiv_2311_17726.awgnShannonCapacity4D_strictMono`.
* `Papers.arxiv_2311_17726.finiteLengthAIR4D`,
  `Papers.arxiv_2311_17726.finiteLengthAIR4D_le_gmi4D`,
  `Papers.arxiv_2311_17726.finiteLengthAIR4D_lt_iff`,
  `Papers.arxiv_2311_17726.finiteLengthAIR4D_energyShapedCodebook_true`.
* `Papers.arxiv_2311_17726.manakovNonlinearPlaneWave`,
  `Papers.arxiv_2311_17726.isManakovSolution_manakovNonlinearPlaneWave`,
  `Papers.arxiv_2311_17726.manakov_nonvacuity_witness`,
  `Papers.arxiv_2311_17726.manakov_damped_nonlinear_witness`,
  `Papers.arxiv_2311_17726.blockBand4D_air_witness`.

## Source correspondence

Corresponds to `arXiv:2311.17726v1` Section III ("Simulation setup and results"):
* Section III.A (Single-span $205$-km $50$-GBaud transmission: Manakov/NLSE propagation, SSFM
  integration, SSMF link parameters, and finite-length $\mathrm{AIR}_N$):
  `manakovKerrTerm`, `manakovResidual`, `IsManakovSolution`, `ssfmNonlinearStep`,
  `ssfmAttenuationStep`, `groupVelocityDispersion`, `linearSNRFromDb`, `awgnShannonCapacity4D`,
  `finiteLengthAIR4D`, `finiteLengthAIR4D_lt_iff`.
* Section III.B ($5 \times 80$-km multi-span $110$-GBaud transmission: zero-dispersion power
  preservation vs. chromatic-dispersion envelope distortion and $\mathrm{AIR}_N$ rate-loss
  trade-off): `re_inner_manakovKerrTerm_eq_zero`, `hasDerivAt_normSq_of_isManakovSolution`,
  `normSq_eq_exp_neg_mul_of_zeroDispersion`, `finiteLengthAIR4D_le_gmi4D`,
  `finiteLengthAIR4D_lt_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_17726

open PaperLib.InformationTheory

/-! ### 1. Coupled Manakov / Nonlinear Schrödinger Optical Fiber Model -/

section ManakovPDE

open InnerProductSpace

/-- Instantaneous Manakov-PMD Kerr nonlinear operator
$i \frac{8}{9} \gamma \|u\|^2 u$ acting on a dual-polarization complex optical field envelope
$u \in \mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`). -/
noncomputable def manakovKerrTerm (γ : ℝ) (u : EuclideanSpace ℂ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) :=
  (Complex.I * (((8 / 9 : ℝ) * γ * ‖u‖ ^ 2 : ℝ) : ℂ)) • u

/-- Definitional unfolding of `manakovKerrTerm`. -/
theorem manakovKerrTerm_def (γ : ℝ) (u : EuclideanSpace ℂ (Fin 2)) :
    manakovKerrTerm γ u = (Complex.I * (((8 / 9 : ℝ) * γ * ‖u‖ ^ 2 : ℝ) : ℂ)) • u :=
  rfl

/-- Differential residual of the coupled Manakov equation
$\partial_z A + \frac{\alpha}{2} A + i \frac{\beta_2}{2} \partial_t^2 A -
i \frac{8}{9} \gamma \|A\|^2 A$ at propagation distance `z` and retarded time `t`, for
attenuation `α`, group-velocity dispersion `β₂`, and Kerr nonlinearity `γ`. -/
noncomputable def manakovResidual (α β₂ γ : ℝ) (A : ℝ → ℝ → EuclideanSpace ℂ (Fin 2))
    (z t : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  deriv (fun ζ ↦ A ζ t) z + (((α / 2 : ℝ) : ℂ)) • A z t +
    (Complex.I * (((β₂ / 2 : ℝ) : ℂ))) • deriv (deriv (A z)) t -
    manakovKerrTerm γ (A z t)

/-- Definitional unfolding of `manakovResidual`. -/
theorem manakovResidual_def (α β₂ γ : ℝ) (A : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)) (z t : ℝ) :
    manakovResidual α β₂ γ A z t =
      deriv (fun ζ ↦ A ζ t) z + (((α / 2 : ℝ) : ℂ)) • A z t +
        (Complex.I * (((β₂ / 2 : ℝ) : ℂ))) • deriv (deriv (A z)) t -
        manakovKerrTerm γ (A z t) :=
  rfl

/-- Predicate asserting that `A : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)` satisfies the coupled
Manakov equation pointwise across all `(z, t) : ℝ × ℝ`. -/
def IsManakovSolution (α β₂ γ : ℝ) (A : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)) : Prop :=
  ∀ z t : ℝ, manakovResidual α β₂ γ A z t = 0

/-- Definitional unfolding of `IsManakovSolution`. -/
theorem isManakovSolution_def (α β₂ γ : ℝ) (A : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)) :
    IsManakovSolution α β₂ γ A = ∀ z t : ℝ, manakovResidual α β₂ γ A z t = 0 :=
  rfl

private lemma re_inner_I_real_smul_self_eq_zero (r : ℝ) (u : EuclideanSpace ℂ (Fin 2)) :
    RCLike.re ⟪(Complex.I * (r : ℂ)) • u, u⟫_ℂ = 0 := by
  rw [inner_smul_left]
  change ((starRingEnd ℂ (Complex.I * (r : ℂ))) * ⟪u, u⟫_ℂ).re = 0
  have hconj : starRingEnd ℂ (Complex.I * (r : ℂ)) = -Complex.I * (r : ℂ) := by
    simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [hconj, Complex.mul_re]
  simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow]

/-- Skew-Hermitian orthogonality of the Manakov Kerr term: for every Kerr coefficient `γ` and
dual-polarization state `u`, the real part of `⟪manakovKerrTerm γ u, u⟫_ℂ` vanishes
identically, so the Kerr nonlinearity does zero instantaneous work on $4$-dimensional optical
power. -/
theorem re_inner_manakovKerrTerm_eq_zero (γ : ℝ) (u : EuclideanSpace ℂ (Fin 2)) :
    RCLike.re ⟪manakovKerrTerm γ u, u⟫_ℂ = 0 := by
  rw [manakovKerrTerm_def]
  exact re_inner_I_real_smul_self_eq_zero ((8 / 9 : ℝ) * γ * ‖u‖ ^ 2) u

/-- Instantaneous $4$-dimensional optical power evolution along a solution of the coupled
Manakov equation: at any `(z, t)` where `ζ ↦ A ζ t` is differentiable at `z`,
$\partial_z \|A(z, t)\|^2 = -\alpha \|A(z, t)\|^2 -
2 \mathrm{Re}\langle i \frac{\beta_2}{2} \partial_t^2 A(z, t), A(z, t)\rangle$. -/
theorem hasDerivAt_normSq_of_isManakovSolution {α β₂ γ : ℝ}
    {A : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (hA : IsManakovSolution α β₂ γ A) {z t : ℝ}
    (hz : DifferentiableAt ℝ (fun ζ ↦ A ζ t) z) :
    HasDerivAt (fun ζ ↦ ‖A ζ t‖ ^ 2)
      (-α * ‖A z t‖ ^ 2 -
        2 * RCLike.re ⟪(Complex.I * (((β₂ / 2 : ℝ) : ℂ))) • deriv (deriv (A z)) t, A z t⟫_ℂ)
      z := by
  have hnsq := hz.hasDerivAt.norm_sq
  have hres : manakovResidual α β₂ γ A z t = 0 := hA z t
  rw [manakovResidual_def] at hres
  have hdz : deriv (fun ζ ↦ A ζ t) z =
      manakovKerrTerm γ (A z t) - (((α / 2 : ℝ) : ℂ)) • A z t -
        (Complex.I * (((β₂ / 2 : ℝ) : ℂ))) • deriv (deriv (A z)) t := by
    rw [sub_eq_zero] at hres
    rw [← hres]
    abel
  have hre_inner : 2 * ⟪A z t, deriv (fun ζ ↦ A ζ t) z⟫_ℝ =
      -α * ‖A z t‖ ^ 2 -
        2 * RCLike.re ⟪(Complex.I * (((β₂ / 2 : ℝ) : ℂ))) • deriv (deriv (A z)) t, A z t⟫_ℂ := by
    rw [real_inner_comm]
    change 2 * RCLike.re ⟪deriv (fun ζ ↦ A ζ t) z, A z t⟫_ℂ = _
    rw [hdz, inner_sub_left, inner_sub_left, map_sub, map_sub, re_inner_manakovKerrTerm_eq_zero]
    have hα : RCLike.re ⟪(((α / 2 : ℝ) : ℂ)) • A z t, A z t⟫_ℂ = (α / 2) * ‖A z t‖ ^ 2 := by
      rw [inner_smul_left]
      change (((starRingEnd ℂ ((α / 2 : ℝ) : ℂ))) * ⟪A z t, A z t⟫_ℂ).re = _
      rw [Complex.conj_ofReal, Complex.re_ofReal_mul]
      congr 1
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (A z t)
    rw [hα]
    ring
  simpa only [hre_inner] using hnsq

/-- Zero-dispersion instantaneous $4$-dimensional power ODE: when $\beta_2 = 0$, every
$z$-differentiable Manakov solution satisfies
$\partial_z \|A(z, t)\|^2 = -\alpha \|A(z, t)\|^2$ pointwise in $t$, regardless of the Kerr
nonlinearity $\gamma$. -/
theorem hasDerivAt_normSq_of_isManakovSolution_zeroDispersion {α γ : ℝ}
    {A : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (hA : IsManakovSolution α 0 γ A) {z t : ℝ}
    (hz : DifferentiableAt ℝ (fun ζ ↦ A ζ t) z) :
    HasDerivAt (fun ζ ↦ ‖A ζ t‖ ^ 2) (-α * ‖A z t‖ ^ 2) z := by
  have h := hasDerivAt_normSq_of_isManakovSolution hA hz
  simp only [zero_div, Complex.ofReal_zero, mul_zero, zero_smul, inner_zero_left, map_zero,
    sub_zero] at h
  exact h

/-- Exact exponential power decay in zero-dispersion fiber propagation ($\beta_2 = 0$): for any
$z$-differentiable solution `A` of `IsManakovSolution α 0 γ A`, the instantaneous
$4$-dimensional optical power satisfies $\|A(z, t)\|^2 = e^{-\alpha z} \|A(0, t)\|^2$ for all
`z, t : ℝ`. -/
theorem normSq_eq_exp_neg_mul_of_zeroDispersion {α γ : ℝ}
    {A : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (hA : IsManakovSolution α 0 γ A)
    (hz : ∀ z t : ℝ, DifferentiableAt ℝ (fun ζ ↦ A ζ t) z)
    (z t : ℝ) :
    ‖A z t‖ ^ 2 = Real.exp (-α * z) * ‖A 0 t‖ ^ 2 := by
  let g : ℝ → ℝ := fun ζ ↦ Real.exp (α * ζ) * ‖A ζ t‖ ^ 2
  have hg_deriv : ∀ ζ : ℝ, HasDerivAt g 0 ζ := fun ζ ↦ by
    have hexp : HasDerivAt (fun x ↦ Real.exp (α * x)) (Real.exp (α * ζ) * α) ζ := by
      simpa using ((hasDerivAt_id ζ).const_mul α).exp
    have hpow := hasDerivAt_normSq_of_isManakovSolution_zeroDispersion hA (hz ζ t)
    have hmul := hexp.mul hpow
    have hzero : (Real.exp (α * ζ) * α) * ‖A ζ t‖ ^ 2 +
        Real.exp (α * ζ) * (-α * ‖A ζ t‖ ^ 2) = 0 := by ring
    rwa [hzero] at hmul
  have hmono : Monotone g := monotone_of_hasDerivAt_nonneg hg_deriv (fun _ ↦ le_rfl)
  have hanti : Antitone g := antitone_of_hasDerivAt_nonpos hg_deriv (fun _ ↦ le_rfl)
  have hg_const : g z = g 0 := by
    rcases le_total 0 z with h0z | hz0
    · exact le_antisymm (hanti h0z) (hmono h0z)
    · exact le_antisymm (hmono hz0) (hanti hz0)
  have hg0 : g 0 = ‖A 0 t‖ ^ 2 := by simp [g]
  have hgz : Real.exp (α * z) * ‖A z t‖ ^ 2 = ‖A 0 t‖ ^ 2 := by
    simpa [g, hg0] using hg_const
  calc ‖A z t‖ ^ 2
      = (Real.exp (-α * z) * Real.exp (α * z)) * ‖A z t‖ ^ 2 := by
          rw [← Real.exp_add]
          ring_nf
          simp
    _ = Real.exp (-α * z) * (Real.exp (α * z) * ‖A z t‖ ^ 2) := by ring
    _ = Real.exp (-α * z) * ‖A 0 t‖ ^ 2 := by rw [hgz]

/-- Total pulse energy decay in zero-dispersion fiber propagation ($\beta_2 = 0$): for any
$z$-differentiable solution `A` of `IsManakovSolution α 0 γ A`, the integrated $4$-dimensional
pulse energy satisfies $\int \|A(z, t)\|^2 \, dt = e^{-\alpha z} \int \|A(0, t)\|^2 \, dt$. -/
theorem integral_normSq_eq_exp_neg_mul_of_zeroDispersion {α γ : ℝ}
    {A : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (hA : IsManakovSolution α 0 γ A)
    (hz : ∀ z t : ℝ, DifferentiableAt ℝ (fun ζ ↦ A ζ t) z)
    (z : ℝ) :
    (∫ t : ℝ, ‖A z t‖ ^ 2) = Real.exp (-α * z) * (∫ t : ℝ, ‖A 0 t‖ ^ 2) := by
  have hpt : (fun t : ℝ ↦ ‖A z t‖ ^ 2) = fun t : ℝ ↦ Real.exp (-α * z) * ‖A 0 t‖ ^ 2 :=
    funext fun t ↦ normSq_eq_exp_neg_mul_of_zeroDispersion hA hz z t
  rw [hpt, MeasureTheory.integral_const_mul]

end ManakovPDE

/-! ### 2. Split-Step Fourier Method (SSFM) Operators -/

section SSFM

/-- Nonlinear Kerr substep operator of the Split-Step Fourier Method (SSFM) over step size `dz`,
applying the phase rotation $\exp(i \frac{8}{9} \gamma \|u\|^2 \, \Delta z)$ to `u`. -/
noncomputable def ssfmNonlinearStep (γ dz : ℝ) (u : EuclideanSpace ℂ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) :=
  Complex.exp (Complex.I * (((8 / 9 : ℝ) * γ * ‖u‖ ^ 2 * dz : ℝ) : ℂ)) • u

/-- Definitional unfolding of `ssfmNonlinearStep`. -/
theorem ssfmNonlinearStep_def (γ dz : ℝ) (u : EuclideanSpace ℂ (Fin 2)) :
    ssfmNonlinearStep γ dz u =
      Complex.exp (Complex.I * (((8 / 9 : ℝ) * γ * ‖u‖ ^ 2 * dz : ℝ) : ℂ)) • u :=
  rfl

/-- Linear attenuation substep operator of the Split-Step Fourier Method (SSFM) over step size
`dz`, scaling the dual-polarization envelope by $e^{-(\alpha / 2) \Delta z}$. -/
noncomputable def ssfmAttenuationStep (α dz : ℝ) (u : EuclideanSpace ℂ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) :=
  Real.exp (-(α / 2) * dz) • u

/-- Definitional unfolding of `ssfmAttenuationStep`. -/
theorem ssfmAttenuationStep_def (α dz : ℝ) (u : EuclideanSpace ℂ (Fin 2)) :
    ssfmAttenuationStep α dz u = Real.exp (-(α / 2) * dz) • u :=
  rfl

/-- Exact conservation of instantaneous $4$-dimensional optical power under the SSFM nonlinear
Kerr substep: `‖ssfmNonlinearStep γ dz u‖ ^ 2 = ‖u‖ ^ 2`. -/
@[simp]
theorem normSq_ssfmNonlinearStep (γ dz : ℝ) (u : EuclideanSpace ℂ (Fin 2)) :
    ‖ssfmNonlinearStep γ dz u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [ssfmNonlinearStep_def, norm_smul, mul_comm Complex.I _,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Exact exponential attenuation of instantaneous $4$-dimensional optical power under the SSFM
linear loss substep: `‖ssfmAttenuationStep α dz u‖ ^ 2 = Real.exp (-α * dz) * ‖u‖ ^ 2`. -/
@[simp]
theorem normSq_ssfmAttenuationStep (α dz : ℝ) (u : EuclideanSpace ℂ (Fin 2)) :
    ‖ssfmAttenuationStep α dz u‖ ^ 2 = Real.exp (-α * dz) * ‖u‖ ^ 2 := by
  rw [ssfmAttenuationStep_def, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
    ← Real.exp_nat_mul]
  congr 1
  ring_nf

/-- Combined power law for a dispersion-free SSFM step (nonlinear Kerr substep followed by linear
attenuation substep): `‖ssfmAttenuationStep α dz (ssfmNonlinearStep γ dz u)‖ ^ 2 =
Real.exp (-α * dz) * ‖u‖ ^ 2`. -/
theorem normSq_ssfmAttenuationStep_ssfmNonlinearStep (α γ dz : ℝ)
    (u : EuclideanSpace ℂ (Fin 2)) :
    ‖ssfmAttenuationStep α dz (ssfmNonlinearStep γ dz u)‖ ^ 2 =
      Real.exp (-α * dz) * ‖u‖ ^ 2 := by
  rw [normSq_ssfmAttenuationStep, normSq_ssfmNonlinearStep]

end SSFM

/-! ### 3. SSMF Dispersion Conversion, Link SNR, and 4D AWGN Capacity -/

section LinkParameters

/-- Group-velocity dispersion parameter $\beta_2 = -\frac{\lambda_0^2 D}{2 \pi c}$ converted
from dispersion coefficient `D`, carrier wavelength `lambda0`, and speed of light `c`. -/
noncomputable def groupVelocityDispersion (D lambda0 c : ℝ) : ℝ :=
  -(lambda0 ^ 2 * D) / (2 * Real.pi * c)

/-- Definitional unfolding of `groupVelocityDispersion`. -/
theorem groupVelocityDispersion_def (D lambda0 c : ℝ) :
    groupVelocityDispersion D lambda0 c = -(lambda0 ^ 2 * D) / (2 * Real.pi * c) :=
  rfl

/-- Anomalous dispersion regime of standard single-mode fiber (SSMF): whenever `0 < D`,
`0 < lambda0`, and `0 < c`, the group-velocity dispersion parameter
`groupVelocityDispersion D lambda0 c` is strictly negative ($\beta_2 < 0$). -/
theorem groupVelocityDispersion_neg_of_pos {D lambda0 c : ℝ}
    (hD : 0 < D) (hlam : 0 < lambda0) (hc : 0 < c) :
    groupVelocityDispersion D lambda0 c < 0 := by
  rw [groupVelocityDispersion_def]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (sq_pos_of_pos hlam) hD))
    (mul_pos (mul_pos two_pos Real.pi_pos) hc)

/-- Linear signal-to-noise ratio $10^{\mathrm{SNR}_{\mathrm{dB}} / 10}$ converted from decibels. -/
noncomputable def linearSNRFromDb (snrDb : ℝ) : ℝ :=
  (10 : ℝ) ^ (snrDb / 10)

/-- Definitional unfolding of `linearSNRFromDb`. -/
theorem linearSNRFromDb_def (snrDb : ℝ) :
    linearSNRFromDb snrDb = (10 : ℝ) ^ (snrDb / 10) :=
  rfl

/-- Linear SNR converted from decibels is strictly positive for all `snrDb : ℝ`. -/
theorem linearSNRFromDb_pos (snrDb : ℝ) : 0 < linearSNRFromDb snrDb := by
  rw [linearSNRFromDb_def]
  exact Real.rpow_pos_of_pos (by norm_num) _

/-- Linear SNR conversion `linearSNRFromDb` is strictly increasing in `snrDb`. -/
theorem linearSNRFromDb_strictMono : StrictMono linearSNRFromDb := by
  intro a b hab
  rw [linearSNRFromDb_def, linearSNRFromDb_def]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (div_lt_div_of_pos_right hab (by norm_num))

/-- Four-dimensional additive white Gaussian noise (AWGN) Shannon capacity
$2 \log_2(1 + \mathrm{SNR})$ in bits per $4$-dimensional dual-polarization symbol. -/
noncomputable def awgnShannonCapacity4D (snrLin : ℝ) : ℝ :=
  2 * Real.logb 2 (1 + snrLin)

/-- Definitional unfolding of `awgnShannonCapacity4D`. -/
theorem awgnShannonCapacity4D_def (snrLin : ℝ) :
    awgnShannonCapacity4D snrLin = 2 * Real.logb 2 (1 + snrLin) :=
  rfl

/-- Nonnegativity of `awgnShannonCapacity4D` for all nonnegative linear SNRs `0 ≤ snrLin`. -/
theorem awgnShannonCapacity4D_nonneg {snrLin : ℝ} (hsnr : 0 ≤ snrLin) :
    0 ≤ awgnShannonCapacity4D snrLin := by
  rw [awgnShannonCapacity4D_def]
  exact mul_nonneg (by norm_num) (Real.logb_nonneg one_lt_two (by linarith))

/-- Strict monotonicity of $4$-dimensional AWGN Shannon capacity on `[0, ∞)`: whenever
`0 ≤ snr₁` and `snr₁ < snr₂`, `awgnShannonCapacity4D snr₁ < awgnShannonCapacity4D snr₂`. -/
theorem awgnShannonCapacity4D_strictMono {snr₁ snr₂ : ℝ} (h₁ : 0 ≤ snr₁) (h₁₂ : snr₁ < snr₂) :
    awgnShannonCapacity4D snr₁ < awgnShannonCapacity4D snr₂ := by
  rw [awgnShannonCapacity4D_def, awgnShannonCapacity4D_def]
  exact mul_lt_mul_of_pos_left
    (Real.logb_lt_logb one_lt_two (by linarith) (by linarith)) (by norm_num)

end LinkParameters

/-! ### 4. Finite-Block-Length Achievable Information Rate ($\mathrm{AIR}_N$) -/

section FiniteLengthAIR

/-- Finite-block-length Achievable Information Rate $\mathrm{AIR}_N$ (in bits per
$4$-dimensional symbol) for a $4$-dimensional Generalized Mutual Information `gmi4D` and a
nonempty $1$-dimensional amplitude shaping codebook `C : Finset (Fin N → ℕ)` of block length
`N > 0`: $\mathrm{AIR}_N = \mathrm{GMI}_{4\mathrm{D}} - 4 R_{\mathrm{loss}}(C)$. -/
noncomputable def finiteLengthAIR4D {N : ℕ} (gmi4D : ℝ) (C : Finset (Fin N → ℕ))
    (hC : C.Nonempty) (hN : 0 < N) : ℝ :=
  gmi4D - 4 * SphereShaping.finiteLengthRateLoss C hC hN

/-- Definitional unfolding of `finiteLengthAIR4D`. -/
theorem finiteLengthAIR4D_def {N : ℕ} (gmi4D : ℝ) (C : Finset (Fin N → ℕ))
    (hC : C.Nonempty) (hN : 0 < N) :
    finiteLengthAIR4D gmi4D C hC hN =
      gmi4D - 4 * SphereShaping.finiteLengthRateLoss C hC hN :=
  rfl

/-- Rate-loss penalty bound: for every nonempty shaping codebook `C` of length `N > 0`, the
finite-block-length Achievable Information Rate never exceeds the underlying $4$-dimensional GMI,
`finiteLengthAIR4D gmi4D C hC hN ≤ gmi4D`. -/
theorem finiteLengthAIR4D_le_gmi4D {N : ℕ} (gmi4D : ℝ) (C : Finset (Fin N → ℕ))
    (hC : C.Nonempty) (hN : 0 < N) :
    finiteLengthAIR4D gmi4D C hC hN ≤ gmi4D := by
  rw [finiteLengthAIR4D_def]
  have hloss : 0 ≤ SphereShaping.finiteLengthRateLoss C hC hN :=
    SphereShaping.finiteLengthRateLoss_nonneg C hC hN
  linarith

/-- Exact trade-off characterization between nonlinear GMI gain and finite-block-length shaping
rate loss: codebook `C₂` achieves strictly higher $\mathrm{AIR}_N$ than codebook `C₁` if and
only if the $4$-dimensional GMI improvement `gmi₂ - gmi₁` strictly exceeds four times the
increase in $1$-dimensional shaping rate loss. -/
theorem finiteLengthAIR4D_lt_iff {N : ℕ} (gmi₁ gmi₂ : ℝ)
    (C₁ C₂ : Finset (Fin N → ℕ)) (hC₁ : C₁.Nonempty) (hC₂ : C₂.Nonempty) (hN : 0 < N) :
    finiteLengthAIR4D gmi₁ C₁ hC₁ hN < finiteLengthAIR4D gmi₂ C₂ hC₂ hN ↔
      4 * (SphereShaping.finiteLengthRateLoss C₂ hC₂ hN -
        SphereShaping.finiteLengthRateLoss C₁ hC₁ hN) < gmi₂ - gmi₁ := by
  rw [finiteLengthAIR4D_def, finiteLengthAIR4D_def]
  constructor <;> intro h <;> linarith

/-- Zero-penalty specialization for uniform unshaped product codebooks: when `C` is the full
product codebook over `A`, `finiteLengthAIR4D gmi4D C hC hN = gmi4D`. -/
theorem finiteLengthAIR4D_energyShapedCodebook_true (A : Finset ℕ) {N : ℕ} (gmi4D : ℝ)
    (hC : (SphereShaping.energyShapedCodebook A N (fun _ _ ↦ True)).Nonempty)
    (hN : 0 < N) :
    finiteLengthAIR4D gmi4D
      (SphereShaping.energyShapedCodebook A N (fun _ _ ↦ True)) hC hN = gmi4D := by
  rw [finiteLengthAIR4D_def,
    SphereShaping.finiteLengthRateLoss_energyShapedCodebook_true A hC hN,
    mul_zero, sub_zero]

end FiniteLengthAIR

/-! ### 5. Non-Vacuity Witnesses on Dual-Polarization Fields and 4D Codebooks -/

section NonVacuity

/-- Exact nonlinear constant-envelope plane-wave field
$A(z, t) = \exp\!\left(i \left(\left(\frac{\beta_2}{2}\omega^2 +
\frac{8}{9}\gamma\|u_0\|^2\right) z - \omega t\right)\right) u_0$ solving the lossless
coupled Manakov PDE for arbitrary dispersion `β₂`, Kerr nonlinearity `γ`, angular frequency
`ω`, and dual-polarization amplitude `u₀ : EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def manakovNonlinearPlaneWave (β₂ γ ω : ℝ) (u₀ : EuclideanSpace ℂ (Fin 2))
    (z t : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  Complex.exp
    (Complex.I * (((((β₂ / 2) * ω ^ 2 + (8 / 9 : ℝ) * γ * ‖u₀‖ ^ 2) * z - ω * t : ℝ) : ℂ))) •
    u₀

/-- Definitional unfolding of `manakovNonlinearPlaneWave`. -/
theorem manakovNonlinearPlaneWave_def (β₂ γ ω : ℝ) (u₀ : EuclideanSpace ℂ (Fin 2))
    (z t : ℝ) :
    manakovNonlinearPlaneWave β₂ γ ω u₀ z t =
      Complex.exp
        (Complex.I *
          (((((β₂ / 2) * ω ^ 2 + (8 / 9 : ℝ) * γ * ‖u₀‖ ^ 2) * z - ω * t : ℝ) : ℂ))) •
        u₀ :=
  rfl

/-- Constant $4$-dimensional instantaneous optical power of `manakovNonlinearPlaneWave`:
`‖manakovNonlinearPlaneWave β₂ γ ω u₀ z t‖ ^ 2 = ‖u₀‖ ^ 2` for all `z, t : ℝ`. -/
@[simp]
theorem normSq_manakovNonlinearPlaneWave (β₂ γ ω : ℝ) (u₀ : EuclideanSpace ℂ (Fin 2))
    (z t : ℝ) :
    ‖manakovNonlinearPlaneWave β₂ γ ω u₀ z t‖ ^ 2 = ‖u₀‖ ^ 2 := by
  rw [manakovNonlinearPlaneWave_def, norm_smul, mul_comm Complex.I _,
    Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma hasDerivAt_manakovNonlinearPlaneWave_z (β₂ γ ω : ℝ)
    (u₀ : EuclideanSpace ℂ (Fin 2)) (z t : ℝ) :
    HasDerivAt (fun ζ ↦ manakovNonlinearPlaneWave β₂ γ ω u₀ ζ t)
      ((Complex.exp
        (Complex.I *
          (((((β₂ / 2) * ω ^ 2 + (8 / 9 : ℝ) * γ * ‖u₀‖ ^ 2) * z - ω * t : ℝ) : ℂ))) *
        (Complex.I * ((((β₂ / 2) * ω ^ 2 + (8 / 9 : ℝ) * γ * ‖u₀‖ ^ 2 : ℝ) : ℂ)))) • u₀)
      z := by
  let k : ℝ := (β₂ / 2) * ω ^ 2 + (8 / 9 : ℝ) * γ * ‖u₀‖ ^ 2
  have hlin : HasDerivAt (fun ζ : ℝ ↦ k * ζ - ω * t) k z := by
    simpa using ((hasDerivAt_id z).const_mul k).sub_const (ω * t)
  have hc : HasDerivAt (fun ζ : ℝ ↦ ((k * ζ - ω * t : ℝ) : ℂ)) (k : ℂ) z :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z hlin
  have hmul : HasDerivAt (fun ζ : ℝ ↦ Complex.I * ((k * ζ - ω * t : ℝ) : ℂ))
      (Complex.I * (k : ℂ)) z := hc.const_mul Complex.I
  exact hmul.cexp.smul_const u₀

private lemma hasDerivAt_manakovNonlinearPlaneWave_t (β₂ γ ω : ℝ)
    (u₀ : EuclideanSpace ℂ (Fin 2)) (z t : ℝ) :
    HasDerivAt (fun τ ↦ manakovNonlinearPlaneWave β₂ γ ω u₀ z τ)
      ((Complex.exp
        (Complex.I *
          (((((β₂ / 2) * ω ^ 2 + (8 / 9 : ℝ) * γ * ‖u₀‖ ^ 2) * z - ω * t : ℝ) : ℂ))) *
        (Complex.I * ((-ω : ℝ) : ℂ))) • u₀)
      t := by
  let k : ℝ := (β₂ / 2) * ω ^ 2 + (8 / 9 : ℝ) * γ * ‖u₀‖ ^ 2
  have hlin : HasDerivAt (fun τ : ℝ ↦ k * z + (-ω) * τ) (-ω) t := by
    simpa using ((hasDerivAt_id t).const_mul (-ω)).const_add (k * z)
  have hc : HasDerivAt (fun τ : ℝ ↦ ((k * z - ω * τ : ℝ) : ℂ)) ((-ω : ℝ) : ℂ) t := by
    have hfun : (fun τ : ℝ ↦ ((k * z - ω * τ : ℝ) : ℂ)) =
        fun τ : ℝ ↦ ((k * z + (-ω) * τ : ℝ) : ℂ) := by
      ext τ; ring_nf
    rw [hfun]
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hlin
  have hmul : HasDerivAt (fun τ : ℝ ↦ Complex.I * ((k * z - ω * τ : ℝ) : ℂ))
      (Complex.I * ((-ω : ℝ) : ℂ)) t := hc.const_mul Complex.I
  exact hmul.cexp.smul_const u₀

private lemma hasDerivAt_deriv_manakovNonlinearPlaneWave_t (β₂ γ ω : ℝ)
    (u₀ : EuclideanSpace ℂ (Fin 2)) (z t : ℝ) :
    HasDerivAt (deriv (manakovNonlinearPlaneWave β₂ γ ω u₀ z))
      (((Complex.exp
        (Complex.I *
          (((((β₂ / 2) * ω ^ 2 + (8 / 9 : ℝ) * γ * ‖u₀‖ ^ 2) * z - ω * t : ℝ) : ℂ))) *
        (Complex.I * ((-ω : ℝ) : ℂ))) * (Complex.I * ((-ω : ℝ) : ℂ))) • u₀)
      t := by
  let k : ℝ := (β₂ / 2) * ω ^ 2 + (8 / 9 : ℝ) * γ * ‖u₀‖ ^ 2
  have hderiv_eq : deriv (manakovNonlinearPlaneWave β₂ γ ω u₀ z) =
      fun τ : ℝ ↦ (Complex.exp (Complex.I * ((k * z - ω * τ : ℝ) : ℂ)) *
        (Complex.I * ((-ω : ℝ) : ℂ))) • u₀ := by
    funext τ
    exact (hasDerivAt_manakovNonlinearPlaneWave_t β₂ γ ω u₀ z τ).deriv
  rw [hderiv_eq]
  have hlin : HasDerivAt (fun τ : ℝ ↦ k * z + (-ω) * τ) (-ω) t := by
    simpa using ((hasDerivAt_id t).const_mul (-ω)).const_add (k * z)
  have hc : HasDerivAt (fun τ : ℝ ↦ ((k * z - ω * τ : ℝ) : ℂ)) ((-ω : ℝ) : ℂ) t := by
    have hfun : (fun τ : ℝ ↦ ((k * z - ω * τ : ℝ) : ℂ)) =
        fun τ : ℝ ↦ ((k * z + (-ω) * τ : ℝ) : ℂ) := by
      ext τ; ring_nf
    rw [hfun]
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hlin
  have hmul : HasDerivAt (fun τ : ℝ ↦ Complex.I * ((k * z - ω * τ : ℝ) : ℂ))
      (Complex.I * ((-ω : ℝ) : ℂ)) t := hc.const_mul Complex.I
  exact (hmul.cexp.mul_const (Complex.I * ((-ω : ℝ) : ℂ))).smul_const u₀

/-- Exact solution verification: `manakovNonlinearPlaneWave β₂ γ ω u₀` satisfies
`IsManakovSolution 0 β₂ γ` for every dispersion `β₂`, Kerr nonlinearity `γ`, angular frequency
`ω`, and dual-polarization amplitude `u₀ : EuclideanSpace ℂ (Fin 2)`. -/
theorem isManakovSolution_manakovNonlinearPlaneWave (β₂ γ ω : ℝ)
    (u₀ : EuclideanSpace ℂ (Fin 2)) :
    IsManakovSolution 0 β₂ γ (manakovNonlinearPlaneWave β₂ γ ω u₀) := by
  intro z t
  rw [manakovResidual_def, manakovKerrTerm_def, normSq_manakovNonlinearPlaneWave,
    manakovNonlinearPlaneWave_def]
  rw [(hasDerivAt_manakovNonlinearPlaneWave_z β₂ γ ω u₀ z t).deriv,
    (hasDerivAt_deriv_manakovNonlinearPlaneWave_t β₂ γ ω u₀ z t).deriv]
  set E : ℂ := Complex.exp
    (Complex.I * (((((β₂ / 2) * ω ^ 2 + (8 / 9 : ℝ) * γ * ‖u₀‖ ^ 2) * z - ω * t : ℝ) : ℂ)))
  have h0 : (((0 / 2 : ℝ) : ℂ)) • (E • u₀) = 0 := by simp
  rw [h0, add_zero, smul_smul, smul_smul, ← add_smul, ← sub_smul]
  have hcoeff :
      E * (Complex.I * ((((β₂ / 2) * ω ^ 2 + (8 / 9 : ℝ) * γ * ‖u₀‖ ^ 2 : ℝ) : ℂ))) +
        Complex.I * (((β₂ / 2 : ℝ) : ℂ)) *
          ((E * (Complex.I * ((-ω : ℝ) : ℂ))) * (Complex.I * ((-ω : ℝ) : ℂ))) -
        Complex.I * (((8 / 9 : ℝ) * γ * ‖u₀‖ ^ 2 : ℝ) : ℂ) * E = 0 := by
    push_cast
    calc E * (Complex.I * ((β₂ : ℂ) / 2 * (ω : ℂ) ^ 2 + 8 / 9 * (γ : ℂ) * (‖u₀‖ : ℂ) ^ 2)) +
          Complex.I * ((β₂ : ℂ) / 2) *
            ((E * (Complex.I * -(ω : ℂ))) * (Complex.I * -(ω : ℂ))) -
          Complex.I * (8 / 9 * (γ : ℂ) * (‖u₀‖ : ℂ) ^ 2) * E
        = E * Complex.I * ((β₂ : ℂ) / 2) * (ω : ℂ) ^ 2 * (1 + Complex.I * Complex.I) := by ring
      _ = 0 := by simp
  rw [hcoeff, zero_smul]

/-- Non-vacuity witness for the coupled Manakov PDE with arbitrary dispersion `β₂` and nonzero
Kerr nonlinearity `γ`: there exists a smooth dual-polarization field `A` with unit
$4$-dimensional instantaneous power `‖A z t‖ ^ 2 = 1` everywhere solving
`IsManakovSolution 0 β₂ γ A`. -/
theorem manakov_nonvacuity_witness (β₂ γ : ℝ) :
    ∃ A : ℝ → ℝ → EuclideanSpace ℂ (Fin 2),
      (∀ z t : ℝ, DifferentiableAt ℝ (fun ζ ↦ A ζ t) z) ∧
      (∀ z t : ℝ, ‖A z t‖ ^ 2 = 1) ∧
      IsManakovSolution 0 β₂ γ A := by
  let u₀ : EuclideanSpace ℂ (Fin 2) := !₂[1, 0]
  have hu₀ : ‖u₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [u₀]
  refine ⟨manakovNonlinearPlaneWave β₂ γ 1 u₀, fun z t ↦ ?_, fun z t ↦ ?_,
    isManakovSolution_manakovNonlinearPlaneWave β₂ γ 1 u₀⟩
  · exact (hasDerivAt_manakovNonlinearPlaneWave_z β₂ γ 1 u₀ z t).differentiableAt
  · rw [normSq_manakovNonlinearPlaneWave, hu₀]

/-- Non-vacuity witness for the damped zero-dispersion nonlinear Manakov PDE (`α ≠ 0`, `β₂ = 0`,
and arbitrary Kerr nonlinearity `γ`): explicit self-phase-modulated exponentially decaying field
solving `IsManakovSolution α 0 γ` with strictly positive $4$-dimensional power
`‖A z t‖ ^ 2 = Real.exp (-α * z)`. -/
theorem manakov_damped_nonlinear_witness {α : ℝ} (hα : α ≠ 0) (γ : ℝ) :
    ∃ A : ℝ → ℝ → EuclideanSpace ℂ (Fin 2),
      (∀ z t : ℝ, DifferentiableAt ℝ (fun ζ ↦ A ζ t) z) ∧
      (∀ z t : ℝ, ‖A z t‖ ^ 2 = Real.exp (-α * z)) ∧
      IsManakovSolution α 0 γ A := by
  let u₀ : EuclideanSpace ℂ (Fin 2) := !₂[1, 0]
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hsq : ‖u₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [u₀]
    nlinarith [norm_nonneg u₀]
  let c : ℝ := (8 / 9 : ℝ) * γ
  let A : ℝ → ℝ → EuclideanSpace ℂ (Fin 2) := fun z _ ↦
    (((Real.exp (-(α / 2) * z) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((c * ((1 - Real.exp (-α * z)) / α) : ℝ) : ℂ))) • u₀
  have hnormSq : ∀ z t : ℝ, ‖A z t‖ ^ 2 = Real.exp (-α * z) := fun z _ ↦ by
    dsimp [A]
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one, hu₀_norm, mul_one,
      ← Real.exp_nat_mul]
    congr 1
    ring_nf
  have hderiv : ∀ z t : ℝ, HasDerivAt (fun ζ ↦ A ζ t)
      (((((Real.exp (-(α / 2) * z) * (-(α / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((c * ((1 - Real.exp (-α * z)) / α) : ℝ) : ℂ)) +
        ((Real.exp (-(α / 2) * z) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((c * ((1 - Real.exp (-α * z)) / α) : ℝ) : ℂ)) *
            (Complex.I * ((c * Real.exp (-α * z) : ℝ) : ℂ))))) • u₀) z := fun z _ ↦ by
    have hr1 : HasDerivAt (fun ζ : ℝ ↦ Real.exp (-(α / 2) * ζ))
        (Real.exp (-(α / 2) * z) * (-(α / 2))) z := by
      simpa using ((hasDerivAt_id z).const_mul (-(α / 2))).exp
    have hc1 : HasDerivAt (fun ζ : ℝ ↦ ((Real.exp (-(α / 2) * ζ) : ℝ) : ℂ))
        ((Real.exp (-(α / 2) * z) * (-(α / 2)) : ℝ) : ℂ) z :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z hr1
    have hr2 : HasDerivAt (fun ζ : ℝ ↦ c * ((1 - Real.exp (-α * ζ)) / α))
        (c * Real.exp (-α * z)) z := by
      have hexp : HasDerivAt (fun ζ : ℝ ↦ Real.exp (-α * ζ)) (Real.exp (-α * z) * (-α)) z := by
        simpa using ((hasDerivAt_id z).const_mul (-α)).exp
      have hdiv : HasDerivAt (fun ζ : ℝ ↦ (1 - Real.exp (-α * ζ)) / α)
          (-(Real.exp (-α * z) * (-α)) / α) z :=
        (hexp.const_sub 1).div_const α
      have hdiv' : -(Real.exp (-α * z) * (-α)) / α = Real.exp (-α * z) := by
        field_simp [hα]
      rw [hdiv'] at hdiv
      simpa using hdiv.const_mul c
    have hc2 : HasDerivAt (fun ζ : ℝ ↦ Complex.I * ((c * ((1 - Real.exp (-α * ζ)) / α) : ℝ) : ℂ))
        (Complex.I * ((c * Real.exp (-α * z) : ℝ) : ℂ)) z :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z hr2).const_mul Complex.I
    exact (hc1.mul hc2.cexp).smul_const u₀
  refine ⟨A, fun z t ↦ (hderiv z t).differentiableAt, hnormSq, fun z t ↦ ?_⟩
  rw [manakovResidual_def, manakovKerrTerm_def, hnormSq z t, (hderiv z t).deriv]
  have hdisp : (Complex.I * (((0 / 2 : ℝ) : ℂ))) • deriv (deriv (A z)) t = 0 := by simp
  rw [hdisp, add_zero]
  dsimp [A]
  set E₁ : ℂ := ((Real.exp (-(α / 2) * z) : ℝ) : ℂ)
  set E₂ : ℂ := Complex.exp (Complex.I * ((c * ((1 - Real.exp (-α * z)) / α) : ℝ) : ℂ))
  rw [← Complex.coe_smul (α / 2), smul_smul, smul_smul, ← add_smul, ← sub_smul]
  have hcoeff :
      ((Real.exp (-(α / 2) * z) * (-(α / 2)) : ℝ) : ℂ) * E₂ +
        E₁ * (E₂ * (Complex.I * ((c * Real.exp (-α * z) : ℝ) : ℂ))) +
        ((α / 2 : ℝ) : ℂ) * (E₁ * E₂) -
        Complex.I * (((8 / 9 : ℝ) * γ * Real.exp (-α * z) : ℝ) : ℂ) * (E₁ * E₂) = 0 := by
    dsimp [E₁, c]
    push_cast
    ring
  rw [hcoeff, zero_smul]

/-- Concrete $4$-dimensional block-band sphere-shaping codebook witness of length `8` (`2`
four-dimensional slots) over `SphereShaping.oddAmplitudeAlphabet 4`, shown nonempty via
`SphereShaping.essAlternatingWitness_mem_blockBand` and satisfying the $\mathrm{AIR}_N$
rate-loss upper bound. -/
theorem blockBand4D_air_witness (gmi4D : ℝ) :
    let C := SphereShaping.blockBandCodebook (SphereShaping.oddAmplitudeAlphabet 4)
      4 2 48 (fun i ↦ 4 + 28 * (i - 1)) (fun i ↦ 28 + 28 * (i - 1))
    ∃ hC : C.Nonempty, finiteLengthAIR4D gmi4D C hC (by decide) ≤ gmi4D := by
  intro C
  have hC : C.Nonempty :=
    ⟨SphereShaping.essAlternatingWitness, SphereShaping.essAlternatingWitness_mem_blockBand⟩
  exact ⟨hC, finiteLengthAIR4D_le_gmi4D gmi4D C hC (by decide)⟩

end NonVacuity

end Papers.arxiv_2311_17726
