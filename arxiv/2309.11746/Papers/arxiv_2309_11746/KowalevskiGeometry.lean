module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kiyoshi Sogo, "Discrete Spinning Tops -- Difference equations for Euler, Lagrange, and Kowalevski
tops", arXiv:2309.11746, https://arxiv.org/abs/2309.11746 (DOI: 10.7566/JPSJ.92.114002). Original
paper copyright (c) 2023 Kiyoshi Sogo, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2309_11746.DiscreteLagrange

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous Kowalevski Top and Sphere-Preserving Discretizations (A), (B), (C)

This module formalizes Section 3.1 and Section 3.2.2 part (1) of Kiyoshi Sogo,
*Discrete Spinning Tops -- Difference equations for Euler, Lagrange, and Kowalevski tops*
(`dKgeneric.tex`).

We formalize:
1. The normalized continuous Kowalevski top (`A = B = 2`, `C = 1`, `y₀ = z₀ = 0`, `mgx₀ = c₀`),
   its complex coordinates `ω = ω₁ + i ω₂`, `γ = γ₁ + i γ₂`, `ξ = ω² - c₀ γ`, the complex
   differential equations (3.3)–(3.5), and all four continuous conservation laws:
   `γ² = 1`, `2ℓ = 2(ω₁ γ₁ + ω₂ γ₂) + ω₃ γ₃`, `E = ω₁² + ω₂² + (1/2) ω₃² + c₀ γ₁`,
   and Kowalevski's integral `k² = |ξ|² = ξ ξ̄`.
2. All three methods for preserving `γ² = 1` in Section 3.2.2(1):
   - Method (A): BS scheme `γ' - γ = (h/2)(γ' + γ) × ω`, with explicit Cayley update, exact
     preservation of `γ²`, and explicit witness of time-reversal asymmetry.
   - Method (B): Stereographic coordinates `z = (γ₁ + i γ₂) / (1 + γ₃)` and inverse map
     `(2 z / (1 + |z|²), (1 - |z|²) / (1 + |z|²))`, proving automatic `γ² = 1`, mutual
     bijectivity away from the south pole `γ₃ = -1`, and exact derivation of the Riccati ODE
     `ż = (i/2)(ω - 2 ω₃ z - ω̄ z²)` (eq. (3.11)) and its conjugate from the Poisson equations.
   - Method (C): Instantaneous rotation matrix `R(θ)` (Rodrigues formula, eqs. (3.12)–(3.14)),
     proving `R(θ) ∈ SO(3)` (`R Rᵀ = I`, `Rᵀ R = I`, and `det R = 1`), exact preservation of `γ²`,
     the infinitesimal derivative `d/dh (R(h ω) γ)|_{h=0} = γ × ω` recovering the Poisson equation,
     and time-reversal asymmetry when `ω` varies.

## Main declarations

- `RigidBody.kowalevskiParams`, `RigidBody.IsKowalevskiSol`,
  `RigidBody.isKowalevskiSol_iff_components`, `RigidBody.kowalevskiComplexOmega`,
  `RigidBody.kowalevskiComplexGamma`, `RigidBody.kowalevskiXi`, `RigidBody.kowalevskiTwoEll`,
  `RigidBody.kowalevskiEnergy`, `RigidBody.IsKowalevskiSol.complex_odes`,
  `RigidBody.IsKowalevskiSol.hasDerivAt_xi`,
  `RigidBody.IsKowalevskiSol.kowalevski_four_conservation_laws`,
  `RigidBody.isKowalevskiSol_precession`, `RigidBody.isKowalevskiSol_separatrix`.
- Method (A): `RigidBody.IsGammaMethodAStep`, `RigidBody.gammaMethodAStep`,
  `RigidBody.isGammaMethodAStep_iff_eq`, `RigidBody.IsGammaMethodAStep.gamma_sq_eq`,
  `RigidBody.exists_gammaMethodA_not_timeReversal`.
- Method (B): `RigidBody.stereoToGamma`, `RigidBody.gammaToStereo`,
  `RigidBody.stereoToGamma_dot_self`, `RigidBody.stereoToGamma_gammaToStereo`,
  `RigidBody.gammaToStereo_stereoToGamma`, `RigidBody.hasDerivAt_gammaToStereo_of_poisson`,
  `RigidBody.hasDerivAt_star_gammaToStereo_of_poisson`, `RigidBody.stereoEulerStep`,
  `RigidBody.gammaMethodBStep`, `RigidBody.gammaMethodBStep_dot_self`,
  `RigidBody.exists_gammaMethodB_not_timeReversal`.
- Method (C): `RigidBody.rodriguesMatrix`, `RigidBody.rodriguesMatrix_mem_specialOrthogonalGroup`,
  `RigidBody.rodriguesMatrix_mulVec_dot_self`, `RigidBody.gammaMethodCStep`,
  `RigidBody.exists_gammaMethodC_not_timeReversal`, `RigidBody.hasDerivAt_gammaMethodCStep_zero`.

## Source correspondence

From `dKgeneric.tex` (Section 3.1 & Section 3.2.2(1),
lines 290–345 and 383–426):
- Normalized Kowalevski ODEs (`\label{K1}`, `\label{K2}`, lines 293–305):
  `kowalevskiParams`, `IsKowalevskiSol`, `isKowalevskiSol_iff_components`.
- Complex Kowalevski ODEs and `\label{Kxi}` (eqs. (3.3)–(3.6), lines 306–332):
  `IsKowalevskiSol.complex_odes`, `IsKowalevskiSol.hasDerivAt_xi`.
- Four Kowalevski conservation laws (lines 333–344):
  `IsKowalevskiSol.kowalevski_four_conservation_laws`.
- Method (A) (eq. (3.9), lines 386–390):
  `IsGammaMethodAStep`, `gammaMethodAStep`, `IsGammaMethodAStep.gamma_sq_eq`,
  `exists_gammaMethodA_not_timeReversal`.
- Method (B) stereographic coordinates & Riccati ODE (eqs. (3.10)–(3.11), lines 391–406, 424):
  `stereoToGamma`, `gammaToStereo`, `stereoToGamma_dot_self`,
  `stereoToGamma_gammaToStereo`, `gammaToStereo_stereoToGamma`,
  `hasDerivAt_gammaToStereo_of_poisson`, `stereoEulerStep`, `gammaMethodBStep`,
  `gammaMethodBStep_dot_self`, `exists_gammaMethodB_not_timeReversal`.
- Method (C) Rodrigues rotation matrix (eqs. (3.12)–(3.14), lines 408–425):
  `rodriguesMatrix`, `rodriguesMatrix_mem_specialOrthogonalGroup`,
  `rodriguesMatrix_mulVec_dot_self`, `exists_gammaMethodC_not_timeReversal`,
  `hasDerivAt_gammaMethodCStep_zero`.

-/

@[expose] public section

open Matrix Complex

namespace Papers.arxiv_2309_11746.RigidBody

/-! ### 1. Normalized Continuous Kowalevski Top and Complex Formulation (Section 3.1) -/

/-- Normalized Kowalevski top parameters `A = B = 2`, `C = 1`, `g = (c₀, 0, 0)`
(Sogo, Section 3.1). -/
def kowalevskiParams (c₀ : ℝ) : TopParams :=
  ⟨2, 2, 1, ![c₀, 0, 0]⟩

theorem kowalevskiParams_def (c₀ : ℝ) :
    kowalevskiParams c₀ = ⟨2, 2, 1, ![c₀, 0, 0]⟩ := rfl

/-- A differentiable curve `(ω, γ)` satisfies the normalized continuous Kowalevski top equations
(Sogo, eqs. (3.1)–(3.2)). -/
def IsKowalevskiSol (c₀ : ℝ) (ω γ : ℝ → Fin 3 → ℝ) : Prop :=
  IsEulerPoissonSol (kowalevskiParams c₀) ω γ

theorem isKowalevskiSol_def (c₀ : ℝ) (ω γ : ℝ → Fin 3 → ℝ) :
    IsKowalevskiSol c₀ ω γ ↔ IsEulerPoissonSol (kowalevskiParams c₀) ω γ := Iff.rfl

/-- Exact equivalence between `IsKowalevskiSol` and the six explicit ODEs (3.1)–(3.2) of Sogo:
- `ω̇₁ = (1/2) ω₂ ω₃`, `ω̇₂ = -(1/2) ω₃ ω₁ + (c₀/2) γ₃`, `ω̇₃ = -c₀ γ₂`,
- `γ̇₁ = γ₂ ω₃ - γ₃ ω₂`, `γ̇₂ = γ₃ ω₁ - γ₁ ω₃`, `γ̇₃ = γ₁ ω₂ - γ₂ ω₁`. -/
theorem isKowalevskiSol_iff_components (c₀ : ℝ) (ω γ : ℝ → Fin 3 → ℝ) :
    IsKowalevskiSol c₀ ω γ ↔
      ∀ t : ℝ,
        HasDerivAt (fun s ↦ ω s 0) ((1 / 2 : ℝ) * ω t 1 * ω t 2) t ∧
        HasDerivAt (fun s ↦ ω s 1) (-(1 / 2 : ℝ) * ω t 2 * ω t 0 + (c₀ / 2) * γ t 2) t ∧
        HasDerivAt (fun s ↦ ω s 2) (-c₀ * γ t 1) t ∧
        HasDerivAt (fun s ↦ γ s 0) (γ t 1 * ω t 2 - γ t 2 * ω t 1) t ∧
        HasDerivAt (fun s ↦ γ s 1) (γ t 2 * ω t 0 - γ t 0 * ω t 2) t ∧
        HasDerivAt (fun s ↦ γ s 2) (γ t 0 * ω t 1 - γ t 1 * ω t 0) t := by
  rw [IsKowalevskiSol, isEulerPoissonSol_iff_components]
  constructor
  · intro h t
    obtain ⟨h0, h1, h2, g0, g1, g2⟩ := h t
    refine ⟨?_, ?_, ?_, g0, g1, g2⟩
    · have h0' := h0.div_const (2 : ℝ)
      convert h0' using 1
      · ext s; simp [kowalevskiParams]
      · simp [kowalevskiParams]; ring
    · have h1' := h1.div_const (2 : ℝ)
      convert h1' using 1
      · ext s; simp [kowalevskiParams]
      · simp [kowalevskiParams]; ring
    · convert h2 using 1
      · ext s; simp [kowalevskiParams]
      · simp [kowalevskiParams]; ring
  · intro h t
    obtain ⟨h0, h1, h2, g0, g1, g2⟩ := h t
    refine ⟨?_, ?_, ?_, g0, g1, g2⟩
    · have h0' := h0.const_mul (2 : ℝ)
      convert h0' using 1
      · ext s; simp [kowalevskiParams]
      · simp [kowalevskiParams]; ring
    · have h1' := h1.const_mul (2 : ℝ)
      convert h1' using 1
      · ext s; simp [kowalevskiParams]
      · simp [kowalevskiParams]; ring
    · convert h2 using 1
      · ext s; simp [kowalevskiParams]
      · simp [kowalevskiParams]; ring

/-- Complex transverse angular velocity `ω = ω₁ + i ω₂` (Sogo, Section 3.1). -/
def kowalevskiComplexOmega (ω : Fin 3 → ℝ) : ℂ :=
  ⟨ω 0, ω 1⟩

theorem kowalevskiComplexOmega_def (ω : Fin 3 → ℝ) :
    kowalevskiComplexOmega ω = ⟨ω 0, ω 1⟩ := rfl

@[simp]
theorem kowalevskiComplexOmega_re (ω : Fin 3 → ℝ) : (kowalevskiComplexOmega ω).re = ω 0 := rfl

@[simp]
theorem kowalevskiComplexOmega_im (ω : Fin 3 → ℝ) : (kowalevskiComplexOmega ω).im = ω 1 := rfl

/-- Complex transverse gravity vector `γ = γ₁ + i γ₂` (Sogo, Section 3.1). -/
def kowalevskiComplexGamma (γ : Fin 3 → ℝ) : ℂ :=
  ⟨γ 0, γ 1⟩

theorem kowalevskiComplexGamma_def (γ : Fin 3 → ℝ) :
    kowalevskiComplexGamma γ = ⟨γ 0, γ 1⟩ := rfl

@[simp]
theorem kowalevskiComplexGamma_re (γ : Fin 3 → ℝ) : (kowalevskiComplexGamma γ).re = γ 0 := rfl

@[simp]
theorem kowalevskiComplexGamma_im (γ : Fin 3 → ℝ) : (kowalevskiComplexGamma γ).im = γ 1 := rfl

/-- Kowalevski complex variable `ξ = ω² - c₀ γ` (Sogo, eq. (3.6)). -/
def kowalevskiXi (c₀ : ℝ) (ω γ : Fin 3 → ℝ) : ℂ :=
  kowalevskiComplexOmega ω ^ 2 - (c₀ : ℂ) * kowalevskiComplexGamma γ

theorem kowalevskiXi_def (c₀ : ℝ) (ω γ : Fin 3 → ℝ) :
    kowalevskiXi c₀ ω γ =
      kowalevskiComplexOmega ω ^ 2 - (c₀ : ℂ) * kowalevskiComplexGamma γ := rfl

/-- Exact equality `‖ξ‖² = Complex.normSq ξ = kowalevskiIntegral c₀ ω γ`. -/
theorem normSq_kowalevskiXi (c₀ : ℝ) (ω γ : Fin 3 → ℝ) :
    Complex.normSq (kowalevskiXi c₀ ω γ) = kowalevskiIntegral c₀ ω γ := by
  simp only [kowalevskiXi, kowalevskiIntegral_def, kowalevskiComplexOmega, kowalevskiComplexGamma,
    Complex.normSq_apply, sq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- `ξ * star ξ = (kowalevskiIntegral c₀ ω γ : ℂ)`. -/
theorem kowalevskiXi_mul_conj (c₀ : ℝ) (ω γ : Fin 3 → ℝ) :
    kowalevskiXi c₀ ω γ * starRingEnd ℂ (kowalevskiXi c₀ ω γ) =
      (kowalevskiIntegral c₀ ω γ : ℂ) := by
  rw [Complex.mul_conj, normSq_kowalevskiXi]

/-- Helper: `HasDerivAt` of a complex-valued curve `(u t : ℂ) + i (v t : ℂ)` from real
components. -/
private theorem hasDerivAt_complex_of_re_im {u v : ℝ → ℝ} {u' v' t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ (⟨u s, v s⟩ : ℂ)) ⟨u', v'⟩ t := by
  have h : (fun s ↦ (⟨u s, v s⟩ : ℂ)) = fun s ↦ (u s : ℂ) + (v s : ℂ) * Complex.I := by
    funext s
    apply Complex.ext <;> simp
  have hv' : (⟨u', v'⟩ : ℂ) = (u' : ℂ) + (v' : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [h, hv']
  exact hu.ofReal_comp.add (hv.ofReal_comp.mul_const Complex.I)

/-- Helper: complex conjugate derivative for `ℝ → ℂ`. -/
private theorem hasDerivAt_star_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ starRingEnd ℂ (f s)) (starRingEnd ℂ f') t := by
  have hre : HasDerivAt (fun s ↦ (f s).re) f'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him : HasDerivAt (fun s ↦ -(f s).im) (-f'.im) t :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf).neg
  convert hasDerivAt_complex_of_re_im hre him using 1
  · funext s; apply Complex.ext <;> simp
  · apply Complex.ext <;> simp

/-- Complex form of the Kowalevski ODEs (Sogo, eqs. (3.3)–(3.4)):
- `dω/dt = -(i/2)(ω₃ ω - c₀ γ₃)`, `dω̄/dt = +(i/2)(ω₃ ω̄ - c₀ γ₃)`, `dω₃/dt = -c₀ γ₂`,
- `dγ/dt = -i(ω₃ γ - ω γ₃)`, `dγ̄/dt = +i(ω₃ γ̄ - ω̄ γ₃)`,
  `dγ₃/dt = (i/2)(ω̄ γ - ω γ̄)`. -/
theorem IsKowalevskiSol.complex_odes {c₀ : ℝ} {ω γ : ℝ → Fin 3 → ℝ}
    (h : IsKowalevskiSol c₀ ω γ) (t : ℝ) :
    HasDerivAt (fun s ↦ kowalevskiComplexOmega (ω s))
      (-(Complex.I / 2) * ((ω t 2 : ℂ) * kowalevskiComplexOmega (ω t) -
        (c₀ : ℂ) * (γ t 2 : ℂ))) t ∧
    HasDerivAt (fun s ↦ starRingEnd ℂ (kowalevskiComplexOmega (ω s)))
      ((Complex.I / 2) * ((ω t 2 : ℂ) * starRingEnd ℂ (kowalevskiComplexOmega (ω t)) -
        (c₀ : ℂ) * (γ t 2 : ℂ))) t ∧
    HasDerivAt (fun s ↦ ω s 2) (-c₀ * γ t 1) t ∧
    HasDerivAt (fun s ↦ kowalevskiComplexGamma (γ s))
      (-Complex.I * ((ω t 2 : ℂ) * kowalevskiComplexGamma (γ t) -
        kowalevskiComplexOmega (ω t) * (γ t 2 : ℂ))) t ∧
    HasDerivAt (fun s ↦ starRingEnd ℂ (kowalevskiComplexGamma (γ s)))
      (Complex.I * ((ω t 2 : ℂ) * starRingEnd ℂ (kowalevskiComplexGamma (γ t)) -
        starRingEnd ℂ (kowalevskiComplexOmega (ω t)) * (γ t 2 : ℂ))) t ∧
    HasDerivAt (fun s ↦ (γ s 2 : ℂ))
      ((Complex.I / 2) * (starRingEnd ℂ (kowalevskiComplexOmega (ω t)) *
        kowalevskiComplexGamma (γ t) -
        kowalevskiComplexOmega (ω t) * starRingEnd ℂ (kowalevskiComplexGamma (γ t)))) t := by
  obtain ⟨h0, h1, h2, g0, g1, g2⟩ := (isKowalevskiSol_iff_components c₀ ω γ).mp h t
  have hω : HasDerivAt (fun s ↦ kowalevskiComplexOmega (ω s))
      (-(Complex.I / 2) * ((ω t 2 : ℂ) * kowalevskiComplexOmega (ω t) -
        (c₀ : ℂ) * (γ t 2 : ℂ))) t := by
    convert hasDerivAt_complex_of_re_im h0 h1 using 1
    · funext s; rfl
    · apply Complex.ext <;> simp [kowalevskiComplexOmega] <;> ring
  have hγ : HasDerivAt (fun s ↦ kowalevskiComplexGamma (γ s))
      (-Complex.I * ((ω t 2 : ℂ) * kowalevskiComplexGamma (γ t) -
        kowalevskiComplexOmega (ω t) * (γ t 2 : ℂ))) t := by
    convert hasDerivAt_complex_of_re_im g0 g1 using 1
    · funext s; rfl
    · apply Complex.ext <;> simp [kowalevskiComplexOmega, kowalevskiComplexGamma] <;> ring
  refine ⟨hω, ?_, h2, hγ, ?_, ?_⟩
  · convert hasDerivAt_star_complex hω using 1
    simp only [map_mul, map_neg, map_div₀, map_sub, Complex.conj_I, Complex.conj_ofReal,
      map_ofNat]
    ring
  · convert hasDerivAt_star_complex hγ using 1
    simp only [map_mul, map_neg, map_sub, Complex.conj_I, Complex.conj_ofReal]
    ring
  · convert g2.ofReal_comp using 1
    apply Complex.ext <;> simp [kowalevskiComplexOmega, kowalevskiComplexGamma]; ring

/-- Key Kowalevski differential equation (Sogo, eq. (3.5), `\label{Kxi}`):
`(d/dt)(ω² - c₀ γ) = -i ω₃ (ω² - c₀ γ)`. -/
theorem IsKowalevskiSol.hasDerivAt_xi {c₀ : ℝ} {ω γ : ℝ → Fin 3 → ℝ}
    (h : IsKowalevskiSol c₀ ω γ) (t : ℝ) :
    HasDerivAt (fun s ↦ kowalevskiXi c₀ (ω s) (γ s))
      (-Complex.I * (ω t 2 : ℂ) * kowalevskiXi c₀ (ω t) (γ t)) t := by
  obtain ⟨hω, _, _, hγ, _, _⟩ := h.complex_odes t
  have hsq : HasDerivAt (fun s ↦ kowalevskiComplexOmega (ω s) ^ 2)
      (-Complex.I * (ω t 2 : ℂ) * kowalevskiComplexOmega (ω t) ^ 2 +
        Complex.I * (c₀ : ℂ) * (γ t 2 : ℂ) * kowalevskiComplexOmega (ω t)) t := by
    have hd := hω.pow 2
    convert hd using 1
    ring
  have hcγ : HasDerivAt (fun s ↦ (c₀ : ℂ) * kowalevskiComplexGamma (γ s))
      (-Complex.I * (c₀ : ℂ) * (ω t 2 : ℂ) * kowalevskiComplexGamma (γ t) +
        Complex.I * (c₀ : ℂ) * (γ t 2 : ℂ) * kowalevskiComplexOmega (ω t)) t := by
    have hd := hγ.const_mul (c₀ : ℂ)
    convert hd using 1
    ring
  have hsub := hsq.sub hcγ
  convert hsub using 1
  · funext s; rfl
  · simp only [kowalevskiXi]
    ring

/-- The Kowalevski vertical angular momentum `2ℓ = 2(ω₁ γ₁ + ω₂ γ₂) + ω₃ γ₃` (Sogo, Sec. 3.1). -/
def kowalevskiTwoEll (ω γ : Fin 3 → ℝ) : ℝ :=
  2 * (ω 0 * γ 0 + ω 1 * γ 1) + ω 2 * γ 2

theorem kowalevskiTwoEll_def (ω γ : Fin 3 → ℝ) :
    kowalevskiTwoEll ω γ = 2 * (ω 0 * γ 0 + ω 1 * γ 1) + ω 2 * γ 2 := rfl

theorem kowalevskiTwoEll_eq (c₀ : ℝ) (ω γ : Fin 3 → ℝ) :
    kowalevskiTwoEll ω γ = angularMomentum (kowalevskiParams c₀) ω ⬝ᵥ γ := by
  simp only [kowalevskiTwoEll, kowalevskiParams, angularMomentum_def, vec3_dotProduct, cons_val]
  ring

/-- The Kowalevski total energy `E = ω₁² + ω₂² + (1/2) ω₃² + c₀ γ₁` (Sogo, Sec. 3.1). -/
noncomputable def kowalevskiEnergy (c₀ : ℝ) (ω γ : Fin 3 → ℝ) : ℝ :=
  ω 0 ^ 2 + ω 1 ^ 2 + (1 / 2 : ℝ) * ω 2 ^ 2 + c₀ * γ 0

theorem kowalevskiEnergy_def (c₀ : ℝ) (ω γ : Fin 3 → ℝ) :
    kowalevskiEnergy c₀ ω γ = ω 0 ^ 2 + ω 1 ^ 2 + (1 / 2 : ℝ) * ω 2 ^ 2 + c₀ * γ 0 := rfl

theorem kowalevskiEnergy_eq (c₀ : ℝ) (ω γ : Fin 3 → ℝ) :
    kowalevskiEnergy c₀ ω γ = totalEnergy (kowalevskiParams c₀) ω γ := by
  simp only [kowalevskiEnergy, totalEnergy_def, kowalevskiParams, angularMomentum_def,
    vec3_dotProduct, cons_val]
  ring

/-- Summary of all four conservation laws of the continuous Kowalevski top (Sogo, Section 3.1):
1. `γ₁² + γ₂² + γ₃² = const.`,
2. `2ℓ = 2(ω₁ γ₁ + ω₂ γ₂) + ω₃ γ₃ = const.`,
3. `E = ω₁² + ω₂² + (1/2) ω₃² + c₀ γ₁ = const.`,
4. `k² = |ω² - c₀ γ|² = const.`. -/
theorem IsKowalevskiSol.kowalevski_four_conservation_laws {c₀ : ℝ} {ω γ : ℝ → Fin 3 → ℝ}
    (h : IsKowalevskiSol c₀ ω γ) (t₁ t₂ : ℝ) :
    γ t₁ ⬝ᵥ γ t₁ = γ t₂ ⬝ᵥ γ t₂ ∧
    kowalevskiTwoEll (ω t₁) (γ t₁) = kowalevskiTwoEll (ω t₂) (γ t₂) ∧
    kowalevskiEnergy c₀ (ω t₁) (γ t₁) = kowalevskiEnergy c₀ (ω t₂) (γ t₂) ∧
    Complex.normSq (kowalevskiXi c₀ (ω t₁) (γ t₁)) =
      Complex.normSq (kowalevskiXi c₀ (ω t₂) (γ t₂)) := by
  refine ⟨h.gamma_sq_const t₁ t₂, ?_, ?_, ?_⟩
  · rw [kowalevskiTwoEll_eq c₀, kowalevskiTwoEll_eq c₀]
    exact h.angularMomentum_dot_gamma_const t₁ t₂
  · rw [kowalevskiEnergy_eq, kowalevskiEnergy_eq]
    exact h.totalEnergy_const (by norm_num [kowalevskiParams])
      (by norm_num [kowalevskiParams]) (by norm_num [kowalevskiParams]) t₁ t₂
  · rw [normSq_kowalevskiXi, normSq_kowalevskiXi]
    have hk := h.kowalevski_integral_const (by norm_num [kowalevskiParams])
      (by norm_num [kowalevskiParams]) (by norm_num [kowalevskiParams])
      (by simp [kowalevskiParams]) (by simp [kowalevskiParams]) t₁ t₂
    simpa [kowalevskiParams] using hk

/-! ### 2. Method (A): Bobenko–Suris Update for `γ` (Section 3.2.2(1)) -/

/-- Method (A) update for `γ` (Sogo, eq. (3.9)):
`γ' - γ = (h / 2) (γ' + γ) × ω`. -/
def IsGammaMethodAStep (h : ℝ) (ω γ γ' : Fin 3 → ℝ) : Prop :=
  γ' - γ = (h / 2) • ((γ' + γ) ⨯₃ ω)

theorem isGammaMethodAStep_def (h : ℝ) (ω γ γ' : Fin 3 → ℝ) :
    IsGammaMethodAStep h ω γ γ' ↔ γ' - γ = (h / 2) • ((γ' + γ) ⨯₃ ω) := Iff.rfl

/-- Explicit Cayley solver for Method (A): `γ' = cayleyStep γ ((h / 2) • ω)`. -/
noncomputable def gammaMethodAStep (h : ℝ) (ω γ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  cayleyStep γ ((h / 2) • ω)

theorem isGammaMethodAStep_iff_eq (h : ℝ) (ω γ γ' : Fin 3 → ℝ) :
    IsGammaMethodAStep h ω γ γ' ↔ γ' = gammaMethodAStep h ω γ := by
  rw [IsGammaMethodAStep, gammaMethodAStep, ← LinearMap.map_smul,
    sub_eq_add_cross_iff_eq_cayleyStep]

/-- Method (A) preserves `γ²` identically (Sogo, Section 3.2.2(1)). -/
theorem IsGammaMethodAStep.gamma_sq_eq {h : ℝ} {ω γ γ' : Fin 3 → ℝ}
    (hA : IsGammaMethodAStep h ω γ γ') :
    γ' ⬝ᵥ γ' = γ ⬝ᵥ γ := by
  rw [IsGammaMethodAStep, ← LinearMap.map_smul] at hA
  exact dot_self_eq_of_sub_eq_add_cross hA

/-- Explicit witness that Method (A) breaks time-reversal symmetry whenever `ω' ≠ ω`
(Sogo, Section 3.2.2(1), line 424). -/
theorem exists_gammaMethodA_not_timeReversal :
    ∃ (h : ℝ) (ω ω' γ γ' : Fin 3 → ℝ),
      0 < h ∧ γ ⬝ᵥ γ = 1 ∧
      IsGammaMethodAStep h ω γ γ' ∧ ¬ IsGammaMethodAStep (-h) ω' γ' γ := by
  -- `h = 2, ω = (1, 0, 0), ω' = (0, 1, 0), γ = (0, 0, 1)` gives `γ' = (0, 1, 0)`.
  refine ⟨2, ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 1, 0],
    by norm_num, by norm_num [vec3_dotProduct], ?_, ?_⟩
  · rw [IsGammaMethodAStep]
    refine funext fun
      | 0 => ?_
      | 1 => ?_
      | 2 => ?_
    all_goals
      simp only [cross_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cons_val]
      norm_num
  · intro hrev
    have h0 := congr_fun hrev 0
    simp only [cross_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cons_val] at h0
    norm_num at h0

/-! ### 3. Method (B): Stereographic Projection and Riccati ODE (Section 3.2.2(1)) -/

/-- Inverse stereographic projection from `z ∈ ℂ` to `S² ⊂ ℝ³` (Sogo, eq. (3.10)):
`γ₁ + i γ₂ = 2 z / (1 + |z|²)`, `γ₃ = (1 - |z|²) / (1 + |z|²)`. -/
noncomputable def stereoToGamma (z : ℂ) : Fin 3 → ℝ :=
  ![2 * z.re / (1 + Complex.normSq z),
    2 * z.im / (1 + Complex.normSq z),
    (1 - Complex.normSq z) / (1 + Complex.normSq z)]

theorem stereoToGamma_def (z : ℂ) :
    stereoToGamma z =
      ![2 * z.re / (1 + Complex.normSq z),
        2 * z.im / (1 + Complex.normSq z),
        (1 - Complex.normSq z) / (1 + Complex.normSq z)] := rfl

/-- Complex transverse component of `stereoToGamma z` equals `2 z / (1 + z z̄)`. -/
theorem kowalevskiComplexGamma_stereoToGamma (z : ℂ) :
    kowalevskiComplexGamma (stereoToGamma z) =
      (2 * z) / (1 + z * starRingEnd ℂ z) := by
  have hpos : (1 : ℝ) + Complex.normSq z ≠ 0 := by linarith [Complex.normSq_nonneg z]
  have hden : (1 : ℂ) + z * starRingEnd ℂ z = ((1 + Complex.normSq z : ℝ) : ℂ) := by
    rw [Complex.mul_conj]
    push_cast
    rfl
  rw [hden, eq_div_iff (Complex.ofReal_ne_zero.mpr hpos)]
  apply Complex.ext <;>
    simp [kowalevskiComplexGamma, stereoToGamma] <;> field_simp [hpos]

/-- Condition `γ² = 1` is satisfied automatically by the stereographic parametrization
(Sogo, Section 3.2.2(1)). -/
theorem stereoToGamma_dot_self (z : ℂ) :
    stereoToGamma z ⬝ᵥ stereoToGamma z = 1 := by
  have hpos : 1 + Complex.normSq z ≠ 0 := by
    linarith [Complex.normSq_nonneg z]
  simp only [stereoToGamma, vec3_dotProduct, cons_val, Complex.normSq_apply] at hpos ⊢
  field_simp [hpos]
  ring

/-- Forward stereographic projection `z = (γ₁ + i γ₂) / (1 + γ₃)` (Sogo, eq. (3.10)). -/
noncomputable def gammaToStereo (γ : Fin 3 → ℝ) : ℂ :=
  ⟨γ 0 / (1 + γ 2), γ 1 / (1 + γ 2)⟩

theorem gammaToStereo_def (γ : Fin 3 → ℝ) :
    gammaToStereo γ = ⟨γ 0 / (1 + γ 2), γ 1 / (1 + γ 2)⟩ := rfl

@[simp]
theorem gammaToStereo_re (γ : Fin 3 → ℝ) : (gammaToStereo γ).re = γ 0 / (1 + γ 2) := rfl

@[simp]
theorem gammaToStereo_im (γ : Fin 3 → ℝ) : (gammaToStereo γ).im = γ 1 / (1 + γ 2) := rfl

theorem gammaToStereo_eq_div (γ : Fin 3 → ℝ) :
    gammaToStereo γ = kowalevskiComplexGamma γ / (1 + (γ 2 : ℂ)) := by
  by_cases h3 : 1 + γ 2 = 0
  · have h3c : (1 : ℂ) + (γ 2 : ℂ) = 0 := by
      rw [show (1 : ℂ) + (γ 2 : ℂ) = ((1 + γ 2 : ℝ) : ℂ) by push_cast; rfl, h3, Complex.ofReal_zero]
    rw [h3c, div_zero]
    apply Complex.ext <;> simp [gammaToStereo, h3]
  · have h3c : (1 : ℂ) + (γ 2 : ℂ) ≠ 0 := by
      rw [show (1 : ℂ) + (γ 2 : ℂ) = ((1 + γ 2 : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ofReal_ne_zero.mpr h3
    rw [eq_div_iff h3c]
    apply Complex.ext <;>
      simp [gammaToStereo, kowalevskiComplexGamma, div_mul_cancel₀ _ h3]

/-- Modulus squared identity `z z̄ = (1 - γ₃) / (1 + γ₃)` on `γ² = 1` with `1 + γ₃ ≠ 0`
(Sogo, eq. (3.10)). -/
theorem normSq_gammaToStereo {γ : Fin 3 → ℝ} (hunit : γ ⬝ᵥ γ = 1) (h3 : 1 + γ 2 ≠ 0) :
    Complex.normSq (gammaToStereo γ) = (1 - γ 2) / (1 + γ 2) := by
  simp only [vec3_dotProduct] at hunit
  simp only [gammaToStereo, Complex.normSq_apply]
  field_simp [h3]
  nlinarith

/-- Left inverse: `gammaToStereo (stereoToGamma z) = z` for all `z : ℂ` (Sogo, eq. (3.10)). -/
theorem gammaToStereo_stereoToGamma (z : ℂ) :
    gammaToStereo (stereoToGamma z) = z := by
  have hpos : 1 + Complex.normSq z ≠ 0 := by linarith [Complex.normSq_nonneg z]
  have h13 : 1 + (1 - Complex.normSq z) / (1 + Complex.normSq z) =
      2 / (1 + Complex.normSq z) := by
    field_simp [hpos]; ring
  apply Complex.ext <;>
    simp only [gammaToStereo, stereoToGamma, cons_val, h13] <;>
    field_simp [hpos]

/-- Right inverse: `stereoToGamma (gammaToStereo γ) = γ` on `γ² = 1` away from the south pole
`γ₃ = -1` (Sogo, eq. (3.10)). -/
theorem stereoToGamma_gammaToStereo {γ : Fin 3 → ℝ} (hunit : γ ⬝ᵥ γ = 1) (h3 : 1 + γ 2 ≠ 0) :
    stereoToGamma (gammaToStereo γ) = γ := by
  have hns := normSq_gammaToStereo hunit h3
  have h1ns : 1 + Complex.normSq (gammaToStereo γ) = 2 / (1 + γ 2) := by
    rw [hns]; field_simp [h3]; ring
  have h1mns : 1 - Complex.normSq (gammaToStereo γ) = 2 * γ 2 / (1 + γ 2) := by
    rw [hns]; field_simp [h3]; ring
  refine funext fun
    | 0 => ?_
    | 1 => ?_
    | 2 => ?_
  all_goals
    rw [stereoToGamma_def]
    simp only [cons_val]
    rw [h1ns]
    try rw [h1mns]
    try simp only [gammaToStereo_re, gammaToStereo_im]
    field_simp [h3]

/-- Exact stereographic Riccati ODE (Sogo, eq. (3.11)):
for any solution of the Poisson equation `γ̇ = γ × ω` on the unit sphere `γ² = 1` away from
`γ₃ = -1`, `z(t) = (γ₁(t) + i γ₂(t)) / (1 + γ₃(t))` satisfies
`ż = (i / 2) (ω - 2 ω₃ z - ω̄ z²)`. -/
theorem hasDerivAt_gammaToStereo_of_poisson {ω γ : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (γ t ⨯₃ ω t) t) (hunit : γ t ⬝ᵥ γ t = 1) (h3 : 1 + γ t 2 ≠ 0) :
    HasDerivAt (fun s ↦ gammaToStereo (γ s))
      ((Complex.I / 2) * (kowalevskiComplexOmega (ω t) -
        2 * (ω t 2 : ℂ) * gammaToStereo (γ t) -
        starRingEnd ℂ (kowalevskiComplexOmega (ω t)) * gammaToStereo (γ t) ^ 2)) t := by
  have hcomp := hasDerivAt_pi.mp hγ
  have hg0 : HasDerivAt (fun s ↦ γ s 0) (γ t 1 * ω t 2 - γ t 2 * ω t 1) t := by
    simpa [cross_apply] using hcomp 0
  have hg1 : HasDerivAt (fun s ↦ γ s 1) (γ t 2 * ω t 0 - γ t 0 * ω t 2) t := by
    simpa [cross_apply] using hcomp 1
  have hg2 : HasDerivAt (fun s ↦ γ s 2) (γ t 0 * ω t 1 - γ t 1 * ω t 0) t := by
    simpa [cross_apply] using hcomp 2
  have hden : HasDerivAt (fun s ↦ 1 + γ s 2) (γ t 0 * ω t 1 - γ t 1 * ω t 0) t := by
    convert (hasDerivAt_const t (1 : ℝ)).add hg2 using 1
    ring
  have hre := hg0.div hden h3
  have him := hg1.div hden h3
  have hz := hasDerivAt_complex_of_re_im hre him
  simp only [vec3_dotProduct] at hunit
  convert hz using 1
  · funext s; rfl
  · apply Complex.ext
    · simp [gammaToStereo, kowalevskiComplexOmega, sq]
      field_simp [h3]
      linear_combination ω t 1 * hunit
    · simp [gammaToStereo, kowalevskiComplexOmega, sq]
      field_simp [h3]
      linear_combination -ω t 0 * hunit

/-- Conjugate stereographic Riccati ODE (Sogo, eq. (3.11)):
`d(z̄)/dt = -(i / 2) (ω̄ - 2 ω₃ z̄ - ω z̄²)`. -/
theorem hasDerivAt_star_gammaToStereo_of_poisson {ω γ : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (γ t ⨯₃ ω t) t) (hunit : γ t ⬝ᵥ γ t = 1) (h3 : 1 + γ t 2 ≠ 0) :
    HasDerivAt (fun s ↦ starRingEnd ℂ (gammaToStereo (γ s)))
      (-(Complex.I / 2) * (starRingEnd ℂ (kowalevskiComplexOmega (ω t)) -
        2 * (ω t 2 : ℂ) * starRingEnd ℂ (gammaToStereo (γ t)) -
        kowalevskiComplexOmega (ω t) * starRingEnd ℂ (gammaToStereo (γ t)) ^ 2)) t := by
  have hz := hasDerivAt_gammaToStereo_of_poisson hγ hunit h3
  convert hasDerivAt_star_complex hz using 1
  simp only [map_mul, map_sub, map_div₀, map_pow, Complex.conj_I, Complex.conj_ofReal,
    map_ofNat, starRingEnd_self_apply]
  ring

/-- Forward Euler discretization of the stereographic Riccati ODE (Sogo, eq. (3.11) & line 406):
`z' = z + (i h / 2)(ω - 2 ω₃ z - ω̄ z²)`. -/
noncomputable def stereoEulerStep (h : ℝ) (ω : Fin 3 → ℝ) (z : ℂ) : ℂ :=
  z + (h : ℂ) * ((Complex.I / 2) * (kowalevskiComplexOmega ω -
    2 * (ω 2 : ℂ) * z - starRingEnd ℂ (kowalevskiComplexOmega ω) * z ^ 2))

theorem stereoEulerStep_def (h : ℝ) (ω : Fin 3 → ℝ) (z : ℂ) :
    stereoEulerStep h ω z =
      z + (h : ℂ) * ((Complex.I / 2) * (kowalevskiComplexOmega ω -
        2 * (ω 2 : ℂ) * z - starRingEnd ℂ (kowalevskiComplexOmega ω) * z ^ 2)) := rfl

/-- Method (B) sphere-preserving update `γ' = S⁻¹(z')` via forward Euler integration of the
stereographic Riccati ODE (Sogo, Section 3.2.2(1), eqs. (3.10)–(3.11)). -/
noncomputable def gammaMethodBStep (h : ℝ) (ω γ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  stereoToGamma (stereoEulerStep h ω (gammaToStereo γ))

theorem gammaMethodBStep_def (h : ℝ) (ω γ : Fin 3 → ℝ) :
    gammaMethodBStep h ω γ = stereoToGamma (stereoEulerStep h ω (gammaToStereo γ)) := rfl

/-- Method (B) preserves `γ'² = 1` automatically (Sogo, Section 3.2.2(1), line 400). -/
theorem gammaMethodBStep_dot_self (h : ℝ) (ω γ : Fin 3 → ℝ) :
    gammaMethodBStep h ω γ ⬝ᵥ gammaMethodBStep h ω γ = 1 :=
  stereoToGamma_dot_self _

/-- Explicit witness that Method (B) breaks time-reversal symmetry (Sogo, Section 3.2.2(1),
line 424): even for constant `ω = ω' = (0, 1, 0)` with `h = 1` and `γ = (1, 0, 0)`, forward Euler
gives `γ' = (0, 0, 1)` whereas stepping backward with `-h = -1` gives `(4/5, 0, 3/5) ≠ γ`. -/
theorem exists_gammaMethodB_not_timeReversal :
    ∃ (h : ℝ) (ω ω' γ γ' : Fin 3 → ℝ),
      0 < h ∧ γ ⬝ᵥ γ = 1 ∧ 1 + γ 2 ≠ 0 ∧
      γ' = gammaMethodBStep h ω γ ∧
      γ ≠ gammaMethodBStep (-h) ω' γ' := by
  let ω : Fin 3 → ℝ := ![0, 1, 0]
  let γ : Fin 3 → ℝ := ![1, 0, 0]
  let γ' : Fin 3 → ℝ := ![0, 0, 1]
  have hz : gammaToStereo γ = 1 := by
    apply Complex.ext <;> simp [gammaToStereo, γ]
  have hze : stereoEulerStep 1 ω 1 = 0 := by
    apply Complex.ext <;> simp [stereoEulerStep, kowalevskiComplexOmega, ω]; norm_num
  have hfwd : γ' = gammaMethodBStep 1 ω γ := by
    rw [gammaMethodBStep, hz, hze]
    refine funext fun
      | 0 => ?_
      | 1 => ?_
      | 2 => ?_
    all_goals simp [stereoToGamma, γ']
  have hz' : gammaToStereo γ' = 0 := by
    apply Complex.ext <;> simp [gammaToStereo, γ']
  have hze' : stereoEulerStep (-1) ω 0 = (1 / 2 : ℂ) := by
    apply Complex.ext <;> simp [stereoEulerStep, kowalevskiComplexOmega, ω]
  refine ⟨1, ω, ω, γ, γ', by norm_num, by norm_num [γ, vec3_dotProduct], by norm_num [γ],
    hfwd, ?_⟩
  intro heq
  rw [gammaMethodBStep, hz', hze'] at heq
  have h2 := congr_fun heq 2
  have hns : Complex.normSq (1 / 2 : ℂ) = 1 / 4 := by
    rw [Complex.normSq_apply]; norm_num
  simp only [γ, stereoToGamma, hns, cons_val] at h2
  norm_num at h2

/-! ### 4. Method (C): Instantaneous Rodrigues Rotation Matrix (Section 3.2.2(1)) -/

/-- The `3 × 3` rotation matrix `R(θ)` from Sogo eqs. (3.13)–(3.14), defined for any vector
`θ ∈ ℝ³`: when `θ = 0`, `R(0) = I`; when `θ ≠ 0`, `n = θ / ‖θ‖`, `c = cos ‖θ‖`, `s = sin ‖θ‖`,
and `R(θ) = c I + (1 - c) n nᵀ + s hatMatrix n`.
Note that the entrywise formula matches Sogo eq. (3.13) identically, with `hatMatrix n` having
`(0, 1)` entry `+n₃`, `(0, 2)` entry `-n₂`, `(1, 2)` entry `+n₁`, etc. -/
noncomputable def rodriguesMatrix (θ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  if θ ⬝ᵥ θ = 0 then
    1
  else
    let r := Real.sqrt (θ ⬝ᵥ θ)
    let n := (1 / r) • θ
    let c := Real.cos r
    let s := Real.sin r
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => n 0 ^ 2 + (1 - n 0 ^ 2) * c
      | 0, 1 => n 0 * n 1 * (1 - c) + n 2 * s
      | 0, 2 => n 0 * n 2 * (1 - c) - n 1 * s
      | 1, 0 => n 1 * n 0 * (1 - c) - n 2 * s
      | 1, 1 => n 1 ^ 2 + (1 - n 1 ^ 2) * c
      | 1, 2 => n 1 * n 2 * (1 - c) + n 0 * s
      | 2, 0 => n 2 * n 0 * (1 - c) + n 1 * s
      | 2, 1 => n 2 * n 1 * (1 - c) - n 0 * s
      | 2, 2 => n 2 ^ 2 + (1 - n 2 ^ 2) * c

theorem rodriguesMatrix_def (θ : Fin 3 → ℝ) :
    rodriguesMatrix θ =
      if θ ⬝ᵥ θ = 0 then 1
      else
        let r := Real.sqrt (θ ⬝ᵥ θ)
        let n := (1 / r) • θ
        let c := Real.cos r
        let s := Real.sin r
        Matrix.of fun i j ↦
          match i, j with
          | 0, 0 => n 0 ^ 2 + (1 - n 0 ^ 2) * c
          | 0, 1 => n 0 * n 1 * (1 - c) + n 2 * s
          | 0, 2 => n 0 * n 2 * (1 - c) - n 1 * s
          | 1, 0 => n 1 * n 0 * (1 - c) - n 2 * s
          | 1, 1 => n 1 ^ 2 + (1 - n 1 ^ 2) * c
          | 1, 2 => n 1 * n 2 * (1 - c) + n 0 * s
          | 2, 0 => n 2 * n 0 * (1 - c) + n 1 * s
          | 2, 1 => n 2 * n 1 * (1 - c) - n 0 * s
          | 2, 2 => n 2 ^ 2 + (1 - n 2 ^ 2) * c := rfl

@[simp]
theorem rodriguesMatrix_zero : rodriguesMatrix 0 = 1 := by
  simp [rodriguesMatrix]

/-- Auxiliary Rodrigues matrix parametrized by a unit axis `n` (`n · n = 1`) and angle `r`. -/
noncomputable def rodriguesAxisAngle (n : Fin 3 → ℝ) (r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let c := Real.cos r
  let s := Real.sin r
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => n 0 ^ 2 + (1 - n 0 ^ 2) * c
    | 0, 1 => n 0 * n 1 * (1 - c) + n 2 * s
    | 0, 2 => n 0 * n 2 * (1 - c) - n 1 * s
    | 1, 0 => n 1 * n 0 * (1 - c) - n 2 * s
    | 1, 1 => n 1 ^ 2 + (1 - n 1 ^ 2) * c
    | 1, 2 => n 1 * n 2 * (1 - c) + n 0 * s
    | 2, 0 => n 2 * n 0 * (1 - c) + n 1 * s
    | 2, 1 => n 2 * n 1 * (1 - c) - n 0 * s
    | 2, 2 => n 2 ^ 2 + (1 - n 2 ^ 2) * c

theorem rodriguesAxisAngle_def (n : Fin 3 → ℝ) (r : ℝ) :
    rodriguesAxisAngle n r =
      let c := Real.cos r
      let s := Real.sin r
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => n 0 ^ 2 + (1 - n 0 ^ 2) * c
        | 0, 1 => n 0 * n 1 * (1 - c) + n 2 * s
        | 0, 2 => n 0 * n 2 * (1 - c) - n 1 * s
        | 1, 0 => n 1 * n 0 * (1 - c) - n 2 * s
        | 1, 1 => n 1 ^ 2 + (1 - n 1 ^ 2) * c
        | 1, 2 => n 1 * n 2 * (1 - c) + n 0 * s
        | 2, 0 => n 2 * n 0 * (1 - c) + n 1 * s
        | 2, 1 => n 2 * n 1 * (1 - c) - n 0 * s
        | 2, 2 => n 2 ^ 2 + (1 - n 2 ^ 2) * c := rfl

theorem rodriguesMatrix_eq_axisAngle {θ : Fin 3 → ℝ} (hθ : θ ⬝ᵥ θ ≠ 0) :
    rodriguesMatrix θ =
      rodriguesAxisAngle ((1 / Real.sqrt (θ ⬝ᵥ θ)) • θ) (Real.sqrt (θ ⬝ᵥ θ)) := by
  simp [rodriguesMatrix, rodriguesAxisAngle, hθ]

/-- Action of `rodriguesAxisAngle n r` on a vector `v`:
`R(n, r) v = c v + (1 - c)(n · v) n + s (v × n)`. -/
theorem rodriguesAxisAngle_mulVec (n : Fin 3 → ℝ) (r : ℝ) (v : Fin 3 → ℝ) :
    (rodriguesAxisAngle n r).mulVec v =
      Real.cos r • v + ((1 - Real.cos r) * (n ⬝ᵥ v)) • n + Real.sin r • (v ⨯₃ n) := by
  refine funext fun
    | 0 => ?_
    | 1 => ?_
    | 2 => ?_
  all_goals
    simp only [rodriguesAxisAngle, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, cross_apply, cons_val]
    ring

/-- Transposing `rodriguesAxisAngle n r` negates the rotation angle `r`. -/
theorem rodriguesAxisAngle_transpose (n : Fin 3 → ℝ) (r : ℝ) :
    (rodriguesAxisAngle n r)ᵀ = rodriguesAxisAngle n (-r) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rodriguesAxisAngle, Real.cos_neg, Real.sin_neg, mul_comm] <;> ring

/-- For any unit vector `n` (`n · n = 1`), `rodriguesAxisAngle n r` preserves Euclidean norms. -/
theorem rodriguesAxisAngle_mulVec_dot_self {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (r : ℝ)
    (v : Fin 3 → ℝ) :
    (rodriguesAxisAngle n r).mulVec v ⬝ᵥ (rodriguesAxisAngle n r).mulVec v = v ⬝ᵥ v := by
  rw [rodriguesAxisAngle_mulVec]
  have hcs : Real.cos r ^ 2 + Real.sin r ^ 2 = 1 := Real.cos_sq_add_sin_sq r
  have hcross : (v ⨯₃ n) ⬝ᵥ (v ⨯₃ n) = (v ⬝ᵥ v) * (n ⬝ᵥ n) - (v ⬝ᵥ n) * (n ⬝ᵥ v) :=
    cross_dot_cross v n v n
  have hvc : v ⬝ᵥ (v ⨯₃ n) = 0 := dot_self_cross v n
  have hnc : n ⬝ᵥ (v ⨯₃ n) = 0 := dot_cross_self v n
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hvc, hnc, mul_zero, add_zero, zero_add]
  rw [dotProduct_comm (v ⨯₃ n) v, hvc, dotProduct_comm (v ⨯₃ n) n, hnc, hcross, hn,
    dotProduct_comm n v]
  linear_combination (v ⬝ᵥ v - v ⬝ᵥ n * (v ⬝ᵥ n)) * hcs

/-- For any unit vector `n` (`n · n = 1`), `rodriguesAxisAngle n r` preserves dot products. -/
theorem rodriguesAxisAngle_mulVec_dot {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (r : ℝ)
    (u v : Fin 3 → ℝ) :
    (rodriguesAxisAngle n r).mulVec u ⬝ᵥ (rodriguesAxisAngle n r).mulVec v = u ⬝ᵥ v := by
  have huv := rodriguesAxisAngle_mulVec_dot_self hn r (u + v)
  have hu := rodriguesAxisAngle_mulVec_dot_self hn r u
  have hv := rodriguesAxisAngle_mulVec_dot_self hn r v
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_comm ((rodriguesAxisAngle n r).mulVec v)] at huv
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm v u] at huv
  linarith

/-- For any unit vector `n` (`n · n = 1`), `rodriguesAxisAngle n r` satisfies `Rᵀ * R = 1`. -/
theorem rodriguesAxisAngle_transpose_mul_self {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (r : ℝ) :
    (rodriguesAxisAngle n r)ᵀ * rodriguesAxisAngle n r = 1 := by
  ext i j
  have hij := rodriguesAxisAngle_mulVec_dot hn r (Pi.single i 1) (Pi.single j 1)
  have hL : ((rodriguesAxisAngle n r)ᵀ * rodriguesAxisAngle n r) i j =
      (rodriguesAxisAngle n r).mulVec (Pi.single i 1) ⬝ᵥ
        (rodriguesAxisAngle n r).mulVec (Pi.single j 1) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  have hR : (1 : Matrix (Fin 3) (Fin 3) ℝ) i j = (Pi.single i (1 : ℝ)) ⬝ᵥ Pi.single j 1 := by
    simp [Matrix.one_apply, dotProduct, Pi.single_apply, eq_comm]
  rw [hL, hij, ← hR]

/-- For any unit vector `n` (`n · n = 1`), `rodriguesAxisAngle n r` lies in the special
orthogonal group `SO(3)`. -/
theorem rodriguesAxisAngle_mem_specialOrthogonalGroup {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (r : ℝ) :
    rodriguesAxisAngle n r ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hcs : Real.cos r ^ 2 + Real.sin r ^ 2 = 1 := Real.cos_sq_add_sin_sq r
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · have htr := rodriguesAxisAngle_transpose_mul_self hn (-r)
    rw [rodriguesAxisAngle_transpose, neg_neg, ← rodriguesAxisAngle_transpose] at htr
    exact htr
  · rw [Matrix.det_fin_three]
    simp only [rodriguesAxisAngle, Matrix.of_apply]
    simp only [vec3_dotProduct] at hn
    set c := Real.cos r
    set s := Real.sin r
    linear_combination
      ((n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) ^ 2 * (1 - c) + (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * c) * hcs +
        ((1 - c ^ 3) + (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * (1 - c - c ^ 2 + c ^ 3)) * hn

/-- For every `θ ∈ ℝ³`, Sogo's rotation matrix `R(θ)` (eq. (3.13)) belongs to `SO(3)`. -/
theorem rodriguesMatrix_mem_specialOrthogonalGroup (θ : Fin 3 → ℝ) :
    rodriguesMatrix θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  by_cases hθ : θ ⬝ᵥ θ = 0
  · simp [rodriguesMatrix, hθ]
  · rw [rodriguesMatrix_eq_axisAngle hθ]
    apply rodriguesAxisAngle_mem_specialOrthogonalGroup
    have hnonneg : 0 ≤ θ ⬝ᵥ θ := by
      simp only [vec3_dotProduct]
      nlinarith [mul_self_nonneg (θ 0), mul_self_nonneg (θ 1), mul_self_nonneg (θ 2)]
    have hpos : 0 < θ ⬝ᵥ θ := lt_of_le_of_ne hnonneg (Ne.symm hθ)
    have hsq : Real.sqrt (θ ⬝ᵥ θ) ^ 2 = θ ⬝ᵥ θ := Real.sq_sqrt hnonneg
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have hr : Real.sqrt (θ ⬝ᵥ θ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    field_simp [hr]
    linarith

/-- Method (C) update `γ' = R(h ω) γ` (Sogo, eq. (3.12)). -/
noncomputable def gammaMethodCStep (h : ℝ) (ω γ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (rodriguesMatrix (h • ω)).mulVec γ

theorem gammaMethodCStep_def (h : ℝ) (ω γ : Fin 3 → ℝ) :
    gammaMethodCStep h ω γ = (rodriguesMatrix (h • ω)).mulVec γ := rfl

/-- Method (C) preserves `γ²` identically (Sogo, Section 3.2.2(1)):
`(R(θ) γ)² = γ²` for all `θ, γ ∈ ℝ³`. -/
theorem rodriguesMatrix_mulVec_dot_self (θ γ : Fin 3 → ℝ) :
    (rodriguesMatrix θ).mulVec γ ⬝ᵥ (rodriguesMatrix θ).mulVec γ = γ ⬝ᵥ γ := by
  by_cases hθ : θ ⬝ᵥ θ = 0
  · simp [rodriguesMatrix, hθ]
  · rw [rodriguesMatrix_eq_axisAngle hθ]
    apply rodriguesAxisAngle_mulVec_dot_self
    have hnonneg : 0 ≤ θ ⬝ᵥ θ := by
      simp only [vec3_dotProduct]
      nlinarith [mul_self_nonneg (θ 0), mul_self_nonneg (θ 1), mul_self_nonneg (θ 2)]
    have hpos : 0 < θ ⬝ᵥ θ := lt_of_le_of_ne hnonneg (Ne.symm hθ)
    have hsq : Real.sqrt (θ ⬝ᵥ θ) ^ 2 = θ ⬝ᵥ θ := Real.sq_sqrt hnonneg
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have hr : Real.sqrt (θ ⬝ᵥ θ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    field_simp [hr]
    linarith

theorem gammaMethodCStep_dot_self (h : ℝ) (ω γ : Fin 3 → ℝ) :
    gammaMethodCStep h ω γ ⬝ᵥ gammaMethodCStep h ω γ = γ ⬝ᵥ γ :=
  rodriguesMatrix_mulVec_dot_self (h • ω) γ

/-- Explicit witness that Method (C) breaks time-reversal symmetry whenever `ω' ≠ ω`
(Sogo, Section 3.2.2(1), line 424). -/
theorem exists_gammaMethodC_not_timeReversal :
    ∃ (h : ℝ) (ω ω' γ γ' : Fin 3 → ℝ),
      0 < h ∧ γ ⬝ᵥ γ = 1 ∧
      γ' = gammaMethodCStep h ω γ ∧
      γ ≠ gammaMethodCStep (-h) ω' γ' := by
  let ω : Fin 3 → ℝ := ![Real.pi / 2, 0, 0]
  let ω' : Fin 3 → ℝ := ![0, Real.pi / 2, 0]
  let γ : Fin 3 → ℝ := ![0, 0, 1]
  let γ' : Fin 3 → ℝ := ![0, 1, 0]
  have hpi : (Real.pi / 2) ^ 2 ≠ 0 := by positivity
  have hdot1 : ω ⬝ᵥ ω = (Real.pi / 2) ^ 2 := by
    simp only [ω, vec3_dotProduct, cons_val]; ring
  have hsqrt1 : Real.sqrt (ω ⬝ᵥ ω) = Real.pi / 2 := by
    rw [hdot1, Real.sqrt_sq (by positivity)]
  have hdot2 : ((-1 : ℝ) • ω') ⬝ᵥ ((-1 : ℝ) • ω') = (Real.pi / 2) ^ 2 := by
    simp only [ω', smul_dotProduct, dotProduct_smul, smul_eq_mul, vec3_dotProduct, cons_val]
    ring
  have hsqrt2 : Real.sqrt (((-1 : ℝ) • ω') ⬝ᵥ ((-1 : ℝ) • ω')) = Real.pi / 2 := by
    rw [hdot2, Real.sqrt_sq (by positivity)]
  refine ⟨1, ω, ω', γ, γ', by norm_num, by norm_num [γ, vec3_dotProduct], ?_, ?_⟩
  · rw [gammaMethodCStep, one_smul, rodriguesMatrix_eq_axisAngle (by rw [hdot1]; exact hpi),
      rodriguesAxisAngle_mulVec, hsqrt1, Real.cos_pi_div_two, Real.sin_pi_div_two]
    refine funext fun
      | 0 => ?_
      | 1 => ?_
      | 2 => ?_
    all_goals
      simp only [ω, γ, γ', Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec3_dotProduct, cross_apply,
        cons_val]
      field_simp [Real.pi_ne_zero]
      ring
  · intro heq
    have hback : gammaMethodCStep (-1) ω' γ' = γ' := by
      rw [gammaMethodCStep, rodriguesMatrix_eq_axisAngle (by rw [hdot2]; exact hpi),
        rodriguesAxisAngle_mulVec, hsqrt2, Real.cos_pi_div_two, Real.sin_pi_div_two]
      refine funext fun
        | 0 => ?_
        | 1 => ?_
        | 2 => ?_
      all_goals
        simp only [ω', γ', Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec3_dotProduct, cross_apply,
          cons_val]
        field_simp [Real.pi_ne_zero]
        ring
    rw [hback] at heq
    have h1 := congr_fun heq 1
    simp only [γ, γ', cons_val] at h1
    norm_num at h1

/-- Consistency of Method (C) with the continuous Poisson equation `γ̇ = γ × ω` (Sogo, eq. (3.12)):
for every `ω, γ ∈ ℝ³`, the derivative at `h = 0` of `h ↦ R(h ω) γ` equals `γ × ω`. -/
theorem hasDerivAt_gammaMethodCStep_zero (ω γ : Fin 3 → ℝ) :
    HasDerivAt (fun h : ℝ ↦ gammaMethodCStep h ω γ) (γ ⨯₃ ω) 0 := by
  by_cases hω : ω ⬝ᵥ ω = 0
  · have hω0 : ω = 0 := by
      simp only [vec3_dotProduct] at hω
      refine funext fun
        | 0 => ?_
        | 1 => ?_
        | 2 => ?_
      all_goals
        simp only [Pi.zero_apply]
        nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 1), sq_nonneg (ω 2)]
    rw [hω0, map_zero]
    have hconst : (fun h : ℝ ↦ gammaMethodCStep h 0 γ) = fun _ ↦ γ := by
      ext h i
      simp [gammaMethodCStep]
    rw [hconst]
    exact hasDerivAt_const 0 γ
  · have hnonneg : 0 ≤ ω ⬝ᵥ ω := by
      simp only [vec3_dotProduct]
      nlinarith [mul_self_nonneg (ω 0), mul_self_nonneg (ω 1), mul_self_nonneg (ω 2)]
    have hpos : 0 < ω ⬝ᵥ ω := lt_of_le_of_ne hnonneg (Ne.symm hω)
    set r := Real.sqrt (ω ⬝ᵥ ω) with hr_def
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    set n := (1 / r) • ω with hn_def
    have hformula : ∀ h : ℝ, gammaMethodCStep h ω γ =
        Real.cos (h * r) • γ + ((1 - Real.cos (h * r)) * (n ⬝ᵥ γ)) • n +
          Real.sin (h * r) • (γ ⨯₃ n) := by
      intro h
      by_cases hh : h = 0
      · subst hh
        simp [gammaMethodCStep]
      · have hθ : (h • ω) ⬝ᵥ (h • ω) ≠ 0 := by
          simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
          exact mul_ne_zero hh (mul_ne_zero hh hω)
        have hsqrt : Real.sqrt ((h • ω) ⬝ᵥ (h • ω)) = |h| * r := by
          simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
          rw [← mul_assoc, Real.sqrt_mul (mul_self_nonneg h), Real.sqrt_mul_self_eq_abs]
        rw [gammaMethodCStep, rodriguesMatrix_eq_axisAngle hθ, rodriguesAxisAngle_mulVec, hsqrt]
        by_cases hpos_h : 0 < h
        · have habs : |h| = h := abs_of_pos hpos_h
          have hn' : (1 / (h * r)) • (h • ω) = n := by
            rw [smul_smul]
            congr 1
            field_simp [hh, hr_ne]
          rw [habs, hn']
        · have hneg_h : h < 0 := lt_of_le_of_ne (not_lt.mp hpos_h) hh
          have habs : |h| = -h := abs_of_neg hneg_h
          have hn' : (1 / (-h * r)) • (h • ω) = -n := by
            rw [smul_smul, hn_def, ← neg_smul]
            congr 1
            field_simp [hh, hr_ne]
          rw [habs, hn', neg_mul, Real.cos_neg, Real.sin_neg]
          simp only [neg_dotProduct, map_neg, smul_neg, neg_smul, neg_neg, mul_neg]
    have hfun : (fun h : ℝ ↦ gammaMethodCStep h ω γ) =
        fun h : ℝ ↦ Real.cos (h * r) • γ + ((1 - Real.cos (h * r)) * (n ⬝ᵥ γ)) • n +
          Real.sin (h * r) • (γ ⨯₃ n) := funext hformula
    rw [hfun]
    have hcos : HasDerivAt (fun h : ℝ ↦ Real.cos (h * r)) 0 0 := by
      have hd := (Real.hasDerivAt_cos (0 * r)).comp 0 ((hasDerivAt_id (0 : ℝ)).mul_const r)
      convert hd using 1
      · funext y; rfl
      · simp
    have hsin : HasDerivAt (fun h : ℝ ↦ Real.sin (h * r)) r 0 := by
      have hd := (Real.hasDerivAt_sin (0 * r)).comp 0 ((hasDerivAt_id (0 : ℝ)).mul_const r)
      convert hd using 1
      · funext y; rfl
      · simp
    have h1 : HasDerivAt (fun h : ℝ ↦ Real.cos (h * r) • γ) ((0 : ℝ) • γ) 0 := hcos.smul_const γ
    have h2 : HasDerivAt (fun h : ℝ ↦ ((1 - Real.cos (h * r)) * (n ⬝ᵥ γ)) • n)
        ((0 : ℝ) • n) 0 := by
      have hsc : HasDerivAt (fun h : ℝ ↦ (1 - Real.cos (h * r)) * (n ⬝ᵥ γ)) 0 0 := by
        have hd := ((hasDerivAt_const 0 (1 : ℝ)).sub hcos).mul_const (n ⬝ᵥ γ)
        convert hd using 1
        ring
      exact hsc.smul_const n
    have h3 : HasDerivAt (fun h : ℝ ↦ Real.sin (h * r) • (γ ⨯₃ n)) (r • (γ ⨯₃ n)) 0 :=
      hsin.smul_const (γ ⨯₃ n)
    have htot := (h1.add h2).add h3
    convert htot using 1
    simp only [zero_mul, zero_smul, zero_add, hn_def, LinearMap.map_smul, smul_smul,
      mul_one_div_cancel hr_ne, one_smul]

/-- Non-constant intended-domain solution of the continuous Kowalevski (`c₀ = 0`) and Poisson
equations on the unit sphere (`γ² = 1`, `γ₃ = 0`), with stereographic trajectory satisfying the
Riccati ODE `hasDerivAt_gammaToStereo_of_poisson`. -/
theorem isKowalevskiSol_precession (ω₃ : ℝ) :
    let ω : ℝ → Fin 3 → ℝ := fun _ ↦ ![0, 0, ω₃]
    let γ : ℝ → Fin 3 → ℝ := fun t ↦ ![Real.cos (ω₃ * t), -Real.sin (ω₃ * t), 0]
    IsKowalevskiSol 0 ω γ ∧ ∀ t : ℝ, γ t ⬝ᵥ γ t = 1 ∧ 1 + γ t 2 ≠ 0 := by
  intro ω γ
  constructor
  · rw [isKowalevskiSol_iff_components]
    intro t
    have hc : HasDerivAt (fun s ↦ Real.cos (ω₃ * s)) (-ω₃ * Real.sin (ω₃ * t)) t := by
      have hd := (Real.hasDerivAt_cos (ω₃ * t)).comp t ((hasDerivAt_id t).const_mul ω₃)
      convert hd using 1
      · funext s; rfl
      · ring
    have hs : HasDerivAt (fun s ↦ -Real.sin (ω₃ * s)) (-ω₃ * Real.cos (ω₃ * t)) t := by
      have hd := ((Real.hasDerivAt_sin (ω₃ * t)).comp t ((hasDerivAt_id t).const_mul ω₃)).neg
      convert hd using 1
      · funext s; rfl
      · ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [ω] using hasDerivAt_const t (0 : ℝ)
    · simpa [ω] using hasDerivAt_const t (0 : ℝ)
    · simpa [ω] using hasDerivAt_const t ω₃
    · convert hc using 1
      · simp only [γ, cons_val]
      · simp only [ω, γ, cons_val]; ring
    · convert hs using 1
      · simp only [γ, cons_val]
      · simp only [ω, γ, cons_val]; ring
    · convert hasDerivAt_const t (0 : ℝ) using 1
      · simp only [γ, cons_val]
      · simp only [ω, γ, cons_val]; ring
  · intro t
    refine ⟨?_, ?_⟩
    · simp only [γ, vec3_dotProduct, cons_val]
      nlinarith [Real.cos_sq_add_sin_sq (ω₃ * t)]
    · simp [γ]

/-- Non-steady intended-domain solution of the normalized continuous Kowalevski top with nonzero
gravity (`c₀ = 2 α²`) on the unit sphere `γ² = 1`, obtained by specializing
`isEulerPoissonSol_kowalevski_separatrix` to `C = 1`. -/
theorem isKowalevskiSol_separatrix (α : ℝ) :
    let ω : ℝ → Fin 3 → ℝ := fun t ↦ ![0, 2 * α / Real.cosh (α * t), 0]
    let γ : ℝ → Fin 3 → ℝ := fun t ↦
      ![1 - 2 / Real.cosh (α * t) ^ 2, 0,
        -2 * Real.sinh (α * t) / Real.cosh (α * t) ^ 2]
    IsKowalevskiSol (2 * α ^ 2) ω γ ∧ ∀ t : ℝ, γ t ⬝ᵥ γ t = 1 := by
  simpa [IsKowalevskiSol, kowalevskiParams] using isEulerPoissonSol_kowalevski_separatrix 1 α

end Papers.arxiv_2309_11746.RigidBody
