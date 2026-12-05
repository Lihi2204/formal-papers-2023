module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Escorcia, Erwin Suazo, "On explicit
   soliton solutions and blow-up for coupled variable coefficient nonlinear Schr\"{o}dinger
   equations", arXiv:2310.14440 (v1), https://arxiv.org/abs/2310.14440. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Core Definitions for Coupled Variable-Coefficient NLS Systems

This module defines the coupled variable-coefficient nonlinear Schrödinger (VCNLS) PDE systems,
constant-coefficient Manakov-type coupled NLS systems, Riccati and modified Riccati ODE systems,
and similarity transformations in one and `n` spatial dimensions under standard Lean axioms.

## Main declarations

- `VCNLSCoefficients1D`: time-dependent coefficients `(a, b, c, d, f, g, h)` and nonlinearity
  exponent `s` for the 1D coupled VCNLS system.
- `SolvesVCNLS1D`: pointwise classical differentiability and PDE satisfaction for the 1D coupled
  VCNLS system.
- `SolvesConstNLS1D`, `SolvesManakov1D`: pointwise classical differentiability and PDE satisfaction
  for the constant-coefficient coupled NLS and focusing Manakov systems.
- `SimilarityTransform1D`, `IsRiccatiSolution1D`, `IsModifiedRiccatiSolution1D`: 1D similarity
  transformation, plane-wave blowup ansatz, and Riccati / modified Riccati ODE systems.
- `SimilarityTransformND`, `IsRiccatiSolutionND`, `SolvesVCNLSND`, `SolvesConstNLSND`:
  `n`-dimensional VCNLS and constant-coefficient coupled NLS systems on `EuclideanSpace ℝ (Fin n)`.

## Source correspondence

- `main2.tex` (`arXiv:2310.14440v1`):
  `\ref{VCNL1}`–`\ref{VCNL2}`, `\ref{ManakovSystem1}`–`\ref{ManakovSystem2}`,
  `\ref{vcNLS1}`–`\ref{vcNLS2}`, `\ref{form1}`–`\ref{form2}`, `\ref{rica1}`–`\ref{rica6}`,
  `\ref{sus1}`, `\ref{Classical 1}`–`\ref{Cassical 2}`, `\ref{vcNLS3}`–`\ref{vcNLS4}`,
  `\ref{SolExp1}`–`\ref{SolExp2}`, `\ref{Rica1}`–`\ref{Rica6}`, `\ref{Sus1}`,
  `\ref{nDa}`–`\ref{nDb}`, `\ref{GNa}`–`\ref{GNb}`, `\ref{RM1}`–`\ref{RM6}`.

## Formalization Notes

None in the system definitions; see `README.md#formalization-notes` for discrepancies in
specific closed-form solution formulas.
-/

@[expose] public section

namespace Papers.arxiv_2310_14440

open Complex Real
open scoped InnerProductSpace

/-! ### 1D Coupled VCNLS and Constant-Coefficient Manakov Systems -/

/-- Time-dependent coefficient functions `a, b, c, d, f, g, h : ℝ → ℝ` and nonlinearity exponent
`s : ℝ` for the one-dimensional coupled variable-coefficient nonlinear Schrödinger system. -/
@[ext]
structure VCNLSCoefficients1D where
  /-- Dispersion management coefficient `a(t)`. -/
  a : ℝ → ℝ
  /-- Quadratic potential coefficient `b(t)`. -/
  b : ℝ → ℝ
  /-- Linear drift coefficient `c(t)`. -/
  c : ℝ → ℝ
  /-- Gain/loss damping coefficient `d(t)`. -/
  d : ℝ → ℝ
  /-- Linear potential coefficient `f(t)`. -/
  f : ℝ → ℝ
  /-- Constant drift coefficient `g(t)`. -/
  g : ℝ → ℝ
  /-- Nonlinearity management coefficient `h(t)`. -/
  h : ℝ → ℝ
  /-- Nonlinearity exponent `s` (with `s = 1` for cubic nonlinearity). -/
  s : ℝ

/-- Classical pointwise solution predicate at `(x, t)` for the one-dimensional coupled
variable-coefficient nonlinear Schrödinger system
`i ψ_t = -a(t) ψ_{xx} + (b(t) x^2 - i d(t) - x f(t)) ψ + i (g(t) - c(t) x) ψ_x`
`        + h(t) (‖φ‖^{2s} + ‖ψ‖^{2s}) ψ`,
and symmetrically for `φ`. -/
def SolvesVCNLS1D (C : VCNLSCoefficients1D) (ψ φ : ℝ → ℝ → ℂ) (x t : ℝ) : Prop :=
  DifferentiableAt ℝ (fun τ ↦ ψ x τ) t ∧
  DifferentiableAt ℝ (fun y ↦ ψ y t) x ∧
  DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ ψ z t) y) x ∧
  DifferentiableAt ℝ (fun τ ↦ φ x τ) t ∧
  DifferentiableAt ℝ (fun y ↦ φ y t) x ∧
  DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ φ z t) y) x ∧
  I * deriv (fun τ ↦ ψ x τ) t =
    -(C.a t : ℂ) * deriv (fun y ↦ deriv (fun z ↦ ψ z t) y) x +
      ((C.b t * x ^ 2 : ℝ) - I * (C.d t : ℂ) - (x * C.f t : ℝ)) * ψ x t +
      I * ((C.g t - C.c t * x : ℝ) : ℂ) * deriv (fun y ↦ ψ y t) x +
      ((C.h t * (‖φ x t‖ ^ (2 * C.s) + ‖ψ x t‖ ^ (2 * C.s)) : ℝ) : ℂ) * ψ x t ∧
  I * deriv (fun τ ↦ φ x τ) t =
    -(C.a t : ℂ) * deriv (fun y ↦ deriv (fun z ↦ φ z t) y) x +
      ((C.b t * x ^ 2 : ℝ) - I * (C.d t : ℂ) - (x * C.f t : ℝ)) * φ x t +
      I * ((C.g t - C.c t * x : ℝ) : ℂ) * deriv (fun y ↦ φ y t) x +
      ((C.h t * (‖φ x t‖ ^ (2 * C.s) + ‖ψ x t‖ ^ (2 * C.s)) : ℝ) : ℂ) * φ x t

/-- Unfolding equivalence for `SolvesVCNLS1D`. -/
theorem solvesVCNLS1D_iff (C : VCNLSCoefficients1D) (ψ φ : ℝ → ℝ → ℂ) (x t : ℝ) :
    SolvesVCNLS1D C ψ φ x t ↔
      DifferentiableAt ℝ (fun τ ↦ ψ x τ) t ∧
      DifferentiableAt ℝ (fun y ↦ ψ y t) x ∧
      DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ ψ z t) y) x ∧
      DifferentiableAt ℝ (fun τ ↦ φ x τ) t ∧
      DifferentiableAt ℝ (fun y ↦ φ y t) x ∧
      DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ φ z t) y) x ∧
      I * deriv (fun τ ↦ ψ x τ) t =
        -(C.a t : ℂ) * deriv (fun y ↦ deriv (fun z ↦ ψ z t) y) x +
          ((C.b t * x ^ 2 : ℝ) - I * (C.d t : ℂ) - (x * C.f t : ℝ)) * ψ x t +
          I * ((C.g t - C.c t * x : ℝ) : ℂ) * deriv (fun y ↦ ψ y t) x +
          ((C.h t * (‖φ x t‖ ^ (2 * C.s) + ‖ψ x t‖ ^ (2 * C.s)) : ℝ) : ℂ) * ψ x t ∧
      I * deriv (fun τ ↦ φ x τ) t =
        -(C.a t : ℂ) * deriv (fun y ↦ deriv (fun z ↦ φ z t) y) x +
          ((C.b t * x ^ 2 : ℝ) - I * (C.d t : ℂ) - (x * C.f t : ℝ)) * φ x t +
          I * ((C.g t - C.c t * x : ℝ) : ℂ) * deriv (fun y ↦ φ y t) x +
          ((C.h t * (‖φ x t‖ ^ (2 * C.s) + ‖ψ x t‖ ^ (2 * C.s)) : ℝ) : ℂ) * φ x t :=
  Iff.rfl

/-- Classical pointwise solution predicate at `(ξ, τ)` for the one-dimensional constant-coefficient
coupled nonlinear Schrödinger system
`i χ_τ - l₀ χ_{ξξ} + l₀ lam (‖φ‖^{2s} + ‖χ‖^{2s}) χ = 0`,
`i φ_τ - l₀ φ_{ξξ} + l₀ lam (‖φ‖^{2s} + ‖χ‖^{2s}) φ = 0`,
requiring joint Fréchet differentiability in `(ξ, τ)` and second-order spatial differentiability. -/
def SolvesConstNLS1D (l₀ lam s : ℝ) (χ φ : ℝ → ℝ → ℂ) (ξ τ : ℝ) : Prop :=
  DifferentiableAt ℝ (Function.uncurry χ) (ξ, τ) ∧
  DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ χ z τ) y) ξ ∧
  DifferentiableAt ℝ (Function.uncurry φ) (ξ, τ) ∧
  DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ φ z τ) y) ξ ∧
  I * deriv (fun σ ↦ χ ξ σ) τ - (l₀ : ℂ) * deriv (fun y ↦ deriv (fun z ↦ χ z τ) y) ξ +
      ((l₀ * lam * (‖φ ξ τ‖ ^ (2 * s) + ‖χ ξ τ‖ ^ (2 * s)) : ℝ) : ℂ) * χ ξ τ = 0 ∧
  I * deriv (fun σ ↦ φ ξ σ) τ - (l₀ : ℂ) * deriv (fun y ↦ deriv (fun z ↦ φ z τ) y) ξ +
      ((l₀ * lam * (‖φ ξ τ‖ ^ (2 * s) + ‖χ ξ τ‖ ^ (2 * s)) : ℝ) : ℂ) * φ ξ τ = 0

/-- Unfolding equivalence for `SolvesConstNLS1D`. -/
theorem solvesConstNLS1D_iff (l₀ lam s : ℝ) (χ φ : ℝ → ℝ → ℂ) (ξ τ : ℝ) :
    SolvesConstNLS1D l₀ lam s χ φ ξ τ ↔
      DifferentiableAt ℝ (Function.uncurry χ) (ξ, τ) ∧
      DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ χ z τ) y) ξ ∧
      DifferentiableAt ℝ (Function.uncurry φ) (ξ, τ) ∧
      DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ φ z τ) y) ξ ∧
      I * deriv (fun σ ↦ χ ξ σ) τ - (l₀ : ℂ) * deriv (fun y ↦ deriv (fun z ↦ χ z τ) y) ξ +
          ((l₀ * lam * (‖φ ξ τ‖ ^ (2 * s) + ‖χ ξ τ‖ ^ (2 * s)) : ℝ) : ℂ) * χ ξ τ = 0 ∧
      I * deriv (fun σ ↦ φ ξ σ) τ - (l₀ : ℂ) * deriv (fun y ↦ deriv (fun z ↦ φ z τ) y) ξ +
          ((l₀ * lam * (‖φ ξ τ‖ ^ (2 * s) + ‖χ ξ τ‖ ^ (2 * s)) : ℝ) : ℂ) * φ ξ τ = 0 :=
  Iff.rfl

/-- Classical pointwise solution predicate at `(ξ, τ)` for the focusing Manakov system
`i χ_τ + χ_{ξξ} + 2 (‖φ‖^2 + ‖χ‖^2) χ = 0`,
`i φ_τ + φ_{ξξ} + 2 (‖φ‖^2 + ‖χ‖^2) φ = 0`,
corresponding to `l₀ = -1`, `lam = -2`, and `s = 1`. -/
def SolvesManakov1D (χ φ : ℝ → ℝ → ℂ) (ξ τ : ℝ) : Prop :=
  SolvesConstNLS1D (-1) (-2) 1 χ φ ξ τ

/-- Equivalence between `SolvesManakov1D` and the standard focusing Manakov PDE equations. -/
theorem solvesManakov1D_iff (χ φ : ℝ → ℝ → ℂ) (ξ τ : ℝ) :
    SolvesManakov1D χ φ ξ τ ↔
      DifferentiableAt ℝ (Function.uncurry χ) (ξ, τ) ∧
      DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ χ z τ) y) ξ ∧
      DifferentiableAt ℝ (Function.uncurry φ) (ξ, τ) ∧
      DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ φ z τ) y) ξ ∧
      I * deriv (fun σ ↦ χ ξ σ) τ + deriv (fun y ↦ deriv (fun z ↦ χ z τ) y) ξ +
          ((2 * (‖φ ξ τ‖ ^ 2 + ‖χ ξ τ‖ ^ 2) : ℝ) : ℂ) * χ ξ τ = 0 ∧
      I * deriv (fun σ ↦ φ ξ σ) τ + deriv (fun y ↦ deriv (fun z ↦ φ z τ) y) ξ +
          ((2 * (‖φ ξ τ‖ ^ 2 + ‖χ ξ τ‖ ^ 2) : ℝ) : ℂ) * φ ξ τ = 0 := by
  unfold SolvesManakov1D SolvesConstNLS1D
  simp only [ofReal_neg, ofReal_one, neg_mul, one_mul, sub_neg_eq_add, mul_neg, neg_neg,
    mul_one, Real.rpow_two]

/-! ### 1D Similarity Transformation and Riccati ODE Systems -/

/-- Time-dependent modulation functions `(α, β, γ, δ, ε, κ, μ)` defining the one-dimensional
similarity transformation and plane-wave blowup ansatz. -/
@[ext]
structure SimilarityTransform1D where
  /-- Quadratic spatial chirp `α(t)`. -/
  α : ℝ → ℝ
  /-- Spatial scaling `β(t)`. -/
  β : ℝ → ℝ
  /-- Rescaled time `γ(t)`. -/
  γ : ℝ → ℝ
  /-- Linear spatial phase `δ(t)`. -/
  δ : ℝ → ℝ
  /-- Spatial translation `ε(t)`. -/
  ε : ℝ → ℝ
  /-- Purely time-dependent phase `κ(t)`. -/
  κ : ℝ → ℝ
  /-- Amplitude scaling `μ(t)`. -/
  μ : ℝ → ℝ

/-- Rescaled spatial coordinate `ξ(x, t) = β(t) x + ε(t)`. -/
def SimilarityTransform1D.xi (P : SimilarityTransform1D) (x t : ℝ) : ℝ :=
  P.β t * x + P.ε t

/-- Evaluation of `SimilarityTransform1D.xi`. -/
@[simp]
theorem SimilarityTransform1D.xi_apply (P : SimilarityTransform1D) (x t : ℝ) :
    P.xi x t = P.β t * x + P.ε t :=
  (rfl)

/-- Similarity-transformed wavefunction
`ψ(x, t) = μ(t)^(-1/2) exp(i(α(t) x^2 + δ(t) x + κ(t))) χ(β(t) x + ε(t), γ(t))`. -/
noncomputable def SimilarityTransform1D.apply (P : SimilarityTransform1D) (χ : ℝ → ℝ → ℂ)
    (x t : ℝ) : ℂ :=
  ((Real.sqrt (P.μ t))⁻¹ : ℝ) *
    Complex.exp (I * ((P.α t * x ^ 2 + P.δ t * x + P.κ t : ℝ) : ℂ)) *
    χ (P.xi x t) (P.γ t)

/-- Unfolding equation for `SimilarityTransform1D.apply`. -/
theorem SimilarityTransform1D.apply_def (P : SimilarityTransform1D) (χ : ℝ → ℝ → ℂ) (x t : ℝ) :
    P.apply χ x t =
      ((Real.sqrt (P.μ t))⁻¹ : ℝ) *
        Complex.exp (I * ((P.α t * x ^ 2 + P.δ t * x + P.κ t : ℝ) : ℂ)) *
        χ (P.xi x t) (P.γ t) :=
  (rfl)

/-- Norm of `SimilarityTransform1D.apply χ x t`. -/
@[simp]
theorem SimilarityTransform1D.norm_apply (P : SimilarityTransform1D) (χ : ℝ → ℝ → ℂ) (x t : ℝ) :
    ‖P.apply χ x t‖ = (Real.sqrt (P.μ t))⁻¹ * ‖χ (P.xi x t) (P.γ t)‖ := by
  rw [apply_def, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    Complex.norm_exp_I_mul_ofReal, mul_one]

/-- Plane-wave blowup ansatz
`ψ(x, t) = μ(t)^(-1/2) exp(i(α(t) x^2 + β(t) x y + γ(t) y^2 + δ(t) x + ε(t) y + κ(t)))`. -/
noncomputable def SimilarityTransform1D.blowupWave (P : SimilarityTransform1D) (y x t : ℝ) : ℂ :=
  ((Real.sqrt (P.μ t))⁻¹ : ℝ) *
    Complex.exp (I * ((P.α t * x ^ 2 + P.β t * x * y + P.γ t * y ^ 2 +
      P.δ t * x + P.ε t * y + P.κ t : ℝ) : ℂ))

/-- Unfolding equation for `SimilarityTransform1D.blowupWave`. -/
theorem SimilarityTransform1D.blowupWave_def (P : SimilarityTransform1D) (y x t : ℝ) :
    P.blowupWave y x t =
      ((Real.sqrt (P.μ t))⁻¹ : ℝ) *
        Complex.exp (I * ((P.α t * x ^ 2 + P.β t * x * y + P.γ t * y ^ 2 +
          P.δ t * x + P.ε t * y + P.κ t : ℝ) : ℂ)) :=
  (rfl)

/-- Norm of `SimilarityTransform1D.blowupWave y x t` equals `(√(μ(t)))⁻¹`. -/
@[simp]
theorem SimilarityTransform1D.norm_blowupWave (P : SimilarityTransform1D) (y x t : ℝ) :
    ‖P.blowupWave y x t‖ = (Real.sqrt (P.μ t))⁻¹ := by
  rw [blowupWave_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    Complex.norm_exp_I_mul_ofReal, mul_one]

/-- The one-dimensional Riccati ODE system at time `t` for `(α, β, γ, δ, ε, κ, μ)`, coupling
the six modulation ODEs with the amplitude damping relation `μ' = (4 a α + 2 d) μ`. -/
def IsRiccatiSolution1D (C : VCNLSCoefficients1D) (P : SimilarityTransform1D) (l₀ t : ℝ) : Prop :=
  DifferentiableAt ℝ P.α t ∧
  DifferentiableAt ℝ P.β t ∧
  DifferentiableAt ℝ P.γ t ∧
  DifferentiableAt ℝ P.δ t ∧
  DifferentiableAt ℝ P.ε t ∧
  DifferentiableAt ℝ P.κ t ∧
  DifferentiableAt ℝ P.μ t ∧
  deriv P.α t + C.b t + 2 * C.c t * P.α t + 4 * C.a t * (P.α t) ^ 2 = 0 ∧
  deriv P.β t + (C.c t + 4 * C.a t * P.α t) * P.β t = 0 ∧
  deriv P.γ t + C.a t * (P.β t) ^ 2 * l₀ = 0 ∧
  deriv P.δ t + (C.c t + 4 * C.a t * P.α t) * P.δ t = C.f t + 2 * P.α t * C.g t ∧
  deriv P.ε t = (C.g t - 2 * C.a t * P.δ t) * P.β t ∧
  deriv P.κ t = C.g t * P.δ t - C.a t * (P.δ t) ^ 2 ∧
  deriv P.μ t = (4 * C.a t * P.α t + 2 * C.d t) * P.μ t

/-- Unfolding equivalence for `IsRiccatiSolution1D`. -/
theorem isRiccatiSolution1D_iff (C : VCNLSCoefficients1D) (P : SimilarityTransform1D)
    (l₀ t : ℝ) :
    IsRiccatiSolution1D C P l₀ t ↔
      DifferentiableAt ℝ P.α t ∧
      DifferentiableAt ℝ P.β t ∧
      DifferentiableAt ℝ P.γ t ∧
      DifferentiableAt ℝ P.δ t ∧
      DifferentiableAt ℝ P.ε t ∧
      DifferentiableAt ℝ P.κ t ∧
      DifferentiableAt ℝ P.μ t ∧
      deriv P.α t + C.b t + 2 * C.c t * P.α t + 4 * C.a t * (P.α t) ^ 2 = 0 ∧
      deriv P.β t + (C.c t + 4 * C.a t * P.α t) * P.β t = 0 ∧
      deriv P.γ t + C.a t * (P.β t) ^ 2 * l₀ = 0 ∧
      deriv P.δ t + (C.c t + 4 * C.a t * P.α t) * P.δ t = C.f t + 2 * P.α t * C.g t ∧
      deriv P.ε t = (C.g t - 2 * C.a t * P.δ t) * P.β t ∧
      deriv P.κ t = C.g t * P.δ t - C.a t * (P.δ t) ^ 2 ∧
      deriv P.μ t = (4 * C.a t * P.α t + 2 * C.d t) * P.μ t :=
  Iff.rfl

/-- The modified one-dimensional Riccati ODE system at time `t` for `(α, β, γ, δ, ε, κ, μ)`,
where the phase `κ` equation includes the nonlinear term `-2 h(t) / μ(t)^s`. -/
def IsModifiedRiccatiSolution1D (C : VCNLSCoefficients1D) (P : SimilarityTransform1D) (t : ℝ) :
    Prop :=
  DifferentiableAt ℝ P.α t ∧
  DifferentiableAt ℝ P.β t ∧
  DifferentiableAt ℝ P.γ t ∧
  DifferentiableAt ℝ P.δ t ∧
  DifferentiableAt ℝ P.ε t ∧
  DifferentiableAt ℝ P.κ t ∧
  DifferentiableAt ℝ P.μ t ∧
  deriv P.α t + C.b t + 2 * C.c t * P.α t + 4 * C.a t * (P.α t) ^ 2 = 0 ∧
  deriv P.β t + (C.c t + 4 * C.a t * P.α t) * P.β t = 0 ∧
  deriv P.γ t + C.a t * (P.β t) ^ 2 = 0 ∧
  deriv P.δ t + (C.c t + 4 * C.a t * P.α t) * P.δ t = C.f t + 2 * P.α t * C.g t ∧
  deriv P.ε t = (C.g t - 2 * C.a t * P.δ t) * P.β t ∧
  deriv P.κ t = C.g t * P.δ t - C.a t * (P.δ t) ^ 2 - 2 * C.h t / (P.μ t) ^ C.s ∧
  deriv P.μ t = (4 * C.a t * P.α t + 2 * C.d t) * P.μ t

/-- Unfolding equivalence for `IsModifiedRiccatiSolution1D`. -/
theorem isModifiedRiccatiSolution1D_iff (C : VCNLSCoefficients1D) (P : SimilarityTransform1D)
    (t : ℝ) :
    IsModifiedRiccatiSolution1D C P t ↔
      DifferentiableAt ℝ P.α t ∧
      DifferentiableAt ℝ P.β t ∧
      DifferentiableAt ℝ P.γ t ∧
      DifferentiableAt ℝ P.δ t ∧
      DifferentiableAt ℝ P.ε t ∧
      DifferentiableAt ℝ P.κ t ∧
      DifferentiableAt ℝ P.μ t ∧
      deriv P.α t + C.b t + 2 * C.c t * P.α t + 4 * C.a t * (P.α t) ^ 2 = 0 ∧
      deriv P.β t + (C.c t + 4 * C.a t * P.α t) * P.β t = 0 ∧
      deriv P.γ t + C.a t * (P.β t) ^ 2 = 0 ∧
      deriv P.δ t + (C.c t + 4 * C.a t * P.α t) * P.δ t = C.f t + 2 * P.α t * C.g t ∧
      deriv P.ε t = (C.g t - 2 * C.a t * P.δ t) * P.β t ∧
      deriv P.κ t = C.g t * P.δ t - C.a t * (P.δ t) ^ 2 - 2 * C.h t / (P.μ t) ^ C.s ∧
      deriv P.μ t = (4 * C.a t * P.α t + 2 * C.d t) * P.μ t :=
  Iff.rfl

/-! ### `n`-Dimensional Coupled VCNLS and Similarity Transformation -/

/-- Time-dependent modulation functions `(α, β, γ, δᵢ, εᵢ, κᵢ, μ)` defining the `n`-dimensional
similarity transformation. -/
@[ext]
structure SimilarityTransformND (n : ℕ) where
  /-- Isotropic quadratic spatial chirp `α(t)`. -/
  α : ℝ → ℝ
  /-- Isotropic spatial scaling `β(t)`. -/
  β : ℝ → ℝ
  /-- Rescaled time `γ(t)`. -/
  γ : ℝ → ℝ
  /-- Coordinate-wise linear spatial phase `δᵢ(t)`. -/
  δ : Fin n → ℝ → ℝ
  /-- Coordinate-wise spatial translation `εᵢ(t)`. -/
  ε : Fin n → ℝ → ℝ
  /-- Coordinate-wise time-dependent phase `κᵢ(t)`. -/
  κ : Fin n → ℝ → ℝ
  /-- Amplitude scaling `μ(t)`. -/
  μ : ℝ → ℝ

/-- Rescaled spatial vector `ξ(x, t)` in `EuclideanSpace ℝ (Fin n)` with components
`ξᵢ = β(t) xᵢ + εᵢ(t)`. -/
noncomputable def SimilarityTransformND.xi {n : ℕ} (P : SimilarityTransformND n)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦ P.β t * x i + P.ε i t

/-- Component evaluation of `SimilarityTransformND.xi`. -/
@[simp]
theorem SimilarityTransformND.xi_apply {n : ℕ} (P : SimilarityTransformND n)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : Fin n) :
    P.xi x t i = P.β t * x i + P.ε i t :=
  (rfl)

/-- `n`-dimensional similarity-transformed wavefunction
`ψ(x, t) = μ(t)^(-1/2) exp(i ∑ᵢ (α(t) xᵢ^2 + δᵢ(t) xᵢ + κᵢ(t))) u(ξ(x, t), γ(t))`. -/
noncomputable def SimilarityTransformND.apply {n : ℕ} (P : SimilarityTransformND n)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℂ :=
  ((Real.sqrt (P.μ t))⁻¹ : ℝ) *
    Complex.exp (I * ((∑ i : Fin n, (P.α t * (x i) ^ 2 + P.δ i t * x i + P.κ i t) : ℝ) : ℂ)) *
    u (P.xi x t) (P.γ t)

/-- Unfolding equation for `SimilarityTransformND.apply`. -/
theorem SimilarityTransformND.apply_def {n : ℕ} (P : SimilarityTransformND n)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    P.apply u x t =
      ((Real.sqrt (P.μ t))⁻¹ : ℝ) *
        Complex.exp
          (I * ((∑ i : Fin n, (P.α t * (x i) ^ 2 + P.δ i t * x i + P.κ i t) : ℝ) : ℂ)) *
        u (P.xi x t) (P.γ t) :=
  (rfl)

/-- Norm of `SimilarityTransformND.apply u x t`. -/
@[simp]
theorem SimilarityTransformND.norm_apply {n : ℕ} (P : SimilarityTransformND n)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ‖P.apply u x t‖ = (Real.sqrt (P.μ t))⁻¹ * ‖u (P.xi x t) (P.γ t)‖ := by
  rw [apply_def, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    Complex.norm_exp_I_mul_ofReal, mul_one]

/-- The `n`-dimensional Riccati ODE system at time `t` for `(α, β, γ, δᵢ, εᵢ, κᵢ, μ)`, coupling
the isotropic and coordinate-wise Riccati equations with `μ' = 4 n a α μ`. -/
def IsRiccatiSolutionND {n : ℕ} (a b : ℝ → ℝ) (P : SimilarityTransformND n) (t : ℝ) : Prop :=
  DifferentiableAt ℝ P.α t ∧
  DifferentiableAt ℝ P.β t ∧
  DifferentiableAt ℝ P.γ t ∧
  (∀ i : Fin n, DifferentiableAt ℝ (P.δ i) t) ∧
  (∀ i : Fin n, DifferentiableAt ℝ (P.ε i) t) ∧
  (∀ i : Fin n, DifferentiableAt ℝ (P.κ i) t) ∧
  DifferentiableAt ℝ P.μ t ∧
  deriv P.α t + b t + 4 * a t * (P.α t) ^ 2 = 0 ∧
  deriv P.β t + 4 * a t * P.α t * P.β t = 0 ∧
  deriv P.γ t + a t * (P.β t) ^ 2 = 0 ∧
  (∀ i : Fin n, deriv (P.δ i) t + 4 * a t * P.α t * P.δ i t = 0) ∧
  (∀ i : Fin n, deriv (P.ε i) t + 2 * a t * P.β t * P.δ i t = 0) ∧
  (∀ i : Fin n, deriv (P.κ i) t + a t * (P.δ i t) ^ 2 = 0) ∧
  deriv P.μ t = 4 * (n : ℝ) * a t * P.α t * P.μ t

/-- Unfolding equivalence for `IsRiccatiSolutionND`. -/
theorem isRiccatiSolutionND_iff {n : ℕ} (a b : ℝ → ℝ) (P : SimilarityTransformND n) (t : ℝ) :
    IsRiccatiSolutionND a b P t ↔
      DifferentiableAt ℝ P.α t ∧
      DifferentiableAt ℝ P.β t ∧
      DifferentiableAt ℝ P.γ t ∧
      (∀ i : Fin n, DifferentiableAt ℝ (P.δ i) t) ∧
      (∀ i : Fin n, DifferentiableAt ℝ (P.ε i) t) ∧
      (∀ i : Fin n, DifferentiableAt ℝ (P.κ i) t) ∧
      DifferentiableAt ℝ P.μ t ∧
      deriv P.α t + b t + 4 * a t * (P.α t) ^ 2 = 0 ∧
      deriv P.β t + 4 * a t * P.α t * P.β t = 0 ∧
      deriv P.γ t + a t * (P.β t) ^ 2 = 0 ∧
      (∀ i : Fin n, deriv (P.δ i) t + 4 * a t * P.α t * P.δ i t = 0) ∧
      (∀ i : Fin n, deriv (P.ε i) t + 2 * a t * P.β t * P.δ i t = 0) ∧
      (∀ i : Fin n, deriv (P.κ i) t + a t * (P.δ i t) ^ 2 = 0) ∧
      deriv P.μ t = 4 * (n : ℝ) * a t * P.α t * P.μ t :=
  Iff.rfl

/-- Classical pointwise solution predicate at `(x, t)` for the `n`-dimensional nonautonomous
coupled nonlinear Schrödinger system
`i ψ_t = -a(t) Δ ψ + b(t) ‖x‖^2 ψ + lam a(t) β(t)^2 μ(t)^s (‖φ‖^{2s} + ‖ψ‖^{2s}) ψ`,
and symmetrically for `φ`, where `Δ` is the canonical Euclidean Laplacian. -/
def SolvesVCNLSND {n : ℕ} (a b : ℝ → ℝ) (lam s : ℝ) (β μ : ℝ → ℝ)
    (ψ φ : EuclideanSpace ℝ (Fin n) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : Prop :=
  DifferentiableAt ℝ (fun τ ↦ ψ x τ) t ∧
  ContDiffAt ℝ 2 (fun y ↦ ψ y t) x ∧
  DifferentiableAt ℝ (fun τ ↦ φ x τ) t ∧
  ContDiffAt ℝ 2 (fun y ↦ φ y t) x ∧
  I * deriv (fun τ ↦ ψ x τ) t =
    -(a t : ℂ) * Laplacian.laplacian (fun y ↦ ψ y t) x +
      ((b t * ‖x‖ ^ 2 : ℝ) : ℂ) * ψ x t +
      ((lam * a t * (β t) ^ 2 * (μ t) ^ s *
        (‖φ x t‖ ^ (2 * s) + ‖ψ x t‖ ^ (2 * s)) : ℝ) : ℂ) * ψ x t ∧
  I * deriv (fun τ ↦ φ x τ) t =
    -(a t : ℂ) * Laplacian.laplacian (fun y ↦ φ y t) x +
      ((b t * ‖x‖ ^ 2 : ℝ) : ℂ) * φ x t +
      ((lam * a t * (β t) ^ 2 * (μ t) ^ s *
        (‖φ x t‖ ^ (2 * s) + ‖ψ x t‖ ^ (2 * s)) : ℝ) : ℂ) * φ x t

/-- Unfolding equivalence for `SolvesVCNLSND`. -/
theorem solvesVCNLSND_iff {n : ℕ} (a b : ℝ → ℝ) (lam s : ℝ) (β μ : ℝ → ℝ)
    (ψ φ : EuclideanSpace ℝ (Fin n) → ℝ → ℂ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    SolvesVCNLSND a b lam s β μ ψ φ x t ↔
      DifferentiableAt ℝ (fun τ ↦ ψ x τ) t ∧
      ContDiffAt ℝ 2 (fun y ↦ ψ y t) x ∧
      DifferentiableAt ℝ (fun τ ↦ φ x τ) t ∧
      ContDiffAt ℝ 2 (fun y ↦ φ y t) x ∧
      I * deriv (fun τ ↦ ψ x τ) t =
        -(a t : ℂ) * Laplacian.laplacian (fun y ↦ ψ y t) x +
          ((b t * ‖x‖ ^ 2 : ℝ) : ℂ) * ψ x t +
          ((lam * a t * (β t) ^ 2 * (μ t) ^ s *
            (‖φ x t‖ ^ (2 * s) + ‖ψ x t‖ ^ (2 * s)) : ℝ) : ℂ) * ψ x t ∧
      I * deriv (fun τ ↦ φ x τ) t =
        -(a t : ℂ) * Laplacian.laplacian (fun y ↦ φ y t) x +
          ((b t * ‖x‖ ^ 2 : ℝ) : ℂ) * φ x t +
          ((lam * a t * (β t) ^ 2 * (μ t) ^ s *
            (‖φ x t‖ ^ (2 * s) + ‖ψ x t‖ ^ (2 * s)) : ℝ) : ℂ) * φ x t :=
  Iff.rfl

/-- Classical pointwise solution predicate at `(ξ, τ)` for the `n`-dimensional constant-coefficient
coupled nonlinear Schrödinger system
`i u_τ = Δ_ξ u - lam (‖v‖^{2s} + ‖u‖^{2s}) u`,
`i v_τ = Δ_ξ v - lam (‖v‖^{2s} + ‖u‖^{2s}) v`,
requiring joint Fréchet differentiability in `(ξ, τ)` and `C²` spatial regularity. -/
def SolvesConstNLSND {n : ℕ} (lam s : ℝ) (u v : EuclideanSpace ℝ (Fin n) → ℝ → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) (τ : ℝ) : Prop :=
  DifferentiableAt ℝ (Function.uncurry u) (ξ, τ) ∧
  ContDiffAt ℝ 2 (fun y ↦ u y τ) ξ ∧
  DifferentiableAt ℝ (Function.uncurry v) (ξ, τ) ∧
  ContDiffAt ℝ 2 (fun y ↦ v y τ) ξ ∧
  I * deriv (fun σ ↦ u ξ σ) τ =
    Laplacian.laplacian (fun y ↦ u y τ) ξ -
      ((lam * (‖v ξ τ‖ ^ (2 * s) + ‖u ξ τ‖ ^ (2 * s)) : ℝ) : ℂ) * u ξ τ ∧
  I * deriv (fun σ ↦ v ξ σ) τ =
    Laplacian.laplacian (fun y ↦ v y τ) ξ -
      ((lam * (‖v ξ τ‖ ^ (2 * s) + ‖u ξ τ‖ ^ (2 * s)) : ℝ) : ℂ) * v ξ τ

/-- Unfolding equivalence for `SolvesConstNLSND`. -/
theorem solvesConstNLSND_iff {n : ℕ} (lam s : ℝ) (u v : EuclideanSpace ℝ (Fin n) → ℝ → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    SolvesConstNLSND lam s u v ξ τ ↔
      DifferentiableAt ℝ (Function.uncurry u) (ξ, τ) ∧
      ContDiffAt ℝ 2 (fun y ↦ u y τ) ξ ∧
      DifferentiableAt ℝ (Function.uncurry v) (ξ, τ) ∧
      ContDiffAt ℝ 2 (fun y ↦ v y τ) ξ ∧
      I * deriv (fun σ ↦ u ξ σ) τ =
        Laplacian.laplacian (fun y ↦ u y τ) ξ -
          ((lam * (‖v ξ τ‖ ^ (2 * s) + ‖u ξ τ‖ ^ (2 * s)) : ℝ) : ℂ) * u ξ τ ∧
      I * deriv (fun σ ↦ v ξ σ) τ =
        Laplacian.laplacian (fun y ↦ v y τ) ξ -
          ((lam * (‖v ξ τ‖ ^ (2 * s) + ‖u ξ τ‖ ^ (2 * s)) : ℝ) : ℂ) * v ξ τ :=
  Iff.rfl

end Papers.arxiv_2310_14440
