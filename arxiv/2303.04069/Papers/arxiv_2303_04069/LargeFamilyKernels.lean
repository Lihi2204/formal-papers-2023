module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Céline Bonnet, Hélène Leman, "Site
   frequency spectrum of a rescued population under rare resistant mutations", arXiv:2303.04069,
   https://arxiv.org/abs/2303.04069. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Basic
public import Papers.arxiv_2303_04069.IntegralAsymptotics

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Large-Family Integral Kernels for the Site Frequency Spectrum

This module formalizes the large-family site-frequency-spectrum integral kernels `K`, `K_lit`,
`K_pos'`, `L`, and `J = K + L` for `arXiv:2303.04069v2` (`2023-03-07`) together with their `ℝ≥0∞`
extensions to `(0, ∞]`, integrability on `(0, ∞)`, positivity, strict antitone monotonicity,
asymptotic decay at `∞`, and parametric differentiation under the integral sign under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2303_04069.resistantLargeKernel`: positive large-family kernel `K` for neutral
  mutations arising in resistant cells.
* `Papers.arxiv_2303_04069.resistantLargeKernelLiteral`: literal signed kernel `K_lit` from the
  defining display `\label{def:K}`.
* `Papers.arxiv_2303_04069.resistantLargeKernelDeriv`: positive derivative kernel `K_pos'`
  matching `\label{eq:interSb}` and `\label{lem:Sbxeq}` `(i)`.
* `Papers.arxiv_2303_04069.sensitiveLargeKernel`: large-family kernel `L` for hitchhiking
  neutral mutations arising in sensitive cells.
* `Papers.arxiv_2303_04069.totalLargeKernel`: combined large-family kernel `J = K + L`.
* `Papers.arxiv_2303_04069.resistantLargeKernelENN`,
  `Papers.arxiv_2303_04069.resistantLargeKernelLiteralENN`,
  `Papers.arxiv_2303_04069.sensitiveLargeKernelENN`,
  `Papers.arxiv_2303_04069.totalLargeKernelENN`: `ℝ≥0∞` (`WithTop ℝ≥0`) extensions mapping
  `∞ ↦ 0`.
* `Papers.arxiv_2303_04069.hasDerivAt_resistantLargeKernel` and
  `Papers.arxiv_2303_04069.hasDerivAt_resistantLargeKernelLiteral`: parametric differentiation
  on `(0, ∞)`.

## Source correspondence

* Resistant large-family kernel:
  `resistantLargeKernel`, `resistantLargeKernelLiteral`, `resistantLargeKernelDeriv`,
  `resistantLargeKernelENN`, `resistantLargeKernelLiteralENN`.
* Sensitive large-family kernel:
  `sensitiveLargeKernel`, `sensitiveLargeKernelENN`.
* Combined large-family kernel: `totalLargeKernel`,
  `totalLargeKernelENN`.

## Formalization Notes

* In `main.tex:190`, the integrand factor is written
  `exp(-(λ₁ + λ₀) s) - 1 < 0`, making the literal integral (`resistantLargeKernelLiteral`)
  negative (`resistantLargeKernelLiteral_eq_neg`) and strictly increasing
  (`resistantLargeKernelLiteral_sub_neg`), opposite in sign to `\label{eq:expSxapp}`
  (`main.tex:186`), `\label{lem:Sbxeq}` `(ii)` (`main.tex:510`), and `\label{eq:interSux}`
  (`main.tex:921`). `resistantLargeKernel` formalizes the positive kernel matching
  `\label{eq:interSux}`.
* Moreover, `\label{lem:Sbxeq}` `(i)` (`main.tex:502`) and `\label{eq:interSb}` (`main.tex:871`)
  write `K'(x)` for the positive density `resistantLargeKernelDeriv`, which equals the
  derivative of the negative `resistantLargeKernelLiteral`
  (`hasDerivAt_resistantLargeKernelLiteral`) and minus the derivative of the positive
  `resistantLargeKernel` (`hasDerivAt_resistantLargeKernel`).
-/

public section

namespace Papers.arxiv_2303_04069

open Real MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

/-! ### Definitions and API lemmas -/

/-- Positive large-family resistant-mutation kernel
`K(x) = (2 / (λ₀ + λ₁)) ∫_0^∞ (1 - exp(-(λ₁ + λ₀) s)) exp(λ₁ s) exp(-x (λ₁ / b₁) exp(λ₁ s)) ds`
matching `\label{eq:interSux}`. -/
noncomputable def resistantLargeKernel (b₀ d₀ b₁ d₁ x : ℝ) : ℝ :=
  (2 / (lambda0 b₀ d₀ + lambda1 b₁ d₁)) *
    ∫ s in Set.Ioi (0 : ℝ),
      (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * s)) *
        Real.exp (lambda1 b₁ d₁ * s) *
        Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s))

theorem resistantLargeKernel_def :
    resistantLargeKernel = fun b₀ d₀ b₁ d₁ x ↦
      (2 / (lambda0 b₀ d₀ + lambda1 b₁ d₁)) *
        ∫ s in Set.Ioi (0 : ℝ),
          (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * s)) *
            Real.exp (lambda1 b₁ d₁ * s) *
            Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)) := by rfl

@[simp, grind =]
theorem resistantLargeKernel_apply (b₀ d₀ b₁ d₁ x : ℝ) :
    resistantLargeKernel b₀ d₀ b₁ d₁ x =
      (2 / (lambda0 b₀ d₀ + lambda1 b₁ d₁)) *
        ∫ s in Set.Ioi (0 : ℝ),
          (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * s)) *
            Real.exp (lambda1 b₁ d₁ * s) *
            Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)) := by rfl

/-- Literal large-family resistant-mutation kernel from `\label{def:K}` with factor
`exp(-(λ₁ + λ₀) s) - 1`. -/
noncomputable def resistantLargeKernelLiteral (b₀ d₀ b₁ d₁ x : ℝ) : ℝ :=
  (2 / (lambda0 b₀ d₀ + lambda1 b₁ d₁)) *
    ∫ s in Set.Ioi (0 : ℝ),
      (Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * s) - 1) *
        Real.exp (lambda1 b₁ d₁ * s) *
        Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s))

theorem resistantLargeKernelLiteral_def :
    resistantLargeKernelLiteral = fun b₀ d₀ b₁ d₁ x ↦
      (2 / (lambda0 b₀ d₀ + lambda1 b₁ d₁)) *
        ∫ s in Set.Ioi (0 : ℝ),
          (Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * s) - 1) *
            Real.exp (lambda1 b₁ d₁ * s) *
            Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)) := by rfl

@[simp, grind =]
theorem resistantLargeKernelLiteral_apply (b₀ d₀ b₁ d₁ x : ℝ) :
    resistantLargeKernelLiteral b₀ d₀ b₁ d₁ x =
      (2 / (lambda0 b₀ d₀ + lambda1 b₁ d₁)) *
        ∫ s in Set.Ioi (0 : ℝ),
          (Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * s) - 1) *
            Real.exp (lambda1 b₁ d₁ * s) *
            Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)) := by rfl

/-- Positive derivative kernel
`K_pos'(x) = (2 λ₁ / (b₁ (λ₀ + λ₁))) ∫_0^∞ (1 - exp(-(λ₁ + λ₀) u)) exp(2 λ₁ u)`
`exp(-x (λ₁ / b₁) exp(λ₁ u)) du` matching `\label{eq:interSb}`. -/
noncomputable def resistantLargeKernelDeriv (b₀ d₀ b₁ d₁ x : ℝ) : ℝ :=
  (2 * lambda1 b₁ d₁ / (b₁ * (lambda0 b₀ d₀ + lambda1 b₁ d₁))) *
    ∫ u in Set.Ioi (0 : ℝ),
      (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * u)) *
        Real.exp (2 * lambda1 b₁ d₁ * u) *
        Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u))

theorem resistantLargeKernelDeriv_def :
    resistantLargeKernelDeriv = fun b₀ d₀ b₁ d₁ x ↦
      (2 * lambda1 b₁ d₁ / (b₁ * (lambda0 b₀ d₀ + lambda1 b₁ d₁))) *
        ∫ u in Set.Ioi (0 : ℝ),
          (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * u)) *
            Real.exp (2 * lambda1 b₁ d₁ * u) *
            Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u)) := by rfl

@[simp, grind =]
theorem resistantLargeKernelDeriv_apply (b₀ d₀ b₁ d₁ x : ℝ) :
    resistantLargeKernelDeriv b₀ d₀ b₁ d₁ x =
      (2 * lambda1 b₁ d₁ / (b₁ * (lambda0 b₀ d₀ + lambda1 b₁ d₁))) *
        ∫ u in Set.Ioi (0 : ℝ),
          (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * u)) *
            Real.exp (2 * lambda1 b₁ d₁ * u) *
            Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u)) := by rfl

/-- Large-family sensitive-mutation hitchhiking kernel
`L(x) = (1 / b₁) ∫_0^∞ (1 + 2 b₀ s) exp(-λ₀ s) exp(-x (λ₁ / b₁) exp(λ₁ s)) ds`
matching `\label{def:L}`. -/
noncomputable def sensitiveLargeKernel (b₀ d₀ b₁ d₁ x : ℝ) : ℝ :=
  (1 / b₁) *
    ∫ s in Set.Ioi (0 : ℝ),
      (1 + 2 * b₀ * s) *
        Real.exp (-lambda0 b₀ d₀ * s) *
        Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s))

theorem sensitiveLargeKernel_def :
    sensitiveLargeKernel = fun b₀ d₀ b₁ d₁ x ↦
      (1 / b₁) *
        ∫ s in Set.Ioi (0 : ℝ),
          (1 + 2 * b₀ * s) *
            Real.exp (-lambda0 b₀ d₀ * s) *
            Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)) := by rfl

@[simp, grind =]
theorem sensitiveLargeKernel_apply (b₀ d₀ b₁ d₁ x : ℝ) :
    sensitiveLargeKernel b₀ d₀ b₁ d₁ x =
      (1 / b₁) *
        ∫ s in Set.Ioi (0 : ℝ),
          (1 + 2 * b₀ * s) *
            Real.exp (-lambda0 b₀ d₀ * s) *
            Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)) := by rfl

/-- Combined large-family SFS kernel `J(x) = K(x) + L(x)`. -/
noncomputable def totalLargeKernel (b₀ d₀ b₁ d₁ x : ℝ) : ℝ :=
  resistantLargeKernel b₀ d₀ b₁ d₁ x + sensitiveLargeKernel b₀ d₀ b₁ d₁ x

theorem totalLargeKernel_def :
    totalLargeKernel = fun b₀ d₀ b₁ d₁ x ↦
      resistantLargeKernel b₀ d₀ b₁ d₁ x + sensitiveLargeKernel b₀ d₀ b₁ d₁ x := by rfl

@[simp, grind =]
theorem totalLargeKernel_apply (b₀ d₀ b₁ d₁ x : ℝ) :
    totalLargeKernel b₀ d₀ b₁ d₁ x =
      resistantLargeKernel b₀ d₀ b₁ d₁ x + sensitiveLargeKernel b₀ d₀ b₁ d₁ x := by rfl

/-- Extension of `resistantLargeKernel` to `ℝ≥0∞ = WithTop ℝ≥0`, mapping `∞ ↦ 0`. -/
noncomputable def resistantLargeKernelENN (b₀ d₀ b₁ d₁ : ℝ) : ℝ≥0∞ → ℝ :=
  ENNReal.recTopCoe (C := fun _ ↦ ℝ) (0 : ℝ)
    (fun x : ℝ≥0 ↦ resistantLargeKernel b₀ d₀ b₁ d₁ x)

theorem resistantLargeKernelENN_def :
    resistantLargeKernelENN = fun b₀ d₀ b₁ d₁ ↦
      ENNReal.recTopCoe (C := fun _ ↦ ℝ) (0 : ℝ)
        (fun x : ℝ≥0 ↦ resistantLargeKernel b₀ d₀ b₁ d₁ x) := by rfl

theorem resistantLargeKernelENN_apply (b₀ d₀ b₁ d₁ : ℝ) (x : ℝ≥0∞) :
    resistantLargeKernelENN b₀ d₀ b₁ d₁ x =
      ENNReal.recTopCoe (C := fun _ ↦ ℝ) (0 : ℝ)
        (fun r : ℝ≥0 ↦ resistantLargeKernel b₀ d₀ b₁ d₁ r) x := by rfl

@[simp, grind =]
theorem resistantLargeKernelENN_top (b₀ d₀ b₁ d₁ : ℝ) :
    resistantLargeKernelENN b₀ d₀ b₁ d₁ ∞ = 0 := by rfl

@[simp, grind =]
theorem resistantLargeKernelENN_coe (b₀ d₀ b₁ d₁ : ℝ) (x : ℝ≥0) :
    resistantLargeKernelENN b₀ d₀ b₁ d₁ x = resistantLargeKernel b₀ d₀ b₁ d₁ x := by rfl

theorem resistantLargeKernelENN_ofReal (b₀ d₀ b₁ d₁ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    resistantLargeKernelENN b₀ d₀ b₁ d₁ (ENNReal.ofReal x) =
      resistantLargeKernel b₀ d₀ b₁ d₁ x := by
  change resistantLargeKernel b₀ d₀ b₁ d₁ (x.toNNReal : ℝ) = resistantLargeKernel b₀ d₀ b₁ d₁ x
  rw [Real.coe_toNNReal x hx]

/-- Extension of `resistantLargeKernelLiteral` to `ℝ≥0∞ = WithTop ℝ≥0`, mapping `∞ ↦ 0`. -/
noncomputable def resistantLargeKernelLiteralENN (b₀ d₀ b₁ d₁ : ℝ) : ℝ≥0∞ → ℝ :=
  ENNReal.recTopCoe (C := fun _ ↦ ℝ) (0 : ℝ)
    (fun x : ℝ≥0 ↦ resistantLargeKernelLiteral b₀ d₀ b₁ d₁ x)

theorem resistantLargeKernelLiteralENN_def :
    resistantLargeKernelLiteralENN = fun b₀ d₀ b₁ d₁ ↦
      ENNReal.recTopCoe (C := fun _ ↦ ℝ) (0 : ℝ)
        (fun x : ℝ≥0 ↦ resistantLargeKernelLiteral b₀ d₀ b₁ d₁ x) := by rfl

theorem resistantLargeKernelLiteralENN_apply (b₀ d₀ b₁ d₁ : ℝ) (x : ℝ≥0∞) :
    resistantLargeKernelLiteralENN b₀ d₀ b₁ d₁ x =
      ENNReal.recTopCoe (C := fun _ ↦ ℝ) (0 : ℝ)
        (fun r : ℝ≥0 ↦ resistantLargeKernelLiteral b₀ d₀ b₁ d₁ r) x := by rfl

@[simp, grind =]
theorem resistantLargeKernelLiteralENN_top (b₀ d₀ b₁ d₁ : ℝ) :
    resistantLargeKernelLiteralENN b₀ d₀ b₁ d₁ ∞ = 0 := by rfl

@[simp, grind =]
theorem resistantLargeKernelLiteralENN_coe (b₀ d₀ b₁ d₁ : ℝ) (x : ℝ≥0) :
    resistantLargeKernelLiteralENN b₀ d₀ b₁ d₁ x =
      resistantLargeKernelLiteral b₀ d₀ b₁ d₁ x := by rfl

theorem resistantLargeKernelLiteralENN_ofReal (b₀ d₀ b₁ d₁ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    resistantLargeKernelLiteralENN b₀ d₀ b₁ d₁ (ENNReal.ofReal x) =
      resistantLargeKernelLiteral b₀ d₀ b₁ d₁ x := by
  change resistantLargeKernelLiteral b₀ d₀ b₁ d₁ (x.toNNReal : ℝ) =
    resistantLargeKernelLiteral b₀ d₀ b₁ d₁ x
  rw [Real.coe_toNNReal x hx]

/-- Extension of `sensitiveLargeKernel` to `ℝ≥0∞ = WithTop ℝ≥0`, mapping `∞ ↦ 0`. -/
noncomputable def sensitiveLargeKernelENN (b₀ d₀ b₁ d₁ : ℝ) : ℝ≥0∞ → ℝ :=
  ENNReal.recTopCoe (C := fun _ ↦ ℝ) (0 : ℝ)
    (fun x : ℝ≥0 ↦ sensitiveLargeKernel b₀ d₀ b₁ d₁ x)

theorem sensitiveLargeKernelENN_def :
    sensitiveLargeKernelENN = fun b₀ d₀ b₁ d₁ ↦
      ENNReal.recTopCoe (C := fun _ ↦ ℝ) (0 : ℝ)
        (fun x : ℝ≥0 ↦ sensitiveLargeKernel b₀ d₀ b₁ d₁ x) := by rfl

theorem sensitiveLargeKernelENN_apply (b₀ d₀ b₁ d₁ : ℝ) (x : ℝ≥0∞) :
    sensitiveLargeKernelENN b₀ d₀ b₁ d₁ x =
      ENNReal.recTopCoe (C := fun _ ↦ ℝ) (0 : ℝ)
        (fun r : ℝ≥0 ↦ sensitiveLargeKernel b₀ d₀ b₁ d₁ r) x := by rfl

@[simp, grind =]
theorem sensitiveLargeKernelENN_top (b₀ d₀ b₁ d₁ : ℝ) :
    sensitiveLargeKernelENN b₀ d₀ b₁ d₁ ∞ = 0 := by rfl

@[simp, grind =]
theorem sensitiveLargeKernelENN_coe (b₀ d₀ b₁ d₁ : ℝ) (x : ℝ≥0) :
    sensitiveLargeKernelENN b₀ d₀ b₁ d₁ x = sensitiveLargeKernel b₀ d₀ b₁ d₁ x := by rfl

theorem sensitiveLargeKernelENN_ofReal (b₀ d₀ b₁ d₁ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    sensitiveLargeKernelENN b₀ d₀ b₁ d₁ (ENNReal.ofReal x) =
      sensitiveLargeKernel b₀ d₀ b₁ d₁ x := by
  change sensitiveLargeKernel b₀ d₀ b₁ d₁ (x.toNNReal : ℝ) = sensitiveLargeKernel b₀ d₀ b₁ d₁ x
  rw [Real.coe_toNNReal x hx]

/-- Extension of `totalLargeKernel` to `ℝ≥0∞ = WithTop ℝ≥0`, mapping `∞ ↦ 0`. -/
noncomputable def totalLargeKernelENN (b₀ d₀ b₁ d₁ : ℝ) : ℝ≥0∞ → ℝ :=
  ENNReal.recTopCoe (C := fun _ ↦ ℝ) (0 : ℝ)
    (fun x : ℝ≥0 ↦ totalLargeKernel b₀ d₀ b₁ d₁ x)

theorem totalLargeKernelENN_def :
    totalLargeKernelENN = fun b₀ d₀ b₁ d₁ ↦
      ENNReal.recTopCoe (C := fun _ ↦ ℝ) (0 : ℝ)
        (fun x : ℝ≥0 ↦ totalLargeKernel b₀ d₀ b₁ d₁ x) := by rfl

theorem totalLargeKernelENN_apply (b₀ d₀ b₁ d₁ : ℝ) (x : ℝ≥0∞) :
    totalLargeKernelENN b₀ d₀ b₁ d₁ x =
      ENNReal.recTopCoe (C := fun _ ↦ ℝ) (0 : ℝ)
        (fun r : ℝ≥0 ↦ totalLargeKernel b₀ d₀ b₁ d₁ r) x := by rfl

@[simp, grind =]
theorem totalLargeKernelENN_top (b₀ d₀ b₁ d₁ : ℝ) :
    totalLargeKernelENN b₀ d₀ b₁ d₁ ∞ = 0 := by rfl

@[simp, grind =]
theorem totalLargeKernelENN_coe (b₀ d₀ b₁ d₁ : ℝ) (x : ℝ≥0) :
    totalLargeKernelENN b₀ d₀ b₁ d₁ x = totalLargeKernel b₀ d₀ b₁ d₁ x := by rfl

theorem totalLargeKernelENN_ofReal (b₀ d₀ b₁ d₁ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    totalLargeKernelENN b₀ d₀ b₁ d₁ (ENNReal.ofReal x) =
      totalLargeKernel b₀ d₀ b₁ d₁ x := by
  change totalLargeKernel b₀ d₀ b₁ d₁ (x.toNNReal : ℝ) = totalLargeKernel b₀ d₀ b₁ d₁ x
  rw [Real.coe_toNNReal x hx]

/-- Pointwise sum decomposition `totalLargeKernelENN = resistantLargeKernelENN +`
`sensitiveLargeKernelENN` on all of `ℝ≥0∞`. -/
theorem totalLargeKernelENN_eq_add (b₀ d₀ b₁ d₁ : ℝ) (x : ℝ≥0∞) :
    totalLargeKernelENN b₀ d₀ b₁ d₁ x =
      resistantLargeKernelENN b₀ d₀ b₁ d₁ x + sensitiveLargeKernelENN b₀ d₀ b₁ d₁ x := by
  induction x using ENNReal.recTopCoe with
  | top => simp
  | coe r => simp [totalLargeKernel_apply]

/-! ### Private super-exponential decay and positivity helpers -/

section Helpers

private lemma exp_neg_mul_exp_le {c lam k : ℝ} (hc : 0 < c) (hk : 0 < k) (s : ℝ) :
    Real.exp (-c * Real.exp (lam * s)) ≤
      Real.exp (k * Real.log (k / c) - k) * Real.exp (-(k * lam) * s) := by
  let M : ℝ := k / c
  have hM : 0 < M := div_pos hk hc
  have hadd : lam * s - Real.log M + 1 ≤ Real.exp (lam * s - Real.log M) :=
    Real.add_one_le_exp (lam * s - Real.log M)
  have hmul : M * (lam * s - Real.log M + 1) ≤ Real.exp (lam * s) := by
    calc
      M * (lam * s - Real.log M + 1)
        ≤ M * Real.exp (lam * s - Real.log M) := mul_le_mul_of_nonneg_left hadd hM.le
      _ = Real.exp (Real.log M) * Real.exp (lam * s - Real.log M) := by rw [Real.exp_log hM]
      _ = Real.exp (lam * s) := by
        rw [← Real.exp_add]
        congr 1
        ring
  have hcmul : k * (lam * s - Real.log M + 1) ≤ c * Real.exp (lam * s) := by
    calc
      k * (lam * s - Real.log M + 1) = c * (M * (lam * s - Real.log M + 1)) := by
        simp only [M]
        field_simp [hc.ne']
      _ ≤ c * Real.exp (lam * s) := mul_le_mul_of_nonneg_left hmul hc.le
  calc
    Real.exp (-c * Real.exp (lam * s))
      = Real.exp (-(c * Real.exp (lam * s))) := by ring_nf
    _ ≤ Real.exp (-(k * (lam * s - Real.log M + 1))) :=
        Real.exp_le_exp.mpr (neg_le_neg hcmul)
    _ = Real.exp ((k * Real.log M - k) + (-(k * lam) * s)) := by
        congr 1
        ring
    _ = Real.exp (k * Real.log (k / c) - k) * Real.exp (-(k * lam) * s) := by
        rw [Real.exp_add]

private lemma one_sub_exp_neg_bounds {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    0 < 1 - Real.exp (-a * s) ∧ 1 - Real.exp (-a * s) ≤ 1 := by
  have hlt1 : Real.exp (-a * s) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hpos : 0 < Real.exp (-a * s) := Real.exp_pos _
  exact ⟨by linarith, by linarith⟩

private lemma setIntegral_Ioi_pos {f : ℝ → ℝ} (hfi : IntegrableOn f (Set.Ioi 0))
    (hpos : ∀ s ∈ Set.Ioi (0 : ℝ), 0 < f s) :
    0 < ∫ s in Set.Ioi (0 : ℝ), f s := by
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hpos s hs).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hfi]
  have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support f ∩ Set.Ioi (0 : ℝ) :=
    fun s hs ↦ ⟨(hpos s hs).ne', hs⟩
  have hvol : 0 < volume (Set.Ioi (0 : ℝ)) := by simp
  exact lt_of_lt_of_le hvol (measure_mono hsub)

end Helpers

/-! ### Integrability on `(0, ∞)` -/

section Integrability

variable {b₀ d₀ b₁ d₁ : ℝ}

/-- Integrability on `(0, ∞)` of the positive large-family resistant integrand. -/
theorem integrableOn_resistantLargeIntegrand
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {x : ℝ} (hx : 0 < x) :
    IntegrableOn
      (fun s : ℝ ↦
        (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * s)) *
          Real.exp (lambda1 b₁ d₁ * s) *
          Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)))
      (Set.Ioi 0) := by
  have hlam0 : 0 < lambda0 b₀ d₀ := lambda0_pos hd₀
  have hlam1 : 0 < lambda1 b₁ d₁ := lambda1_pos hb₁
  have hb₁pos : 0 < b₁ := lt_of_le_of_lt hd₁ hb₁
  let c : ℝ := x * (lambda1 b₁ d₁ / b₁)
  have hc : 0 < c := mul_pos hx (div_pos hlam1 hb₁pos)
  let C : ℝ := Real.exp (2 * Real.log (2 / c) - 2)
  have hdom : IntegrableOn (fun s : ℝ ↦ C * Real.exp (-lambda1 b₁ d₁ * s)) (Set.Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hlam1).const_mul C
  refine hdom.mono' ?_ ?_
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hspos : 0 < s := hs
    have h1 := one_sub_exp_neg_bounds (add_pos hlam1 hlam0) hspos
    have h1nn : 0 ≤ 1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * s) := h1.1.le
    have hexp_pos : 0 < Real.exp (lambda1 b₁ d₁ * s) := Real.exp_pos _
    have hdec_pos : 0 < Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)) :=
      Real.exp_pos _
    have hnn : 0 ≤ (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * s)) *
        Real.exp (lambda1 b₁ d₁ * s) *
        Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hbound := exp_neg_mul_exp_le (lam := lambda1 b₁ d₁) hc two_pos s
    have hmul_le : Real.exp (lambda1 b₁ d₁ * s) *
        Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)) ≤
        C * Real.exp (-lambda1 b₁ d₁ * s) := by
      calc
        Real.exp (lambda1 b₁ d₁ * s) *
            Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s))
          = Real.exp (lambda1 b₁ d₁ * s) *
              Real.exp (-c * Real.exp (lambda1 b₁ d₁ * s)) := by
            simp only [c]
            ring_nf
        _ ≤ Real.exp (lambda1 b₁ d₁ * s) * (C * Real.exp (-(2 * lambda1 b₁ d₁) * s)) :=
            mul_le_mul_of_nonneg_left hbound hexp_pos.le
        _ = C * (Real.exp (lambda1 b₁ d₁ * s) * Real.exp (-(2 * lambda1 b₁ d₁) * s)) := by ring
        _ = C * Real.exp (-lambda1 b₁ d₁ * s) := by
            rw [← Real.exp_add]
            congr 2
            ring
    calc
      (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * s)) *
          Real.exp (lambda1 b₁ d₁ * s) *
          Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s))
        = (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * s)) *
            (Real.exp (lambda1 b₁ d₁ * s) *
              Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s))) := by ring
      _ ≤ 1 * (C * Real.exp (-lambda1 b₁ d₁ * s)) :=
          mul_le_mul h1.2 hmul_le (mul_nonneg hexp_pos.le hdec_pos.le) zero_le_one
      _ = C * Real.exp (-lambda1 b₁ d₁ * s) := one_mul _

/-- Integrability on `(0, ∞)` of the literal `\label{def:K}` integrand. -/
theorem integrableOn_resistantLargeLiteralIntegrand
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {x : ℝ} (hx : 0 < x) :
    IntegrableOn
      (fun s : ℝ ↦
        (Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * s) - 1) *
          Real.exp (lambda1 b₁ d₁ * s) *
          Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)))
      (Set.Ioi 0) := by
  have hpos := integrableOn_resistantLargeIntegrand hd₀ hd₁ hb₁ hx
  convert hpos.neg using 1
  ext s
  simp only [Pi.neg_apply]
  ring

/-- Integrability on `(0, ∞)` of the positive derivative integrand
matching `\label{eq:interSb}`. -/
theorem integrableOn_resistantLargeDerivIntegrand
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {x : ℝ} (hx : 0 < x) :
    IntegrableOn
      (fun u : ℝ ↦
        (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * u)) *
          Real.exp (2 * lambda1 b₁ d₁ * u) *
          Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u)))
      (Set.Ioi 0) := by
  have hlam0 : 0 < lambda0 b₀ d₀ := lambda0_pos hd₀
  have hlam1 : 0 < lambda1 b₁ d₁ := lambda1_pos hb₁
  have hb₁pos : 0 < b₁ := lt_of_le_of_lt hd₁ hb₁
  let c : ℝ := x * (lambda1 b₁ d₁ / b₁)
  have hc : 0 < c := mul_pos hx (div_pos hlam1 hb₁pos)
  let C : ℝ := Real.exp (3 * Real.log (3 / c) - 3)
  have hdom : IntegrableOn (fun u : ℝ ↦ C * Real.exp (-lambda1 b₁ d₁ * u)) (Set.Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hlam1).const_mul C
  refine hdom.mono' ?_ ?_
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hupos : 0 < u := hu
    have h1 := one_sub_exp_neg_bounds (add_pos hlam1 hlam0) hupos
    have h1nn : 0 ≤ 1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * u) := h1.1.le
    have hexp_pos : 0 < Real.exp (2 * lambda1 b₁ d₁ * u) := Real.exp_pos _
    have hdec_pos : 0 < Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u)) :=
      Real.exp_pos _
    have hnn : 0 ≤ (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * u)) *
        Real.exp (2 * lambda1 b₁ d₁ * u) *
        Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u)) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hbound := exp_neg_mul_exp_le (lam := lambda1 b₁ d₁) hc (by norm_num : (0 : ℝ) < 3) u
    have hmul_le : Real.exp (2 * lambda1 b₁ d₁ * u) *
        Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u)) ≤
        C * Real.exp (-lambda1 b₁ d₁ * u) := by
      calc
        Real.exp (2 * lambda1 b₁ d₁ * u) *
            Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u))
          = Real.exp (2 * lambda1 b₁ d₁ * u) *
              Real.exp (-c * Real.exp (lambda1 b₁ d₁ * u)) := by
            simp only [c]
            ring_nf
        _ ≤ Real.exp (2 * lambda1 b₁ d₁ * u) * (C * Real.exp (-(3 * lambda1 b₁ d₁) * u)) :=
            mul_le_mul_of_nonneg_left hbound hexp_pos.le
        _ = C * (Real.exp (2 * lambda1 b₁ d₁ * u) * Real.exp (-(3 * lambda1 b₁ d₁) * u)) := by
            ring
        _ = C * Real.exp (-lambda1 b₁ d₁ * u) := by
            rw [← Real.exp_add]
            congr 2
            ring
    calc
      (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * u)) *
          Real.exp (2 * lambda1 b₁ d₁ * u) *
          Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u))
        = (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * u)) *
            (Real.exp (2 * lambda1 b₁ d₁ * u) *
              Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u))) := by ring
      _ ≤ 1 * (C * Real.exp (-lambda1 b₁ d₁ * u)) :=
          mul_le_mul h1.2 hmul_le (mul_nonneg hexp_pos.le hdec_pos.le) zero_le_one
      _ = C * Real.exp (-lambda1 b₁ d₁ * u) := one_mul _

/-- Integrability on `(0, ∞)` of the large-family sensitive-mutation integrand
from `\label{def:L}`. -/
theorem integrableOn_sensitiveLargeIntegrand
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {x : ℝ} (hx : 0 < x) :
    IntegrableOn
      (fun s : ℝ ↦
        (1 + 2 * b₀ * s) *
          Real.exp (-lambda0 b₀ d₀ * s) *
          Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)))
      (Set.Ioi 0) := by
  have hlam0 : 0 < lambda0 b₀ d₀ := lambda0_pos hd₀
  have hlam1 : 0 < lambda1 b₁ d₁ := lambda1_pos hb₁
  have hb₁pos : 0 < b₁ := lt_of_le_of_lt hd₁ hb₁
  let C : ℝ := 1 + 4 * b₀ / lambda0 b₀ d₀
  have hC : 0 < C := by positivity
  have hdom : IntegrableOn (fun s : ℝ ↦ C * Real.exp (-(lambda0 b₀ d₀ / 2) * s)) (Set.Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (half_pos hlam0)).const_mul C
  refine hdom.mono' ?_ ?_
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 ≤ s := hs.le
    have hexp_le1 : Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have harg : 0 ≤ x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s) := by positivity
      linarith
    have hlin : 1 + 2 * b₀ * s ≤ C * (1 + (lambda0 b₀ d₀ / 2) * s) := by
      have hlam_ne : lambda0 b₀ d₀ ≠ 0 := hlam0.ne'
      have hcalc : C * (1 + (lambda0 b₀ d₀ / 2) * s) - (1 + 2 * b₀ * s) =
          4 * b₀ / lambda0 b₀ d₀ + (lambda0 b₀ d₀ / 2) * s := by
        simp only [C]
        field_simp
        ring
      have hdiff : 0 ≤ 4 * b₀ / lambda0 b₀ d₀ + (lambda0 b₀ d₀ / 2) * s := by positivity
      linarith
    have hexp_half : 1 + (lambda0 b₀ d₀ / 2) * s ≤ Real.exp ((lambda0 b₀ d₀ / 2) * s) := by
      linarith [Real.add_one_le_exp ((lambda0 b₀ d₀ / 2) * s)]
    have hnn : 0 ≤ (1 + 2 * b₀ * s) * Real.exp (-lambda0 b₀ d₀ * s) *
        Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc
      (1 + 2 * b₀ * s) * Real.exp (-lambda0 b₀ d₀ * s) *
          Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s))
        ≤ (1 + 2 * b₀ * s) * Real.exp (-lambda0 b₀ d₀ * s) * 1 :=
          mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
      _ = (1 + 2 * b₀ * s) * Real.exp (-lambda0 b₀ d₀ * s) := mul_one _
      _ ≤ (C * Real.exp ((lambda0 b₀ d₀ / 2) * s)) * Real.exp (-lambda0 b₀ d₀ * s) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact hlin.trans (mul_le_mul_of_nonneg_left hexp_half hC.le)
      _ = C * Real.exp (-(lambda0 b₀ d₀ / 2) * s) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring

end Integrability

/-! ### Positivity, sign erratum, strict monotonicity, and asymptotic decay -/

section PositivityAndMonotonicity

variable {b₀ d₀ b₁ d₁ : ℝ}

/-- Strict positivity `K(x) > 0` for `b₀ < d₀`, `0 ≤ d₁ < b₁`, and `0 < x`. -/
theorem resistantLargeKernel_pos
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {x : ℝ} (hx : 0 < x) :
    0 < resistantLargeKernel b₀ d₀ b₁ d₁ x := by
  have hlam0 : 0 < lambda0 b₀ d₀ := lambda0_pos hd₀
  have hlam1 : 0 < lambda1 b₁ d₁ := lambda1_pos hb₁
  have hfi := integrableOn_resistantLargeIntegrand hd₀ hd₁ hb₁ hx
  have hint_pos : 0 < ∫ s in Set.Ioi (0 : ℝ),
      (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * s)) *
        Real.exp (lambda1 b₁ d₁ * s) *
        Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)) := by
    refine setIntegral_Ioi_pos hfi fun s hs ↦ ?_
    have h1 := (one_sub_exp_neg_bounds (add_pos hlam1 hlam0) hs).1
    positivity
  rw [resistantLargeKernel_apply]
  exact mul_pos (div_pos two_pos (add_pos hlam0 hlam1)) hint_pos

/-- Strict positivity `K_pos'(x) > 0` for `b₀ < d₀`, `0 ≤ d₁ < b₁`, and `0 < x`. -/
theorem resistantLargeKernelDeriv_pos
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {x : ℝ} (hx : 0 < x) :
    0 < resistantLargeKernelDeriv b₀ d₀ b₁ d₁ x := by
  have hlam0 : 0 < lambda0 b₀ d₀ := lambda0_pos hd₀
  have hlam1 : 0 < lambda1 b₁ d₁ := lambda1_pos hb₁
  have hb₁pos : 0 < b₁ := lt_of_le_of_lt hd₁ hb₁
  have hfi := integrableOn_resistantLargeDerivIntegrand hd₀ hd₁ hb₁ hx
  have hint_pos : 0 < ∫ u in Set.Ioi (0 : ℝ),
      (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * u)) *
        Real.exp (2 * lambda1 b₁ d₁ * u) *
        Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u)) := by
    refine setIntegral_Ioi_pos hfi fun u hu ↦ ?_
    have h1 := (one_sub_exp_neg_bounds (add_pos hlam1 hlam0) hu).1
    positivity
  rw [resistantLargeKernelDeriv_apply]
  exact mul_pos (div_pos (mul_pos two_pos hlam1) (mul_pos hb₁pos (add_pos hlam0 hlam1))) hint_pos

/-- Strict positivity `L(x) > 0` for `0 < b₀ < d₀`, `0 ≤ d₁ < b₁`, and `0 < x`. -/
theorem sensitiveLargeKernel_pos
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {x : ℝ} (hx : 0 < x) :
    0 < sensitiveLargeKernel b₀ d₀ b₁ d₁ x := by
  have hb₁pos : 0 < b₁ := lt_of_le_of_lt hd₁ hb₁
  have hfi := integrableOn_sensitiveLargeIntegrand hb₀ hd₀ hd₁ hb₁ hx
  have hint_pos : 0 < ∫ s in Set.Ioi (0 : ℝ),
      (1 + 2 * b₀ * s) *
        Real.exp (-lambda0 b₀ d₀ * s) *
        Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)) := by
    refine setIntegral_Ioi_pos hfi fun s hs ↦ ?_
    have hlin : 0 < 1 + 2 * b₀ * s := by nlinarith [hs.out]
    positivity
  rw [sensitiveLargeKernel_apply]
  exact mul_pos (one_div_pos.mpr hb₁pos) hint_pos

/-- Strict positivity `J(x) > 0` for `0 < b₀ < d₀`, `0 ≤ d₁ < b₁`, and `0 < x`. -/
theorem totalLargeKernel_pos
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {x : ℝ} (hx : 0 < x) :
    0 < totalLargeKernel b₀ d₀ b₁ d₁ x := by
  rw [totalLargeKernel_apply]
  exact add_pos (resistantLargeKernel_pos hd₀ hd₁ hb₁ hx)
    (sensitiveLargeKernel_pos hb₀ hd₀ hd₁ hb₁ hx)

/-- Exact negation identity `K_lit(x) = -K(x)` between the literal `\label{def:K}` formula
and the positive kernel `K`. -/
theorem resistantLargeKernelLiteral_eq_neg (b₀ d₀ b₁ d₁ x : ℝ) :
    resistantLargeKernelLiteral b₀ d₀ b₁ d₁ x = -resistantLargeKernel b₀ d₀ b₁ d₁ x := by
  rw [resistantLargeKernelLiteral_apply, resistantLargeKernel_apply]
  have heq :
      (fun s : ℝ ↦
        (Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * s) - 1) *
          Real.exp (lambda1 b₁ d₁ * s) *
          Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s))) =
      (fun s : ℝ ↦
        -((1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * s)) *
          Real.exp (lambda1 b₁ d₁ * s) *
          Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)))) := by
    ext s
    ring
  rw [heq, integral_neg, mul_neg]

/-- Sign disproof for `\label{def:K}`: `K_lit(x) < 0` for `b₀ < d₀`, `0 ≤ d₁ < b₁`, `0 < x`. -/
theorem resistantLargeKernelLiteral_neg
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {x : ℝ} (hx : 0 < x) :
    resistantLargeKernelLiteral b₀ d₀ b₁ d₁ x < 0 := by
  rw [resistantLargeKernelLiteral_eq_neg]
  exact neg_neg_of_pos (resistantLargeKernel_pos hd₀ hd₁ hb₁ hx)

/-- Strict antitone monotonicity `K(x₂) < K(x₁)` for `0 < x₁ < x₂`. -/
theorem resistantLargeKernel_lt_of_lt
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {x₁ x₂ : ℝ} (hx₁ : 0 < x₁)
    (hx₁₂ : x₁ < x₂) :
    resistantLargeKernel b₀ d₀ b₁ d₁ x₂ < resistantLargeKernel b₀ d₀ b₁ d₁ x₁ := by
  have hlam0 : 0 < lambda0 b₀ d₀ := lambda0_pos hd₀
  have hlam1 : 0 < lambda1 b₁ d₁ := lambda1_pos hb₁
  have hb₁pos : 0 < b₁ := lt_of_le_of_lt hd₁ hb₁
  have hx₂ : 0 < x₂ := lt_trans hx₁ hx₁₂
  have hf₁ := integrableOn_resistantLargeIntegrand hd₀ hd₁ hb₁ hx₁
  have hf₂ := integrableOn_resistantLargeIntegrand hd₀ hd₁ hb₁ hx₂
  have hsub_pos : 0 < resistantLargeKernel b₀ d₀ b₁ d₁ x₁ -
      resistantLargeKernel b₀ d₀ b₁ d₁ x₂ := by
    rw [resistantLargeKernel_apply, resistantLargeKernel_apply, ← mul_sub, ← integral_sub hf₁ hf₂]
    refine mul_pos (div_pos two_pos (add_pos hlam0 hlam1)) (setIntegral_Ioi_pos (hf₁.sub hf₂) ?_)
    intro s hs
    have h1 := (one_sub_exp_neg_bounds (add_pos hlam1 hlam0) hs).1
    have hfront : 0 < (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * s)) *
        Real.exp (lambda1 b₁ d₁ * s) := mul_pos h1 (Real.exp_pos _)
    have hexp_lt :
        Real.exp (-x₂ * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)) <
          Real.exp (-x₁ * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)) := by
      refine Real.exp_lt_exp.mpr ?_
      have hpos_coeff : 0 < (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s) :=
        mul_pos (div_pos hlam1 hb₁pos) (Real.exp_pos _)
      nlinarith
    have hdiff_eq :
        (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * s)) *
            Real.exp (lambda1 b₁ d₁ * s) *
            Real.exp (-x₁ * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)) -
          (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * s)) *
            Real.exp (lambda1 b₁ d₁ * s) *
            Real.exp (-x₂ * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)) =
        ((1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * s)) *
            Real.exp (lambda1 b₁ d₁ * s)) *
          (Real.exp (-x₁ * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)) -
            Real.exp (-x₂ * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s))) := by ring
    rw [hdiff_eq]
    exact mul_pos hfront (sub_pos.mpr hexp_lt)
  linarith

/-- Strict antitone monotonicity of `K` on `(0, ∞)`. -/
theorem resistantLargeKernel_strictAntiOn
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) :
    StrictAntiOn (resistantLargeKernel b₀ d₀ b₁ d₁) (Set.Ioi 0) :=
  fun _ hx₁ _ _ hx₁₂ ↦ resistantLargeKernel_lt_of_lt hd₀ hd₁ hb₁ hx₁ hx₁₂

/-- Sign-disproof difference `K_lit(x₁) - K_lit(x₂) < 0` for `0 < x₁ < x₂`. -/
theorem resistantLargeKernelLiteral_sub_neg
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {x₁ x₂ : ℝ} (hx₁ : 0 < x₁)
    (hx₁₂ : x₁ < x₂) :
    resistantLargeKernelLiteral b₀ d₀ b₁ d₁ x₁ -
      resistantLargeKernelLiteral b₀ d₀ b₁ d₁ x₂ < 0 := by
  rw [resistantLargeKernelLiteral_eq_neg, resistantLargeKernelLiteral_eq_neg]
  linarith [resistantLargeKernel_lt_of_lt hd₀ hd₁ hb₁ hx₁ hx₁₂]

/-- Strict antitone monotonicity `L(x₂) < L(x₁)` for `0 < x₁ < x₂`. -/
theorem sensitiveLargeKernel_lt_of_lt
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {x₁ x₂ : ℝ} (hx₁ : 0 < x₁)
    (hx₁₂ : x₁ < x₂) :
    sensitiveLargeKernel b₀ d₀ b₁ d₁ x₂ < sensitiveLargeKernel b₀ d₀ b₁ d₁ x₁ := by
  have hlam1 : 0 < lambda1 b₁ d₁ := lambda1_pos hb₁
  have hb₁pos : 0 < b₁ := lt_of_le_of_lt hd₁ hb₁
  have hx₂ : 0 < x₂ := lt_trans hx₁ hx₁₂
  have hf₁ := integrableOn_sensitiveLargeIntegrand hb₀ hd₀ hd₁ hb₁ hx₁
  have hf₂ := integrableOn_sensitiveLargeIntegrand hb₀ hd₀ hd₁ hb₁ hx₂
  have hsub_pos : 0 < sensitiveLargeKernel b₀ d₀ b₁ d₁ x₁ -
      sensitiveLargeKernel b₀ d₀ b₁ d₁ x₂ := by
    rw [sensitiveLargeKernel_apply, sensitiveLargeKernel_apply, ← mul_sub, ← integral_sub hf₁ hf₂]
    refine mul_pos (one_div_pos.mpr hb₁pos) (setIntegral_Ioi_pos (hf₁.sub hf₂) ?_)
    intro s hs
    have hlin : 0 < 1 + 2 * b₀ * s := by nlinarith [hs.out]
    have hfront : 0 < (1 + 2 * b₀ * s) * Real.exp (-lambda0 b₀ d₀ * s) :=
      mul_pos hlin (Real.exp_pos _)
    have hexp_lt :
        Real.exp (-x₂ * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)) <
          Real.exp (-x₁ * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)) := by
      refine Real.exp_lt_exp.mpr ?_
      have hpos_coeff : 0 < (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s) :=
        mul_pos (div_pos hlam1 hb₁pos) (Real.exp_pos _)
      nlinarith
    have hdiff_eq :
        (1 + 2 * b₀ * s) * Real.exp (-lambda0 b₀ d₀ * s) *
            Real.exp (-x₁ * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)) -
          (1 + 2 * b₀ * s) * Real.exp (-lambda0 b₀ d₀ * s) *
            Real.exp (-x₂ * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)) =
        ((1 + 2 * b₀ * s) * Real.exp (-lambda0 b₀ d₀ * s)) *
          (Real.exp (-x₁ * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)) -
            Real.exp (-x₂ * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s))) := by ring
    rw [hdiff_eq]
    exact mul_pos hfront (sub_pos.mpr hexp_lt)
  linarith

/-- Strict antitone monotonicity of `L` on `(0, ∞)`. -/
theorem sensitiveLargeKernel_strictAntiOn
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) :
    StrictAntiOn (sensitiveLargeKernel b₀ d₀ b₁ d₁) (Set.Ioi 0) :=
  fun _ hx₁ _ _ hx₁₂ ↦ sensitiveLargeKernel_lt_of_lt hb₀ hd₀ hd₁ hb₁ hx₁ hx₁₂

/-- Strict antitone monotonicity `J(x₂) < J(x₁)` for `0 < x₁ < x₂`. -/
theorem totalLargeKernel_lt_of_lt
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {x₁ x₂ : ℝ} (hx₁ : 0 < x₁)
    (hx₁₂ : x₁ < x₂) :
    totalLargeKernel b₀ d₀ b₁ d₁ x₂ < totalLargeKernel b₀ d₀ b₁ d₁ x₁ := by
  rw [totalLargeKernel_apply, totalLargeKernel_apply]
  exact add_lt_add (resistantLargeKernel_lt_of_lt hd₀ hd₁ hb₁ hx₁ hx₁₂)
    (sensitiveLargeKernel_lt_of_lt hb₀ hd₀ hd₁ hb₁ hx₁ hx₁₂)

/-- Strict antitone monotonicity of `J` on `(0, ∞)`. -/
theorem totalLargeKernel_strictAntiOn
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) :
    StrictAntiOn (totalLargeKernel b₀ d₀ b₁ d₁) (Set.Ioi 0) :=
  fun _ hx₁ _ _ hx₁₂ ↦ totalLargeKernel_lt_of_lt hb₀ hd₀ hd₁ hb₁ hx₁ hx₁₂

/-- Nonnegativity of `resistantLargeKernelENN` on `(0, ∞]`. -/
theorem resistantLargeKernelENN_nonneg
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {x : ℝ≥0∞} (hx : 0 < x) :
    0 ≤ resistantLargeKernelENN b₀ d₀ b₁ d₁ x := by
  induction x using ENNReal.recTopCoe with
  | top => simp
  | coe r =>
    simp only [resistantLargeKernelENN_coe]
    have hr : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hx)
    exact (resistantLargeKernel_pos hd₀ hd₁ hb₁ hr).le

/-- Strict positivity of `resistantLargeKernelENN` on `(0, ∞)`. -/
theorem resistantLargeKernelENN_pos
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {x : ℝ≥0∞} (hx0 : 0 < x) (hxtop : x ≠ ∞) :
    0 < resistantLargeKernelENN b₀ d₀ b₁ d₁ x := by
  lift x to ℝ≥0 using hxtop
  simp only [resistantLargeKernelENN_coe]
  exact resistantLargeKernel_pos hd₀ hd₁ hb₁ (NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hx0))

/-- Nonnegativity of `sensitiveLargeKernelENN` on `(0, ∞]`. -/
theorem sensitiveLargeKernelENN_nonneg
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {x : ℝ≥0∞} (hx : 0 < x) :
    0 ≤ sensitiveLargeKernelENN b₀ d₀ b₁ d₁ x := by
  induction x using ENNReal.recTopCoe with
  | top => simp
  | coe r =>
    simp only [sensitiveLargeKernelENN_coe]
    have hr : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hx)
    exact (sensitiveLargeKernel_pos hb₀ hd₀ hd₁ hb₁ hr).le

/-- Strict positivity of `sensitiveLargeKernelENN` on `(0, ∞)`. -/
theorem sensitiveLargeKernelENN_pos
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {x : ℝ≥0∞} (hx0 : 0 < x)
    (hxtop : x ≠ ∞) :
    0 < sensitiveLargeKernelENN b₀ d₀ b₁ d₁ x := by
  lift x to ℝ≥0 using hxtop
  simp only [sensitiveLargeKernelENN_coe]
  exact sensitiveLargeKernel_pos hb₀ hd₀ hd₁ hb₁ (NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hx0))

/-- Nonnegativity of `totalLargeKernelENN` on `(0, ∞]`. -/
theorem totalLargeKernelENN_nonneg
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {x : ℝ≥0∞} (hx : 0 < x) :
    0 ≤ totalLargeKernelENN b₀ d₀ b₁ d₁ x := by
  rw [totalLargeKernelENN_eq_add]
  exact add_nonneg (resistantLargeKernelENN_nonneg hd₀ hd₁ hb₁ hx)
    (sensitiveLargeKernelENN_nonneg hb₀ hd₀ hd₁ hb₁ hx)

/-- Strict positivity of `totalLargeKernelENN` on `(0, ∞)`. -/
theorem totalLargeKernelENN_pos
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {x : ℝ≥0∞} (hx0 : 0 < x)
    (hxtop : x ≠ ∞) :
    0 < totalLargeKernelENN b₀ d₀ b₁ d₁ x := by
  rw [totalLargeKernelENN_eq_add]
  exact add_pos (resistantLargeKernelENN_pos hd₀ hd₁ hb₁ hx0 hxtop)
    (sensitiveLargeKernelENN_pos hb₀ hd₀ hd₁ hb₁ hx0 hxtop)

/-- Strict antitone monotonicity of `resistantLargeKernelENN` on `(0, ∞]`, including `x₂ = ∞`. -/
theorem resistantLargeKernelENN_lt_of_lt
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {x₁ x₂ : ℝ≥0∞} (hx₁ : 0 < x₁)
    (hx₁₂ : x₁ < x₂) :
    resistantLargeKernelENN b₀ d₀ b₁ d₁ x₂ < resistantLargeKernelENN b₀ d₀ b₁ d₁ x₁ := by
  lift x₁ to ℝ≥0 using hx₁₂.ne_top
  have hr₁ : (0 : ℝ) < (x₁ : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hx₁)
  induction x₂ using ENNReal.recTopCoe with
  | top =>
    simp only [resistantLargeKernelENN_top, resistantLargeKernelENN_coe]
    exact resistantLargeKernel_pos hd₀ hd₁ hb₁ hr₁
  | coe r₂ =>
    simp only [resistantLargeKernelENN_coe]
    have hr₁₂ : (x₁ : ℝ) < (r₂ : ℝ) := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hx₁₂)
    exact resistantLargeKernel_lt_of_lt hd₀ hd₁ hb₁ hr₁ hr₁₂

/-- Positivity of the interval increment `K(x₁) - K(x₂) > 0` on `(0, ∞]`. -/
theorem resistantLargeKernelENN_sub_pos
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {x₁ x₂ : ℝ≥0∞} (hx₁ : 0 < x₁)
    (hx₁₂ : x₁ < x₂) :
    0 < resistantLargeKernelENN b₀ d₀ b₁ d₁ x₁ - resistantLargeKernelENN b₀ d₀ b₁ d₁ x₂ :=
  sub_pos.mpr (resistantLargeKernelENN_lt_of_lt hd₀ hd₁ hb₁ hx₁ hx₁₂)

/-- Strict antitone monotonicity of `sensitiveLargeKernelENN` on `(0, ∞]`, including `x₂ = ∞`. -/
theorem sensitiveLargeKernelENN_lt_of_lt
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {x₁ x₂ : ℝ≥0∞} (hx₁ : 0 < x₁)
    (hx₁₂ : x₁ < x₂) :
    sensitiveLargeKernelENN b₀ d₀ b₁ d₁ x₂ < sensitiveLargeKernelENN b₀ d₀ b₁ d₁ x₁ := by
  lift x₁ to ℝ≥0 using hx₁₂.ne_top
  have hr₁ : (0 : ℝ) < (x₁ : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hx₁)
  induction x₂ using ENNReal.recTopCoe with
  | top =>
    simp only [sensitiveLargeKernelENN_top, sensitiveLargeKernelENN_coe]
    exact sensitiveLargeKernel_pos hb₀ hd₀ hd₁ hb₁ hr₁
  | coe r₂ =>
    simp only [sensitiveLargeKernelENN_coe]
    have hr₁₂ : (x₁ : ℝ) < (r₂ : ℝ) := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hx₁₂)
    exact sensitiveLargeKernel_lt_of_lt hb₀ hd₀ hd₁ hb₁ hr₁ hr₁₂

/-- Positivity of the interval increment `L(x₁) - L(x₂) > 0` on `(0, ∞]`. -/
theorem sensitiveLargeKernelENN_sub_pos
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {x₁ x₂ : ℝ≥0∞} (hx₁ : 0 < x₁)
    (hx₁₂ : x₁ < x₂) :
    0 < sensitiveLargeKernelENN b₀ d₀ b₁ d₁ x₁ - sensitiveLargeKernelENN b₀ d₀ b₁ d₁ x₂ :=
  sub_pos.mpr (sensitiveLargeKernelENN_lt_of_lt hb₀ hd₀ hd₁ hb₁ hx₁ hx₁₂)

/-- Strict antitone monotonicity of `totalLargeKernelENN` on `(0, ∞]`, including `x₂ = ∞`. -/
theorem totalLargeKernelENN_lt_of_lt
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {x₁ x₂ : ℝ≥0∞} (hx₁ : 0 < x₁)
    (hx₁₂ : x₁ < x₂) :
    totalLargeKernelENN b₀ d₀ b₁ d₁ x₂ < totalLargeKernelENN b₀ d₀ b₁ d₁ x₁ := by
  rw [totalLargeKernelENN_eq_add, totalLargeKernelENN_eq_add]
  exact add_lt_add (resistantLargeKernelENN_lt_of_lt hd₀ hd₁ hb₁ hx₁ hx₁₂)
    (sensitiveLargeKernelENN_lt_of_lt hb₀ hd₀ hd₁ hb₁ hx₁ hx₁₂)

/-- Positivity of the interval increment `J(x₁) - J(x₂) > 0` on `(0, ∞]`. -/
theorem totalLargeKernelENN_sub_pos
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {x₁ x₂ : ℝ≥0∞} (hx₁ : 0 < x₁)
    (hx₁₂ : x₁ < x₂) :
    0 < totalLargeKernelENN b₀ d₀ b₁ d₁ x₁ - totalLargeKernelENN b₀ d₀ b₁ d₁ x₂ :=
  sub_pos.mpr (totalLargeKernelENN_lt_of_lt hb₀ hd₀ hd₁ hb₁ hx₁ hx₁₂)

/-- Exact negation identity `K_lit = -K` on all of `ℝ≥0∞`. -/
theorem resistantLargeKernelLiteralENN_eq_neg (b₀ d₀ b₁ d₁ : ℝ) (x : ℝ≥0∞) :
    resistantLargeKernelLiteralENN b₀ d₀ b₁ d₁ x = -resistantLargeKernelENN b₀ d₀ b₁ d₁ x := by
  induction x using ENNReal.recTopCoe with
  | top => simp
  | coe r =>
    simp only [resistantLargeKernelLiteralENN_coe, resistantLargeKernelENN_coe]
    exact resistantLargeKernelLiteral_eq_neg b₀ d₀ b₁ d₁ r

/-- Sign-disproof difference `K_lit(x₁) - K_lit(x₂) < 0` on `(0, ∞]`, including `x₂ = ∞`. -/
theorem resistantLargeKernelLiteralENN_sub_neg
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {x₁ x₂ : ℝ≥0∞} (hx₁ : 0 < x₁)
    (hx₁₂ : x₁ < x₂) :
    resistantLargeKernelLiteralENN b₀ d₀ b₁ d₁ x₁ -
      resistantLargeKernelLiteralENN b₀ d₀ b₁ d₁ x₂ < 0 := by
  rw [resistantLargeKernelLiteralENN_eq_neg, resistantLargeKernelLiteralENN_eq_neg]
  linarith [resistantLargeKernelENN_lt_of_lt hd₀ hd₁ hb₁ hx₁ hx₁₂]

/-- Convergence `K(x) → 0` as `x → ∞`, matching the `∞ ↦ 0` extension. -/
theorem tendsto_resistantLargeKernel_atTop
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) :
    Tendsto (resistantLargeKernel b₀ d₀ b₁ d₁) atTop (nhds 0) := by
  have hlam0 : 0 < lambda0 b₀ d₀ := lambda0_pos hd₀
  have hlam1 : 0 < lambda1 b₁ d₁ := lambda1_pos hb₁
  have hb₁pos : 0 < b₁ := lt_of_le_of_lt hd₁ hb₁
  let F : ℝ → ℝ → ℝ := fun x s ↦
    (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * s)) *
      Real.exp (lambda1 b₁ d₁ * s) *
      Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s))
  have hdom := integrableOn_resistantLargeIntegrand hd₀ hd₁ hb₁ zero_lt_one
  have hint_tendsto :
      Tendsto (fun x : ℝ ↦ ∫ s in Set.Ioi (0 : ℝ), F x s) atTop
        (nhds (∫ _ in Set.Ioi (0 : ℝ), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := F) (bound := F 1) ?_ ?_ hdom ?_
    · exact Filter.Eventually.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have h1 := (one_sub_exp_neg_bounds (add_pos hlam1 hlam0) hs).1
      have hexp_le :
          Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)) ≤
            Real.exp (-1 * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)) := by
        refine Real.exp_le_exp.mpr ?_
        have hpos_coeff : 0 < (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s) :=
          mul_pos (div_pos hlam1 hb₁pos) (Real.exp_pos _)
        nlinarith
      have hnn : 0 ≤ F x s := by
        dsimp only [F]
        positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      dsimp only [F]
      exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      have hpos_coeff : 0 < (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s) :=
        mul_pos (div_pos hlam1 hb₁pos) (Real.exp_pos _)
      have harg : Tendsto (fun x : ℝ ↦ -x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s))
          atTop atBot := by
        have h1 : Tendsto (fun x : ℝ ↦ -((lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)) * x)
            atTop atBot :=
          (tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr hpos_coeff))
        refine h1.congr fun x ↦ by ring
      have hexp0 : Tendsto
          (fun x : ℝ ↦ Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)))
          atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp harg
      simpa [F] using
        (tendsto_const_nhds (x := (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * s)) *
          Real.exp (lambda1 b₁ d₁ * s))).mul hexp0
  rw [integral_zero] at hint_tendsto
  have hmul := hint_tendsto.const_mul (2 / (lambda0 b₀ d₀ + lambda1 b₁ d₁))
  rw [mul_zero] at hmul
  exact hmul.congr fun x ↦ (resistantLargeKernel_apply b₀ d₀ b₁ d₁ x).symm

/-- Convergence `L(x) → 0` as `x → ∞`, matching the `∞ ↦ 0` extension. -/
theorem tendsto_sensitiveLargeKernel_atTop
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) :
    Tendsto (sensitiveLargeKernel b₀ d₀ b₁ d₁) atTop (nhds 0) := by
  have hlam1 : 0 < lambda1 b₁ d₁ := lambda1_pos hb₁
  have hb₁pos : 0 < b₁ := lt_of_le_of_lt hd₁ hb₁
  let F : ℝ → ℝ → ℝ := fun x s ↦
    (1 + 2 * b₀ * s) * Real.exp (-lambda0 b₀ d₀ * s) *
      Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s))
  have hdom := integrableOn_sensitiveLargeIntegrand hb₀ hd₀ hd₁ hb₁ zero_lt_one
  have hint_tendsto :
      Tendsto (fun x : ℝ ↦ ∫ s in Set.Ioi (0 : ℝ), F x s) atTop
        (nhds (∫ _ in Set.Ioi (0 : ℝ), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := F) (bound := F 1) ?_ ?_ hdom ?_
    · exact Filter.Eventually.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hlin : 0 < 1 + 2 * b₀ * s := by nlinarith [hs.out]
      have hexp_le :
          Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)) ≤
            Real.exp (-1 * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)) := by
        refine Real.exp_le_exp.mpr ?_
        have hpos_coeff : 0 < (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s) :=
          mul_pos (div_pos hlam1 hb₁pos) (Real.exp_pos _)
        nlinarith
      have hnn : 0 ≤ F x s := by
        dsimp only [F]
        positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      dsimp only [F]
      exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      have hpos_coeff : 0 < (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s) :=
        mul_pos (div_pos hlam1 hb₁pos) (Real.exp_pos _)
      have harg : Tendsto (fun x : ℝ ↦ -x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s))
          atTop atBot := by
        have h1 : Tendsto (fun x : ℝ ↦ -((lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)) * x)
            atTop atBot :=
          (tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr hpos_coeff))
        refine h1.congr fun x ↦ by ring
      have hexp0 : Tendsto
          (fun x : ℝ ↦ Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * s)))
          atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp harg
      simpa [F] using
        (tendsto_const_nhds (x := (1 + 2 * b₀ * s) * Real.exp (-lambda0 b₀ d₀ * s))).mul hexp0
  rw [integral_zero] at hint_tendsto
  have hmul := hint_tendsto.const_mul (1 / b₁)
  rw [mul_zero] at hmul
  exact hmul.congr fun x ↦ (sensitiveLargeKernel_apply b₀ d₀ b₁ d₁ x).symm

/-- Convergence `J(x) → 0` as `x → ∞`, matching the `∞ ↦ 0` extension. -/
theorem tendsto_totalLargeKernel_atTop
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) :
    Tendsto (totalLargeKernel b₀ d₀ b₁ d₁) atTop (nhds 0) := by
  have hsum := (tendsto_resistantLargeKernel_atTop hd₀ hd₁ hb₁).add
    (tendsto_sensitiveLargeKernel_atTop hb₀ hd₀ hd₁ hb₁)
  rw [add_zero] at hsum
  exact hsum.congr fun x ↦ (totalLargeKernel_apply b₀ d₀ b₁ d₁ x).symm

end PositivityAndMonotonicity

/-! ### Parametric differentiation of the resistant large-family kernel -/

section Differentiation

variable {b₀ d₀ b₁ d₁ : ℝ}

/-- Exact derivative of the positive kernel `K` on `(0, ∞)`:
`HasDerivAt (resistantLargeKernel b₀ d₀ b₁ d₁) (-resistantLargeKernelDeriv b₀ d₀ b₁ d₁ x) x`. -/
theorem hasDerivAt_resistantLargeKernel
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (resistantLargeKernel b₀ d₀ b₁ d₁)
      (-resistantLargeKernelDeriv b₀ d₀ b₁ d₁ x) x := by
  have hlam0 : 0 < lambda0 b₀ d₀ := lambda0_pos hd₀
  have hlam1 : 0 < lambda1 b₁ d₁ := lambda1_pos hb₁
  have hb₁pos : 0 < b₁ := lt_of_le_of_lt hd₁ hb₁
  let F : ℝ → ℝ → ℝ := fun y u ↦
    (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * u)) *
      Real.exp (lambda1 b₁ d₁ * u) *
      Real.exp (-y * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u))
  let F' : ℝ → ℝ → ℝ := fun y u ↦
    -(lambda1 b₁ d₁ / b₁) *
      ((1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * u)) *
        Real.exp (2 * lambda1 b₁ d₁ * u) *
        Real.exp (-y * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u)))
  let c₀ : ℝ := (x / 2) * (lambda1 b₁ d₁ / b₁)
  have hc₀ : 0 < c₀ := mul_pos (half_pos hx) (div_pos hlam1 hb₁pos)
  let C : ℝ := Real.exp (3 * Real.log (3 / c₀) - 3)
  let bound : ℝ → ℝ := fun u ↦ (lambda1 b₁ d₁ / b₁) * C * Real.exp (-lambda1 b₁ d₁ * u)
  have hF_int : Integrable (F x) (volume.restrict (Set.Ioi 0)) :=
    integrableOn_resistantLargeIntegrand hd₀ hd₁ hb₁ hx
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi 0)) :=
    (exp_neg_integrableOn_Ioi 0 hlam1).const_mul ((lambda1 b₁ d₁ / b₁) * C)
  have hs : Set.Ioi (x / 2) ∈ 𝓝 x := Ioi_mem_nhds (half_lt_self hx)
  have h_diff_int :
      Integrable (F' x) (volume.restrict (Set.Ioi 0)) ∧
        HasDerivAt (fun y ↦ ∫ u in Set.Ioi (0 : ℝ), F y u)
          (∫ u in Set.Ioi (0 : ℝ), F' x u) x := by
    refine hasDerivAt_integral_of_dominated_loc_of_deriv_le hs ?_ hF_int ?_ ?_ hbound_int ?_
    · exact Filter.Eventually.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop)
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu y hy
      have h1 := one_sub_exp_neg_bounds (add_pos hlam1 hlam0) hu
      have h2lam_pos : 0 < Real.exp (2 * lambda1 b₁ d₁ * u) := Real.exp_pos _
      have hexp_le :
          Real.exp (-y * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u)) ≤
            Real.exp (-(x / 2) * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u)) := by
        refine Real.exp_le_exp.mpr ?_
        have hy_gt : x / 2 < y := hy
        have hpos_coeff : 0 < (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u) :=
          mul_pos (div_pos hlam1 hb₁pos) (Real.exp_pos _)
        nlinarith
      have hsuper := exp_neg_mul_exp_le (lam := lambda1 b₁ d₁) hc₀ (by norm_num : (0 : ℝ) < 3) u
      have hnorm : ‖F' y u‖ =
          (lambda1 b₁ d₁ / b₁) *
            ((1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * u)) *
              Real.exp (2 * lambda1 b₁ d₁ * u) *
              Real.exp (-y * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u))) := by
        have hfac_nn : 0 ≤ (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * u)) *
            Real.exp (2 * lambda1 b₁ d₁ * u) *
            Real.exp (-y * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u)) := by
          have := h1.1.le
          positivity
        have hcoeff_nn : 0 ≤ lambda1 b₁ d₁ / b₁ := (div_pos hlam1 hb₁pos).le
        rw [Real.norm_eq_abs]
        dsimp only [F']
        rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg hcoeff_nn hfac_nn)]
      rw [hnorm]
      have hle1 :
          (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * u)) *
            Real.exp (2 * lambda1 b₁ d₁ * u) *
            Real.exp (-y * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u)) ≤
            C * Real.exp (-lambda1 b₁ d₁ * u) := by
        calc
          (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * u)) *
              Real.exp (2 * lambda1 b₁ d₁ * u) *
              Real.exp (-y * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u))
            ≤ 1 * (Real.exp (2 * lambda1 b₁ d₁ * u) *
                Real.exp (-(x / 2) * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u))) := by
              rw [mul_assoc]
              refine mul_le_mul h1.2 (mul_le_mul_of_nonneg_left hexp_le h2lam_pos.le)
                (mul_nonneg h2lam_pos.le (Real.exp_pos _).le) zero_le_one
          _ = Real.exp (2 * lambda1 b₁ d₁ * u) *
                Real.exp (-c₀ * Real.exp (lambda1 b₁ d₁ * u)) := by
              simp only [c₀, one_mul]
              ring_nf
          _ ≤ Real.exp (2 * lambda1 b₁ d₁ * u) * (C * Real.exp (-(3 * lambda1 b₁ d₁) * u)) :=
              mul_le_mul_of_nonneg_left hsuper h2lam_pos.le
          _ = C * Real.exp (-lambda1 b₁ d₁ * u) := by
              rw [mul_left_comm, ← Real.exp_add]
              congr 2
              ring
      calc
        (lambda1 b₁ d₁ / b₁) *
            ((1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * u)) *
              Real.exp (2 * lambda1 b₁ d₁ * u) *
              Real.exp (-y * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u)))
          ≤ (lambda1 b₁ d₁ / b₁) * (C * Real.exp (-lambda1 b₁ d₁ * u)) :=
            mul_le_mul_of_nonneg_left hle1 (div_pos hlam1 hb₁pos).le
        _ = bound u := by
            dsimp only [bound]
            ring
    · refine Filter.Eventually.of_forall fun u y _ ↦ ?_
      have harg : HasDerivAt
          (fun z : ℝ ↦ -z * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u))
          (-((lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u))) y := by
        have hid : HasDerivAt (fun z : ℝ ↦ z) 1 y := hasDerivAt_id y
        simpa [mul_assoc] using
          (hid.neg.mul_const ((lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u)))
      have hexp : HasDerivAt
          (fun z : ℝ ↦ Real.exp (-z * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u)))
          (Real.exp (-y * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u)) *
            (-((lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u)))) y :=
        harg.exp
      have hfull := hexp.const_mul
        ((1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * u)) * Real.exp (lambda1 b₁ d₁ * u))
      convert hfull using 1
      dsimp only [F']
      rw [show 2 * lambda1 b₁ d₁ * u = lambda1 b₁ d₁ * u + lambda1 b₁ d₁ * u by ring,
        Real.exp_add]
      ring
  have hderiv_scaled := h_diff_int.2.const_mul (2 / (lambda0 b₀ d₀ + lambda1 b₁ d₁))
  have heq_fn :
      (fun y : ℝ ↦ (2 / (lambda0 b₀ d₀ + lambda1 b₁ d₁)) * ∫ u in Set.Ioi (0 : ℝ), F y u) =
        resistantLargeKernel b₀ d₀ b₁ d₁ := by
    ext y
    exact (resistantLargeKernel_apply b₀ d₀ b₁ d₁ y).symm
  have heq_val :
      (2 / (lambda0 b₀ d₀ + lambda1 b₁ d₁)) * ∫ u in Set.Ioi (0 : ℝ), F' x u =
        -resistantLargeKernelDeriv b₀ d₀ b₁ d₁ x := by
    have hF'_eq :
        ∫ u in Set.Ioi (0 : ℝ), F' x u =
          -(lambda1 b₁ d₁ / b₁) *
            ∫ u in Set.Ioi (0 : ℝ),
              (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * u)) *
                Real.exp (2 * lambda1 b₁ d₁ * u) *
                Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u)) := by
      simpa only [F'] using integral_const_mul (-(lambda1 b₁ d₁ / b₁))
        (fun u ↦
          (1 - Real.exp (-(lambda1 b₁ d₁ + lambda0 b₀ d₀) * u)) *
            Real.exp (2 * lambda1 b₁ d₁ * u) *
            Real.exp (-x * (lambda1 b₁ d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * u)))
    rw [hF'_eq, resistantLargeKernelDeriv_apply]
    field_simp [hb₁pos.ne', (add_pos hlam0 hlam1).ne']
  rw [heq_fn, heq_val] at hderiv_scaled
  exact hderiv_scaled

/-- Exact derivative of the literal `\label{def:K}` kernel on `(0, ∞)`:
`HasDerivAt (resistantLargeKernelLiteral b₀ d₀ b₁ d₁)`
`(resistantLargeKernelDeriv b₀ d₀ b₁ d₁ x) x`. -/
theorem hasDerivAt_resistantLargeKernelLiteral
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (resistantLargeKernelLiteral b₀ d₀ b₁ d₁)
      (resistantLargeKernelDeriv b₀ d₀ b₁ d₁ x) x := by
  have heq : resistantLargeKernelLiteral b₀ d₀ b₁ d₁ =
      -resistantLargeKernel b₀ d₀ b₁ d₁ := by
    ext y
    exact resistantLargeKernelLiteral_eq_neg b₀ d₀ b₁ d₁ y
  rw [heq]
  simpa only [neg_neg] using (hasDerivAt_resistantLargeKernel hd₀ hd₁ hb₁ hx).neg

end Differentiation

end Papers.arxiv_2303_04069
