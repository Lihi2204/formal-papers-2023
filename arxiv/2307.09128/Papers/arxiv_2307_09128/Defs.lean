module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indrajyoti Gaine, Swadesh Pal, Poulami
   Chatterjee, Malay Banerjee, "Structural sensitivity of chaotic dynamics in Hastings-Powell's
   model", arXiv:2307.09128, https://arxiv.org/abs/2307.09128. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2307.09128/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Basic

/-!
# Core Definitions for the Hastings-Powell Three-Species Food-Chain Model

This module contains the canonical definitions for `arXiv:2307.09128` Section 2 (`\label{MathM}`)
and Section 3 (`\label{EqPtSt}`): the ODE vector field `hpField`, parametric vector field
`hpFieldParam`, population octants, boundary equilibria `E₀` and `E₁`, Jacobian matrices
`hpJacobianWith` and `hpJacobian`, per-capita functional response `perCapita`, functional response
hypothesis structures `FunctionalResponseHyp` and `PerCapitaHyp`, and the Holling type II and
Ivlev functional responses.

## Main declarations

- `Papers.«arxiv-2307.09128».hpField`, `hpFieldParam`, `feasibleOctant`, `interiorOctant`
- `Papers.«arxiv-2307.09128».E₀`, `E₁`, `hpJacobianWith`, `hpJacobian`
- `Papers.«arxiv-2307.09128».perCapita`, `FunctionalResponseHyp`, `PerCapitaHyp`
- `Papers.«arxiv-2307.09128».hollingII`, `ivlev`

## Source correspondence

- `Arxiv_submission.tex` (`\label{MathM}`, lines 92-102,
  128-133, 204-208): `hpField`, `hpFieldParam`, `FunctionalResponseHyp`, `PerCapitaHyp`,
  `hollingII`, `ivlev`.

## Formalization notes

None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2307_09128

/-! ### 1. Vector Field, Feasible Octants, and Equilibria -/

/-- The three-species Hastings-Powell food-chain ODE vector field
`\dot x = x - x^2 - f_1(x) y`, `\dot y = f_1(x) y - d_1 y - f_2(y) z`,
`\dot z = f_2(y) z - d_2 z`. -/
def hpField (f₁ f₂ : ℝ → ℝ) (d₁ d₂ : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p 0 - p 0 ^ 2 - f₁ (p 0) * p 1,
    f₁ (p 0) * p 1 - d₁ * p 1 - f₂ (p 1) * p 2,
    f₂ (p 1) * p 2 - d₂ * p 2]

/-- Definitional unfolding of `hpField`. -/
lemma hpField_def (f₁ f₂ : ℝ → ℝ) (d₁ d₂ : ℝ) (p : Fin 3 → ℝ) :
    hpField f₁ f₂ d₁ d₂ p =
      ![p 0 - p 0 ^ 2 - f₁ (p 0) * p 1,
        f₁ (p 0) * p 1 - d₁ * p 1 - f₂ (p 1) * p 2,
        f₂ (p 1) * p 2 - d₂ * p 2] := by rfl

@[simp]
lemma hpField_apply_zero (f₁ f₂ : ℝ → ℝ) (d₁ d₂ : ℝ) (p : Fin 3 → ℝ) :
    hpField f₁ f₂ d₁ d₂ p 0 = p 0 - p 0 ^ 2 - f₁ (p 0) * p 1 := by rfl

@[simp]
lemma hpField_apply_one (f₁ f₂ : ℝ → ℝ) (d₁ d₂ : ℝ) (p : Fin 3 → ℝ) :
    hpField f₁ f₂ d₁ d₂ p 1 = f₁ (p 0) * p 1 - d₁ * p 1 - f₂ (p 1) * p 2 := by rfl

@[simp]
lemma hpField_apply_two (f₁ f₂ : ℝ → ℝ) (d₁ d₂ : ℝ) (p : Fin 3 → ℝ) :
    hpField f₁ f₂ d₁ d₂ p 2 = f₂ (p 1) * p 2 - d₂ * p 2 := by rfl

/-- Componentwise characterization of `hpField f₁ f₂ d₁ d₂ p = 0`. -/
lemma hpField_eq_zero_iff (f₁ f₂ : ℝ → ℝ) (d₁ d₂ : ℝ) (p : Fin 3 → ℝ) :
    hpField f₁ f₂ d₁ d₂ p = 0 ↔
      p 0 - p 0 ^ 2 - f₁ (p 0) * p 1 = 0 ∧
      f₁ (p 0) * p 1 - d₁ * p 1 - f₂ (p 1) * p 2 = 0 ∧
      f₂ (p 1) * p 2 - d₂ * p 2 = 0 := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1, by simpa using congrFun h 2⟩
  · rintro ⟨h0, h1, h2⟩; ext i; fin_cases i <;> simp [h0, h1, h2]

/-- Parameter-dependent vector field `F((x, y, z); d₂)` for temporal bifurcations in Section 4. -/
def hpFieldParam (f₁ f₂ : ℝ → ℝ) (d₁ : ℝ) (q : ℝ × (Fin 3 → ℝ)) : Fin 3 → ℝ :=
  hpField f₁ f₂ d₁ q.1 q.2

/-- Definitional unfolding of `hpFieldParam`. -/
lemma hpFieldParam_def (f₁ f₂ : ℝ → ℝ) (d₁ : ℝ) (q : ℝ × (Fin 3 → ℝ)) :
    hpFieldParam f₁ f₂ d₁ q = hpField f₁ f₂ d₁ q.1 q.2 := by rfl

@[simp]
lemma hpFieldParam_apply (f₁ f₂ : ℝ → ℝ) (d₁ d₂ : ℝ) (p : Fin 3 → ℝ) :
    hpFieldParam f₁ f₂ d₁ (d₂, p) = hpField f₁ f₂ d₁ d₂ p := by rfl

/-- Non-negative feasible population octant `[0, \infty)^3`. -/
def feasibleOctant : Set (Fin 3 → ℝ) := {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2}

@[simp, grind =]
lemma mem_feasibleOctant_iff (p : Fin 3 → ℝ) :
    p ∈ feasibleOctant ↔ 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 := by rfl

/-- Strictly positive interior population octant `(0, \infty)^3`. -/
def interiorOctant : Set (Fin 3 → ℝ) := {p | 0 < p 0 ∧ 0 < p 1 ∧ 0 < p 2}

@[simp, grind =]
lemma mem_interiorOctant_iff (p : Fin 3 → ℝ) :
    p ∈ interiorOctant ↔ 0 < p 0 ∧ 0 < p 1 ∧ 0 < p 2 := by rfl

lemma interiorOctant_subset_feasibleOctant : interiorOctant ⊆ feasibleOctant :=
  fun _ ⟨h0, h1, h2⟩ ↦ ⟨h0.le, h1.le, h2.le⟩

/-- Trivial equilibrium `E₀ = (0, 0, 0)`. -/
def E₀ : Fin 3 → ℝ := ![0, 0, 0]

/-- Axial prey-only equilibrium `E₁ = (1, 0, 0)`. -/
def E₁ : Fin 3 → ℝ := ![1, 0, 0]

@[simp] lemma E₀_zero : E₀ 0 = 0 := by rfl
@[simp] lemma E₀_one : E₀ 1 = 0 := by rfl
@[simp] lemma E₀_two : E₀ 2 = 0 := by rfl
@[simp] lemma E₁_zero : E₁ 0 = 1 := by rfl
@[simp] lemma E₁_one : E₁ 1 = 0 := by rfl
@[simp] lemma E₁_two : E₁ 2 = 0 := by rfl

lemma E₀_mem_feasibleOctant : E₀ ∈ feasibleOctant := by simp [E₀]
lemma E₁_mem_feasibleOctant : E₁ ∈ feasibleOctant := by simp [E₁]

/-! ### 2. Jacobian Matrices -/

/-- Jacobian matrix of `hpField` at `p` parameterized by explicit derivative values
`f₁' = f₁'(p 0)` and `f₂' = f₂'(p 1)`. -/
def hpJacobianWith (f₁ f₂ : ℝ → ℝ) (f₁' f₂' d₁ d₂ : ℝ) (p : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![1 - 2 * p 0 - p 1 * f₁', -f₁ (p 0), 0],
      ![p 1 * f₁', f₁ (p 0) - d₁ - p 2 * f₂', -f₂ (p 1)],
      ![0, p 2 * f₂', f₂ (p 1) - d₂]]

/-- Definitional unfolding of `hpJacobianWith`. -/
lemma hpJacobianWith_def (f₁ f₂ : ℝ → ℝ) (f₁' f₂' d₁ d₂ : ℝ) (p : Fin 3 → ℝ) :
    hpJacobianWith f₁ f₂ f₁' f₂' d₁ d₂ p =
      Matrix.of
        ![![1 - 2 * p 0 - p 1 * f₁', -f₁ (p 0), 0],
          ![p 1 * f₁', f₁ (p 0) - d₁ - p 2 * f₂', -f₂ (p 1)],
          ![0, p 2 * f₂', f₂ (p 1) - d₂]] := by rfl

@[simp]
lemma hpJacobianWith_apply (f₁ f₂ : ℝ → ℝ) (f₁' f₂' d₁ d₂ : ℝ) (p : Fin 3 → ℝ) (i j : Fin 3) :
    hpJacobianWith f₁ f₂ f₁' f₂' d₁ d₂ p i j =
      ![![1 - 2 * p 0 - p 1 * f₁', -f₁ (p 0), 0],
        ![p 1 * f₁', f₁ (p 0) - d₁ - p 2 * f₂', -f₂ (p 1)],
        ![0, p 2 * f₂', f₂ (p 1) - d₂]] i j := by rfl

/-- Canonical Jacobian matrix of `hpField` at `p` using `deriv f₁ (p 0)` and
`deriv f₂ (p 1)`. -/
noncomputable def hpJacobian (f₁ f₂ : ℝ → ℝ) (d₁ d₂ : ℝ) (p : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  hpJacobianWith f₁ f₂ (deriv f₁ (p 0)) (deriv f₂ (p 1)) d₁ d₂ p

/-- Definitional unfolding of `hpJacobian`. -/
lemma hpJacobian_def (f₁ f₂ : ℝ → ℝ) (d₁ d₂ : ℝ) (p : Fin 3 → ℝ) :
    hpJacobian f₁ f₂ d₁ d₂ p =
      hpJacobianWith f₁ f₂ (deriv f₁ (p 0)) (deriv f₂ (p 1)) d₁ d₂ p := by rfl

@[simp]
lemma hpJacobian_apply (f₁ f₂ : ℝ → ℝ) (d₁ d₂ : ℝ) (p : Fin 3 → ℝ) (i j : Fin 3) :
    hpJacobian f₁ f₂ d₁ d₂ p i j =
      ![![1 - 2 * p 0 - p 1 * deriv f₁ (p 0), -f₁ (p 0), 0],
        ![p 1 * deriv f₁ (p 0), f₁ (p 0) - d₁ - p 2 * deriv f₂ (p 1), -f₂ (p 1)],
        ![0, p 2 * deriv f₂ (p 1), f₂ (p 1) - d₂]] i j := by rfl

/-! ### 3. Functional Responses and Standing Hypotheses -/

/-- Per-capita functional response `\tilde{f}(u) = f(u) / u` for `u ≠ 0` extended to `u = 0` by
`f'(0)`. -/
noncomputable def perCapita (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u = 0 then deriv f 0 else f u / u

lemma perCapita_def (f : ℝ → ℝ) (u : ℝ) :
    perCapita f u = if u = 0 then deriv f 0 else f u / u := by rfl

@[simp]
lemma perCapita_zero (f : ℝ → ℝ) : perCapita f 0 = deriv f 0 := by simp [perCapita]

lemma perCapita_of_ne_zero (f : ℝ → ℝ) {u : ℝ} (hu : u ≠ 0) :
    perCapita f u = f u / u := by simp [perCapita, hu]

lemma mul_perCapita_eq (f : ℝ → ℝ) (hf0 : f 0 = 0) (u : ℝ) :
    u * perCapita f u = f u := by
  by_cases hu : u = 0
  · subst hu; simp [hf0]
  · simp [perCapita, hu, mul_div_cancel₀ _ hu]

/-- Functional response assumptions (I)-(IV) of Section 2 (`Arxiv_submission.tex:102`):
`f` is `C²` near `[0, \infty)`, `f(0) = 0`, `f'(u) > 0` for `u ≥ 0`, `f(u) → fInf` as
`u → \infty`, and `f''(u) < 0` for `u ≥ 0`. -/
structure FunctionalResponseHyp (f : ℝ → ℝ) (fInf : ℝ) : Prop where
  contDiffAt_two : ∀ u ≥ (0 : ℝ), ContDiffAt ℝ 2 f u
  zero_at_zero : f 0 = 0
  deriv_pos : ∀ u ≥ (0 : ℝ), 0 < deriv f u
  tendsto_atTop : Tendsto f atTop (𝓝 fInf)
  second_deriv_neg : ∀ u ≥ (0 : ℝ), deriv (deriv f) u < 0

/-- Per-capita functional response assumptions (a)-(d) of Section 3 (`Arxiv_submission.tex:132`)
on `perCapita f`: `C²` near `[0, \infty)`, `f̃(0) > 0`, `f̃'(u) < 0` for `u ≥ 0`, `f̃''(u) > 0`
for `u ≥ 0`, and `f̃(u) → 0` as `u → \infty`. -/
structure PerCapitaHyp (f : ℝ → ℝ) : Prop where
  contDiffAt_two : ∀ u ≥ (0 : ℝ), ContDiffAt ℝ 2 (perCapita f) u
  zero_pos : 0 < perCapita f 0
  deriv_neg : ∀ u ≥ (0 : ℝ), deriv (perCapita f) u < 0
  second_deriv_pos : ∀ u ≥ (0 : ℝ), 0 < deriv (deriv (perCapita f)) u
  tendsto_atTop : Tendsto (perCapita f) atTop (𝓝 0)

/-- Holling type II functional response `f(u) = a * u / (1 + b * u)`. -/
noncomputable def hollingII (a b u : ℝ) : ℝ := a * u / (1 + b * u)

lemma hollingII_def (a b u : ℝ) : hollingII a b u = a * u / (1 + b * u) := by rfl

@[simp]
lemma hollingII_apply (a b u : ℝ) : hollingII a b u = a * u / (1 + b * u) := by rfl

lemma hollingII_zero (a b : ℝ) : hollingII a b 0 = 0 := by simp [hollingII]

/-- Ivlev functional response `f(u) = a * (1 - exp (-b * u))`. -/
noncomputable def ivlev (a b u : ℝ) : ℝ := a * (1 - Real.exp (-b * u))

lemma ivlev_def (a b u : ℝ) : ivlev a b u = a * (1 - Real.exp (-b * u)) := by rfl

@[simp]
lemma ivlev_apply (a b u : ℝ) : ivlev a b u = a * (1 - Real.exp (-b * u)) := by rfl

lemma ivlev_zero (a b : ℝ) : ivlev a b 0 = 0 := by simp [ivlev]

end Papers.arxiv_2307_09128
