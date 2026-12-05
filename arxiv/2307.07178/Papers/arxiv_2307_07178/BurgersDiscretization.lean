module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wei Kang, Liang Xu, and Hong Zhou, "A Surrogate Data Assimilation Model for the Estimation of
Dynamical System in a Limited Area", arXiv:2307.07178 (v1), https://arxiv.org/abs/2307.07178v1.
Original paper copyright (c) 2023 Wei Kang, Liang Xu, and Hong Zhou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian2D
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Two-Dimensional Viscous Burgers Discretization, Effective Grid Regions, and Surrogate Networks

This file formalizes the continuous and discrete partial differential equation infrastructure,
effective-region grid geometry, lateral boundary profiles, stacked sensor observation windows, and
hyperbolic-tangent feedforward surrogate neural network architecture from Sections 3, 4, and 5 of
Wei Kang, Liang Xu, and Hong Zhou, *A Surrogate Data Assimilation Model for the Estimation of
Dynamical System in a Limited Area* (`arXiv:2307.07178v1`):

1. **Continuous two-dimensional viscous Burgers equation and initial/boundary profiles**:
   coordinate partial-derivative residual operators `burgersResidualU` and
   `burgersResidualV` with spatial translation invariance, the compactly
   supported nominal initial profile `burgersNominalProfile` on $[0, 2]^2$, the
   random sine-series perturbation family `burgersFourierInit`, and the
   exponentially decaying fabricated, sinusoidal, and hyperbolic-tangent lateral boundary profiles.
2. **Two-dimensional grid geometry and effective-region dimension reduction**:
   Chebyshev grid distance `chebyshevGridDist`, square grid neighborhoods
   `squareGridRegion` of interior cardinality $(2R + 1)^2$, two-component state
   index sets `BurgersGridIdx` and `burgersRegionIndices`, and
   exact geometric verification on the $50 \times 50$ benchmark grid at radius $R = 7$.
3. **Semi-implicit upwind-central finite-difference discretization and shift equivariance**:
   the five-point negative Dirichlet Laplacian `negDirichletLaplacian2D` on an
   arbitrary finite grid patch $\Omega$, symmetry, positive definiteness, and invertibility of the
   implicit diffusion matrix `implicitDiffusionMatrix`, first-order upwind
   advection `burgersUpwindAdvection`, lateral boundary diffusion load
   `boundaryDiffusionLoad`, one-step transition map
   `burgersSemiImplicitStep`, and the periodic grid counterpart
   `burgersPeriodicStep` with exact spatial shift equivariance.
4. **Stacked time-window sensor observations and Lipschitz `Real.tanh` surrogate networks**:
   the observation-stacking map `stackedWindowObs`, uniform-hidden-width
   feedforward networks `uniformHiddenANN`, the surrogate data assimilation and
   tsunami prediction architectures `surrogateDAZeroANN` and
   `tsunamiSurrogateZeroANN`, 1-Lipschitz continuity of `Real.tanh`, and global
   Lipschitz continuity of every `Real.tanh`-activated `NeuralNetwork.ANN`.

## Main declarations

* **Continuous Burgers PDE and boundary/initial profiles**:
  `burgersResidualU`, `burgersResidualV`,
  `burgersResidualU_translate_space`,
  `burgersResidualV_translate_space`, `burgersNominalProfile`,
  `burgersNominalProfile_nonneg`,
  `burgersNominalProfile_le_one`,
  `continuous_burgersNominalProfile`, `burgersFourierInit`,
  `continuous_burgersFourierInit`, `fabricatedBoundary`,
  `sinusoidalBoundary`, `tanhBoundary`.
* **Chebyshev grid regions and $50 \times 50$ effective-region geometry**:
  `chebyshevGridDist`, `squareGridRegion`,
  `card_squareGridRegion_of_interior`, `BurgersGridIdx`,
  `burgersRegionIndices`, `burgersCenter50`,
  `burgersTargetBox50`, `burgersEffectiveRegion50`,
  `burgersFourSensors50`, `card_burgersEffectiveRegion50`,
  `burgersFourSensors50_ssubset_effectiveRegion50`,
  `burgersTargetBox50_ssubset_effectiveRegion50`.
* **Semi-implicit upwind-central Burgers discretization and translation equivariance**:
  `negDirichletLaplacian2D`,
  `posSemidef_negDirichletLaplacian2D`,
  `implicitDiffusionMatrix`,
  `posDef_implicitDiffusionMatrix`,
  `isUnit_implicitDiffusionMatrix`,
  `boundaryDiffusionLoad`, `burgersUpwindAdvection`,
  `burgersSemiImplicitStep`, `burgersPeriodicStep`,
  `burgersPeriodicStep_shiftGrid`,
  `iterate_burgersPeriodicStep_shiftGrid`.
* **Stacked sensor windows and Lipschitz `Real.tanh` surrogate networks**:
  `stackedWindowObs`, `uniformHiddenANN`,
  `surrogateDAZeroANN`, `tsunamiSurrogateZeroANN`,
  `lipschitzWith_one_tanh`, `annTanhLipschitzBound`,
  `lipschitzWith_ann_realize_tanh`.

## Source correspondence

From `main_SurrogateDA_1.tex` (`arXiv:2307.07178v1`):
* `\label{sec_obs_effective}`, `\label{eq_burgers}`: `burgersResidualU`,
  `burgersResidualV`, `chebyshevGridDist`,
  `squareGridRegion`, `BurgersGridIdx`,
  `burgersRegionIndices`, `negDirichletLaplacian2D`,
  `implicitDiffusionMatrix`, `burgersUpwindAdvection`,
  `burgersSemiImplicitStep`.
* `\label{eq_initial_nominal}`: `burgersNominalProfile`,
  `burgersNominalProfile_nonneg`,
  `burgersNominalProfile_le_one`,
  `burgersNominalProfile_one_one`,
  `continuous_burgersNominalProfile`.
* `\label{sec_learning_example}`,
  `\label{eq_random_initial}`: `stackedWindowObs`,
  `burgersFourierInit`, `uniformHiddenANN`,
  `surrogateDAZeroANN`, `lipschitzWith_one_tanh`,
  `annTanhLipschitzBound`, `lipschitzWith_ann_realize_tanh`.
* `\label{sec_learning_effectiveregion}`,
  `\label{eq_nonzerosboundary}`: `fabricatedBoundary`,
  `sinusoidalBoundary`, `tanhBoundary`,
  `burgersPeriodicStep`, `burgersPeriodicStep_shiftGrid`.
* `\label{sec_prediction}`: `tsunamiSurrogateZeroANN`.

## Formalization Notes

None.
-/

@[expose] public section

open NumericalAnalysis NeuralNetwork
open scoped BigOperators Kronecker Matrix NNReal Topology

namespace Papers.arxiv_2307_07178

/-! ### 1. Continuous Two-Dimensional Viscous Burgers Equation and Profiles -/

section ContinuousBurgers

/-- First velocity-component residual operator
$\partial_t U + U \partial_{x_1} U + V \partial_{x_2} U -
  \kappa (\partial_{x_1}^2 U + \partial_{x_2}^2 U)$
of the two-dimensional viscous Burgers system for fields `U V : ℝ → (Fin 2 → ℝ) → ℝ` and
viscosity `κ : ℝ`. -/
noncomputable def burgersResidualU (κ : ℝ) (U V : ℝ → (Fin 2 → ℝ) → ℝ)
    (t : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  deriv (fun τ : ℝ ↦ U τ x) t +
    U t x * deriv (fun s : ℝ ↦ U t (x + s • Pi.single 0 1)) 0 +
    V t x * deriv (fun s : ℝ ↦ U t (x + s • Pi.single 1 1)) 0 -
    κ * (deriv (deriv (fun s : ℝ ↦ U t (x + s • Pi.single 0 1))) 0 +
      deriv (deriv (fun s : ℝ ↦ U t (x + s • Pi.single 1 1))) 0)

theorem burgersResidualU_def (κ : ℝ) (U V : ℝ → (Fin 2 → ℝ) → ℝ)
    (t : ℝ) (x : Fin 2 → ℝ) :
    burgersResidualU κ U V t x =
      deriv (fun τ : ℝ ↦ U τ x) t +
        U t x * deriv (fun s : ℝ ↦ U t (x + s • Pi.single 0 1)) 0 +
        V t x * deriv (fun s : ℝ ↦ U t (x + s • Pi.single 1 1)) 0 -
        κ * (deriv (deriv (fun s : ℝ ↦ U t (x + s • Pi.single 0 1))) 0 +
          deriv (deriv (fun s : ℝ ↦ U t (x + s • Pi.single 1 1))) 0) := rfl

/-- Second velocity-component residual operator
$\partial_t V + U \partial_{x_1} V + V \partial_{x_2} V -
  \kappa (\partial_{x_1}^2 V + \partial_{x_2}^2 V)$
of the two-dimensional viscous Burgers system for fields `U V : ℝ → (Fin 2 → ℝ) → ℝ` and
viscosity `κ : ℝ`. -/
noncomputable def burgersResidualV (κ : ℝ) (U V : ℝ → (Fin 2 → ℝ) → ℝ)
    (t : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  deriv (fun τ : ℝ ↦ V τ x) t +
    U t x * deriv (fun s : ℝ ↦ V t (x + s • Pi.single 0 1)) 0 +
    V t x * deriv (fun s : ℝ ↦ V t (x + s • Pi.single 1 1)) 0 -
    κ * (deriv (deriv (fun s : ℝ ↦ V t (x + s • Pi.single 0 1))) 0 +
      deriv (deriv (fun s : ℝ ↦ V t (x + s • Pi.single 1 1))) 0)

theorem burgersResidualV_def (κ : ℝ) (U V : ℝ → (Fin 2 → ℝ) → ℝ)
    (t : ℝ) (x : Fin 2 → ℝ) :
    burgersResidualV κ U V t x =
      deriv (fun τ : ℝ ↦ V τ x) t +
        U t x * deriv (fun s : ℝ ↦ V t (x + s • Pi.single 0 1)) 0 +
        V t x * deriv (fun s : ℝ ↦ V t (x + s • Pi.single 1 1)) 0 -
        κ * (deriv (deriv (fun s : ℝ ↦ V t (x + s • Pi.single 0 1))) 0 +
          deriv (deriv (fun s : ℝ ↦ V t (x + s • Pi.single 1 1))) 0) := rfl

@[simp]
theorem burgersResidualU_const (κ c : ℝ) (V : ℝ → (Fin 2 → ℝ) → ℝ)
    (t : ℝ) (x : Fin 2 → ℝ) :
    burgersResidualU κ (fun _ _ ↦ c) V t x = 0 := by
  have hd : deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 := by ext; simp
  simp [burgersResidualU_def, hd]

@[simp]
theorem burgersResidualV_const (κ c : ℝ) (U : ℝ → (Fin 2 → ℝ) → ℝ)
    (t : ℝ) (x : Fin 2 → ℝ) :
    burgersResidualV κ U (fun _ _ ↦ c) t x = 0 := by
  have hd : deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 := by ext; simp
  simp [burgersResidualV_def, hd]

@[simp, grind =]
theorem burgersResidualU_zero (κ : ℝ) (V : ℝ → (Fin 2 → ℝ) → ℝ)
    (t : ℝ) (x : Fin 2 → ℝ) :
    burgersResidualU κ 0 V t x = 0 := burgersResidualU_const κ 0 V t x

@[simp, grind =]
theorem burgersResidualV_zero (κ : ℝ) (U : ℝ → (Fin 2 → ℝ) → ℝ)
    (t : ℝ) (x : Fin 2 → ℝ) :
    burgersResidualV κ U 0 t x = 0 := burgersResidualV_const κ 0 U t x

/-- Spatial translation invariance of `burgersResidualU`: translating `(U, V)` by
`a : Fin 2 → ℝ` translates the residual by `a`. -/
theorem burgersResidualU_translate_space (κ : ℝ) (U V : ℝ → (Fin 2 → ℝ) → ℝ)
    (a : Fin 2 → ℝ) (t : ℝ) (x : Fin 2 → ℝ) :
    burgersResidualU κ (fun τ y ↦ U τ (y + a)) (fun τ y ↦ V τ (y + a)) t x =
      burgersResidualU κ U V t (x + a) := by
  have hslice : ∀ i : Fin 2,
      (fun s : ℝ ↦ U t (x + s • Pi.single i 1 + a)) =
        fun s : ℝ ↦ U t (x + a + s • Pi.single i 1) := fun i ↦ by
    ext s; rw [add_right_comm x (s • Pi.single i 1) a]
  simp only [burgersResidualU_def, hslice]

/-- Spatial translation invariance of `burgersResidualV`: translating `(U, V)` by
`a : Fin 2 → ℝ` translates the residual by `a`. -/
theorem burgersResidualV_translate_space (κ : ℝ) (U V : ℝ → (Fin 2 → ℝ) → ℝ)
    (a : Fin 2 → ℝ) (t : ℝ) (x : Fin 2 → ℝ) :
    burgersResidualV κ (fun τ y ↦ U τ (y + a)) (fun τ y ↦ V τ (y + a)) t x =
      burgersResidualV κ U V t (x + a) := by
  have hslice : ∀ i : Fin 2,
      (fun s : ℝ ↦ V t (x + s • Pi.single i 1 + a)) =
        fun s : ℝ ↦ V t (x + a + s • Pi.single i 1) := fun i ↦ by
    ext s; rw [add_right_comm x (s • Pi.single i 1) a]
  simp only [burgersResidualV_def, hslice]

/-- Compactly supported nominal initial profile
$g(x_1, x_2) = x_1^3 (2 - x_1)^3 x_2^3 (2 - x_2)^3$ on $[0, 2] \times [0, 2]$ and $0$ outside. -/
noncomputable def burgersNominalProfile (x₁ x₂ : ℝ) : ℝ := by
  classical
  exact if x₁ ∈ Set.Icc 0 2 ∧ x₂ ∈ Set.Icc 0 2 then
    x₁ ^ 3 * (2 - x₁) ^ 3 * x₂ ^ 3 * (2 - x₂) ^ 3
  else 0

theorem burgersNominalProfile_def (x₁ x₂ : ℝ) :
    burgersNominalProfile x₁ x₂ =
      if x₁ ∈ Set.Icc (0 : ℝ) 2 ∧ x₂ ∈ Set.Icc (0 : ℝ) 2 then
        x₁ ^ 3 * (2 - x₁) ^ 3 * x₂ ^ 3 * (2 - x₂) ^ 3
      else 0 := by classical rfl

/-- Evaluation of `burgersNominalProfile` inside $[0, 2] \times [0, 2]$. -/
theorem burgersNominalProfile_of_mem {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ Set.Icc 0 2) (hx₂ : x₂ ∈ Set.Icc 0 2) :
    burgersNominalProfile x₁ x₂ = x₁ ^ 3 * (2 - x₁) ^ 3 * x₂ ^ 3 * (2 - x₂) ^ 3 := by
  rw [burgersNominalProfile_def]; simp [hx₁, hx₂]

/-- Vanishing of `burgersNominalProfile` outside $[0, 2] \times [0, 2]$. -/
theorem burgersNominalProfile_of_not_mem {x₁ x₂ : ℝ}
    (h : ¬ (x₁ ∈ Set.Icc 0 2 ∧ x₂ ∈ Set.Icc 0 2)) :
    burgersNominalProfile x₁ x₂ = 0 := by
  rw [burgersNominalProfile_def, ite_eq_right_iff]
  intro hmem
  exact absurd hmem h

private lemma burgersNominalProfile_eq_max_mul (x₁ x₂ : ℝ) :
    burgersNominalProfile x₁ x₂ =
      max 0 (x₁ * (2 - x₁)) ^ 3 * max 0 (x₂ * (2 - x₂)) ^ 3 := by
  have h1d : ∀ z : ℝ, max 0 (z * (2 - z)) = if z ∈ Set.Icc (0 : ℝ) 2 then z * (2 - z) else 0 := by
    intro z
    by_cases hz : z ∈ Set.Icc (0 : ℝ) 2
    · simp only [hz, ↓reduceIte, max_eq_right (mul_nonneg hz.1 (sub_nonneg.mpr hz.2))]
    · simp only [hz, ↓reduceIte]
      rw [max_eq_left]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hz
      rcases hz with hz | hz
      · exact mul_nonpos_of_nonpos_of_nonneg hz.le (by linarith)
      · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  rw [h1d x₁, h1d x₂, burgersNominalProfile_def]
  by_cases hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 2 <;> by_cases hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 2
  · simp only [hx₁, hx₂, and_self, ↓reduceIte]; ring
  · simp [hx₁, hx₂]
  · simp [hx₁, hx₂]
  · simp [hx₁, hx₂]

/-- Nonnegativity of `burgersNominalProfile` on all of $\mathbb{R}^2$. -/
theorem burgersNominalProfile_nonneg (x₁ x₂ : ℝ) : 0 ≤ burgersNominalProfile x₁ x₂ := by
  rw [burgersNominalProfile_eq_max_mul]; positivity

/-- Global upper bound `burgersNominalProfile x₁ x₂ ≤ 1` on $\mathbb{R}^2$. -/
theorem burgersNominalProfile_le_one (x₁ x₂ : ℝ) : burgersNominalProfile x₁ x₂ ≤ 1 := by
  rw [burgersNominalProfile_eq_max_mul]
  have hpow : ∀ z : ℝ, max 0 (z * (2 - z)) ^ 3 ≤ 1 := fun z ↦ by
    calc max 0 (z * (2 - z)) ^ 3 ≤ (1 : ℝ) ^ 3 :=
          pow_le_pow_left₀ (le_max_left 0 _)
            (max_le zero_le_one (by nlinarith [sq_nonneg (z - 1)])) 3
      _ = 1 := one_pow 3
  simpa using mul_le_mul (hpow x₁) (hpow x₂) (by positivity) zero_le_one

/-- Attainment of the unit peak `burgersNominalProfile 1 1 = 1` at $(1, 1)$. -/
@[simp, grind =]
theorem burgersNominalProfile_one_one : burgersNominalProfile 1 1 = 1 := by
  rw [burgersNominalProfile_eq_max_mul]; norm_num

@[simp, grind =]
theorem burgersNominalProfile_zero_left (x₂ : ℝ) : burgersNominalProfile 0 x₂ = 0 := by
  rw [burgersNominalProfile_eq_max_mul]; norm_num

@[simp, grind =]
theorem burgersNominalProfile_two_left (x₂ : ℝ) : burgersNominalProfile 2 x₂ = 0 := by
  rw [burgersNominalProfile_eq_max_mul]; norm_num

@[simp, grind =]
theorem burgersNominalProfile_zero_right (x₁ : ℝ) : burgersNominalProfile x₁ 0 = 0 := by
  rw [burgersNominalProfile_eq_max_mul]; norm_num

@[simp, grind =]
theorem burgersNominalProfile_two_right (x₁ : ℝ) : burgersNominalProfile x₁ 2 = 0 := by
  rw [burgersNominalProfile_eq_max_mul]; norm_num

/-- Global continuity of `burgersNominalProfile` on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_burgersNominalProfile :
    Continuous (fun p : ℝ × ℝ ↦ burgersNominalProfile p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ burgersNominalProfile p.1 p.2) =
      fun p : ℝ × ℝ ↦ max 0 (p.1 * (2 - p.1)) ^ 3 * max 0 (p.2 * (2 - p.2)) ^ 3 :=
    funext fun p ↦ burgersNominalProfile_eq_max_mul p.1 p.2
  rw [heq]; fun_prop

/-- Perturbed initial-condition family around `burgersNominalProfile` formed by adding an
$N_F \times N_F$ sine-series perturbation
$\sum_{l=1}^{N_F} \sum_{s=1}^{N_F} a_{l, s} \sin(l x_1 / 2) \sin(s x_2 / 2)$. -/
noncomputable def burgersFourierInit (N_F : ℕ) (aCoeff : Fin N_F → Fin N_F → ℝ)
    (x₁ x₂ : ℝ) : ℝ :=
  burgersNominalProfile x₁ x₂ +
    ∑ l : Fin N_F, ∑ s : Fin N_F,
      aCoeff l s * Real.sin (((l.val + 1 : ℝ) * x₁) / 2) *
        Real.sin (((s.val + 1 : ℝ) * x₂) / 2)

theorem burgersFourierInit_def (N_F : ℕ) (aCoeff : Fin N_F → Fin N_F → ℝ) (x₁ x₂ : ℝ) :
    burgersFourierInit N_F aCoeff x₁ x₂ =
      burgersNominalProfile x₁ x₂ +
        ∑ l : Fin N_F, ∑ s : Fin N_F,
          aCoeff l s * Real.sin (((l.val + 1 : ℝ) * x₁) / 2) *
            Real.sin (((s.val + 1 : ℝ) * x₂) / 2) := rfl

@[simp, grind =]
theorem burgersFourierInit_zero_coeff (N_F : ℕ) (x₁ x₂ : ℝ) :
    burgersFourierInit N_F 0 x₁ x₂ = burgersNominalProfile x₁ x₂ := by
  simp [burgersFourierInit_def]

@[simp, grind =]
theorem burgersFourierInit_zero_modes (aCoeff : Fin 0 → Fin 0 → ℝ) (x₁ x₂ : ℝ) :
    burgersFourierInit 0 aCoeff x₁ x₂ = burgersNominalProfile x₁ x₂ := by
  simp [burgersFourierInit_def]

/-- Homogeneous Dirichlet compatibility of `burgersFourierInit` along $x_1 = 0$, $x_2 = 0$,
$x_1 = 2\pi$, and $x_2 = 2\pi$ on the spatial domain $[0, 2\pi]^2$. -/
theorem burgersFourierInit_boundary_two_pi (N_F : ℕ) (aCoeff : Fin N_F → Fin N_F → ℝ)
    (x₁ x₂ : ℝ) :
    burgersFourierInit N_F aCoeff 0 x₂ = 0 ∧
    burgersFourierInit N_F aCoeff x₁ 0 = 0 ∧
    burgersFourierInit N_F aCoeff (2 * Real.pi) x₂ = 0 ∧
    burgersFourierInit N_F aCoeff x₁ (2 * Real.pi) = 0 := by
  have hpi : 2 < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hnom_left : burgersNominalProfile (2 * Real.pi) x₂ = 0 :=
    burgersNominalProfile_of_not_mem fun h ↦ by linarith [h.1.2]
  have hnom_right : burgersNominalProfile x₁ (2 * Real.pi) = 0 :=
    burgersNominalProfile_of_not_mem fun h ↦ by linarith [h.2.2]
  have hsin : ∀ m : ℕ, Real.sin (((m + 1 : ℝ) * (2 * Real.pi)) / 2) = 0 := fun m ↦ by
    have hmul : ((m + 1 : ℝ) * (2 * Real.pi)) / 2 = ((m + 1 : ℕ) : ℝ) * Real.pi := by
      push_cast; ring
    rw [hmul, Real.sin_nat_mul_pi]
  refine ⟨by simp [burgersFourierInit_def], by simp [burgersFourierInit_def], ?_, ?_⟩
  · simp [burgersFourierInit_def, hnom_left, hsin]
  · simp [burgersFourierInit_def, hnom_right, hsin]

/-- Uniform perturbation bound between `burgersFourierInit` and `burgersNominalProfile`. -/
theorem abs_burgersFourierInit_sub_nominal_le (N_F : ℕ) (aCoeff : Fin N_F → Fin N_F → ℝ)
    (x₁ x₂ : ℝ) :
    |burgersFourierInit N_F aCoeff x₁ x₂ - burgersNominalProfile x₁ x₂| ≤
      ∑ l : Fin N_F, ∑ s : Fin N_F, |aCoeff l s| := by
  rw [burgersFourierInit_def, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
  rw [abs_mul, abs_mul]
  have hs1 : |Real.sin (((l.val + 1 : ℝ) * x₁) / 2)| ≤ 1 := Real.abs_sin_le_one _
  have hs2 : |Real.sin (((s.val + 1 : ℝ) * x₂) / 2)| ≤ 1 := Real.abs_sin_le_one _
  calc |aCoeff l s| * |Real.sin (((l.val + 1 : ℝ) * x₁) / 2)| *
          |Real.sin (((s.val + 1 : ℝ) * x₂) / 2)|
      ≤ |aCoeff l s| * 1 * 1 := by gcongr
    _ = |aCoeff l s| := by ring

/-- Global continuity of `burgersFourierInit` on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_burgersFourierInit (N_F : ℕ) (aCoeff : Fin N_F → Fin N_F → ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ burgersFourierInit N_F aCoeff p.1 p.2) := by
  change Continuous fun p : ℝ × ℝ ↦ burgersNominalProfile p.1 p.2 +
    ∑ l : Fin N_F, ∑ s : Fin N_F,
      aCoeff l s * Real.sin (((l.val + 1 : ℝ) * p.1) / 2) *
        Real.sin (((s.val + 1 : ℝ) * p.2) / 2)
  exact continuous_burgersNominalProfile.add (by fun_prop)

/-- Exponentially decaying fabricated lateral boundary profile $u_0 e^{-t}$. -/
noncomputable def fabricatedBoundary (u₀ t : ℝ) : ℝ := u₀ * Real.exp (-t)

theorem fabricatedBoundary_def (u₀ t : ℝ) :
    fabricatedBoundary u₀ t = u₀ * Real.exp (-t) := rfl

@[simp, grind =]
theorem fabricatedBoundary_zero_time (u₀ : ℝ) : fabricatedBoundary u₀ 0 = u₀ := by
  simp [fabricatedBoundary_def]

@[simp, grind =]
theorem fabricatedBoundary_zero_init (t : ℝ) : fabricatedBoundary 0 t = 0 := by
  simp [fabricatedBoundary_def]

/-- Exponential semigroup law for `fabricatedBoundary`. -/
theorem fabricatedBoundary_add (u₀ t₁ t₂ : ℝ) :
    fabricatedBoundary u₀ (t₁ + t₂) = fabricatedBoundary (fabricatedBoundary u₀ t₁) t₂ := by
  simp only [fabricatedBoundary_def, neg_add, Real.exp_add, mul_assoc]

/-- Strict monotonic decay of `fabricatedBoundary u₀` when `0 < u₀`. -/
theorem fabricatedBoundary_strictAnti {u₀ : ℝ} (hu₀ : 0 < u₀) :
    StrictAnti (fabricatedBoundary u₀) := fun _ _ ht ↦
  mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg ht)) hu₀

/-- Asymptotic decay `fabricatedBoundary u₀ t → 0` as `t → ∞`. -/
theorem tendsto_fabricatedBoundary_atTop (u₀ : ℝ) :
    Filter.Tendsto (fabricatedBoundary u₀) Filter.atTop (𝓝 0) := by
  have h : Filter.Tendsto (fun t : ℝ ↦ u₀ * Real.exp (-t)) Filter.atTop (𝓝 (u₀ * 0)) :=
    Filter.Tendsto.const_mul u₀ (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot)
  rw [mul_zero] at h
  exact h

/-- Nonzero time-periodic sinusoidal lateral boundary profile $\sin(t \pi / 5) \sin(z)$. -/
noncomputable def sinusoidalBoundary (t z : ℝ) : ℝ :=
  Real.sin (t * Real.pi / 5) * Real.sin z

theorem sinusoidalBoundary_def (t z : ℝ) :
    sinusoidalBoundary t z = Real.sin (t * Real.pi / 5) * Real.sin z := rfl

@[simp, grind =]
theorem sinusoidalBoundary_zero_time (z : ℝ) : sinusoidalBoundary 0 z = 0 := by
  simp [sinusoidalBoundary_def]

@[simp, grind =]
theorem sinusoidalBoundary_zero_space (t : ℝ) : sinusoidalBoundary t 0 = 0 := by
  simp [sinusoidalBoundary_def]

/-- Uniform amplitude bound `|sinusoidalBoundary t z| ≤ 1`. -/
theorem abs_sinusoidalBoundary_le_one (t z : ℝ) : |sinusoidalBoundary t z| ≤ 1 := by
  rw [sinusoidalBoundary_def, abs_mul]
  simpa using mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one

/-- Spatially uniform hyperbolic-tangent lateral boundary profile $c \tanh(t)$. -/
noncomputable def tanhBoundary (c t : ℝ) : ℝ := c * Real.tanh t

theorem tanhBoundary_def (c t : ℝ) : tanhBoundary c t = c * Real.tanh t := rfl

@[simp, grind =]
theorem tanhBoundary_zero_time (c : ℝ) : tanhBoundary c 0 = 0 := by simp [tanhBoundary_def]

/-- Uniform amplitude bound `|tanhBoundary c t| ≤ |c|`. -/
theorem abs_tanhBoundary_le (c t : ℝ) : |tanhBoundary c t| ≤ |c| := by
  have htanh : |Real.tanh t| ≤ 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos t),
      div_le_one (Real.cosh_pos t)]
    have hsq : |Real.sinh t| ^ 2 ≤ Real.cosh t ^ 2 := by
      rw [sq_abs]; linarith [Real.cosh_sq_sub_sinh_sq t]
    exact (abs_le_of_sq_le_sq' hsq (Real.cosh_pos t).le).2
  rw [tanhBoundary_def, abs_mul]
  simpa using mul_le_mul_of_nonneg_left htanh (abs_nonneg c)

end ContinuousBurgers

/-! ### 2. Two-Dimensional Spatial Grid, Chebyshev Regions, and Dimension Reduction -/

section GridRegions

/-- Chebyshev ($L^\infty$) grid distance $\max(|p_1 - q_1|, |p_2 - q_2|)$ on `Fin n₁ × Fin n₂`. -/
def chebyshevGridDist {n₁ n₂ : ℕ} (p q : Fin n₁ × Fin n₂) : ℕ :=
  max (Int.natAbs ((p.1 : ℤ) - (q.1 : ℤ))) (Int.natAbs ((p.2 : ℤ) - (q.2 : ℤ)))

theorem chebyshevGridDist_def {n₁ n₂ : ℕ} (p q : Fin n₁ × Fin n₂) :
    chebyshevGridDist p q =
      max (Int.natAbs ((p.1 : ℤ) - (q.1 : ℤ))) (Int.natAbs ((p.2 : ℤ) - (q.2 : ℤ))) := rfl

@[simp, grind =]
theorem chebyshevGridDist_self {n₁ n₂ : ℕ} (p : Fin n₁ × Fin n₂) :
    chebyshevGridDist p p = 0 := by simp [chebyshevGridDist_def]

/-- Symmetry of `chebyshevGridDist`. -/
theorem chebyshevGridDist_comm {n₁ n₂ : ℕ} (p q : Fin n₁ × Fin n₂) :
    chebyshevGridDist p q = chebyshevGridDist q p := by
  rw [chebyshevGridDist_def, chebyshevGridDist_def]
  omega

/-- Triangle inequality for `chebyshevGridDist`. -/
theorem chebyshevGridDist_triangle {n₁ n₂ : ℕ} (p q r : Fin n₁ × Fin n₂) :
    chebyshevGridDist p r ≤ chebyshevGridDist p q + chebyshevGridDist q r := by
  rw [chebyshevGridDist_def, chebyshevGridDist_def, chebyshevGridDist_def]; omega

/-- Definiteness of `chebyshevGridDist`: it vanishes if and only if the two grid points agree. -/
@[simp, grind =]
theorem chebyshevGridDist_eq_zero_iff {n₁ n₂ : ℕ} (p q : Fin n₁ × Fin n₂) :
    chebyshevGridDist p q = 0 ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact chebyshevGridDist_self p⟩
  rw [chebyshevGridDist_def] at h; ext <;> omega

/-- Square grid region `{p | chebyshevGridDist p center ≤ R}` of Chebyshev radius `R` around
`center : Fin n₁ × Fin n₂`. -/
def squareGridRegion {n₁ n₂ : ℕ} (center : Fin n₁ × Fin n₂) (R : ℕ) :
    Finset (Fin n₁ × Fin n₂) :=
  Finset.univ.filter fun p ↦ chebyshevGridDist p center ≤ R

theorem squareGridRegion_def {n₁ n₂ : ℕ} (center : Fin n₁ × Fin n₂) (R : ℕ) :
    squareGridRegion center R = Finset.univ.filter fun p ↦ chebyshevGridDist p center ≤ R := rfl

@[simp, grind =]
theorem mem_squareGridRegion {n₁ n₂ : ℕ} {center p : Fin n₁ × Fin n₂} {R : ℕ} :
    p ∈ squareGridRegion center R ↔ chebyshevGridDist p center ≤ R := by
  simp [squareGridRegion_def]

/-- Every grid point belongs to its own Chebyshev square region of any radius. -/
theorem center_mem_squareGridRegion {n₁ n₂ : ℕ} (center : Fin n₁ × Fin n₂) (R : ℕ) :
    center ∈ squareGridRegion center R := by simp

@[simp]
theorem squareGridRegion_zero {n₁ n₂ : ℕ} (center : Fin n₁ × Fin n₂) :
    squareGridRegion center 0 = {center} := by ext p; simp

/-- Monotonicity of `squareGridRegion` in the radius `R`. -/
theorem squareGridRegion_mono {n₁ n₂ : ℕ} {center : Fin n₁ × Fin n₂} {R₁ R₂ : ℕ}
    (h : R₁ ≤ R₂) : squareGridRegion center R₁ ⊆ squareGridRegion center R₂ := by
  intro p hp; rw [mem_squareGridRegion] at hp ⊢; exact hp.trans h

private lemma card_interval_fin {n : ℕ} (c : Fin n) (R : ℕ)
    (hlo : R ≤ c.val) (hhi : c.val + R < n) :
    (Finset.univ.filter fun i : Fin n ↦ Int.natAbs ((i : ℤ) - (c : ℤ)) ≤ R).card =
      2 * R + 1 := by
  symm
  rw [← Finset.card_range (2 * R + 1)]
  refine Finset.card_bij (fun k hk ↦ ⟨c.val - R + k, by rw [Finset.mem_range] at hk; omega⟩)
    (fun k hk ↦ ?_) (fun k₁ _ k₂ _ heq ↦ ?_) (fun i hi ↦ ?_)
  · rw [Finset.mem_range] at hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
  · apply congrArg Fin.val at heq; dsimp only at heq; omega
  · rw [Finset.mem_filter] at hi
    exact ⟨i.val - (c.val - R), Finset.mem_range.mpr (by omega), Fin.ext (by dsimp only; omega)⟩

/-- Interior square-region cardinality: whenever the Chebyshev ball of radius `R` around `center`
lies strictly within `Fin n₁ × Fin n₂`, `squareGridRegion center R` has $(2 R + 1)^2$ points. -/
theorem card_squareGridRegion_of_interior {n₁ n₂ : ℕ} (center : Fin n₁ × Fin n₂) (R : ℕ)
    (hx_lo : R ≤ center.1.val) (hx_hi : center.1.val + R < n₁)
    (hy_lo : R ≤ center.2.val) (hy_hi : center.2.val + R < n₂) :
    (squareGridRegion center R).card = (2 * R + 1) ^ 2 := by
  let s₁ := Finset.univ.filter fun i : Fin n₁ ↦ Int.natAbs ((i : ℤ) - (center.1 : ℤ)) ≤ R
  let s₂ := Finset.univ.filter fun j : Fin n₂ ↦ Int.natAbs ((j : ℤ) - (center.2 : ℤ)) ≤ R
  have hprod : squareGridRegion center R = s₁ ×ˢ s₂ := by
    ext ⟨i, j⟩; simp [squareGridRegion_def, chebyshevGridDist_def, s₁, s₂]
  rw [hprod, Finset.card_product, card_interval_fin center.1 R hx_lo hx_hi,
    card_interval_fin center.2 R hy_lo hy_hi, sq]

/-- State-component index type `(Fin n₁ × Fin n₂) × Bool` for a two-component `(U, V)` Burgers
state vector on an `n₁ × n₂` spatial grid (`false` for `U`, `true` for `V`). -/
abbrev BurgersGridIdx (n₁ n₂ : ℕ) : Type := (Fin n₁ × Fin n₂) × Bool

/-- Full state dimension `2 * (n₁ * n₂)` of a two-component Burgers discretization on an
`n₁ × n₂` spatial grid. -/
theorem card_burgersGridIdx (n₁ n₂ : ℕ) :
    Fintype.card (BurgersGridIdx n₁ n₂) = 2 * (n₁ * n₂) := by
  simp only [BurgersGridIdx, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring

/-- Two-component state index subset `reg ×ˢ Finset.univ` associated with a spatial grid region
`reg : Finset (Fin n₁ × Fin n₂)`. -/
def burgersRegionIndices {n₁ n₂ : ℕ} (reg : Finset (Fin n₁ × Fin n₂)) :
    Finset (BurgersGridIdx n₁ n₂) := reg ×ˢ Finset.univ

theorem burgersRegionIndices_def {n₁ n₂ : ℕ} (reg : Finset (Fin n₁ × Fin n₂)) :
    burgersRegionIndices reg = reg ×ˢ Finset.univ := rfl

@[simp, grind =]
theorem mem_burgersRegionIndices {n₁ n₂ : ℕ} {reg : Finset (Fin n₁ × Fin n₂)}
    {idx : BurgersGridIdx n₁ n₂} :
    idx ∈ burgersRegionIndices reg ↔ idx.1 ∈ reg := by simp [burgersRegionIndices_def]

@[simp, grind =]
theorem card_burgersRegionIndices {n₁ n₂ : ℕ} (reg : Finset (Fin n₁ × Fin n₂)) :
    (burgersRegionIndices reg).card = 2 * reg.card := by
  rw [burgersRegionIndices_def, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]

/-- Monotonicity of `burgersRegionIndices` with respect to region inclusion. -/
theorem burgersRegionIndices_mono {n₁ n₂ : ℕ} {reg₁ reg₂ : Finset (Fin n₁ × Fin n₂)}
    (h : reg₁ ⊆ reg₂) : burgersRegionIndices reg₁ ⊆ burgersRegionIndices reg₂ :=
  Finset.product_subset_product_left h

/-! #### Benchmark $50 \times 50$ Grid Verification ($R = 7$ Effective Region) -/

/-- Center grid point `(24, 24) : Fin 50 × Fin 50`, representing the 1-based grid point `(25, 25)`
under the 0-based coordinate correspondence `(i, j) ↦ (i - 1, j - 1)` on `{1, …, 50}²`. -/
def burgersCenter50 : Fin 50 × Fin 50 := (24, 24)

/-- The $3 \times 3$ target estimation box `squareGridRegion burgersCenter50 1` on `Fin 50 × Fin 50`
(representing the 1-based grid block `{24, 25, 26}²` around `(25, 25)`). -/
def burgersTargetBox50 : Finset (Fin 50 × Fin 50) := squareGridRegion burgersCenter50 1

/-- The $15 \times 15$ effective region `squareGridRegion burgersCenter50 7` of radius `R = 7` on
`Fin 50 × Fin 50` around the 1-based center `(25, 25)`. -/
def burgersEffectiveRegion50 : Finset (Fin 50 × Fin 50) := squareGridRegion burgersCenter50 7

/-- Four-sensor placement `{(23, 28), (28, 26), (28, 28), (22, 26)}` on `Fin 50 × Fin 50`,
representing the 1-based sensor coordinates `(24, 29), (29, 27), (29, 29), (23, 27)`. -/
def burgersFourSensors50 : Finset (Fin 50 × Fin 50) := {(23, 28), (28, 26), (28, 28), (22, 26)}

/-- Exact cardinality $15 \times 15 = 225$ of the $R = 7$ effective region on the $50 \times 50$
grid, together with $3 \times 3 = 9$ target points and reduced state dimension $450 < 5000$. -/
theorem card_burgersEffectiveRegion50 :
    burgersEffectiveRegion50.card = 225 ∧
    burgersTargetBox50.card = 9 ∧
    burgersFourSensors50.card = 4 ∧
    (burgersRegionIndices burgersEffectiveRegion50).card = 450 ∧
    Fintype.card (BurgersGridIdx 50 50) = 5000 ∧
    (burgersRegionIndices burgersEffectiveRegion50).card <
      Fintype.card (BurgersGridIdx 50 50) := by
  have h225 : burgersEffectiveRegion50.card = 225 := by
    simpa [burgersEffectiveRegion50] using card_squareGridRegion_of_interior burgersCenter50 7
      (by decide) (by decide) (by decide) (by decide)
  have h9 : burgersTargetBox50.card = 9 := by
    simpa [burgersTargetBox50] using card_squareGridRegion_of_interior burgersCenter50 1
      (by decide) (by decide) (by decide) (by decide)
  have h4 : burgersFourSensors50.card = 4 := by decide
  have h450 : (burgersRegionIndices burgersEffectiveRegion50).card = 450 := by
    rw [card_burgersRegionIndices, h225]
  have h5000 : Fintype.card (BurgersGridIdx 50 50) = 5000 := by rw [card_burgersGridIdx]
  exact ⟨h225, h9, h4, h450, h5000, by omega⟩

/-- All four benchmark sensors lie strictly inside the $R = 7$ effective region. -/
theorem burgersFourSensors50_ssubset_effectiveRegion50 :
    burgersFourSensors50 ⊂ burgersEffectiveRegion50 := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun p hp ↦ ?_, fun heq ↦ ?_⟩
  · simp only [burgersFourSensors50, Finset.mem_insert, Finset.mem_singleton] at hp
    rw [burgersEffectiveRegion50, mem_squareGridRegion]
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  · have h := congrArg Finset.card heq
    rw [card_burgersEffectiveRegion50.2.2.1, card_burgersEffectiveRegion50.1] at h; omega

/-- The $3 \times 3$ target estimation box lies strictly inside the $R = 7$ effective region. -/
theorem burgersTargetBox50_ssubset_effectiveRegion50 :
    burgersTargetBox50 ⊂ burgersEffectiveRegion50 := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨squareGridRegion_mono (by omega), fun heq ↦ ?_⟩
  have h := congrArg Finset.card heq
  rw [card_burgersEffectiveRegion50.2.1, card_burgersEffectiveRegion50.1] at h; omega

end GridRegions

/-! ### 3. Semi-Implicit Upwind-Central Discretization and Shift Equivariance -/

section SemiImplicitBurgers

/-- Five-point central-difference negative Dirichlet Laplacian on a finite grid patch
`Ω : Finset (Fin n₁ × Fin n₂)` with spatial mesh spacings `hx` and `hy`, imposing homogeneous
Dirichlet conditions outside `Ω`. -/
noncomputable def negDirichletLaplacian2D {n₁ n₂ : ℕ} (hx hy : ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) : Matrix Ω Ω ℝ :=
  Matrix.of fun p q ↦
    (if p = q then 2 / hx ^ 2
     else if p.1.2 = q.1.2 ∧ Int.natAbs ((p.1.1 : ℤ) - (q.1.1 : ℤ)) = 1 then -1 / hx ^ 2
     else 0) +
    (if p = q then 2 / hy ^ 2
     else if p.1.1 = q.1.1 ∧ Int.natAbs ((p.1.2 : ℤ) - (q.1.2 : ℤ)) = 1 then -1 / hy ^ 2
     else 0)

theorem negDirichletLaplacian2D_def {n₁ n₂ : ℕ} (hx hy : ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) :
    negDirichletLaplacian2D hx hy Ω =
      Matrix.of fun p q ↦
        (if p = q then 2 / hx ^ 2
         else if p.1.2 = q.1.2 ∧ Int.natAbs ((p.1.1 : ℤ) - (q.1.1 : ℤ)) = 1 then -1 / hx ^ 2
         else 0) +
        (if p = q then 2 / hy ^ 2
         else if p.1.1 = q.1.1 ∧ Int.natAbs ((p.1.2 : ℤ) - (q.1.2 : ℤ)) = 1 then -1 / hy ^ 2
         else 0) := rfl

@[simp, grind =]
theorem negDirichletLaplacian2D_apply {n₁ n₂ : ℕ} (hx hy : ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) (p q : Ω) :
    negDirichletLaplacian2D hx hy Ω p q =
      (if p = q then 2 / hx ^ 2
       else if p.1.2 = q.1.2 ∧ Int.natAbs ((p.1.1 : ℤ) - (q.1.1 : ℤ)) = 1 then -1 / hx ^ 2
       else 0) +
      (if p = q then 2 / hy ^ 2
       else if p.1.1 = q.1.1 ∧ Int.natAbs ((p.1.2 : ℤ) - (q.1.2 : ℤ)) = 1 then -1 / hy ^ 2
       else 0) := rfl

private def dirichletIncidence1D {n₁ n₂ m n : ℕ} {Ω : Finset (Fin n₁ × Fin n₂)}
    (coord : Ω → Fin n) (orth : Ω → Fin m) : Matrix (Fin (n + 1) × Fin m) Ω ℝ :=
  Matrix.of fun e q ↦
    if orth q = e.2 then
      (if (coord q).val = e.1.val then (1 : ℝ) else 0) -
        (if (coord q).val + 1 = e.1.val then 1 else 0)
    else 0

private lemma sum_fin_succ_diff_prod {n : ℕ} (a b : Fin n) :
    (∑ k : Fin (n + 1),
      ((if a.val = k.val then (1 : ℝ) else 0) - (if a.val + 1 = k.val then 1 else 0)) *
      ((if b.val = k.val then (1 : ℝ) else 0) - (if b.val + 1 = k.val then 1 else 0))) =
    if a = b then 2 else if Int.natAbs ((a : ℤ) - (b : ℤ)) = 1 then -1 else 0 := by
  let a₀ : Fin (n + 1) := ⟨a.val, by omega⟩
  let a₁ : Fin (n + 1) := ⟨a.val + 1, by omega⟩
  let b₀ : Fin (n + 1) := ⟨b.val, by omega⟩
  let b₁ : Fin (n + 1) := ⟨b.val + 1, by omega⟩
  have ha₀ : ∀ k : Fin (n + 1), (a.val = k.val) ↔ (k = a₀) := fun k ↦
    ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by subst h; rfl⟩
  have ha₁ : ∀ k : Fin (n + 1), (a.val + 1 = k.val) ↔ (k = a₁) := fun k ↦
    ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by subst h; rfl⟩
  have hb₀ : ∀ k : Fin (n + 1), (b.val = k.val) ↔ (k = b₀) := fun k ↦
    ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by subst h; rfl⟩
  have hb₁ : ∀ k : Fin (n + 1), (b.val + 1 = k.val) ↔ (k = b₁) := fun k ↦
    ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by subst h; rfl⟩
  simp_rw [ha₀, ha₁, hb₀, hb₁, sub_mul, mul_sub]
  simp only [Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  have heq₀ : (a₀ = b₀) ↔ (a = b) :=
    ⟨fun heq ↦ Fin.ext (congrArg (Fin.val : Fin (n + 1) → ℕ) heq), fun heq ↦ by subst heq; rfl⟩
  have heq₁ : (a₁ = b₁) ↔ (a = b) :=
    ⟨fun heq ↦ Fin.ext (Nat.succ.inj (congrArg (Fin.val : Fin (n + 1) → ℕ) heq)),
     fun heq ↦ by subst heq; rfl⟩
  have h01 : (a₀ = b₁) ↔ (a.val = b.val + 1) :=
    ⟨fun heq ↦ congrArg (Fin.val : Fin (n + 1) → ℕ) heq, fun heq ↦ Fin.ext heq⟩
  have h10 : (a₁ = b₀) ↔ (a.val + 1 = b.val) :=
    ⟨fun heq ↦ congrArg (Fin.val : Fin (n + 1) → ℕ) heq, fun heq ↦ Fin.ext heq⟩
  rw [if_congr heq₀ rfl rfl, if_congr h01 rfl rfl, if_congr h10 rfl rfl, if_congr heq₁ rfl rfl]
  by_cases hab : a = b
  · subst hab
    have h1 : ¬ (a.val = a.val + 1) := by omega
    have h2 : ¬ (a.val + 1 = a.val) := by omega
    simp only [↓reduceIte, h1, h2]; norm_num
  · by_cases h_adj1 : a.val = b.val + 1
    · have h_adj2 : ¬ (a.val + 1 = b.val) := by omega
      have h_abs : Int.natAbs ((a : ℤ) - (b : ℤ)) = 1 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab,
          ite_eq_left_iff.mpr fun h ↦ absurd h_adj1 h,
          ite_eq_right_iff.mpr fun h ↦ absurd h h_adj2,
          ite_eq_right_iff.mpr fun h ↦ absurd h hab,
          ite_eq_left_iff.mpr fun h ↦ absurd h_abs h]
      norm_num
    · by_cases h_adj2 : a.val + 1 = b.val
      · have h_abs : Int.natAbs ((a : ℤ) - (b : ℤ)) = 1 := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab,
            ite_eq_right_iff.mpr fun h ↦ absurd h h_adj1,
            ite_eq_left_iff.mpr fun h ↦ absurd h_adj2 h,
            ite_eq_right_iff.mpr fun h ↦ absurd h hab,
            ite_eq_left_iff.mpr fun h ↦ absurd h_abs h]
        norm_num
      · have hne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
        have h_abs : Int.natAbs ((a : ℤ) - (b : ℤ)) ≠ 1 := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab,
            ite_eq_right_iff.mpr fun h ↦ absurd h h_adj1,
            ite_eq_right_iff.mpr fun h ↦ absurd h h_adj2,
            ite_eq_right_iff.mpr fun h ↦ absurd h hab,
            ite_eq_right_iff.mpr fun h ↦ absurd h h_abs]
        norm_num

private lemma dirichletIncidence1D_gram_apply {n₁ n₂ m n : ℕ} {Ω : Finset (Fin n₁ × Fin n₂)}
    (coord : Ω → Fin n) (orth : Ω → Fin m)
    (hinj : ∀ p q : Ω, coord p = coord q → orth p = orth q → p = q)
    (h : ℝ) (p q : Ω) :
    (((1 / h ^ 2) • ((dirichletIncidence1D coord orth)ᵀ * dirichletIncidence1D coord orth) :
        Matrix Ω Ω ℝ) p q) =
      if p = q then 2 / h ^ 2
      else if orth p = orth q ∧ Int.natAbs ((coord p : ℤ) - (coord q : ℤ)) = 1 then -1 / h ^ 2
      else 0 := by
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.transpose_apply, dirichletIncidence1D, Matrix.of_apply]
  rw [Finset.sum_comm]
  by_cases ho : orth p = orth q
  · have hsum : (∑ j : Fin m, ∑ k : Fin (n + 1),
        (if orth p = j then (if (coord p).val = k.val then (1 : ℝ) else 0) -
            (if (coord p).val + 1 = k.val then 1 else 0) else 0) *
        (if orth q = j then (if (coord q).val = k.val then (1 : ℝ) else 0) -
            (if (coord q).val + 1 = k.val then 1 else 0) else 0)) =
        ∑ k : Fin (n + 1),
          ((if (coord p).val = k.val then (1 : ℝ) else 0) -
              (if (coord p).val + 1 = k.val then 1 else 0)) *
          ((if (coord q).val = k.val then (1 : ℝ) else 0) -
              (if (coord q).val + 1 = k.val then 1 else 0)) := by
      rw [Finset.sum_eq_single (orth p)]
      · simp [ho]
      · intro j _ hjp; simp [Ne.symm hjp]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsum, sum_fin_succ_diff_prod]
    have hpq : (p = q) ↔ (coord p = coord q) := ⟨fun hp ↦ hp ▸ rfl, fun hc ↦ hinj p q hc ho⟩
    by_cases hp : p = q
    · simp [hp]; ring
    · have hc : coord p ≠ coord q := mt hpq.mpr hp
      by_cases hadj : Int.natAbs ((coord p : ℤ) - (coord q : ℤ)) = 1
      · simp [hp, hc, ho, hadj]; ring
      · simp [hp, hc, ho, hadj]
  · have hzero : ∀ j : Fin m, ∀ k : Fin (n + 1),
        (if orth p = j then (if (coord p).val = k.val then (1 : ℝ) else 0) -
            (if (coord p).val + 1 = k.val then 1 else 0) else 0) *
        (if orth q = j then (if (coord q).val = k.val then (1 : ℝ) else 0) -
            (if (coord q).val + 1 = k.val then 1 else 0) else 0) = 0 := fun j k ↦ by
      by_cases hpj : orth p = j
      · simp [hpj, show orth q ≠ j from fun h ↦ ho (hpj.trans h.symm)]
      · simp [hpj]
    simp [show p ≠ q from fun hp ↦ ho (hp ▸ rfl), ho, hzero]

private lemma negDirichletLaplacian2D_eq_gram {n₁ n₂ : ℕ} (hx hy : ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) :
    negDirichletLaplacian2D hx hy Ω =
      (1 / hx ^ 2) • ((dirichletIncidence1D (fun p : Ω ↦ p.1.1) (fun p : Ω ↦ p.1.2))ᵀ *
          dirichletIncidence1D (fun p : Ω ↦ p.1.1) (fun p : Ω ↦ p.1.2)) +
      (1 / hy ^ 2) • ((dirichletIncidence1D (fun p : Ω ↦ p.1.2) (fun p : Ω ↦ p.1.1))ᵀ *
          dirichletIncidence1D (fun p : Ω ↦ p.1.2) (fun p : Ω ↦ p.1.1)) := by
  ext p q
  rw [negDirichletLaplacian2D_apply, Matrix.add_apply,
    dirichletIncidence1D_gram_apply (fun r : Ω ↦ r.1.1) (fun r : Ω ↦ r.1.2)
      (fun r s h1 h2 ↦ Subtype.ext (Prod.ext h1 h2)) hx p q,
    dirichletIncidence1D_gram_apply (fun r : Ω ↦ r.1.2) (fun r : Ω ↦ r.1.1)
      (fun r s h2 h1 ↦ Subtype.ext (Prod.ext h1 h2)) hy p q]

/-- Symmetry of `negDirichletLaplacian2D` for all `hx hy : ℝ` and finite patches `Ω`. -/
theorem isSymm_negDirichletLaplacian2D {n₁ n₂ : ℕ} (hx hy : ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) :
    (negDirichletLaplacian2D hx hy Ω).IsSymm := by
  rw [negDirichletLaplacian2D_eq_gram, Matrix.IsSymm, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_transpose]

/-- Positive semidefiniteness of `negDirichletLaplacian2D` for `0 < hx` and `0 < hy`. -/
theorem posSemidef_negDirichletLaplacian2D {n₁ n₂ : ℕ} {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (Ω : Finset (Fin n₁ × Fin n₂)) :
    (negDirichletLaplacian2D hx hy Ω).PosSemidef := by
  rw [negDirichletLaplacian2D_eq_gram]
  let B₁ := dirichletIncidence1D (fun p : Ω ↦ p.1.1) (fun p : Ω ↦ p.1.2)
  let B₂ := dirichletIncidence1D (fun p : Ω ↦ p.1.2) (fun p : Ω ↦ p.1.1)
  have hx_psd : (B₁ᵀ * B₁).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self B₁
  have hy_psd : (B₂ᵀ * B₂).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self B₂
  exact (hx_psd.smul (by positivity)).add (hy_psd.smul (by positivity))

/-- Implicit diffusion matrix `1 + (κ * dt) • negDirichletLaplacian2D hx hy Ω` discretizing
`I - κ Δt Δ_h` on a finite grid patch `Ω`. -/
noncomputable def implicitDiffusionMatrix {n₁ n₂ : ℕ} (κ dt hx hy : ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) : Matrix Ω Ω ℝ :=
  1 + (κ * dt) • negDirichletLaplacian2D hx hy Ω

theorem implicitDiffusionMatrix_def {n₁ n₂ : ℕ} (κ dt hx hy : ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) :
    implicitDiffusionMatrix κ dt hx hy Ω =
      1 + (κ * dt) • negDirichletLaplacian2D hx hy Ω := rfl

/-- Symmetry of `implicitDiffusionMatrix`. -/
theorem isSymm_implicitDiffusionMatrix {n₁ n₂ : ℕ} (κ dt hx hy : ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) :
    (implicitDiffusionMatrix κ dt hx hy Ω).IsSymm :=
  Matrix.isSymm_one.add ((isSymm_negDirichletLaplacian2D hx hy Ω).smul _)

/-- Strict positive definiteness of `implicitDiffusionMatrix κ dt hx hy Ω` for all
`0 ≤ κ`, `0 ≤ dt`, `0 < hx`, and `0 < hy`. -/
theorem posDef_implicitDiffusionMatrix {n₁ n₂ : ℕ} {κ dt hx hy : ℝ}
    (hκ : 0 ≤ κ) (hdt : 0 ≤ dt) (hhx : 0 < hx) (hhy : 0 < hy)
    (Ω : Finset (Fin n₁ × Fin n₂)) :
    (implicitDiffusionMatrix κ dt hx hy Ω).PosDef :=
  Matrix.PosDef.one.add_posSemidef
    ((posSemidef_negDirichletLaplacian2D hhx hhy Ω).smul (mul_nonneg hκ hdt))

/-- Invertibility of the determinant of `implicitDiffusionMatrix` for `0 ≤ κ`, `0 ≤ dt`,
`0 < hx`, and `0 < hy`. -/
theorem isUnit_det_implicitDiffusionMatrix {n₁ n₂ : ℕ} {κ dt hx hy : ℝ}
    (hκ : 0 ≤ κ) (hdt : 0 ≤ dt) (hhx : 0 < hx) (hhy : 0 < hy)
    (Ω : Finset (Fin n₁ × Fin n₂)) :
    IsUnit (implicitDiffusionMatrix κ dt hx hy Ω).det :=
  isUnit_iff_ne_zero.mpr (posDef_implicitDiffusionMatrix hκ hdt hhx hhy Ω).det_pos.ne'

/-- Nonsingularity (`IsUnit`) of `implicitDiffusionMatrix` for `0 ≤ κ`, `0 ≤ dt`, `0 < hx`, and
`0 < hy`. -/
theorem isUnit_implicitDiffusionMatrix {n₁ n₂ : ℕ} {κ dt hx hy : ℝ}
    (hκ : 0 ≤ κ) (hdt : 0 ≤ dt) (hhx : 0 < hx) (hhy : 0 < hy)
    (Ω : Finset (Fin n₁ × Fin n₂)) :
    IsUnit (implicitDiffusionMatrix κ dt hx hy Ω) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_implicitDiffusionMatrix hκ hdt hhx hhy Ω)

/-- Extend a patch field `w : Ω → ℝ` to `Fin n₁ × Fin n₂` using lateral boundary data
`bc : Fin n₁ × Fin n₂ → ℝ` outside `Ω`. -/
def patchExtend {n₁ n₂ : ℕ} {Ω : Finset (Fin n₁ × Fin n₂)}
    (w : Ω → ℝ) (bc : Fin n₁ × Fin n₂ → ℝ) (q : Fin n₁ × Fin n₂) : ℝ :=
  if hq : q ∈ Ω then w ⟨q, hq⟩ else bc q

theorem patchExtend_def {n₁ n₂ : ℕ} {Ω : Finset (Fin n₁ × Fin n₂)}
    (w : Ω → ℝ) (bc : Fin n₁ × Fin n₂ → ℝ) (q : Fin n₁ × Fin n₂) :
    patchExtend w bc q = if hq : q ∈ Ω then w ⟨q, hq⟩ else bc q := rfl

@[simp, grind =]
theorem patchExtend_zero {n₁ n₂ : ℕ} {Ω : Finset (Fin n₁ × Fin n₂)} :
    patchExtend (0 : Ω → ℝ) (0 : Fin n₁ × Fin n₂ → ℝ) = 0 := by ext q; simp [patchExtend_def]

/-- Lookup of a grid function `f : Fin n₁ × Fin n₂ → ℝ` at integer coordinates `(a, b) : ℤ × ℤ`,
returning `0` outside `{0, …, n₁ - 1} × {0, …, n₂ - 1}`. -/
def gridValAtZ {n₁ n₂ : ℕ} (f : Fin n₁ × Fin n₂ → ℝ) (a b : ℤ) : ℝ :=
  if h : 0 ≤ a ∧ a < n₁ ∧ 0 ≤ b ∧ b < n₂ then
    f (⟨a.toNat, by omega⟩, ⟨b.toNat, by omega⟩)
  else 0

theorem gridValAtZ_def {n₁ n₂ : ℕ} (f : Fin n₁ × Fin n₂ → ℝ) (a b : ℤ) :
    gridValAtZ f a b =
      if h : 0 ≤ a ∧ a < n₁ ∧ 0 ≤ b ∧ b < n₂ then
        f (⟨a.toNat, by omega⟩, ⟨b.toNat, by omega⟩)
      else 0 := rfl

@[simp, grind =]
theorem gridValAtZ_zero {n₁ n₂ : ℕ} (a b : ℤ) :
    gridValAtZ (0 : Fin n₁ × Fin n₂ → ℝ) a b = 0 := by simp [gridValAtZ_def]

/-- Lateral boundary diffusion load at `p ∈ Ω` induced by boundary data `bc` outside `Ω` in the
five-point central-difference Laplacian. -/
noncomputable def boundaryDiffusionLoad {n₁ n₂ : ℕ} (hx hy : ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) (bc : Fin n₁ × Fin n₂ → ℝ) (p : Ω) : ℝ :=
  let bZ := gridValAtZ (patchExtend (0 : Ω → ℝ) bc)
  let i : ℤ := p.1.1
  let j : ℤ := p.1.2
  (bZ (i + 1) j + bZ (i - 1) j) / hx ^ 2 + (bZ i (j + 1) + bZ i (j - 1)) / hy ^ 2

theorem boundaryDiffusionLoad_def {n₁ n₂ : ℕ} (hx hy : ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) (bc : Fin n₁ × Fin n₂ → ℝ) (p : Ω) :
    boundaryDiffusionLoad hx hy Ω bc p =
      (gridValAtZ (patchExtend (0 : Ω → ℝ) bc) ((p.1.1 : ℤ) + 1) (p.1.2 : ℤ) +
        gridValAtZ (patchExtend (0 : Ω → ℝ) bc) ((p.1.1 : ℤ) - 1) (p.1.2 : ℤ)) / hx ^ 2 +
      (gridValAtZ (patchExtend (0 : Ω → ℝ) bc) (p.1.1 : ℤ) ((p.1.2 : ℤ) + 1) +
        gridValAtZ (patchExtend (0 : Ω → ℝ) bc) (p.1.1 : ℤ) ((p.1.2 : ℤ) - 1)) / hy ^ 2 := rfl

@[simp, grind =]
theorem boundaryDiffusionLoad_zero {n₁ n₂ : ℕ} (hx hy : ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) :
    boundaryDiffusionLoad hx hy Ω 0 = 0 := by ext p; simp [boundaryDiffusionLoad_def]

/-- Scalar first-order upwind advection operator on a grid patch `Ω` for a transported profile
`w : Ω → ℝ` with lateral boundary values `bc` under velocity `(u, v) : (Ω → ℝ) × (Ω → ℝ)`:
backward difference when velocity is nonnegative and forward difference when negative. -/
noncomputable def upwindAdvectionScalar {n₁ n₂ : ℕ} (hx hy : ℝ)
    {Ω : Finset (Fin n₁ × Fin n₂)} (u v w : Ω → ℝ) (bc : Fin n₁ × Fin n₂ → ℝ) (p : Ω) : ℝ :=
  let f := gridValAtZ (patchExtend w bc)
  let i : ℤ := p.1.1
  let j : ℤ := p.1.2
  (if 0 ≤ u p then u p * (w p - f (i - 1) j) / hx
   else u p * (f (i + 1) j - w p) / hx) +
  (if 0 ≤ v p then v p * (w p - f i (j - 1)) / hy
   else v p * (f i (j + 1) - w p) / hy)

/-- Coupled two-component first-order upwind advection operator for the two-dimensional Burgers
equation on a grid patch `Ω` with lateral boundary values `bcU bcV : Fin n₁ × Fin n₂ → ℝ`. -/
noncomputable def burgersUpwindAdvection {n₁ n₂ : ℕ} (hx hy : ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) (bcU bcV : Fin n₁ × Fin n₂ → ℝ)
    (state : (Ω → ℝ) × (Ω → ℝ)) : (Ω → ℝ) × (Ω → ℝ) :=
  (upwindAdvectionScalar hx hy state.1 state.2 state.1 bcU,
   upwindAdvectionScalar hx hy state.1 state.2 state.2 bcV)

theorem burgersUpwindAdvection_def {n₁ n₂ : ℕ} (hx hy : ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) (bcU bcV : Fin n₁ × Fin n₂ → ℝ)
    (state : (Ω → ℝ) × (Ω → ℝ)) :
    burgersUpwindAdvection hx hy Ω bcU bcV state =
      (upwindAdvectionScalar hx hy state.1 state.2 state.1 bcU,
       upwindAdvectionScalar hx hy state.1 state.2 state.2 bcV) := rfl

@[simp, grind =]
theorem burgersUpwindAdvection_zero {n₁ n₂ : ℕ} (hx hy : ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) :
    burgersUpwindAdvection hx hy Ω 0 0 (0, 0) = (0, 0) := by
  ext p <;> simp [burgersUpwindAdvection_def, upwindAdvectionScalar]

/-- One-step semi-implicit upwind-central transition map for the two-dimensional viscous Burgers
system on a grid patch `Ω`, solving
`(I - κ dt Δ_h) u^{k+1} = u^k - dt * adv_U + (κ * dt) * load_U` and
`(I - κ dt Δ_h) v^{k+1} = v^k - dt * adv_V + (κ * dt) * load_V` via
`(implicitDiffusionMatrix κ dt hx hy Ω)⁻¹ *ᵥ (...)`. -/
noncomputable def burgersSemiImplicitStep {n₁ n₂ : ℕ} (κ dt hx hy : ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) (bcU bcV : Fin n₁ × Fin n₂ → ℝ)
    (state : (Ω → ℝ) × (Ω → ℝ)) : (Ω → ℝ) × (Ω → ℝ) :=
  let Minv := (implicitDiffusionMatrix κ dt hx hy Ω)⁻¹
  let adv := burgersUpwindAdvection hx hy Ω bcU bcV state
  (Minv *ᵥ (state.1 - dt • adv.1 + (κ * dt) • boundaryDiffusionLoad hx hy Ω bcU),
   Minv *ᵥ (state.2 - dt • adv.2 + (κ * dt) • boundaryDiffusionLoad hx hy Ω bcV))

theorem burgersSemiImplicitStep_def {n₁ n₂ : ℕ} (κ dt hx hy : ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) (bcU bcV : Fin n₁ × Fin n₂ → ℝ)
    (state : (Ω → ℝ) × (Ω → ℝ)) :
    burgersSemiImplicitStep κ dt hx hy Ω bcU bcV state =
      ((implicitDiffusionMatrix κ dt hx hy Ω)⁻¹ *ᵥ
          (state.1 - dt • (burgersUpwindAdvection hx hy Ω bcU bcV state).1 +
            (κ * dt) • boundaryDiffusionLoad hx hy Ω bcU),
       (implicitDiffusionMatrix κ dt hx hy Ω)⁻¹ *ᵥ
          (state.2 - dt • (burgersUpwindAdvection hx hy Ω bcU bcV state).2 +
            (κ * dt) • boundaryDiffusionLoad hx hy Ω bcV)) := rfl

/-- Exact semi-implicit linear-system satisfaction for `burgersSemiImplicitStep` when `0 ≤ κ`,
`0 ≤ dt`, `0 < hx`, and `0 < hy`. -/
theorem implicitDiffusionMatrix_mulVec_burgersSemiImplicitStep {n₁ n₂ : ℕ}
    {κ dt hx hy : ℝ} (hκ : 0 ≤ κ) (hdt : 0 ≤ dt) (hhx : 0 < hx) (hhy : 0 < hy)
    (Ω : Finset (Fin n₁ × Fin n₂)) (bcU bcV : Fin n₁ × Fin n₂ → ℝ)
    (state : (Ω → ℝ) × (Ω → ℝ)) :
    implicitDiffusionMatrix κ dt hx hy Ω *ᵥ
        (burgersSemiImplicitStep κ dt hx hy Ω bcU bcV state).1 =
      state.1 - dt • (burgersUpwindAdvection hx hy Ω bcU bcV state).1 +
        (κ * dt) • boundaryDiffusionLoad hx hy Ω bcU ∧
    implicitDiffusionMatrix κ dt hx hy Ω *ᵥ
        (burgersSemiImplicitStep κ dt hx hy Ω bcU bcV state).2 =
      state.2 - dt • (burgersUpwindAdvection hx hy Ω bcU bcV state).2 +
        (κ * dt) • boundaryDiffusionLoad hx hy Ω bcV := by
  have hunit := isUnit_det_implicitDiffusionMatrix hκ hdt hhx hhy Ω
  simp only [burgersSemiImplicitStep_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec, and_self]

/-- Zero state with zero lateral boundary data is a fixed point of `burgersSemiImplicitStep`. -/
@[simp, grind =]
theorem burgersSemiImplicitStep_zero {n₁ n₂ : ℕ} (κ dt hx hy : ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) :
    burgersSemiImplicitStep κ dt hx hy Ω 0 0 (0, 0) = (0, 0) := by
  simp [burgersSemiImplicitStep_def]

/-! #### Periodic Homogeneous Grid Version and Exact Spatial Shift Equivariance -/

section PeriodicShift

variable (n₁ n₂ : ℕ) [NeZero n₁] [NeZero n₂]

/-- Two-dimensional negative periodic Laplacian on `ZMod n₁ × ZMod n₂` with mesh steps `hx` and
`hy`, built via Kronecker products of `Matrix.periodicLaplacian`. -/
noncomputable def negPeriodicLaplacian2D (hx hy : ℝ) :
    Matrix (ZMod n₁ × ZMod n₂) (ZMod n₁ × ZMod n₂) ℝ :=
  (1 / hx ^ 2) • (Matrix.periodicLaplacian n₁ ⊗ₖ (1 : Matrix (ZMod n₂) (ZMod n₂) ℝ)) +
    (1 / hy ^ 2) • ((1 : Matrix (ZMod n₁) (ZMod n₁) ℝ) ⊗ₖ Matrix.periodicLaplacian n₂)

/-- Implicit periodic diffusion matrix `1 + (κ * dt) • negPeriodicLaplacian2D n₁ n₂ hx hy` on
`ZMod n₁ × ZMod n₂`. -/
noncomputable def periodicImplicitDiffusionMatrix (κ dt hx hy : ℝ) :
    Matrix (ZMod n₁ × ZMod n₂) (ZMod n₁ × ZMod n₂) ℝ :=
  1 + (κ * dt) • negPeriodicLaplacian2D n₁ n₂ hx hy

/-- Positive definiteness of `periodicImplicitDiffusionMatrix` for `0 ≤ κ`, `0 ≤ dt`, `0 < hx`,
and `0 < hy` on a nonempty periodic grid (`[NeZero n₁] [NeZero n₂]`). -/
theorem posDef_periodicImplicitDiffusionMatrix
    {κ dt hx hy : ℝ} (hκ : 0 ≤ κ) (hdt : 0 ≤ dt) (hhx : 0 < hx) (hhy : 0 < hy) :
    (periodicImplicitDiffusionMatrix n₁ n₂ κ dt hx hy).PosDef := by
  let D₁ : Matrix (ZMod n₁ × ZMod n₂) (ZMod n₁ × ZMod n₂) ℝ :=
    Matrix.periodicDiffMatrix n₁ ⊗ₖ (1 : Matrix (ZMod n₂) (ZMod n₂) ℝ)
  let D₂ : Matrix (ZMod n₁ × ZMod n₂) (ZMod n₁ × ZMod n₂) ℝ :=
    (1 : Matrix (ZMod n₁) (ZMod n₁) ℝ) ⊗ₖ Matrix.periodicDiffMatrix n₂
  have hL₁ : D₁ᵀ * D₁ = Matrix.periodicLaplacian n₁ ⊗ₖ (1 : Matrix (ZMod n₂) (ZMod n₂) ℝ) := by
    dsimp only [D₁]
    rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.periodicLaplacian_def]
  have hL₂ : D₂ᵀ * D₂ = (1 : Matrix (ZMod n₁) (ZMod n₁) ℝ) ⊗ₖ Matrix.periodicLaplacian n₂ := by
    dsimp only [D₂]
    rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.periodicLaplacian_def]
  have hpsd₁ : (D₁ᵀ * D₁).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self D₁
  have hpsd₂ : (D₂ᵀ * D₂).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self D₂
  have hpsd : (negPeriodicLaplacian2D n₁ n₂ hx hy).PosSemidef := by
    rw [negPeriodicLaplacian2D, ← hL₁, ← hL₂]
    exact (hpsd₁.smul (by positivity)).add (hpsd₂.smul (by positivity))
  exact Matrix.PosDef.one.add_posSemidef (hpsd.smul (mul_nonneg hκ hdt))

/-- Scalar periodic first-order upwind advection on `ZMod n₁ × ZMod n₂`. -/
noncomputable def periodicUpwindScalar {n₁ n₂ : ℕ} (hx hy : ℝ)
    (u v w : ZMod n₁ × ZMod n₂ → ℝ) (p : ZMod n₁ × ZMod n₂) : ℝ :=
  (if 0 ≤ u p then u p * (w p - w (p.1 - 1, p.2)) / hx
   else u p * (w (p.1 + 1, p.2) - w p) / hx) +
  (if 0 ≤ v p then v p * (w p - w (p.1, p.2 - 1)) / hy
   else v p * (w (p.1, p.2 + 1) - w p) / hy)

/-- One-step semi-implicit upwind-central Burgers transition operator on the homogeneous periodic
grid `ZMod n₁ × ZMod n₂`. -/
noncomputable def burgersPeriodicStep (κ dt hx hy : ℝ)
    (state : (ZMod n₁ × ZMod n₂ → ℝ) × (ZMod n₁ × ZMod n₂ → ℝ)) :
    (ZMod n₁ × ZMod n₂ → ℝ) × (ZMod n₁ × ZMod n₂ → ℝ) :=
  let Minv := (periodicImplicitDiffusionMatrix n₁ n₂ κ dt hx hy)⁻¹
  (Minv *ᵥ (state.1 - dt • periodicUpwindScalar hx hy state.1 state.2 state.1),
   Minv *ᵥ (state.2 - dt • periodicUpwindScalar hx hy state.1 state.2 state.2))

theorem burgersPeriodicStep_def (κ dt hx hy : ℝ)
    (state : (ZMod n₁ × ZMod n₂ → ℝ) × (ZMod n₁ × ZMod n₂ → ℝ)) :
    burgersPeriodicStep n₁ n₂ κ dt hx hy state =
      ((periodicImplicitDiffusionMatrix n₁ n₂ κ dt hx hy)⁻¹ *ᵥ
          (state.1 - dt • periodicUpwindScalar hx hy state.1 state.2 state.1),
       (periodicImplicitDiffusionMatrix n₁ n₂ κ dt hx hy)⁻¹ *ᵥ
          (state.2 - dt • periodicUpwindScalar hx hy state.1 state.2 state.2)) := rfl

@[simp, grind =]
theorem burgersPeriodicStep_zero (κ dt hx hy : ℝ) :
    burgersPeriodicStep n₁ n₂ κ dt hx hy (0, 0) = (0, 0) := by
  have hup : periodicUpwindScalar hx hy (0 : ZMod n₁ × ZMod n₂ → ℝ) 0 0 = 0 := by
    ext p; simp [periodicUpwindScalar]
  simp [burgersPeriodicStep_def, hup]

/-- Spatial shift `(i, j) ↦ u (i + a₁, j + a₂)` of a periodic grid profile on
`ZMod n₁ × ZMod n₂`. -/
def shiftGrid {n₁ n₂ : ℕ} (a : ZMod n₁ × ZMod n₂)
    (u : ZMod n₁ × ZMod n₂ → ℝ) : ZMod n₁ × ZMod n₂ → ℝ := fun p ↦ u (p + a)

theorem shiftGrid_def {n₁ n₂ : ℕ} (a : ZMod n₁ × ZMod n₂)
    (u : ZMod n₁ × ZMod n₂ → ℝ) : shiftGrid a u = fun p ↦ u (p + a) := rfl

@[simp, grind =]
theorem shiftGrid_apply {n₁ n₂ : ℕ} (a : ZMod n₁ × ZMod n₂)
    (u : ZMod n₁ × ZMod n₂ → ℝ) (p : ZMod n₁ × ZMod n₂) :
    shiftGrid a u p = u (p + a) := rfl

private lemma periodicLaplacian_add_right {N : ℕ} [NeZero N] (i j a : ZMod N) :
    Matrix.periodicLaplacian N (i + a) (j + a) = Matrix.periodicLaplacian N i j := by
  rw [Matrix.periodicLaplacian_apply, Matrix.periodicLaplacian_apply]
  have h0 : (j + a = i + a) ↔ (j = i) := add_left_inj a
  have h1 : (j + a = i + a + 1) ↔ (j = i + 1) := by rw [add_right_comm i a 1]; exact add_left_inj a
  have h2 : (j + a = i + a - 1) ↔ (j = i - 1) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, add_right_comm i a (-1)]; exact add_left_inj a
  simp only [h0, h1, h2]

private lemma periodicImplicitDiffusionMatrix_shift
    (κ dt hx hy : ℝ) (a p q : ZMod n₁ × ZMod n₂) :
    periodicImplicitDiffusionMatrix n₁ n₂ κ dt hx hy (p + a) (q + a) =
      periodicImplicitDiffusionMatrix n₁ n₂ κ dt hx hy p q := by
  have h1 : (p + a = q + a) ↔ (p = q) := add_left_inj a
  have h11 : ((p + a).1 = (q + a).1) ↔ (p.1 = q.1) := add_left_inj a.1
  have h12 : ((p + a).2 = (q + a).2) ↔ (p.2 = q.2) := add_left_inj a.2
  simp only [periodicImplicitDiffusionMatrix, negPeriodicLaplacian2D, Matrix.add_apply,
    Matrix.one_apply, Matrix.smul_apply, h1]
  change (if p = q then (1 : ℝ) else 0) +
      κ * dt * (1 / hx ^ 2 *
          (Matrix.periodicLaplacian n₁ (p.1 + a.1) (q.1 + a.1) *
            if (p + a).2 = (q + a).2 then 1 else 0) +
        1 / hy ^ 2 *
          ((if (p + a).1 = (q + a).1 then 1 else 0) *
            Matrix.periodicLaplacian n₂ (p.2 + a.2) (q.2 + a.2))) = _
  simp only [h11, h12, periodicLaplacian_add_right]
  rfl

private lemma periodicImplicitDiffusionMatrix_mulVec_shiftGrid
    (κ dt hx hy : ℝ) (a : ZMod n₁ × ZMod n₂) (w : ZMod n₁ × ZMod n₂ → ℝ) :
    periodicImplicitDiffusionMatrix n₁ n₂ κ dt hx hy *ᵥ shiftGrid a w =
      shiftGrid a (periodicImplicitDiffusionMatrix n₁ n₂ κ dt hx hy *ᵥ w) := by
  ext p
  simp only [Matrix.mulVec, dotProduct, shiftGrid_apply]
  rw [← Equiv.sum_comp (Equiv.addRight a)
    (fun q ↦ periodicImplicitDiffusionMatrix n₁ n₂ κ dt hx hy (p + a) q * w q)]
  exact Finset.sum_congr rfl fun q _ ↦ by
    change periodicImplicitDiffusionMatrix n₁ n₂ κ dt hx hy p q * w (q + a) =
      periodicImplicitDiffusionMatrix n₁ n₂ κ dt hx hy (p + a) (q + a) * w (q + a)
    rw [periodicImplicitDiffusionMatrix_shift]

private lemma periodicUpwindScalar_shiftGrid {n₁ n₂ : ℕ} (hx hy : ℝ)
    (a : ZMod n₁ × ZMod n₂) (u v w : ZMod n₁ × ZMod n₂ → ℝ) :
    periodicUpwindScalar hx hy (shiftGrid a u) (shiftGrid a v) (shiftGrid a w) =
      shiftGrid a (periodicUpwindScalar hx hy u v w) := by
  ext p
  have hxm : (p.1 - 1, p.2) + a = ((p + a).1 - 1, (p + a).2) := Prod.ext (by dsimp; ring) rfl
  have hxp : (p.1 + 1, p.2) + a = ((p + a).1 + 1, (p + a).2) := Prod.ext (by dsimp; ring) rfl
  have hym : (p.1, p.2 - 1) + a = ((p + a).1, (p + a).2 - 1) := Prod.ext rfl (by dsimp; ring)
  have hyp : (p.1, p.2 + 1) + a = ((p + a).1, (p + a).2 + 1) := Prod.ext rfl (by dsimp; ring)
  change (if 0 ≤ u (p + a) then u (p + a) * (w (p + a) - w ((p.1 - 1, p.2) + a)) / hx
          else u (p + a) * (w ((p.1 + 1, p.2) + a) - w (p + a)) / hx) +
         (if 0 ≤ v (p + a) then v (p + a) * (w (p + a) - w ((p.1, p.2 - 1) + a)) / hy
          else v (p + a) * (w ((p.1, p.2 + 1) + a) - w (p + a)) / hy) =
         (if 0 ≤ u (p + a) then u (p + a) * (w (p + a) - w ((p + a).1 - 1, (p + a).2)) / hx
          else u (p + a) * (w ((p + a).1 + 1, (p + a).2) - w (p + a)) / hx) +
         (if 0 ≤ v (p + a) then v (p + a) * (w (p + a) - w ((p + a).1, (p + a).2 - 1)) / hy
          else v (p + a) * (w ((p + a).1, (p + a).2 + 1) - w (p + a)) / hy)
  rw [hxm, hxp, hym, hyp]

/-- Exact spatial translation equivariance of `burgersPeriodicStep`: shifting both components of
the state by `a = (a₁, a₂) : ZMod n₁ × ZMod n₂` shifts the next-step state by `a`. -/
theorem burgersPeriodicStep_shiftGrid
    {κ dt hx hy : ℝ} (hκ : 0 ≤ κ) (hdt : 0 ≤ dt) (hhx : 0 < hx) (hhy : 0 < hy)
    (a : ZMod n₁ × ZMod n₂)
    (state : (ZMod n₁ × ZMod n₂ → ℝ) × (ZMod n₁ × ZMod n₂ → ℝ)) :
    burgersPeriodicStep n₁ n₂ κ dt hx hy (shiftGrid a state.1, shiftGrid a state.2) =
      (shiftGrid a (burgersPeriodicStep n₁ n₂ κ dt hx hy state).1,
       shiftGrid a (burgersPeriodicStep n₁ n₂ κ dt hx hy state).2) := by
  set M := periodicImplicitDiffusionMatrix n₁ n₂ κ dt hx hy
  have hdet : IsUnit M.det :=
    isUnit_iff_ne_zero.mpr (posDef_periodicImplicitDiffusionMatrix n₁ n₂ hκ hdt hhx hhy).det_pos.ne'
  have hinv_shift : ∀ r : ZMod n₁ × ZMod n₂ → ℝ,
      M⁻¹ *ᵥ shiftGrid a r = shiftGrid a (M⁻¹ *ᵥ r) := fun r ↦ by
    have hmul : M *ᵥ shiftGrid a (M⁻¹ *ᵥ r) = shiftGrid a r := by
      rw [periodicImplicitDiffusionMatrix_mulVec_shiftGrid, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
    calc M⁻¹ *ᵥ shiftGrid a r = M⁻¹ *ᵥ (M *ᵥ shiftGrid a (M⁻¹ *ᵥ r)) := by rw [hmul]
      _ = shiftGrid a (M⁻¹ *ᵥ r) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
  have hsub : ∀ f g : ZMod n₁ × ZMod n₂ → ℝ,
      shiftGrid a f - dt • shiftGrid a g = shiftGrid a (f - dt • g) := fun f g ↦ by
    ext p; simp [shiftGrid_apply]
  ext p <;> simp only [burgersPeriodicStep_def, periodicUpwindScalar_shiftGrid, hsub] <;>
    exact congrFun (hinv_shift _) p

/-- Multi-step trajectory translation equivariance: every `k`-step iterate of
`burgersPeriodicStep` commutes with spatial grid shifts `(i, j) ↦ (i + a₁, j + a₂)`. -/
theorem iterate_burgersPeriodicStep_shiftGrid
    {κ dt hx hy : ℝ} (hκ : 0 ≤ κ) (hdt : 0 ≤ dt) (hhx : 0 < hx) (hhy : 0 < hy)
    (a : ZMod n₁ × ZMod n₂) (k : ℕ)
    (state : (ZMod n₁ × ZMod n₂ → ℝ) × (ZMod n₁ × ZMod n₂ → ℝ)) :
    (burgersPeriodicStep n₁ n₂ κ dt hx hy)^[k] (shiftGrid a state.1, shiftGrid a state.2) =
      (shiftGrid a ((burgersPeriodicStep n₁ n₂ κ dt hx hy)^[k] state).1,
       shiftGrid a ((burgersPeriodicStep n₁ n₂ κ dt hx hy)^[k] state).2) := by
  induction k generalizing state with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      burgersPeriodicStep_shiftGrid n₁ n₂ hκ hdt hhx hhy a state, ih]

end PeriodicShift

end SemiImplicitBurgers

/-! ### 4. Stacked Time-Window Sensor Observation Operator -/

section StackedWindowObs

/-- Stacked time-window observation vector over `[k₀, k₀ + K]` for an `m`-channel sensor output
`y : ℕ → Fin m → ℝ` with additive window noise `ν : Fin (m * (K + 1)) → ℝ`, indexed via
`finProdFinEquiv : Fin m × Fin (K + 1) ≃ Fin (m * (K + 1))`. -/
def stackedWindowObs (m K k₀ : ℕ) (y : ℕ → Fin m → ℝ)
    (ν : Fin (m * (K + 1)) → ℝ) : Fin (m * (K + 1)) → ℝ :=
  fun idx ↦ y (k₀ + (finProdFinEquiv.symm idx).2.val) (finProdFinEquiv.symm idx).1 + ν idx

theorem stackedWindowObs_def (m K k₀ : ℕ) (y : ℕ → Fin m → ℝ)
    (ν : Fin (m * (K + 1)) → ℝ) :
    stackedWindowObs m K k₀ y ν = fun idx ↦
      y (k₀ + (finProdFinEquiv.symm idx).2.val) (finProdFinEquiv.symm idx).1 + ν idx := rfl

@[simp, grind =]
theorem stackedWindowObs_apply (m K k₀ : ℕ) (y : ℕ → Fin m → ℝ)
    (ν : Fin (m * (K + 1)) → ℝ) (idx : Fin (m * (K + 1))) :
    stackedWindowObs m K k₀ y ν idx =
      y (k₀ + (finProdFinEquiv.symm idx).2.val) (finProdFinEquiv.symm idx).1 + ν idx := rfl

/-- Coordinate evaluation of `stackedWindowObs` at channel `j : Fin m` and relative step
`τ : Fin (K + 1)`. -/
@[grind =]
theorem stackedWindowObs_finProdFinEquiv (m K k₀ : ℕ) (y : ℕ → Fin m → ℝ)
    (ν : Fin (m * (K + 1)) → ℝ) (j : Fin m) (τ : Fin (K + 1)) :
    stackedWindowObs m K k₀ y ν (finProdFinEquiv (j, τ)) =
      y (k₀ + τ.val) j + ν (finProdFinEquiv (j, τ)) := by simp

/-- Exact perturbation identity `stackedWindowObs m K k₀ y ν - stackedWindowObs m K k₀ y 0 = ν`. -/
@[simp, grind =]
theorem stackedWindowObs_sub_zero_noise (m K k₀ : ℕ) (y : ℕ → Fin m → ℝ)
    (ν : Fin (m * (K + 1)) → ℝ) :
    stackedWindowObs m K k₀ y ν - stackedWindowObs m K k₀ y 0 = ν := by
  ext idx; simp

end StackedWindowObs

/-! ### 5. Surrogate `Real.tanh` Feedforward Architecture and Global Lipschitz Continuity -/

section UniformArchitecture

/-- Layer chain of `hiddenLayers` hidden layers of uniform width `hiddenWidth` mapping `ℝ^inDim`
to `ℝ^outDim` (initialized with zero weights and biases). -/
def uniformHiddenChain (inDim hiddenWidth : ℕ) :
    (hiddenLayers : ℕ) → (outDim : ℕ) → ANNChain inDim outDim
  | 0, outDim => ANNChain.single (⟨0, 0⟩ : AffineLayer inDim outDim)
  | k + 1, outDim => ANNChain.cons ⟨0, 0⟩ (uniformHiddenChain hiddenWidth hiddenWidth k outDim)

private lemma length_uniformHiddenChain (inDim hiddenWidth hiddenLayers outDim : ℕ) :
    (uniformHiddenChain inDim hiddenWidth hiddenLayers outDim).length = hiddenLayers + 1 := by
  induction hiddenLayers generalizing inDim with
  | zero => rfl
  | succ k ih => simp [uniformHiddenChain, ih]

private lemma dims_uniformHiddenChain (inDim hiddenWidth hiddenLayers outDim : ℕ) :
    (uniformHiddenChain inDim hiddenWidth hiddenLayers outDim).dims =
      inDim :: (List.replicate hiddenLayers hiddenWidth ++ [outDim]) := by
  induction hiddenLayers generalizing inDim with
  | zero => rfl
  | succ k ih => simp [uniformHiddenChain, ih, List.replicate_succ]

/-- Feedforward neural network architecture with input dimension `inDim`, `hiddenLayers` hidden
layers each of uniform width `hiddenWidth`, and output dimension `outDim` (initialized with zero
weights and biases). -/
def uniformHiddenANN (inDim hiddenWidth hiddenLayers outDim : ℕ) : ANN :=
  ⟨inDim, outDim, uniformHiddenChain inDim hiddenWidth hiddenLayers outDim⟩

@[simp, grind =]
theorem uniformHiddenANN_inDim (inDim hiddenWidth hiddenLayers outDim : ℕ) :
    (uniformHiddenANN inDim hiddenWidth hiddenLayers outDim).inDim = inDim := rfl

@[simp, grind =]
theorem uniformHiddenANN_outDim (inDim hiddenWidth hiddenLayers outDim : ℕ) :
    (uniformHiddenANN inDim hiddenWidth hiddenLayers outDim).outDim = outDim := rfl

@[simp, grind =]
theorem uniformHiddenANN_length (inDim hiddenWidth hiddenLayers outDim : ℕ) :
    (uniformHiddenANN inDim hiddenWidth hiddenLayers outDim).length = hiddenLayers + 1 :=
  length_uniformHiddenChain inDim hiddenWidth hiddenLayers outDim

@[simp, grind =]
theorem uniformHiddenANN_hiddenLength (inDim hiddenWidth hiddenLayers outDim : ℕ) :
    (uniformHiddenANN inDim hiddenWidth hiddenLayers outDim).hiddenLength = hiddenLayers := by
  rw [ANN.hiddenLength_def, uniformHiddenANN_length]; omega

@[simp, grind =]
theorem uniformHiddenANN_dims (inDim hiddenWidth hiddenLayers outDim : ℕ) :
    (uniformHiddenANN inDim hiddenWidth hiddenLayers outDim).dims =
      inDim :: (List.replicate hiddenLayers hiddenWidth ++ [outDim]) :=
  dims_uniformHiddenChain inDim hiddenWidth hiddenLayers outDim

@[simp, grind =]
theorem uniformHiddenANN_hiddenDim (inDim hiddenWidth hiddenLayers outDim : ℕ) :
    (uniformHiddenANN inDim hiddenWidth hiddenLayers outDim).hiddenDim =
      List.replicate hiddenLayers hiddenWidth := by
  rw [ANN.hiddenDim_def, uniformHiddenANN_dims, List.tail_cons,
    List.dropLast_append_of_ne_nil (by simp)]
  simp

/-- Positivity of all layer dimensions in `uniformHiddenANN` whenever `0 < inDim`,
`0 < hiddenWidth`, and `0 < outDim`. -/
theorem uniformHiddenANN_hasPosDims {inDim hiddenWidth hiddenLayers outDim : ℕ}
    (hin : 0 < inDim) (hhid : 0 < hiddenWidth) (hout : 0 < outDim) :
    (uniformHiddenANN inDim hiddenWidth hiddenLayers outDim).HasPosDims := by
  rw [ANN.hasPosDims_def, uniformHiddenANN_dims]
  intro d hd
  simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | ⟨_, rfl⟩ | rfl
  · exact hin
  · exact hhid
  · exact hout

/-- Limited-area Burgers surrogate data assimilation architecture with `2 * nSensor * (K + 1)`
inputs, `8` hidden layers of width `16`, and `9` target grid outputs. -/
def surrogateDAZeroANN (nSensor K : ℕ) : ANN :=
  uniformHiddenANN (2 * nSensor * (K + 1)) 16 8 9

theorem surrogateDAZeroANN_def (nSensor K : ℕ) :
    surrogateDAZeroANN nSensor K = uniformHiddenANN (2 * nSensor * (K + 1)) 16 8 9 := rfl

@[simp, grind =]
theorem surrogateDAZeroANN_inDim (nSensor K : ℕ) :
    (surrogateDAZeroANN nSensor K).inDim = 2 * nSensor * (K + 1) := rfl

@[simp, grind =]
theorem surrogateDAZeroANN_outDim (nSensor K : ℕ) :
    (surrogateDAZeroANN nSensor K).outDim = 9 := rfl

@[simp, grind =]
theorem surrogateDAZeroANN_hiddenLength (nSensor K : ℕ) :
    (surrogateDAZeroANN nSensor K).hiddenLength = 8 := by simp [surrogateDAZeroANN_def]

@[simp, grind =]
theorem surrogateDAZeroANN_hiddenDim (nSensor K : ℕ) :
    (surrogateDAZeroANN nSensor K).hiddenDim = List.replicate 8 16 := by
  simp [surrogateDAZeroANN_def]

/-- Positive layer dimensions and $C^\infty$ smoothness of `surrogateDAZeroANN nSensor K` under
`Real.tanh` activation for any positive sensor count `0 < nSensor`. -/
theorem surrogateDAZeroANN_hasPosDims_and_contDiff {nSensor : ℕ} (hS : 0 < nSensor) (K : ℕ) :
    (surrogateDAZeroANN nSensor K).HasPosDims ∧
      ContDiff ℝ ⊤ ((surrogateDAZeroANN nSensor K).realize Real.tanh) :=
  ⟨uniformHiddenANN_hasPosDims (by positivity) (by omega) (by omega),
   (surrogateDAZeroANN nSensor K).contDiff_realize_tanh⟩

/-- Tsunami wave-height surrogate prediction architecture with `162` inputs ($81$ two-channel
seabed sensors), `8` hidden layers of width `16`, and `1` scalar wave-height output. -/
def tsunamiSurrogateZeroANN : ANN := uniformHiddenANN 162 16 8 1

theorem tsunamiSurrogateZeroANN_def : tsunamiSurrogateZeroANN = uniformHiddenANN 162 16 8 1 := rfl

@[simp, grind =]
theorem tsunamiSurrogateZeroANN_inDim : tsunamiSurrogateZeroANN.inDim = 162 := rfl

@[simp, grind =]
theorem tsunamiSurrogateZeroANN_outDim : tsunamiSurrogateZeroANN.outDim = 1 := rfl

@[simp, grind =]
theorem tsunamiSurrogateZeroANN_hiddenLength : tsunamiSurrogateZeroANN.hiddenLength = 8 := by
  simp [tsunamiSurrogateZeroANN_def]

@[simp, grind =]
theorem tsunamiSurrogateZeroANN_hiddenDim :
    tsunamiSurrogateZeroANN.hiddenDim = List.replicate 8 16 := by
  simp [tsunamiSurrogateZeroANN_def]

/-- Positive layer dimensions and $C^\infty$ smoothness of `tsunamiSurrogateZeroANN` under
`Real.tanh` activation. -/
theorem tsunamiSurrogateZeroANN_hasPosDims_and_contDiff :
    tsunamiSurrogateZeroANN.HasPosDims ∧
      ContDiff ℝ ⊤ (tsunamiSurrogateZeroANN.realize Real.tanh) :=
  ⟨uniformHiddenANN_hasPosDims (by omega) (by omega) (by omega),
   tsunamiSurrogateZeroANN.contDiff_realize_tanh⟩

end UniformArchitecture

section TanhLipschitz

/-- Global 1-Lipschitz continuity of the hyperbolic tangent activation `Real.tanh : ℝ → ℝ`. -/
theorem lipschitzWith_one_tanh : LipschitzWith 1 Real.tanh := by
  have hderiv : ∀ x : ℝ, HasDerivAt Real.tanh ((Real.cosh x ^ 2)⁻¹) x := fun x ↦ by
    have hfun : Real.tanh = fun y : ℝ ↦ Real.sinh y / Real.cosh y :=
      funext Real.tanh_eq_sinh_div_cosh
    rw [hfun]
    have hdiv := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
    have hnum : (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2 =
        (Real.cosh x ^ 2)⁻¹ := by rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq, one_div]
    rwa [hnum] at hdiv
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hderiv x).differentiableAt) fun x ↦ ?_
  rw [(hderiv x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (sq_pos_of_pos (Real.cosh_pos x))),
    inv_le_one₀ (sq_pos_of_pos (Real.cosh_pos x))]
  nlinarith [Real.one_le_cosh x]

private lemma lipschitzWith_multidimAct {K : ℝ≥0} {a : ℝ → ℝ} (ha : LipschitzWith K a)
    {d : ℕ} : LipschitzWith K (multidimAct a (d := d)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_pi_le_iff (mul_nonneg K.coe_nonneg dist_nonneg)]
  intro i
  exact (ha.dist_le_mul (x i) (y i)).trans
    (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) K.coe_nonneg)

/-- Explicit supremum-norm Lipschitz bound `∑ i, ∑ j, ‖L.weight i j‖₊` of an `AffineLayer m n`. -/
noncomputable def affineLayerSupLipschitzBound {m n : ℕ} (L : AffineLayer m n) : ℝ≥0 :=
  ∑ i : Fin n, ∑ j : Fin m, ‖L.weight i j‖₊

/-- Every `AffineLayer.eval` is globally Lipschitz with constant `affineLayerSupLipschitzBound L`
on `(Fin m → ℝ) → (Fin n → ℝ)`. -/
theorem lipschitzWith_affineLayer_eval {m n : ℕ} (L : AffineLayer m n) :
    LipschitzWith (affineLayerSupLipschitzBound L) L.eval := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_pi_le_iff (mul_nonneg (affineLayerSupLipschitzBound L).coe_nonneg dist_nonneg)]
  intro i
  have hsub : L.eval x i - L.eval y i = ∑ j : Fin m, L.weight i j * (x j - y j) := by
    simp only [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, add_sub_add_right_eq_sub,
      ← Finset.sum_sub_distrib, ← mul_sub]
  rw [Real.dist_eq, hsub]
  calc |∑ j : Fin m, L.weight i j * (x j - y j)|
      ≤ ∑ j : Fin m, |L.weight i j * (x j - y j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin m, |L.weight i j| * dist x y := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, ← Real.dist_eq]
        exact mul_le_mul_of_nonneg_left (dist_le_pi_dist x y j) (abs_nonneg _)
    _ = (∑ j : Fin m, |L.weight i j|) * dist x y := (Finset.sum_mul _ _ _).symm
    _ ≤ (affineLayerSupLipschitzBound L : ℝ) * dist x y := by
        refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
        rw [affineLayerSupLipschitzBound, NNReal.coe_sum]
        have hle : ∑ j : Fin m, (‖L.weight i j‖₊ : ℝ) ≤
            ∑ i' : Fin n, ∑ j : Fin m, (‖L.weight i' j‖₊ : ℝ) :=
          Finset.single_le_sum
            (f := fun i' : Fin n ↦ ∑ j : Fin m, (‖L.weight i' j‖₊ : ℝ))
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _) (Finset.mem_univ i)
        simpa only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using hle

/-- Explicit `NNReal` Lipschitz constant of an `ANNChain` under 1-Lipschitz activation such as
`Real.tanh`, given by the product of `affineLayerSupLipschitzBound` across all layers. -/
noncomputable def annChainTanhLipschitzBound {m n : ℕ} : ANNChain m n → ℝ≥0
  | .single L => affineLayerSupLipschitzBound L
  | .cons head tail => annChainTanhLipschitzBound tail * affineLayerSupLipschitzBound head

/-- Explicit `NNReal` Lipschitz constant of an `ANN` under `Real.tanh` activation. -/
noncomputable def annTanhLipschitzBound (Φ : ANN) : ℝ≥0 := annChainTanhLipschitzBound Φ.chain

theorem annTanhLipschitzBound_def (Φ : ANN) :
    annTanhLipschitzBound Φ = annChainTanhLipschitzBound Φ.chain := rfl

@[simp, grind =]
theorem annTanhLipschitzBound_single {m n : ℕ} (L : AffineLayer m n) :
    annTanhLipschitzBound (ANN.single L) = affineLayerSupLipschitzBound L := rfl

private lemma annChain_lipschitzWith_realize_of_one {m n : ℕ} (c : ANNChain m n)
    {a : ℝ → ℝ} (ha : LipschitzWith 1 a) :
    LipschitzWith (annChainTanhLipschitzBound c) (c.realize a) := by
  induction c with
  | single L => exact lipschitzWith_affineLayer_eval L
  | cons head tail ih =>
    have hcomp := ih.comp
      ((lipschitzWith_multidimAct ha).comp (lipschitzWith_affineLayer_eval head))
    rw [one_mul] at hcomp
    exact hcomp

/-- Every `Real.tanh`-activated feedforward neural network `Φ : NeuralNetwork.ANN` defines a
globally Lipschitz map `Φ.realize Real.tanh` with explicit constant `annTanhLipschitzBound Φ`. -/
theorem lipschitzWith_ann_realize_tanh (Φ : ANN) :
    LipschitzWith (annTanhLipschitzBound Φ) (Φ.realize Real.tanh) :=
  annChain_lipschitzWith_realize_of_one Φ.chain lipschitzWith_one_tanh

end TanhLipschitz

end Papers.arxiv_2307_07178
