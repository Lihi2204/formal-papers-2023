module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swadesh Pal, Malay Banerjee, Roderick
   Melnik, "The Role of Soil Surface in a Sustainable Semiarid Ecosystem", arXiv:2311.01648
   (v1), https://arxiv.org/abs/2311.01648v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarStability
public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.Analysis.PDE.TuringInstability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Complex.Basic

/-!
# Definitions for the Semiarid Water-Plant-Herbivore Ecosystem Model

Core mathematical definitions for Swadesh Pal, Malay Banerjee, and Roderick Melnik,
*The Role of Soil Surface in a Sustainable Semiarid Ecosystem* (`arXiv:2311.01648v1`):
dimensional and non-dimensional reaction-advection-diffusion PDEs, non-dimensionalization
rescalings, equilibrium equations and closed-form steady states, Jacobian matrices, planar
Turing dispersion polynomials and critical water diffusivity, and three-species dispersion
matrices.

## Main declarations
* Partial differential equations and rescalings (`Methods`, `\ref{STMV}`, `\ref{NSTMV}`,
  `\ref{NDSTMV}`): `IsDimensionalWaterPlantSol`, `IsDimensionalEcosystemSol`,
  `IsNondimEcosystemSol`, `nondimAlpha`, `nondimAx`, `nondimAy`, `nondimBeta`, `nondimGamma`,
  `nondimDu`, `nondimDw`, `nondimH`, `nondimMu`, `nondimEta`, `rescaleU`, `rescaleV`, `rescaleW`.
* Steady states (`Methods`, `\ref{SEQ1}`, `\ref{SEQ}`): `IsWaterPlantEquilibrium`,
  `waterPlantEqZero`, `waterPlantEqUpper`, `waterPlantEqLower`, `IsEcosystemEquilibrium`,
  `ecosystemInteriorU`, `ecosystemInteriorV`, `ecosystemInteriorW`.
* Linearization and Turing dispersion (`Methods`, `\ref{SWPML}`): `waterPlantJacobian`,
  `waterPlantSwappedJacobian`, `waterPlantAdvDispMatrix`, `waterPlantDispB`, `waterPlantDispC`,
  `waterPlantDispRootPlus`, `waterPlantDispRootMinus`, `criticalWaterDiffusion`,
  `ecosystemJacobian`, `ecosystemDiffMatrix`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_01648

/-! ### 1. Dimensional and Non-Dimensional Reaction-Advection-Diffusion Systems -/

/-- Classical solution predicate for the dimensional two-species water-plant PDE (`\ref{STMV}`)
on `ℝ × ℝ × ℝ` with coordinates `(x, y, t)`:
`∂_t u = a₁ ∂_x u + k₁ - k₂ u - k₃ u v²` and
`∂_t v = d₂ (∂_{xx} v + ∂_{yy} v) + k₃ k₄ u v² - k₅ v`. -/
def IsDimensionalWaterPlantSol (a₁ d₂ k₁ k₂ k₃ k₄ k₅ : ℝ)
    (u v : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y t : ℝ,
    deriv (fun s ↦ u x y s) t =
      a₁ * deriv (fun ξ ↦ u ξ y t) x + k₁ - k₂ * u x y t - k₃ * u x y t * (v x y t) ^ 2 ∧
    deriv (fun s ↦ v x y s) t =
      d₂ * (deriv (fun ξ ↦ deriv (fun ζ ↦ v ζ y t) ξ) x +
            deriv (fun η ↦ deriv (fun ζ ↦ v x ζ t) η) y) +
      k₃ * k₄ * u x y t * (v x y t) ^ 2 - k₅ * v x y t

@[simp]
theorem isDimensionalWaterPlantSol_def (a₁ d₂ k₁ k₂ k₃ k₄ k₅ : ℝ)
    (u v : ℝ → ℝ → ℝ → ℝ) :
    IsDimensionalWaterPlantSol a₁ d₂ k₁ k₂ k₃ k₄ k₅ u v =
      ∀ x y t : ℝ,
        deriv (fun s ↦ u x y s) t =
          a₁ * deriv (fun ξ ↦ u ξ y t) x + k₁ - k₂ * u x y t - k₃ * u x y t * (v x y t) ^ 2 ∧
        deriv (fun s ↦ v x y s) t =
          d₂ * (deriv (fun ξ ↦ deriv (fun ζ ↦ v ζ y t) ξ) x +
                deriv (fun η ↦ deriv (fun ζ ↦ v x ζ t) η) y) +
          k₃ * k₄ * u x y t * (v x y t) ^ 2 - k₅ * v x y t := rfl

/-- Classical solution predicate for the dimensional three-species water-plant-herbivore PDE
(`\ref{NSTMV}`) on `ℝ × ℝ × ℝ` with coordinates `(x, y, t)` and Holling type II grazing. -/
def IsDimensionalEcosystemSol (d₁ d₂ d₃ a₁ a₂ k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ : ℝ)
    (u v w : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y t : ℝ,
    v x y t + k₇ ≠ 0 ∧
    deriv (fun s ↦ u x y s) t =
      d₁ * (deriv (fun ξ ↦ deriv (fun ζ ↦ u ζ y t) ξ) x +
            deriv (fun η ↦ deriv (fun ζ ↦ u x ζ t) η) y) +
      a₁ * deriv (fun ξ ↦ u ξ y t) x + a₂ * deriv (fun η ↦ u x η t) y +
      k₁ - k₂ * u x y t - k₃ * u x y t * (v x y t) ^ 2 ∧
    deriv (fun s ↦ v x y s) t =
      d₂ * (deriv (fun ξ ↦ deriv (fun ζ ↦ v ζ y t) ξ) x +
            deriv (fun η ↦ deriv (fun ζ ↦ v x ζ t) η) y) +
      k₃ * k₄ * u x y t * (v x y t) ^ 2 - k₅ * v x y t -
      k₆ * v x y t * w x y t / (v x y t + k₇) ∧
    deriv (fun s ↦ w x y s) t =
      d₃ * (deriv (fun ξ ↦ deriv (fun ζ ↦ w ζ y t) ξ) x +
            deriv (fun η ↦ deriv (fun ζ ↦ w x ζ t) η) y) +
      k₈ * k₆ * v x y t * w x y t / (v x y t + k₇) - k₉ * w x y t

@[simp]
theorem isDimensionalEcosystemSol_def (d₁ d₂ d₃ a₁ a₂ k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ : ℝ)
    (u v w : ℝ → ℝ → ℝ → ℝ) :
    IsDimensionalEcosystemSol d₁ d₂ d₃ a₁ a₂ k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ u v w =
      ∀ x y t : ℝ,
        v x y t + k₇ ≠ 0 ∧
        deriv (fun s ↦ u x y s) t =
          d₁ * (deriv (fun ξ ↦ deriv (fun ζ ↦ u ζ y t) ξ) x +
                deriv (fun η ↦ deriv (fun ζ ↦ u x ζ t) η) y) +
          a₁ * deriv (fun ξ ↦ u ξ y t) x + a₂ * deriv (fun η ↦ u x η t) y +
          k₁ - k₂ * u x y t - k₃ * u x y t * (v x y t) ^ 2 ∧
        deriv (fun s ↦ v x y s) t =
          d₂ * (deriv (fun ξ ↦ deriv (fun ζ ↦ v ζ y t) ξ) x +
                deriv (fun η ↦ deriv (fun ζ ↦ v x ζ t) η) y) +
          k₃ * k₄ * u x y t * (v x y t) ^ 2 - k₅ * v x y t -
          k₆ * v x y t * w x y t / (v x y t + k₇) ∧
        deriv (fun s ↦ w x y s) t =
          d₃ * (deriv (fun ξ ↦ deriv (fun ζ ↦ w ζ y t) ξ) x +
                deriv (fun η ↦ deriv (fun ζ ↦ w x ζ t) η) y) +
          k₈ * k₆ * v x y t * w x y t / (v x y t + k₇) - k₉ * w x y t := rfl

/-- Classical solution predicate for the non-dimensional three-species water-plant-herbivore PDE
(`\ref{NDSTMV}`) on `ℝ × ℝ × ℝ` with coordinates `(x, y, t)`. -/
def IsNondimEcosystemSol (du dw ax ay α β γ h μ η : ℝ)
    (u v w : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y t : ℝ,
    v x y t + h ≠ 0 ∧
    deriv (fun s ↦ u x y s) t =
      du * (deriv (fun ξ ↦ deriv (fun ζ ↦ u ζ y t) ξ) x +
            deriv (fun η ↦ deriv (fun ζ ↦ u x ζ t) η) y) +
      ax * deriv (fun ξ ↦ u ξ y t) x + ay * deriv (fun η ↦ u x η t) y +
      α - u x y t - u x y t * (v x y t) ^ 2 ∧
    deriv (fun s ↦ v x y s) t =
      (deriv (fun ξ ↦ deriv (fun ζ ↦ v ζ y t) ξ) x +
       deriv (fun η ↦ deriv (fun ζ ↦ v x ζ t) η) y) +
      u x y t * (v x y t) ^ 2 - β * v x y t -
      γ * v x y t * w x y t / (v x y t + h) ∧
    deriv (fun s ↦ w x y s) t =
      dw * (deriv (fun ξ ↦ deriv (fun ζ ↦ w ζ y t) ξ) x +
            deriv (fun η ↦ deriv (fun ζ ↦ w x ζ t) η) y) +
      μ * γ * v x y t * w x y t / (v x y t + h) - η * w x y t

@[simp]
theorem isNondimEcosystemSol_def (du dw ax ay α β γ h μ η : ℝ)
    (u v w : ℝ → ℝ → ℝ → ℝ) :
    IsNondimEcosystemSol du dw ax ay α β γ h μ η u v w =
      ∀ x y t : ℝ,
        v x y t + h ≠ 0 ∧
        deriv (fun s ↦ u x y s) t =
          du * (deriv (fun ξ ↦ deriv (fun ζ ↦ u ζ y t) ξ) x +
                deriv (fun η ↦ deriv (fun ζ ↦ u x ζ t) η) y) +
          ax * deriv (fun ξ ↦ u ξ y t) x + ay * deriv (fun η ↦ u x η t) y +
          α - u x y t - u x y t * (v x y t) ^ 2 ∧
        deriv (fun s ↦ v x y s) t =
          (deriv (fun ξ ↦ deriv (fun ζ ↦ v ζ y t) ξ) x +
           deriv (fun η ↦ deriv (fun ζ ↦ v x ζ t) η) y) +
          u x y t * (v x y t) ^ 2 - β * v x y t -
          γ * v x y t * w x y t / (v x y t + h) ∧
        deriv (fun s ↦ w x y s) t =
          dw * (deriv (fun ξ ↦ deriv (fun ζ ↦ w ζ y t) ξ) x +
                deriv (fun η ↦ deriv (fun ζ ↦ w x ζ t) η) y) +
          μ * γ * v x y t * w x y t / (v x y t + h) - η * w x y t := rfl

/-! ### 2. Non-Dimensionalization Parameter & Field Maps -/

/-- Non-dimensional rainfall parameter `α = k₁ k₄ √(k₃ / k₂³)`. -/
def nondimAlpha (k₁ k₂ k₃ k₄ : ℝ) : ℝ := k₁ * k₄ * Real.sqrt (k₃ / k₂ ^ 3)

@[simp]
theorem nondimAlpha_def (k₁ k₂ k₃ k₄ : ℝ) :
    nondimAlpha k₁ k₂ k₃ k₄ = k₁ * k₄ * Real.sqrt (k₃ / k₂ ^ 3) := rfl

/-- Non-dimensional downhill water flow speed in `x`: `a_x = a₁ / √(k₂ d₂)`. -/
def nondimAx (a₁ k₂ d₂ : ℝ) : ℝ := a₁ / Real.sqrt (k₂ * d₂)

@[simp]
theorem nondimAx_def (a₁ k₂ d₂ : ℝ) :
    nondimAx a₁ k₂ d₂ = a₁ / Real.sqrt (k₂ * d₂) := rfl

/-- Non-dimensional downhill water flow speed in `y`: `a_y = a₂ / √(k₂ d₂)`. -/
def nondimAy (a₂ k₂ d₂ : ℝ) : ℝ := a₂ / Real.sqrt (k₂ * d₂)

@[simp]
theorem nondimAy_def (a₂ k₂ d₂ : ℝ) :
    nondimAy a₂ k₂ d₂ = a₂ / Real.sqrt (k₂ * d₂) := rfl

/-- Non-dimensional plant mortality rate `β = k₅ / k₂`. -/
def nondimBeta (k₅ k₂ : ℝ) : ℝ := k₅ / k₂

@[simp]
theorem nondimBeta_def (k₅ k₂ : ℝ) : nondimBeta k₅ k₂ = k₅ / k₂ := rfl

/-- Non-dimensional herbivore grazing rate `γ = k₆ / k₂`. -/
def nondimGamma (k₆ k₂ : ℝ) : ℝ := k₆ / k₂

@[simp]
theorem nondimGamma_def (k₆ k₂ : ℝ) : nondimGamma k₆ k₂ = k₆ / k₂ := rfl

/-- Non-dimensional groundwater diffusivity `d_u = d₁ / d₂`. -/
def nondimDu (d₁ d₂ : ℝ) : ℝ := d₁ / d₂

@[simp]
theorem nondimDu_def (d₁ d₂ : ℝ) : nondimDu d₁ d₂ = d₁ / d₂ := rfl

/-- Non-dimensional herbivore diffusivity `d_w = d₃ / d₂`. -/
def nondimDw (d₃ d₂ : ℝ) : ℝ := d₃ / d₂

@[simp]
theorem nondimDw_def (d₃ d₂ : ℝ) : nondimDw d₃ d₂ = d₃ / d₂ := rfl

/-- Non-dimensional half-saturation constant `h = k₇ √(k₃ / k₂)`. -/
def nondimH (k₇ k₂ k₃ : ℝ) : ℝ := k₇ * Real.sqrt (k₃ / k₂)

@[simp]
theorem nondimH_def (k₇ k₂ k₃ : ℝ) :
    nondimH k₇ k₂ k₃ = k₇ * Real.sqrt (k₃ / k₂) := rfl

/-- Non-dimensional biomass conversion efficiency `μ = k₈`. -/
def nondimMu (k₈ : ℝ) : ℝ := k₈

@[simp]
theorem nondimMu_def (k₈ : ℝ) : nondimMu k₈ = k₈ := rfl

/-- Non-dimensional herbivore mortality rate `η = k₉ / k₂`. -/
def nondimEta (k₉ k₂ : ℝ) : ℝ := k₉ / k₂

@[simp]
theorem nondimEta_def (k₉ k₂ : ℝ) : nondimEta k₉ k₂ = k₉ / k₂ := rfl

/-- Rescaled water density `ũ(x̃, ỹ, t̃) = u(x̃ √(d₂/k₂), ỹ √(d₂/k₂), t̃ / k₂) k₄ √(k₃ / k₂)`. -/
def rescaleU (d₂ k₂ k₃ k₄ : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  u (x * Real.sqrt (d₂ / k₂)) (y * Real.sqrt (d₂ / k₂)) (t / k₂) * k₄ * Real.sqrt (k₃ / k₂)

@[simp]
theorem rescaleU_apply (d₂ k₂ k₃ k₄ : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    rescaleU d₂ k₂ k₃ k₄ u x y t =
      u (x * Real.sqrt (d₂ / k₂)) (y * Real.sqrt (d₂ / k₂)) (t / k₂) * k₄ * Real.sqrt (k₃ / k₂) :=
  rfl

/-- Rescaled plant density `ṽ(x̃, ỹ, t̃) = v(x̃ √(d₂/k₂), ỹ √(d₂/k₂), t̃ / k₂) √(k₃ / k₂)`. -/
def rescaleV (d₂ k₂ k₃ : ℝ) (v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  v (x * Real.sqrt (d₂ / k₂)) (y * Real.sqrt (d₂ / k₂)) (t / k₂) * Real.sqrt (k₃ / k₂)

@[simp]
theorem rescaleV_apply (d₂ k₂ k₃ : ℝ) (v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    rescaleV d₂ k₂ k₃ v x y t =
      v (x * Real.sqrt (d₂ / k₂)) (y * Real.sqrt (d₂ / k₂)) (t / k₂) *
        Real.sqrt (k₃ / k₂) := rfl

/-- Rescaled herbivore density
`w̃(x̃, ỹ, t̃) = w(x̃ √(d₂/k₂), ỹ √(d₂/k₂), t̃ / k₂) √(k₃ / k₂)`. -/
def rescaleW (d₂ k₂ k₃ : ℝ) (w : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  w (x * Real.sqrt (d₂ / k₂)) (y * Real.sqrt (d₂ / k₂)) (t / k₂) * Real.sqrt (k₃ / k₂)

@[simp]
theorem rescaleW_apply (d₂ k₂ k₃ : ℝ) (w : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    rescaleW d₂ k₂ k₃ w x y t =
      w (x * Real.sqrt (d₂ / k₂)) (y * Real.sqrt (d₂ / k₂)) (t / k₂) *
        Real.sqrt (k₃ / k₂) := rfl

/-! ### 3. Steady-State Equations and Explicit Equilibrium Formulas -/

/-- Homogeneous equilibrium equations (`\ref{SEQ1}`) for the two-species water-plant model:
`α - u - u v² = 0` and `u v² - β v = 0`. -/
def IsWaterPlantEquilibrium (α β u v : ℝ) : Prop :=
  α - u - u * v ^ 2 = 0 ∧ u * v ^ 2 - β * v = 0

@[simp]
theorem isWaterPlantEquilibrium_def (α β u v : ℝ) :
    IsWaterPlantEquilibrium α β u v = (α - u - u * v ^ 2 = 0 ∧ u * v ^ 2 - β * v = 0) := rfl

/-- Bare water-only equilibrium `(u₀, v₀) = (α, 0)`. -/
def waterPlantEqZero (α : ℝ) : ℝ × ℝ := (α, 0)

@[simp]
theorem waterPlantEqZero_def (α : ℝ) : waterPlantEqZero α = (α, 0) := rfl

/-- Upper vegetated equilibrium `(u₁, v₁)` for `α > 2β`:
`u₁ = (α - √(α² - 4β²)) / 2`, `v₁ = 2β / (α - √(α² - 4β²))`. -/
def waterPlantEqUpper (α β : ℝ) : ℝ × ℝ :=
  ((α - Real.sqrt (α ^ 2 - 4 * β ^ 2)) / 2, 2 * β / (α - Real.sqrt (α ^ 2 - 4 * β ^ 2)))

@[simp]
theorem waterPlantEqUpper_def (α β : ℝ) :
    waterPlantEqUpper α β =
      ((α - Real.sqrt (α ^ 2 - 4 * β ^ 2)) / 2, 2 * β / (α - Real.sqrt (α ^ 2 - 4 * β ^ 2))) :=
  rfl

/-- Lower vegetated equilibrium `(u₂, v₂)` for `α > 2β`:
`u₂ = (α + √(α² - 4β²)) / 2`, `v₂ = 2β / (α + √(α² - 4β²))`. -/
def waterPlantEqLower (α β : ℝ) : ℝ × ℝ :=
  ((α + Real.sqrt (α ^ 2 - 4 * β ^ 2)) / 2, 2 * β / (α + Real.sqrt (α ^ 2 - 4 * β ^ 2)))

@[simp]
theorem waterPlantEqLower_def (α β : ℝ) :
    waterPlantEqLower α β =
      ((α + Real.sqrt (α ^ 2 - 4 * β ^ 2)) / 2, 2 * β / (α + Real.sqrt (α ^ 2 - 4 * β ^ 2))) :=
  rfl

/-- Homogeneous equilibrium equations (`\ref{SEQ}`) for the three-species
water-plant-herbivore model (`v + h ≠ 0`). -/
def IsEcosystemEquilibrium (α β γ h μ η u v w : ℝ) : Prop :=
  v + h ≠ 0 ∧
  α - u - u * v ^ 2 = 0 ∧
  u * v ^ 2 - β * v - γ * v * w / (v + h) = 0 ∧
  μ * γ * v * w / (v + h) - η * w = 0

@[simp]
theorem isEcosystemEquilibrium_def (α β γ h μ η u v w : ℝ) :
    IsEcosystemEquilibrium α β γ h μ η u v w =
      (v + h ≠ 0 ∧
       α - u - u * v ^ 2 = 0 ∧
       u * v ^ 2 - β * v - γ * v * w / (v + h) = 0 ∧
       μ * γ * v * w / (v + h) - η * w = 0) := rfl

/-- Coexisting interior water density `u_* = α (μ γ - η)² / (h² η² + (μ γ - η)²)`. -/
def ecosystemInteriorU (α γ h μ η : ℝ) : ℝ :=
  α * (μ * γ - η) ^ 2 / (h ^ 2 * η ^ 2 + (μ * γ - η) ^ 2)

@[simp]
theorem ecosystemInteriorU_def (α γ h μ η : ℝ) :
    ecosystemInteriorU α γ h μ η =
      α * (μ * γ - η) ^ 2 / (h ^ 2 * η ^ 2 + (μ * γ - η) ^ 2) := rfl

/-- Coexisting interior plant density `v_* = h η / (μ γ - η)`. -/
def ecosystemInteriorV (γ h μ η : ℝ) : ℝ := h * η / (μ * γ - η)

@[simp]
theorem ecosystemInteriorV_def (γ h μ η : ℝ) :
    ecosystemInteriorV γ h μ η = h * η / (μ * γ - η) := rfl

/-- Coexisting interior herbivore density `w_* = μ (α - u_* - β v_*) / η`. -/
def ecosystemInteriorW (α β γ h μ η : ℝ) : ℝ :=
  μ * (α - ecosystemInteriorU α γ h μ η - β * ecosystemInteriorV γ h μ η) / η

@[simp]
theorem ecosystemInteriorW_def (α β γ h μ η : ℝ) :
    ecosystemInteriorW α β γ h μ η =
      μ * (α - ecosystemInteriorU α γ h μ η - β * ecosystemInteriorV γ h μ η) / η := rfl

/-! ### 4. Jacobian Matrices, Turing Dispersion, and Critical Water Diffusivity -/

/-- Jacobian matrix of the two-species water-plant ODE at `(u, v)`:
`![![-1 - v², -2 u v], ![v², 2 u v - β]]`. -/
def waterPlantJacobian (β u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![-1 - v ^ 2, -2 * u * v], ![v ^ 2, 2 * u * v - β]]

@[simp]
theorem waterPlantJacobian_apply (β u v : ℝ) :
    waterPlantJacobian β u v = ![![-1 - v ^ 2, -2 * u * v], ![v ^ 2, 2 * u * v - β]] := rfl

/-- Coordinate-swapped `(v, u)` Jacobian matching the `diag(1, d_u)` convention of
`TauCeti.PDE.IsTuringUnstable`. -/
def waterPlantSwappedJacobian (β u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![2 * u * v - β, v ^ 2], ![-2 * u * v, -1 - v ^ 2]]

@[simp]
theorem waterPlantSwappedJacobian_apply (β u v : ℝ) :
    waterPlantSwappedJacobian β u v = ![![2 * u * v - β, v ^ 2], ![-2 * u * v, -1 - v ^ 2]] := rfl

/-- Linearized Fourier perturbation matrix (`\ref{SWPML}`) for the two-species water-plant PDE
with wavevector `(l, m)`, advection `(a_x, a_y)`, and water diffusion `d_u`. -/
def waterPlantAdvDispMatrix (β du ax ay u v l m : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![((-1 - v ^ 2 - du * (l ^ 2 + m ^ 2) : ℝ) : ℂ) +
        Complex.I * ((l * ax + m * ay : ℝ) : ℂ),
      ((-2 * u * v : ℝ) : ℂ)],
    ![((v ^ 2 : ℝ) : ℂ),
      ((2 * u * v - β - (l ^ 2 + m ^ 2) : ℝ) : ℂ)]]

@[simp]
theorem waterPlantAdvDispMatrix_apply (β du ax ay u v l m : ℝ) :
    waterPlantAdvDispMatrix β du ax ay u v l m =
      ![![((-1 - v ^ 2 - du * (l ^ 2 + m ^ 2) : ℝ) : ℂ) +
            Complex.I * ((l * ax + m * ay : ℝ) : ℂ),
          ((-2 * u * v : ℝ) : ℂ)],
        ![((v ^ 2 : ℝ) : ℂ),
          ((2 * u * v - β - (l ^ 2 + m ^ 2) : ℝ) : ℂ)]] := rfl

/-- Trace term `B(k²) = a₁₁ + a₂₂ - k² (d_u + 1)` of the flat-ground dispersion polynomial. -/
def waterPlantDispB (a₁₁ a₂₂ du kSq : ℝ) : ℝ := a₁₁ + a₂₂ - kSq * (du + 1)

@[simp]
theorem waterPlantDispB_def (a₁₁ a₂₂ du kSq : ℝ) :
    waterPlantDispB a₁₁ a₂₂ du kSq = a₁₁ + a₂₂ - kSq * (du + 1) := rfl

/-- Constant term `C(k²) = d_u k⁴ - (d_u a₂₂ + a₁₁) k² + (a₁₁ a₂₂ - a₁₂ a₂₁)` of the
flat-ground dispersion polynomial. -/
def waterPlantDispC (a₁₁ a₁₂ a₂₁ a₂₂ du kSq : ℝ) : ℝ :=
  du * kSq ^ 2 - (du * a₂₂ + a₁₁) * kSq + (a₁₁ * a₂₂ - a₁₂ * a₂₁)

@[simp]
theorem waterPlantDispC_def (a₁₁ a₁₂ a₂₁ a₂₂ du kSq : ℝ) :
    waterPlantDispC a₁₁ a₁₂ a₂₁ a₂₂ du kSq =
      du * kSq ^ 2 - (du * a₂₂ + a₁₁) * kSq + (a₁₁ * a₂₂ - a₁₂ * a₂₁) := rfl

/-- Principal dispersion root `λ₊(k²) = (B(k²) + csqrtReal(B(k²)² - 4 C(k²))) / 2`. -/
def waterPlantDispRootPlus (a₁₁ a₁₂ a₂₁ a₂₂ du kSq : ℝ) : ℂ :=
  let b := waterPlantDispB a₁₁ a₂₂ du kSq
  let c := waterPlantDispC a₁₁ a₁₂ a₂₁ a₂₂ du kSq
  ((b : ℂ) + TauCeti.PDE.csqrtReal (b ^ 2 - 4 * c)) / 2

@[simp]
theorem waterPlantDispRootPlus_def (a₁₁ a₁₂ a₂₁ a₂₂ du kSq : ℝ) :
    waterPlantDispRootPlus a₁₁ a₁₂ a₂₁ a₂₂ du kSq =
      ((waterPlantDispB a₁₁ a₂₂ du kSq : ℂ) +
        TauCeti.PDE.csqrtReal ((waterPlantDispB a₁₁ a₂₂ du kSq) ^ 2 -
          4 * waterPlantDispC a₁₁ a₁₂ a₂₁ a₂₂ du kSq)) / 2 := rfl

/-- Secondary dispersion root `λ₋(k²) = (B(k²) - csqrtReal(B(k²)² - 4 C(k²))) / 2`. -/
def waterPlantDispRootMinus (a₁₁ a₁₂ a₂₁ a₂₂ du kSq : ℝ) : ℂ :=
  let b := waterPlantDispB a₁₁ a₂₂ du kSq
  let c := waterPlantDispC a₁₁ a₁₂ a₂₁ a₂₂ du kSq
  ((b : ℂ) - TauCeti.PDE.csqrtReal (b ^ 2 - 4 * c)) / 2

@[simp]
theorem waterPlantDispRootMinus_def (a₁₁ a₁₂ a₂₁ a₂₂ du kSq : ℝ) :
    waterPlantDispRootMinus a₁₁ a₁₂ a₂₁ a₂₂ du kSq =
      ((waterPlantDispB a₁₁ a₂₂ du kSq : ℂ) -
        TauCeti.PDE.csqrtReal ((waterPlantDispB a₁₁ a₂₂ du kSq) ^ 2 -
          4 * waterPlantDispC a₁₁ a₁₂ a₂₁ a₂₂ du kSq)) / 2 := rfl

/-- Critical water diffusion threshold `d_u^c` for stationary Turing instability on flat ground:
`((a₁₁ a₂₂ - 2 a₁₂ a₂₁) + √((a₁₁ a₂₂ - 2 a₁₂ a₂₁)² - a₁₁² a₂₂²)) / a₂₂²`. -/
def criticalWaterDiffusion (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) : ℝ :=
  ((a₁₁ * a₂₂ - 2 * a₁₂ * a₂₁) +
    Real.sqrt ((a₁₁ * a₂₂ - 2 * a₁₂ * a₂₁) ^ 2 - a₁₁ ^ 2 * a₂₂ ^ 2)) / a₂₂ ^ 2

@[simp]
theorem criticalWaterDiffusion_def (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    criticalWaterDiffusion a₁₁ a₁₂ a₂₁ a₂₂ =
      ((a₁₁ * a₂₂ - 2 * a₁₂ * a₂₁) +
        Real.sqrt ((a₁₁ * a₂₂ - 2 * a₁₂ * a₂₁) ^ 2 - a₁₁ ^ 2 * a₂₂ ^ 2)) / a₂₂ ^ 2 := rfl

/-- Jacobian matrix of the three-species water-plant-herbivore ODE at `(u, v, w)`. -/
def ecosystemJacobian (β γ h μ η u v w : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![-1 - v ^ 2, -2 * u * v, 0],
    ![v ^ 2, 2 * u * v - β - γ * h * w / (v + h) ^ 2, -γ * v / (v + h)],
    ![0, μ * γ * h * w / (v + h) ^ 2, μ * γ * v / (v + h) - η]]

@[simp]
theorem ecosystemJacobian_apply (β γ h μ η u v w : ℝ) :
    ecosystemJacobian β γ h μ η u v w =
      ![![-1 - v ^ 2, -2 * u * v, 0],
        ![v ^ 2, 2 * u * v - β - γ * h * w / (v + h) ^ 2, -γ * v / (v + h)],
        ![0, μ * γ * h * w / (v + h) ^ 2, μ * γ * v / (v + h) - η]] := rfl

/-- Flat-ground spatial dispersion matrix `J₃(u, v, w) - k² diag(d_u, 1, d_w)` for the
three-species water-plant-herbivore PDE at squared wavenumber `kSq = k²`. -/
def ecosystemDiffMatrix (β γ h μ η du dw u v w kSq : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ecosystemJacobian β γ h μ η u v w - kSq • Matrix.diagonal ![du, 1, dw]

@[simp]
theorem ecosystemDiffMatrix_apply (β γ h μ η du dw u v w kSq : ℝ) :
    ecosystemDiffMatrix β γ h μ η du dw u v w kSq =
      ecosystemJacobian β γ h μ η u v w - kSq • Matrix.diagonal ![du, 1, dw] := rfl

end Papers.arxiv_2311_01648
