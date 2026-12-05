module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio Bórquez, Byron Droguett, "Casimir
   effect of a rough membrane in 2+1 Horava-Lifshitz theory", arXiv:2312.01997 (v1),
   https://arxiv.org/abs/2312.01997, DOI: https://doi.org/10.1140/epjc/s10052-024-12420-6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Definitions for the Casimir Effect of a Rough Membrane in 2+1 Hořava–Lifshitz Theory

Shared mathematical definitions and basic API lemmas for the formalization of
Bórquez and Droguett, *Casimir effect of a rough membrane in 2+1 Horava-Lifshitz theory*
(`arXiv:2312.01997v1`, *Eur. Phys. J. C* 84, 62 (2024)).

## Main declarations
- Coordinate flattening `flattenMap`, `flattenInv`, pullback metric `roughMetricMatrix`,
  and exact coordinate Laplace–Beltrami formula `roughLaplaceBeltramiExpr`.
- Dimensionless perturbative potential `pertPotential`, simplified operator `pertLaplacianExpr`,
  Dirichlet modes `unpertEigenfunction`, and first-order shift `firstOrderShift`.
- Spectral Epstein-type zeta function `zetaPSeries`, meromorphic continuation `zetaPCont`,
  zero-temperature Casimir energy `casimirEnergyZeroT`, and closed-form `casimirEnergyClosedForm`.
- Infinite-length energy/force densities `casimirEnergyDensity`, `casimirForceDensityExact`,
  `casimirForceDensityPert`, and periodic cosine border `periodicRoughness` /
  `casimirForceDensityCos`.
- Finite-temperature Matsubara zeta function `zetaOSeries`, continuation `zetaOCont`,
  derivative `zetaODerivZero`, and thermal Casimir energy `casimirEnergyThermal`.

## Source correspondence
- `main.tex` (`arXiv:2312.01997v1`), Sections 2–4.

## Formalization notes
- `main.tex:334` states that periodicity of `h` implies the `cos(2mπ u)` Fourier integral in
  `pertEigenvalue` vanishes for all `m`; counterexample and sharp conditions are treated in
  `Geometry.lean` and `Papers/arxiv_2312_01997/README.md`.
-/

noncomputable section
public section

namespace Papers.arxiv_2312_01997

open scoped Real

/-! ## Section 2: Flattening Coordinates, Metric, and Perturbative Spectrum -/

/-- Flattening coordinate transformation `(x, ρ) ↦ (x, ρ * (1 + h(x) / a))` mapping the
flat strip `[0, L] × [0, a]` onto the rough membrane region `0 ≤ y ≤ a + h(x)`. -/
def flattenMap (a : ℝ) (h : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[p 0, p 1 * (1 + h (p 0) / a)]

theorem flattenMap_def (a : ℝ) (h : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    flattenMap a h p = !₂[p 0, p 1 * (1 + h (p 0) / a)] := by
  rw [flattenMap]

@[simp]
theorem flattenMap_apply_zero (a : ℝ) (h : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    flattenMap a h p 0 = p 0 := by
  rw [flattenMap]; rfl

@[simp]
theorem flattenMap_apply_one (a : ℝ) (h : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    flattenMap a h p 1 = p 1 * (1 + h (p 0) / a) := by
  rw [flattenMap]; rfl

/-- Inverse coordinate map `(x, y) ↦ (x, a * y / (a + h(x)))` of `flattenMap`. -/
def flattenInv (a : ℝ) (h : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[q 0, a * q 1 / (a + h (q 0))]

theorem flattenInv_def (a : ℝ) (h : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    flattenInv a h q = !₂[q 0, a * q 1 / (a + h (q 0))] := by
  rw [flattenInv]

@[simp]
theorem flattenInv_apply_zero (a : ℝ) (h : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    flattenInv a h q 0 = q 0 := by
  rw [flattenInv]; rfl

@[simp]
theorem flattenInv_apply_one (a : ℝ) (h : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    flattenInv a h q 1 = a * q 1 / (a + h (q 0)) := by
  rw [flattenInv]; rfl

/-- Pullback spatial metric matrix `g_ij(x, ρ)` in the flattened coordinates `(x, ρ)`. -/
def roughMetricMatrix (a : ℝ) (h : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 + (deriv h (p 0) * p 1 / a) ^ 2
    | 0, 1 => (1 + h (p 0) / a) * (deriv h (p 0) * p 1 / a)
    | 1, 0 => (1 + h (p 0) / a) * (deriv h (p 0) * p 1 / a)
    | 1, 1 => (1 + h (p 0) / a) ^ 2

theorem roughMetricMatrix_def (a : ℝ) (h : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    roughMetricMatrix a h p =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 1 + (deriv h (p 0) * p 1 / a) ^ 2
        | 0, 1 => (1 + h (p 0) / a) * (deriv h (p 0) * p 1 / a)
        | 1, 0 => (1 + h (p 0) / a) * (deriv h (p 0) * p 1 / a)
        | 1, 1 => (1 + h (p 0) / a) ^ 2 := by
  rw [roughMetricMatrix]; rfl

@[simp]
theorem roughMetricMatrix_zero_zero (a : ℝ) (h : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    roughMetricMatrix a h p 0 0 = 1 + (deriv h (p 0) * p 1 / a) ^ 2 := by
  rw [roughMetricMatrix]; rfl

@[simp]
theorem roughMetricMatrix_zero_one (a : ℝ) (h : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    roughMetricMatrix a h p 0 1 = (1 + h (p 0) / a) * (deriv h (p 0) * p 1 / a) := by
  rw [roughMetricMatrix]; rfl

@[simp]
theorem roughMetricMatrix_one_zero (a : ℝ) (h : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    roughMetricMatrix a h p 1 0 = (1 + h (p 0) / a) * (deriv h (p 0) * p 1 / a) := by
  rw [roughMetricMatrix]; rfl

@[simp]
theorem roughMetricMatrix_one_one (a : ℝ) (h : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    roughMetricMatrix a h p 1 1 = (1 + h (p 0) / a) ^ 2 := by
  rw [roughMetricMatrix]; rfl

/-- Explicit inverse metric matrix `g^{ij}(x, ρ)` of `roughMetricMatrix`. -/
def roughMetricInv (a : ℝ) (h : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => -(p 1 * deriv h (p 0)) / (a + h (p 0))
    | 1, 0 => -(p 1 * deriv h (p 0)) / (a + h (p 0))
    | 1, 1 => (a ^ 2 + (p 1 * deriv h (p 0)) ^ 2) / (a + h (p 0)) ^ 2

theorem roughMetricInv_def (a : ℝ) (h : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    roughMetricInv a h p =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 1
        | 0, 1 => -(p 1 * deriv h (p 0)) / (a + h (p 0))
        | 1, 0 => -(p 1 * deriv h (p 0)) / (a + h (p 0))
        | 1, 1 => (a ^ 2 + (p 1 * deriv h (p 0)) ^ 2) / (a + h (p 0)) ^ 2 := by
  rw [roughMetricInv]; rfl

@[simp]
theorem roughMetricInv_zero_zero (a : ℝ) (h : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    roughMetricInv a h p 0 0 = 1 := by
  rw [roughMetricInv]; rfl

@[simp]
theorem roughMetricInv_zero_one (a : ℝ) (h : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    roughMetricInv a h p 0 1 = -(p 1 * deriv h (p 0)) / (a + h (p 0)) := by
  rw [roughMetricInv]; rfl

@[simp]
theorem roughMetricInv_one_zero (a : ℝ) (h : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    roughMetricInv a h p 1 0 = -(p 1 * deriv h (p 0)) / (a + h (p 0)) := by
  rw [roughMetricInv]; rfl

@[simp]
theorem roughMetricInv_one_one (a : ℝ) (h : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    roughMetricInv a h p 1 1 = (a ^ 2 + (p 1 * deriv h (p 0)) ^ 2) / (a + h (p 0)) ^ 2 := by
  rw [roughMetricInv]; rfl

/-- First partial derivative `∂_i φ(p)` on `EuclideanSpace ℝ (Fin 2)`. -/
def partialDeriv (i : Fin 2) (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ φ p (EuclideanSpace.single i 1)

theorem partialDeriv_def (i : Fin 2) (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv i φ p = fderiv ℝ φ p (EuclideanSpace.single i 1) := by
  rw [partialDeriv]

/-- Second partial derivative `∂_i ∂_j φ(p)` on `EuclideanSpace ℝ (Fin 2)`. -/
def secondPartialDeriv (i j : Fin 2) (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ (fun z ↦ partialDeriv j φ z) p (EuclideanSpace.single i 1)

theorem secondPartialDeriv_def (i j : Fin 2) (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    secondPartialDeriv i j φ p =
      fderiv ℝ (fun z ↦ partialDeriv j φ z) p (EuclideanSpace.single i 1) := by
  rw [secondPartialDeriv]

/-- Explicit coordinate formula for the Laplace–Beltrami operator `Δ` in `(x, ρ)` coordinates. -/
def roughLaplaceBeltramiExpr (a : ℝ) (h : ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  secondPartialDeriv 0 0 φ p +
    ((a ^ 2 + (p 1 * deriv h (p 0)) ^ 2) / (a + h (p 0)) ^ 2) *
      secondPartialDeriv 1 1 φ p -
    (2 * p 1 * deriv h (p 0) / (a + h (p 0))) * secondPartialDeriv 0 1 φ p +
    (-(p 1 * deriv (deriv h) (p 0) / (a + h (p 0))) +
      2 * p 1 * deriv h (p 0) ^ 2 / (a + h (p 0)) ^ 2) * partialDeriv 1 φ p

theorem roughLaplaceBeltramiExpr_def (a : ℝ) (h : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    roughLaplaceBeltramiExpr a h φ p =
      secondPartialDeriv 0 0 φ p +
        ((a ^ 2 + (p 1 * deriv h (p 0)) ^ 2) / (a + h (p 0)) ^ 2) *
          secondPartialDeriv 1 1 φ p -
        (2 * p 1 * deriv h (p 0) / (a + h (p 0))) * secondPartialDeriv 0 1 φ p +
        (-(p 1 * deriv (deriv h) (p 0) / (a + h (p 0))) +
          2 * p 1 * deriv h (p 0) ^ 2 / (a + h (p 0)) ^ 2) * partialDeriv 1 φ p := by
  rw [roughLaplaceBeltramiExpr]

/-- Iterated spatial anisotropic Hořava–Lifshitz operator `(-1)^z l^{2(z-1)} Δ^z` for integer
scaling factor `z ≥ 1`. -/
def anisotropicSpatialOp {X : Type*} (l : ℝ) (z : ℕ) (lap : (X → ℝ) → (X → ℝ))
    (φ : X → ℝ) (x : X) : ℝ :=
  (-1 : ℝ) ^ z * l ^ (2 * (z - 1)) * (lap^[z] φ x)

theorem anisotropicSpatialOp_def {X : Type*} (l : ℝ) (z : ℕ) (lap : (X → ℝ) → (X → ℝ))
    (φ : X → ℝ) (x : X) :
    anisotropicSpatialOp l z lap φ x = (-1 : ℝ) ^ z * l ^ (2 * (z - 1)) * (lap^[z] φ x) := by
  rw [anisotropicSpatialOp]

/-- Rescaled roughness profile `h̃(u) = h(u * L)` in dimensionless coordinates `(u, v)`. -/
def rescaledRoughness (L : ℝ) (h : ℝ → ℝ) (u : ℝ) : ℝ :=
  h (u * L)

@[simp]
theorem rescaledRoughness_apply (L : ℝ) (h : ℝ → ℝ) (u : ℝ) :
    rescaledRoughness L h u = h (u * L) := by
  rw [rescaledRoughness]

/-- Perturbative potential `M(u) = a⁻² (2 h̃(u)/a - 3 (h̃(u)/a)²)` in dimensionless variable
`u ∈ [0, 1]`. -/
def pertPotential (a L : ℝ) (h : ℝ → ℝ) (u : ℝ) : ℝ :=
  (1 / a ^ 2) * (2 * rescaledRoughness L h u / a - 3 * (rescaledRoughness L h u / a) ^ 2)

theorem pertPotential_def (a L : ℝ) (h : ℝ → ℝ) (u : ℝ) :
    pertPotential a L h u =
      (1 / a ^ 2) *
        (2 * rescaledRoughness L h u / a - 3 * (rescaledRoughness L h u / a) ^ 2) := by
  rw [pertPotential]

/-- Simplified second-order perturbative Laplacian in dimensionless coordinates `(u, v)`. -/
def pertLaplacianExpr (a L : ℝ) (h : ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / L ^ 2) * secondPartialDeriv 0 0 ψ p +
    (1 / a ^ 2 - pertPotential a L h (p 0)) * secondPartialDeriv 1 1 ψ p

theorem pertLaplacianExpr_def (a L : ℝ) (h : ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    pertLaplacianExpr a L h ψ p =
      (1 / L ^ 2) * secondPartialDeriv 0 0 ψ p +
        (1 / a ^ 2 - pertPotential a L h (p 0)) * secondPartialDeriv 1 1 ψ p := by
  rw [pertLaplacianExpr]

/-- Unperturbed dimensionless Laplacian `L⁻² ∂_u² + a⁻² ∂_v²`. -/
def unpertLaplacianExpr (a L : ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / L ^ 2) * secondPartialDeriv 0 0 ψ p + (1 / a ^ 2) * secondPartialDeriv 1 1 ψ p

theorem unpertLaplacianExpr_def (a L : ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    unpertLaplacianExpr a L ψ p =
      (1 / L ^ 2) * secondPartialDeriv 0 0 ψ p + (1 / a ^ 2) * secondPartialDeriv 1 1 ψ p := by
  rw [unpertLaplacianExpr]

/-- Normalized unperturbed Dirichlet eigenfunction `ϕ^{(0)}_{n,m}(u, v) = 2 sin(nπv) sin(mπu)`. -/
def unpertEigenfunction (n m : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * Real.sin ((n : ℝ) * Real.pi * p 1) * Real.sin ((m : ℝ) * Real.pi * p 0)

theorem unpertEigenfunction_def (n m : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    unpertEigenfunction n m p =
      2 * Real.sin ((n : ℝ) * Real.pi * p 1) * Real.sin ((m : ℝ) * Real.pi * p 0) := by
  rw [unpertEigenfunction]

/-- Unperturbed eigenvalue `λ^{(0)}_{n,m} = (nπ / a)² + (mπ / L)²`. -/
def unpertEigenvalue (a L : ℝ) (n m : ℕ) : ℝ :=
  ((n : ℝ) * Real.pi / a) ^ 2 + ((m : ℝ) * Real.pi / L) ^ 2

theorem unpertEigenvalue_def (a L : ℝ) (n m : ℕ) :
    unpertEigenvalue a L n m = ((n : ℝ) * Real.pi / a) ^ 2 + ((m : ℝ) * Real.pi / L) ^ 2 := by
  rw [unpertEigenvalue]

/-- First-order Rayleigh–Schrödinger eigenvalue shift
`λ^{(1)}_{n,m} = ∫₀¹ ∫₀¹ ϕ^{(0)}_{n,m}(u,v) M(u) ∂_v² ϕ^{(0)}_{n,m}(u,v) dv du`. -/
def firstOrderShift (a L : ℝ) (h : ℝ → ℝ) (n m : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
    unpertEigenfunction n m !₂[u, v] * pertPotential a L h u *
      secondPartialDeriv 1 1 (unpertEigenfunction n m) !₂[u, v]

theorem firstOrderShift_def (a L : ℝ) (h : ℝ → ℝ) (n m : ℕ) :
    firstOrderShift a L h n m =
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        unpertEigenfunction n m !₂[u, v] * pertPotential a L h u *
          secondPartialDeriv 1 1 (unpertEigenfunction n m) !₂[u, v] := by
  rw [firstOrderShift]

/-- Total first-order perturbed eigenvalue `λ_{n,m} = λ^{(0)}_{n,m} + λ^{(1)}_{n,m}`. -/
def pertEigenvalue (a L : ℝ) (h : ℝ → ℝ) (n m : ℕ) : ℝ :=
  unpertEigenvalue a L n m + firstOrderShift a L h n m

theorem pertEigenvalue_def (a L : ℝ) (h : ℝ → ℝ) (n m : ℕ) :
    pertEigenvalue a L h n m = unpertEigenvalue a L n m + firstOrderShift a L h n m := by
  rw [pertEigenvalue]

/-! ## Section 3: Spectral Zeta Function, Analytic Continuation, and Zero-T Casimir Effect -/

/-- Effective transverse roughness parameter `r₁ = π² (a⁻² - ∫₀¹ M(u) du)`. -/
def roughParamR1 (a L : ℝ) (h : ℝ → ℝ) : ℝ :=
  Real.pi ^ 2 * (1 / a ^ 2 - ∫ u in (0 : ℝ)..1, pertPotential a L h u)

theorem roughParamR1_def (a L : ℝ) (h : ℝ → ℝ) :
    roughParamR1 a L h = Real.pi ^ 2 * (1 / a ^ 2 - ∫ u in (0 : ℝ)..1, pertPotential a L h u) := by
  rw [roughParamR1]

/-- Longitudinal parameter `r₂ = (π / L)²`. -/
def roughParamR2 (L : ℝ) : ℝ :=
  (Real.pi / L) ^ 2

theorem roughParamR2_def (L : ℝ) :
    roughParamR2 L = (Real.pi / L) ^ 2 := by
  rw [roughParamR2]

/-- Spectral zeta series `ζ_P(s) = l^{-2(z-1)s} ∑_{n,m ≥ 1} (r₁ n² + r₂ m²)^{-sz}` for
`Re(sz) > 1`. -/
def zetaPSeries (l r₁ r₂ z : ℝ) (s : ℂ) : ℂ :=
  (l : ℂ) ^ (-2 * ((z : ℂ) - 1) * s) *
    ∑' p : ℕ × ℕ,
      ((r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s * (z : ℂ))

theorem zetaPSeries_def (l r₁ r₂ z : ℝ) (s : ℂ) :
    zetaPSeries l r₁ r₂ z s =
      (l : ℂ) ^ (-2 * ((z : ℂ) - 1) * s) *
        ∑' p : ℕ × ℕ,
          ((r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^
            (-s * (z : ℂ)) := by
  rw [zetaPSeries]

/-- One-dimensional positive-index theta series `∑_{n ≥ 1} exp(-t r n²)`. -/
def thetaPos (r t : ℝ) : ℝ :=
  ∑' n : ℕ, Real.exp (-t * r * ((n + 1 : ℕ) : ℝ) ^ 2)

theorem thetaPos_def (r t : ℝ) :
    thetaPos r t = ∑' n : ℕ, Real.exp (-t * r * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  rw [thetaPos]

/-- Dual positive-index theta series `∑_{n ≥ 1} exp(-π² n² / (t r))`. -/
def thetaDualPos (r t : ℝ) : ℝ :=
  ∑' n : ℕ, Real.exp (-Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 / (t * r))

theorem thetaDualPos_def (r t : ℝ) :
    thetaDualPos r t = ∑' n : ℕ, Real.exp (-Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 / (t * r)) := by
  rw [thetaDualPos]

/-- Exponentially decaying remainder of `thetaPos r₁ t * thetaPos r₂ t` after subtracting
the `t → 0+` polar asymptotics. -/
def epsteinDualRemainder (r₁ r₂ t : ℝ) : ℝ :=
  (Real.pi / (2 * t * Real.sqrt (r₁ * r₂))) *
      (thetaDualPos r₁ t + thetaDualPos r₂ t + 2 * thetaDualPos r₁ t * thetaDualPos r₂ t) -
    (Real.sqrt Real.pi / (2 * Real.sqrt t)) *
      (thetaDualPos r₁ t / Real.sqrt r₁ + thetaDualPos r₂ t / Real.sqrt r₂)

theorem epsteinDualRemainder_def (r₁ r₂ t : ℝ) :
    epsteinDualRemainder r₁ r₂ t =
      (Real.pi / (2 * t * Real.sqrt (r₁ * r₂))) *
          (thetaDualPos r₁ t + thetaDualPos r₂ t + 2 * thetaDualPos r₁ t * thetaDualPos r₂ t) -
        (Real.sqrt Real.pi / (2 * Real.sqrt t)) *
          (thetaDualPos r₁ t / Real.sqrt r₁ + thetaDualPos r₂ t / Real.sqrt r₂) := by
  rw [epsteinDualRemainder]

/-- Completed Epstein-type zeta function `Γ(w) Z(w)` extended meromorphically to
`ℂ \ {0, 1/2, 1}`. -/
def epsteinCompletedCont (r₁ r₂ : ℝ) (w : ℂ) : ℂ :=
  (1 / 4 : ℂ) / w + (Real.pi / (4 * Real.sqrt (r₁ * r₂)) : ℂ) / (w - 1) -
    ((Real.sqrt Real.pi * (Real.sqrt r₁ + Real.sqrt r₂)) /
      (4 * Real.sqrt (r₁ * r₂)) : ℂ) / (w - 1 / 2) +
    (∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (w - 1) * (epsteinDualRemainder r₁ r₂ t : ℂ)) +
    (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (w - 1) * ((thetaPos r₁ t * thetaPos r₂ t : ℝ) : ℂ))

theorem epsteinCompletedCont_def (r₁ r₂ : ℝ) (w : ℂ) :
    epsteinCompletedCont r₁ r₂ w =
      (1 / 4 : ℂ) / w + (Real.pi / (4 * Real.sqrt (r₁ * r₂)) : ℂ) / (w - 1) -
        ((Real.sqrt Real.pi * (Real.sqrt r₁ + Real.sqrt r₂)) /
          (4 * Real.sqrt (r₁ * r₂)) : ℂ) / (w - 1 / 2) +
        (∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (w - 1) * (epsteinDualRemainder r₁ r₂ t : ℂ)) +
        (∫ t in Set.Ioi (1 : ℝ),
          (t : ℂ) ^ (w - 1) * ((thetaPos r₁ t * thetaPos r₂ t : ℝ) : ℂ)) := by
  rw [epsteinCompletedCont]

/-- Meromorphic continuation of `ζ_P(s)` to `ℂ` via `epsteinCompletedCont`. -/
def zetaPCont (l r₁ r₂ z : ℝ) (s : ℂ) : ℂ :=
  (l : ℂ) ^ (-2 * ((z : ℂ) - 1) * s) * (Complex.Gamma (s * z))⁻¹ *
    epsteinCompletedCont r₁ r₂ (s * z)

theorem zetaPCont_def (l r₁ r₂ z : ℝ) (s : ℂ) :
    zetaPCont l r₁ r₂ z s =
      (l : ℂ) ^ (-2 * ((z : ℂ) - 1) * s) * (Complex.Gamma (s * z))⁻¹ *
        epsteinCompletedCont r₁ r₂ (s * z) := by
  rw [zetaPCont]

/-- Zeta-regularized zero-temperature Casimir energy `E_C = (1/2) ζ_P(-1/2)`. -/
def casimirEnergyZeroT (l r₁ r₂ z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (zetaPCont l r₁ r₂ z (-1 / 2)).re

theorem casimirEnergyZeroT_def (l r₁ r₂ z : ℝ) :
    casimirEnergyZeroT l r₁ r₂ z = (1 / 2 : ℝ) * (zetaPCont l r₁ r₂ z (-1 / 2)).re := by
  rw [casimirEnergyZeroT]

/-- Closed-form zero-temperature Casimir energy formula (valid when `Γ(-z/2) ≠ 0`). -/
def casimirEnergyClosedForm (l r₁ r₂ z : ℝ) : ℝ :=
  (l ^ (z - 1) / (4 * Real.Gamma (-z / 2))) *
    (Real.pi ^ (-z - 1) * Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re *
        (r₁ ^ ((1 + z) / 2) / Real.sqrt r₂ + r₂ ^ ((1 + z) / 2) / Real.sqrt r₁) +
      2 * Real.pi ^ (-z - 1) * (r₁ * r₂) ^ ((1 + z) / 2) * Real.Gamma (1 + z / 2) *
        (∑' p : ℕ × ℕ,
          (r₂ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₁ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-1 - z / 2)) -
      Real.pi ^ (-z - 1 / 2) * Real.Gamma ((1 + z) / 2) * (riemannZeta (1 + z)).re *
        (r₁ ^ (z / 2) + r₂ ^ (z / 2)))

theorem casimirEnergyClosedForm_def (l r₁ r₂ z : ℝ) :
    casimirEnergyClosedForm l r₁ r₂ z =
      (l ^ (z - 1) / (4 * Real.Gamma (-z / 2))) *
        (Real.pi ^ (-z - 1) * Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re *
            (r₁ ^ ((1 + z) / 2) / Real.sqrt r₂ + r₂ ^ ((1 + z) / 2) / Real.sqrt r₁) +
          2 * Real.pi ^ (-z - 1) * (r₁ * r₂) ^ ((1 + z) / 2) * Real.Gamma (1 + z / 2) *
            (∑' p : ℕ × ℕ,
              (r₂ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₁ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-1 - z / 2)) -
          Real.pi ^ (-z - 1 / 2) * Real.Gamma ((1 + z) / 2) * (riemannZeta (1 + z)).re *
            (r₁ ^ (z / 2) + r₂ ^ (z / 2))) := by
  rw [casimirEnergyClosedForm]

/-- Reflection-formula version of `casimirEnergyClosedForm` avoiding `1 / Γ(-z/2)` poles
at even integers `z`. -/
def casimirEnergyReflection (l r₁ r₂ z : ℝ) : ℝ :=
  -(l ^ (z - 1) * Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2) / (4 * Real.pi)) *
    (Real.pi ^ (-z - 1) * Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re *
        (r₁ ^ ((1 + z) / 2) / Real.sqrt r₂ + r₂ ^ ((1 + z) / 2) / Real.sqrt r₁) +
      2 * Real.pi ^ (-z - 1) * (r₁ * r₂) ^ ((1 + z) / 2) * Real.Gamma (1 + z / 2) *
        (∑' p : ℕ × ℕ,
          (r₂ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₁ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-1 - z / 2)) -
      Real.pi ^ (-z - 1 / 2) * Real.Gamma ((1 + z) / 2) * (riemannZeta (1 + z)).re *
        (r₁ ^ (z / 2) + r₂ ^ (z / 2)))

theorem casimirEnergyReflection_def (l r₁ r₂ z : ℝ) :
    casimirEnergyReflection l r₁ r₂ z =
      -(l ^ (z - 1) * Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2) / (4 * Real.pi)) *
        (Real.pi ^ (-z - 1) * Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re *
            (r₁ ^ ((1 + z) / 2) / Real.sqrt r₂ + r₂ ^ ((1 + z) / 2) / Real.sqrt r₁) +
          2 * Real.pi ^ (-z - 1) * (r₁ * r₂) ^ ((1 + z) / 2) * Real.Gamma (1 + z / 2) *
            (∑' p : ℕ × ℕ,
              (r₂ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₁ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-1 - z / 2)) -
          Real.pi ^ (-z - 1 / 2) * Real.Gamma ((1 + z) / 2) * (riemannZeta (1 + z)).re *
            (r₁ ^ (z / 2) + r₂ ^ (z / 2))) := by
  rw [casimirEnergyReflection]

/-- Infinite-length Casimir energy density `E_C / L → ℰ_C` in terms of `r₁,∞`. -/
def casimirEnergyDensity (l r₁Inf z : ℝ) : ℝ :=
  l ^ (z - 1) * (Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re) /
    (4 * Real.pi ^ (z + 2) * Real.Gamma (-z / 2)) * r₁Inf ^ ((1 + z) / 2)

theorem casimirEnergyDensity_def (l r₁Inf z : ℝ) :
    casimirEnergyDensity l r₁Inf z =
      l ^ (z - 1) * (Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re) /
        (4 * Real.pi ^ (z + 2) * Real.Gamma (-z / 2)) * r₁Inf ^ ((1 + z) / 2) := by
  rw [casimirEnergyDensity]

/-- Exact Casimir force density `ℱ_C = -∂_a ℰ_C` expressed in terms of limiting moments
`m₁ = lim ∫₀¹ h̃ du` and `m₂ = lim ∫₀¹ h̃² du`. -/
def casimirForceDensityExact (l a m₁ m₂ z : ℝ) : ℝ :=
  (1 + z) * l ^ (z - 1) * (Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re) /
    (4 * Real.pi ^ z * Real.Gamma (-z / 2)) *
    ((Real.pi ^ 2 * (1 / a ^ 2 - 2 * m₁ / a ^ 3 + 3 * m₂ / a ^ 4)) ^ ((z - 1) / 2) *
      (1 / a ^ 3 - 3 * m₁ / a ^ 4 + 6 * m₂ / a ^ 5))

theorem casimirForceDensityExact_def (l a m₁ m₂ z : ℝ) :
    casimirForceDensityExact l a m₁ m₂ z =
      (1 + z) * l ^ (z - 1) * (Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re) /
        (4 * Real.pi ^ z * Real.Gamma (-z / 2)) *
        ((Real.pi ^ 2 * (1 / a ^ 2 - 2 * m₁ / a ^ 3 + 3 * m₂ / a ^ 4)) ^ ((z - 1) / 2) *
          (1 / a ^ 3 - 3 * m₁ / a ^ 4 + 6 * m₂ / a ^ 5)) := by
  rw [casimirForceDensityExact]

/-- Second-order perturbative expansion of the infinite-length Casimir force density. -/
def casimirForceDensityPert (l a m₁ m₂ z : ℝ) : ℝ :=
  (1 + z) * l ^ (z - 1) * (Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re) /
    (4 * Real.pi * Real.Gamma (-z / 2)) *
    (1 / a ^ (z + 2) - (z + 2) / a ^ (z + 3) * m₁ +
      (3 * (z + 3) / (2 * a ^ (z + 4))) * m₂ +
      ((z - 1) * (z + 3) / (2 * a ^ (z + 4))) * m₁ ^ 2)

theorem casimirForceDensityPert_def (l a m₁ m₂ z : ℝ) :
    casimirForceDensityPert l a m₁ m₂ z =
      (1 + z) * l ^ (z - 1) * (Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re) /
        (4 * Real.pi * Real.Gamma (-z / 2)) *
        (1 / a ^ (z + 2) - (z + 2) / a ^ (z + 3) * m₁ +
          (3 * (z + 3) / (2 * a ^ (z + 4))) * m₂ +
          ((z - 1) * (z + 3) / (2 * a ^ (z + 4))) * m₁ ^ 2) := by
  rw [casimirForceDensityPert]

/-- Reflection-formula version of `casimirForceDensityPert` avoiding `1 / Γ(-z/2)` poles
at even integers `z`. -/
def casimirForceDensityPertReflection (l a m₁ m₂ z : ℝ) : ℝ :=
  -(1 + z) * l ^ (z - 1) * Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2) ^ 2 *
      (riemannZeta (2 + z)).re / (4 * Real.pi ^ 2) *
    (1 / a ^ (z + 2) - (z + 2) / a ^ (z + 3) * m₁ +
      (3 * (z + 3) / (2 * a ^ (z + 4))) * m₂ +
      ((z - 1) * (z + 3) / (2 * a ^ (z + 4))) * m₁ ^ 2)

theorem casimirForceDensityPertReflection_def (l a m₁ m₂ z : ℝ) :
    casimirForceDensityPertReflection l a m₁ m₂ z =
      -(1 + z) * l ^ (z - 1) * Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2) ^ 2 *
          (riemannZeta (2 + z)).re / (4 * Real.pi ^ 2) *
        (1 / a ^ (z + 2) - (z + 2) / a ^ (z + 3) * m₁ +
          (3 * (z + 3) / (2 * a ^ (z + 4))) * m₂ +
          ((z - 1) * (z + 3) / (2 * a ^ (z + 4))) * m₁ ^ 2) := by
  rw [casimirForceDensityPertReflection]

/-- Periodic cosine roughness profile `h(x) = ε cos(α x + θ)`. -/
def periodicRoughness (ε α θ x : ℝ) : ℝ :=
  ε * Real.cos (α * x + θ)

@[simp]
theorem periodicRoughness_apply (ε α θ x : ℝ) :
    periodicRoughness ε α θ x = ε * Real.cos (α * x + θ) := by
  rw [periodicRoughness]

/-- Perturbative Casimir force density for the periodic cosine membrane `h(x) = ε cos(αx+θ)`. -/
def casimirForceDensityCos (l a ε z : ℝ) : ℝ :=
  (1 + z) * l ^ (z - 1) * (Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re) /
    (4 * Real.pi * Real.Gamma (-z / 2)) *
    (1 / a ^ (z + 2) + (3 * (z + 3) / 4) * (ε ^ 2 / a ^ (z + 4)))

theorem casimirForceDensityCos_def (l a ε z : ℝ) :
    casimirForceDensityCos l a ε z =
      (1 + z) * l ^ (z - 1) * (Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re) /
        (4 * Real.pi * Real.Gamma (-z / 2)) *
        (1 / a ^ (z + 2) + (3 * (z + 3) / 4) * (ε ^ 2 / a ^ (z + 4))) := by
  rw [casimirForceDensityCos]

/-- Reflection-formula version of `casimirForceDensityCos` avoiding `1 / Γ(-z/2)` poles
at even integers `z`. -/
def casimirForceDensityCosReflection (l a ε z : ℝ) : ℝ :=
  -(1 + z) * l ^ (z - 1) * Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2) ^ 2 *
      (riemannZeta (2 + z)).re / (4 * Real.pi ^ 2) *
    (1 / a ^ (z + 2) + (3 * (z + 3) / 4) * (ε ^ 2 / a ^ (z + 4)))

theorem casimirForceDensityCosReflection_def (l a ε z : ℝ) :
    casimirForceDensityCosReflection l a ε z =
      -(1 + z) * l ^ (z - 1) * Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2) ^ 2 *
          (riemannZeta (2 + z)).re / (4 * Real.pi ^ 2) *
        (1 / a ^ (z + 2) + (3 * (z + 3) / 4) * (ε ^ 2 / a ^ (z + 4))) := by
  rw [casimirForceDensityCosReflection]

/-! ## Section 4: Finite-Temperature Matsubara Zeta Function and Thermal Energy -/

/-- Matsubara eigenvalues `ω_{k,n,m} = (2πk / ξ)² + l^{2(z-1)} (r₁ n² + r₂ m²)^z` for `k ∈ ℤ`
and `n, m ≥ 1`. -/
def matsubaraEigenvalue (ξ l r₁ r₂ z : ℝ) (k : ℤ) (n m : ℕ) : ℝ :=
  (2 * Real.pi * (k : ℝ) / ξ) ^ 2 +
    l ^ (2 * (z - 1)) * (r₁ * ((n + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((m + 1 : ℕ) : ℝ) ^ 2) ^ z

theorem matsubaraEigenvalue_def (ξ l r₁ r₂ z : ℝ) (k : ℤ) (n m : ℕ) :
    matsubaraEigenvalue ξ l r₁ r₂ z k n m =
      (2 * Real.pi * (k : ℝ) / ξ) ^ 2 +
        l ^ (2 * (z - 1)) *
          (r₁ * ((n + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((m + 1 : ℕ) : ℝ) ^ 2) ^ z := by
  rw [matsubaraEigenvalue]

/-- Finite-temperature spectral zeta series `ζ_O(s) = ∑_{k ∈ ℤ} ∑_{n,m ≥ 1} ω_{k,n,m}^{-s}`. -/
def zetaOSeries (ξ l r₁ r₂ z : ℝ) (s : ℂ) : ℂ :=
  ∑' q : ℤ × ℕ × ℕ, ((matsubaraEigenvalue ξ l r₁ r₂ z q.1 q.2.1 q.2.2 : ℝ) : ℂ) ^ (-s)

theorem zetaOSeries_def (ξ l r₁ r₂ z : ℝ) (s : ℂ) :
    zetaOSeries ξ l r₁ r₂ z s =
      ∑' q : ℤ × ℕ × ℕ, ((matsubaraEigenvalue ξ l r₁ r₂ z q.1 q.2.1 q.2.2 : ℝ) : ℂ) ^ (-s) := by
  rw [zetaOSeries]

/-- Individual thermal Poisson-resummation integral term in `ζ_O(s)` for `k, n, m ≥ 1`. -/
def thermalIntegralTerm (ξ l r₁ r₂ z : ℝ) (s : ℂ) (k n m : ℕ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ),
    (t : ℂ) ^ (s - 3 / 2 : ℂ) *
      Complex.exp
        (-((ξ ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t) +
          l ^ (2 * (z - 1)) *
            (r₁ * ((n + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((m + 1 : ℕ) : ℝ) ^ 2) ^ z * t : ℝ) : ℂ))

theorem thermalIntegralTerm_def (ξ l r₁ r₂ z : ℝ) (s : ℂ) (k n m : ℕ) :
    thermalIntegralTerm ξ l r₁ r₂ z s k n m =
      ∫ t in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ (s - 3 / 2 : ℂ) *
          Complex.exp
            (-((ξ ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t) +
              l ^ (2 * (z - 1)) *
                (r₁ * ((n + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((m + 1 : ℕ) : ℝ) ^ 2) ^ z * t : ℝ) :
              ℂ)) := by
  rw [thermalIntegralTerm]

/-- Analytic continuation of `ζ_O(s)` around `s = 0` via Matsubara Poisson resummation. -/
def zetaOCont (ξ l r₁ r₂ z : ℝ) (s : ℂ) : ℂ :=
  (Complex.Gamma s)⁻¹ *
    ((ξ : ℂ) / Real.sqrt (4 * Real.pi) * Complex.Gamma (s - 1 / 2) *
        zetaPCont l r₁ r₂ z (s - 1 / 2) +
      (ξ : ℂ) / Real.sqrt Real.pi *
        ∑' q : ℕ × ℕ × ℕ, thermalIntegralTerm ξ l r₁ r₂ z s q.1 q.2.1 q.2.2)

theorem zetaOCont_def (ξ l r₁ r₂ z : ℝ) (s : ℂ) :
    zetaOCont ξ l r₁ r₂ z s =
      (Complex.Gamma s)⁻¹ *
        ((ξ : ℂ) / Real.sqrt (4 * Real.pi) * Complex.Gamma (s - 1 / 2) *
            zetaPCont l r₁ r₂ z (s - 1 / 2) +
          (ξ : ℂ) / Real.sqrt Real.pi *
            ∑' q : ℕ × ℕ × ℕ, thermalIntegralTerm ξ l r₁ r₂ z s q.1 q.2.1 q.2.2) := by
  rw [zetaOCont]

/-- Explicit derivative `ζ_O'(0)` of the finite-temperature spectral zeta function at `s = 0`. -/
def zetaODerivZero (ξ l r₁ r₂ z : ℝ) : ℝ :=
  -ξ * (zetaPCont l r₁ r₂ z (-1 / 2)).re +
    2 * ∑' q : ℕ × ℕ × ℕ,
      (1 / ((q.1 + 1 : ℕ) : ℝ)) *
        Real.exp (-ξ * ((q.1 + 1 : ℕ) : ℝ) * l ^ (z - 1) *
          (r₁ * ((q.2.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((q.2.2 + 1 : ℕ) : ℝ) ^ 2) ^ (z / 2))

theorem zetaODerivZero_def (ξ l r₁ r₂ z : ℝ) :
    zetaODerivZero ξ l r₁ r₂ z =
      -ξ * (zetaPCont l r₁ r₂ z (-1 / 2)).re +
        2 * ∑' q : ℕ × ℕ × ℕ,
          (1 / ((q.1 + 1 : ℕ) : ℝ)) *
            Real.exp (-ξ * ((q.1 + 1 : ℕ) : ℝ) * l ^ (z - 1) *
              (r₁ * ((q.2.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((q.2.2 + 1 : ℕ) : ℝ) ^ 2) ^ (z / 2)) := by
  rw [zetaODerivZero]

/-- Purely thermal Bose–Einstein correction to the Casimir energy. -/
def casimirEnergyThermalCorrection (ξ l r₁ r₂ z : ℝ) : ℝ :=
  l ^ (z - 1) *
    ∑' p : ℕ × ℕ,
      (r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (z / 2) /
        (Real.exp (ξ * l ^ (z - 1) *
          (r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (z / 2)) - 1)

theorem casimirEnergyThermalCorrection_def (ξ l r₁ r₂ z : ℝ) :
    casimirEnergyThermalCorrection ξ l r₁ r₂ z =
      l ^ (z - 1) *
        ∑' p : ℕ × ℕ,
          (r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (z / 2) /
            (Real.exp (ξ * l ^ (z - 1) *
              (r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (z / 2)) - 1) := by
  rw [casimirEnergyThermalCorrection]

/-- Total finite-temperature Casimir energy `E_C(ξ) = (1/2) ζ_P(-1/2) + E_C^{th}(ξ)`. -/
def casimirEnergyThermal (ξ l r₁ r₂ z : ℝ) : ℝ :=
  casimirEnergyZeroT l r₁ r₂ z + casimirEnergyThermalCorrection ξ l r₁ r₂ z

theorem casimirEnergyThermal_def (ξ l r₁ r₂ z : ℝ) :
    casimirEnergyThermal ξ l r₁ r₂ z =
      casimirEnergyZeroT l r₁ r₂ z + casimirEnergyThermalCorrection ξ l r₁ r₂ z := by
  rw [casimirEnergyThermal]

end Papers.arxiv_2312_01997
