module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Bhoriya, Biswarup Biswas, Harish
   Kumar, Praveen Chandrashekhar, "Entropy Stable Discontinuous Galerkin Schemes for Two-Fluid
   Relativistic Plasma Flow Equations", arXiv:2310.09566, https://arxiv.org/abs/2310.09566v1, DOI:
   https://doi.org/10.1007/s10915-023-02387-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09566.QuadratureSBP

/-!
# Two-Dimensional GLL Mesh, Tensor Interpolation, and Semi-Discrete DG RHS (`arXiv:2310.09566v1`)

Defines the two-dimensional Cartesian tensor-product Gauss–Lobatto–Legendre (GLL) mesh,
reference-to-physical map, tensor-product Lagrange interpolation, single-cell and global discrete
integrals, and the 2D flux-differencing discontinuous Galerkin (DG) semi-discrete right-hand side
(`\eqref{scheme_2D}`, `\eqref{notations_2D}`) of Bhoriya, Biswas, Kumar, and Chandrashekhar
(`arXiv:2310.09566v1`, `main.tex` lines 1022–1105) under standard
Lean axioms.

## Main declarations
- **2D Mesh, Reference Map & Tensor Interpolation**: `Mesh2D`, `Mesh2D.cellStepX`,
  `Mesh2D.cellStepY`, `uniformMesh2D`, `cellRefMap2D`, `gllTensorInterp2D`,
  `gllTensorInterp2D_eq_nodalExpansion2D`, `gllTensorInterp2D_node`, `gllTensorInterp2D_const`.
- **Discrete Integrals & Fubini Decompositions**: `cellDiscreteIntegral2D`,
  `cellDiscreteEntropy2D`, `totalDiscreteIntegral2D`, `totalDiscreteEntropy2D` and their `_eq_sum_x`
  and `_eq_sum_y` line decompositions.
- **2D Semi-Discrete Scheme & Bridges**: `boundaryFluxStar2DX`, `boundaryFluxStar2DY`,
  `scheme2DCellRHS`, `scheme2DCellRHS_eq_fluxDiffRHS`, `scheme2DCoupledRHS`,
  `scheme2DCoupledRHS_eq_coupledFluxDiffRHS`, `periodicBoundaryFlux2DX`, `periodicBoundaryFlux2DY`,
  `scheme2DPeriodicRHS`, `scheme2DPeriodicRHS_eq_coupledFluxDiffRHS`.

## Source correspondence & errata
- `main.tex` Section 3.2 (1022–1105). Errata: none.
-/

public section

namespace Papers.arxiv_2310_09566

open NumericalAnalysis NumericalAnalysis.SummationByParts

/-! ### 1. 2D Cartesian Mesh, Reference Map, Tensor Basis, and Discrete Integrals -/
section MeshAndIntegrals2D

/-- Two-dimensional Cartesian tensor-product mesh of `Nx × Ny` subcells
`[x_{i-1/2}, x_{i+1/2}] × [y_{j-1/2}, y_{j+1/2}]`. -/
structure Mesh2D (Nx Ny : ℕ) where
  /-- Strictly increasing 1D vertex grid along the `x`-coordinate. -/
  meshX : Mesh1D Nx
  /-- Strictly increasing 1D vertex grid along the `y`-coordinate. -/
  meshY : Mesh1D Ny

/-- Spatial step size `Δx_i` of column `i` in `M : Mesh2D Nx Ny`. -/
def Mesh2D.cellStepX {Nx Ny : ℕ} (M : Mesh2D Nx Ny) (i : Fin Nx) : ℝ := M.meshX.cellStep i
theorem Mesh2D.cellStepX_def {Nx Ny : ℕ} (M : Mesh2D Nx Ny) :
    M.cellStepX = fun i ↦ M.meshX.cellStep i := by rfl
@[simp, grind =] theorem Mesh2D.cellStepX_apply {Nx Ny : ℕ} (M : Mesh2D Nx Ny) (i : Fin Nx) :
    M.cellStepX i = M.meshX.cellStep i := by rfl

/-- Spatial step size `Δy_j` of row `j` in `M : Mesh2D Nx Ny`. -/
def Mesh2D.cellStepY {Nx Ny : ℕ} (M : Mesh2D Nx Ny) (j : Fin Ny) : ℝ := M.meshY.cellStep j
theorem Mesh2D.cellStepY_def {Nx Ny : ℕ} (M : Mesh2D Nx Ny) :
    M.cellStepY = fun j ↦ M.meshY.cellStep j := by rfl
@[simp, grind =] theorem Mesh2D.cellStepY_apply {Nx Ny : ℕ} (M : Mesh2D Nx Ny) (j : Fin Ny) :
    M.cellStepY j = M.meshY.cellStep j := by rfl

/-- Strict positivity `0 < M.cellStepX i` of every `x`-cell width. -/
theorem Mesh2D.cellStepX_pos {Nx Ny : ℕ} (M : Mesh2D Nx Ny) (i : Fin Nx) :
    0 < M.cellStepX i := M.meshX.cellStep_pos i

/-- Strict positivity `0 < M.cellStepY j` of every `y`-cell width. -/
theorem Mesh2D.cellStepY_pos {Nx Ny : ℕ} (M : Mesh2D Nx Ny) (j : Fin Ny) :
    0 < M.cellStepY j := M.meshY.cellStep_pos j

/-- Uniform 2D Cartesian mesh with lower-left corner `(xMin, yMin)` and cell widths `(Δx, Δy)`. -/
def uniformMesh2D (Nx Ny : ℕ) (xMin yMin Δx Δy : ℝ) (hΔx : 0 < Δx) (hΔy : 0 < Δy) :
    Mesh2D Nx Ny where
  meshX := uniformMesh1D Nx xMin Δx hΔx
  meshY := uniformMesh1D Ny yMin Δy hΔy

theorem uniformMesh2D_def (Nx Ny : ℕ) (xMin yMin Δx Δy : ℝ) (hΔx : 0 < Δx) (hΔy : 0 < Δy) :
    uniformMesh2D Nx Ny xMin yMin Δx Δy hΔx hΔy =
      ⟨uniformMesh1D Nx xMin Δx hΔx, uniformMesh1D Ny yMin Δy hΔy⟩ := by rfl

@[simp, grind =] theorem uniformMesh2D_meshX (Nx Ny : ℕ) (xMin yMin Δx Δy : ℝ)
    (hΔx : 0 < Δx) (hΔy : 0 < Δy) :
    (uniformMesh2D Nx Ny xMin yMin Δx Δy hΔx hΔy).meshX =
      uniformMesh1D Nx xMin Δx hΔx := by rfl

@[simp, grind =] theorem uniformMesh2D_meshY (Nx Ny : ℕ) (xMin yMin Δx Δy : ℝ)
    (hΔx : 0 < Δx) (hΔy : 0 < Δy) :
    (uniformMesh2D Nx Ny xMin yMin Δx Δy hΔx hΔy).meshY =
      uniformMesh1D Ny yMin Δy hΔy := by rfl

/-- Uniform `x`-step evaluation on `uniformMesh2D`. -/
theorem uniformMesh2D_cellStepX (Nx Ny : ℕ) (xMin yMin Δx Δy : ℝ)
    (hΔx : 0 < Δx) (hΔy : 0 < Δy) (i : Fin Nx) :
    (uniformMesh2D Nx Ny xMin yMin Δx Δy hΔx hΔy).cellStepX i = Δx := by
  rw [Mesh2D.cellStepX_apply, uniformMesh2D_meshX, uniformMesh1D_cellStep]

/-- Uniform `y`-step evaluation on `uniformMesh2D`. -/
theorem uniformMesh2D_cellStepY (Nx Ny : ℕ) (xMin yMin Δx Δy : ℝ)
    (hΔx : 0 < Δx) (hΔy : 0 < Δy) (j : Fin Ny) :
    (uniformMesh2D Nx Ny xMin yMin Δx Δy hΔx hΔy).cellStepY j = Δy := by
  rw [Mesh2D.cellStepY_apply, uniformMesh2D_meshY, uniformMesh1D_cellStep]

/-- Affine reference-to-physical map `[-1, 1]^2 → [xL, xR] × [yB, yT]`. -/
noncomputable def cellRefMap2D (xL xR yB yT ξ η : ℝ) : ℝ × ℝ :=
  (cellRefMap xL xR ξ, cellRefMap yB yT η)

theorem cellRefMap2D_def (xL xR yB yT : ℝ) :
    cellRefMap2D xL xR yB yT = fun ξ η ↦ (cellRefMap xL xR ξ, cellRefMap yB yT η) := by rfl

@[simp, grind =] theorem cellRefMap2D_apply (xL xR yB yT ξ η : ℝ) :
    cellRefMap2D xL xR yB yT ξ η = (cellRefMap xL xR ξ, cellRefMap yB yT η) := by rfl

/-- Image containment `cellRefMap2D xL xR yB yT ξ η ∈ [xL, xR] × [yB, yT]` for `(ξ, η) ∈ [-1, 1]^2`.
-/
theorem cellRefMap2D_mem_Icc {xL xR yB yT ξ η : ℝ} (hx : xL ≤ xR) (hy : yB ≤ yT)
    (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1) (hη : η ∈ Set.Icc (-1 : ℝ) 1) :
    cellRefMap2D xL xR yB yT ξ η ∈ Set.Icc xL xR ×ˢ Set.Icc yB yT :=
  ⟨cellRefMap_mem_Icc hx hξ, cellRefMap_mem_Icc hy hη⟩

/-- 2D tensor-product Gauss–Lobatto polynomial interpolation
`∑_{q=0}^k ∑_{p=0}^k (L_p(ξ) * L_q(η)) • U_{p,q}`. -/
noncomputable def gllTensorInterp2D (k : ℕ) (U : Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ)
    (ξ η : ℝ) : Fin 18 → ℝ :=
  ∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
    ((gllLagrangeBasis k p).eval ξ * (gllLagrangeBasis k q).eval η) • U p q

theorem gllTensorInterp2D_def (k : ℕ) (U : Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ) :
    gllTensorInterp2D k U = fun ξ η ↦ ∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
      ((gllLagrangeBasis k p).eval ξ * (gllLagrangeBasis k q).eval η) • U p q := by rfl

@[simp, grind =] theorem gllTensorInterp2D_apply (k : ℕ)
    (U : Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ) (ξ η : ℝ) :
    gllTensorInterp2D k U ξ η = ∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
      ((gllLagrangeBasis k p).eval ξ * (gllLagrangeBasis k q).eval η) • U p q := by rfl

/-- Componentwise identification of `gllTensorInterp2D` with
`DiscontinuousGalerkin.nodalExpansion2D` on reference Gauss–Lobatto nodes `gllRefNodes k`. -/
theorem gllTensorInterp2D_eq_nodalExpansion2D (k : ℕ)
    (U : Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ) (ξ η : ℝ) (c : Fin 18) :
    gllTensorInterp2D k U ξ η c =
      DiscontinuousGalerkin.nodalExpansion2D (gllRefNodes k) (gllRefNodes k)
        (fun pq ↦ U pq.1 pq.2 c) ξ η := by
  rw [gllTensorInterp2D_apply, DiscontinuousGalerkin.nodalExpansion2D_apply,
    Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    DiscontinuousGalerkin.tensorLagrange2D_apply, gllLagrangeBasis_apply]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring

/-- Nodal interpolation property: evaluating `gllTensorInterp2D k U` at `(ξ_p, ξ_q)` recovers
`U p q`. -/
theorem gllTensorInterp2D_node {k : ℕ} (_hk : 1 ≤ k)
    (U : Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ) (p q : Fin (k + 1)) :
    gllTensorInterp2D k U (gllRefNodes k p) (gllRefNodes k q) = U p q := by
  ext c
  rw [gllTensorInterp2D_eq_nodalExpansion2D]
  exact DiscontinuousGalerkin.nodalExpansion2D_node
    (injective_gllRefNodes k) (injective_gllRefNodes k) (fun pq ↦ U pq.1 pq.2 c) (p, q)

/-- Constant-state reproduction of `gllTensorInterp2D`. -/
theorem gllTensorInterp2D_const {k : ℕ} (_hk : 1 ≤ k) (U₀ : Fin 18 → ℝ) (ξ η : ℝ) :
    gllTensorInterp2D k (fun _ _ ↦ U₀) ξ η = U₀ := by
  ext c
  rw [gllTensorInterp2D_eq_nodalExpansion2D]
  exact DiscontinuousGalerkin.nodalExpansion2D_const
    (injective_gllRefNodes k) (injective_gllRefNodes k) (U₀ c) ξ η

/-- Single-cell 2D discrete GLL conservative integral
`(Δx * Δy / 4) • ∑ q, ∑ p, (ω_p * ω_q) • U_{p,q}`. -/
noncomputable def cellDiscreteIntegral2D (Δx Δy : ℝ) (k : ℕ)
    (U : Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ) : Fin 18 → ℝ :=
  ((Δx * Δy) / 4) • ∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
    (DiscontinuousGalerkin.gllRefWeights k p * DiscontinuousGalerkin.gllRefWeights k q) • U p q

theorem cellDiscreteIntegral2D_def (Δx Δy : ℝ) (k : ℕ) :
    cellDiscreteIntegral2D Δx Δy k = fun U ↦ ((Δx * Δy) / 4) • ∑ q : Fin (k + 1),
      ∑ p : Fin (k + 1), (DiscontinuousGalerkin.gllRefWeights k p *
        DiscontinuousGalerkin.gllRefWeights k q) • U p q := by rfl

@[simp, grind =] theorem cellDiscreteIntegral2D_apply (Δx Δy : ℝ) (k : ℕ)
    (U : Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ) (c : Fin 18) :
    cellDiscreteIntegral2D Δx Δy k U c = ((Δx * Δy) / 4) * ∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
      (DiscontinuousGalerkin.gllRefWeights k p * DiscontinuousGalerkin.gllRefWeights k q) *
        U p q c := by
  simp [cellDiscreteIntegral2D_def, Finset.sum_apply]

/-- Row-wise Fubini decomposition of `cellDiscreteIntegral2D` into `x`-line `discreteMass`. -/
theorem cellDiscreteIntegral2D_eq_sum_x (Δx Δy : ℝ) (k : ℕ)
    (U : Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ) :
    cellDiscreteIntegral2D Δx Δy k U = ∑ q : Fin (k + 1),
      gllCellWeights Δy k q • discreteMass (gllCellWeights Δx k) (fun p ↦ U p q) := by
  ext c
  simp only [cellDiscreteIntegral2D_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    discreteMass_apply, gllCellWeights_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring

/-- Column-wise Fubini decomposition of `cellDiscreteIntegral2D` into `y`-line `discreteMass`. -/
theorem cellDiscreteIntegral2D_eq_sum_y (Δx Δy : ℝ) (k : ℕ)
    (U : Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ) :
    cellDiscreteIntegral2D Δx Δy k U = ∑ p : Fin (k + 1),
      gllCellWeights Δx k p • discreteMass (gllCellWeights Δy k) (fun q ↦ U p q) := by
  ext c
  simp only [cellDiscreteIntegral2D_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    discreteMass_apply, gllCellWeights_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

/-- Single-cell 2D discrete GLL entropy integral
`(Δx * Δy / 4) * ∑ q, ∑ p, (ω_p * ω_q) * η (U_{p,q})`. -/
noncomputable def cellDiscreteEntropy2D (Δx Δy : ℝ) (k : ℕ) (η : (Fin 18 → ℝ) → ℝ)
    (U : Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ) : ℝ :=
  ((Δx * Δy) / 4) * ∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
    (DiscontinuousGalerkin.gllRefWeights k p * DiscontinuousGalerkin.gllRefWeights k q) *
      η (U p q)

theorem cellDiscreteEntropy2D_def (Δx Δy : ℝ) (k : ℕ) (η : (Fin 18 → ℝ) → ℝ) :
    cellDiscreteEntropy2D Δx Δy k η = fun U ↦ ((Δx * Δy) / 4) * ∑ q : Fin (k + 1),
      ∑ p : Fin (k + 1), (DiscontinuousGalerkin.gllRefWeights k p *
        DiscontinuousGalerkin.gllRefWeights k q) * η (U p q) := by rfl

@[simp, grind =] theorem cellDiscreteEntropy2D_apply (Δx Δy : ℝ) (k : ℕ)
    (η : (Fin 18 → ℝ) → ℝ) (U : Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ) :
    cellDiscreteEntropy2D Δx Δy k η U = ((Δx * Δy) / 4) * ∑ q : Fin (k + 1), ∑ p : Fin (k + 1),
      (DiscontinuousGalerkin.gllRefWeights k p * DiscontinuousGalerkin.gllRefWeights k q) *
        η (U p q) := by rfl

/-- Row-wise Fubini decomposition of `cellDiscreteEntropy2D` into `x`-line `discreteEntropy`. -/
theorem cellDiscreteEntropy2D_eq_sum_x (Δx Δy : ℝ) (k : ℕ) (η : (Fin 18 → ℝ) → ℝ)
    (U : Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ) :
    cellDiscreteEntropy2D Δx Δy k η U = ∑ q : Fin (k + 1),
      gllCellWeights Δy k q * discreteEntropy (gllCellWeights Δx k) η (fun p ↦ U p q) := by
  simp only [cellDiscreteEntropy2D_apply, discreteEntropy_def, gllCellWeights_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring

/-- Column-wise Fubini decomposition of `cellDiscreteEntropy2D` into `y`-line `discreteEntropy`. -/
theorem cellDiscreteEntropy2D_eq_sum_y (Δx Δy : ℝ) (k : ℕ) (η : (Fin 18 → ℝ) → ℝ)
    (U : Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ) :
    cellDiscreteEntropy2D Δx Δy k η U = ∑ p : Fin (k + 1),
      gllCellWeights Δx k p * discreteEntropy (gllCellWeights Δy k) η (fun q ↦ U p q) := by
  simp only [cellDiscreteEntropy2D_apply, discreteEntropy_def, gllCellWeights_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

/-- Global 2D discrete conservative integral summed over all `Nx × Ny` cells of `M`. -/
noncomputable def totalDiscreteIntegral2D {Nx Ny : ℕ} (M : Mesh2D Nx Ny) (k : ℕ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ) : Fin 18 → ℝ :=
  ∑ j : Fin Ny, ∑ i : Fin Nx,
    cellDiscreteIntegral2D (M.cellStepX i) (M.cellStepY j) k (U i j)

theorem totalDiscreteIntegral2D_def {Nx Ny : ℕ} (M : Mesh2D Nx Ny) (k : ℕ) :
    totalDiscreteIntegral2D M k = fun U ↦ ∑ j : Fin Ny, ∑ i : Fin Nx,
      cellDiscreteIntegral2D (M.cellStepX i) (M.cellStepY j) k (U i j) := by rfl

@[simp, grind =] theorem totalDiscreteIntegral2D_apply {Nx Ny : ℕ} (M : Mesh2D Nx Ny) (k : ℕ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ) (c : Fin 18) :
    totalDiscreteIntegral2D M k U c = ∑ j : Fin Ny, ∑ i : Fin Nx,
      cellDiscreteIntegral2D (M.cellStepX i) (M.cellStepY j) k (U i j) c := by
  simp [totalDiscreteIntegral2D_def, Finset.sum_apply]

/-- Row-wise decomposition of `totalDiscreteIntegral2D` into 1D `totalDiscreteMass` lines. -/
theorem totalDiscreteIntegral2D_eq_sum_x {Nx Ny : ℕ} (M : Mesh2D Nx Ny) (k : ℕ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ) :
    totalDiscreteIntegral2D M k U = ∑ j : Fin Ny, ∑ q : Fin (k + 1),
      gllCellWeights (M.cellStepY j) k q •
        totalDiscreteMass (fun i ↦ gllCellWeights (M.cellStepX i) k) (fun i p ↦ U i j p q) := by
  simp only [totalDiscreteIntegral2D_def, cellDiscreteIntegral2D_eq_sum_x, totalDiscreteMass_def,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm

/-- Column-wise decomposition of `totalDiscreteIntegral2D` into 1D `totalDiscreteMass` lines. -/
theorem totalDiscreteIntegral2D_eq_sum_y {Nx Ny : ℕ} (M : Mesh2D Nx Ny) (k : ℕ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ) :
    totalDiscreteIntegral2D M k U = ∑ i : Fin Nx, ∑ p : Fin (k + 1),
      gllCellWeights (M.cellStepX i) k p •
        totalDiscreteMass (fun j ↦ gllCellWeights (M.cellStepY j) k) (fun j q ↦ U i j p q) := by
  simp only [totalDiscreteIntegral2D_def, cellDiscreteIntegral2D_eq_sum_y, totalDiscreteMass_def,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

/-- Global 2D discrete entropy integral summed over all `Nx × Ny` cells of `M`. -/
noncomputable def totalDiscreteEntropy2D {Nx Ny : ℕ} (M : Mesh2D Nx Ny) (k : ℕ)
    (η : (Fin 18 → ℝ) → ℝ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ) : ℝ :=
  ∑ j : Fin Ny, ∑ i : Fin Nx,
    cellDiscreteEntropy2D (M.cellStepX i) (M.cellStepY j) k η (U i j)

theorem totalDiscreteEntropy2D_def {Nx Ny : ℕ} (M : Mesh2D Nx Ny) (k : ℕ)
    (η : (Fin 18 → ℝ) → ℝ) :
    totalDiscreteEntropy2D M k η = fun U ↦ ∑ j : Fin Ny, ∑ i : Fin Nx,
      cellDiscreteEntropy2D (M.cellStepX i) (M.cellStepY j) k η (U i j) := by rfl

@[simp, grind =] theorem totalDiscreteEntropy2D_apply {Nx Ny : ℕ} (M : Mesh2D Nx Ny) (k : ℕ)
    (η : (Fin 18 → ℝ) → ℝ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ) :
    totalDiscreteEntropy2D M k η U = ∑ j : Fin Ny, ∑ i : Fin Nx,
      cellDiscreteEntropy2D (M.cellStepX i) (M.cellStepY j) k η (U i j) := by rfl

/-- Row-wise decomposition of `totalDiscreteEntropy2D` into 1D `totalDiscreteEntropy` lines. -/
theorem totalDiscreteEntropy2D_eq_sum_x {Nx Ny : ℕ} (M : Mesh2D Nx Ny) (k : ℕ)
    (η : (Fin 18 → ℝ) → ℝ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ) :
    totalDiscreteEntropy2D M k η U = ∑ j : Fin Ny, ∑ q : Fin (k + 1),
      gllCellWeights (M.cellStepY j) k q *
        totalDiscreteEntropy (fun i ↦ gllCellWeights (M.cellStepX i) k) η
          (fun i p ↦ U i j p q) := by
  simp only [totalDiscreteEntropy2D_apply, cellDiscreteEntropy2D_eq_sum_x,
    totalDiscreteEntropy_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm

/-- Column-wise decomposition of `totalDiscreteEntropy2D` into 1D `totalDiscreteEntropy` lines.
-/
theorem totalDiscreteEntropy2D_eq_sum_y {Nx Ny : ℕ} (M : Mesh2D Nx Ny) (k : ℕ)
    (η : (Fin 18 → ℝ) → ℝ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ) :
    totalDiscreteEntropy2D M k η U = ∑ i : Fin Nx, ∑ p : Fin (k + 1),
      gllCellWeights (M.cellStepX i) k p *
        totalDiscreteEntropy (fun j ↦ gllCellWeights (M.cellStepY j) k) η
          (fun j q ↦ U i j p q) := by
  simp only [totalDiscreteEntropy2D_apply, cellDiscreteEntropy2D_eq_sum_y,
    totalDiscreteEntropy_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

end MeshAndIntegrals2D

/-! ### 2. 2D Semi-Discrete Scheme `\eqref{scheme_2D}` & Notations `\eqref{notations_2D}` -/
section Scheme2DDefs

/-- `x`-directional boundary flux vector `f^x_{*, p, q}` (`\eqref{notations_2D}`, lines 1088–1095).
-/
def boundaryFluxStar2DX (k : ℕ) (fHatXL fHatXR : Fin (k + 1) → Fin 18 → ℝ)
    (p q : Fin (k + 1)) : Fin 18 → ℝ :=
  boundaryFluxStar k (fHatXL q) (fHatXR q) p

theorem boundaryFluxStar2DX_def (k : ℕ) (fHatXL fHatXR : Fin (k + 1) → Fin 18 → ℝ) :
    boundaryFluxStar2DX k fHatXL fHatXR =
      fun p q ↦ boundaryFluxStar k (fHatXL q) (fHatXR q) p := by rfl

@[simp, grind =] theorem boundaryFluxStar2DX_apply (k : ℕ)
    (fHatXL fHatXR : Fin (k + 1) → Fin 18 → ℝ) (p q : Fin (k + 1)) :
    boundaryFluxStar2DX k fHatXL fHatXR p q =
      boundaryFluxStar k (fHatXL q) (fHatXR q) p := by rfl

/-- `y`-directional boundary flux vector `f^y_{*, p, q}` (`\eqref{notations_2D}`, lines 1096–1103).
-/
def boundaryFluxStar2DY (k : ℕ) (fHatYB fHatYT : Fin (k + 1) → Fin 18 → ℝ)
    (p q : Fin (k + 1)) : Fin 18 → ℝ :=
  boundaryFluxStar k (fHatYB p) (fHatYT p) q

theorem boundaryFluxStar2DY_def (k : ℕ) (fHatYB fHatYT : Fin (k + 1) → Fin 18 → ℝ) :
    boundaryFluxStar2DY k fHatYB fHatYT =
      fun p q ↦ boundaryFluxStar k (fHatYB p) (fHatYT p) q := by rfl

@[simp, grind =] theorem boundaryFluxStar2DY_apply (k : ℕ)
    (fHatYB fHatYT : Fin (k + 1) → Fin 18 → ℝ) (p q : Fin (k + 1)) :
    boundaryFluxStar2DY k fHatYB fHatYT p q =
      boundaryFluxStar k (fHatYB p) (fHatYT p) q := by rfl

/-- Single-cell 2D semi-discrete flux-differencing DG right-hand side (`\eqref{scheme_2D}`). -/
noncomputable def scheme2DCellRHS (k : ℕ) (Δx Δy : ℝ)
    (fx fy : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fVolX fVolY : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (S : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fHatXL fHatXR fHatYB fHatYT : Fin (k + 1) → Fin 18 → ℝ)
    (U : Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ)
    (p q : Fin (k + 1)) : Fin 18 → ℝ :=
  -(2 / Δx) • ((2 : ℝ) • ∑ m : Fin (k + 1), gllDiffMatrix k p m • fVolX (U p q) (U m q) -
    (boundaryTau k p / DiscontinuousGalerkin.gllRefWeights k p) •
      (fx (U p q) - boundaryFluxStar2DX k fHatXL fHatXR p q)) -
  (2 / Δy) • ((2 : ℝ) • ∑ m : Fin (k + 1), gllDiffMatrix k q m • fVolY (U p q) (U p m) -
    (boundaryTau k q / DiscontinuousGalerkin.gllRefWeights k q) •
      (fy (U p q) - boundaryFluxStar2DY k fHatYB fHatYT p q)) +
  S (U p q)

theorem scheme2DCellRHS_def (k : ℕ) (Δx Δy : ℝ)
    (fx fy : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fVolX fVolY : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (S : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fHatXL fHatXR fHatYB fHatYT : Fin (k + 1) → Fin 18 → ℝ)
    (U : Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ) :
    scheme2DCellRHS k Δx Δy fx fy fVolX fVolY S fHatXL fHatXR fHatYB fHatYT U = fun p q ↦
      -(2 / Δx) • ((2 : ℝ) • ∑ m : Fin (k + 1), gllDiffMatrix k p m • fVolX (U p q) (U m q) -
        (boundaryTau k p / DiscontinuousGalerkin.gllRefWeights k p) •
          (fx (U p q) - boundaryFluxStar2DX k fHatXL fHatXR p q)) -
      (2 / Δy) • ((2 : ℝ) • ∑ m : Fin (k + 1), gllDiffMatrix k q m • fVolY (U p q) (U p m) -
        (boundaryTau k q / DiscontinuousGalerkin.gllRefWeights k q) •
          (fy (U p q) - boundaryFluxStar2DY k fHatYB fHatYT p q)) +
      S (U p q) := by rfl

@[simp, grind =] theorem scheme2DCellRHS_apply (k : ℕ) (Δx Δy : ℝ)
    (fx fy : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fVolX fVolY : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (S : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fHatXL fHatXR fHatYB fHatYT : Fin (k + 1) → Fin 18 → ℝ)
    (U : Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ)
    (p q : Fin (k + 1)) :
    scheme2DCellRHS k Δx Δy fx fy fVolX fVolY S fHatXL fHatXR fHatYB fHatYT U p q =
      -(2 / Δx) • ((2 : ℝ) • ∑ m : Fin (k + 1), gllDiffMatrix k p m • fVolX (U p q) (U m q) -
        (boundaryTau k p / DiscontinuousGalerkin.gllRefWeights k p) •
          (fx (U p q) - boundaryFluxStar2DX k fHatXL fHatXR p q)) -
      (2 / Δy) • ((2 : ℝ) • ∑ m : Fin (k + 1), gllDiffMatrix k q m • fVolY (U p q) (U p m) -
        (boundaryTau k q / DiscontinuousGalerkin.gllRefWeights k q) •
          (fy (U p q) - boundaryFluxStar2DY k fHatYB fHatYT p q)) +
      S (U p q) := by rfl

/-- Tensor-product decomposition identifying `scheme2DCellRHS` with the sum of directional 1D
`fluxDiffRHS` operators plus the nodal source `S (U p q)`. -/
theorem scheme2DCellRHS_eq_fluxDiffRHS {k : ℕ} (hk : 1 ≤ k) {Δx Δy : ℝ}
    (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0) (fx fy : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fVolX fVolY : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (S : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fHatXL fHatXR fHatYB fHatYT : Fin (k + 1) → Fin 18 → ℝ)
    (U : Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ)
    (p q : Fin (k + 1)) :
    scheme2DCellRHS k Δx Δy fx fy fVolX fVolY S fHatXL fHatXR fHatYB fHatYT U p q =
      fluxDiffRHS (gllCellWeights Δx k) (gllCellDiffMatrix Δx k) fx fVolX
          (fHatXL q) (fHatXR q) (fun p' ↦ U p' q) p +
        fluxDiffRHS (gllCellWeights Δy k) (gllCellDiffMatrix Δy k) fy fVolY
          (fHatYB p) (fHatYT p) (fun q' ↦ U p q') q +
        S (U p q) := by
  have hx := fluxDiffRHS_gllCell_eq hk hΔx fx fVolX (fHatXL q) (fHatXR q) (fun p' ↦ U p' q) p
  have hy := fluxDiffRHS_gllCell_eq hk hΔy fy fVolY (fHatYB p) (fHatYT p) (fun q' ↦ U p q') q
  rw [scheme2DCellRHS_apply, boundaryFluxStar2DX_apply, boundaryFluxStar2DY_apply, hx, hy]
  simp only [sub_eq_add_neg, neg_smul]

/-- Multi-cell coupled 2D semi-discrete DG right-hand side on `M : Mesh2D Nx Ny`. -/
noncomputable def scheme2DCoupledRHS {Nx Ny : ℕ} (M : Mesh2D Nx Ny) (k : ℕ)
    (fx fy : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fVolX fVolY fSurfX fSurfY : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (S : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fBdyXL fBdyXR : Fin Ny → Fin (k + 1) → Fin 18 → ℝ)
    (fBdyYB fBdyYT : Fin Nx → Fin (k + 1) → Fin 18 → ℝ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ)
    (i : Fin Nx) (j : Fin Ny) (p q : Fin (k + 1)) : Fin 18 → ℝ :=
  scheme2DCellRHS k (M.cellStepX i) (M.cellStepY j) fx fy fVolX fVolY S
    (fun q' ↦ coupledSurfaceFluxLeft fSurfX (fBdyXL j q') (fun i' p' ↦ U i' j p' q') i)
    (fun q' ↦ coupledSurfaceFluxRight fSurfX (fBdyXR j q') (fun i' p' ↦ U i' j p' q') i)
    (fun p' ↦ coupledSurfaceFluxLeft fSurfY (fBdyYB i p') (fun j' q' ↦ U i j' p' q') j)
    (fun p' ↦ coupledSurfaceFluxRight fSurfY (fBdyYT i p') (fun j' q' ↦ U i j' p' q') j)
    (U i j) p q

theorem scheme2DCoupledRHS_def {Nx Ny : ℕ} (M : Mesh2D Nx Ny) (k : ℕ)
    (fx fy : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fVolX fVolY fSurfX fSurfY : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (S : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fBdyXL fBdyXR : Fin Ny → Fin (k + 1) → Fin 18 → ℝ)
    (fBdyYB fBdyYT : Fin Nx → Fin (k + 1) → Fin 18 → ℝ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ) :
    scheme2DCoupledRHS M k fx fy fVolX fVolY fSurfX fSurfY S fBdyXL fBdyXR fBdyYB fBdyYT U =
      fun i j p q ↦ scheme2DCellRHS k (M.cellStepX i) (M.cellStepY j) fx fy fVolX fVolY S
        (fun q' ↦ coupledSurfaceFluxLeft fSurfX (fBdyXL j q') (fun i' p' ↦ U i' j p' q') i)
        (fun q' ↦ coupledSurfaceFluxRight fSurfX (fBdyXR j q') (fun i' p' ↦ U i' j p' q') i)
        (fun p' ↦ coupledSurfaceFluxLeft fSurfY (fBdyYB i p') (fun j' q' ↦ U i j' p' q') j)
        (fun p' ↦ coupledSurfaceFluxRight fSurfY (fBdyYT i p') (fun j' q' ↦ U i j' p' q') j)
        (U i j) p q := by rfl

@[simp, grind =] theorem scheme2DCoupledRHS_apply {Nx Ny : ℕ} (M : Mesh2D Nx Ny) (k : ℕ)
    (fx fy : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fVolX fVolY fSurfX fSurfY : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (S : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fBdyXL fBdyXR : Fin Ny → Fin (k + 1) → Fin 18 → ℝ)
    (fBdyYB fBdyYT : Fin Nx → Fin (k + 1) → Fin 18 → ℝ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ)
    (i : Fin Nx) (j : Fin Ny) (p q : Fin (k + 1)) :
    scheme2DCoupledRHS M k fx fy fVolX fVolY fSurfX fSurfY S fBdyXL fBdyXR fBdyYB fBdyYT U i j p q =
      scheme2DCellRHS k (M.cellStepX i) (M.cellStepY j) fx fy fVolX fVolY S
        (fun q' ↦ coupledSurfaceFluxLeft fSurfX (fBdyXL j q') (fun i' p' ↦ U i' j p' q') i)
        (fun q' ↦ coupledSurfaceFluxRight fSurfX (fBdyXR j q') (fun i' p' ↦ U i' j p' q') i)
        (fun p' ↦ coupledSurfaceFluxLeft fSurfY (fBdyYB i p') (fun j' q' ↦ U i j' p' q') j)
        (fun p' ↦ coupledSurfaceFluxRight fSurfY (fBdyYT i p') (fun j' q' ↦ U i j' p' q') j)
        (U i j) p q := by rfl

/-- Tensor-product bridge identifying `scheme2DCoupledRHS` with row/column `coupledFluxDiffRHS`
operators plus `S (U i j p q)` for `1 ≤ k`. -/
theorem scheme2DCoupledRHS_eq_coupledFluxDiffRHS {Nx Ny k : ℕ} (hk : 1 ≤ k) (M : Mesh2D Nx Ny)
    (fx fy : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fVolX fVolY fSurfX fSurfY : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (S : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fBdyXL fBdyXR : Fin Ny → Fin (k + 1) → Fin 18 → ℝ)
    (fBdyYB fBdyYT : Fin Nx → Fin (k + 1) → Fin 18 → ℝ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ)
    (i : Fin Nx) (j : Fin Ny) (p q : Fin (k + 1)) :
    scheme2DCoupledRHS M k fx fy fVolX fVolY fSurfX fSurfY S fBdyXL fBdyXR fBdyYB fBdyYT U i j p q =
      coupledFluxDiffRHS (fun r ↦ gllCellWeights (M.cellStepX r) k)
          (fun r ↦ gllCellDiffMatrix (M.cellStepX r) k) fx fVolX fSurfX
          (fBdyXL j q) (fBdyXR j q) (fun i' p' ↦ U i' j p' q) i p +
        coupledFluxDiffRHS (fun s ↦ gllCellWeights (M.cellStepY s) k)
          (fun s ↦ gllCellDiffMatrix (M.cellStepY s) k) fy fVolY fSurfY
          (fBdyYB i p) (fBdyYT i p) (fun j' q' ↦ U i j' p q') j q +
        S (U i j p q) := by
  rw [scheme2DCoupledRHS_apply,
    scheme2DCellRHS_eq_fluxDiffRHS hk (M.cellStepX_pos i).ne' (M.cellStepY_pos j).ne',
    coupledFluxDiffRHS_apply, coupledFluxDiffRHS_apply]

/-- Periodic wrap-around `x`-boundary flux along row `(j, q)`. -/
def periodicBoundaryFlux2DX {Nx Ny k : ℕ}
    (fSurfX : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ)
    (j : Fin Ny) (q : Fin (k + 1)) : Fin 18 → ℝ :=
  if hNx : 0 < Nx then
    fSurfX (U ⟨Nx - 1, by omega⟩ j (Fin.last k) q) (U ⟨0, hNx⟩ j 0 q)
  else 0

theorem periodicBoundaryFlux2DX_def {Nx Ny k : ℕ}
    (fSurfX : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ) :
    periodicBoundaryFlux2DX (Nx := Nx) (Ny := Ny) (k := k) fSurfX = fun U j q ↦
      if hNx : 0 < Nx then
        fSurfX (U ⟨Nx - 1, by omega⟩ j (Fin.last k) q) (U ⟨0, hNx⟩ j 0 q)
      else 0 := by rfl

@[simp, grind =] theorem periodicBoundaryFlux2DX_apply {Nx Ny k : ℕ}
    (fSurfX : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ)
    (j : Fin Ny) (q : Fin (k + 1)) :
    periodicBoundaryFlux2DX fSurfX U j q =
      if hNx : 0 < Nx then
        fSurfX (U ⟨Nx - 1, by omega⟩ j (Fin.last k) q) (U ⟨0, hNx⟩ j 0 q)
      else 0 := by rfl

/-- Explicit wrap-around evaluation of `periodicBoundaryFlux2DX` when `0 < Nx`. -/
theorem periodicBoundaryFlux2DX_of_pos {Nx Ny k : ℕ} (hNx : 0 < Nx)
    (fSurfX : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ)
    (j : Fin Ny) (q : Fin (k + 1)) :
    periodicBoundaryFlux2DX fSurfX U j q =
      fSurfX (U ⟨Nx - 1, by omega⟩ j (Fin.last k) q) (U ⟨0, hNx⟩ j 0 q) := by
  simp [periodicBoundaryFlux2DX_apply, hNx]

/-- Periodic wrap-around `y`-boundary flux along column `(i, p)`. -/
def periodicBoundaryFlux2DY {Nx Ny k : ℕ}
    (fSurfY : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ)
    (i : Fin Nx) (p : Fin (k + 1)) : Fin 18 → ℝ :=
  if hNy : 0 < Ny then
    fSurfY (U i ⟨Ny - 1, by omega⟩ p (Fin.last k)) (U i ⟨0, hNy⟩ p 0)
  else 0

theorem periodicBoundaryFlux2DY_def {Nx Ny k : ℕ}
    (fSurfY : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ) :
    periodicBoundaryFlux2DY (Nx := Nx) (Ny := Ny) (k := k) fSurfY = fun U i p ↦
      if hNy : 0 < Ny then
        fSurfY (U i ⟨Ny - 1, by omega⟩ p (Fin.last k)) (U i ⟨0, hNy⟩ p 0)
      else 0 := by rfl

@[simp, grind =] theorem periodicBoundaryFlux2DY_apply {Nx Ny k : ℕ}
    (fSurfY : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ)
    (i : Fin Nx) (p : Fin (k + 1)) :
    periodicBoundaryFlux2DY fSurfY U i p =
      if hNy : 0 < Ny then
        fSurfY (U i ⟨Ny - 1, by omega⟩ p (Fin.last k)) (U i ⟨0, hNy⟩ p 0)
      else 0 := by rfl

/-- Explicit wrap-around evaluation of `periodicBoundaryFlux2DY` when `0 < Ny`. -/
theorem periodicBoundaryFlux2DY_of_pos {Nx Ny k : ℕ} (hNy : 0 < Ny)
    (fSurfY : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ)
    (i : Fin Nx) (p : Fin (k + 1)) :
    periodicBoundaryFlux2DY fSurfY U i p =
      fSurfY (U i ⟨Ny - 1, by omega⟩ p (Fin.last k)) (U i ⟨0, hNy⟩ p 0) := by
  simp [periodicBoundaryFlux2DY_apply, hNy]

/-- Doubly-periodic multi-cell 2D semi-discrete DG right-hand side on `M : Mesh2D Nx Ny`. -/
noncomputable def scheme2DPeriodicRHS {Nx Ny : ℕ} (M : Mesh2D Nx Ny) (k : ℕ)
    (fx fy : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fVolX fVolY fSurfX fSurfY : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (S : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ)
    (i : Fin Nx) (j : Fin Ny) (p q : Fin (k + 1)) : Fin 18 → ℝ :=
  scheme2DCoupledRHS M k fx fy fVolX fVolY fSurfX fSurfY S
    (periodicBoundaryFlux2DX fSurfX U) (periodicBoundaryFlux2DX fSurfX U)
    (periodicBoundaryFlux2DY fSurfY U) (periodicBoundaryFlux2DY fSurfY U) U i j p q

theorem scheme2DPeriodicRHS_def {Nx Ny : ℕ} (M : Mesh2D Nx Ny) (k : ℕ)
    (fx fy : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fVolX fVolY fSurfX fSurfY : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (S : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ) :
    scheme2DPeriodicRHS M k fx fy fVolX fVolY fSurfX fSurfY S U = fun i j p q ↦
      scheme2DCoupledRHS M k fx fy fVolX fVolY fSurfX fSurfY S
        (periodicBoundaryFlux2DX fSurfX U) (periodicBoundaryFlux2DX fSurfX U)
        (periodicBoundaryFlux2DY fSurfY U) (periodicBoundaryFlux2DY fSurfY U) U i j p q := by rfl

@[simp, grind =] theorem scheme2DPeriodicRHS_apply {Nx Ny : ℕ} (M : Mesh2D Nx Ny) (k : ℕ)
    (fx fy : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fVolX fVolY fSurfX fSurfY : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (S : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ)
    (i : Fin Nx) (j : Fin Ny) (p q : Fin (k + 1)) :
    scheme2DPeriodicRHS M k fx fy fVolX fVolY fSurfX fSurfY S U i j p q =
      scheme2DCoupledRHS M k fx fy fVolX fVolY fSurfX fSurfY S
        (periodicBoundaryFlux2DX fSurfX U) (periodicBoundaryFlux2DX fSurfX U)
        (periodicBoundaryFlux2DY fSurfY U) (periodicBoundaryFlux2DY fSurfY U) U i j p q := by rfl

/-- Bridge identifying `scheme2DPeriodicRHS` with `coupledFluxDiffRHS` under periodic outer
fluxes plus `S (U i j p q)`. -/
theorem scheme2DPeriodicRHS_eq_coupledFluxDiffRHS {Nx Ny k : ℕ} (hk : 1 ≤ k) (M : Mesh2D Nx Ny)
    (fx fy : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fVolX fVolY fSurfX fSurfY : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (S : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ)
    (i : Fin Nx) (j : Fin Ny) (p q : Fin (k + 1)) :
    scheme2DPeriodicRHS M k fx fy fVolX fVolY fSurfX fSurfY S U i j p q =
      coupledFluxDiffRHS (fun r ↦ gllCellWeights (M.cellStepX r) k)
          (fun r ↦ gllCellDiffMatrix (M.cellStepX r) k) fx fVolX fSurfX
          (periodicBoundaryFlux2DX fSurfX U j q) (periodicBoundaryFlux2DX fSurfX U j q)
          (fun i' p' ↦ U i' j p' q) i p +
        coupledFluxDiffRHS (fun s ↦ gllCellWeights (M.cellStepY s) k)
          (fun s ↦ gllCellDiffMatrix (M.cellStepY s) k) fy fVolY fSurfY
          (periodicBoundaryFlux2DY fSurfY U i p) (periodicBoundaryFlux2DY fSurfY U i p)
          (fun j' q' ↦ U i j' p q') j q +
        S (U i j p q) :=
  scheme2DCoupledRHS_eq_coupledFluxDiffRHS hk M fx fy fVolX fVolY fSurfX fSurfY S _ _ _ _ U i j p q

end Scheme2DDefs

namespace Internal

/-- Cell-level FSBP property on cell `i` of `M : Mesh1D N` for `1 ≤ k`. -/
lemma isFSBP_mesh1DCell {N k : ℕ} (hk : 1 ≤ k) (M : Mesh1D N) (i : Fin N) :
    IsFSBPOperator (polySubmodule k) (gllCellNodes (M.xLeft i) (M.xRight i) k)
      (gllCellWeights (M.cellStep i) k) (gllCellDiffMatrix (M.cellStep i) k) := by
  rw [Mesh1D.cellStep_apply]; exact isFSBPOperator_gllCell hk (M.xLeft_lt_xRight i)

/-- Neutral two-fluid plasma source (`r_i = r_e = 0`) vanishes identically. -/
lemma plasmaSource_zero_of_neutral (γi γe χ : ℝ) (U : Fin 18 → ℝ) :
    plasmaSource γi γe 0 0 χ U = 0 := by
  ext c; fin_cases c <;>
    simp [plasmaSource_apply, fin18OfBlocks_apply, chargeDensity_apply, currentDensity_zero,
      currentDensity_one, currentDensity_two]

end Internal

end Papers.arxiv_2310_09566
