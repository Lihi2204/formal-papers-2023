module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Schlüter, Henning Müller, Sikang Yan, Erik Faust, Ralf Müller, "A Lattice Boltzmann
Method for Elastic Solids Under Plane Strain Deformation", arXiv:2301.00228 (v1),
https://arxiv.org/abs/2301.00228v1. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.PlanarElasticScattering.HelmholtzDecomposition
public import PaperLib.NumericalAnalysis.FiniteVolume.LatticeBoltzmann.D2Q5Wave
public import PaperLib.NumericalAnalysis.TimeIntegration.Newmark
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian2D
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Shared Definitions for Plane Strain Lattice Boltzmann Method (`arXiv:2301.00228v1`)

Core types, canonical `PaperLib` operator bridges, continuum plane strain elastodynamic
predicates, D2Q5 wave-equation LBM parameters, explicit Newmark and Dirichlet/Neumann boundary
operators, consistency error measure, and coupled discrete grid solver state for
Schlüter, Müller, Yan, Faust, and Müller (`arXiv:2301.00228v1`).
-/

public section

namespace Papers.arxiv_2301_00228

open Elasticity PaperLib.NumericalAnalysis.LatticeBoltzmann Matrix

/-- Construct a 2D real Euclidean vector from its two coordinates. -/
@[expose] noncomputable def planarRealVecMk (x₀ x₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x₀, x₁]

/-- Definitional unfolding of `planarRealVecMk`. -/
theorem planarRealVecMk_def (x₀ x₁ : ℝ) :
    planarRealVecMk x₀ x₁ = WithLp.toLp 2 ![x₀, x₁] := rfl

/-- Zeroth coordinate of `planarRealVecMk`. -/
@[simp]
theorem planarRealVecMk_zero_apply (x₀ x₁ : ℝ) :
    planarRealVecMk x₀ x₁ 0 = x₀ := rfl

/-- First coordinate of `planarRealVecMk`. -/
@[simp]
theorem planarRealVecMk_one_apply (x₀ x₁ : ℝ) :
    planarRealVecMk x₀ x₁ 1 = x₁ := rfl

/-! ### 1. Continuum Plane Strain Operators and PDE Predicates -/

/-- Coordinate partial derivative `∂_j f(x) = Df(x)(e_j)` of a real planar scalar field. -/
@[expose] noncomputable def realPartial (j : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ f x (planarBasis j)

/-- Real planar gradient `∇f(x) = (∂_0 f(x), ∂_1 f(x))`. -/
@[expose] noncomputable def realGrad (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarRealVecMk (realPartial 0 f x) (realPartial 1 f x)

/-- Rotated planar gradient `∇^⊥ ψ(x) = (∂_1 ψ(x), -∂_0 ψ(x))` representing `∇ × (ψ e_z)`. -/
@[expose] noncomputable def realRotGrad (psi : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarRealVecMk (realPartial 1 psi x) (-realPartial 0 psi x)

/-- Real planar divergence `φ = ∇ · u = ∂_0 u_0 + ∂_1 u_1`. -/
@[expose] noncomputable def realDiv (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  realPartial 0 (fun y ↦ u y 0) x + realPartial 1 (fun y ↦ u y 1) x

/-- Real planar scalar curl `ψ = (∇ × u)_z = ∂_0 u_1 - ∂_1 u_0`. -/
@[expose] noncomputable def realCurl (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  realPartial 0 (fun y ↦ u y 1) x - realPartial 1 (fun y ↦ u y 0) x

/-- Real planar scalar Laplacian `Δf = ∂_0^2 f + ∂_1^2 f`. -/
@[expose] noncomputable def realScalarLaplacian (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  realPartial 0 (realPartial 0 f) x + realPartial 1 (realPartial 1 f) x

/-- Real planar vector Laplacian `Δu = (Δu_0, Δu_1)`. -/
@[expose]
noncomputable def realVecLaplacian (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarRealVecMk (realScalarLaplacian (fun y ↦ u y 0) x)
    (realScalarLaplacian (fun y ↦ u y 1) x)

/-- Linearized symmetric `2 × 2` strain tensor `ε(u) = (1/2)(∇u + (∇u)^T)`. -/
@[expose]
noncomputable def realStrainTensor (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    (2 : ℝ)⁻¹ * (realPartial j (fun y ↦ u y i) x + realPartial i (fun y ↦ u y j) x)

/-- Plane strain Hooke Cauchy stress tensor `σ(u) = λ tr(ε(u)) I + 2μ ε(u)`. -/
@[expose] noncomputable def realCauchyStress (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (lam * (realStrainTensor u x).trace) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
    (2 * mu) • realStrainTensor u x

/-- Real planar Lamé–Navier operator `L_{λ,μ} u = (λ + μ)∇(∇ · u) + μ Δu`. -/
@[expose] noncomputable def realLameNavierOp (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (lam + mu) • realGrad (realDiv u) x + mu • realVecLaplacian u x

/-- Row-wise Cauchy stress divergence `(∇ · σ(u))_i = ∑_j ∂_j σ_{ij}`. -/
@[expose] noncomputable def realStressDiv (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarRealVecMk
    (∑ j : Fin 2, realPartial j (fun y ↦ realCauchyStress lam mu u y 0 j) x)
    (∑ j : Fin 2, realPartial j (fun y ↦ realCauchyStress lam mu u y 1 j) x)

/-- First time derivative `∂_t F(x, t)`. -/
@[expose] noncomputable def timeDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : EuclideanSpace ℝ (Fin 2) → ℝ → E) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : E :=
  deriv (F x) t

/-- Second time derivative `∂_t^2 F(x, t)`. -/
@[expose] noncomputable def timeSecondDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : EuclideanSpace ℝ (Fin 2) → ℝ → E) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : E :=
  deriv (timeDeriv F x) t

/-- Cauchy equation of motion `∇ · σ(u) = ρ ∂_t^2 u` at `(x, t)`. -/
@[expose] def SatisfiesCauchyMotionAt (lam mu rho : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : Prop :=
  realStressDiv lam mu (fun y ↦ u y t) x = rho • timeSecondDeriv u x t

/-- Navier–Cauchy equation `(λ + μ)∇(∇ · u) + μ Δu = ρ ∂_t^2 u` at `(x, t)`. -/
@[expose] def SatisfiesNavierCauchyAt (lam mu rho : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : Prop :=
  realLameNavierOp lam mu (fun y ↦ u y t) x = rho • timeSecondDeriv u x t

/-- Wave-speed Navier–Cauchy equation `c_d^2 ∇(∇ · u) - c_s^2 ∇^⊥(∇ × u) = ∂_t^2 u`. -/
@[expose] def SatisfiesWaveNavierAt (c_d c_s : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : Prop :=
  c_d ^ 2 • realGrad (realDiv (fun y ↦ u y t)) x -
      c_s ^ 2 • realRotGrad (realCurl (fun y ↦ u y t)) x =
    timeSecondDeriv u x t

/-- Potential-form Navier–Cauchy equation `c_d^2 ∇φ - c_s^2 ∇^⊥ ψ = ∂_t^2 u` (Eq. (8)). -/
@[expose] def SatisfiesPotentialNavierAt (c_d c_s : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (phi psi : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : Prop :=
  c_d ^ 2 • realGrad (fun y ↦ phi y t) x -
      c_s ^ 2 • realRotGrad (fun y ↦ psi y t) x =
    timeSecondDeriv u x t

/-- Scalar two-dimensional wave equation `c^2 Δw(x, t) = ∂_t^2 w(x, t)` at `(x, t)`. -/
@[expose] def SatisfiesScalarWaveAt (c : ℝ) (w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : Prop :=
  c ^ 2 * realScalarLaplacian (fun y ↦ w y t) x = timeSecondDeriv w x t

/-- Helmholtz potential synthesis `u = ∇Φ + ∇^⊥ Ψ` from scalar potentials `Φ, Ψ`. -/
@[expose] noncomputable def helmholtzPotentialField
    (Phi Psi : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  realGrad (fun y ↦ Phi y t) x + realRotGrad (fun y ↦ Psi y t) x

/-! ### 2. Canonical D2Q5 Lattice Boltzmann Aliases and Coupled Parameter Structure -/

/-- Discrete index type `Fin 5` for D2Q5 lattice velocities. -/
abbrev D2Q5Dir : Type := Fin 5
/-- Opposite D2Q5 lattice direction involution (`PaperLib` canonical carrier). -/
abbrev d2q5Opp : D2Q5Dir → D2Q5Dir := PaperLib.NumericalAnalysis.LatticeBoltzmann.d2q5Opp
/-- Integer lattice shift `(e_{α,x}, e_{α,y}) ∈ ℤ × ℤ` (`PaperLib` canonical carrier). -/
abbrev d2q5Shift : D2Q5Dir → ℤ × ℤ := PaperLib.NumericalAnalysis.LatticeBoltzmann.d2q5Shift
/-- Physical D2Q5 lattice velocity vector `c^α ∈ ℝ^2` (`PaperLib` canonical carrier). -/
noncomputable abbrev d2q5Vel : ℝ → D2Q5Dir → EuclideanSpace ℝ (Fin 2) :=
  PaperLib.NumericalAnalysis.LatticeBoltzmann.d2q5Vel
/-- Zeroth moment `∑_α f^α` via `PaperLib.NumericalAnalysis.LatticeBoltzmann.macroDensity`. -/
abbrev macroMoment : (D2Q5Dir → ℝ) → ℝ :=
  PaperLib.NumericalAnalysis.LatticeBoltzmann.macroDensity (Q := 5)
/-- Macroscopic flux `J = ∑_α c^α f^α` via `macroVelocity`. -/
@[expose] noncomputable def macroFlux (c : ℝ) (f : D2Q5Dir → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  PaperLib.NumericalAnalysis.LatticeBoltzmann.macroVelocity (d2q5WaveStencil 0 0 c) f
/-- Chopard D2Q5 wave-equation equilibrium distribution (`PaperLib` canonical carrier). -/
noncomputable abbrev eqDist : ℝ → ℝ → ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → D2Q5Dir → ℝ :=
  PaperLib.NumericalAnalysis.LatticeBoltzmann.waveEqDist
/-- Local D2Q5 equilibrium distribution evaluated from moments of `f`. -/
noncomputable abbrev eqDistOf : ℝ → ℝ → ℝ → ℝ → (D2Q5Dir → ℝ) → D2Q5Dir → ℝ :=
  PaperLib.NumericalAnalysis.LatticeBoltzmann.waveEqDistOf
/-- Admissibility of D2Q5 wave-equation parameters (`PaperLib` canonical predicate). -/
abbrev IsAdmissibleD2Q5Params : ℝ → ℝ → ℝ → Prop :=
  PaperLib.NumericalAnalysis.LatticeBoltzmann.IsWaveEqAdmissible
/-- BGK post-collision distribution (`PaperLib` canonical carrier). -/
noncomputable abbrev bgkCollision : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → (D2Q5Dir → ℝ) → D2Q5Dir → ℝ :=
  PaperLib.NumericalAnalysis.LatticeBoltzmann.waveBgkCollision
/-- Exact D2Q5 LBM streaming-and-collision solution predicate (`PaperLib` canonical carrier). -/
abbrev IsLBMSolution : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → (ℕ → ℤ × ℤ → D2Q5Dir → ℝ) → Prop :=
  PaperLib.NumericalAnalysis.LatticeBoltzmann.IsD2Q5WaveSolution
/-- Five-point discrete Laplacian on `ℤ^2` (`PaperLib` canonical carrier). -/
abbrev discreteLaplacian2D : (ℤ × ℤ → ℝ) → ℤ × ℤ → ℝ :=
  PaperLib.NumericalAnalysis.LatticeBoltzmann.discreteLaplacian2D
/-- Macroscopic wave speed `(Δh / Δt) √(2a)` from D2Q5 parameter `a`. -/
@[expose] noncomputable def waveSpeedFromParam (dh dt a : ℝ) : ℝ :=
  PaperLib.NumericalAnalysis.LatticeBoltzmann.waveSpeedFromParam a dh dt

/-- Coupled plane-strain D2Q5 LBM parameter configuration (Eq. (24), `templateArxiv.tex:263-270`).
Enforces `0 < aPhi` (tightening `0 ≤ a_φ` in Eq. (24)) so that `Δt = (Δh / c_d) √(2 a_φ) > 0`
and lattice speed `c = Δh / Δt` are well-defined without division by zero. -/
@[ext]
structure PlaneStrainLBMParams where
  /-- Dilatational (longitudinal) wave speed `c_d`. -/
  cDil : ℝ
  /-- Rotational (shear) wave speed `c_s`. -/
  cShear : ℝ
  /-- Spatial lattice spacing `Δh`. -/
  dh : ℝ
  /-- Moving-direction equilibrium weight `a_φ` for the dilatation LBE. -/
  aPhi : ℝ
  /-- Strict positivity `0 < c_s`. -/
  cShear_pos : 0 < cShear
  /-- Strict ordering `c_s < c_d`. -/
  cShear_lt_cDil : cShear < cDil
  /-- Strict positivity `0 < Δh`. -/
  dh_pos : 0 < dh
  /-- Strict positivity `0 < a_φ` (guards `Δt > 0` and `c = Δh / Δt`). -/
  aPhi_pos : 0 < aPhi
  /-- Stability bound `a_φ ≤ 1/4`. -/
  aPhi_le_quarter : aPhi ≤ (1 : ℝ) / 4

/-! ### 3. Newmark Integration, Boundary Handling, Sync, and Coupled Solver State -/

/-- Explicit Newmark scheme (`β = 0, γ = 0, α_m = 0, α_f = 0`) as a `GeneralizedAlphaScheme`. -/
@[expose] def explicitNewmarkScheme (dt : ℝ) : GeneralizedAlphaScheme ℝ :=
  newmarkScheme 0 0 dt

/-- Explicit Newmark displacement step `u + Δt uDot + (Δt^2 / 2) uDDot`. -/
@[expose] noncomputable def newmarkDispStep (dt : ℝ) (u uDot uDDot : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (explicitNewmarkScheme dt).displUpdate u uDot uDDot 0

/-- Explicit Newmark velocity step `uDot + Δt uDDot`. -/
@[expose] noncomputable def newmarkVelStep (dt : ℝ) (uDot uDDot : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (explicitNewmarkScheme dt).velUpdate uDot uDDot 0

/-- Dirichlet boundary acceleration `(2/Δt^2)(u^* - u) - (2/Δt) uDot` (Eq. (32)). -/
@[expose] noncomputable def dirichletBoundaryAcc (dt : ℝ)
    (uStar u uDot : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (2 / dt ^ 2) • (uStar - u) - (2 / dt) • uDot

/-- Planar matrix–vector product `σ n ∈ ℝ^2`. -/
@[expose] noncomputable def stressMulNormal (sigma : Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarRealVecMk (∑ j : Fin 2, sigma 0 j * n j) (∑ j : Fin 2, sigma 1 j * n j)

/-- Segment-averaged interface stress `σ_{kr} = (1/2)(σ_k + σ_r)`. -/
@[expose] noncomputable def segmentAvgStress (sigmaK sigmaR : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ((2 : ℝ)⁻¹) • (sigmaK + sigmaR)

/-- Discrete Neumann boundary acceleration `(1/(ρ V_C))(∑_r l_{kr} σ_{kr} n_{kr} + F_ext)`. -/
@[expose] noncomputable def neumannBoundaryAcc {ι : Type*} (neighbors : Finset ι)
    (rho vCell : ℝ) (sigmaK : Matrix (Fin 2) (Fin 2) ℝ)
    (sigmaNbr : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (segLen : ι → ℝ) (normal : ι → EuclideanSpace ℝ (Fin 2))
    (extTractionIntegral : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (rho * vCell)⁻¹ •
    ((∑ r ∈ neighbors,
        segLen r • stressMulNormal (segmentAvgStress sigmaK (sigmaNbr r)) (normal r)) +
      extTractionIntegral)

/-- Boundary and periodic synchronization distribution reset (Eq. (41)). -/
@[expose] noncomputable def boundaryDistReset (a₀ a b c uNew : ℝ) (fOld : D2Q5Dir → ℝ) :
    D2Q5Dir → ℝ :=
  eqDist a₀ a b c uNew (macroFlux c fOld)

/-- Time-averaged intermediate boundary distribution `(1/2)(fNext + fCurr)`. -/
@[expose] noncomputable def boundaryAvgDist (fNext fCurr : D2Q5Dir → ℝ) (α : D2Q5Dir) : ℝ :=
  (fNext α + fCurr α) / 2

/-- Modified BGK collision for second-row boundary streaming (Eq. (43) with `Δt / τ`). -/
@[expose] noncomputable def modifiedBGKCollision (dt tau a₀ a b c : ℝ) (isBoundary : Bool)
    (fNext fCurr : D2Q5Dir → ℝ) (α : D2Q5Dir) : ℝ :=
  let fHat := if isBoundary then boundaryAvgDist fNext fCurr else fCurr
  fHat α - (dt / tau) * (fHat α - eqDistOf a₀ a b c fCurr α)

/-- Consistency predicate `∑_α f_ψ^α = ψ_FD ∧ ∑_α f_φ^α = φ_FD` (Eq. (36)). -/
@[expose] def IsConsistentDist (fPsi fPhi : D2Q5Dir → ℝ) (psiFD phiFD : ℝ) : Prop :=
  macroMoment fPsi = psiFD ∧ macroMoment fPhi = phiFD

/-- Euclidean `ℓ^2` consistency error measure `‖(∑ f_ψ - ψ_FD, ∑ f_φ - φ_FD)‖_2` (§4.1). -/
@[expose] noncomputable def consistencyError (fPsi fPhi : D2Q5Dir → ℝ) (psiFD phiFD : ℝ) : ℝ :=
  ‖planarRealVecMk (macroMoment fPsi - psiFD) (macroMoment fPhi - phiFD)‖

/-- Post-processed deformed lattice node position `s u + x`. -/
@[expose] noncomputable def displacedPosition (s : ℝ) (x u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  s • u + x

/-- Complete nodal state of the coupled plane-strain lattice Boltzmann solver. -/
@[ext]
structure PlaneStrainGridState (Node : Type*) where
  /-- Nodal displacement `u`. -/
  u : Node → EuclideanSpace ℝ (Fin 2)
  /-- Nodal material velocity `uDot`. -/
  uDot : Node → EuclideanSpace ℝ (Fin 2)
  /-- Nodal acceleration `uDDot`. -/
  uDDot : Node → EuclideanSpace ℝ (Fin 2)
  /-- Nodal macroscopic rotation `ψ`. -/
  psi : Node → ℝ
  /-- Nodal macroscopic dilatation `φ`. -/
  phi : Node → ℝ
  /-- Nodal D2Q5 rotation distribution `f_ψ`. -/
  fPsi : Node → D2Q5Dir → ℝ
  /-- Nodal D2Q5 dilatation distribution `f_φ`. -/
  fPhi : Node → D2Q5Dir → ℝ

/-- Discrete 2D lattice differential and boundary-acceleration specification over `Node`. -/
structure DiscreteElasticLattice (Node : Type*) where
  /-- Integer lattice coordinates `(i, j) ∈ ℤ^2`. -/
  coord : Node → ℤ × ℤ
  /-- Boundary node indicator (`true` on `∂B`, `false` in interior). -/
  isBoundary : Node → Bool
  /-- Discrete divergence approximating `∇ · u`. -/
  fdDiv : (Node → EuclideanSpace ℝ (Fin 2)) → Node → ℝ
  /-- Discrete scalar curl approximating `(∇ × u)_z`. -/
  fdCurl : (Node → EuclideanSpace ℝ (Fin 2)) → Node → ℝ
  /-- Discrete gradient approximating `∇φ`. -/
  fdGrad : (Node → ℝ) → Node → EuclideanSpace ℝ (Fin 2)
  /-- Discrete rotated gradient approximating `∇^⊥ ψ`. -/
  fdRotGrad : (Node → ℝ) → Node → EuclideanSpace ℝ (Fin 2)
  /-- Boundary acceleration operator computing `uDDot` from `u` and `uDot`. -/
  boundaryAcc : Node → (Node → EuclideanSpace ℝ (Fin 2)) →
    (Node → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2)

end Papers.arxiv_2301_00228
