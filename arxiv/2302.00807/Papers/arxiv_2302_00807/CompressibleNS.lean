module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Khemraj Shukla, Vivek Oommen, Ahmad Peyvan, Michael Penwarden, Luis Bravo, Anindya Ghoshal,
Robert M. Kirby, and George Em Karniadakis, "Deep neural operators can serve as accurate surrogates
for shape optimization: A case study for airfoils", arXiv:2302.00807 (v1),
https://arxiv.org/abs/2302.00807v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2302_00807.Defs
public import Papers.arxiv_2302_00807.Geometry
public import PaperLib.Analysis.PDE.CompressibleNavierStokes.PlanarSystem
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.HarmonicPenalty
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Compressible Navier–Stokes Equations, Sutherland Viscosity, and Nektar++ DGSEM Bridges

Non-dimensional 2D compressible Navier–Stokes system, subsonic viscous air parameters, freestream
and parallel-shear solutions, adiabatic no-slip wall boundary condition, Nektar++ DGSEM quadratic
Legendre tensor-product basis, interior-penalty DG bridges, wake steady-state convergence, and
`NACA 4402` lift/drag validation (`arXiv:2302.00807v1`, §2.1.3 & Appendix A.1).

## Main declarations

- **Flow states & wall**: `paperGasParams_def`, `paperFreestream_def`,
  `gasParamsAdmissible_paperGasParams`, `sutherlandViscosity_paperGasParams_one`,
  `effectiveSutherlandViscosity_paperGasParams_one`, `freestream_solvesCompressibleNS`,
  `freestream_solvesCompressibleNS_of_params`, `linearShearState`, `linearShearState_def`,
  `steadyParallelShear_reduction_and_witness`, `SatisfiesAdiabaticNoSlipWall`,
  `satisfiesAdiabaticNoSlipWall_def`, `satisfiesAdiabaticNoSlipWall_iff`,
  `adiabaticNoSlipWall_normalEnergyFlux_eq_zero`, `adiabaticNoSlipWall_witness`.
- **DGSEM Legendre basis & solver bridges**: `legendreBasis2D`, `legendreBasis2D_def`,
  `legendreBasis2D_apply`, `dgRefSquare`, `dgRefSquare_def`, `mem_dgRefSquare_iff`,
  `legendre_intervalIntegral_mul`, `legendre_intervalIntegral_orthogonal`,
  `legendre_intervalIntegral_sq`, `legendre_intervalIntegral_sq_values`,
  `legendreBasis2D_integral_mul`, `legendreBasis2D_orthogonal`, `legendreBasis2D_normSq_pos`,
  `linearIndependent_legendreBasis2D`, `finrank_span_legendreBasis2D`,
  `sutherlandInterface_weightedAvg_properties`.
- **Wake & validation**: `WakeSteadyConverged`, `wakeSteadyConverged_iff`,
  `wakeSteadyConverged_iff_components`, `steadyState_wakeSteadyConverged`,
  `steadyState_wakeSteadyConverged_of_valid`, `transientWake_converges_witness`, `liftToDrag_def`,
  `liftToDrag_mk`, `naca4402NektarCoeffs_def`, `naca4402KunzRefCoeffs_def`,
  `liftToDrag_naca0020Baseline`, `naca4402_validation_table`.

## Source correspondence

`methodology.tex` (§2.1.3, , , lines 67–101) and `appendix.tex`
(Appendix A.1, , , , 4–97).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_00807

open CompressibleNavierStokes
open NumericalAnalysis.DiscontinuousGalerkin Filter MeasureTheory

/-! ### 1. Subsonic Viscous Air Parameters, Exact Flow Solutions, and Wall Boundary Condition -/

section FlowSolutions

/-- Definitional characterization of `paperGasParams`. -/
theorem paperGasParams_def :
    paperGasParams = ⟨7 / 5, 0.5, 500, 0.72, 110.4 / 273.15⟩ := rfl

/-- Definitional characterization of `paperFreestream`. -/
theorem paperFreestream_def : paperFreestream = ⟨1, 1, 0, 1⟩ := rfl

/-- Admissibility of the subsonic viscous air parameters `paperGasParams`. -/
theorem gasParamsAdmissible_paperGasParams : GasParamsAdmissible paperGasParams := by
  rw [gasParamsAdmissible_iff, paperGasParams_def]; norm_num

/-- Dimensionless Sutherland viscosity at $T = 1$ equals $1$ under `paperGasParams`. -/
@[simp, grind =]
theorem sutherlandViscosity_paperGasParams_one :
    sutherlandViscosity paperGasParams 1 = 1 := by
  rw [sutherlandViscosity_one (by norm_num [paperGasParams_def])]

/-- Reynolds-scaled effective Sutherland viscosity at $T = 1$ equals $1 / 500$ under
`paperGasParams`. -/
@[simp, grind =]
theorem effectiveSutherlandViscosity_paperGasParams_one :
    effectiveSutherlandViscosity paperGasParams 1 = 1 / 500 := by
  rw [effectiveSutherlandViscosity_one (by norm_num [paperGasParams_def]), paperGasParams_def]

/-- The paper's uniform freestream state solves the unsteady 2D compressible Navier–Stokes
equations globally on `Set.univ` (which contains `Set.univ ×ˢ fullFlowDomain`), with
$\mu(T_\infty) = 1 > 0$ and $\mu_{\mathrm{eff}}(T_\infty) = 1 / 500 > 0$. -/
theorem freestream_solvesCompressibleNS :
    let S := (uniformFreestreamState paperGasParams paperFreestream).toSpaceTime
    SolvesCompressibleNS paperGasParams S Set.univ ∧
      (Set.univ ×ˢ fullFlowDomain ⊆ (Set.univ : Set (ℝ × EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ z, S.energy z =
        1 / (paperGasParams.gamma * (paperGasParams.gamma - 1) * paperGasParams.ma ^ 2) +
          1 / 2) ∧
      sutherlandViscosity paperGasParams paperFreestream.tInf = 1 ∧
      effectiveSutherlandViscosity paperGasParams paperFreestream.tInf = 1 / 500 ∧
      0 < sutherlandViscosity paperGasParams paperFreestream.tInf ∧
      0 < effectiveSutherlandViscosity paperGasParams paperFreestream.tInf := by
  intro S
  have hunsteady : SolvesCompressibleNS paperGasParams S Set.univ := by
    simpa only [Set.univ_prod_univ] using
      (uniformFreestream_solvesSteadyCompressibleNS paperGasParams (F := paperFreestream)
        (by norm_num [paperFreestream_def]) (by norm_num [paperFreestream_def])).toUnsteady
  have hmu : sutherlandViscosity paperGasParams paperFreestream.tInf = 1 := by
    rw [paperFreestream_def, sutherlandViscosity_paperGasParams_one]
  have hmueff : effectiveSutherlandViscosity paperGasParams paperFreestream.tInf = 1 / 500 := by
    rw [paperFreestream_def, effectiveSutherlandViscosity_paperGasParams_one]
  refine ⟨hunsteady, Set.subset_univ _, fun z ↦ ?_, hmu, hmueff, by rw [hmu]; norm_num,
    by rw [hmueff]; norm_num⟩
  simp only [S, SteadyCompressibleNSState.toSpaceTime_energy, uniformFreestreamState_def,
    paperFreestream_def, eosTotalEnergy_def, eosPressure_def, gasConstant_def]
  rw [paperGasParams_def]; norm_num

/-- Parametric freestream and Sutherland viscosity theorem (`methodology.tex` line 101): for any
admissible gas parameters `G` with $\mathrm{Ma} = 0.5$, $\mathrm{Re} = 500$, and
$\mathrm{Pr} = 0.72$ (independent of $\gamma > 1$ and $C / T_\infty \ge 0$), the uniform
freestream state solves `SolvesCompressibleNS` globally on `Set.univ`, with
`sutherlandViscosity G paperFreestream.tInf = 1`,
`effectiveSutherlandViscosity G paperFreestream.tInf = 1 / 500`, `gasConstant G = 4 / G.gamma`,
`thermalConductivity G (sutherlandViscosity G paperFreestream.tInf) = 50 / (9 * (G.gamma - 1))`,
and `(1 / G.re) * thermalConductivity G (sutherlandViscosity G paperFreestream.tInf) =
1 / (90 * (G.gamma - 1))`. -/
theorem freestream_solvesCompressibleNS_of_params {G : IdealGasParams}
    (hG : GasParamsAdmissible G) (hma : G.ma = 0.5) (hre : G.re = 500)
    (hpr : G.pr = 0.72) :
    SolvesCompressibleNS G (uniformFreestreamState G paperFreestream).toSpaceTime Set.univ ∧
    sutherlandViscosity G paperFreestream.tInf = 1 ∧
    effectiveSutherlandViscosity G paperFreestream.tInf = 1 / 500 ∧
    gasConstant G = 4 / G.gamma ∧
    thermalConductivity G (sutherlandViscosity G paperFreestream.tInf) =
      50 / (9 * (G.gamma - 1)) ∧
    (1 / G.re) * thermalConductivity G (sutherlandViscosity G paperFreestream.tInf) =
      1 / (90 * (G.gamma - 1)) := by
  have hunsteady :
      SolvesCompressibleNS G (uniformFreestreamState G paperFreestream).toSpaceTime Set.univ := by
    simpa only [Set.univ_prod_univ] using
      (uniformFreestream_solvesSteadyCompressibleNS G (F := paperFreestream)
        (by norm_num [paperFreestream_def]) (by norm_num [paperFreestream_def])).toUnsteady
  obtain ⟨hγgt, _, _, _, hsuth⟩ := (gasParamsAdmissible_iff G).mp hG
  have hγpos : 0 < G.gamma := by linarith
  have hγ1 : G.gamma - 1 ≠ 0 := (sub_pos.mpr hγgt).ne'
  have hmu : sutherlandViscosity G paperFreestream.tInf = 1 := by
    rw [paperFreestream_def, sutherlandViscosity_one (by linarith)]
  have hmueff : effectiveSutherlandViscosity G paperFreestream.tInf = 1 / 500 := by
    rw [paperFreestream_def, effectiveSutherlandViscosity_one (by linarith), hre]
  have hR : gasConstant G = 4 / G.gamma := by
    rw [gasConstant_def, hma]
    field_simp [hγpos.ne']
    norm_num
  have hκ : thermalConductivity G (sutherlandViscosity G paperFreestream.tInf) =
      50 / (9 * (G.gamma - 1)) := by
    rw [thermalConductivity_def, hmu, hR, hpr]
    field_simp [hγpos.ne', hγ1]
    norm_num
  have hκ_eff :
      (1 / G.re) * thermalConductivity G (sutherlandViscosity G paperFreestream.tInf) =
        1 / (90 * (G.gamma - 1)) := by
    rw [hre, hκ]
    field_simp [hγ1]
    norm_num
  exact ⟨hunsteady, hmu, hmueff, hR, hκ, hκ_eff⟩

/-- Concrete non-constant linear shear velocity state $u(y) = y, v = 0, \rho = 1, T = 1$ under
`paperGasParams`. -/
@[expose] def linearShearState : SteadyCompressibleNSState :=
  parallelShearState (fun _ ↦ 1) (fun y ↦ y) (fun _ ↦ 1)
    (fun y ↦ eosTotalEnergy paperGasParams 1 y 0 1)

/-- Definitional characterization of `linearShearState`. -/
theorem linearShearState_def :
    linearShearState =
      parallelShearState (fun _ ↦ 1) (fun y ↦ y) (fun _ ↦ 1)
        (fun y ↦ eosTotalEnergy paperGasParams 1 y 0 1) := rfl

private lemma linearShear_tauXX_zero (x : EuclideanSpace ℝ (Fin 2)) :
    linearShearState.tauXX paperGasParams x = 0 := by
  rw [linearShearState_def, SteadyCompressibleNSState.tauXX_def, parallelShearState_def,
    dxSpatial_of_yOnly (fun y : ℝ ↦ y) x, dySpatial_const 0 x, viscousTauXX_zero_zero]

private lemma linearShear_tauYY_zero (x : EuclideanSpace ℝ (Fin 2)) :
    linearShearState.tauYY paperGasParams x = 0 := by
  rw [linearShearState_def, SteadyCompressibleNSState.tauYY_def, parallelShearState_def,
    dxSpatial_of_yOnly (fun y : ℝ ↦ y) x, dySpatial_const 0 x, viscousTauYY_zero_zero]

private lemma linearShear_tauXY_eq (x : EuclideanSpace ℝ (Fin 2)) :
    linearShearState.tauXY paperGasParams x = 1 := by
  rw [linearShearState_def, SteadyCompressibleNSState.tauXY_def,
    SteadyCompressibleNSState.viscosity_def, parallelShearState_def,
    dySpatial_of_yOnly (fun y : ℝ ↦ y) x, show deriv (fun y : ℝ ↦ y) (x 1) = 1 from deriv_id _,
    dxSpatial_const 0 x, viscousTauXY_def, sutherlandViscosity_paperGasParams_one]
  ring

/-- Steady planar parallel shear ODE reduction and non-constant linear shear witness. -/
theorem steadyParallelShear_reduction_and_witness :
    (∀ {G : IdealGasParams}, GasParamsAdmissible G →
      ∀ (rhoOfY uOfY tempOfY energyOfY : ℝ → ℝ),
      (∀ y, 0 < rhoOfY y ∧ 0 < tempOfY y) →
      (∀ y, energyOfY y = eosTotalEnergy G (rhoOfY y) (uOfY y) 0 (tempOfY y)) →
      (∀ y,
        DifferentiableAt ℝ rhoOfY y ∧ DifferentiableAt ℝ uOfY y ∧
        DifferentiableAt ℝ tempOfY y ∧ DifferentiableAt ℝ energyOfY y ∧
        DifferentiableAt ℝ (deriv uOfY) y ∧ DifferentiableAt ℝ (deriv tempOfY) y) →
      (SolvesSteadyCompressibleNS G (parallelShearState rhoOfY uOfY tempOfY energyOfY) Set.univ ↔
        (∀ y, deriv (fun s ↦ eosPressure G (rhoOfY s) (tempOfY s)) y = 0) ∧
        (∀ y, deriv (fun s ↦ sutherlandViscosity G (tempOfY s) * deriv uOfY s) y = 0) ∧
        (∀ y, deriv (fun s ↦
            uOfY s * (sutherlandViscosity G (tempOfY s) * deriv uOfY s) +
              thermalConductivity G (sutherlandViscosity G (tempOfY s)) * deriv tempOfY s) y =
          0))) ∧
    (let S := linearShearState
     S.u (WithLp.toLp 2 ![0, 0]) ≠ S.u (WithLp.toLp 2 ![0, 1]) ∧
     (∀ x, S.tauXY paperGasParams x = 1 ∧ S.tauXY paperGasParams x ≠ 0) ∧
     (∀ x,
       S.tauXX paperGasParams x * dxSpatial S.u x +
         S.tauYY paperGasParams x * dySpatial S.v x +
         S.tauXY paperGasParams x * (dySpatial S.u x + dxSpatial S.v x) = 1 ∧
       0 < (1 : ℝ)) ∧
     ¬ SolvesSteadyCompressibleNS paperGasParams S Set.univ) := by
  refine ⟨fun hG ↦ parallelShear_solvesSteadyCompressibleNS_iff hG, ?_⟩
  intro S
  refine ⟨?_, fun x ↦ ⟨linearShear_tauXY_eq x, by rw [linearShear_tauXY_eq x]; norm_num⟩,
    fun x ↦ ⟨?_, by norm_num⟩,
    linearShear_not_solvesSteadyCompressibleNS gasParamsAdmissible_paperGasParams _ _ _ _ rfl⟩
  · change linearShearState.u !₂[0, 0] ≠ linearShearState.u !₂[0, 1]
    rw [linearShearState_def, parallelShearState_def]; simp
  · have hdu : dySpatial S.u x = 1 := by
      change dySpatial linearShearState.u x = 1
      rw [linearShearState_def, parallelShearState_def, dySpatial_of_yOnly (fun y : ℝ ↦ y) x]
      exact deriv_id (x 1)
    have hdv : dxSpatial S.v x = 0 := by
      change dxSpatial linearShearState.v x = 0
      rw [linearShearState_def, parallelShearState_def]; exact dxSpatial_const 0 x
    rw [show S = linearShearState from rfl, linearShear_tauXX_zero x, linearShear_tauYY_zero x,
      linearShear_tauXY_eq x, hdu, hdv]; ring

/-- Adiabatic no-slip wall boundary condition (`u = v = 0` and $\nabla T \cdot \mathbf{n} = 0$ on
`Γ`, `methodology.tex` line 101). -/
def SatisfiesAdiabaticNoSlipWall (S : SteadyCompressibleNSState)
    (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ x ∈ Γ, S.u x = 0 ∧ S.v x = 0 ∧ dxSpatial S.T x * n x 0 + dySpatial S.T x * n x 1 = 0

/-- Definitional characterization of `SatisfiesAdiabaticNoSlipWall`. -/
theorem satisfiesAdiabaticNoSlipWall_def (S : SteadyCompressibleNSState)
    (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    SatisfiesAdiabaticNoSlipWall S Γ n ↔
      ∀ x ∈ Γ, S.u x = 0 ∧ S.v x = 0 ∧ dxSpatial S.T x * n x 0 + dySpatial S.T x * n x 1 = 0 :=
  Iff.rfl

/-- Simp normal form for `SatisfiesAdiabaticNoSlipWall`. -/
@[simp, grind =]
theorem satisfiesAdiabaticNoSlipWall_iff (S : SteadyCompressibleNSState)
    (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    SatisfiesAdiabaticNoSlipWall S Γ n ↔
      ∀ x ∈ Γ, S.u x = 0 ∧ S.v x = 0 ∧ dxSpatial S.T x * n x 0 + dySpatial S.T x * n x 1 = 0 :=
  Iff.rfl

/-- Vanishing normal viscous-work plus Fourier heat-conduction flux along an adiabatic no-slip
wall `Γ`. -/
theorem adiabaticNoSlipWall_normalEnergyFlux_eq_zero {G : IdealGasParams}
    {S : SteadyCompressibleNSState} {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    {n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hwall : SatisfiesAdiabaticNoSlipWall S Γ n) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Γ) :
    (S.u x * S.tauXX G x + S.v x * S.tauXY G x + S.conductivity G x * dxSpatial S.T x) * n x 0 +
      (S.u x * S.tauXY G x + S.v x * S.tauYY G x + S.conductivity G x * dySpatial S.T x) *
        n x 1 = 0 := by
  obtain ⟨hu, hv, hT⟩ := hwall x hx
  rw [hu, hv]
  linear_combination S.conductivity G x * hT

/-- Non-constant temperature witness (`T(x) = 1 + (x 0)^2`, `u = v = 0`, `Γ = {x | x 0 = 0}`,
`n _ = !₂[1, 0]`) satisfying `SatisfiesAdiabaticNoSlipWall`. -/
theorem adiabaticNoSlipWall_witness :
    let S : SteadyCompressibleNSState :=
      { rho := fun _ ↦ 1
        u := fun _ ↦ 0
        v := fun _ ↦ 0
        T := fun x ↦ 1 + (x 0) ^ 2
        energy := fun x ↦ eosTotalEnergy paperGasParams 1 0 0 (1 + (x 0) ^ 2) }
    let Γ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0}
    let n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 0]
    SatisfiesAdiabaticNoSlipWall S Γ n ∧ S.T !₂[0, 0] ≠ S.T !₂[1, 0] := by
  intro S Γ n
  refine ⟨fun x hx ↦ ⟨rfl, rfl, ?_⟩, ?_⟩
  · have hd : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * x 0) (x 0) :=
      ((hasDerivAt_const (x 0) (1 : ℝ)).add (hasDerivAt_pow 2 (x 0))).congr_deriv (by ring)
    have hdx : dxSpatial S.T x = 0 := by
      rw [dxSpatial_def]; change deriv (fun s : ℝ ↦ 1 + s ^ 2) (x 0) = 0
      rw [hd.deriv, (hx : x 0 = 0), mul_zero]
    rw [hdx, show dySpatial S.T x = 0 from
      by rw [dySpatial_def]; exact deriv_const (x 1) (1 + (x 0) ^ 2)]; ring
  · simp only [S, Matrix.cons_val_zero]; norm_num

end FlowSolutions

/-! ### 2. 2D Second-Degree Legendre DGSEM Basis and Solver Bridges -/

section NektarSolverBridges

/-- Tensor-product 2D second-degree Legendre DGSEM basis function
$\phi_{ij}(x, y) = P_i(x) P_j(y)$ for $i, j \in \mathrm{Fin}\,3$ (`methodology.tex` line 101). -/
@[expose] def legendreBasis2D (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Polynomial.legendre i.1).eval (x 0) * (Polynomial.legendre j.1).eval (x 1)

/-- Definitional characterization of `legendreBasis2D`. -/
theorem legendreBasis2D_def (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    legendreBasis2D i j x =
      (Polynomial.legendre i.1).eval (x 0) * (Polynomial.legendre j.1).eval (x 1) := rfl

/-- Pointwise evaluation of `legendreBasis2D`. -/
@[simp, grind =]
theorem legendreBasis2D_apply (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    legendreBasis2D i j x =
      (Polynomial.legendre i.1).eval (x 0) * (Polynomial.legendre j.1).eval (x 1) := rfl

/-- Reference spectral element square $[-1, 1]^2 \subset \mathbb{R}^2$ for 2D Legendre DGSEM
basis functions (`methodology.tex` line 101). -/
@[expose] def dgRefSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1}

/-- Definitional characterization of `dgRefSquare`. -/
theorem dgRefSquare_def :
    dgRefSquare =
      {x : EuclideanSpace ℝ (Fin 2) |
        x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1} := rfl

/-- Membership characterization for `dgRefSquare`. -/
@[simp, grind =]
theorem mem_dgRefSquare_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ dgRefSquare ↔ x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1 := Iff.rfl

private lemma intervalIntegral_poly4 (a₀ a₁ a₂ a₃ a₄ : ℝ) :
    ∫ t in (-1 : ℝ)..1, (a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4) =
      2 * a₀ + (2 / 3 : ℝ) * a₂ + (2 / 5 : ℝ) * a₄ := by
  let F : ℝ → ℝ := fun t ↦
    a₀ * t + (a₁ / 2) * t ^ 2 + (a₂ / 3) * t ^ 3 + (a₃ / 4) * t ^ 4 + (a₄ / 5) * t ^ 5
  have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt F (a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4) t := fun t _ ↦ by
    have h0 : HasDerivAt (fun s : ℝ ↦ a₀ * s) a₀ t := by simpa using (hasDerivAt_id t).const_mul a₀
    have h1 : HasDerivAt (fun s : ℝ ↦ (a₁ / 2) * s ^ 2) (a₁ * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (a₁ / 2) using 1; ring
    have h2 : HasDerivAt (fun s : ℝ ↦ (a₂ / 3) * s ^ 3) (a₂ * t ^ 2) t := by
      convert (hasDerivAt_pow 3 t).const_mul (a₂ / 3) using 1; ring
    have h3 : HasDerivAt (fun s : ℝ ↦ (a₃ / 4) * s ^ 4) (a₃ * t ^ 3) t := by
      convert (hasDerivAt_pow 4 t).const_mul (a₃ / 4) using 1; ring
    have h4 : HasDerivAt (fun s : ℝ ↦ (a₄ / 5) * s ^ 5) (a₄ * t ^ 4) t := by
      convert (hasDerivAt_pow 5 t).const_mul (a₄ / 5) using 1
      ring
    exact (((h0.add h1).add h2).add h3).add h4
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) (-1) 1)]
  dsimp only [F]; ring

private lemma legendre_eval_fin3 (i : Fin 3) (t : ℝ) :
    (Polynomial.legendre i.1).eval t =
      match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => t | ⟨2, _⟩ => (3 / 2 : ℝ) * t ^ 2 - 1 / 2 := by
  fin_cases i
  · simp [Polynomial.legendre_zero]
  · simp [Polynomial.legendre_one]
  · simp [Polynomial.legendre_two]

private lemma legendre_mul_poly4 (i j : Fin 3) :
    ∃ a₀ a₁ a₂ a₃ a₄ : ℝ,
      (∀ t, (Polynomial.legendre i.1).eval t * (Polynomial.legendre j.1).eval t =
        a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4) ∧
      2 * a₀ + (2 / 3 : ℝ) * a₂ + (2 / 5 : ℝ) * a₄ =
        if i = j then 2 / (2 * (i : ℝ) + 1) else 0 := by
  simp_rw [legendre_eval_fin3]
  fin_cases i <;> fin_cases j
  · exact ⟨1, 0, 0, 0, 0, fun t ↦ by ring, by norm_num⟩
  · exact ⟨0, 1, 0, 0, 0, fun t ↦ by ring, by norm_num⟩
  · exact ⟨-1 / 2, 0, 3 / 2, 0, 0, fun t ↦ by ring, by norm_num⟩
  · exact ⟨0, 1, 0, 0, 0, fun t ↦ by ring, by norm_num⟩
  · exact ⟨0, 0, 1, 0, 0, fun t ↦ by ring, by norm_num⟩
  · exact ⟨0, -1 / 2, 0, 3 / 2, 0, fun t ↦ by ring, by norm_num⟩
  · exact ⟨-1 / 2, 0, 3 / 2, 0, 0, fun t ↦ by ring, by norm_num⟩
  · exact ⟨0, -1 / 2, 0, 3 / 2, 0, fun t ↦ by ring, by norm_num⟩
  · exact ⟨1 / 4, 0, -3 / 2, 0, 9 / 4, fun t ↦ by ring, by norm_num⟩

/-- Exact 1D $L^2([-1, 1])$ inner product of `Polynomial.legendre i.1` and `Polynomial.legendre j.1`
(`i, j : Fin 3`): equals `2 / (2 * (i : ℝ) + 1)` (`2, 2/3, 2/5`) for `i = j` and `0` for
`i ≠ j`. -/
theorem legendre_intervalIntegral_mul (i j : Fin 3) :
    ∫ t in (-1 : ℝ)..1, (Polynomial.legendre i.1).eval t * (Polynomial.legendre j.1).eval t =
      if i = j then 2 / (2 * (i : ℝ) + 1) else 0 := by
  obtain ⟨a₀, a₁, a₂, a₃, a₄, hfn, hval⟩ := legendre_mul_poly4 i j
  rw [funext hfn, intervalIntegral_poly4, hval]

/-- 1D $L^2([-1, 1])$ orthogonality of `Polynomial.legendre i.1` and `Polynomial.legendre j.1`
for `i ≠ j : Fin 3`. -/
theorem legendre_intervalIntegral_orthogonal {i j : Fin 3} (hij : i ≠ j) :
    ∫ t in (-1 : ℝ)..1,
      (Polynomial.legendre i.1).eval t * (Polynomial.legendre j.1).eval t = 0 := by
  rw [legendre_intervalIntegral_mul, ite_eq_right hij]

/-- 1D $L^2([-1, 1])$ squared norm of `Polynomial.legendre i.1` (`2 / (2 * (i : ℝ) + 1)`) and
strict positivity for `i : Fin 3`. -/
theorem legendre_intervalIntegral_sq (i : Fin 3) :
    ∫ t in (-1 : ℝ)..1,
      (Polynomial.legendre i.1).eval t * (Polynomial.legendre i.1).eval t =
        2 / (2 * (i : ℝ) + 1) ∧
    0 < ∫ t in (-1 : ℝ)..1,
      (Polynomial.legendre i.1).eval t * (Polynomial.legendre i.1).eval t := by
  rw [legendre_intervalIntegral_mul, ite_eq_left rfl]
  exact ⟨rfl, div_pos (by norm_num) (by positivity)⟩

/-- Explicit 1D $L^2([-1, 1])$ squared norms `(2, 2/3, 2/5)` of $P_0, P_1, P_2$. -/
theorem legendre_intervalIntegral_sq_values :
    (∫ t in (-1 : ℝ)..1, (Polynomial.legendre 0).eval t * (Polynomial.legendre 0).eval t = 2) ∧
    (∫ t in (-1 : ℝ)..1,
      (Polynomial.legendre 1).eval t * (Polynomial.legendre 1).eval t = 2 / 3) ∧
    (∫ t in (-1 : ℝ)..1,
      (Polynomial.legendre 2).eval t * (Polynomial.legendre 2).eval t = 2 / 5) :=
  ⟨by rw [(legendre_intervalIntegral_sq ⟨0, by decide⟩).1]; norm_num,
   by rw [(legendre_intervalIntegral_sq ⟨1, by decide⟩).1]; norm_num,
   by rw [(legendre_intervalIntegral_sq ⟨2, by decide⟩).1]; norm_num⟩

private lemma setIntegral_dgRefSquare_mul (f g : ℝ → ℝ) :
    ∫ x in dgRefSquare, f (x 0) * g (x 1) =
      (∫ u in (-1 : ℝ)..1, f u) * (∫ v in (-1 : ℝ)..1, g v) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2))
  have hpre : e ⁻¹' (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) = dgRefSquare := by ext x; rfl
  have hmap := he.setIntegral_preimage_emb e.measurableEmbedding
    (fun z : ℝ × ℝ ↦ f z.1 * g z.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)
  rw [hpre] at hmap
  change ∫ x in dgRefSquare, f (x 0) * g (x 1) =
    ∫ z in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1, f z.1 * g z.2 at hmap
  have hprod :
      ∫ z in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1, f z.1 * g z.2 =
        (∫ u in Set.Icc (-1 : ℝ) 1, f u) * (∫ v in Set.Icc (-1 : ℝ) 1, g v) :=
    MeasureTheory.setIntegral_prod_mul f g (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)
  rw [hmap, hprod, MeasureTheory.integral_Icc_eq_integral_Ioc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

/-- Exact 2D $L^2([-1, 1]^2)$ inner product of `legendreBasis2D i₁ j₁` and
`legendreBasis2D i₂ j₂`. -/
theorem legendreBasis2D_integral_mul (i₁ j₁ i₂ j₂ : Fin 3) :
    ∫ x in dgRefSquare, legendreBasis2D i₁ j₁ x * legendreBasis2D i₂ j₂ x =
      if (i₁, j₁) = (i₂, j₂) then
        (2 / (2 * (i₁ : ℝ) + 1)) * (2 / (2 * (j₁ : ℝ) + 1))
      else 0 := by
  have hfn : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      legendreBasis2D i₁ j₁ x * legendreBasis2D i₂ j₂ x) =
      fun x ↦ ((Polynomial.legendre i₁.1).eval (x 0) * (Polynomial.legendre i₂.1).eval (x 0)) *
        ((Polynomial.legendre j₁.1).eval (x 1) * (Polynomial.legendre j₂.1).eval (x 1)) := by
    ext x; simp only [legendreBasis2D_apply]; ring
  rw [hfn,
    setIntegral_dgRefSquare_mul
      (fun u ↦ (Polynomial.legendre i₁.1).eval u * (Polynomial.legendre i₂.1).eval u)
      (fun v ↦ (Polynomial.legendre j₁.1).eval v * (Polynomial.legendre j₂.1).eval v),
    legendre_intervalIntegral_mul, legendre_intervalIntegral_mul]
  by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]

/-- 2D $L^2([-1, 1]^2)$ orthogonality of `legendreBasis2D i₁ j₁` and `legendreBasis2D i₂ j₂` for
`(i₁, j₁) ≠ (i₂, j₂)`. -/
theorem legendreBasis2D_orthogonal {i₁ j₁ i₂ j₂ : Fin 3} (h : (i₁, j₁) ≠ (i₂, j₂)) :
    ∫ x in dgRefSquare, legendreBasis2D i₁ j₁ x * legendreBasis2D i₂ j₂ x = 0 := by
  rw [legendreBasis2D_integral_mul, ite_eq_right h]

/-- Strict positivity of the 2D $L^2([-1, 1]^2)$ squared norm of `legendreBasis2D i j`. -/
theorem legendreBasis2D_normSq_pos (i j : Fin 3) :
    0 < ∫ x in dgRefSquare, legendreBasis2D i j x * legendreBasis2D i j x := by
  rw [legendreBasis2D_integral_mul, ite_eq_left rfl]; positivity

private lemma isCompact_dgRefSquare : IsCompact dgRefSquare := by
  let f : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ !₂[p.1, p.2]
  have hf_cont : Continuous f :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i : Fin 2 ↦ by fin_cases i <;> fun_prop)
  have himg : f '' (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) = dgRefSquare := by
    ext x; simp only [Set.mem_image, Set.mem_prod, mem_dgRefSquare_iff, f]
    constructor
    · rintro ⟨⟨p1, p2⟩, hp, rfl⟩; exact hp
    · intro hx; exact ⟨(x 0, x 1), hx, by ext i; fin_cases i <;> rfl⟩
  rw [← himg]
  exact (isCompact_Icc.prod isCompact_Icc).image hf_cont

private lemma continuous_legendreBasis2D (i j : Fin 3) : Continuous (legendreBasis2D i j) := by
  rw [funext (legendreBasis2D_apply i j)]
  exact ((Polynomial.legendre i.1).continuous.comp
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).mul
    ((Polynomial.legendre j.1).continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))

/-- Linear independence over $\mathbb{R}$ of the nine 2D quadratic Legendre tensor-product basis
functions `legendreBasis2D p.1 p.2` (`methodology.tex` line 101). -/
theorem linearIndependent_legendreBasis2D :
    LinearIndependent ℝ (fun p : Fin 3 × Fin 3 ↦ legendreBasis2D p.1 p.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc q
  let g : Fin 3 × Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p x ↦ c p * (legendreBasis2D p.1 p.2 x * legendreBasis2D q.1 q.2 x)
  have hsum_int : (∫ x in dgRefSquare, ∑ p, g p x) = ∑ p, ∫ x in dgRefSquare, g p x :=
    MeasureTheory.integral_finsetSum Finset.univ fun p _ ↦
      ((continuous_const.mul ((continuous_legendreBasis2D p.1 p.2).mul
        (continuous_legendreBasis2D q.1 q.2))).continuousOn).integrableOn_compact
        isCompact_dgRefSquare
  have hzero : (fun x ↦ ∑ p, g p x) = fun _ ↦ 0 := by
    ext x; have hx := congrFun hc x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
    calc
      ∑ p, g p x = ∑ p, (c p * legendreBasis2D p.1 p.2 x) * legendreBasis2D q.1 q.2 x :=
        Finset.sum_congr rfl fun p _ ↦ (mul_assoc _ _ _).symm
      _ = (∑ p, c p * legendreBasis2D p.1 p.2 x) * legendreBasis2D q.1 q.2 x :=
        (Finset.sum_mul Finset.univ (fun p ↦ c p * legendreBasis2D p.1 p.2 x) _).symm
      _ = 0 := by rw [hx, zero_mul]
  rw [hzero, MeasureTheory.integral_zero, Finset.sum_eq_single q] at hsum_int
  · rw [MeasureTheory.integral_const_mul] at hsum_int
    exact (mul_eq_zero.mp hsum_int.symm).resolve_right (legendreBasis2D_normSq_pos q.1 q.2).ne'
  · intro p _ hpq
    simp only [g, MeasureTheory.integral_const_mul, legendreBasis2D_orthogonal hpq, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ q) hnot

/-- The nine 2D quadratic Legendre tensor-product basis functions span a $9$-dimensional
subspace (`methodology.tex` line 101). -/
theorem finrank_span_legendreBasis2D :
    Module.finrank ℝ
      (Submodule.span ℝ (Set.range (fun p : Fin 3 × Fin 3 ↦ legendreBasis2D p.1 p.2))) = 9 := by
  rw [finrank_span_eq_card linearIndependent_legendreBasis2D]; decide

/-- Interior-penalty DG interface properties for Sutherland viscosity and thermal conductivity. -/
theorem sutherlandInterface_weightedAvg_properties {G : IdealGasParams}
    (hG : GasParamsAdmissible G) {TL TR : ℝ} (hTL : 0 < TL) (hTR : 0 < TR)
    (g gL gR dTnL dTnR : ℝ) :
    let μL := sutherlandViscosity G TL
    let μR := sutherlandViscosity G TR
    let κL := thermalConductivity G μL
    let κR := thermalConductivity G μR
    0 < μL ∧ 0 < μR ∧ 0 < κL ∧ 0 < κR ∧
    0 < harmonicMean μL μR ∧ 0 < harmonicMean κL κR ∧
    harmonicWeightLeft μL μR + harmonicWeightRight μL μR = 1 ∧
    weightedAvg μL μR g g = g ∧
    weightedAvg κL κR dTnL dTnR = weightedAvg μL μR dTnL dTnR ∧
    weightedAvg μL μR (μL * gL) (μR * gR) = (harmonicMean μL μR / 2) * (gL + gR) ∧
    weightedAvg κL κR (κL * dTnL) (κR * dTnR) = (harmonicMean κL κR / 2) * (dTnL + dTnR) ∧
    (min μL μR ≤ harmonicMean μL μR ∧ harmonicMean μL μR ≤ 2 * min μL μR) := by
  intro μL μR κL κR
  have hμL := sutherlandViscosity_pos hG hTL
  have hμR := sutherlandViscosity_pos hG hTR
  have hκL := thermalConductivity_pos hG hμL
  have hκR := thermalConductivity_pos hG hμR
  have hsum : μL + μR ≠ 0 := (add_pos hμL hμR).ne'
  have hG' := (gasParamsAdmissible_iff G).mp hG
  let cκ : ℝ := (G.gamma / (G.gamma - 1)) * (gasConstant G / G.pr)
  have hcκ : 0 < cκ := by
    have := gasConstant_pos hG; have : 0 < G.gamma := by linarith [hG'.1]
    have : 0 < G.gamma - 1 := sub_pos.mpr hG'.1; have := hG'.2.2.2.1; positivity
  have hw_inv : weightedAvg κL κR dTnL dTnR = weightedAvg μL μR dTnL dTnR := by
    have hL : κL = cκ * μL := by dsimp only [κL, cκ]; rw [thermalConductivity_def]; ring
    have hR : κR = cκ * μR := by dsimp only [κR, cκ]; rw [thermalConductivity_def]; ring
    rw [weightedAvg_def, weightedAvg_def, harmonicWeightLeft_def, harmonicWeightRight_def,
      harmonicWeightLeft_def, harmonicWeightRight_def, hL, hR,
      show cκ * μL + cκ * μR = cκ * (μL + μR) by ring,
      mul_div_mul_left μR (μL + μR) hcκ.ne', mul_div_mul_left μL (μL + μR) hcκ.ne']
  exact ⟨hμL, hμR, hκL, hκR, harmonicMean_pos hμL hμR, harmonicMean_pos hκL hκR,
    harmonicWeightLeft_add_right hsum, weightedAvg_const hsum g, hw_inv,
    weightedAvg_flux μL μR gL gR, weightedAvg_flux κL κR dTnL dTnR,
    min_le_harmonicMean hμL.le hμR.le, harmonicMean_le_two_mul_min hμL.le hμR.le⟩

end NektarSolverBridges

/-! ### 3. Wake History Steady-State Convergence and Appendix A.1 Validation -/

section WakeAndValidation

/-- Wake steady-state convergence predicate across six wake history probe locations. -/
def WakeSteadyConverged (S : CompressibleNSState)
    (probes : Fin 6 → EuclideanSpace ℝ (Fin 2))
    (limit : Fin 6 → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : Prop :=
  ∀ k : Fin 6, Tendsto (fun t ↦ S.conservativeAt (t, probes k)) atTop (nhds (limit k))

/-- Definitional characterization of `WakeSteadyConverged`. -/
@[simp, grind =]
theorem wakeSteadyConverged_iff {S : CompressibleNSState}
    {probes : Fin 6 → EuclideanSpace ℝ (Fin 2)}
    {limit : Fin 6 → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} :
    WakeSteadyConverged S probes limit ↔
      ∀ k : Fin 6, Tendsto (fun t ↦ S.conservativeAt (t, probes k)) atTop (nhds (limit k)) :=
  Iff.rfl

/-- Componentwise equivalence for `WakeSteadyConverged`. -/
theorem wakeSteadyConverged_iff_components {S : CompressibleNSState}
    {probes : Fin 6 → EuclideanSpace ℝ (Fin 2)}
    {limit : Fin 6 → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} :
    WakeSteadyConverged S probes limit ↔
      ∀ k : Fin 6,
        Tendsto (fun t ↦ S.rho (t, probes k)) atTop (nhds (limit k).1) ∧
        Tendsto (fun t ↦ S.rho (t, probes k) * S.u (t, probes k)) atTop
          (nhds ((limit k).2.1 0)) ∧
        Tendsto (fun t ↦ S.rho (t, probes k) * S.v (t, probes k)) atTop
          (nhds ((limit k).2.1 1)) ∧
        Tendsto (fun t ↦ S.energy (t, probes k)) atTop (nhds (limit k).2.2) := by
  rw [wakeSteadyConverged_iff]
  refine forall_congr' fun k ↦ ?_
  simp_rw [CompressibleNSState.conservativeAt_def]
  constructor
  · exact fun hk ↦ ⟨(continuous_fst.tendsto _).comp hk,
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp
        (continuous_fst.comp continuous_snd)).tendsto _).comp hk,
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp
        (continuous_fst.comp continuous_snd)).tendsto _).comp hk,
      ((continuous_snd.comp continuous_snd).tendsto _).comp hk⟩
  · rintro ⟨hρ, hu, hv, hE⟩
    have hpi : Tendsto (fun t ↦ ![S.rho (t, probes k) * S.u (t, probes k),
        S.rho (t, probes k) * S.v (t, probes k)]) atTop
        (nhds ![(limit k).2.1 0, (limit k).2.1 1]) := by
      rw [tendsto_pi_nhds]; intro i; fin_cases i <;> assumption
    have hvec := ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).tendsto _).comp hpi
    rw [show WithLp.toLp 2 ![(limit k).2.1 0, (limit k).2.1 1] = (limit k).2.1 from
      by ext i; fin_cases i <;> rfl] at hvec
    exact hρ.prodMk_nhds (hvec.prodMk_nhds hE)

/-- Every steady spatial state lifted via `toSpaceTime` is wake-steady converged. -/
theorem steadyState_wakeSteadyConverged (S : SteadyCompressibleNSState)
    (probes : Fin 6 → EuclideanSpace ℝ (Fin 2)) :
    WakeSteadyConverged S.toSpaceTime probes
      (fun k ↦ S.toSpaceTime.conservativeAt (0, probes k)) := fun k ↦ by
  simp_rw [CompressibleNSState.conservativeAt_def, SteadyCompressibleNSState.toSpaceTime_rho,
    SteadyCompressibleNSState.toSpaceTime_u, SteadyCompressibleNSState.toSpaceTime_v,
    SteadyCompressibleNSState.toSpaceTime_energy]
  exact tendsto_const_nhds

/-- Every steady spatial state lifted via `toSpaceTime` is wake-steady converged at any valid
six-probe wake history configuration `probes` (`ValidWakeProbes probes`), with all limit values
evaluated at distinct downstream wake locations strictly inside `fullFlowDomain` (`x > 1`). -/
theorem steadyState_wakeSteadyConverged_of_valid (S : SteadyCompressibleNSState)
    (probes : Fin 6 → EuclideanSpace ℝ (Fin 2)) (hprobes : ValidWakeProbes probes) :
    WakeSteadyConverged S.toSpaceTime probes
        (fun k ↦ S.toSpaceTime.conservativeAt (0, probes k)) ∧
      (∀ i j, i ≠ j → probes i ≠ probes j) ∧
      (∀ k, probes k ∈ fullFlowDomain ∧ 1 < probes k 0) :=
  ⟨steadyState_wakeSteadyConverged S probes,
   fun _ _ hij h ↦ hij (hprobes.1 h),
   hprobes.2⟩

/-- Transient wake decay witness across all six `sampleWakeHistoryProbes` from `Defs.lean`. -/
theorem transientWake_converges_witness :
    let EInf : ℝ := eosTotalEnergy paperGasParams 1 1 0 1
    let S : CompressibleNSState :=
      { rho := fun z ↦ 1 + Real.exp (-z.1) * (z.2 0 / 10), u := fun _ ↦ 1,
        v := fun z ↦ Real.exp (-z.1), T := fun _ ↦ 1, energy := fun z ↦ EInf + Real.exp (-z.1) }
    WakeSteadyConverged S sampleWakeHistoryProbes (fun _ ↦ (1, WithLp.toLp 2 ![1, 0], EInf)) := by
  intro EInf S; rw [wakeSteadyConverged_iff_components]; intro k
  have hexp := Real.tendsto_exp_neg_atTop_nhds_zero
  have h1 : Tendsto (fun t : ℝ ↦ 1 + Real.exp (-t) * (sampleWakeHistoryProbes k 0 / 10))
      atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (hexp.mul_const (sampleWakeHistoryProbes k 0 / 10))
  exact ⟨h1, by simpa [S] using h1.mul (tendsto_const_nhds (x := (1 : ℝ))),
    by simpa [S] using h1.mul hexp, by simpa [S] using (tendsto_const_nhds (x := EInf)).add hexp⟩

/-- Definitional characterization of `liftToDrag`. -/
theorem liftToDrag_def (c : AerodynamicCoeffs) : liftToDrag c = c.cl / c.cd := rfl

/-- Evaluation of `liftToDrag` on explicit `(cd, cl)` components. -/
@[simp, grind =]
theorem liftToDrag_mk (cd cl : ℝ) : liftToDrag ⟨cd, cl⟩ = cl / cd := rfl

/-- Definitional characterization of `naca4402NektarCoeffs`. -/
theorem naca4402NektarCoeffs_def : naca4402NektarCoeffs = ⟨0.1050, 0.1700⟩ := rfl

/-- Definitional characterization of `naca4402KunzRefCoeffs`. -/
theorem naca4402KunzRefCoeffs_def : naca4402KunzRefCoeffs = ⟨0.1032, 0.1852⟩ := rfl

/-- Symmetric NACA0020 zero-angle-of-attack baseline has zero lift-to-drag ratio. -/
@[simp, grind =]
theorem liftToDrag_naca0020Baseline (cd : ℝ) :
    liftToDrag (naca0020BaselineCoeffs cd) = 0 := by
  rw [liftToDrag_def]; exact zero_div cd

/-- Exact verification of the NACA4402 Nektar++ vs Kunz reference validation table
(`appendix.tex` Table `tb:liftdrag`). -/
theorem naca4402_validation_table :
    0 < naca4402NektarCoeffs.cd ∧ 0 < naca4402NektarCoeffs.cl ∧
    0 < naca4402KunzRefCoeffs.cd ∧ 0 < naca4402KunzRefCoeffs.cl ∧
    |naca4402NektarCoeffs.cd - naca4402KunzRefCoeffs.cd| / naca4402KunzRefCoeffs.cd =
      3 / 172 ∧
    |100 * ((naca4402NektarCoeffs.cd - naca4402KunzRefCoeffs.cd) /
      naca4402KunzRefCoeffs.cd) - 1.7| < 0.05 ∧
    |naca4402NektarCoeffs.cl - naca4402KunzRefCoeffs.cl| / naca4402KunzRefCoeffs.cl =
      38 / 463 ∧
    |100 * ((naca4402NektarCoeffs.cl - naca4402KunzRefCoeffs.cl) /
      naca4402KunzRefCoeffs.cl) + 8.2| < 0.01 ∧
    liftToDrag naca4402NektarCoeffs = 34 / 21 ∧
    liftToDrag naca4402KunzRefCoeffs = 463 / 258 := by
  rw [naca4402NektarCoeffs_def, naca4402KunzRefCoeffs_def, liftToDrag_mk, liftToDrag_mk]
  norm_num

end WakeAndValidation

end Papers.arxiv_2302_00807

end
