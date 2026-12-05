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
public import Papers.arxiv_2310_09566.NumericalFluxes

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Basic.Real.Basic
import Papers.arxiv_2310_09566.Hyperbolicity.Algebra

/-!
# One-Dimensional Entropy-Conservative and Entropy-Stable DG Schemes (`arXiv:2310.09566v1`)

Formalizes the one-dimensional semi-discrete flux-differencing discontinuous Galerkin (DG)
discretizations, discrete cell and domain integrals, conservation and `k`-th order volume
accuracy, local and global discrete entropy conservation and stability (Theorems 1–4), and the
Appendix A conservative-to-primitive velocity-root bracketing bounds of Bhoriya, Biswas, Kumar,
and Chandrashekhar (`arXiv:2310.09566v1`, `main.tex` lines 811–1021
and 1850–1872) under standard Lean axioms:

- **1D Semi-Discrete Scheme and Discrete Integrals** (`\eqref{scheme_1D}`, `\eqref{int_1D}`,
  lines 815–834): `scheme1DCellRHS`, `scheme1D_scaled_eq_iff`, `scheme1DCellRHS_eq_fluxDiffRHS`,
  `scheme1DCoupledRHS`, `scheme1DCoupledRHS_eq_coupledFluxDiffRHS`, `periodicBoundaryFlux1D`,
  `scheme1DPeriodicRHS`, `scheme1DPeriodicRHS_eq_coupledFluxDiffRHS`, `cellDiscreteIntegral1D`,
  `cellDiscreteEntropy1D`, `totalDiscreteIntegral1D`, `totalDiscreteEntropy1D`.
- **Theorem 1** (, lines 836–919): `thm1_cell_conservation_1D`,
  `thm1_global_conservation_1D`, `thm1_periodic_conservation_1D`,
  `thm1_periodic_sourceFreeComponents_conserved_1D`, `thm1_volume_accuracy_1D`,
  `thm1_cell_entropy_balance_1D`, `thm1_cell_entropy_consistentFlux_1D`,
  `thm1_local_fluidEntropy_conservation_1D`, `thm1_periodic_fluidEntropy_conservation_1D`,
  `thm1_local_totalEntropy_balance_1D`, `thm1_periodic_totalEntropy_balance_1D`,
  `thm1_periodic_totalEntropy_conservation_1D`.
- **Theorem 2** (lines 987–989): `thm2_plasmaEC_conservation_accuracy_1D`,
  `thm2_plasmaEC_fluidEntropy_conservation_1D`, `thm2_plasmaEC_totalEntropy_balance_1D`.
- **Theorems 3 and 4** (lines 995–1020): `thm3_periodic_fluidEntropy_stable_1D`,
  `thm3_compactSupport_fluidEntropy_stable_1D`, `thm3_periodic_totalEntropy_balance_1D`,
  `thm3_periodic_totalEntropy_stable_neutral_1D`, `thm4_plasmaLLF_fluidEntropy_stable_1D`,
  `thm4_plasmaLLF_totalEntropy_balance_1D`, `thm4_plasmaLLF_totalEntropy_stable_1D`,
  `thm4_interfaceWaveSpeedX_entropy_stable_1D`, `thm4_plasmaMatrixES_totalEntropy_balance_1D`,
  `thm4_plasmaMatrixES_totalEntropy_stable_1D`.
- **Appendix A Root Bracketing & Non-Vacuity** (lines 1851–1866): `cons2PrimLowerBound`,
  `cons2PrimUpperBound`, `cons2PrimInitialGuess`, `cons2Prim_root_bracketing`,
  `cons2Prim_root_bracketing_sampleFluidPrim_witness`, `scheme1D_llf_strict_dissipation_witness`.

## Source correspondence & errata
- `main.tex` Sections 3.1.1–3.1.4 (811–1021) and Appendix A
  (1851–1866).
- Per Erratum E2 (lines 482–484, 868), `\mathcal{V}_f \cdot \mathcal{S} = 0` holds unconditionally
  for the fluid entropy pair (`plasmaFluidEntropy`), whereas the total entropy pair
  (`plasmaEntropy`) retains the Maxwell–fluid coupling
  `-\mathbf{E} \cdot \mathbf{j} + \chi\phi\rho_c` and vanishes for neutral/uncharged species
  (`r_i = r_e = 0`).
- Per Erratum E4 (lines 1016–1020), Theorem 4 pairs scalar Local Lax–Friedrichs and matrix
  dissipation with the entropy-conservative baseline `plasmaECFluxX` (`plasmaLLFECFluxX`,
  `plasmaMatrixESFluxX`).
- In Appendix A line 1862, the shift `z` writes `u_{lb}, u_{ub}` for `v_{lb}, v_{ub}`.
-/

public section

namespace Papers.arxiv_2310_09566

open NumericalAnalysis NumericalAnalysis.SummationByParts
open scoped ContDiff Matrix Topology

/-! ### 1. 1D Semi-Discrete Scheme and Discrete Integrals -/
section SchemeAndIntegrals

/-- Nodal time-derivative right-hand side of the 1D flux-differencing DG scheme on a cell of width
`Δx` with degree `k` Gauss–Lobatto quadrature, two-point volume flux `fVol`, nodal source `S`, and
left/right interface fluxes `fHatL`, `fHatR`. -/
noncomputable def scheme1DCellRHS (k : ℕ) (Δx : ℝ)
    (f : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fVol : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (S : (Fin 18 → ℝ) → Fin 18 → ℝ) (fHatL fHatR : Fin 18 → ℝ)
    (u : Fin (k + 1) → Fin 18 → ℝ) (j : Fin (k + 1)) : Fin 18 → ℝ :=
  -(2 / Δx) • ((2 : ℝ) • ∑ m : Fin (k + 1), gllDiffMatrix k j m • fVol (u j) (u m) -
    (boundaryTau k j / DiscontinuousGalerkin.gllRefWeights k j) •
      (f (u j) - boundaryFluxStar k fHatL fHatR j)) + S (u j)

theorem scheme1DCellRHS_def (k : ℕ) (Δx : ℝ)
    (f : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fVol : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (S : (Fin 18 → ℝ) → Fin 18 → ℝ) (fHatL fHatR : Fin 18 → ℝ)
    (u : Fin (k + 1) → Fin 18 → ℝ) :
    scheme1DCellRHS k Δx f fVol S fHatL fHatR u = fun j ↦
      -(2 / Δx) • ((2 : ℝ) • ∑ m : Fin (k + 1), gllDiffMatrix k j m • fVol (u j) (u m) -
        (boundaryTau k j / DiscontinuousGalerkin.gllRefWeights k j) •
          (f (u j) - boundaryFluxStar k fHatL fHatR j)) + S (u j) := by rfl

@[simp, grind =] theorem scheme1DCellRHS_apply (k : ℕ) (Δx : ℝ)
    (f : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fVol : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (S : (Fin 18 → ℝ) → Fin 18 → ℝ) (fHatL fHatR : Fin 18 → ℝ)
    (u : Fin (k + 1) → Fin 18 → ℝ) (j : Fin (k + 1)) :
    scheme1DCellRHS k Δx f fVol S fHatL fHatR u j =
      -(2 / Δx) • ((2 : ℝ) • ∑ m : Fin (k + 1), gllDiffMatrix k j m • fVol (u j) (u m) -
        (boundaryTau k j / DiscontinuousGalerkin.gllRefWeights k j) •
          (f (u j) - boundaryFluxStar k fHatL fHatR j)) + S (u j) := by rfl

/-- Equivalence between the explicit ODE form `dU_dt j = scheme1DCellRHS ...` and the Jacobian
`(Δx / 2)`-scaled strong flux-differencing balance for `Δx ≠ 0`. -/
theorem scheme1D_scaled_eq_iff (k : ℕ) {Δx : ℝ} (hΔx : Δx ≠ 0)
    (f : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fVol : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (S : (Fin 18 → ℝ) → Fin 18 → ℝ) (fHatL fHatR : Fin 18 → ℝ)
    (u dU_dt : Fin (k + 1) → Fin 18 → ℝ) (j : Fin (k + 1)) :
    dU_dt j = scheme1DCellRHS k Δx f fVol S fHatL fHatR u j ↔
      (Δx / 2) • dU_dt j +
          (2 : ℝ) • ∑ m : Fin (k + 1), gllDiffMatrix k j m • fVol (u j) (u m) =
        (boundaryTau k j / DiscontinuousGalerkin.gllRefWeights k j) •
          (f (u j) - boundaryFluxStar k fHatL fHatR j) + (Δx / 2) • S (u j) := by
  set V := (2 : ℝ) • ∑ m : Fin (k + 1), gllDiffMatrix k j m • fVol (u j) (u m)
  set P := (boundaryTau k j / DiscontinuousGalerkin.gllRefWeights k j) •
    (f (u j) - boundaryFluxStar k fHatL fHatR j)
  rw [scheme1DCellRHS_apply]
  change dU_dt j = -(2 / Δx) • (V - P) + S (u j) ↔
    (Δx / 2) • dU_dt j + V = P + (Δx / 2) • S (u j)
  constructor
  · intro h; rw [h]; ext c
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [hΔx]; ring
  · intro h; ext c
    have hc := congrFun h c
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hc ⊢
    have hmul : dU_dt j c = (2 / Δx) * ((Δx / 2) * dU_dt j c) := by field_simp [hΔx]
    rw [hmul, show (Δx / 2) * dU_dt j c = P c + (Δx / 2) * S (u j) c - V c by linarith]
    field_simp [hΔx]; ring

/-- Bridge identifying `scheme1DCellRHS` with `fluxDiffRHS` on physical-cell Gauss–Lobatto weights
and differentiation matrix plus the nodal source term `S (u j)`. -/
theorem scheme1DCellRHS_eq_fluxDiffRHS {k : ℕ} (hk : 1 ≤ k) {Δx : ℝ} (hΔx : Δx ≠ 0)
    (f : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fVol : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (S : (Fin 18 → ℝ) → Fin 18 → ℝ) (fHatL fHatR : Fin 18 → ℝ)
    (u : Fin (k + 1) → Fin 18 → ℝ) (j : Fin (k + 1)) :
    scheme1DCellRHS k Δx f fVol S fHatL fHatR u j =
      fluxDiffRHS (gllCellWeights Δx k) (gllCellDiffMatrix Δx k) f fVol fHatL fHatR u j +
        S (u j) := by
  rw [scheme1DCellRHS_apply, fluxDiffRHS_gllCell_eq hk hΔx]

/-- Multi-cell coupled 1D semi-discrete DG right-hand side on `M : Mesh1D Nx` with interior
interface numerical flux `fSurf` and outer boundary fluxes `fBdyL`, `fBdyR`. -/
noncomputable def scheme1DCoupledRHS {Nx : ℕ} (M : Mesh1D Nx) (k : ℕ)
    (f : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fVol fSurf : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (S : (Fin 18 → ℝ) → Fin 18 → ℝ) (fBdyL fBdyR : Fin 18 → ℝ)
    (u : Fin Nx → Fin (k + 1) → Fin 18 → ℝ)
    (i : Fin Nx) (j : Fin (k + 1)) : Fin 18 → ℝ :=
  scheme1DCellRHS k (M.cellStep i) f fVol S
    (coupledSurfaceFluxLeft fSurf fBdyL u i)
    (coupledSurfaceFluxRight fSurf fBdyR u i) (u i) j

theorem scheme1DCoupledRHS_def {Nx : ℕ} (M : Mesh1D Nx) (k : ℕ)
    (f : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fVol fSurf : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (S : (Fin 18 → ℝ) → Fin 18 → ℝ) (fBdyL fBdyR : Fin 18 → ℝ)
    (u : Fin Nx → Fin (k + 1) → Fin 18 → ℝ) :
    scheme1DCoupledRHS M k f fVol fSurf S fBdyL fBdyR u = fun i j ↦
      scheme1DCellRHS k (M.cellStep i) f fVol S
        (coupledSurfaceFluxLeft fSurf fBdyL u i)
        (coupledSurfaceFluxRight fSurf fBdyR u i) (u i) j := by rfl

@[simp, grind =] theorem scheme1DCoupledRHS_apply {Nx : ℕ} (M : Mesh1D Nx) (k : ℕ)
    (f : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fVol fSurf : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (S : (Fin 18 → ℝ) → Fin 18 → ℝ) (fBdyL fBdyR : Fin 18 → ℝ)
    (u : Fin Nx → Fin (k + 1) → Fin 18 → ℝ)
    (i : Fin Nx) (j : Fin (k + 1)) :
    scheme1DCoupledRHS M k f fVol fSurf S fBdyL fBdyR u i j =
      scheme1DCellRHS k (M.cellStep i) f fVol S
        (coupledSurfaceFluxLeft fSurf fBdyL u i)
        (coupledSurfaceFluxRight fSurf fBdyR u i) (u i) j := by rfl

/-- Bridge identifying `scheme1DCoupledRHS` on `M : Mesh1D Nx` with `coupledFluxDiffRHS` plus the
nodal source `S (u i j)` for `1 ≤ k`. -/
theorem scheme1DCoupledRHS_eq_coupledFluxDiffRHS {Nx k : ℕ} (hk : 1 ≤ k) (M : Mesh1D Nx)
    (f : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fVol fSurf : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (S : (Fin 18 → ℝ) → Fin 18 → ℝ) (fBdyL fBdyR : Fin 18 → ℝ)
    (u : Fin Nx → Fin (k + 1) → Fin 18 → ℝ)
    (i : Fin Nx) (j : Fin (k + 1)) :
    scheme1DCoupledRHS M k f fVol fSurf S fBdyL fBdyR u i j =
      coupledFluxDiffRHS (fun r ↦ gllCellWeights (M.cellStep r) k)
        (fun r ↦ gllCellDiffMatrix (M.cellStep r) k) f fVol fSurf fBdyL fBdyR u i j +
        S (u i j) := by
  rw [scheme1DCoupledRHS_apply, scheme1DCellRHS_eq_fluxDiffRHS hk (M.cellStep_pos i).ne',
    coupledFluxDiffRHS_apply]

/-- Shared periodic wrap-around outer interface flux connecting the right endpoint of cell
`Nx - 1` to the left endpoint of cell `0` when `0 < Nx`. -/
def periodicBoundaryFlux1D {Nx k : ℕ}
    (fSurf : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (u : Fin Nx → Fin (k + 1) → Fin 18 → ℝ) : Fin 18 → ℝ :=
  if hNx : 0 < Nx then fSurf (u ⟨Nx - 1, by omega⟩ (Fin.last k)) (u ⟨0, hNx⟩ 0) else 0

theorem periodicBoundaryFlux1D_def {Nx k : ℕ}
    (fSurf : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ) :
    periodicBoundaryFlux1D (Nx := Nx) (k := k) fSurf = fun u ↦
      if hNx : 0 < Nx then fSurf (u ⟨Nx - 1, by omega⟩ (Fin.last k)) (u ⟨0, hNx⟩ 0) else 0 := by
  rfl

@[simp, grind =] theorem periodicBoundaryFlux1D_apply {Nx k : ℕ}
    (fSurf : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (u : Fin Nx → Fin (k + 1) → Fin 18 → ℝ) :
    periodicBoundaryFlux1D fSurf u =
      if hNx : 0 < Nx then fSurf (u ⟨Nx - 1, by omega⟩ (Fin.last k)) (u ⟨0, hNx⟩ 0) else 0 := by
  rfl

/-- Explicit wrap-around evaluation of `periodicBoundaryFlux1D` when `0 < Nx`. -/
theorem periodicBoundaryFlux1D_of_pos {Nx k : ℕ} (hNx : 0 < Nx)
    (fSurf : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (u : Fin Nx → Fin (k + 1) → Fin 18 → ℝ) :
    periodicBoundaryFlux1D fSurf u =
      fSurf (u ⟨Nx - 1, by omega⟩ (Fin.last k)) (u ⟨0, hNx⟩ 0) := by
  simp [periodicBoundaryFlux1D_apply, hNx]

/-- Periodic multi-cell 1D semi-discrete DG right-hand side on `M : Mesh1D Nx` using
`periodicBoundaryFlux1D fSurf u` at both outer domain endpoints. -/
noncomputable def scheme1DPeriodicRHS {Nx : ℕ} (M : Mesh1D Nx) (k : ℕ)
    (f : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fVol fSurf : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (S : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (u : Fin Nx → Fin (k + 1) → Fin 18 → ℝ)
    (i : Fin Nx) (j : Fin (k + 1)) : Fin 18 → ℝ :=
  scheme1DCoupledRHS M k f fVol fSurf S
    (periodicBoundaryFlux1D fSurf u) (periodicBoundaryFlux1D fSurf u) u i j

theorem scheme1DPeriodicRHS_def {Nx : ℕ} (M : Mesh1D Nx) (k : ℕ)
    (f : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fVol fSurf : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (S : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (u : Fin Nx → Fin (k + 1) → Fin 18 → ℝ) :
    scheme1DPeriodicRHS M k f fVol fSurf S u = fun i j ↦
      scheme1DCoupledRHS M k f fVol fSurf S
        (periodicBoundaryFlux1D fSurf u) (periodicBoundaryFlux1D fSurf u) u i j := by rfl

@[simp, grind =] theorem scheme1DPeriodicRHS_apply {Nx : ℕ} (M : Mesh1D Nx) (k : ℕ)
    (f : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fVol fSurf : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (S : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (u : Fin Nx → Fin (k + 1) → Fin 18 → ℝ)
    (i : Fin Nx) (j : Fin (k + 1)) :
    scheme1DPeriodicRHS M k f fVol fSurf S u i j =
      scheme1DCoupledRHS M k f fVol fSurf S
        (periodicBoundaryFlux1D fSurf u) (periodicBoundaryFlux1D fSurf u) u i j := by rfl

/-- Bridge identifying `scheme1DPeriodicRHS` with `coupledFluxDiffRHS` under shared periodic outer
fluxes plus `S (u i j)`. -/
theorem scheme1DPeriodicRHS_eq_coupledFluxDiffRHS {Nx k : ℕ} (hk : 1 ≤ k) (M : Mesh1D Nx)
    (f : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (fVol fSurf : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ)
    (S : (Fin 18 → ℝ) → Fin 18 → ℝ)
    (u : Fin Nx → Fin (k + 1) → Fin 18 → ℝ)
    (i : Fin Nx) (j : Fin (k + 1)) :
    scheme1DPeriodicRHS M k f fVol fSurf S u i j =
      coupledFluxDiffRHS (fun r ↦ gllCellWeights (M.cellStep r) k)
        (fun r ↦ gllCellDiffMatrix (M.cellStep r) k) f fVol fSurf
        (periodicBoundaryFlux1D fSurf u) (periodicBoundaryFlux1D fSurf u) u i j + S (u i j) :=
  scheme1DCoupledRHS_eq_coupledFluxDiffRHS hk M f fVol fSurf S _ _ u i j

/-- Single-cell discrete Gauss–Lobatto integral `(Δx / 2) • ∑_{j=0}^k ω_j • U_j` of a conservative
state profile `u`. -/
noncomputable def cellDiscreteIntegral1D (Δx : ℝ) (k : ℕ)
    (u : Fin (k + 1) → Fin 18 → ℝ) : Fin 18 → ℝ :=
  (Δx / 2) • ∑ j : Fin (k + 1), DiscontinuousGalerkin.gllRefWeights k j • u j

theorem cellDiscreteIntegral1D_def (Δx : ℝ) (k : ℕ) :
    cellDiscreteIntegral1D Δx k = fun u ↦
      (Δx / 2) • ∑ j : Fin (k + 1), DiscontinuousGalerkin.gllRefWeights k j • u j := by rfl

@[simp, grind =] theorem cellDiscreteIntegral1D_apply (Δx : ℝ) (k : ℕ)
    (u : Fin (k + 1) → Fin 18 → ℝ) (c : Fin 18) :
    cellDiscreteIntegral1D Δx k u c =
      (Δx / 2) * ∑ j : Fin (k + 1), DiscontinuousGalerkin.gllRefWeights k j * u j c := by
  simp [cellDiscreteIntegral1D_def, Finset.sum_apply]

/-- Bridge identifying `cellDiscreteIntegral1D` with `discreteMass (gllCellWeights Δx k)`. -/
theorem cellDiscreteIntegral1D_eq_discreteMass (Δx : ℝ) (k : ℕ)
    (u : Fin (k + 1) → Fin 18 → ℝ) :
    cellDiscreteIntegral1D Δx k u = discreteMass (gllCellWeights Δx k) u := by
  ext c; simp [cellDiscreteIntegral1D_apply, discreteMass_apply, gllCellWeights_apply,
    Finset.mul_sum, mul_assoc]

/-- Single-cell discrete Gauss–Lobatto entropy integral `(Δx / 2) * ∑_{j=0}^k ω_j * η(U_j)`. -/
noncomputable def cellDiscreteEntropy1D (Δx : ℝ) (k : ℕ)
    (η : (Fin 18 → ℝ) → ℝ) (u : Fin (k + 1) → Fin 18 → ℝ) : ℝ :=
  (Δx / 2) * ∑ j : Fin (k + 1), DiscontinuousGalerkin.gllRefWeights k j * η (u j)

theorem cellDiscreteEntropy1D_def (Δx : ℝ) (k : ℕ) (η : (Fin 18 → ℝ) → ℝ) :
    cellDiscreteEntropy1D Δx k η = fun u ↦
      (Δx / 2) * ∑ j : Fin (k + 1), DiscontinuousGalerkin.gllRefWeights k j * η (u j) := by rfl

@[simp, grind =] theorem cellDiscreteEntropy1D_apply (Δx : ℝ) (k : ℕ)
    (η : (Fin 18 → ℝ) → ℝ) (u : Fin (k + 1) → Fin 18 → ℝ) :
    cellDiscreteEntropy1D Δx k η u =
      (Δx / 2) * ∑ j : Fin (k + 1), DiscontinuousGalerkin.gllRefWeights k j * η (u j) := by rfl

/-- Bridge identifying `cellDiscreteEntropy1D` with `discreteEntropy (gllCellWeights Δx k)`. -/
theorem cellDiscreteEntropy1D_eq_discreteEntropy (Δx : ℝ) (k : ℕ)
    (η : (Fin 18 → ℝ) → ℝ) (u : Fin (k + 1) → Fin 18 → ℝ) :
    cellDiscreteEntropy1D Δx k η u = discreteEntropy (gllCellWeights Δx k) η u := by
  simp [cellDiscreteEntropy1D_apply, discreteEntropy_def, gllCellWeights_apply,
    Finset.mul_sum, mul_assoc]

/-- Total multi-cell discrete conservative integral `∑_i cellDiscreteIntegral1D (M.cellStep i) k`
over `M : Mesh1D Nx`. -/
noncomputable def totalDiscreteIntegral1D {Nx : ℕ} (M : Mesh1D Nx) (k : ℕ)
    (u : Fin Nx → Fin (k + 1) → Fin 18 → ℝ) : Fin 18 → ℝ :=
  ∑ i : Fin Nx, cellDiscreteIntegral1D (M.cellStep i) k (u i)

theorem totalDiscreteIntegral1D_def {Nx : ℕ} (M : Mesh1D Nx) (k : ℕ) :
    totalDiscreteIntegral1D M k =
      fun u ↦ ∑ i : Fin Nx, cellDiscreteIntegral1D (M.cellStep i) k (u i) := by rfl

@[simp, grind =] theorem totalDiscreteIntegral1D_apply {Nx : ℕ} (M : Mesh1D Nx) (k : ℕ)
    (u : Fin Nx → Fin (k + 1) → Fin 18 → ℝ) (c : Fin 18) :
    totalDiscreteIntegral1D M k u c =
      ∑ i : Fin Nx, cellDiscreteIntegral1D (M.cellStep i) k (u i) c := by
  simp [totalDiscreteIntegral1D_def, Finset.sum_apply]

/-- Bridge identifying `totalDiscreteIntegral1D` with `totalDiscreteMass` on physical-cell GLL
weights. -/
theorem totalDiscreteIntegral1D_eq_totalDiscreteMass {Nx : ℕ} (M : Mesh1D Nx) (k : ℕ)
    (u : Fin Nx → Fin (k + 1) → Fin 18 → ℝ) :
    totalDiscreteIntegral1D M k u =
      totalDiscreteMass (fun i ↦ gllCellWeights (M.cellStep i) k) u := by
  rw [totalDiscreteIntegral1D_def, totalDiscreteMass_def]
  exact Finset.sum_congr rfl fun i _ ↦ cellDiscreteIntegral1D_eq_discreteMass _ _ _

/-- Total multi-cell discrete entropy integral `∑_i cellDiscreteEntropy1D (M.cellStep i) k η`
over `M : Mesh1D Nx`. -/
noncomputable def totalDiscreteEntropy1D {Nx : ℕ} (M : Mesh1D Nx) (k : ℕ)
    (η : (Fin 18 → ℝ) → ℝ) (u : Fin Nx → Fin (k + 1) → Fin 18 → ℝ) : ℝ :=
  ∑ i : Fin Nx, cellDiscreteEntropy1D (M.cellStep i) k η (u i)

theorem totalDiscreteEntropy1D_def {Nx : ℕ} (M : Mesh1D Nx) (k : ℕ) (η : (Fin 18 → ℝ) → ℝ) :
    totalDiscreteEntropy1D M k η =
      fun u ↦ ∑ i : Fin Nx, cellDiscreteEntropy1D (M.cellStep i) k η (u i) := by rfl

@[simp, grind =] theorem totalDiscreteEntropy1D_apply {Nx : ℕ} (M : Mesh1D Nx) (k : ℕ)
    (η : (Fin 18 → ℝ) → ℝ) (u : Fin Nx → Fin (k + 1) → Fin 18 → ℝ) :
    totalDiscreteEntropy1D M k η u =
      ∑ i : Fin Nx, cellDiscreteEntropy1D (M.cellStep i) k η (u i) := by rfl

/-- Bridge identifying `totalDiscreteEntropy1D` with `totalDiscreteEntropy` on physical-cell GLL
weights. -/
theorem totalDiscreteEntropy1D_eq_totalDiscreteEntropy {Nx : ℕ} (M : Mesh1D Nx) (k : ℕ)
    (η : (Fin 18 → ℝ) → ℝ) (u : Fin Nx → Fin (k + 1) → Fin 18 → ℝ) :
    totalDiscreteEntropy1D M k η u =
      totalDiscreteEntropy (fun i ↦ gllCellWeights (M.cellStep i) k) η u := by
  rw [totalDiscreteEntropy1D_apply, totalDiscreteEntropy_def]
  exact Finset.sum_congr rfl fun i _ ↦ cellDiscreteEntropy1D_eq_discreteEntropy _ _ _ _

end SchemeAndIntegrals

/-! ### 2. Conservation, `k`-th Order Volume Accuracy, and Discrete Entropy Conservation -/
section Theorem1

private lemma leftBoundaryState_fin_succ {m : ℕ} (k : ℕ) (v : Fin (k + 1) → Fin m → ℝ) :
    leftBoundaryState v = v 0 :=
  leftBoundaryState_of_pos (Nat.succ_pos k) v

private lemma rightBoundaryState_fin_succ {m : ℕ} (k : ℕ) (v : Fin (k + 1) → Fin m → ℝ) :
    rightBoundaryState v = v (Fin.last k) := by
  rw [rightBoundaryState_of_pos (Nat.succ_pos k)]
  exact congrArg v (Fin.ext (Nat.add_sub_cancel k 1))

private lemma isFSBP_meshCell {Nx k : ℕ} (hk : 1 ≤ k) (M : Mesh1D Nx) (i : Fin Nx) :
    IsFSBPOperator (polySubmodule k) (gllCellNodes (M.xLeft i) (M.xRight i) k)
      (gllCellWeights (M.cellStep i) k) (gllCellDiffMatrix (M.cellStep i) k) := by
  rw [Mesh1D.cellStep_apply]; exact isFSBPOperator_gllCell hk (M.xLeft_lt_xRight i)

private lemma plasmaSource_sourceFree_component (γi γe ri re χ : ℝ) (U : Fin 18 → ℝ)
    {c : Fin 18} (hc : c = 0 ∨ c = 5 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 17) :
    plasmaSource γi γe ri re χ U c = 0 := by
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [plasmaSource_apply, fin18OfBlocks_apply]

private lemma plasmaSource_zero_of_neutral (γi γe χ : ℝ) (U : Fin 18 → ℝ) :
    plasmaSource γi γe 0 0 χ U = 0 := by
  ext c; fin_cases c <;>
    simp [plasmaSource_apply, fin18OfBlocks_apply, chargeDensity_apply, currentDensity_zero,
      currentDensity_one, currentDensity_two]

/-- Single-cell semi-discrete conservation balance on `[xL, xR]`: for any consistent symmetric
two-point volume flux `fEC`, the cell integral evolves by `fHatL - fHatR` plus the quadrature
source sum. -/
theorem thm1_cell_conservation_1D {k : ℕ} (hk : 1 ≤ k) {xL xR : ℝ} (hx : xL < xR)
    {Ω : Set (Fin 18 → ℝ)} {f : (Fin 18 → ℝ) → Fin 18 → ℝ}
    {fEC : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {S : (Fin 18 → ℝ) → Fin 18 → ℝ} {fHatL fHatR : Fin 18 → ℝ}
    {u : ℝ → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hcons : IsConsistentFlux Ω f fEC) (hsym : IsSymmetricFlux Ω fEC)
    (hu : ∀ j, u t j ∈ Ω)
    (hode : ∀ j, HasDerivAt (fun τ ↦ u τ j)
      (scheme1DCellRHS k (xR - xL) f fEC S fHatL fHatR (u t) j) t) :
    HasDerivAt (fun τ ↦ cellDiscreteIntegral1D (xR - xL) k (u τ))
      (fHatL - fHatR +
        ∑ j : Fin (k + 1), gllCellWeights (xR - xL) k j • S (u t j)) t := by
  have hΔx : xR - xL ≠ 0 := (sub_pos.mpr hx).ne'
  have hode' : ∀ j, HasDerivAt (fun τ ↦ u τ j)
      (fluxDiffRHS (gllCellWeights (xR - xL) k) (gllCellDiffMatrix (xR - xL) k) f fEC
        fHatL fHatR (u t) j + S (u t j)) t := fun j ↦ by
    simpa only [scheme1DCellRHS_eq_fluxDiffRHS hk hΔx] using hode j
  have hd := hasDerivAt_discreteMass_fluxDiff_withSource (by omega)
    (isFSBPOperator_gllCell hk hx) hcons hsym hu hode'
  rw [discreteMass_def] at hd
  simpa only [cellDiscreteIntegral1D_eq_discreteMass] using hd

private lemma hasDerivAt_pi_sub_lin {v s : Fin 18 → ℝ} {g : ℝ → Fin 18 → ℝ} {t : ℝ}
    (hg : HasDerivAt g (v + s) t) :
    HasDerivAt (fun τ ↦ g τ - (τ - t) • s) v t := by
  rw [hasDerivAt_pi] at hg ⊢
  intro c
  have hlin : HasDerivAt (fun τ : ℝ ↦ (τ - t) * s c) (s c) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).sub_const t).mul_const (s c)
  simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, add_sub_cancel_right] using
    (hg c).fun_sub hlin

/-- Multi-cell global semi-discrete conservation balance on `M : Mesh1D Nx`: interior interface
fluxes telescope, leaving `fBdyL - fBdyR` plus the global quadrature source sum. -/
theorem thm1_global_conservation_1D {Nx k : ℕ} (hNx : 0 < Nx) (hk : 1 ≤ k) (M : Mesh1D Nx)
    {Ω : Set (Fin 18 → ℝ)} {f : (Fin 18 → ℝ) → Fin 18 → ℝ}
    {fEC fSurf : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {S : (Fin 18 → ℝ) → Fin 18 → ℝ} {fBdyL fBdyR : Fin 18 → ℝ}
    {u : ℝ → Fin Nx → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hcons : IsConsistentFlux Ω f fEC) (hsym : IsSymmetricFlux Ω fEC)
    (hu : ∀ i j, u t i j ∈ Ω)
    (hode : ∀ i j, HasDerivAt (fun τ ↦ u τ i j)
      (scheme1DCoupledRHS M k f fEC fSurf S fBdyL fBdyR (u t) i j) t) :
    HasDerivAt (fun τ ↦ totalDiscreteIntegral1D M k (u τ))
      (fBdyL - fBdyR + ∑ i : Fin Nx, ∑ j : Fin (k + 1),
        gllCellWeights (M.cellStep i) k j • S (u t i j)) t := by
  let p : Fin Nx → Fin (k + 1) → ℝ := fun i ↦ gllCellWeights (M.cellStep i) k
  let D : Fin Nx → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    fun i ↦ gllCellDiffMatrix (M.cellStep i) k
  let u₀ : ℝ → Fin Nx → Fin (k + 1) → Fin 18 → ℝ := fun τ i j ↦ u τ i j - (τ - t) • S (u t i j)
  have hu₀_t : u₀ t = u t := by ext i j c; simp [u₀]
  have hu₀_ode : ∀ i j, HasDerivAt (fun τ ↦ u₀ τ i j)
      (coupledFluxDiffRHS p D f fEC fSurf fBdyL fBdyR (u₀ t) i j) t := fun i j ↦ by
    have h1 := hode i j
    rw [scheme1DCoupledRHS_eq_coupledFluxDiffRHS hk] at h1
    simpa only [u₀, hu₀_t] using hasDerivAt_pi_sub_lin h1
  have hmass₀ := hasDerivAt_totalDiscreteMass_coupled hNx (fun _ ↦ by omega)
    (isFSBP_meshCell hk M) hcons hsym (fun i j ↦ hu₀_t ▸ hu i j) hu₀_ode
  set srcSum : Fin 18 → ℝ := ∑ i : Fin Nx, ∑ j : Fin (k + 1), p i j • S (u t i j)
  rw [hasDerivAt_pi] at hmass₀ ⊢
  intro c
  have hlin : HasDerivAt (fun τ : ℝ ↦ (τ - t) * srcSum c) (srcSum c) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).sub_const t).mul_const (srcSum c)
  have hfun : (fun τ ↦ totalDiscreteIntegral1D M k (u τ) c) =
      fun τ ↦ totalDiscreteMass p (u₀ τ) c + (τ - t) * srcSum c := by
    ext τ
    simp only [totalDiscreteIntegral1D_eq_totalDiscreteMass, totalDiscreteMass_def,
      Finset.sum_apply, discreteMass_apply, Pi.smul_apply, smul_eq_mul, u₀, srcSum, Pi.sub_apply]
    simp_rw [mul_sub, Finset.sum_sub_distrib,
      show ∀ (i : Fin Nx) (j : Fin (k + 1)),
          p i j * ((τ - t) * S (u t i j) c) = (τ - t) * (p i j * S (u t i j) c)
        from fun _ _ ↦ by ring,
      ← Finset.mul_sum]
    ring
  rw [hfun, Pi.add_apply]
  exact (hmass₀ c).fun_add hlin

/-- Periodic multi-cell semi-discrete conservation balance on `M : Mesh1D Nx`: outer boundary
fluxes cancel identically, leaving only the global quadrature source sum. -/
theorem thm1_periodic_conservation_1D {Nx k : ℕ} (hNx : 0 < Nx) (hk : 1 ≤ k) (M : Mesh1D Nx)
    {Ω : Set (Fin 18 → ℝ)} {f : (Fin 18 → ℝ) → Fin 18 → ℝ}
    {fEC fSurf : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {S : (Fin 18 → ℝ) → Fin 18 → ℝ}
    {u : ℝ → Fin Nx → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hcons : IsConsistentFlux Ω f fEC) (hsym : IsSymmetricFlux Ω fEC)
    (hu : ∀ i j, u t i j ∈ Ω)
    (hode : ∀ i j, HasDerivAt (fun τ ↦ u τ i j)
      (scheme1DPeriodicRHS M k f fEC fSurf S (u t) i j) t) :
    HasDerivAt (fun τ ↦ totalDiscreteIntegral1D M k (u τ))
      (∑ i : Fin Nx, ∑ j : Fin (k + 1),
        gllCellWeights (M.cellStep i) k j • S (u t i j)) t := by
  simpa only [sub_self, zero_add] using
    thm1_global_conservation_1D hNx hk M hcons hsym hu hode

/-- Exact periodic conservation of the six source-free two-fluid plasma components: ion mass
(`0`), electron mass (`5`), magnetic field (`10, 11, 12`), and magnetic-cleaning potential (`17`).
-/
theorem thm1_periodic_sourceFreeComponents_conserved_1D
    {γi γe : ℝ} (ri re χ κ : ℝ) {Nx k : ℕ} (hNx : 0 < Nx) (hk : 1 ≤ k) (M : Mesh1D Nx)
    {fEC fSurf : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {u : ℝ → Fin Nx → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hcons : IsConsistentFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ) fEC)
    (hsym : IsSymmetricFlux (admissiblePlasmaConsSet γi γe) fEC)
    (hu : ∀ i j, u t i j ∈ admissiblePlasmaConsSet γi γe)
    (hode : ∀ i j, HasDerivAt (fun τ ↦ u τ i j)
      (scheme1DPeriodicRHS M k (plasmaFluxX γi γe χ κ) fEC fSurf
        (plasmaSource γi γe ri re χ) (u t) i j) t) :
    ∀ c : Fin 18, (c = 0 ∨ c = 5 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 17) →
      HasDerivAt (fun τ ↦ totalDiscreteIntegral1D M k (u τ) c) 0 t := by
  intro c hc
  have hvec := hasDerivAt_pi.mp (thm1_periodic_conservation_1D hNx hk M hcons hsym hu hode) c
  have hzero : (∑ i : Fin Nx, ∑ j : Fin (k + 1),
      gllCellWeights (M.cellStep i) k j • plasmaSource γi γe ri re χ (u t i j)) c = 0 := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      plasmaSource_sourceFree_component γi γe ri re χ _ hc, mul_zero, Finset.sum_const_zero]
  rwa [hzero] at hvec

/-- `k`-th order nodal volume flux-differencing accuracy on subcells `[xL, xR] ⊆ [a, b]` for any
consistent, symmetric, `C^{k+1}` two-point numerical flux `fEC` on `admissiblePlasmaConsSet γi γe`
and `C^{k+1}` admissible plasma profile `u`. -/
theorem thm1_volume_accuracy_1D {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2)
    (χ κ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {fEC : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    (hcons : IsConsistentFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ) fEC)
    (hsym : IsSymmetricFlux (admissiblePlasmaConsSet γi γe) fEC)
    (hfEC : ContDiffOn ℝ (k + 1) (Function.uncurry fEC)
      (admissiblePlasmaConsSet γi γe ×ˢ admissiblePlasmaConsSet γi γe))
    {a b : ℝ} {U_dom : Set ℝ} (hU : IsOpen U_dom) (habU : Set.Icc a b ⊆ U_dom)
    {u : ℝ → Fin 18 → ℝ} (hu : ContDiffOn ℝ (k + 1) u U_dom)
    (hu_adm : ∀ x ∈ Set.Icc a b, u x ∈ admissiblePlasmaConsSet γi γe) :
    ∃ C ≥ 0, ∀ xL xR : ℝ, a ≤ xL → xL < xR → xR ≤ b →
      ∀ j : Fin (k + 1), ∀ c : Fin 18,
        |(2 / (xR - xL)) *
            (2 * ∑ m : Fin (k + 1),
              gllDiffMatrix k j m *
                fEC (u (gllCellNodes xL xR k j)) (u (gllCellNodes xL xR k m)) c) -
          deriv (fun ξ ↦ plasmaFluxX γi γe χ κ (u ξ) c) (gllCellNodes xL xR k j)| ≤
          C * (xR - xL) ^ k :=
  gllVolumeFlux_accuracy_on_open hk (isOpen_admissiblePlasmaConsSet hγi hγe) hcons hsym hfEC hU
    habU hu hu_adm

/-- General single-cell semi-discrete entropy balance on `[xL, xR]` for an entropy-conservative
volume flux `fEC` and nodal source `S`. -/
theorem thm1_cell_entropy_balance_1D {k : ℕ} (hk : 1 ≤ k) {xL xR : ℝ} (hx : xL < xR)
    {Ω : Set (Fin 18 → ℝ)} {f : (Fin 18 → ℝ) → Fin 18 → ℝ}
    {η F_ent : (Fin 18 → ℝ) → ℝ} {w S : (Fin 18 → ℝ) → Fin 18 → ℝ}
    {fEC : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {fHatL fHatR : Fin 18 → ℝ} {u : ℝ → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hEC : IsEntropyConservativeFlux Ω f F_ent w fEC)
    (hη : ∀ U ∈ Ω, HasFDerivAt η (dotProductCLM (w U)) U)
    (hu : ∀ j, u t j ∈ Ω)
    (hode : ∀ j, HasDerivAt (fun τ ↦ u τ j)
      (scheme1DCellRHS k (xR - xL) f fEC S fHatL fHatR (u t) j) t) :
    let ψ := fluxPotential f F_ent w
    HasDerivAt (fun τ ↦ cellDiscreteEntropy1D (xR - xL) k η (u τ))
      ((ψ (u t (Fin.last k)) - w (u t (Fin.last k)) ⬝ᵥ fHatR) -
        (ψ (u t 0) - w (u t 0) ⬝ᵥ fHatL) +
        ∑ j : Fin (k + 1), gllCellWeights (xR - xL) k j * (w (u t j) ⬝ᵥ S (u t j))) t := by
  have hΔx : xR - xL ≠ 0 := (sub_pos.mpr hx).ne'
  have hode' : ∀ j, HasDerivAt (fun τ ↦ u τ j)
      (fluxDiffRHS (gllCellWeights (xR - xL) k) (gllCellDiffMatrix (xR - xL) k) f fEC
        fHatL fHatR (u t) j + S (u t j)) t := fun j ↦ by
    simpa only [scheme1DCellRHS_eq_fluxDiffRHS hk hΔx] using hode j
  have hd := hasDerivAt_discreteEntropy_fluxDiff_withSource (by omega)
    (isFSBPOperator_gllCell hk hx) (const_mem_polySubmodule k 1) hEC hu hode'
    (fun j ↦ (hη _ (hu j)).differentiableAt)
    (fun j v ↦ by rw [(hη _ (hu j)).fderiv, dotProductCLM_apply])
  have hlast : (⟨k + 1 - 1, by omega⟩ : Fin (k + 1)) = Fin.last k :=
    Fin.ext (Nat.add_sub_cancel k 1)
  have hzero : (⟨0, by omega⟩ : Fin (k + 1)) = 0 := rfl
  rw [hlast, hzero] at hd
  simpa only [cellDiscreteEntropy1D_eq_discreteEntropy] using hd

/-- Single-cell local entropy balance rewritten in terms of the two-point consistent entropy flux
`-F^{ent}(u_k, uR) + F^{ent}(uL, u_0)` when both cell interfaces use `fEC`. -/
theorem thm1_cell_entropy_consistentFlux_1D {k : ℕ} (hk : 1 ≤ k) {xL xR : ℝ} (hx : xL < xR)
    {Ω : Set (Fin 18 → ℝ)} {f : (Fin 18 → ℝ) → Fin 18 → ℝ}
    {η F_ent : (Fin 18 → ℝ) → ℝ} {w S : (Fin 18 → ℝ) → Fin 18 → ℝ}
    {fEC : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {uL uR : Fin 18 → ℝ} {u : ℝ → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hEC : IsEntropyConservativeFlux Ω f F_ent w fEC)
    (hη : ∀ U ∈ Ω, HasFDerivAt η (dotProductCLM (w U)) U)
    (huL : uL ∈ Ω) (huR : uR ∈ Ω) (hu : ∀ j, u t j ∈ Ω)
    (hode : ∀ j, HasDerivAt (fun τ ↦ u τ j)
      (scheme1DCellRHS k (xR - xL) f fEC S
        (fEC uL (u t 0)) (fEC (u t (Fin.last k)) uR) (u t) j) t) :
    let ψ := fluxPotential f F_ent w
    HasDerivAt (fun τ ↦ cellDiscreteEntropy1D (xR - xL) k η (u τ))
      (-consistentEntropyFlux w fEC ψ (u t (Fin.last k)) uR +
        consistentEntropyFlux w fEC ψ uL (u t 0) +
        ∑ j : Fin (k + 1), gllCellWeights (xR - xL) k j * (w (u t j) ⬝ᵥ S (u t j))) t := by
  set ψ := fluxPotential f F_ent w
  have hd := thm1_cell_entropy_balance_1D hk hx hEC hη hu hode
  have hbR : ψ (u t (Fin.last k)) - w (u t (Fin.last k)) ⬝ᵥ fEC (u t (Fin.last k)) uR =
      -consistentEntropyFlux w fEC ψ (u t (Fin.last k)) uR :=
    tadmor_left_eq_neg_consistentEntropyFlux w fEC ψ
      (hEC.tadmor_eq_right_sub_left (hu (Fin.last k)) huR)
  have hbL : ψ (u t 0) - w (u t 0) ⬝ᵥ fEC uL (u t 0) =
      -consistentEntropyFlux w fEC ψ uL (u t 0) :=
    tadmor_right_eq_neg_consistentEntropyFlux w fEC ψ
      (hEC.tadmor_eq_right_sub_left huL (hu 0))
  dsimp only at hd
  rwa [hbR, hbL, sub_neg_eq_add] at hd

private lemma hasDerivAt_totalDiscreteEntropy1D_coupled
    {Nx k : ℕ} (hNx : 0 < Nx) (hk : 1 ≤ k) (M : Mesh1D Nx)
    {Ω : Set (Fin 18 → ℝ)} {f : (Fin 18 → ℝ) → Fin 18 → ℝ}
    {η F_ent : (Fin 18 → ℝ) → ℝ} {w S : (Fin 18 → ℝ) → Fin 18 → ℝ}
    {fEC fSurf : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {fBdyL fBdyR : Fin 18 → ℝ} {u : ℝ → Fin Nx → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hEC : IsEntropyConservativeFlux Ω f F_ent w fEC)
    (hη : ∀ U ∈ Ω, HasFDerivAt η (dotProductCLM (w U)) U)
    (hu : ∀ i j, u t i j ∈ Ω)
    (hode : ∀ i j, HasDerivAt (fun τ ↦ u τ i j)
      (scheme1DCoupledRHS M k f fEC fSurf S fBdyL fBdyR (u t) i j) t) :
    let ψ := fluxPotential f F_ent w
    HasDerivAt (fun τ ↦ totalDiscreteEntropy1D M k η (u τ))
      ((ψ (u t ⟨Nx - 1, by omega⟩ (Fin.last k)) -
          w (u t ⟨Nx - 1, by omega⟩ (Fin.last k)) ⬝ᵥ fBdyR) -
        (ψ (u t ⟨0, hNx⟩ 0) - w (u t ⟨0, hNx⟩ 0) ⬝ᵥ fBdyL) +
        (∑ r : Fin (Nx - 1), interfaceEntropyProd f F_ent w fSurf
          (u t ⟨r.1, by omega⟩ (Fin.last k)) (u t ⟨r.1 + 1, by omega⟩ 0)) +
        ∑ i : Fin Nx, ∑ j : Fin (k + 1),
          gllCellWeights (M.cellStep i) k j * (w (u t i j) ⬝ᵥ S (u t i j))) t := by
  let p : Fin Nx → Fin (k + 1) → ℝ := fun i ↦ gllCellWeights (M.cellStep i) k
  let D : Fin Nx → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    fun i ↦ gllCellDiffMatrix (M.cellStep i) k
  let u₀ : ℝ → Fin Nx → Fin (k + 1) → Fin 18 → ℝ := fun τ i j ↦ u τ i j - (τ - t) • S (u t i j)
  have hu₀_t : u₀ t = u t := by ext i j c; simp [u₀]
  have hode_eq : ∀ i j, HasDerivAt (fun τ ↦ u τ i j)
      (coupledFluxDiffRHS p D f fEC fSurf fBdyL fBdyR (u t) i j + S (u t i j)) t := fun i j ↦ by
    simpa only [scheme1DCoupledRHS_eq_coupledFluxDiffRHS hk] using hode i j
  have hu₀_ode : ∀ i j, HasDerivAt (fun τ ↦ u₀ τ i j)
      (coupledFluxDiffRHS p D f fEC fSurf fBdyL fBdyR (u₀ t) i j) t := fun i j ↦ by
    simpa only [u₀, hu₀_t] using hasDerivAt_pi_sub_lin (hode_eq i j)
  have hdiff : ∀ i j, DifferentiableAt ℝ η (u t i j) :=
    fun i j ↦ (hη _ (hu i j)).differentiableAt
  have hgrad : ∀ i j v, fderiv ℝ η (u t i j) v = w (u t i j) ⬝ᵥ v :=
    fun i j v ↦ by rw [(hη _ (hu i j)).fderiv, dotProductCLM_apply]
  have hcoup₀ := hasDerivAt_totalDiscreteEntropy_coupled hNx (fun _ ↦ by omega)
    (isFSBP_meshCell hk M) (fun _ ↦ const_mem_polySubmodule k 1) hEC
    (fun i j ↦ hu₀_t ▸ hu i j) hu₀_ode (fun i j ↦ hu₀_t ▸ hdiff i j)
    (fun i j v ↦ by simpa only [hu₀_t] using hgrad i j v)
  have hchain₀ : HasDerivAt (fun τ ↦ totalDiscreteEntropy p η (u₀ τ))
      (∑ i : Fin Nx, ∑ j : Fin (k + 1),
        p i j * (w (u t i j) ⬝ᵥ coupledFluxDiffRHS p D f fEC fSurf fBdyL fBdyR (u t) i j)) t := by
    simpa only [totalDiscreteEntropy_def, hu₀_t] using HasDerivAt.fun_sum fun i _ ↦
      hasDerivAt_discreteEntropy (fun j ↦ hu₀_ode i j) (fun j ↦ hu₀_t ▸ hdiff i j)
        (fun j v ↦ by simpa only [hu₀_t] using hgrad i j v)
  have hchain : HasDerivAt (fun τ ↦ totalDiscreteEntropy p η (u τ))
      (∑ i : Fin Nx, ∑ j : Fin (k + 1), p i j * (w (u t i j) ⬝ᵥ
        (coupledFluxDiffRHS p D f fEC fSurf fBdyL fBdyR (u t) i j + S (u t i j)))) t := by
    simpa only [totalDiscreteEntropy_def] using HasDerivAt.fun_sum fun i _ ↦
      hasDerivAt_discreteEntropy (fun j ↦ hode_eq i j) (hdiff i) (hgrad i)
  have hvol_eq := hchain₀.unique hcoup₀
  simp only [hu₀_t, rightBoundaryState_fin_succ, leftBoundaryState_fin_succ] at hvol_eq
  have htot_eq : (∑ i : Fin Nx, ∑ j : Fin (k + 1), p i j * (w (u t i j) ⬝ᵥ
        (coupledFluxDiffRHS p D f fEC fSurf fBdyL fBdyR (u t) i j + S (u t i j)))) =
      (fluxPotential f F_ent w (u t ⟨Nx - 1, by omega⟩ (Fin.last k)) -
          w (u t ⟨Nx - 1, by omega⟩ (Fin.last k)) ⬝ᵥ fBdyR) -
        (fluxPotential f F_ent w (u t ⟨0, hNx⟩ 0) - w (u t ⟨0, hNx⟩ 0) ⬝ᵥ fBdyL) +
        (∑ r : Fin (Nx - 1), interfaceEntropyProd f F_ent w fSurf
          (u t ⟨r.1, by omega⟩ (Fin.last k)) (u t ⟨r.1 + 1, by omega⟩ 0)) +
        ∑ i : Fin Nx, ∑ j : Fin (k + 1), p i j * (w (u t i j) ⬝ᵥ S (u t i j)) := by
    simp_rw [dotProduct_add, mul_add, Finset.sum_add_distrib]
    rw [hvol_eq]
  rw [htot_eq] at hchain
  simpa only [totalDiscreteEntropy1D_eq_totalDiscreteEntropy] using hchain

private lemma consistentEntropyFlux_congr_pot {m : ℕ} {Ω : Set (Fin m → ℝ)}
    (w : (Fin m → ℝ) → Fin m → ℝ)
    (fEC : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ)
    {ψ₁ ψ₂ : (Fin m → ℝ) → ℝ} (hψ : ∀ U ∈ Ω, ψ₁ U = ψ₂ U)
    {uL uR : Fin m → ℝ} (huL : uL ∈ Ω) (huR : uR ∈ Ω) :
    consistentEntropyFlux w fEC ψ₁ uL uR = consistentEntropyFlux w fEC ψ₂ uL uR := by
  simp only [consistentEntropyFlux_apply, hψ uL huL, hψ uR huR]

/-- Unconditional single-cell fluid-entropy conservation (`plasmaFluidEntropy`) for all
charge-to-mass ratios `ri, re` and Maxwell parameters `χ, κ`: because
`\mathcal{V}_f \cdot \mathcal{S} = 0` identically, the cell fluid entropy evolves solely by
`-F^x_{f, i+1/2} + F^x_{f, i-1/2}`. -/
theorem thm1_local_fluidEntropy_conservation_1D {γi γe : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (ri re χ κ : ℝ)
    {k : ℕ} (hk : 1 ≤ k) {xL xR : ℝ} (hx : xL < xR)
    {fEC : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {uL uR : Fin 18 → ℝ} {u : ℝ → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hEC : IsEntropyConservativeFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ)
      (plasmaFluidEntropyFluxX γi γe) (plasmaFluidEntropyVar γi γe) fEC)
    (huL : uL ∈ admissiblePlasmaConsSet γi γe) (huR : uR ∈ admissiblePlasmaConsSet γi γe)
    (hu : ∀ j, u t j ∈ admissiblePlasmaConsSet γi γe)
    (hode : ∀ j, HasDerivAt (fun τ ↦ u τ j)
      (scheme1DCellRHS k (xR - xL) (plasmaFluxX γi γe χ κ) fEC
        (plasmaSource γi γe ri re χ) (fEC uL (u t 0)) (fEC (u t (Fin.last k)) uR) (u t) j) t) :
    let ψf := plasmaFluidEntropyPotentialX γi γe
    HasDerivAt (fun τ ↦ cellDiscreteEntropy1D (xR - xL) k (plasmaFluidEntropy γi γe) (u τ))
      (-consistentEntropyFlux (plasmaFluidEntropyVar γi γe) fEC ψf (u t (Fin.last k)) uR +
        consistentEntropyFlux (plasmaFluidEntropyVar γi γe) fEC ψf uL (u t 0)) t := by
  have hd := thm1_cell_entropy_consistentFlux_1D hk hx hEC
    (fun _ hU ↦ hasFDerivAt_plasmaFluidEntropy hγi hγe hU) huL huR hu hode
  have hsrc : ∑ j : Fin (k + 1), gllCellWeights (xR - xL) k j *
      (plasmaFluidEntropyVar γi γe (u t j) ⬝ᵥ plasmaSource γi γe ri re χ (u t j)) = 0 := by
    simp [dotProduct_plasmaFluidEntropyVar_plasmaSource_eq_zero]
  have hpot : ∀ U ∈ admissiblePlasmaConsSet γi γe,
      fluxPotential (plasmaFluxX γi γe χ κ) (plasmaFluidEntropyFluxX γi γe)
        (plasmaFluidEntropyVar γi γe) U = plasmaFluidEntropyPotentialX γi γe U :=
    fun _ hU ↦ (plasmaFluidEntropyPotentialX_eq_fluxPotential hγi.1 hγe.1 χ κ hU).symm
  dsimp only at hd
  rw [hsrc, add_zero,
    consistentEntropyFlux_congr_pot _ _ hpot (hu (Fin.last k)) huR,
    consistentEntropyFlux_congr_pot _ _ hpot huL (hu 0)] at hd
  exact hd

/-- Unconditional periodic global fluid-entropy conservation (`plasmaFluidEntropy`) on
`M : Mesh1D Nx` for all `ri, re, χ, κ`. -/
theorem thm1_periodic_fluidEntropy_conservation_1D {γi γe : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (ri re χ κ : ℝ)
    {Nx k : ℕ} (hNx : 0 < Nx) (hk : 1 ≤ k) (M : Mesh1D Nx)
    {fEC : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {u : ℝ → Fin Nx → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hEC : IsEntropyConservativeFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ)
      (plasmaFluidEntropyFluxX γi γe) (plasmaFluidEntropyVar γi γe) fEC)
    (hu : ∀ i j, u t i j ∈ admissiblePlasmaConsSet γi γe)
    (hode : ∀ i j, HasDerivAt (fun τ ↦ u τ i j)
      (scheme1DPeriodicRHS M k (plasmaFluxX γi γe χ κ) fEC fEC
        (plasmaSource γi γe ri re χ) (u t) i j) t) :
    HasDerivAt
      (fun τ ↦ totalDiscreteEntropy1D M k (plasmaFluidEntropy γi γe) (u τ)) 0 t := by
  have hd := hasDerivAt_totalDiscreteEntropy1D_coupled hNx hk M hEC
    (fun _ hU ↦ hasFDerivAt_plasmaFluidEntropy hγi hγe hU) hu hode
  dsimp only at hd
  rw [periodicBoundaryFlux1D_of_pos hNx] at hd
  have hbdy : (fluxPotential (plasmaFluxX γi γe χ κ) (plasmaFluidEntropyFluxX γi γe)
          (plasmaFluidEntropyVar γi γe) (u t ⟨Nx - 1, by omega⟩ (Fin.last k)) -
        plasmaFluidEntropyVar γi γe (u t ⟨Nx - 1, by omega⟩ (Fin.last k)) ⬝ᵥ
          fEC (u t ⟨Nx - 1, by omega⟩ (Fin.last k)) (u t ⟨0, hNx⟩ 0)) -
      (fluxPotential (plasmaFluxX γi γe χ κ) (plasmaFluidEntropyFluxX γi γe)
          (plasmaFluidEntropyVar γi γe) (u t ⟨0, hNx⟩ 0) -
        plasmaFluidEntropyVar γi γe (u t ⟨0, hNx⟩ 0) ⬝ᵥ
          fEC (u t ⟨Nx - 1, by omega⟩ (Fin.last k)) (u t ⟨0, hNx⟩ 0)) = 0 := by
    rw [← interfaceEntropyProd_apply]
    exact interfaceEntropyProd_eq_zero_of_isEntropyConservative hEC (hu _ _) (hu _ _)
  have hint : ∑ r : Fin (Nx - 1), interfaceEntropyProd (plasmaFluxX γi γe χ κ)
      (plasmaFluidEntropyFluxX γi γe) (plasmaFluidEntropyVar γi γe) fEC
      (u t ⟨r.1, by omega⟩ (Fin.last k)) (u t ⟨r.1 + 1, by omega⟩ 0) = 0 :=
    Finset.sum_eq_zero fun r _ ↦
      interfaceEntropyProd_eq_zero_of_isEntropyConservative hEC (hu _ _) (hu _ _)
  have hsrc : ∑ i : Fin Nx, ∑ j : Fin (k + 1), gllCellWeights (M.cellStep i) k j *
      (plasmaFluidEntropyVar γi γe (u t i j) ⬝ᵥ plasmaSource γi γe ri re χ (u t i j)) = 0 := by
    simp [dotProduct_plasmaFluidEntropyVar_plasmaSource_eq_zero]
  simpa only [hbdy, hint, hsrc, add_zero] using hd

/-- Exact single-cell total plasma entropy balance (`plasmaEntropy`), pairing the consistent
two-point boundary entropy fluxes with the nodal electromagnetic-fluid source sum. -/
theorem thm1_local_totalEntropy_balance_1D {γi γe : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (ri re χ κ : ℝ)
    {k : ℕ} (hk : 1 ≤ k) {xL xR : ℝ} (hx : xL < xR)
    {fEC : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {uL uR : Fin 18 → ℝ} {u : ℝ → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hEC : IsEntropyConservativeFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ)
      (plasmaEntropyFluxX γi γe χ κ) (plasmaEntropyVar γi γe) fEC)
    (huL : uL ∈ admissiblePlasmaConsSet γi γe) (huR : uR ∈ admissiblePlasmaConsSet γi γe)
    (hu : ∀ j, u t j ∈ admissiblePlasmaConsSet γi γe)
    (hode : ∀ j, HasDerivAt (fun τ ↦ u τ j)
      (scheme1DCellRHS k (xR - xL) (plasmaFluxX γi γe χ κ) fEC
        (plasmaSource γi γe ri re χ) (fEC uL (u t 0)) (fEC (u t (Fin.last k)) uR) (u t) j) t) :
    let ψ := plasmaEntropyPotentialX γi γe χ κ
    HasDerivAt (fun τ ↦ cellDiscreteEntropy1D (xR - xL) k (plasmaEntropy γi γe) (u τ))
      (-consistentEntropyFlux (plasmaEntropyVar γi γe) fEC ψ (u t (Fin.last k)) uR +
        consistentEntropyFlux (plasmaEntropyVar γi γe) fEC ψ uL (u t 0) +
        ∑ j : Fin (k + 1), gllCellWeights (xR - xL) k j *
          (plasmaEntropyVar γi γe (u t j) ⬝ᵥ plasmaSource γi γe ri re χ (u t j))) t := by
  have hd := thm1_cell_entropy_consistentFlux_1D hk hx hEC
    (fun _ hU ↦ hasFDerivAt_plasmaEntropy hγi hγe hU) huL huR hu hode
  have hpot : ∀ U ∈ admissiblePlasmaConsSet γi γe,
      fluxPotential (plasmaFluxX γi γe χ κ) (plasmaEntropyFluxX γi γe χ κ)
        (plasmaEntropyVar γi γe) U = plasmaEntropyPotentialX γi γe χ κ U :=
    fun _ hU ↦ (plasmaEntropyPotentialX_eq_fluxPotential hγi.1 hγe.1 χ κ hU).symm
  dsimp only at hd
  rw [consistentEntropyFlux_congr_pot _ _ hpot (hu (Fin.last k)) huR,
    consistentEntropyFlux_congr_pot _ _ hpot huL (hu 0)] at hd
  exact hd

/-- Exact periodic multi-cell total plasma entropy balance (`plasmaEntropy`) on `M : Mesh1D Nx`:
all interior and wrap-around boundary entropy fluxes cancel, leaving the global nodal source
pairing sum. -/
theorem thm1_periodic_totalEntropy_balance_1D {γi γe : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (ri re χ κ : ℝ)
    {Nx k : ℕ} (hNx : 0 < Nx) (hk : 1 ≤ k) (M : Mesh1D Nx)
    {fEC : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {u : ℝ → Fin Nx → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hEC : IsEntropyConservativeFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ)
      (plasmaEntropyFluxX γi γe χ κ) (plasmaEntropyVar γi γe) fEC)
    (hu : ∀ i j, u t i j ∈ admissiblePlasmaConsSet γi γe)
    (hode : ∀ i j, HasDerivAt (fun τ ↦ u τ i j)
      (scheme1DPeriodicRHS M k (plasmaFluxX γi γe χ κ) fEC fEC
        (plasmaSource γi γe ri re χ) (u t) i j) t) :
    HasDerivAt (fun τ ↦ totalDiscreteEntropy1D M k (plasmaEntropy γi γe) (u τ))
      (∑ i : Fin Nx, ∑ j : Fin (k + 1), gllCellWeights (M.cellStep i) k j *
        (plasmaEntropyVar γi γe (u t i j) ⬝ᵥ plasmaSource γi γe ri re χ (u t i j))) t := by
  have hd := hasDerivAt_totalDiscreteEntropy1D_coupled hNx hk M hEC
    (fun _ hU ↦ hasFDerivAt_plasmaEntropy hγi hγe hU) hu hode
  dsimp only at hd
  rw [periodicBoundaryFlux1D_of_pos hNx] at hd
  have hbdy : (fluxPotential (plasmaFluxX γi γe χ κ) (plasmaEntropyFluxX γi γe χ κ)
          (plasmaEntropyVar γi γe) (u t ⟨Nx - 1, by omega⟩ (Fin.last k)) -
        plasmaEntropyVar γi γe (u t ⟨Nx - 1, by omega⟩ (Fin.last k)) ⬝ᵥ
          fEC (u t ⟨Nx - 1, by omega⟩ (Fin.last k)) (u t ⟨0, hNx⟩ 0)) -
      (fluxPotential (plasmaFluxX γi γe χ κ) (plasmaEntropyFluxX γi γe χ κ)
          (plasmaEntropyVar γi γe) (u t ⟨0, hNx⟩ 0) -
        plasmaEntropyVar γi γe (u t ⟨0, hNx⟩ 0) ⬝ᵥ
          fEC (u t ⟨Nx - 1, by omega⟩ (Fin.last k)) (u t ⟨0, hNx⟩ 0)) = 0 := by
    rw [← interfaceEntropyProd_apply]
    exact interfaceEntropyProd_eq_zero_of_isEntropyConservative hEC (hu _ _) (hu _ _)
  have hint : ∑ r : Fin (Nx - 1), interfaceEntropyProd (plasmaFluxX γi γe χ κ)
      (plasmaEntropyFluxX γi γe χ κ) (plasmaEntropyVar γi γe) fEC
      (u t ⟨r.1, by omega⟩ (Fin.last k)) (u t ⟨r.1 + 1, by omega⟩ 0) = 0 :=
    Finset.sum_eq_zero fun r _ ↦
      interfaceEntropyProd_eq_zero_of_isEntropyConservative hEC (hu _ _) (hu _ _)
  simpa only [hbdy, hint, zero_add] using hd

/-- Exact periodic conservation (`HasDerivAt ... 0`) of total discrete plasma entropy
(`plasmaEntropy`) when the species are neutral (`ri = 0 ∧ re = 0`) or whenever the nodal
entropy-source pairing vanishes. -/
theorem thm1_periodic_totalEntropy_conservation_1D {γi γe ri re : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (χ κ : ℝ)
    {Nx k : ℕ} (hNx : 0 < Nx) (hk : 1 ≤ k) (M : Mesh1D Nx)
    {fEC : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {u : ℝ → Fin Nx → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hEC : IsEntropyConservativeFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ)
      (plasmaEntropyFluxX γi γe χ κ) (plasmaEntropyVar γi γe) fEC)
    (hu : ∀ i j, u t i j ∈ admissiblePlasmaConsSet γi γe)
    (hsrc : (ri = 0 ∧ re = 0) ∨ ∀ i j,
      plasmaEntropyVar γi γe (u t i j) ⬝ᵥ plasmaSource γi γe ri re χ (u t i j) = 0)
    (hode : ∀ i j, HasDerivAt (fun τ ↦ u τ i j)
      (scheme1DPeriodicRHS M k (plasmaFluxX γi γe χ κ) fEC fEC
        (plasmaSource γi γe ri re χ) (u t) i j) t) :
    HasDerivAt (fun τ ↦ totalDiscreteEntropy1D M k (plasmaEntropy γi γe) (u τ)) 0 t := by
  have hd := thm1_periodic_totalEntropy_balance_1D hγi hγe ri re χ κ hNx hk M hEC hu hode
  have hzero : ∑ i : Fin Nx, ∑ j : Fin (k + 1), gllCellWeights (M.cellStep i) k j *
      (plasmaEntropyVar γi γe (u t i j) ⬝ᵥ plasmaSource γi γe ri re χ (u t i j)) = 0 := by
    rcases hsrc with ⟨rfl, rfl⟩ | hdot
    · simp [plasmaSource_zero_of_neutral]
    · simp [hdot]
  rwa [hzero] at hd

end Theorem1

/-! ### 3. Specialization to `plasmaECFluxX` -/
section Theorem2

/-- Global conservation and `k`-th order nodal volume accuracy of the 1D DG scheme instantiated
with the explicit two-fluid relativistic plasma EC flux `plasmaECFluxX γi γe χ κ`. -/
theorem thm2_plasmaEC_conservation_accuracy_1D {γi γe : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2)
    (χ κ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (∀ (ri re : ℝ) {Nx : ℕ} (_hNx : 0 < Nx) (M : Mesh1D Nx) (fBdyL fBdyR : Fin 18 → ℝ)
        (u : ℝ → Fin Nx → Fin (k + 1) → Fin 18 → ℝ) (t : ℝ),
      (∀ i j, u t i j ∈ admissiblePlasmaConsSet γi γe) →
      (∀ i j, HasDerivAt (fun τ ↦ u τ i j)
        (scheme1DCoupledRHS M k (plasmaFluxX γi γe χ κ)
          (plasmaECFluxX γi γe χ κ) (plasmaECFluxX γi γe χ κ)
          (plasmaSource γi γe ri re χ) fBdyL fBdyR (u t) i j) t) →
      HasDerivAt (fun τ ↦ totalDiscreteIntegral1D M k (u τ))
        (fBdyL - fBdyR + ∑ i : Fin Nx, ∑ j : Fin (k + 1),
          gllCellWeights (M.cellStep i) k j •
            plasmaSource γi γe ri re χ (u t i j)) t) ∧
    (∀ {a b : ℝ} {U_dom : Set ℝ}, IsOpen U_dom → Set.Icc a b ⊆ U_dom →
      ∀ {u : ℝ → Fin 18 → ℝ}, ContDiffOn ℝ (k + 1) u U_dom →
        (∀ x ∈ Set.Icc a b, u x ∈ admissiblePlasmaConsSet γi γe) →
        ∃ C ≥ 0, ∀ xL xR : ℝ, a ≤ xL → xL < xR → xR ≤ b →
          ∀ j : Fin (k + 1), ∀ c : Fin 18,
            |(2 / (xR - xL)) * (2 * ∑ m : Fin (k + 1),
                gllDiffMatrix k j m * plasmaECFluxX γi γe χ κ
                  (u (gllCellNodes xL xR k j)) (u (gllCellNodes xL xR k m)) c) -
              deriv (fun ξ ↦ plasmaFluxX γi γe χ κ (u ξ) c)
                (gllCellNodes xL xR k j)| ≤ C * (xR - xL) ^ k) :=
  ⟨fun _ _ {_} hNx M _ _ _ _ hu hode ↦ thm1_global_conservation_1D hNx hk M
      (isConsistentFlux_plasmaECFluxX hγi hγe χ κ) (isSymmetricFlux_plasmaECFluxX γi γe χ κ)
      hu hode,
    fun hU habU _ hu hu_adm ↦ thm1_volume_accuracy_1D hγi hγe χ κ hk
      (isConsistentFlux_plasmaECFluxX hγi hγe χ κ) (isSymmetricFlux_plasmaECFluxX γi γe χ κ)
      ((contDiffOn_plasmaECFluxX hγi hγe χ κ).of_le (by simp)) hU habU hu hu_adm⟩

/-- Unconditional periodic discrete fluid-entropy conservation (`plasmaFluidEntropy`) for the 1D
scheme with `plasmaECFluxX γi γe χ κ` across all `ri, re, χ, κ`. -/
theorem thm2_plasmaEC_fluidEntropy_conservation_1D {γi γe : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (ri re χ κ : ℝ)
    {Nx k : ℕ} (hNx : 0 < Nx) (hk : 1 ≤ k) (M : Mesh1D Nx)
    {u : ℝ → Fin Nx → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hu : ∀ i j, u t i j ∈ admissiblePlasmaConsSet γi γe)
    (hode : ∀ i j, HasDerivAt (fun τ ↦ u τ i j)
      (scheme1DPeriodicRHS M k (plasmaFluxX γi γe χ κ)
        (plasmaECFluxX γi γe χ κ) (plasmaECFluxX γi γe χ κ)
        (plasmaSource γi γe ri re χ) (u t) i j) t) :
    HasDerivAt
      (fun τ ↦ totalDiscreteEntropy1D M k (plasmaFluidEntropy γi γe) (u τ)) 0 t :=
  thm1_periodic_fluidEntropy_conservation_1D hγi hγe ri re χ κ hNx hk M
    (isEntropyConservativeFlux_plasmaECFluxX_fluidOnly hγi hγe χ κ) hu hode

/-- Periodic discrete total-entropy balance (`plasmaEntropy`) for the 1D scheme with
`plasmaECFluxX γi γe χ κ`. -/
theorem thm2_plasmaEC_totalEntropy_balance_1D {γi γe : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (ri re χ κ : ℝ)
    {Nx k : ℕ} (hNx : 0 < Nx) (hk : 1 ≤ k) (M : Mesh1D Nx)
    {u : ℝ → Fin Nx → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hu : ∀ i j, u t i j ∈ admissiblePlasmaConsSet γi γe)
    (hode : ∀ i j, HasDerivAt (fun τ ↦ u τ i j)
      (scheme1DPeriodicRHS M k (plasmaFluxX γi γe χ κ)
        (plasmaECFluxX γi γe χ κ) (plasmaECFluxX γi γe χ κ)
        (plasmaSource γi γe ri re χ) (u t) i j) t) :
    HasDerivAt (fun τ ↦ totalDiscreteEntropy1D M k (plasmaEntropy γi γe) (u τ))
      (∑ i : Fin Nx, ∑ j : Fin (k + 1), gllCellWeights (M.cellStep i) k j *
        (plasmaEntropyVar γi γe (u t i j) ⬝ᵥ plasmaSource γi γe ri re χ (u t i j))) t :=
  thm1_periodic_totalEntropy_balance_1D hγi hγe ri re χ κ hNx hk M
    (isEntropyConservativeFlux_plasmaECFluxX hγi hγe χ κ) hu hode

end Theorem2

/-! ### 4. One-Dimensional Entropy-Stable Schemes and LLF / Matrix-Dissipation Fluxes -/
section Theorems3And4

private lemma deriv_totalDiscreteEntropy1D_periodic_es_le
    {Nx k : ℕ} (hNx : 0 < Nx) (hk : 1 ≤ k) (M : Mesh1D Nx)
    {Ω : Set (Fin 18 → ℝ)} {f : (Fin 18 → ℝ) → Fin 18 → ℝ}
    {η F_ent : (Fin 18 → ℝ) → ℝ} {w S : (Fin 18 → ℝ) → Fin 18 → ℝ}
    {fEC fSurf : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {u : ℝ → Fin Nx → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hEC : IsEntropyConservativeFlux Ω f F_ent w fEC)
    (hSurfES : IsEntropyStableFlux Ω f F_ent w fSurf)
    (hη : ∀ U ∈ Ω, HasFDerivAt η (dotProductCLM (w U)) U)
    (hu : ∀ i j, u t i j ∈ Ω)
    (hode : ∀ i j, HasDerivAt (fun τ ↦ u τ i j)
      (scheme1DPeriodicRHS M k f fEC fSurf S (u t) i j) t) :
    deriv (fun τ ↦ totalDiscreteEntropy1D M k η (u τ)) t ≤
      ∑ i : Fin Nx, ∑ j : Fin (k + 1),
        gllCellWeights (M.cellStep i) k j * (w (u t i j) ⬝ᵥ S (u t i j)) := by
  rw [(hasDerivAt_totalDiscreteEntropy1D_coupled hNx hk M hEC hη hu hode).deriv,
    periodicBoundaryFlux1D_of_pos hNx]
  have hbdy : (fluxPotential f F_ent w (u t ⟨Nx - 1, by omega⟩ (Fin.last k)) -
        w (u t ⟨Nx - 1, by omega⟩ (Fin.last k)) ⬝ᵥ
          fSurf (u t ⟨Nx - 1, by omega⟩ (Fin.last k)) (u t ⟨0, hNx⟩ 0)) -
      (fluxPotential f F_ent w (u t ⟨0, hNx⟩ 0) -
        w (u t ⟨0, hNx⟩ 0) ⬝ᵥ
          fSurf (u t ⟨Nx - 1, by omega⟩ (Fin.last k)) (u t ⟨0, hNx⟩ 0)) ≤ 0 := by
    rw [← interfaceEntropyProd_apply]
    exact interfaceEntropyProd_nonpos_of_isEntropyStable hSurfES (hu _ _) (hu _ _)
  have hint : ∑ r : Fin (Nx - 1), interfaceEntropyProd f F_ent w fSurf
      (u t ⟨r.1, by omega⟩ (Fin.last k)) (u t ⟨r.1 + 1, by omega⟩ 0) ≤ 0 :=
    Finset.sum_nonpos fun r _ ↦
      interfaceEntropyProd_nonpos_of_isEntropyStable hSurfES (hu _ _) (hu _ _)
  linarith

/-- Periodic fluid-entropy stability (`deriv ≤ 0`) of the 1D DG scheme for any
entropy-conservative interior flux `fEC` and entropy-stable interface flux `fSurf` across all
`ri, re, χ, κ`. -/
theorem thm3_periodic_fluidEntropy_stable_1D {γi γe : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (ri re χ κ : ℝ)
    {Nx k : ℕ} (hNx : 0 < Nx) (hk : 1 ≤ k) (M : Mesh1D Nx)
    {fEC fSurf : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {u : ℝ → Fin Nx → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hEC : IsEntropyConservativeFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ)
      (plasmaFluidEntropyFluxX γi γe) (plasmaFluidEntropyVar γi γe) fEC)
    (hSurfES : IsEntropyStableFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ)
      (plasmaFluidEntropyFluxX γi γe) (plasmaFluidEntropyVar γi γe) fSurf)
    (hu : ∀ i j, u t i j ∈ admissiblePlasmaConsSet γi γe)
    (hode : ∀ i j, HasDerivAt (fun τ ↦ u τ i j)
      (scheme1DPeriodicRHS M k (plasmaFluxX γi γe χ κ) fEC fSurf
        (plasmaSource γi γe ri re χ) (u t) i j) t) :
    deriv (fun τ ↦ totalDiscreteEntropy1D M k (plasmaFluidEntropy γi γe) (u τ)) t ≤ 0 := by
  have hle := deriv_totalDiscreteEntropy1D_periodic_es_le hNx hk M hEC hSurfES
    (fun _ hU ↦ hasFDerivAt_plasmaFluidEntropy hγi hγe hU) hu hode
  simpa only [dotProduct_plasmaFluidEntropyVar_plasmaSource_eq_zero, mul_zero,
    Finset.sum_const_zero] using hle

/-- Compact-support / homogeneous-far-field fluid-entropy stability (`deriv ≤ 0`) of the 1D DG
scheme when both outer domain endpoints share a common ambient boundary state `uBdy` with physical
boundary fluxes `plasmaFluxX γi γe χ κ uBdy`. -/
theorem thm3_compactSupport_fluidEntropy_stable_1D {γi γe : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (ri re χ κ : ℝ)
    {Nx k : ℕ} (hNx : 0 < Nx) (hk : 1 ≤ k) (M : Mesh1D Nx)
    {fEC fSurf : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {uBdy : Fin 18 → ℝ} {u : ℝ → Fin Nx → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hEC : IsEntropyConservativeFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ)
      (plasmaFluidEntropyFluxX γi γe) (plasmaFluidEntropyVar γi γe) fEC)
    (hSurfES : IsEntropyStableFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ)
      (plasmaFluidEntropyFluxX γi γe) (plasmaFluidEntropyVar γi γe) fSurf)
    (hu : ∀ i j, u t i j ∈ admissiblePlasmaConsSet γi γe)
    (huL : u t ⟨0, hNx⟩ 0 = uBdy)
    (huR : u t ⟨Nx - 1, by omega⟩ (Fin.last k) = uBdy)
    (hode : ∀ i j, HasDerivAt (fun τ ↦ u τ i j)
      (scheme1DCoupledRHS M k (plasmaFluxX γi γe χ κ) fEC fSurf
        (plasmaSource γi γe ri re χ)
        (plasmaFluxX γi γe χ κ uBdy) (plasmaFluxX γi γe χ κ uBdy) (u t) i j) t) :
    deriv (fun τ ↦ totalDiscreteEntropy1D M k (plasmaFluidEntropy γi γe) (u τ)) t ≤ 0 := by
  rw [(hasDerivAt_totalDiscreteEntropy1D_coupled hNx hk M hEC
    (fun _ hU ↦ hasFDerivAt_plasmaFluidEntropy hγi hγe hU) hu hode).deriv, huL, huR, sub_self,
    zero_add]
  have hint : ∑ r : Fin (Nx - 1), interfaceEntropyProd (plasmaFluxX γi γe χ κ)
      (plasmaFluidEntropyFluxX γi γe) (plasmaFluidEntropyVar γi γe) fSurf
      (u t ⟨r.1, by omega⟩ (Fin.last k)) (u t ⟨r.1 + 1, by omega⟩ 0) ≤ 0 :=
    Finset.sum_nonpos fun r _ ↦
      interfaceEntropyProd_nonpos_of_isEntropyStable hSurfES (hu _ _) (hu _ _)
  have hsrc : ∑ i : Fin Nx, ∑ j : Fin (k + 1), gllCellWeights (M.cellStep i) k j *
      (plasmaFluidEntropyVar γi γe (u t i j) ⬝ᵥ plasmaSource γi γe ri re χ (u t i j)) = 0 := by
    simp [dotProduct_plasmaFluidEntropyVar_plasmaSource_eq_zero]
  linarith

/-- Periodic total-entropy dissipation bound for the 1D DG scheme with entropy-conservative
interior flux `fEC` and entropy-stable interface flux `fSurf`. -/
theorem thm3_periodic_totalEntropy_balance_1D {γi γe : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (ri re χ κ : ℝ)
    {Nx k : ℕ} (hNx : 0 < Nx) (hk : 1 ≤ k) (M : Mesh1D Nx)
    {fEC fSurf : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {u : ℝ → Fin Nx → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hEC : IsEntropyConservativeFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ)
      (plasmaEntropyFluxX γi γe χ κ) (plasmaEntropyVar γi γe) fEC)
    (hSurfES : IsEntropyStableFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ)
      (plasmaEntropyFluxX γi γe χ κ) (plasmaEntropyVar γi γe) fSurf)
    (hu : ∀ i j, u t i j ∈ admissiblePlasmaConsSet γi γe)
    (hode : ∀ i j, HasDerivAt (fun τ ↦ u τ i j)
      (scheme1DPeriodicRHS M k (plasmaFluxX γi γe χ κ) fEC fSurf
        (plasmaSource γi γe ri re χ) (u t) i j) t) :
    deriv (fun τ ↦ totalDiscreteEntropy1D M k (plasmaEntropy γi γe) (u τ)) t ≤
      ∑ i : Fin Nx, ∑ j : Fin (k + 1), gllCellWeights (M.cellStep i) k j *
        (plasmaEntropyVar γi γe (u t i j) ⬝ᵥ plasmaSource γi γe ri re χ (u t i j)) :=
  deriv_totalDiscreteEntropy1D_periodic_es_le hNx hk M hEC hSurfES
    (fun _ hU ↦ hasFDerivAt_plasmaEntropy hγi hγe hU) hu hode

/-- Periodic total-entropy stability (`deriv ≤ 0`) of the 1D DG scheme when `ri = 0` and
`re = 0`. -/
theorem thm3_periodic_totalEntropy_stable_neutral_1D {γi γe ri re : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (hri : ri = 0) (hre : re = 0) (χ κ : ℝ)
    {Nx k : ℕ} (hNx : 0 < Nx) (hk : 1 ≤ k) (M : Mesh1D Nx)
    {fEC fSurf : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {u : ℝ → Fin Nx → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hEC : IsEntropyConservativeFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ)
      (plasmaEntropyFluxX γi γe χ κ) (plasmaEntropyVar γi γe) fEC)
    (hSurfES : IsEntropyStableFlux (admissiblePlasmaConsSet γi γe) (plasmaFluxX γi γe χ κ)
      (plasmaEntropyFluxX γi γe χ κ) (plasmaEntropyVar γi γe) fSurf)
    (hu : ∀ i j, u t i j ∈ admissiblePlasmaConsSet γi γe)
    (hode : ∀ i j, HasDerivAt (fun τ ↦ u τ i j)
      (scheme1DPeriodicRHS M k (plasmaFluxX γi γe χ κ) fEC fSurf
        (plasmaSource γi γe ri re χ) (u t) i j) t) :
    deriv (fun τ ↦ totalDiscreteEntropy1D M k (plasmaEntropy γi γe) (u τ)) t ≤ 0 := by
  subst hri; subst hre
  simpa only [plasmaSource_zero_of_neutral, dotProduct_zero, mul_zero,
    Finset.sum_const_zero] using
    thm3_periodic_totalEntropy_balance_1D hγi hγe 0 0 χ κ hNx hk M hEC hSurfES hu hode

/-- Periodic fluid-entropy stability (`deriv ≤ 0`) of the 1D DG scheme with interior flux
`plasmaECFluxX γi γe χ κ` and Local Lax–Friedrichs interface flux `plasmaLLFECFluxX γi γe χ κ α`
for any nonnegative wave-speed functional `α ≥ 0`. -/
theorem thm4_plasmaLLF_fluidEntropy_stable_1D {γi γe : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (ri re χ κ : ℝ)
    {Nx k : ℕ} (hNx : 0 < Nx) (hk : 1 ≤ k) (M : Mesh1D Nx)
    {α : (Fin 18 → ℝ) → (Fin 18 → ℝ) → ℝ}
    (hα : ∀ UL ∈ admissiblePlasmaConsSet γi γe, ∀ UR ∈ admissiblePlasmaConsSet γi γe,
      0 ≤ α UL UR)
    {u : ℝ → Fin Nx → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hu : ∀ i j, u t i j ∈ admissiblePlasmaConsSet γi γe)
    (hode : ∀ i j, HasDerivAt (fun τ ↦ u τ i j)
      (scheme1DPeriodicRHS M k (plasmaFluxX γi γe χ κ) (plasmaECFluxX γi γe χ κ)
        (plasmaLLFECFluxX γi γe χ κ α) (plasmaSource γi γe ri re χ) (u t) i j) t) :
    deriv (fun τ ↦ totalDiscreteEntropy1D M k (plasmaFluidEntropy γi γe) (u τ)) t ≤ 0 :=
  thm3_periodic_fluidEntropy_stable_1D hγi hγe ri re χ κ hNx hk M
    (isEntropyConservativeFlux_plasmaECFluxX_fluidOnly hγi hγe χ κ)
    (isEntropyStableFlux_plasmaLLFECFluxX_fluidOnly hγi hγe χ κ hα) hu hode

/-- Periodic total-entropy dissipation bound for the 1D DG scheme with interior flux
`plasmaECFluxX γi γe χ κ` and Local Lax–Friedrichs interface flux `plasmaLLFECFluxX γi γe χ κ α`
(`α ≥ 0`). -/
theorem thm4_plasmaLLF_totalEntropy_balance_1D {γi γe : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (ri re χ κ : ℝ)
    {Nx k : ℕ} (hNx : 0 < Nx) (hk : 1 ≤ k) (M : Mesh1D Nx)
    {α : (Fin 18 → ℝ) → (Fin 18 → ℝ) → ℝ}
    (hα : ∀ UL ∈ admissiblePlasmaConsSet γi γe, ∀ UR ∈ admissiblePlasmaConsSet γi γe,
      0 ≤ α UL UR)
    {u : ℝ → Fin Nx → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hu : ∀ i j, u t i j ∈ admissiblePlasmaConsSet γi γe)
    (hode : ∀ i j, HasDerivAt (fun τ ↦ u τ i j)
      (scheme1DPeriodicRHS M k (plasmaFluxX γi γe χ κ) (plasmaECFluxX γi γe χ κ)
        (plasmaLLFECFluxX γi γe χ κ α) (plasmaSource γi γe ri re χ) (u t) i j) t) :
    deriv (fun τ ↦ totalDiscreteEntropy1D M k (plasmaEntropy γi γe) (u τ)) t ≤
      ∑ i : Fin Nx, ∑ j : Fin (k + 1), gllCellWeights (M.cellStep i) k j *
        (plasmaEntropyVar γi γe (u t i j) ⬝ᵥ plasmaSource γi γe ri re χ (u t i j)) :=
  thm3_periodic_totalEntropy_balance_1D hγi hγe ri re χ κ hNx hk M
    (isEntropyConservativeFlux_plasmaECFluxX hγi hγe χ κ)
    (isEntropyStableFlux_plasmaLLFECFluxX hγi hγe χ κ hα) hu hode

/-- Periodic total-entropy stability (`deriv ≤ 0`) for `plasmaECFluxX` and `plasmaLLFECFluxX`
(`α ≥ 0`) when `ri = 0` and `re = 0`. -/
theorem thm4_plasmaLLF_totalEntropy_stable_1D {γi γe ri re : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (hri : ri = 0) (hre : re = 0) (χ κ : ℝ)
    {Nx k : ℕ} (hNx : 0 < Nx) (hk : 1 ≤ k) (M : Mesh1D Nx)
    {α : (Fin 18 → ℝ) → (Fin 18 → ℝ) → ℝ}
    (hα : ∀ UL ∈ admissiblePlasmaConsSet γi γe, ∀ UR ∈ admissiblePlasmaConsSet γi γe,
      0 ≤ α UL UR)
    {u : ℝ → Fin Nx → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hu : ∀ i j, u t i j ∈ admissiblePlasmaConsSet γi γe)
    (hode : ∀ i j, HasDerivAt (fun τ ↦ u τ i j)
      (scheme1DPeriodicRHS M k (plasmaFluxX γi γe χ κ) (plasmaECFluxX γi γe χ κ)
        (plasmaLLFECFluxX γi γe χ κ α) (plasmaSource γi γe ri re χ) (u t) i j) t) :
    deriv (fun τ ↦ totalDiscreteEntropy1D M k (plasmaEntropy γi γe) (u τ)) t ≤ 0 :=
  thm3_periodic_totalEntropy_stable_neutral_1D hγi hγe hri hre χ κ hNx hk M
    (isEntropyConservativeFlux_plasmaECFluxX hγi hγe χ κ)
    (isEntropyStableFlux_plasmaLLFECFluxX hγi hγe χ κ hα) hu hode

/-- Explicit entropy stability of the 1D LLF-DG scheme using the physical maximum characteristic
wave-speed functional `interfaceWaveSpeedX γi γe χ κ`: unconditional fluid-entropy decay (`≤ 0`)
and exact source-bounded total-entropy decay. -/
theorem thm4_interfaceWaveSpeedX_entropy_stable_1D {γi γe : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (ri re χ κ : ℝ)
    {Nx k : ℕ} (hNx : 0 < Nx) (hk : 1 ≤ k) (M : Mesh1D Nx)
    {u : ℝ → Fin Nx → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hu : ∀ i j, u t i j ∈ admissiblePlasmaConsSet γi γe)
    (hode : ∀ i j, HasDerivAt (fun τ ↦ u τ i j)
      (scheme1DPeriodicRHS M k (plasmaFluxX γi γe χ κ) (plasmaECFluxX γi γe χ κ)
        (plasmaLLFECFluxX γi γe χ κ (interfaceWaveSpeedX γi γe χ κ))
        (plasmaSource γi γe ri re χ) (u t) i j) t) :
    deriv (fun τ ↦ totalDiscreteEntropy1D M k (plasmaFluidEntropy γi γe) (u τ)) t ≤ 0 ∧
      deriv (fun τ ↦ totalDiscreteEntropy1D M k (plasmaEntropy γi γe) (u τ)) t ≤
        ∑ i : Fin Nx, ∑ j : Fin (k + 1), gllCellWeights (M.cellStep i) k j *
          (plasmaEntropyVar γi γe (u t i j) ⬝ᵥ plasmaSource γi γe ri re χ (u t i j)) :=
  ⟨thm4_plasmaLLF_fluidEntropy_stable_1D hγi hγe ri re χ κ hNx hk M
      (fun UL _ UR _ ↦ interfaceWaveSpeedX_nonneg γi γe χ κ UL UR) hu hode,
    thm4_plasmaLLF_totalEntropy_balance_1D hγi hγe ri re χ κ hNx hk M
      (fun UL _ UR _ ↦ interfaceWaveSpeedX_nonneg γi γe χ κ UL UR) hu hode⟩

/-- Periodic total-entropy dissipation bound for the 1D DG scheme with matrix-dissipation
interface flux `plasmaMatrixESFluxX γi γe χ κ Λ` (`Λ` positive semidefinite). -/
theorem thm4_plasmaMatrixES_totalEntropy_balance_1D {γi γe : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (ri re χ κ : ℝ)
    {Nx k : ℕ} (hNx : 0 < Nx) (hk : 1 ≤ k) (M : Mesh1D Nx)
    {Λ : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Matrix (Fin 18) (Fin 18) ℝ}
    (hΛ : ∀ UL ∈ admissiblePlasmaConsSet γi γe, ∀ UR ∈ admissiblePlasmaConsSet γi γe,
      (Λ UL UR).PosSemidef)
    {u : ℝ → Fin Nx → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hu : ∀ i j, u t i j ∈ admissiblePlasmaConsSet γi γe)
    (hode : ∀ i j, HasDerivAt (fun τ ↦ u τ i j)
      (scheme1DPeriodicRHS M k (plasmaFluxX γi γe χ κ) (plasmaECFluxX γi γe χ κ)
        (plasmaMatrixESFluxX γi γe χ κ Λ) (plasmaSource γi γe ri re χ) (u t) i j) t) :
    deriv (fun τ ↦ totalDiscreteEntropy1D M k (plasmaEntropy γi γe) (u τ)) t ≤
      ∑ i : Fin Nx, ∑ j : Fin (k + 1), gllCellWeights (M.cellStep i) k j *
        (plasmaEntropyVar γi γe (u t i j) ⬝ᵥ plasmaSource γi γe ri re χ (u t i j)) :=
  thm3_periodic_totalEntropy_balance_1D hγi hγe ri re χ κ hNx hk M
    (isEntropyConservativeFlux_plasmaECFluxX hγi hγe χ κ)
    (isEntropyStableFlux_plasmaMatrixESFluxX hγi hγe χ κ hΛ) hu hode

/-- Periodic total-entropy stability (`deriv ≤ 0`) for `plasmaMatrixESFluxX γi γe χ κ Λ`
(`Λ` positive semidefinite) when `ri = 0` and `re = 0`. -/
theorem thm4_plasmaMatrixES_totalEntropy_stable_1D {γi γe ri re : ℝ}
    (hγi : γi ∈ Set.Ioc 1 2) (hγe : γe ∈ Set.Ioc 1 2) (hri : ri = 0) (hre : re = 0) (χ κ : ℝ)
    {Nx k : ℕ} (hNx : 0 < Nx) (hk : 1 ≤ k) (M : Mesh1D Nx)
    {Λ : (Fin 18 → ℝ) → (Fin 18 → ℝ) → Matrix (Fin 18) (Fin 18) ℝ}
    (hΛ : ∀ UL ∈ admissiblePlasmaConsSet γi γe, ∀ UR ∈ admissiblePlasmaConsSet γi γe,
      (Λ UL UR).PosSemidef)
    {u : ℝ → Fin Nx → Fin (k + 1) → Fin 18 → ℝ} {t : ℝ}
    (hu : ∀ i j, u t i j ∈ admissiblePlasmaConsSet γi γe)
    (hode : ∀ i j, HasDerivAt (fun τ ↦ u τ i j)
      (scheme1DPeriodicRHS M k (plasmaFluxX γi γe χ κ) (plasmaECFluxX γi γe χ κ)
        (plasmaMatrixESFluxX γi γe χ κ Λ) (plasmaSource γi γe ri re χ) (u t) i j) t) :
    deriv (fun τ ↦ totalDiscreteEntropy1D M k (plasmaEntropy γi γe) (u τ)) t ≤ 0 :=
  thm3_periodic_totalEntropy_stable_neutral_1D hγi hγe hri hre χ κ hNx hk M
    (isEntropyConservativeFlux_plasmaECFluxX hγi hγe χ κ)
    (isEntropyStableFlux_plasmaMatrixESFluxX hγi hγe χ κ hΛ) hu hode

end Theorems3And4

/-! ### 5. Conservative-to-Primitive Velocity Root Bracketing and Non-Vacuity Witnesses -/
section RootBracketingAndWitnesses

/-- Lower velocity-norm bracket
`v_{lb} = (γ * E - √(γ^2 * E^2 - 4 * (γ - 1) * M^2)) / (2 * M * (γ - 1))`
for conservative-to-primitive root finding. -/
noncomputable def cons2PrimLowerBound (γ M E : ℝ) : ℝ :=
  (γ * E - Real.sqrt (γ ^ 2 * E ^ 2 - 4 * (γ - 1) * M ^ 2)) / (2 * M * (γ - 1))

theorem cons2PrimLowerBound_def :
    cons2PrimLowerBound = fun γ M E ↦
      (γ * E - Real.sqrt (γ ^ 2 * E ^ 2 - 4 * (γ - 1) * M ^ 2)) / (2 * M * (γ - 1)) := by rfl

@[simp, grind =] theorem cons2PrimLowerBound_apply (γ M E : ℝ) :
    cons2PrimLowerBound γ M E =
      (γ * E - Real.sqrt (γ ^ 2 * E ^ 2 - 4 * (γ - 1) * M ^ 2)) / (2 * M * (γ - 1)) := by rfl

/-- Upper subluminal velocity-norm bracket `v_{ub} = min(1, M / E + δ)`. -/
noncomputable def cons2PrimUpperBound (δ M E : ℝ) : ℝ :=
  min 1 (M / E + δ)

theorem cons2PrimUpperBound_def :
    cons2PrimUpperBound = fun δ M E ↦ min 1 (M / E + δ) := by rfl

@[simp, grind =] theorem cons2PrimUpperBound_apply (δ M E : ℝ) :
    cons2PrimUpperBound δ M E = min 1 (M / E + δ) := by rfl

/-- Newton root-solver initial velocity guess `v_0 = (1 / 2) * (v_{lb} + v_{ub}) + z` with
thresholded shift `z = (1 / 2) * (1 - D / E) * (v_{lb} - v_{ub})` when `10^{-9} < v_{lb}` and
`0` otherwise. -/
noncomputable def cons2PrimInitialGuess (γ δ D M E : ℝ) : ℝ :=
  let vLb := cons2PrimLowerBound γ M E
  let vUb := cons2PrimUpperBound δ M E
  let z := if (10 : ℝ) ^ (-9 : ℤ) < vLb then (1 / 2 : ℝ) * (1 - D / E) * (vLb - vUb) else 0
  (1 / 2 : ℝ) * (vLb + vUb) + z

theorem cons2PrimInitialGuess_def :
    cons2PrimInitialGuess = fun γ δ D M E ↦
      let vLb := cons2PrimLowerBound γ M E
      let vUb := cons2PrimUpperBound δ M E
      let z := if (10 : ℝ) ^ (-9 : ℤ) < vLb then (1 / 2 : ℝ) * (1 - D / E) * (vLb - vUb) else 0
      (1 / 2 : ℝ) * (vLb + vUb) + z := by rfl

@[simp, grind =] theorem cons2PrimInitialGuess_apply (γ δ D M E : ℝ) :
    cons2PrimInitialGuess γ δ D M E =
      (1 / 2 : ℝ) * (cons2PrimLowerBound γ M E + cons2PrimUpperBound δ M E) +
        if (10 : ℝ) ^ (-9 : ℤ) < cons2PrimLowerBound γ M E then
          (1 / 2 : ℝ) * (1 - D / E) * (cons2PrimLowerBound γ M E - cons2PrimUpperBound δ M E)
        else 0 := by rfl

/-- Strict root-bracketing and initial-guess interiority for conservative-to-primitive velocity
recovery: for `γ ∈ (1, 2]`, admissible `W` with nonzero momentum norm `0 < M`, and `0 ≤ δ`,
`0 < v_{lb} < |v| < v_{ub} ≤ 1` and `v_0 ∈ (v_{lb}, v_{ub})`. -/
theorem cons2Prim_root_bracketing {γ δ : ℝ} {W : Fin 5 → ℝ}
    (hγ : γ ∈ Set.Ioc 1 2) (hW : AdmissibleFluidPrim W)
    (hM : 0 < Real.sqrt (fluidConsOfPrim γ W 1 ^ 2 + fluidConsOfPrim γ W 2 ^ 2 +
      fluidConsOfPrim γ W 3 ^ 2))
    (hδ : 0 ≤ δ) :
    let U := fluidConsOfPrim γ W
    let M := Real.sqrt (U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2)
    let v := Real.sqrt (fluidVelSq W)
    0 < cons2PrimLowerBound γ M (U 4) ∧
      cons2PrimLowerBound γ M (U 4) < v ∧
      v < cons2PrimUpperBound δ M (U 4) ∧
      cons2PrimUpperBound δ M (U 4) ≤ 1 ∧
      cons2PrimInitialGuess γ δ (U 0) M (U 4) ∈
        Set.Ioo (cons2PrimLowerBound γ M (U 4)) (cons2PrimUpperBound δ M (U 4)) := by
  intro U M v
  set q := W 0 * fluidEnthalpy γ W * lorentzFactor W ^ 2
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ.1
  have hq_pos : 0 < q := mul_pos (mul_pos hW.rho_pos (fluidEnthalpy_pos hγ.1 hW))
    (sq_pos_of_pos (lorentzFactor_pos hW))
  have hM_eq : M = q * v := Internal.fluid_momentumNorm_eq hγ.1 hW
  have hv_pos : 0 < v := pos_of_mul_pos_right (hM_eq ▸ hM) hq_pos.le
  have hv_sq : v ^ 2 = fluidVelSq W := Real.sq_sqrt (fluidVelSq_nonneg W)
  have hv_lt_one : v < 1 := by
    have hlt := Real.sqrt_lt_sqrt (fluidVelSq_nonneg W) hW.velSq_lt_one
    simpa only [Real.sqrt_one] using hlt
  have hD_pos : 0 < U 0 := fluidConsOfPrim_zero_pos γ hW
  have hDE_lt : U 0 < U 4 := fluidConsOfPrim_energy_gt_density hγ.1 hW
  have hE_pos : 0 < U 4 := hD_pos.trans hDE_lt
  have hrel : (γ - 1) * W 0 = γ * U 4 - q * (1 + (γ - 1) * v ^ 2) := by
    have hqv := Internal.fluid_q_one_sub_velSq (γ := γ) hW
    rw [← hv_sq] at hqv
    change q * (1 - v ^ 2) = W 0 + fluidAdiabaticRatio γ * W 4 at hqv
    rw [fluidAdiabaticRatio_apply] at hqv
    rw [show U 4 = q - W 4 from fluidConsOfPrim_four γ W]
    field_simp [hγ1.ne'] at hqv; linarith
  have hquad_neg : (γ - 1) * M * v ^ 2 - γ * U 4 * v + M < 0 := by
    have hid : (γ - 1) * M * v ^ 2 - γ * U 4 * v + M =
        -(γ * U 4 - q * (1 + (γ - 1) * v ^ 2)) * v := by rw [hM_eq]; ring
    rw [hid, ← hrel]
    linarith [mul_pos (mul_pos hγ1 hW.rho_pos) hv_pos]
  set Δ := γ ^ 2 * U 4 ^ 2 - 4 * (γ - 1) * M ^ 2
  have hsq_lt_Δ : (2 * (γ - 1) * M * v - γ * U 4) ^ 2 < Δ := by
    have hid : Δ - (2 * (γ - 1) * M * v - γ * U 4) ^ 2 =
        -4 * (γ - 1) * M * ((γ - 1) * M * v ^ 2 - γ * U 4 * v + M) := by dsimp [Δ]; ring
    have hpos : 0 < -4 * (γ - 1) * M * ((γ - 1) * M * v ^ 2 - γ * U 4 * v + M) :=
      mul_pos_of_neg_of_neg (by nlinarith [mul_pos hγ1 hM]) hquad_neg
    linarith
  have hΔ_pos : 0 < Δ := lt_of_le_of_lt (sq_nonneg _) hsq_lt_Δ
  set s := Real.sqrt Δ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ_pos
  have hs_sq : s ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
  have hs_lt_γE : s < γ * U 4 := by
    have h4pos : 0 < 4 * (γ - 1) * M ^ 2 := by positivity
    have hsq_lt : s ^ 2 < (γ * U 4) ^ 2 := by rw [hs_sq]; dsimp [Δ]; linarith
    have hγE_pos : 0 < γ * U 4 := mul_pos (zero_lt_one.trans hγ.1) hE_pos
    nlinarith [sq_nonneg (γ * U 4 - s)]
  have hden_pos : 0 < 2 * M * (γ - 1) := by positivity
  have hvLb_pos : 0 < cons2PrimLowerBound γ M (U 4) := by
    rw [cons2PrimLowerBound_apply]; exact div_pos (sub_pos.mpr hs_lt_γE) hden_pos
  have hvLb_lt_v : cons2PrimLowerBound γ M (U 4) < v := by
    rw [cons2PrimLowerBound_apply, div_lt_iff₀ hden_pos]
    have hA_gt : -s < 2 * (γ - 1) * M * v - γ * U 4 := by
      by_contra! hle
      have hsq_ge : s ^ 2 ≤ (2 * (γ - 1) * M * v - γ * U 4) ^ 2 := by nlinarith
      linarith [hs_sq]
    linarith
  have hv_lt_vUb : v < cons2PrimUpperBound δ M (U 4) := by
    rw [cons2PrimUpperBound_apply, lt_min_iff]
    refine ⟨hv_lt_one, ?_⟩
    have hE_lt_q : U 4 < q := by
      rw [show U 4 = q - W 4 from fluidConsOfPrim_four γ W]; linarith [hW.p_pos]
    have hv_lt_div : v < M / U 4 := (lt_div_iff₀ hE_pos).mpr (by rw [hM_eq]; nlinarith)
    linarith
  have hvUb_le_one : cons2PrimUpperBound δ M (U 4) ≤ 1 := min_le_left _ _
  have hvLb_lt_vUb : cons2PrimLowerBound γ M (U 4) < cons2PrimUpperBound δ M (U 4) :=
    hvLb_lt_v.trans hv_lt_vUb
  refine ⟨hvLb_pos, hvLb_lt_v, hv_lt_vUb, hvUb_le_one, ?_⟩
  rw [cons2PrimInitialGuess_apply]
  set vLb := cons2PrimLowerBound γ M (U 4)
  set vUb := cons2PrimUpperBound δ M (U 4)
  split_ifs
  · set θ := U 0 / (2 * U 4)
    have hθ_pos : 0 < θ := div_pos hD_pos (by positivity)
    have hθ_lt : θ < 1 / 2 := by
      dsimp [θ]; rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
    have hconv : (1 / 2 : ℝ) * (vLb + vUb) + (1 / 2 : ℝ) * (1 - U 0 / U 4) * (vLb - vUb) =
        (1 - θ) * vLb + θ * vUb := by
      dsimp [θ]; field_simp [hE_pos.ne']; ring
    rw [hconv]
    exact ⟨by nlinarith, by nlinarith⟩
  · exact ⟨by linarith, by linarith⟩

/-- Concrete non-vacuity witness for `cons2Prim_root_bracketing` at `sampleFluidPrim` (`γ = 4/3`,
`δ = 0`), where the exact speed `|v| = 3/5` is strictly bracketed by `(v_{lb}, v_{ub})`. -/
theorem cons2Prim_root_bracketing_sampleFluidPrim_witness :
    let U := fluidConsOfPrim (4 / 3) sampleFluidPrim
    let M := Real.sqrt (U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2)
    0 < cons2PrimLowerBound (4 / 3) M (U 4) ∧
      cons2PrimLowerBound (4 / 3) M (U 4) < 3 / 5 ∧
      (3 / 5 : ℝ) < cons2PrimUpperBound 0 M (U 4) ∧
      cons2PrimUpperBound 0 M (U 4) ≤ 1 ∧
      cons2PrimInitialGuess (4 / 3) 0 (U 0) M (U 4) ∈
        Set.Ioo (cons2PrimLowerBound (4 / 3) M (U 4)) (cons2PrimUpperBound 0 M (U 4)) := by
  have hγ : (4 / 3 : ℝ) ∈ Set.Ioc 1 2 := by norm_num
  have hv : Real.sqrt (fluidVelSq sampleFluidPrim) = 3 / 5 := by
    rw [fluidVelSq_apply, sampleFluidPrim_one, sampleFluidPrim_two, sampleFluidPrim_three,
      show (3 / 5 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 = (3 / 5 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hM : 0 < Real.sqrt (fluidConsOfPrim (4 / 3) sampleFluidPrim 1 ^ 2 +
      fluidConsOfPrim (4 / 3) sampleFluidPrim 2 ^ 2 +
      fluidConsOfPrim (4 / 3) sampleFluidPrim 3 ^ 2) := by
    rw [Internal.fluid_momentumNorm_eq hγ.1 admissibleFluidPrim_sampleFluidPrim, hv,
      fluidEnthalpy_sampleFluidPrim, lorentzFactor_sampleFluidPrim, sampleFluidPrim_zero]
    norm_num
  simpa only [hv] using
    cons2Prim_root_bracketing hγ admissibleFluidPrim_sampleFluidPrim hM le_rfl

/-- Concrete 2-cell periodic `k = 1` non-vacuity witness on `uniformMesh1D 2 0 1 one_pos`:
pairing `samplePlasmaCons` in cell `0` with a distinct admissible rest state `U₂` in cell `1`
under `scheme1DPeriodicRHS` (`plasmaECFluxX` interior, `plasmaLLFECFluxX` with
`interfaceWaveSpeedX` at interfaces, `ri = re = 0`, `χ = κ = 1`) produces strictly negative
total-entropy time derivative (`deriv < 0`) at `t = 0`. -/
theorem scheme1D_llf_strict_dissipation_witness :
    let M := uniformMesh1D 2 0 1 one_pos
    let W₂ : Fin 5 → ℝ := ![2, 0, 0, 0, 2]
    let U₂ : Fin 18 → ℝ := fin18OfBlocks (fluidConsOfPrim (4 / 3) W₂)
      (fluidConsOfPrim (4 / 3) W₂) ![1, 0, 0, 0, 1 / 2, 0, 0, 0]
    let uInit : Fin 2 → Fin 2 → Fin 18 → ℝ := fun i _ ↦ if i.1 = 0 then samplePlasmaCons else U₂
    let fSurf := plasmaLLFECFluxX (4 / 3) (4 / 3) 1 1 (interfaceWaveSpeedX (4 / 3) (4 / 3) 1 1)
    let rhs := scheme1DPeriodicRHS M 1 (plasmaFluxX (4 / 3) (4 / 3) 1 1)
      (plasmaECFluxX (4 / 3) (4 / 3) 1 1) fSurf (plasmaSource (4 / 3) (4 / 3) 0 0 1) uInit
    let u : ℝ → Fin 2 → Fin 2 → Fin 18 → ℝ := fun τ i j ↦ uInit i j + τ • rhs i j
    (∀ i j, u 0 i j ∈ admissiblePlasmaConsSet (4 / 3) (4 / 3)) ∧
      (∀ i j, HasDerivAt (fun τ ↦ u τ i j)
        (scheme1DPeriodicRHS M 1 (plasmaFluxX (4 / 3) (4 / 3) 1 1)
          (plasmaECFluxX (4 / 3) (4 / 3) 1 1) fSurf
          (plasmaSource (4 / 3) (4 / 3) 0 0 1) (u 0) i j) 0) ∧
      deriv (fun τ ↦ totalDiscreteEntropy1D M 1 (plasmaEntropy (4 / 3) (4 / 3)) (u τ)) 0 < 0 := by
  intro M W₂ U₂ uInit fSurf rhs u
  have hγ : (4 / 3 : ℝ) ∈ Set.Ioc 1 2 := by norm_num
  have hW₂ : AdmissibleFluidPrim W₂ := by
    rw [admissibleFluidPrim_iff, fluidVelSq_apply]; norm_num [W₂]
  have hU₂ : U₂ ∈ admissiblePlasmaConsSet (4 / 3) (4 / 3) := by
    rw [mem_admissiblePlasmaConsSet, fluidIonBlock_fin18OfBlocks,
      fluidElectronBlock_fin18OfBlocks]
    exact ⟨⟨W₂, hW₂, rfl⟩, ⟨W₂, hW₂, rfl⟩⟩
  have hu0_eq : u 0 = uInit := by ext i j c; simp [u]
  have hu_adm : ∀ i j, u 0 i j ∈ admissiblePlasmaConsSet (4 / 3) (4 / 3) := fun i j ↦ by
    rw [hu0_eq]; dsimp [uInit]; split_ifs
    · exact samplePlasmaCons_mem_admissiblePlasmaConsSet
    · exact hU₂
  have hu_ode : ∀ i j, HasDerivAt (fun τ ↦ u τ i j)
      (scheme1DPeriodicRHS M 1 (plasmaFluxX (4 / 3) (4 / 3) 1 1)
        (plasmaECFluxX (4 / 3) (4 / 3) 1 1) fSurf
        (plasmaSource (4 / 3) (4 / 3) 0 0 1) (u 0) i j) 0 := fun i j ↦ by
    rw [hu0_eq]
    change HasDerivAt (fun τ ↦ u τ i j) (rhs i j) 0
    rw [hasDerivAt_pi]; intro c
    simpa only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_add, one_mul] using
      (hasDerivAt_const (0 : ℝ) (uInit i j c)).fun_add
        ((hasDerivAt_id' (0 : ℝ)).mul_const (rhs i j c))
  refine ⟨hu_adm, hu_ode, ?_⟩
  have hEC := isEntropyConservativeFlux_plasmaECFluxX hγ hγ 1 1
  have hES := isEntropyStableFlux_plasmaLLFECFluxX hγ hγ 1 1
    (fun UL _ UR _ ↦ interfaceWaveSpeedX_nonneg (4 / 3) (4 / 3) 1 1 UL UR)
  have hd := hasDerivAt_totalDiscreteEntropy1D_coupled (by decide : 0 < 2) le_rfl M hEC
    (fun _ hU ↦ hasFDerivAt_plasmaEntropy hγ hγ hU) hu_adm hu_ode
  rw [hd.deriv, periodicBoundaryFlux1D_of_pos (by decide : 0 < 2), hu0_eq]
  have hsrc0 : ∑ i : Fin 2, ∑ j : Fin 2, gllCellWeights (M.cellStep i) 1 j *
      (plasmaEntropyVar (4 / 3) (4 / 3) (uInit i j) ⬝ᵥ
        plasmaSource (4 / 3) (4 / 3) 0 0 1 (uInit i j)) = 0 := by
    simp [plasmaSource_zero_of_neutral]
  have hbdy : (fluxPotential (plasmaFluxX (4 / 3) (4 / 3) 1 1)
          (plasmaEntropyFluxX (4 / 3) (4 / 3) 1 1) (plasmaEntropyVar (4 / 3) (4 / 3))
          (uInit ⟨2 - 1, by omega⟩ (Fin.last 1)) -
        plasmaEntropyVar (4 / 3) (4 / 3) (uInit ⟨2 - 1, by omega⟩ (Fin.last 1)) ⬝ᵥ
          fSurf (uInit ⟨2 - 1, by omega⟩ (Fin.last 1)) (uInit ⟨0, by decide⟩ 0)) -
      (fluxPotential (plasmaFluxX (4 / 3) (4 / 3) 1 1)
          (plasmaEntropyFluxX (4 / 3) (4 / 3) 1 1) (plasmaEntropyVar (4 / 3) (4 / 3))
          (uInit ⟨0, by decide⟩ 0) -
        plasmaEntropyVar (4 / 3) (4 / 3) (uInit ⟨0, by decide⟩ 0) ⬝ᵥ
          fSurf (uInit ⟨2 - 1, by omega⟩ (Fin.last 1)) (uInit ⟨0, by decide⟩ 0)) ≤ 0 := by
    rw [← interfaceEntropyProd_apply]
    exact interfaceEntropyProd_nonpos_of_isEntropyStable hES hU₂
      samplePlasmaCons_mem_admissiblePlasmaConsSet
  have hint_eq : (∑ r : Fin (2 - 1), interfaceEntropyProd (plasmaFluxX (4 / 3) (4 / 3) 1 1)
      (plasmaEntropyFluxX (4 / 3) (4 / 3) 1 1) (plasmaEntropyVar (4 / 3) (4 / 3)) fSurf
      (uInit ⟨r.1, by omega⟩ (Fin.last 1)) (uInit ⟨r.1 + 1, by omega⟩ 0)) =
      interfaceEntropyProd (plasmaFluxX (4 / 3) (4 / 3) 1 1)
        (plasmaEntropyFluxX (4 / 3) (4 / 3) 1 1) (plasmaEntropyVar (4 / 3) (4 / 3)) fSurf
        samplePlasmaCons U₂ := by
    rw [Fin.sum_univ_one]; rfl
  have hstrict : interfaceEntropyProd (plasmaFluxX (4 / 3) (4 / 3) 1 1)
      (plasmaEntropyFluxX (4 / 3) (4 / 3) 1 1) (plasmaEntropyVar (4 / 3) (4 / 3)) fSurf
      samplePlasmaCons U₂ < 0 := by
    have hlt : (plasmaEntropyVar (4 / 3) (4 / 3) U₂ -
        plasmaEntropyVar (4 / 3) (4 / 3) samplePlasmaCons) ⬝ᵥ fSurf samplePlasmaCons U₂ <
      fluxPotential (plasmaFluxX (4 / 3) (4 / 3) 1 1) (plasmaEntropyFluxX (4 / 3) (4 / 3) 1 1)
        (plasmaEntropyVar (4 / 3) (4 / 3)) U₂ -
      fluxPotential (plasmaFluxX (4 / 3) (4 / 3) 1 1) (plasmaEntropyFluxX (4 / 3) (4 / 3) 1 1)
        (plasmaEntropyVar (4 / 3) (4 / 3)) samplePlasmaCons :=
      plasmaLLFECFluxX_samplePlasmaCons_strict_dissipation
    rw [interfaceEntropyProd_eq,
      show (plasmaEntropyVar (4 / 3) (4 / 3) samplePlasmaCons -
          plasmaEntropyVar (4 / 3) (4 / 3) U₂) ⬝ᵥ fSurf samplePlasmaCons U₂ =
        -((plasmaEntropyVar (4 / 3) (4 / 3) U₂ -
            plasmaEntropyVar (4 / 3) (4 / 3) samplePlasmaCons) ⬝ᵥ
          fSurf samplePlasmaCons U₂) by rw [sub_dotProduct, sub_dotProduct]; ring]
    linarith
  rw [hsrc0, add_zero, hint_eq]
  linarith

end RootBracketingAndWitnesses

end Papers.arxiv_2310_09566
