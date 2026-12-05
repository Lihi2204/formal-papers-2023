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

public import Papers.arxiv_2310_09566.Scheme2D.Defs
public import Papers.arxiv_2310_09566.Scheme2D.ConservationAndAccuracy
public import Papers.arxiv_2310_09566.Scheme2D.Stability
public import Papers.arxiv_2310_09566.TimeSteppingAndTests

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-Dimensional Entropy-Stable DG Scheme and Reconnected Magnetic Flux (`arXiv:2310.09566v1`)

Exports the 2D tensor-product Gauss–Lobatto–Legendre (GLL) discontinuous Galerkin (DG) scheme
modules (`Scheme2D.Defs`, `Scheme2D.ConservationAndAccuracy`, `Scheme2D.Stability`) and formalizes
the Section 5.2.3 GEM reconnected magnetic flux observable and strict 2D Theorem 5 entropy
dissipation witness of Bhoriya, Biswas, Kumar, and Chandrashekhar (`arXiv:2310.09566v1`,
`main.tex` lines 1022–1140 and 1693–1698) under standard Lean
axioms.

## Main declarations
- **Re-exports**: `Scheme2D.Defs`, `Scheme2D.ConservationAndAccuracy`, `Scheme2D.Stability`.
- **Section 5.2.3 Reconnected Magnetic Flux & Witness**: `reconnectedMagneticFlux`,
  `discreteReconnectedMagneticFlux`, `discreteReconnectedMagneticFlux_nonneg`,
  `reconnectedMagneticFlux_gemInitRepairedState`, `scheme2D_thm5_strict_dissipation_witness`.

## Source correspondence & errata
- `main.tex` Section 3.2 (1022–1140) and Section 5.2.3 (1693–1698).
- Per Erratum E6, `reconnectedMagneticFlux_gemInitRepairedState` evaluates the midline integral on
  the repaired GEM initial datum `gemInitRepairedState` (`y = 0`, `B_0 = 1`, `L_x = 8\pi`).
-/

public section

namespace Papers.arxiv_2310_09566

open NumericalAnalysis NumericalAnalysis.SummationByParts
open scoped Matrix

/-! ### Section 5.2.3 Reconnected Magnetic Flux Observable & 2D Witness -/
section ReconnectedFluxAndWitness

/-- Section 5.2.3 reconnected magnetic flux observable
`\psi(t) = (1 / (2 B_0)) \int_{-L_x/2}^{L_x/2} |B_y(x, y = 0, t)| \, dx` (`main.tex` lines
1693–1698). -/
noncomputable def reconnectedMagneticFlux (B0 Lx : ℝ) (ByMidline : ℝ → ℝ) : ℝ :=
  (1 / (2 * B0)) * ∫ x in -(Lx / 2)..(Lx / 2), |ByMidline x|

theorem reconnectedMagneticFlux_def (B0 Lx : ℝ) :
    reconnectedMagneticFlux B0 Lx =
      fun ByMidline ↦ (1 / (2 * B0)) * ∫ x in -(Lx / 2)..(Lx / 2), |ByMidline x| := by rfl

@[simp, grind =] theorem reconnectedMagneticFlux_apply (B0 Lx : ℝ) (ByMidline : ℝ → ℝ) :
    reconnectedMagneticFlux B0 Lx ByMidline =
      (1 / (2 * B0)) * ∫ x in -(Lx / 2)..(Lx / 2), |ByMidline x| := by rfl

/-- Discrete Gauss–Lobatto quadrature approximation of `reconnectedMagneticFlux` along the midline
`y = 0` over a 1D mesh `M : Mesh1D Nx`. -/
noncomputable def discreteReconnectedMagneticFlux {Nx : ℕ} (B0 : ℝ) (M : Mesh1D Nx)
    (k : ℕ) (ByNodal : Fin Nx → Fin (k + 1) → ℝ) : ℝ :=
  (1 / (2 * B0)) * ∑ i : Fin Nx, ∑ p : Fin (k + 1),
    gllCellWeights (M.cellStep i) k p * |ByNodal i p|

theorem discreteReconnectedMagneticFlux_def {Nx : ℕ} (B0 : ℝ) (M : Mesh1D Nx) (k : ℕ) :
    discreteReconnectedMagneticFlux B0 M k = fun ByNodal ↦
      (1 / (2 * B0)) * ∑ i : Fin Nx, ∑ p : Fin (k + 1),
        gllCellWeights (M.cellStep i) k p * |ByNodal i p| := by rfl

@[simp, grind =] theorem discreteReconnectedMagneticFlux_apply {Nx : ℕ} (B0 : ℝ)
    (M : Mesh1D Nx) (k : ℕ) (ByNodal : Fin Nx → Fin (k + 1) → ℝ) :
    discreteReconnectedMagneticFlux B0 M k ByNodal =
      (1 / (2 * B0)) * ∑ i : Fin Nx, ∑ p : Fin (k + 1),
        gllCellWeights (M.cellStep i) k p * |ByNodal i p| := by rfl

/-- Nonnegativity of `discreteReconnectedMagneticFlux` for `0 < B0` and `1 ≤ k`. -/
theorem discreteReconnectedMagneticFlux_nonneg {Nx : ℕ} {B0 : ℝ} (hB0 : 0 < B0)
    (M : Mesh1D Nx) {k : ℕ} (hk : 1 ≤ k) (ByNodal : Fin Nx → Fin (k + 1) → ℝ) :
    0 ≤ discreteReconnectedMagneticFlux B0 M k ByNodal := by
  rw [discreteReconnectedMagneticFlux_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun p _ ↦ ?_)
  rw [gllCellWeights_apply]
  exact mul_nonneg (mul_nonneg (div_pos (M.cellStep_pos i) two_pos).le
    (DiscontinuousGalerkin.gllRefWeights_pos hk p).le) (abs_nonneg _)

/-- Exact initial reconnected magnetic flux of the repaired GEM challenge configuration
`gemInitRepairedState` (`B_0 = 1`, `L_x = 8\pi`, `y = 0`): `\psi(0) = |\psi_0|`. -/
theorem reconnectedMagneticFlux_gemInitRepairedState (ψ0 : ℝ) :
    reconnectedMagneticFlux 1 (8 * Real.pi)
      (fun x ↦ maxwellBlock (gemInitRepairedState ψ0 x 0) 1) = |ψ0| := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hBy (x : ℝ) : maxwellBlock (gemInitRepairedState ψ0 x 0) 1 =
      (ψ0 / 8) * Real.sin (x / 8) := by
    rw [gemInitRepairedState_def, maxwellBlock_fin18OfBlocks]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, zero_div, Real.cos_zero,
      mul_one]
    have h1 : Real.pi / (8 * Real.pi) = 1 / 8 := by field_simp [hπ]
    have h2 : Real.pi * x / (8 * Real.pi) = x / 8 := by field_simp [hπ]
    rw [h1, h2]; ring
  have hL : -(8 * Real.pi / 2) = -(4 * Real.pi) := by ring
  have hR : 8 * Real.pi / 2 = 4 * Real.pi := by ring
  have hneg : ∫ x in -(4 * Real.pi)..(0 : ℝ), |Real.sin (x / 8)| = 8 := by
    have hcongr : ∫ x in -(4 * Real.pi)..(0 : ℝ), |Real.sin (x / 8)| =
        ∫ x in -(4 * Real.pi)..(0 : ℝ), (-Real.sin (x / 8)) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
      have hsin_neg : Real.sin (x / 8) ≤ 0 := by
        have hpos : 0 ≤ Real.sin (-x / 8) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.2]) (by linarith [hx.1, Real.pi_pos])
        have hneg_sin : Real.sin (-x / 8) = -Real.sin (x / 8) := by
          rw [show -x / 8 = -(x / 8) by ring, Real.sin_neg]
        linarith
      exact abs_of_nonpos hsin_neg
    have hderiv : ∀ x ∈ Set.uIcc (-(4 * Real.pi)) 0,
        HasDerivAt (fun t : ℝ ↦ 8 * Real.cos (t / 8)) (-Real.sin (x / 8)) x := fun x _ ↦ by
      have harg : HasDerivAt (fun t : ℝ ↦ t / 8) (1 / 8) x := (hasDerivAt_id x).div_const 8
      simpa [mul_comm] using (harg.cos.const_mul 8).congr_deriv (by ring)
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_sin.comp (continuous_id.div_const 8)).neg.intervalIntegrable _ _)]
    have hpi2 : -(4 * Real.pi) / 8 = -(Real.pi / 2) := by ring
    simp [hpi2, Real.cos_neg, Real.cos_pi_div_two]
  have hpos : ∫ x in (0 : ℝ)..(4 * Real.pi), |Real.sin (x / 8)| = 8 := by
    have hcongr : ∫ x in (0 : ℝ)..(4 * Real.pi), |Real.sin (x / 8)| =
        ∫ x in (0 : ℝ)..(4 * Real.pi), Real.sin (x / 8) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
      exact abs_of_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos]))
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (4 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ -8 * Real.cos (t / 8)) (Real.sin (x / 8)) x := fun x _ ↦ by
      have harg : HasDerivAt (fun t : ℝ ↦ t / 8) (1 / 8) x := (hasDerivAt_id x).div_const 8
      simpa using (harg.cos.const_mul (-8)).congr_deriv (by ring)
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_sin.comp (continuous_id.div_const 8)).intervalIntegrable _ _)]
    have hpi2 : 4 * Real.pi / 8 = Real.pi / 2 := by ring
    simp [hpi2, Real.cos_pi_div_two]
  have hint_abs : IntervalIntegrable (fun x ↦ |Real.sin (x / 8)|) MeasureTheory.volume
      (-(4 * Real.pi)) 0 :=
    (Real.continuous_sin.comp (continuous_id.div_const 8)).abs.intervalIntegrable _ _
  have hint_abs2 : IntervalIntegrable (fun x ↦ |Real.sin (x / 8)|) MeasureTheory.volume
      0 (4 * Real.pi) :=
    (Real.continuous_sin.comp (continuous_id.div_const 8)).abs.intervalIntegrable _ _
  rw [reconnectedMagneticFlux_apply, hL, hR]
  simp_rw [hBy]
  have habs : (fun x ↦ |(ψ0 / 8) * Real.sin (x / 8)|) =
      fun x ↦ (|ψ0| / 8) * |Real.sin (x / 8)| := by
    ext x; rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  rw [habs, intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add_adjacent_intervals hint_abs hint_abs2, hneg, hpos]
  ring

/-- Concrete `2 × 2` periodic `k = 1` non-vacuity witness for Theorem 5 on
`uniformMesh2D 2 2 0 0 1 1 one_pos one_pos`: placing `samplePlasmaCons` in cell `(0, 0)` and a
distinct admissible rest state `U₂` in the remaining three cells under `scheme2DPeriodicRHS` with
`plasmaECFluxX/Y`, `plasmaLLFECFluxX/Y` (`interfaceWaveSpeedX/Y`), and `ri = re = 0`, `χ = κ = 1`
produces strictly negative total-entropy time derivative (`deriv < 0`) at `t = 0`. -/
theorem scheme2D_thm5_strict_dissipation_witness :
    let M := uniformMesh2D 2 2 0 0 1 1 one_pos one_pos
    let W₂ : Fin 5 → ℝ := ![2, 0, 0, 0, 2]
    let U₂ : Fin 18 → ℝ := fin18OfBlocks (fluidConsOfPrim (4 / 3) W₂)
      (fluidConsOfPrim (4 / 3) W₂) ![1, 0, 0, 0, 1 / 2, 0, 0, 0]
    let uInit : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 18 → ℝ :=
      fun i j _ _ ↦ if i.1 = 0 ∧ j.1 = 0 then samplePlasmaCons else U₂
    let fSurfX := plasmaLLFECFluxX (4 / 3) (4 / 3) 1 1 (interfaceWaveSpeedX (4 / 3) (4 / 3) 1 1)
    let fSurfY := plasmaLLFECFluxY (4 / 3) (4 / 3) 1 1 (interfaceWaveSpeedY (4 / 3) (4 / 3) 1 1)
    let rhs := scheme2DPeriodicRHS M 1 (plasmaFluxX (4 / 3) (4 / 3) 1 1)
      (plasmaFluxY (4 / 3) (4 / 3) 1 1) (plasmaECFluxX (4 / 3) (4 / 3) 1 1)
      (plasmaECFluxY (4 / 3) (4 / 3) 1 1) fSurfX fSurfY (plasmaSource (4 / 3) (4 / 3) 0 0 1) uInit
    let U : ℝ → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 18 → ℝ :=
      fun τ i j p q ↦ uInit i j p q + τ • rhs i j p q
    (∀ i j p q, U 0 i j p q ∈ admissiblePlasmaConsSet (4 / 3) (4 / 3)) ∧
      (∀ i j p q, HasDerivAt (fun τ ↦ U τ i j p q)
        (scheme2DPeriodicRHS M 1 (plasmaFluxX (4 / 3) (4 / 3) 1 1)
          (plasmaFluxY (4 / 3) (4 / 3) 1 1) (plasmaECFluxX (4 / 3) (4 / 3) 1 1)
          (plasmaECFluxY (4 / 3) (4 / 3) 1 1) fSurfX fSurfY
          (plasmaSource (4 / 3) (4 / 3) 0 0 1) (U 0) i j p q) 0) ∧
      deriv (fun τ ↦ totalDiscreteEntropy2D M 1 (plasmaEntropy (4 / 3) (4 / 3)) (U τ)) 0 < 0 := by
  intro M W₂ U₂ uInit fSurfX fSurfY rhs U
  have hγ : (4 / 3 : ℝ) ∈ Set.Ioc 1 2 := by norm_num
  have hW₂ : AdmissibleFluidPrim W₂ := by
    rw [admissibleFluidPrim_iff, fluidVelSq_apply]; norm_num [W₂]
  have hU₂ : U₂ ∈ admissiblePlasmaConsSet (4 / 3) (4 / 3) := by
    rw [mem_admissiblePlasmaConsSet, fluidIonBlock_fin18OfBlocks, fluidElectronBlock_fin18OfBlocks]
    exact ⟨⟨W₂, hW₂, rfl⟩, ⟨W₂, hW₂, rfl⟩⟩
  have hu0_eq : U 0 = uInit := by ext i j p q c; simp [U]
  have hU_adm : ∀ i j p q, U 0 i j p q ∈ admissiblePlasmaConsSet (4 / 3) (4 / 3) :=
    fun i j p q ↦ by
      rw [hu0_eq]; dsimp [uInit]; split_ifs
      · exact samplePlasmaCons_mem_admissiblePlasmaConsSet
      · exact hU₂
  have hU_ode : ∀ i j p q, HasDerivAt (fun τ ↦ U τ i j p q)
      (scheme2DPeriodicRHS M 1 (plasmaFluxX (4 / 3) (4 / 3) 1 1)
        (plasmaFluxY (4 / 3) (4 / 3) 1 1) (plasmaECFluxX (4 / 3) (4 / 3) 1 1)
        (plasmaECFluxY (4 / 3) (4 / 3) 1 1) fSurfX fSurfY
        (plasmaSource (4 / 3) (4 / 3) 0 0 1) (U 0) i j p q) 0 := fun i j p q ↦ by
    rw [hu0_eq]
    change HasDerivAt (fun τ ↦ U τ i j p q) (rhs i j p q) 0
    rw [hasDerivAt_pi]; intro c
    simpa only [U, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_add, one_mul] using
      (hasDerivAt_const (0 : ℝ) (uInit i j p q c)).fun_add
        ((hasDerivAt_id' (0 : ℝ)).mul_const (rhs i j p q c))
  refine ⟨hU_adm, hU_ode, ?_⟩
  have hECX := isEntropyConservativeFlux_plasmaECFluxX hγ hγ 1 1
  have hECY := isEntropyConservativeFlux_plasmaECFluxY hγ hγ 1 1
  have hESX := isEntropyStableFlux_plasmaLLFECFluxX hγ hγ 1 1
    (fun UL _ UR _ ↦ interfaceWaveSpeedX_nonneg (4 / 3) (4 / 3) 1 1 UL UR)
  have hESY := isEntropyStableFlux_plasmaLLFECFluxY hγ hγ 1 1
    (fun UL _ UR _ ↦ interfaceWaveSpeedY_nonneg (4 / 3) (4 / 3) 1 1 UL UR)
  have hd := Internal.hasDerivAt_totalDiscreteEntropy2D_coupled (by decide : 0 < 2)
    (by decide : 0 < 2) le_rfl M hECX hECY (fun _ hu ↦ hasFDerivAt_plasmaEntropy hγ hγ hu)
    hU_adm (fun i j p q ↦ by simpa only [scheme2DPeriodicRHS_apply] using hU_ode i j p q)
  rw [hd.deriv, hu0_eq]
  have hsrc0 : ∑ i : Fin 2, ∑ j : Fin 2, ∑ q : Fin 2, ∑ p : Fin 2,
      gllCellWeights (M.cellStepX i) 1 p * gllCellWeights (M.cellStepY j) 1 q *
        (plasmaEntropyVar (4 / 3) (4 / 3) (uInit i j p q) ⬝ᵥ
          plasmaSource (4 / 3) (4 / 3) 0 0 1 (uInit i j p q)) = 0 := by
    simp [Internal.plasmaSource_zero_of_neutral]
  have hwx (i p : Fin 2) : 0 < gllCellWeights (M.cellStepX i) 1 p := by
    rw [gllCellWeights_apply]
    exact mul_pos (div_pos (M.cellStepX_pos i) two_pos)
      (DiscontinuousGalerkin.gllRefWeights_pos le_rfl p)
  have hwy (j q : Fin 2) : 0 < gllCellWeights (M.cellStepY j) 1 q := by
    rw [gllCellWeights_apply]
    exact mul_pos (div_pos (M.cellStepY_pos j) two_pos)
      (DiscontinuousGalerkin.gllRefWeights_pos le_rfl q)
  have huInit_adm (i j p q : Fin 2) : uInit i j p q ∈ admissiblePlasmaConsSet (4 / 3) (4 / 3) :=
    hu0_eq ▸ hU_adm i j p q
  have hy_nonpos : (∑ i : Fin 2, ∑ p : Fin 2, gllCellWeights (M.cellStepX i) 1 p *
      ((fluxPotential (plasmaFluxY (4 / 3) (4 / 3) 1 1) (plasmaEntropyFluxY (4 / 3) (4 / 3) 1 1)
            (plasmaEntropyVar (4 / 3) (4 / 3)) (uInit i ⟨2 - 1, by omega⟩ p (Fin.last 1)) -
          plasmaEntropyVar (4 / 3) (4 / 3) (uInit i ⟨2 - 1, by omega⟩ p (Fin.last 1)) ⬝ᵥ
            periodicBoundaryFlux2DY fSurfY uInit i p) -
        (fluxPotential (plasmaFluxY (4 / 3) (4 / 3) 1 1) (plasmaEntropyFluxY (4 / 3) (4 / 3) 1 1)
            (plasmaEntropyVar (4 / 3) (4 / 3)) (uInit i ⟨0, by decide⟩ p 0) -
          plasmaEntropyVar (4 / 3) (4 / 3) (uInit i ⟨0, by decide⟩ p 0) ⬝ᵥ
            periodicBoundaryFlux2DY fSurfY uInit i p) +
        ∑ s : Fin (2 - 1), interfaceEntropyProd (plasmaFluxY (4 / 3) (4 / 3) 1 1)
          (plasmaEntropyFluxY (4 / 3) (4 / 3) 1 1) (plasmaEntropyVar (4 / 3) (4 / 3)) fSurfY
          (uInit i ⟨s.1, by omega⟩ p (Fin.last 1)) (uInit i ⟨s.1 + 1, by omega⟩ p 0))) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun p _ ↦ mul_nonpos_of_nonneg_of_nonpos
      (hwx i p).le (add_nonpos ?_ (Finset.sum_nonpos fun s _ ↦
        interfaceEntropyProd_nonpos_of_isEntropyStable hESY
          (huInit_adm i ⟨s.1, by omega⟩ p (Fin.last 1))
          (huInit_adm i ⟨s.1 + 1, by omega⟩ p 0)))
    rw [periodicBoundaryFlux2DY_of_pos (by decide : 0 < 2), ← interfaceEntropyProd_apply]
    exact interfaceEntropyProd_nonpos_of_isEntropyStable hESY
      (huInit_adm i ⟨2 - 1, by omega⟩ p (Fin.last 1)) (huInit_adm i ⟨0, by decide⟩ p 0)
  have hx_term_nonpos (j q : Fin 2) : gllCellWeights (M.cellStepY j) 1 q *
      ((fluxPotential (plasmaFluxX (4 / 3) (4 / 3) 1 1) (plasmaEntropyFluxX (4 / 3) (4 / 3) 1 1)
            (plasmaEntropyVar (4 / 3) (4 / 3)) (uInit ⟨2 - 1, by omega⟩ j (Fin.last 1) q) -
          plasmaEntropyVar (4 / 3) (4 / 3) (uInit ⟨2 - 1, by omega⟩ j (Fin.last 1) q) ⬝ᵥ
            periodicBoundaryFlux2DX fSurfX uInit j q) -
        (fluxPotential (plasmaFluxX (4 / 3) (4 / 3) 1 1) (plasmaEntropyFluxX (4 / 3) (4 / 3) 1 1)
            (plasmaEntropyVar (4 / 3) (4 / 3)) (uInit ⟨0, by decide⟩ j 0 q) -
          plasmaEntropyVar (4 / 3) (4 / 3) (uInit ⟨0, by decide⟩ j 0 q) ⬝ᵥ
            periodicBoundaryFlux2DX fSurfX uInit j q) +
        ∑ r : Fin (2 - 1), interfaceEntropyProd (plasmaFluxX (4 / 3) (4 / 3) 1 1)
          (plasmaEntropyFluxX (4 / 3) (4 / 3) 1 1) (plasmaEntropyVar (4 / 3) (4 / 3)) fSurfX
          (uInit ⟨r.1, by omega⟩ j (Fin.last 1) q) (uInit ⟨r.1 + 1, by omega⟩ j 0 q)) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos (hwy j q).le (add_nonpos ?_ (Finset.sum_nonpos fun r _ ↦
      interfaceEntropyProd_nonpos_of_isEntropyStable hESX
        (huInit_adm ⟨r.1, by omega⟩ j (Fin.last 1) q)
        (huInit_adm ⟨r.1 + 1, by omega⟩ j 0 q)))
    rw [periodicBoundaryFlux2DX_of_pos (by decide : 0 < 2), ← interfaceEntropyProd_apply]
    exact interfaceEntropyProd_nonpos_of_isEntropyStable hESX
      (huInit_adm ⟨2 - 1, by omega⟩ j (Fin.last 1) q) (huInit_adm ⟨0, by decide⟩ j 0 q)
  have hstrict00 : interfaceEntropyProd (plasmaFluxX (4 / 3) (4 / 3) 1 1)
      (plasmaEntropyFluxX (4 / 3) (4 / 3) 1 1) (plasmaEntropyVar (4 / 3) (4 / 3)) fSurfX
      samplePlasmaCons U₂ < 0 := by
    have hlt := plasmaLLFECFluxX_samplePlasmaCons_strict_dissipation
    rw [interfaceEntropyProd_eq,
      show (plasmaEntropyVar (4 / 3) (4 / 3) samplePlasmaCons -
          plasmaEntropyVar (4 / 3) (4 / 3) U₂) ⬝ᵥ fSurfX samplePlasmaCons U₂ =
        -((plasmaEntropyVar (4 / 3) (4 / 3) U₂ -
            plasmaEntropyVar (4 / 3) (4 / 3) samplePlasmaCons) ⬝ᵥ
          fSurfX samplePlasmaCons U₂) by rw [sub_dotProduct, sub_dotProduct]; ring]
    linarith
  have hx00_lt : gllCellWeights (M.cellStepY 0) 1 0 *
      ((fluxPotential (plasmaFluxX (4 / 3) (4 / 3) 1 1) (plasmaEntropyFluxX (4 / 3) (4 / 3) 1 1)
            (plasmaEntropyVar (4 / 3) (4 / 3)) (uInit ⟨2 - 1, by omega⟩ 0 (Fin.last 1) 0) -
          plasmaEntropyVar (4 / 3) (4 / 3) (uInit ⟨2 - 1, by omega⟩ 0 (Fin.last 1) 0) ⬝ᵥ
            periodicBoundaryFlux2DX fSurfX uInit 0 0) -
        (fluxPotential (plasmaFluxX (4 / 3) (4 / 3) 1 1) (plasmaEntropyFluxX (4 / 3) (4 / 3) 1 1)
            (plasmaEntropyVar (4 / 3) (4 / 3)) (uInit ⟨0, by decide⟩ 0 0 0) -
          plasmaEntropyVar (4 / 3) (4 / 3) (uInit ⟨0, by decide⟩ 0 0 0) ⬝ᵥ
            periodicBoundaryFlux2DX fSurfX uInit 0 0) +
        ∑ r : Fin (2 - 1), interfaceEntropyProd (plasmaFluxX (4 / 3) (4 / 3) 1 1)
          (plasmaEntropyFluxX (4 / 3) (4 / 3) 1 1) (plasmaEntropyVar (4 / 3) (4 / 3)) fSurfX
          (uInit ⟨r.1, by omega⟩ 0 (Fin.last 1) 0) (uInit ⟨r.1 + 1, by omega⟩ 0 0 0)) < 0 := by
    have hbdy00 :
        (fluxPotential (plasmaFluxX (4 / 3) (4 / 3) 1 1) (plasmaEntropyFluxX (4 / 3) (4 / 3) 1 1)
            (plasmaEntropyVar (4 / 3) (4 / 3)) (uInit ⟨2 - 1, by omega⟩ 0 (Fin.last 1) 0) -
          plasmaEntropyVar (4 / 3) (4 / 3) (uInit ⟨2 - 1, by omega⟩ 0 (Fin.last 1) 0) ⬝ᵥ
            periodicBoundaryFlux2DX fSurfX uInit 0 0) -
        (fluxPotential (plasmaFluxX (4 / 3) (4 / 3) 1 1) (plasmaEntropyFluxX (4 / 3) (4 / 3) 1 1)
            (plasmaEntropyVar (4 / 3) (4 / 3)) (uInit ⟨0, by decide⟩ 0 0 0) -
          plasmaEntropyVar (4 / 3) (4 / 3) (uInit ⟨0, by decide⟩ 0 0 0) ⬝ᵥ
            periodicBoundaryFlux2DX fSurfX uInit 0 0) ≤ 0 := by
      rw [periodicBoundaryFlux2DX_of_pos (by decide : 0 < 2), ← interfaceEntropyProd_apply]
      exact interfaceEntropyProd_nonpos_of_isEntropyStable hESX
        (huInit_adm ⟨2 - 1, by omega⟩ 0 (Fin.last 1) 0) (huInit_adm ⟨0, by decide⟩ 0 0 0)
    have hint00 : (∑ r : Fin (2 - 1), interfaceEntropyProd (plasmaFluxX (4 / 3) (4 / 3) 1 1)
        (plasmaEntropyFluxX (4 / 3) (4 / 3) 1 1) (plasmaEntropyVar (4 / 3) (4 / 3)) fSurfX
        (uInit ⟨r.1, by omega⟩ 0 (Fin.last 1) 0) (uInit ⟨r.1 + 1, by omega⟩ 0 0 0)) =
        interfaceEntropyProd (plasmaFluxX (4 / 3) (4 / 3) 1 1)
          (plasmaEntropyFluxX (4 / 3) (4 / 3) 1 1) (plasmaEntropyVar (4 / 3) (4 / 3)) fSurfX
          samplePlasmaCons U₂ := by
      rw [Fin.sum_univ_one]; rfl
    exact mul_neg_of_pos_of_neg (hwy 0 0) (by linarith [hbdy00, hint00, hstrict00])
  have hx_lt : (∑ j : Fin 2, ∑ q : Fin 2, gllCellWeights (M.cellStepY j) 1 q *
      ((fluxPotential (plasmaFluxX (4 / 3) (4 / 3) 1 1) (plasmaEntropyFluxX (4 / 3) (4 / 3) 1 1)
            (plasmaEntropyVar (4 / 3) (4 / 3)) (uInit ⟨2 - 1, by omega⟩ j (Fin.last 1) q) -
          plasmaEntropyVar (4 / 3) (4 / 3) (uInit ⟨2 - 1, by omega⟩ j (Fin.last 1) q) ⬝ᵥ
            periodicBoundaryFlux2DX fSurfX uInit j q) -
        (fluxPotential (plasmaFluxX (4 / 3) (4 / 3) 1 1) (plasmaEntropyFluxX (4 / 3) (4 / 3) 1 1)
            (plasmaEntropyVar (4 / 3) (4 / 3)) (uInit ⟨0, by decide⟩ j 0 q) -
          plasmaEntropyVar (4 / 3) (4 / 3) (uInit ⟨0, by decide⟩ j 0 q) ⬝ᵥ
            periodicBoundaryFlux2DX fSurfX uInit j q) +
        ∑ r : Fin (2 - 1), interfaceEntropyProd (plasmaFluxX (4 / 3) (4 / 3) 1 1)
          (plasmaEntropyFluxX (4 / 3) (4 / 3) 1 1) (plasmaEntropyVar (4 / 3) (4 / 3)) fSurfX
          (uInit ⟨r.1, by omega⟩ j (Fin.last 1) q) (uInit ⟨r.1 + 1, by omega⟩ j 0 q))) < 0 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h01 := hx_term_nonpos 0 1
    have h10 := hx_term_nonpos 1 0
    have h11 := hx_term_nonpos 1 1
    linarith
  rw [hsrc0, add_zero]
  linarith

end ReconnectedFluxAndWitness

end Papers.arxiv_2310_09566
