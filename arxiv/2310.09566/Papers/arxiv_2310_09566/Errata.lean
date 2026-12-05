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

public import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor
public import PaperLib.NumericalAnalysis.SummationByParts.FluxDifferencing
public import Papers.arxiv_2310_09566.NumericalFluxes
public import Papers.arxiv_2310_09566.TimeSteppingAndTests

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Statement Discrepancies, Counterexamples, and Repairs (`arXiv:2310.09566v1`)

Genuine-carrier counterexamples and paired sharp repairs under standard Lean axioms for all seven
statement discrepancies (E1–E7) in Bhoriya, Biswas, Kumar, and Chandrashekhar (`arXiv:2310.09566v1`,
`main.tex`) under all standing physical hypotheses
(`\gamma_i, \gamma_e \in (1, 2]`, `\rho_\alpha > 0`, `p_\alpha > 0`, `|\mathbf{v}_\alpha| < 1`):
- **E1 (2D CFL time step)**: `erratum_E1_cfl2DLiteral_counterexample`,
  `erratum_E1_cfl2DRepaired_gll_bounds`.
- **E2 (Entropy-source pairing & discrete drift)**: `erratumE2State`,
  `erratum_E2_source_pairing_pos`, `erratum_E2_periodic_uniform_totalEntropy_increases`,
  `erratum_E2_periodic_uniform_totalEntropy_witness`.
- **E3 (Fluid strong-form nodal index)**: `literalElementFluidVolumeSum`,
  `repairedElementFluidVolumeSum`, `literalElementFluidVolumeSum_eq_zero`,
  `repairedElementFluidVolumeSum_linear_flux`, `erratum_E3_volumeSum_counterexample`.
- **E4 (Central Rusanov flux under average wave speed)**: `erratumE4PrimL`, `erratumE4PrimR`,
  `fluidMaxWaveSpeedX`, `fluidAvgWaveSpeedX`, `erratum_E4_fluidRusanov_avgSpeed_not_entropyStable`,
  `erratum_E4_plasmaRusanov_vs_llfEC_avgSpeed`.
- **E5 (Singular literal right-eigenvector matrix)**:
  `det_fluidPrimRightEigenvectorsXLiteral_eq_zero`, `fluidRightEigenvectorsXLiteral`,
  `plasmaRightEigenvectorsXLiteral`, `erratum_E5_rightEigenvectorsXLiteral_singular_counterexample`.
- **E6 (GEM reconnection initial data)**: `gemInitLiteralElectronPrim`, `gemInitLiteralBx`,
  `erratum_E6_gemLiteral_electronPressure_neg`, `erratum_E6_gemLiteral_tan_pole_in_domain`,
  `erratum_E6_gemRepaired_admissible_smooth_divFree`.
- **E7 (5-stage 4th-order SSP-RK weight truncation)**:
  `erratum_E7_sspRK4Step_not_steadyState_and_not_ssp`, `sspRK4StepNormalized`,
  `sspRK4StepNormalized_zero_rhs`, `sspRK4Step_sub_sspRK4StepNormalized`,
  `norm_sspRK4Step_sub_normalized`, `sspRK4StepNormalized_strong_stability`.
-/

public section

namespace Papers.arxiv_2310_09566

open NumericalAnalysis.DiscontinuousGalerkin NumericalAnalysis.SummationByParts
open scoped ContDiff Matrix Polynomial

/-! ### E1: Two-dimensional CFL time-step formula -/
section ErratumE1

private lemma gllRefNodes_one_sub : gllRefNodes 1 1 - gllRefNodes 1 0 = 2 := by
  rw [show gllRefNodes 1 1 = 1 from gllRefNodes_last le_rfl, gllRefNodes_zero]; norm_num

/-- On degree `k = 1` GLL subcell spacings with `\Delta x_0 = 1/10`, `\Delta y_0 = 1`,
`\gamma_i = \gamma_e = 4/3`, `\chi = \kappa = 1`, `\mathrm{CFL} = 0.15`, and `samplePlasmaCons`,
`cflTimeStep2DLiteral` violates `\Delta t \cdot \Lambda^x / \Delta^0 x \le \mathrm{CFL}`, whereas
`cflTimeStep2DRepaired` satisfies both directional subcell bounds. -/
theorem erratum_E1_cfl2DLiteral_counterexample :
    let ξStep := gllRefNodes 1 1 - gllRefNodes 1 0
    let ΔxSub : Fin 1 → ℝ := fun _ ↦ ξStep * (1 / 10)
    let ΔySub : Fin 1 → ℝ := fun _ ↦ ξStep * 1
    let U : Fin 1 → Fin 1 → Fin 2 → Fin 2 → Fin 18 → ℝ := fun _ _ _ _ ↦ samplePlasmaCons
    ξStep = 2 ∧ (∀ i j p q, U i j p q ∈ admissiblePlasmaConsSet (4 / 3) (4 / 3)) ∧
      (0.15 : ℝ) < cflTimeStep2DLiteral 1 (4 / 3) (4 / 3) 1 1 0.15 ΔxSub ΔySub U *
        plasmaMaxWaveSpeedX (4 / 3) (4 / 3) 1 1 (U 0 0 0 0) / ΔxSub 0 ∧
      cflTimeStep2DRepaired 1 (4 / 3) (4 / 3) 1 1 0.15 ΔxSub ΔySub U *
        plasmaMaxWaveSpeedX (4 / 3) (4 / 3) 1 1 (U 0 0 0 0) / ΔxSub 0 ≤ 0.15 ∧
      cflTimeStep2DRepaired 1 (4 / 3) (4 / 3) 1 1 0.15 ΔxSub ΔySub U *
        plasmaMaxWaveSpeedY (4 / 3) (4 / 3) 1 1 (U 0 0 0 0) / ΔySub 0 ≤ 0.15 := by
  intro ξStep ΔxSub ΔySub U; have hξ : ξStep = 2 := gllRefNodes_one_sub
  have hγ : (4 / 3 : ℝ) ∈ Set.Ioc 1 2 := by norm_num
  have hsx : plasmaMaxWaveSpeedX (4 / 3) (4 / 3) 1 1 samplePlasmaCons = 1 := by
    simpa using plasmaMaxWaveSpeedX_eq_of_admissible hγ hγ zero_lt_one zero_lt_one
      samplePlasmaCons_mem_admissiblePlasmaConsSet
  have hsy : plasmaMaxWaveSpeedY (4 / 3) (4 / 3) 1 1 samplePlasmaCons = 1 := by
    simpa using plasmaMaxWaveSpeedY_eq_of_admissible hγ hγ zero_lt_one zero_lt_one
      samplePlasmaCons_mem_admissiblePlasmaConsSet
  have hΔx : ∀ i, 0 < ΔxSub i := fun _ ↦ by dsimp only [ΔxSub]; rw [hξ]; norm_num
  have hΔy : ∀ j, 0 < ΔySub j := fun _ ↦ by dsimp only [ΔySub]; rw [hξ]; norm_num
  refine ⟨hξ, fun _ _ _ _ ↦ samplePlasmaCons_mem_admissiblePlasmaConsSet, ?_,
    cflTimeStep2DRepaired_cflX 1 (4 / 3) (4 / 3) 1 1 0.15 ΔxSub ΔySub U (by norm_num) hΔx hΔy
      0 0 0 0,
    cflTimeStep2DRepaired_cflY 1 (4 / 3) (4 / 3) 1 1 0.15 ΔxSub ΔySub U (by norm_num) hΔx hΔy
      0 0 0 0⟩
  have hinf : (11 / 5 : ℝ) ≤ Finset.univ.inf' Finset.univ_nonempty fun ij : Fin 1 × Fin 1 ↦
      ΔxSub ij.1 / plasmaCellMaxSpeedX (4 / 3) (4 / 3) 1 1 (Function.uncurry (U ij.1 ij.2)) +
      ΔySub ij.2 / plasmaCellMaxSpeedY (4 / 3) (4 / 3) 1 1 (Function.uncurry (U ij.1 ij.2)) :=
    Finset.le_inf' Finset.univ_nonempty _ fun ⟨i, j⟩ _ ↦ by
      fin_cases i; fin_cases j
      rw [show plasmaCellMaxSpeedX (4 / 3) (4 / 3) 1 1 (Function.uncurry (U 0 0)) = 1 from
          Finset.sup'_eq_of_forall Finset.univ_nonempty _ fun _ _ ↦ hsx,
        show plasmaCellMaxSpeedY (4 / 3) (4 / 3) 1 1 (Function.uncurry (U 0 0)) = 1 from
          Finset.sup'_eq_of_forall Finset.univ_nonempty _ fun _ _ ↦ hsy]
      dsimp only [ΔxSub, ΔySub]; rw [hξ]; norm_num
  rw [cflTimeStep2DLiteral_def, show plasmaMaxWaveSpeedX (4 / 3) (4 / 3) 1 1 (U 0 0 0 0) = 1
    from hsx, show ΔxSub 0 = 1 / 5 by dsimp only [ΔxSub]; rw [hξ]; norm_num]; linarith

/-- For `k ≥ 1`, positive mesh sizes, and `\mathrm{CFL} > 0`, `cflTimeStep2DRepaired` on GLL
subcell spacings is positive and satisfies both directional subcell CFL bounds everywhere. -/
theorem erratum_E1_cfl2DRepaired_gll_bounds {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {k : ℕ}
    (hk : 1 ≤ k) (γi γe χ κ CFL : ℝ) (Δx : Fin Nx → ℝ) (Δy : Fin Ny → ℝ)
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → Fin 18 → ℝ)
    (hCFL : 0 < CFL) (hΔx : ∀ i, 0 < Δx i) (hΔy : ∀ j, 0 < Δy j) :
    let ξStep := gllRefNodes k ⟨1, by omega⟩ - gllRefNodes k 0
    let ΔxSub : Fin Nx → ℝ := fun i ↦ ξStep * Δx i
    let ΔySub : Fin Ny → ℝ := fun j ↦ ξStep * Δy j
    0 < cflTimeStep2DRepaired k γi γe χ κ CFL ΔxSub ΔySub U ∧
      (∀ i j p q, cflTimeStep2DRepaired k γi γe χ κ CFL ΔxSub ΔySub U *
        plasmaMaxWaveSpeedX γi γe χ κ (U i j p q) / ΔxSub i ≤ CFL) ∧
      (∀ i j p q, cflTimeStep2DRepaired k γi γe χ κ CFL ΔxSub ΔySub U *
        plasmaMaxWaveSpeedY γi γe χ κ (U i j p q) / ΔySub j ≤ CFL) := by
  intro ξStep ΔxSub ΔySub
  have hξ : 0 < ξStep := sub_pos.mpr (strictMono_gllRefNodes hk (Fin.mk_lt_mk.mpr zero_lt_one))
  have hx : ∀ i, 0 < ΔxSub i := fun i ↦ mul_pos hξ (hΔx i)
  have hy : ∀ j, 0 < ΔySub j := fun j ↦ mul_pos hξ (hΔy j)
  exact ⟨cflTimeStep2DRepaired_pos k γi γe χ κ CFL ΔxSub ΔySub U hCFL hx hy,
    fun i j p q ↦ cflTimeStep2DRepaired_cflX k γi γe χ κ CFL ΔxSub ΔySub U hCFL.le hx hy i j p q,
    fun i j p q ↦ cflTimeStep2DRepaired_cflY k γi γe χ κ CFL ΔxSub ΔySub U hCFL.le hx hy i j p q⟩

end ErratumE1

/-! ### E2: Entropy-source orthogonality and discrete total-entropy drift -/
section ErratumE2

/-- Opposite-charge, zero-cleaning-potential admissible two-fluid plasma state with counter-
streaming relativistic species `(1, \pm 3/5, 0, 0, 1)` and electric field `E_x = -1`. -/
noncomputable def erratumE2State : Fin 18 → ℝ :=
  fin18OfBlocks (fluidConsOfPrim (4 / 3) ![1, 3 / 5, 0, 0, 1])
    (fluidConsOfPrim (4 / 3) ![1, -(3 / 5), 0, 0, 1]) ![0, 0, 0, -1, 0, 0, 0, 0]
lemma erratumE2State_def : erratumE2State =
    fin18OfBlocks (fluidConsOfPrim (4 / 3) ![1, 3 / 5, 0, 0, 1])
      (fluidConsOfPrim (4 / 3) ![1, -(3 / 5), 0, 0, 1]) ![0, 0, 0, -1, 0, 0, 0, 0] := by rfl
@[simp, grind =] lemma erratumE2State_apply (k : Fin 18) : erratumE2State k =
    fin18OfBlocks (fluidConsOfPrim (4 / 3) ![1, 3 / 5, 0, 0, 1])
      (fluidConsOfPrim (4 / 3) ![1, -(3 / 5), 0, 0, 1]) ![0, 0, 0, -1, 0, 0, 0, 0] k := by rfl

private lemma admissibleFluidPrim_erratumE2_pair :
    AdmissibleFluidPrim ![1, 3 / 5, 0, 0, 1] ∧ AdmissibleFluidPrim ![1, -(3 / 5), 0, 0, 1] := by
  constructor <;> (rw [admissibleFluidPrim_iff, fluidVelSq_apply]; norm_num)

/-- Physical admissibility `erratumE2State ∈ admissiblePlasmaConsSet (4/3) (4/3)`. -/
theorem erratumE2State_mem_admissiblePlasmaConsSet :
    erratumE2State ∈ admissiblePlasmaConsSet (4 / 3) (4 / 3) := by
  rw [erratumE2State_def, mem_admissiblePlasmaConsSet, fluidIonBlock_fin18OfBlocks,
    fluidElectronBlock_fin18OfBlocks]
  exact ⟨⟨_, admissibleFluidPrim_erratumE2_pair.1, rfl⟩,
    ⟨_, admissibleFluidPrim_erratumE2_pair.2, rfl⟩⟩

/-- With opposite charges `r_i = 1, r_e = -1` and vanishing cleaning potentials `\phi = \psi = 0`,
the total entropy-source pairing equals `3 / 2 > 0`, whereas the fluid-only pairing is `0`. -/
theorem erratum_E2_source_pairing_pos :
    maxwellBlock erratumE2State 6 = 0 ∧ maxwellBlock erratumE2State 7 = 0 ∧
      plasmaEntropyVar (4 / 3) (4 / 3) erratumE2State ⬝ᵥ
        plasmaSource (4 / 3) (4 / 3) 1 (-1) 1 erratumE2State = 3 / 2 ∧
      0 < plasmaEntropyVar (4 / 3) (4 / 3) erratumE2State ⬝ᵥ
        plasmaSource (4 / 3) (4 / 3) 1 (-1) 1 erratumE2State ∧
      plasmaEntropyVar (4 / 3) (4 / 3) erratumE2State ⬝ᵥ
        plasmaSource (4 / 3) (4 / 3) 1 (-1) 1 erratumE2State ≠ 0 ∧
      plasmaFluidEntropyVar (4 / 3) (4 / 3) erratumE2State ⬝ᵥ
        plasmaSource (4 / 3) (4 / 3) 1 (-1) 1 erratumE2State = 0 := by
  have hγ : (4 / 3 : ℝ) ∈ Set.Ioc 1 2 := by norm_num
  obtain ⟨hWi, hWe⟩ := admissibleFluidPrim_erratumE2_pair
  have hΓi : lorentzFactor ![1, 3 / 5, 0, 0, 1] = 5 / 4 := by
    simpa [sampleFluidPrim_def] using lorentzFactor_sampleFluidPrim
  have hΓe : lorentzFactor ![1, -(3 / 5), 0, 0, 1] = 5 / 4 := by
    rw [← hΓi, lorentzFactor_apply, lorentzFactor_apply, fluidVelSq_apply, fluidVelSq_apply]
    norm_num
  have hdot : plasmaEntropyVar (4 / 3) (4 / 3) erratumE2State ⬝ᵥ
      plasmaSource (4 / 3) (4 / 3) 1 (-1) 1 erratumE2State = 3 / 2 := by
    rw [dotProduct_plasmaEntropyVar_plasmaSource_eq, erratumE2State_def,
      fluidIonBlock_fin18OfBlocks, fluidElectronBlock_fin18OfBlocks, maxwellBlock_fin18OfBlocks,
      fluidPrimOfCons_fluidConsOfPrim hγ hWi, fluidPrimOfCons_fluidConsOfPrim hγ hWe,
      currentDensity_zero, currentDensity_one, currentDensity_two, chargeDensity_apply, hΓi, hΓe]
    norm_num
  exact ⟨by simp [erratumE2State_def], by simp [erratumE2State_def], hdot, by linarith,
    by linarith,
    dotProduct_plasmaFluidEntropyVar_plasmaSource_eq_zero (4 / 3) (4 / 3) 1 (-1) 1 erratumE2State⟩

private lemma isFSBPOperator_unitCell_gll_one :
    IsFSBPOperator (polySubmodule 1) ((1 / 2 : ℝ) • gllRefNodes 1)
      ((1 / 2 : ℝ) • gllRefWeights 1) ((2 : ℝ) • gllDiffMatrix 1) := by
  have hstiff : stiffnessMatrix ((1 / 2 : ℝ) • gllRefWeights 1) ((2 : ℝ) • gllDiffMatrix 1) =
      stiffnessMatrix (gllRefWeights 1) (gllDiffMatrix 1) := by
    ext i j; simp only [stiffnessMatrix_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]; ring
  refine ⟨?_, fun i ↦ mul_pos (by norm_num) (gllRefWeights_pos le_rfl i),
    hstiff ▸ gll_sbp_identity le_rfl⟩
  intro u hu; obtain ⟨p, hp, rfl⟩ := (mem_polySubmodule_iff 1 u).mp hu
  let q : ℝ[X] := p.comp (Polynomial.C (1 / 2 : ℝ) * Polynomial.X)
  have hlin : (Polynomial.C (1 / 2 : ℝ) * Polynomial.X).natDegree ≤ 1 :=
    Polynomial.natDegree_mul_le.trans (by simp)
  have hq : q.natDegree ≤ 1 :=
    Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left p.natDegree hlin).trans (by omega))
  rw [show nodalEval ((1 / 2 : ℝ) • gllRefNodes 1) (fun t ↦ p.eval t) =
      fun j ↦ q.eval (gllRefNodes 1 j) by ext j; simp [nodalEval_apply, q, Polynomial.eval_comp],
    Matrix.smul_mulVec, gllDiffMatrix_mulVec_eval_poly hq]
  ext i; rw [Pi.smul_apply, smul_eq_mul, nodalDeriv_apply,
    (p.hasDerivAt (((1 / 2 : ℝ) • gllRefNodes 1) i)).deriv]
  simp [q, Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_comp]

/-- On a periodic `k = 1` GLL cell of width `\Delta x = 1`, any semi-discrete solution passing
through uniform state `erratumE2State` has strictly positive total-entropy rate `3 / 2 > 0` and
zero fluid-only entropy rate. -/
theorem erratum_E2_periodic_uniform_totalEntropy_increases
    (fSurf : Fin 18 → ℝ) {u : ℝ → Fin 2 → Fin 18 → ℝ} (hu0 : u 0 = fun _ ↦ erratumE2State)
    (hode : ∀ j : Fin 2, HasDerivAt (fun τ ↦ u τ j)
      (fluxDiffRHS ((1 / 2 : ℝ) • gllRefWeights 1) ((2 : ℝ) • gllDiffMatrix 1)
        (plasmaFluxX (4 / 3) (4 / 3) 1 1) (plasmaECFluxX (4 / 3) (4 / 3) 1 1) fSurf fSurf
        (u 0) j + plasmaSource (4 / 3) (4 / 3) 1 (-1) 1 (u 0 j)) 0) :
    let p := (1 / 2 : ℝ) • gllRefWeights 1
    HasDerivAt (fun τ ↦ discreteEntropy p (plasmaEntropy (4 / 3) (4 / 3)) (u τ)) (3 / 2) 0 ∧
      0 < deriv (fun τ ↦ discreteEntropy p (plasmaEntropy (4 / 3) (4 / 3)) (u τ)) 0 ∧
      HasDerivAt (fun τ ↦ discreteEntropy p (plasmaFluidEntropy (4 / 3) (4 / 3)) (u τ)) 0 0 ∧
      deriv (fun τ ↦ discreteEntropy p (plasmaFluidEntropy (4 / 3) (4 / 3)) (u τ)) 0 = 0 := by
  intro p; have hγ : (4 / 3 : ℝ) ∈ Set.Ioc 1 2 := by norm_num
  have hu_adm : ∀ i : Fin 2, u 0 i ∈ admissiblePlasmaConsSet (4 / 3) (4 / 3) := fun i ↦
    hu0 ▸ erratumE2State_mem_admissiblePlasmaConsSet
  have hp_sum : ∑ i : Fin 2, ((1 / 2 : ℝ) • gllRefWeights 1) i = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_gllRefWeights le_rfl]; norm_num
  have htot : HasDerivAt (fun τ ↦ discreteEntropy p (plasmaEntropy (4 / 3) (4 / 3)) (u τ))
      (3 / 2) 0 := (hasDerivAt_discreteEntropy_fluxDiff_withSource (by decide : 2 ≤ 2)
    isFSBPOperator_unitCell_gll_one (const_mem_polySubmodule 1 1)
    (isEntropyConservativeFlux_plasmaECFluxX hγ hγ 1 1) hu_adm hode
    (fun i ↦ (hasFDerivAt_plasmaEntropy hγ hγ (hu_adm i)).differentiableAt)
    (fun i v ↦ fderiv_plasmaEntropy hγ hγ (hu_adm i) v)).congr_deriv (by
      simp only [hu0, sub_self, zero_add, erratum_E2_source_pairing_pos.2.2.1, ← Finset.sum_mul]
      rw [hp_sum, one_mul])
  have hfl : HasDerivAt (fun τ ↦ discreteEntropy p (plasmaFluidEntropy (4 / 3) (4 / 3)) (u τ))
      0 0 := (hasDerivAt_discreteEntropy_fluxDiff_withSource (by decide : 2 ≤ 2)
    isFSBPOperator_unitCell_gll_one (const_mem_polySubmodule 1 1)
    (isEntropyConservativeFlux_plasmaECFluxX_fluidOnly hγ hγ 1 1) hu_adm hode
    (fun i ↦ (hasFDerivAt_plasmaFluidEntropy hγ hγ (hu_adm i)).differentiableAt)
    (fun i v ↦ by
      rw [(hasFDerivAt_plasmaFluidEntropy hγ hγ (hu_adm i)).fderiv, dotProductCLM_apply])
    ).congr_deriv (by
      simp only [hu0, sub_self, zero_add, dotProduct_plasmaFluidEntropyVar_plasmaSource_eq_zero,
        mul_zero, Finset.sum_const_zero])
  exact ⟨htot, by rw [htot.deriv]; norm_num, hfl, hfl.deriv⟩

/-- Concrete trajectory witness satisfying `erratum_E2_periodic_uniform_totalEntropy_increases`
under periodic LLF interface flux `plasmaLLFECFluxX`. -/
theorem erratum_E2_periodic_uniform_totalEntropy_witness (α : (Fin 18 → ℝ) → (Fin 18 → ℝ) → ℝ) :
    let p := (1 / 2 : ℝ) • gllRefWeights 1
    let fSurf := plasmaLLFECFluxX (4 / 3) (4 / 3) 1 1 α erratumE2State erratumE2State
    let u : ℝ → Fin 2 → Fin 18 → ℝ :=
      fun τ _ ↦ erratumE2State + τ • plasmaSource (4 / 3) (4 / 3) 1 (-1) 1 erratumE2State
    (∀ j : Fin 2, HasDerivAt (fun τ ↦ u τ j)
      (fluxDiffRHS p ((2 : ℝ) • gllDiffMatrix 1) (plasmaFluxX (4 / 3) (4 / 3) 1 1)
        (plasmaECFluxX (4 / 3) (4 / 3) 1 1) fSurf fSurf (u 0) j +
        plasmaSource (4 / 3) (4 / 3) 1 (-1) 1 (u 0 j)) 0) ∧
      deriv (fun τ ↦ discreteEntropy p (plasmaEntropy (4 / 3) (4 / 3)) (u τ)) 0 = 3 / 2 ∧
      deriv (fun τ ↦ discreteEntropy p (plasmaFluidEntropy (4 / 3) (4 / 3)) (u τ)) 0 = 0 := by
  intro p fSurf u; have hγ : (4 / 3 : ℝ) ∈ Set.Ioc 1 2 := by norm_num
  have hu0 : u 0 = fun _ ↦ erratumE2State := by ext j c; simp [u]
  have hfSurf : fSurf = plasmaFluxX (4 / 3) (4 / 3) 1 1 erratumE2State :=
    (isConsistentFlux_plasmaLLFECFluxX hγ hγ 1 1 α).apply erratumE2State_mem_admissiblePlasmaConsSet
  have hrhs : ∀ j : Fin 2, fluxDiffRHS p ((2 : ℝ) • gllDiffMatrix 1)
      (plasmaFluxX (4 / 3) (4 / 3) 1 1) (plasmaECFluxX (4 / 3) (4 / 3) 1 1) fSurf fSurf
      (u 0) j = 0 := fun j ↦ by
    rw [hu0, fluxDiffRHS_apply]
    have hvol : fluxDiffVolume ((2 : ℝ) • gllDiffMatrix 1) (plasmaECFluxX (4 / 3) (4 / 3) 1 1)
        (fun _ ↦ erratumE2State) j = 0 := by
      ext c; rw [fluxDiffVolume_apply, Pi.zero_apply, Finset.sum_apply, Fin.sum_univ_two]
      simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
      have h0 : gllDiffMatrix 1 j 0 + gllDiffMatrix 1 j 1 = 0 := by
        simpa [Fin.sum_univ_two] using sum_gllDiffMatrix_row 1 j
      linear_combination 4 * plasmaECFluxX (4 / 3) (4 / 3) 1 1 erratumE2State erratumE2State c * h0
    have hbdy : boundaryPenalty p (plasmaFluxX (4 / 3) (4 / 3) 1 1) fSurf fSurf
        (fun _ ↦ erratumE2State) j = 0 := by
      fin_cases j
      · simpa [hfSurf] using boundaryPenalty_zero (by decide : 2 ≤ 2) p
          (plasmaFluxX (4 / 3) (4 / 3) 1 1) fSurf fSurf (fun _ ↦ erratumE2State)
      · simpa [hfSurf] using boundaryPenalty_last (by decide : 2 ≤ 2) p
          (plasmaFluxX (4 / 3) (4 / 3) 1 1) fSurf fSurf (fun _ ↦ erratumE2State)
    rw [hvol, hbdy, neg_zero, add_zero]
  have hode : ∀ j : Fin 2, HasDerivAt (fun τ ↦ u τ j)
      (fluxDiffRHS p ((2 : ℝ) • gllDiffMatrix 1) (plasmaFluxX (4 / 3) (4 / 3) 1 1)
        (plasmaECFluxX (4 / 3) (4 / 3) 1 1) fSurf fSurf (u 0) j +
        plasmaSource (4 / 3) (4 / 3) 1 (-1) 1 (u 0 j)) 0 := fun j ↦ by
    rw [hrhs j, zero_add, hu0]
    exact (((hasDerivAt_id (0 : ℝ)).smul_const
      (plasmaSource (4 / 3) (4 / 3) 1 (-1) 1 erratumE2State)).const_add
      erratumE2State).congr_deriv (by simp)
  have hinc := erratum_E2_periodic_uniform_totalEntropy_increases fSurf hu0 hode
  exact ⟨hode, hinc.1.deriv, hinc.2.2.2⟩

end ErratumE2

/-! ### E3: Nodal index typo in blockwise strong-form fluid scheme -/
section ErratumE3

/-- Literal strong-form fluid volume sum `\sum_{m=0}^k D_{jm} \mathbf{f}^x_{\alpha,j}` with fixed
nodal flux index `j`. -/
noncomputable def literalElementFluidVolumeSum (k : ℕ) (fα : Fin (k + 1) → Fin 5 → ℝ)
    (j : Fin (k + 1)) : Fin 5 → ℝ := ∑ m : Fin (k + 1), gllDiffMatrix k j m • fα j
lemma literalElementFluidVolumeSum_def : literalElementFluidVolumeSum =
    fun k fα j ↦ ∑ m : Fin (k + 1), gllDiffMatrix k j m • fα j := by rfl
@[simp, grind =] lemma literalElementFluidVolumeSum_apply (k : ℕ) (fα : Fin (k + 1) → Fin 5 → ℝ)
    (j : Fin (k + 1)) (c : Fin 5) :
    literalElementFluidVolumeSum k fα j c = ∑ m : Fin (k + 1), gllDiffMatrix k j m * fα j c := by
  simp [literalElementFluidVolumeSum_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Repaired strong-form fluid volume sum `\sum_{m=0}^k D_{jm} \mathbf{f}^x_{\alpha,m}` summing
across nodal flux index `m`. -/
noncomputable def repairedElementFluidVolumeSum (k : ℕ) (fα : Fin (k + 1) → Fin 5 → ℝ)
    (j : Fin (k + 1)) : Fin 5 → ℝ := ∑ m : Fin (k + 1), gllDiffMatrix k j m • fα m
lemma repairedElementFluidVolumeSum_def : repairedElementFluidVolumeSum =
    fun k fα j ↦ ∑ m : Fin (k + 1), gllDiffMatrix k j m • fα m := by rfl
@[simp, grind =] lemma repairedElementFluidVolumeSum_apply (k : ℕ) (fα : Fin (k + 1) → Fin 5 → ℝ)
    (j : Fin (k + 1)) (c : Fin 5) :
    repairedElementFluidVolumeSum k fα j c = ∑ m : Fin (k + 1), gllDiffMatrix k j m * fα m c := by
  simp [repairedElementFluidVolumeSum_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- `literalElementFluidVolumeSum` vanishes identically for all `k`, `fα`, and `j`. -/
theorem literalElementFluidVolumeSum_eq_zero (k : ℕ) (fα : Fin (k + 1) → Fin 5 → ℝ)
    (j : Fin (k + 1)) : literalElementFluidVolumeSum k fα j = 0 := by
  ext c; rw [literalElementFluidVolumeSum_apply, Pi.zero_apply, ← Finset.sum_mul,
    sum_gllDiffMatrix_row, zero_mul]

/-- For `k ≥ 1`, `repairedElementFluidVolumeSum` differentiates affine nodal flux profiles
`fα m c = a c + b c * gllRefNodes k m` to `b` exactly. -/
theorem repairedElementFluidVolumeSum_linear_flux {k : ℕ} (hk : 1 ≤ k) (a b : Fin 5 → ℝ)
    (j : Fin (k + 1)) :
    repairedElementFluidVolumeSum k (fun m c ↦ a c + b c * gllRefNodes k m) j = b := by
  ext c; rw [repairedElementFluidVolumeSum_apply]
  let p : ℝ[X] := Polynomial.C (a c) + Polynomial.C (b c) * Polynomial.X
  have hp : p.natDegree ≤ k := (Polynomial.natDegree_add_le _ _).trans
    (max_le (by simp) ((Polynomial.natDegree_mul_le.trans (by simp)).trans hk))
  simpa [p, Matrix.mulVec, dotProduct] using congrFun (gllDiffMatrix_mulVec_eval_poly hp) j

/-- On `k = 1` with two admissible states, `literalElementFluidVolumeSum` collapses to `0` while
`repairedElementFluidVolumeSum` evaluates to `-3 / 8` in component `0`. -/
theorem erratum_E3_volumeSum_counterexample :
    let U : Fin 2 → Fin 18 → ℝ := ![samplePlasmaCons,
      fin18OfBlocks (fluidConsOfPrim (4 / 3) ![2, 0, 0, 0, 2])
        (fluidConsOfPrim (4 / 3) ![2, 0, 0, 0, 2]) 0]
    let fIon : Fin 2 → Fin 5 → ℝ := fun m ↦ fluidFluxX (4 / 3) (fluidIonBlock (U m))
    (∀ m : Fin 2, U m ∈ admissiblePlasmaConsSet (4 / 3) (4 / 3)) ∧
      literalElementFluidVolumeSum 1 fIon 0 = 0 ∧
      repairedElementFluidVolumeSum 1 fIon 0 0 = -(3 / 8) ∧
      literalElementFluidVolumeSum 1 fIon 0 ≠ repairedElementFluidVolumeSum 1 fIon 0 := by
  intro U fIon; have hγ : (4 / 3 : ℝ) ∈ Set.Ioc 1 2 := by norm_num
  have hW2 : AdmissibleFluidPrim ![2, 0, 0, 0, 2] := by
    rw [admissibleFluidPrim_iff, fluidVelSq_apply]; norm_num
  have hU_adm : ∀ m : Fin 2, U m ∈ admissiblePlasmaConsSet (4 / 3) (4 / 3) := fun m ↦ by
    fin_cases m
    · exact samplePlasmaCons_mem_admissiblePlasmaConsSet
    · change fin18OfBlocks (fluidConsOfPrim (4 / 3) ![2, 0, 0, 0, 2])
          (fluidConsOfPrim (4 / 3) ![2, 0, 0, 0, 2]) 0 ∈ admissiblePlasmaConsSet (4 / 3) (4 / 3)
      rw [mem_admissiblePlasmaConsSet, fluidIonBlock_fin18OfBlocks,
        fluidElectronBlock_fin18OfBlocks]
      exact ⟨⟨_, hW2, rfl⟩, ⟨_, hW2, rfl⟩⟩
  have hf0 : fIon 0 0 = 3 / 4 := by
    change fluidFluxX (4 / 3) (fluidIonBlock samplePlasmaCons) 0 = 3 / 4
    rw [samplePlasmaCons_def, fluidIonBlock_fin18OfBlocks,
      fluidFluxX_fluidConsOfPrim hγ admissibleFluidPrim_sampleFluidPrim, fluidFluxPrimX_zero,
      fluidConsOfPrim_zero, sampleFluidPrim_zero, sampleFluidPrim_one,
      lorentzFactor_sampleFluidPrim]; norm_num
  have hf1 : fIon 1 0 = 0 := by
    change fluidFluxX (4 / 3) (fluidIonBlock (fin18OfBlocks
      (fluidConsOfPrim (4 / 3) ![2, 0, 0, 0, 2])
      (fluidConsOfPrim (4 / 3) ![2, 0, 0, 0, 2]) 0)) 0 = 0
    rw [fluidIonBlock_fin18OfBlocks, fluidFluxX_fluidConsOfPrim hγ hW2, fluidFluxPrimX_zero]
    norm_num
  have haff : ∀ m : Fin 2, fIon m 0 = 3 / 8 + -(3 / 8) * gllRefNodes 1 m := fun m ↦ by
    fin_cases m
    · simp only [Fin.zero_eta, hf0, gllRefNodes_zero]; norm_num
    · simp only [Fin.mk_one, hf1, show gllRefNodes 1 1 = 1 from gllRefNodes_last le_rfl]; norm_num
  have hrep : repairedElementFluidVolumeSum 1 fIon 0 0 = -(3 / 8) := by
    simpa [repairedElementFluidVolumeSum_apply, haff] using congrFun
      (repairedElementFluidVolumeSum_linear_flux le_rfl (fun _ ↦ (3 / 8 : ℝ))
        (fun _ ↦ -(3 / 8 : ℝ)) 0) 0
  refine ⟨hU_adm, literalElementFluidVolumeSum_eq_zero 1 fIon 0, hrep, fun heq ↦ ?_⟩
  have h0 := congrFun heq 0
  rw [literalElementFluidVolumeSum_eq_zero, Pi.zero_apply, hrep] at h0; norm_num at h0

end ErratumE3

/-! ### E4: Central Rusanov / LLF flux under average wave speed -/
section ErratumE4

/-- Left admissible primitive fluid state `(1/512, 0, 0, 0, 1/4096)` at `\gamma = 4/3`. -/
noncomputable def erratumE4PrimL : Fin 5 → ℝ := ![1 / 512, 0, 0, 0, 1 / 4096]
lemma erratumE4PrimL_def : erratumE4PrimL = ![1 / 512, 0, 0, 0, 1 / 4096] := by rfl
@[simp, grind =] lemma erratumE4PrimL_apply (k : Fin 5) :
    erratumE4PrimL k = ![1 / 512, 0, 0, 0, 1 / 4096] k := by rfl

/-- Right admissible primitive fluid state `(27/64, 4/5, 0, 0, 81/256)` at `\gamma = 4/3`. -/
noncomputable def erratumE4PrimR : Fin 5 → ℝ := ![27 / 64, 4 / 5, 0, 0, 81 / 256]
lemma erratumE4PrimR_def : erratumE4PrimR = ![27 / 64, 4 / 5, 0, 0, 81 / 256] := by rfl
@[simp, grind =] lemma erratumE4PrimR_apply (k : Fin 5) :
    erratumE4PrimR k = ![27 / 64, 4 / 5, 0, 0, 81 / 256] k := by rfl

/-- Maximum `x`-directional fluid eigenvalue magnitude `\max_k |\lambda_{\alpha,k}^x(U)|`. -/
noncomputable def fluidMaxWaveSpeedX (γ : ℝ) (U : Fin 5 → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin 5 ↦ |fluidEigvalsX γ (fluidPrimOfCons γ U) k|
lemma fluidMaxWaveSpeedX_def : fluidMaxWaveSpeedX = fun γ U ↦
    Finset.univ.sup' Finset.univ_nonempty
      fun k : Fin 5 ↦ |fluidEigvalsX γ (fluidPrimOfCons γ U) k| := by rfl
@[simp, grind =] lemma fluidMaxWaveSpeedX_apply (γ : ℝ) (U : Fin 5 → ℝ) :
    fluidMaxWaveSpeedX γ U = Finset.univ.sup' Finset.univ_nonempty
      fun k : Fin 5 ↦ |fluidEigvalsX γ (fluidPrimOfCons γ U) k| := by rfl

/-- Arithmetic-average `x`-directional fluid wave speed across conservative states `(UL, UR)`. -/
noncomputable def fluidAvgWaveSpeedX (γ : ℝ) (UL UR : Fin 5 → ℝ) : ℝ :=
  (fluidMaxWaveSpeedX γ UL + fluidMaxWaveSpeedX γ UR) / 2
lemma fluidAvgWaveSpeedX_def : fluidAvgWaveSpeedX =
    fun γ UL UR ↦ (fluidMaxWaveSpeedX γ UL + fluidMaxWaveSpeedX γ UR) / 2 := by rfl
@[simp, grind =] lemma fluidAvgWaveSpeedX_apply (γ : ℝ) (UL UR : Fin 5 → ℝ) :
    fluidAvgWaveSpeedX γ UL UR = (fluidMaxWaveSpeedX γ UL + fluidMaxWaveSpeedX γ UR) / 2 := by rfl

private lemma cube_rpow_neg_four_thirds {a : ℝ} (ha : 0 ≤ a) :
    (a ^ (3 : ℕ)) ^ (-(4 / 3 : ℝ)) = (a ^ (4 : ℕ))⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, show ((3 : ℕ) : ℝ) * -(4 / 3) = -4 by norm_num,
    Real.rpow_neg ha, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma erratumE4_props :
    AdmissibleFluidPrim erratumE4PrimL ∧ AdmissibleFluidPrim erratumE4PrimR ∧
      fluidSpecificEntropy (4 / 3) erratumE4PrimL = 0 ∧
      fluidSpecificEntropy (4 / 3) erratumE4PrimR = 0 ∧
      lorentzFactor erratumE4PrimL = 1 ∧ lorentzFactor erratumE4PrimR = 5 / 3 ∧
      fluidMaxWaveSpeedX (4 / 3) (fluidConsOfPrim (4 / 3) erratumE4PrimL) = 1 / 3 ∧
      fluidMaxWaveSpeedX (4 / 3) (fluidConsOfPrim (4 / 3) erratumE4PrimR) = 13 / 14 := by
  have hγ : (4 / 3 : ℝ) ∈ Set.Ioc 1 2 := by norm_num
  have hWL : AdmissibleFluidPrim erratumE4PrimL := by
    rw [admissibleFluidPrim_iff, fluidVelSq_apply]; norm_num
  have hWR : AdmissibleFluidPrim erratumE4PrimR := by
    rw [admissibleFluidPrim_iff, fluidVelSq_apply]; norm_num
  have hsL : fluidSpecificEntropy (4 / 3) erratumE4PrimL = 0 := by
    rw [fluidSpecificEntropy_apply, show erratumE4PrimL 0 = (1 / 8 : ℝ) ^ (3 : ℕ) by simp; norm_num,
      cube_rpow_neg_four_thirds (by norm_num)]; simp; norm_num
  have hsR : fluidSpecificEntropy (4 / 3) erratumE4PrimR = 0 := by
    rw [fluidSpecificEntropy_apply, show erratumE4PrimR 0 = (3 / 4 : ℝ) ^ (3 : ℕ) by simp; norm_num,
      cube_rpow_neg_four_thirds (by norm_num)]; simp; norm_num
  have hs4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs9 : Real.sqrt (9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs25 : Real.sqrt (25 : ℝ) = 5 := by
    rw [show (25 : ℝ) = (5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmL : fluidMaxWaveSpeedX (4 / 3) (fluidConsOfPrim (4 / 3) erratumE4PrimL) = 1 / 3 := by
    rw [fluidMaxWaveSpeedX_apply, fluidPrimOfCons_fluidConsOfPrim hγ hWL]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_)
      ((le_of_eq ?_).trans (Finset.le_sup'
        (fun k : Fin 5 ↦ |fluidEigvalsX (4 / 3) erratumE4PrimL k|) (Finset.mem_univ 4)))
    · fin_cases k <;> simp [fluidEigvalsX_zero, fluidEigvalsX_one, fluidEigvalsX_two,
        fluidEigvalsX_three, fluidEigvalsX_four] <;> norm_num [hs9]
    · simp [fluidEigvalsX_four]; norm_num [hs9]
  have hmR : fluidMaxWaveSpeedX (4 / 3) (fluidConsOfPrim (4 / 3) erratumE4PrimR) = 13 / 14 := by
    rw [fluidMaxWaveSpeedX_apply, fluidPrimOfCons_fluidConsOfPrim hγ hWR]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_)
      ((le_of_eq ?_).trans (Finset.le_sup'
        (fun k : Fin 5 ↦ |fluidEigvalsX (4 / 3) erratumE4PrimR k|) (Finset.mem_univ 4)))
    · fin_cases k <;> simp [fluidEigvalsX_zero, fluidEigvalsX_one, fluidEigvalsX_two,
        fluidEigvalsX_three, fluidEigvalsX_four] <;> norm_num [hs4, hs9, hs25]
    · simp [fluidEigvalsX_four]; norm_num [hs4, hs9, hs25]
  exact ⟨hWL, hWR, hsL, hsR, by simp, by simp; norm_num [hs9, hs25], hmL, hmR⟩

/-- Central fluid Rusanov flux `fluidRusanovFluxX` under exact average fluid wave speed `53 / 84`
violates Tadmor's entropy-stability inequality by `+4262371 / 1548288 > 0` at `\gamma = 4/3`. -/
theorem erratum_E4_fluidRusanov_avgSpeed_not_entropyStable :
    let UL := fluidConsOfPrim (4 / 3) erratumE4PrimL
    let UR := fluidConsOfPrim (4 / 3) erratumE4PrimR
    erratumE4PrimL ∈ admissibleFluidPrimSet ∧ erratumE4PrimR ∈ admissibleFluidPrimSet ∧
      fluidMaxWaveSpeedX (4 / 3) UL = 1 / 3 ∧ fluidMaxWaveSpeedX (4 / 3) UR = 13 / 14 ∧
      fluidAvgWaveSpeedX (4 / 3) UL UR = 53 / 84 ∧
      (fluidEntropyVar (4 / 3) UR - fluidEntropyVar (4 / 3) UL) ⬝ᵥ
          fluidRusanovFluxX (4 / 3) (fluidAvgWaveSpeedX (4 / 3)) UL UR -
        (fluidEntropyPotentialX (4 / 3) UR - fluidEntropyPotentialX (4 / 3) UL) =
          4262371 / 1548288 ∧
      ¬ IsEntropyStableFlux (admissibleFluidConsSet (4 / 3)) (fluidFluxX (4 / 3))
        (fluidEntropyFluxX (4 / 3)) (fluidEntropyVar (4 / 3))
        (fluidRusanovFluxX (4 / 3) (fluidAvgWaveSpeedX (4 / 3))) := by
  intro UL UR; have hγ : (4 / 3 : ℝ) ∈ Set.Ioc 1 2 := by norm_num
  obtain ⟨hWL, hWR, hsL, hsR, hΓL, hΓR, hmL, hmR⟩ := erratumE4_props
  have havg : fluidAvgWaveSpeedX (4 / 3) UL UR = 53 / 84 := by
    rw [fluidAvgWaveSpeedX_apply, hmL, hmR]; norm_num
  have hUL : UL ∈ admissibleFluidConsSet (4 / 3) := ⟨erratumE4PrimL, hWL, rfl⟩
  have hUR : UR ∈ admissibleFluidConsSet (4 / 3) := ⟨erratumE4PrimR, hWR, rfl⟩
  have hres : (fluidEntropyVar (4 / 3) UR - fluidEntropyVar (4 / 3) UL) ⬝ᵥ
      fluidRusanovFluxX (4 / 3) (fluidAvgWaveSpeedX (4 / 3)) UL UR -
      (fluidEntropyPotentialX (4 / 3) UR - fluidEntropyPotentialX (4 / 3) UL) =
      4262371 / 1548288 := by
    rw [fluidRusanovFluxX_apply, havg, fluidFluxX_fluidConsOfPrim hγ hWL,
      fluidFluxX_fluidConsOfPrim hγ hWR, fluidEntropyVar_fluidConsOfPrim hγ hWL,
      fluidEntropyVar_fluidConsOfPrim hγ hWR, fluidEntropyPotentialX_fluidConsOfPrim hγ hWL,
      fluidEntropyPotentialX_fluidConsOfPrim hγ hWR, dotProduct, Fin.sum_univ_five]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fluidEntropyVarPrim_zero,
      fluidEntropyVarPrim_one, fluidEntropyVarPrim_two, fluidEntropyVarPrim_three,
      fluidEntropyVarPrim_four, fluidFluxPrimX_zero, fluidFluxPrimX_one, fluidFluxPrimX_two,
      fluidFluxPrimX_three, fluidFluxPrimX_four, fluidEntropyPotentialPrimX_apply, UL, UR,
      fluidConsOfPrim_zero, fluidConsOfPrim_one, fluidConsOfPrim_two, fluidConsOfPrim_three,
      fluidConsOfPrim_four, fluidEnthalpy_apply, fluidAdiabaticRatio_apply, hsL, hsR, hΓL, hΓR,
      erratumE4PrimL_apply, erratumE4PrimR_apply]; norm_num
  refine ⟨hWL, hWR, hmL, hmR, havg, hres, fun hES ↦ ?_⟩
  have hineq := hES.entropy_ineq hUL hUR
  rw [← fluidEntropyPotentialX_eq_fluxPotential hγ.1 hUL,
    ← fluidEntropyPotentialX_eq_fluxPotential hγ.1 hUR] at hineq; linarith

/-- On 18-component admissible states under ion-block average wave speed `αIonAvg` (`53/84`),
`plasmaRusanovFluxX` fails `IsEntropyStableFlux` (`+4262371 / 1548288 > 0`), whereas the EC-based
LLF flux `plasmaLLFECFluxX` satisfies `IsEntropyStableFlux` for the identical wave speed. -/
theorem erratum_E4_plasmaRusanov_vs_llfEC_avgSpeed (χ κ : ℝ) :
    let αIonAvg : (Fin 18 → ℝ) → (Fin 18 → ℝ) → ℝ :=
      fun uL uR ↦ fluidAvgWaveSpeedX (4 / 3) (fluidIonBlock uL) (fluidIonBlock uR)
    let UL := fluidConsOfPrim (4 / 3) erratumE4PrimL
    let UR := fluidConsOfPrim (4 / 3) erratumE4PrimR
    let UL18 := fin18OfBlocks UL UL 0
    let UR18 := fin18OfBlocks UR UL 0
    UL18 ∈ admissiblePlasmaConsSet (4 / 3) (4 / 3) ∧
      UR18 ∈ admissiblePlasmaConsSet (4 / 3) (4 / 3) ∧ αIonAvg UL18 UR18 = 53 / 84 ∧
      (plasmaEntropyVar (4 / 3) (4 / 3) UR18 - plasmaEntropyVar (4 / 3) (4 / 3) UL18) ⬝ᵥ
          plasmaRusanovFluxX (4 / 3) (4 / 3) χ κ αIonAvg UL18 UR18 -
        (plasmaEntropyPotentialX (4 / 3) (4 / 3) χ κ UR18 -
          plasmaEntropyPotentialX (4 / 3) (4 / 3) χ κ UL18) = 4262371 / 1548288 ∧
      ¬ IsEntropyStableFlux (admissiblePlasmaConsSet (4 / 3) (4 / 3))
        (plasmaFluxX (4 / 3) (4 / 3) χ κ) (plasmaEntropyFluxX (4 / 3) (4 / 3) χ κ)
        (plasmaEntropyVar (4 / 3) (4 / 3)) (plasmaRusanovFluxX (4 / 3) (4 / 3) χ κ αIonAvg) ∧
      IsEntropyStableFlux (admissiblePlasmaConsSet (4 / 3) (4 / 3))
        (plasmaFluxX (4 / 3) (4 / 3) χ κ) (plasmaEntropyFluxX (4 / 3) (4 / 3) χ κ)
        (plasmaEntropyVar (4 / 3) (4 / 3)) (plasmaLLFECFluxX (4 / 3) (4 / 3) χ κ αIonAvg) := by
  intro αIonAvg UL UR UL18 UR18; have hγ : (4 / 3 : ℝ) ∈ Set.Ioc 1 2 := by norm_num
  obtain ⟨hWL, hWR, _, _, havg, hres_fl, _⟩ := erratum_E4_fluidRusanov_avgSpeed_not_entropyStable
  have hUL18 : UL18 ∈ admissiblePlasmaConsSet (4 / 3) (4 / 3) := by
    rw [mem_admissiblePlasmaConsSet, fluidIonBlock_fin18OfBlocks, fluidElectronBlock_fin18OfBlocks]
    exact ⟨⟨erratumE4PrimL, hWL, rfl⟩, ⟨erratumE4PrimL, hWL, rfl⟩⟩
  have hUR18 : UR18 ∈ admissiblePlasmaConsSet (4 / 3) (4 / 3) := by
    rw [mem_admissiblePlasmaConsSet, fluidIonBlock_fin18OfBlocks, fluidElectronBlock_fin18OfBlocks]
    exact ⟨⟨erratumE4PrimR, hWR, rfl⟩, ⟨erratumE4PrimL, hWL, rfl⟩⟩
  have hα : αIonAvg UL18 UR18 = 53 / 84 := by
    dsimp only [αIonAvg, UL18, UR18]
    rw [fluidIonBlock_fin18OfBlocks, fluidIonBlock_fin18OfBlocks]; exact havg
  have hres18 : (plasmaEntropyVar (4 / 3) (4 / 3) UR18 - plasmaEntropyVar (4 / 3) (4 / 3) UL18) ⬝ᵥ
      plasmaRusanovFluxX (4 / 3) (4 / 3) χ κ αIonAvg UL18 UR18 -
      (plasmaEntropyPotentialX (4 / 3) (4 / 3) χ κ UR18 -
        plasmaEntropyPotentialX (4 / 3) (4 / 3) χ κ UL18) = 4262371 / 1548288 := by
    have hm0 : maxwellFluxX χ κ 0 = 0 := by ext k; fin_cases k <;> simp
    have hmp0 : maxwellEntropyPotentialX χ κ 0 = 0 := by
      simp [maxwellEntropyPotentialX_apply, maxwellEntropyFluxX_apply]
    have hr_eq : plasmaRusanovFluxX (4 / 3) (4 / 3) χ κ αIonAvg UL18 UR18 =
        fin18OfBlocks (fluidRusanovFluxX (4 / 3) (fluidAvgWaveSpeedX (4 / 3)) UL UR)
          (fluidFluxX (4 / 3) UL) 0 := by
      rw [plasmaRusanovFluxX_apply, plasmaFluxX_def]; dsimp only [UL18, UR18]
      simp only [fluidIonBlock_fin18OfBlocks, fluidElectronBlock_fin18OfBlocks,
        maxwellBlock_fin18OfBlocks, hm0, fin18OfBlocks_add, fin18OfBlocks_smul, fin18OfBlocks_sub,
        show αIonAvg (fin18OfBlocks UL UL 0) (fin18OfBlocks UR UL 0) =
          fluidAvgWaveSpeedX (4 / 3) UL UR from by simp [αIonAvg], fluidRusanovFluxX_apply]
      congr 1; · (ext k; simp; ring)
      · simp
    rw [hr_eq, plasmaEntropyVar_def, plasmaEntropyPotentialX_apply, plasmaEntropyPotentialX_apply]
    dsimp only [UL18, UR18]
    simp only [fluidIonBlock_fin18OfBlocks, fluidElectronBlock_fin18OfBlocks,
      maxwellBlock_fin18OfBlocks, maxwellEntropyVar_def, hmp0, fin18OfBlocks_sub,
      fin18OfBlocks_dotProduct, sub_self, zero_dotProduct, add_zero]; linarith [hres_fl]
  have hα_nn : ∀ uL ∈ admissiblePlasmaConsSet (4 / 3) (4 / 3),
      ∀ uR ∈ admissiblePlasmaConsSet (4 / 3) (4 / 3), 0 ≤ αIonAvg uL uR := fun _ _ _ _ ↦ by
    have hsup (u : Fin 5 → ℝ) : 0 ≤ fluidMaxWaveSpeedX (4 / 3) u :=
      (abs_nonneg _).trans (Finset.le_sup' (fun k : Fin 5 ↦
        |fluidEigvalsX (4 / 3) (fluidPrimOfCons (4 / 3) u) k|) (Finset.mem_univ 0))
    exact div_nonneg (add_nonneg (hsup _) (hsup _)) two_pos.le
  refine ⟨hUL18, hUR18, hα, hres18, fun hES ↦ ?_,
    isEntropyStableFlux_plasmaLLFECFluxX hγ hγ χ κ hα_nn⟩
  have hineq := hES.entropy_ineq hUL18 hUR18
  rw [← plasmaEntropyPotentialX_eq_fluxPotential hγ.1 hγ.1 χ κ hUL18,
    ← plasmaEntropyPotentialX_eq_fluxPotential hγ.1 hγ.1 χ κ hUR18] at hineq; linarith

end ErratumE4

/-! ### E5: Singular literal right-eigenvector matrix -/
section ErratumE5

/-- Column `3` of `fluidPrimRightEigenvectorsXLiteral γ W` is zero, so its determinant vanishes. -/
theorem det_fluidPrimRightEigenvectorsXLiteral_eq_zero (γ : ℝ) (W : Fin 5 → ℝ) :
    (fluidPrimRightEigenvectorsXLiteral γ W).det = 0 :=
  Matrix.det_eq_zero_of_column_eq_zero 3 fun i ↦ by
    fin_cases i <;> simp [fluidPrimRightEigenvectorsXLiteral_apply]

/-- `fluidPrimRightEigenvectorsXLiteral γ W` never has unit determinant. -/
theorem not_isUnit_det_fluidPrimRightEigenvectorsXLiteral (γ : ℝ) (W : Fin 5 → ℝ) :
    ¬ IsUnit (fluidPrimRightEigenvectorsXLiteral γ W).det := by
  rw [det_fluidPrimRightEigenvectorsXLiteral_eq_zero]; exact not_isUnit_zero

/-- Literal conservative `5 × 5` fluid `x`-directional right eigenvector matrix. -/
noncomputable def fluidRightEigenvectorsXLiteral (γ : ℝ) (U : Fin 5 → ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  fluidPrimToConsMatrix γ (fluidPrimOfCons γ U) *
    fluidPrimRightEigenvectorsXLiteral γ (fluidPrimOfCons γ U)
lemma fluidRightEigenvectorsXLiteral_def : fluidRightEigenvectorsXLiteral = fun γ U ↦
    fluidPrimToConsMatrix γ (fluidPrimOfCons γ U) *
      fluidPrimRightEigenvectorsXLiteral γ (fluidPrimOfCons γ U) := by rfl
@[simp, grind =] lemma fluidRightEigenvectorsXLiteral_apply (γ : ℝ) (U : Fin 5 → ℝ)
    (i j : Fin 5) : fluidRightEigenvectorsXLiteral γ U i j =
      (fluidPrimToConsMatrix γ (fluidPrimOfCons γ U) *
        fluidPrimRightEigenvectorsXLiteral γ (fluidPrimOfCons γ U)) i j := by rfl

/-- Literal `18 × 18` conservative plasma `x`-directional right eigenvector matrix. -/
noncomputable def plasmaRightEigenvectorsXLiteral (γi γe : ℝ) (U : Fin 18 → ℝ) :
    Matrix (Fin 18) (Fin 18) ℝ :=
  blockDiag18 (fluidRightEigenvectorsXLiteral γi (fluidIonBlock U))
    (fluidRightEigenvectorsXLiteral γe (fluidElectronBlock U)) maxwellRightEigenvectorsX
lemma plasmaRightEigenvectorsXLiteral_def : plasmaRightEigenvectorsXLiteral = fun γi γe U ↦
    blockDiag18 (fluidRightEigenvectorsXLiteral γi (fluidIonBlock U))
      (fluidRightEigenvectorsXLiteral γe (fluidElectronBlock U)) maxwellRightEigenvectorsX := by rfl
@[simp, grind =] lemma plasmaRightEigenvectorsXLiteral_apply (γi γe : ℝ) (U : Fin 18 → ℝ)
    (i j : Fin 18) : plasmaRightEigenvectorsXLiteral γi γe U i j =
      blockDiag18 (fluidRightEigenvectorsXLiteral γi (fluidIonBlock U))
        (fluidRightEigenvectorsXLiteral γe (fluidElectronBlock U))
        maxwellRightEigenvectorsX i j := by rfl

/-- `plasmaRightEigenvectorsXLiteral γi γe U` has determinant `0` for all `γi, γe, U`. -/
theorem det_plasmaRightEigenvectorsXLiteral_eq_zero (γi γe : ℝ) (U : Fin 18 → ℝ) :
    (plasmaRightEigenvectorsXLiteral γi γe U).det = 0 := by
  rw [plasmaRightEigenvectorsXLiteral_def, det_blockDiag18, fluidRightEigenvectorsXLiteral_def,
    Matrix.det_mul, det_fluidPrimRightEigenvectorsXLiteral_eq_zero, mul_zero, zero_mul, zero_mul]

/-- At `samplePlasmaCons`, `plasmaRightEigenvectorsXLiteral` is singular (`det = 0`) whereas
`plasmaRightEigenvectorsX` is nonsingular (`IsUnit det`). -/
theorem erratum_E5_rightEigenvectorsXLiteral_singular_counterexample :
    samplePlasmaCons ∈ admissiblePlasmaConsSet (4 / 3) (4 / 3) ∧
      (plasmaRightEigenvectorsXLiteral (4 / 3) (4 / 3) samplePlasmaCons).det = 0 ∧
      ¬ IsUnit (plasmaRightEigenvectorsXLiteral (4 / 3) (4 / 3) samplePlasmaCons).det ∧
      IsUnit (plasmaRightEigenvectorsX (4 / 3) (4 / 3) samplePlasmaCons).det := by
  have hγ : (4 / 3 : ℝ) ∈ Set.Ioc 1 2 := by norm_num
  have hdet := det_plasmaRightEigenvectorsXLiteral_eq_zero (4 / 3) (4 / 3) samplePlasmaCons
  exact ⟨samplePlasmaCons_mem_admissiblePlasmaConsSet, hdet, hdet ▸ not_isUnit_zero,
    isUnit_det_plasmaRightEigenvectorsX hγ hγ samplePlasmaCons_mem_admissiblePlasmaConsSet⟩

end ErratumE5

/-! ### E6: GEM magnetic reconnection initial data -/
section ErratumE6

/-- Literal initial electron primitive profile with negative pressure `p_e = -p_i`. -/
noncomputable def gemInitLiteralElectronPrim (y : ℝ) : Fin 5 → ℝ :=
  let Wi := gemInitRepairedIonPrim y; ![(1 / 25 : ℝ) * Wi 0, 0, 0, -Wi 3, -Wi 4]
lemma gemInitLiteralElectronPrim_def : gemInitLiteralElectronPrim = fun y ↦
    let Wi := gemInitRepairedIonPrim y; ![(1 / 25 : ℝ) * Wi 0, 0, 0, -Wi 3, -Wi 4] := by rfl
@[simp, grind =] lemma gemInitLiteralElectronPrim_apply (y : ℝ) (k : Fin 5) :
    gemInitLiteralElectronPrim y k = (let Wi := gemInitRepairedIonPrim y
      ![(1 / 25 : ℝ) * Wi 0, 0, 0, -Wi 3, -Wi 4] k) := by rfl

/-- Literal initial horizontal magnetic field `B_x(x, y)` written with `\tan y`. -/
noncomputable def gemInitLiteralBx (ψ0 x y : ℝ) : ℝ :=
  Real.tan y - ψ0 * (Real.pi / (4 * Real.pi)) * Real.cos (Real.pi * x / (8 * Real.pi)) *
    Real.sin (Real.pi * y / (4 * Real.pi))
lemma gemInitLiteralBx_def : gemInitLiteralBx = fun ψ0 x y ↦
    Real.tan y - ψ0 * (Real.pi / (4 * Real.pi)) * Real.cos (Real.pi * x / (8 * Real.pi)) *
      Real.sin (Real.pi * y / (4 * Real.pi)) := by rfl
@[simp, grind =] lemma gemInitLiteralBx_apply (ψ0 x y : ℝ) :
    gemInitLiteralBx ψ0 x y = Real.tan y -
      ψ0 * (Real.pi / (4 * Real.pi)) * Real.cos (Real.pi * x / (8 * Real.pi)) *
        Real.sin (Real.pi * y / (4 * Real.pi)) := by rfl

/-- For every `y : ℝ`, the literal GEM electron pressure `gemInitLiteralElectronPrim y 4 < 0`. -/
theorem erratum_E6_gemLiteral_electronPressure_neg (y : ℝ) :
    gemInitLiteralElectronPrim y 4 < 0 := by
  rw [show gemInitLiteralElectronPrim y 4 = -gemInitRepairedIonPrim y 4 by simp,
    gemInitRepairedIonPrim_four, neg_lt_zero]
  exact add_pos (by norm_num) (mul_pos
    (div_pos (sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos y))) (by norm_num))
    (div_pos (by norm_num) (mul_pos (by norm_num) Real.pi_pos)))

/-- For every `y : ℝ`, `gemInitLiteralElectronPrim y` violates `AdmissibleFluidPrim`. -/
theorem not_admissibleFluidPrim_gemInitLiteralElectronPrim (y : ℝ) :
    ¬ AdmissibleFluidPrim (gemInitLiteralElectronPrim y) := fun h ↦
  lt_asymm h.p_pos (erratum_E6_gemLiteral_electronPressure_neg y)

/-- The slice `y = \pi / 2` lies inside `[-L_y / 2, L_y / 2] = [-2\pi, 2\pi]`, where `\cos(\pi/2) =
0` and neither `\tan` nor `y ↦ gemInitLiteralBx ψ0 x y` is continuous or differentiable. -/
theorem erratum_E6_gemLiteral_tan_pole_in_domain (ψ0 x : ℝ) :
    Real.pi / 2 ∈ Set.Icc (-(4 * Real.pi / 2)) (4 * Real.pi / 2) ∧
      Real.cos (Real.pi / 2) = 0 ∧ ¬ ContinuousAt Real.tan (Real.pi / 2) ∧
      ¬ DifferentiableAt ℝ Real.tan (Real.pi / 2) ∧
      ¬ DifferentiableAt ℝ (fun y ↦ gemInitLiteralBx ψ0 x y) (Real.pi / 2) := by
  have hnc : ¬ ContinuousAt Real.tan (Real.pi / 2) := by
    rw [Real.continuousAt_tan, Real.cos_pi_div_two]; exact not_not.mpr rfl
  have hnd : ¬ DifferentiableAt ℝ Real.tan (Real.pi / 2) := fun hd ↦ hnc hd.continuousAt
  refine ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, Real.cos_pi_div_two, hnc, hnd,
    fun hd ↦ hnd ?_⟩
  have hpert : DifferentiableAt ℝ (fun y ↦ ψ0 * (Real.pi / (4 * Real.pi)) *
      Real.cos (Real.pi * x / (8 * Real.pi)) * Real.sin (Real.pi * y / (4 * Real.pi)))
      (Real.pi / 2) := by fun_prop
  exact (hd.add hpert).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by dsimp; rw [gemInitLiteralBx_apply, sub_add_cancel])

/-- Repaired GEM initial data `gemInitRepairedState`: globally admissible on `\mathbb{R}^2`,
`C^\infty`-smooth `(B_x, B_y)`, and identically divergence-free (`\partial_x B_x + \partial_y B_y =
0`) everywhere on `\mathbb{R}^2`. -/
theorem erratum_E6_gemRepaired_admissible_smooth_divFree (ψ0 : ℝ) :
    (∀ x y, gemInitRepairedState ψ0 x y ∈ admissiblePlasmaConsSet (4 / 3) (4 / 3)) ∧
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
        (maxwellBlock (gemInitRepairedState ψ0 p.1 p.2) 0,
         maxwellBlock (gemInitRepairedState ψ0 p.1 p.2) 1)) ∧
      (∀ x y, deriv (fun ξ ↦ maxwellBlock (gemInitRepairedState ψ0 ξ y) 0) x +
        deriv (fun η ↦ maxwellBlock (gemInitRepairedState ψ0 x η) 1) y = 0) := by
  have hBx (x y : ℝ) : maxwellBlock (gemInitRepairedState ψ0 x y) 0 =
      Real.tanh y - ψ0 * (Real.pi / (4 * Real.pi)) * Real.cos (Real.pi * x / (8 * Real.pi)) *
        Real.sin (Real.pi * y / (4 * Real.pi)) := by
    rw [gemInitRepairedState_def, maxwellBlock_fin18OfBlocks]; rfl
  have hBy (x y : ℝ) : maxwellBlock (gemInitRepairedState ψ0 x y) 1 =
      ψ0 * (Real.pi / (8 * Real.pi)) * Real.sin (Real.pi * x / (8 * Real.pi)) *
        Real.cos (Real.pi * y / (4 * Real.pi)) := by
    rw [gemInitRepairedState_def, maxwellBlock_fin18OfBlocks]; rfl
  have htanh : ContDiff ℝ ⊤ Real.tanh :=
    (funext Real.tanh_eq_sinh_div_cosh : Real.tanh = _) ▸
      Real.contDiff_sinh.div Real.contDiff_cosh fun y ↦ (Real.cosh_pos y).ne'
  refine ⟨gemInitRepairedState_mem_admissiblePlasmaConsSet ψ0, ?_, fun x y ↦ ?_⟩
  · rw [show (fun p : ℝ × ℝ ↦ (maxwellBlock (gemInitRepairedState ψ0 p.1 p.2) 0,
        maxwellBlock (gemInitRepairedState ψ0 p.1 p.2) 1)) = fun p ↦
        (Real.tanh p.2 - ψ0 * (Real.pi / (4 * Real.pi)) * Real.cos (Real.pi * p.1 / (8 * Real.pi)) *
          Real.sin (Real.pi * p.2 / (4 * Real.pi)),
         ψ0 * (Real.pi / (8 * Real.pi)) * Real.sin (Real.pi * p.1 / (8 * Real.pi)) *
          Real.cos (Real.pi * p.2 / (4 * Real.pi))) from funext fun ⟨x, y⟩ ↦ by rw [hBx, hBy]]
    exact (((htanh.comp contDiff_snd).sub (by fun_prop)).prodMk (by fun_prop))
  · simp_rw [hBx, hBy]
    have hlinx : HasDerivAt (fun ξ ↦ Real.pi * ξ / (8 * Real.pi)) (Real.pi / (8 * Real.pi)) x :=
      (((hasDerivAt_id x).const_mul Real.pi).div_const (8 * Real.pi)).congr_deriv (by ring)
    have hliny : HasDerivAt (fun η ↦ Real.pi * η / (4 * Real.pi)) (Real.pi / (4 * Real.pi)) y :=
      (((hasDerivAt_id y).const_mul Real.pi).div_const (4 * Real.pi)).congr_deriv (by ring)
    rw [(((hlinx.cos.const_mul (ψ0 * (Real.pi / (4 * Real.pi)))).mul_const
        (Real.sin (Real.pi * y / (4 * Real.pi)))).const_sub (Real.tanh y)).deriv,
      (hliny.cos.const_mul (ψ0 * (Real.pi / (8 * Real.pi)) *
        Real.sin (Real.pi * x / (8 * Real.pi)))).deriv]; ring

end ErratumE6

/-! ### E7: 14-digit truncation in 5-stage 4th-order SSP-RK weights -/
section ErratumE7

/-- At `u₀ = samplePlasmaCons` and `L = 0`, `sspRK4Step` fails steady-state preservation and
strictly increases `J(u) = -u_0` despite `forwardEulerStep` preserving `J` unconditionally. -/
theorem erratum_E7_sspRK4Step_not_steadyState_and_not_ssp :
    let J : (Fin 18 → ℝ) → ℝ := fun u ↦ -u 0
    samplePlasmaCons ∈ admissiblePlasmaConsSet (4 / 3) (4 / 3) ∧
      sspRK4Step (fun _ ↦ 0) 1 samplePlasmaCons ≠ samplePlasmaCons ∧ ConvexOn ℝ Set.univ J ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u : Fin 18 → ℝ, J (forwardEulerStep (fun _ ↦ 0) τ u) ≤ J u) ∧
      J samplePlasmaCons < J (sspRK4Step (fun _ ↦ 0) 1 samplePlasmaCons) := by
  intro J
  have h0 : samplePlasmaCons 0 = 5 / 4 := by
    change fluidIonBlock samplePlasmaCons 0 = 5 / 4
    rw [samplePlasmaCons_def, fluidIonBlock_fin18OfBlocks, fluidConsOfPrim_zero,
      sampleFluidPrim_zero, lorentzFactor_sampleFluidPrim]; norm_num
  have hlt : J samplePlasmaCons < J (sspRK4Step (fun _ ↦ 0) 1 samplePlasmaCons) := by
    rw [sspRK4Step_zero_rhs]; dsimp only [J]; rw [Pi.smul_apply, smul_eq_mul, h0]; norm_num
  exact ⟨samplePlasmaCons_mem_admissiblePlasmaConsSet, fun heq ↦ lt_irrefl _ (heq ▸ hlt),
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
      dsimp only [J]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith⟩,
    fun _ _ _ ↦ by simp [forwardEulerStep_apply], hlt⟩

/-- Normalized 5-stage 4th-order Spiteri–Ruuth SSP-RK step with fifth-stage `u₀` weight rounded to
`0.00683325884040` so that all stage convex-combination weights sum to `1`. -/
noncomputable def sspRK4StepNormalized {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (L : V → V) (Δt : ℝ) (u₀ : V) : V :=
  let u1 := u₀ + (0.39175222700392 * Δt) • L u₀
  let u2 := (0.44437049406734 : ℝ) • u₀ + (0.55562950593266 : ℝ) • u1 +
    (0.36841059262959 * Δt) • L u1
  let u3 := (0.62010185138540 : ℝ) • u₀ + (0.37989814861460 : ℝ) • u2 +
    (0.25189177424738 * Δt) • L u2
  let u4 := (0.17807995410773 : ℝ) • u₀ + (0.82192004589227 : ℝ) • u3 +
    (0.54497475021237 * Δt) • L u3
  (0.00683325884040 : ℝ) • u₀ + (0.51723167208978 : ℝ) • u2 + (0.12759831133288 : ℝ) • u3 +
    (0.34833675773694 : ℝ) • u4 + (0.08460416338212 * Δt) • L u3 + (0.22600748319395 * Δt) • L u4
lemma sspRK4StepNormalized_def {V : Type*} [AddCommMonoid V] [Module ℝ V] :
    sspRK4StepNormalized (V := V) = fun L Δt u₀ ↦
      let u1 := u₀ + (0.39175222700392 * Δt) • L u₀
      let u2 := (0.44437049406734 : ℝ) • u₀ + (0.55562950593266 : ℝ) • u1 +
        (0.36841059262959 * Δt) • L u1
      let u3 := (0.62010185138540 : ℝ) • u₀ + (0.37989814861460 : ℝ) • u2 +
        (0.25189177424738 * Δt) • L u2
      let u4 := (0.17807995410773 : ℝ) • u₀ + (0.82192004589227 : ℝ) • u3 +
        (0.54497475021237 * Δt) • L u3
      (0.00683325884040 : ℝ) • u₀ + (0.51723167208978 : ℝ) • u2 + (0.12759831133288 : ℝ) • u3 +
        (0.34833675773694 : ℝ) • u4 + (0.08460416338212 * Δt) • L u3 +
        (0.22600748319395 * Δt) • L u4 := by rfl
@[simp, grind =] lemma sspRK4StepNormalized_apply {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (L : V → V) (Δt : ℝ) (u₀ : V) :
    sspRK4StepNormalized L Δt u₀ =
      (let u1 := u₀ + (0.39175222700392 * Δt) • L u₀
       let u2 := (0.44437049406734 : ℝ) • u₀ + (0.55562950593266 : ℝ) • u1 +
         (0.36841059262959 * Δt) • L u1
       let u3 := (0.62010185138540 : ℝ) • u₀ + (0.37989814861460 : ℝ) • u2 +
         (0.25189177424738 * Δt) • L u2
       let u4 := (0.17807995410773 : ℝ) • u₀ + (0.82192004589227 : ℝ) • u3 +
         (0.54497475021237 * Δt) • L u3
       (0.00683325884040 : ℝ) • u₀ + (0.51723167208978 : ℝ) • u2 + (0.12759831133288 : ℝ) • u3 +
         (0.34833675773694 : ℝ) • u4 + (0.08460416338212 * Δt) • L u3 +
         (0.22600748319395 * Δt) • L u4) := by rfl

/-- Exact steady-state preservation of `sspRK4StepNormalized` on a vanishing RHS `L = 0`. -/
theorem sspRK4StepNormalized_zero_rhs {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (Δt : ℝ) (u₀ : V) : sspRK4StepNormalized (fun _ ↦ (0 : V)) Δt u₀ = u₀ := by
  obtain ⟨h2, h3, h4, _⟩ := sspRK4_stage_coeff_sums
  have h5 : (0.00683325884040 + 0.51723167208978 + 0.12759831133288 + 0.34833675773694 : ℝ) = 1 :=
    by norm_num
  rw [sspRK4StepNormalized_apply]; simp only [smul_zero, add_zero]
  rw [show (0.44437049406734 : ℝ) • u₀ + (0.55562950593266 : ℝ) • u₀ = u₀ by
      rw [← add_smul, h2, one_smul],
    show (0.62010185138540 : ℝ) • u₀ + (0.37989814861460 : ℝ) • u₀ = u₀ by
      rw [← add_smul, h3, one_smul],
    show (0.17807995410773 : ℝ) • u₀ + (0.82192004589227 : ℝ) • u₀ = u₀ by
      rw [← add_smul, h4, one_smul], ← add_smul, ← add_smul, ← add_smul, h5, one_smul]

/-- `sspRK4Step` and `sspRK4StepNormalized` differ by `(-10⁻¹⁴) • u₀` for all `L, Δt, u₀`. -/
theorem sspRK4Step_sub_sspRK4StepNormalized {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (Δt : ℝ) (u₀ : V) :
    sspRK4Step L Δt u₀ - sspRK4StepNormalized L Δt u₀ = (-1e-14 : ℝ) • u₀ := by
  rw [sspRK4Step_def, sspRK4StepNormalized_apply]
  set u1 := u₀ + (0.39175222700392 * Δt) • L u₀
  set u2 := (0.44437049406734 : ℝ) • u₀ + (0.55562950593266 : ℝ) • u1 +
    (0.36841059262959 * Δt) • L u1
  set u3 := (0.62010185138540 : ℝ) • u₀ + (0.37989814861460 : ℝ) • u2 +
    (0.25189177424738 * Δt) • L u2
  set u4 := (0.17807995410773 : ℝ) • u₀ + (0.82192004589227 : ℝ) • u3 +
    (0.54497475021237 * Δt) • L u3
  rw [← show (0.00683325884039 : ℝ) - 0.00683325884040 = -1e-14 by norm_num]; module

/-- Norm discrepancy `‖sspRK4Step L Δt u₀ - sspRK4StepNormalized L Δt u₀‖ = 10⁻¹⁴ ‖u₀‖`. -/
theorem norm_sspRK4Step_sub_normalized {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V → V) (Δt : ℝ) (u₀ : V) :
    ‖sspRK4Step L Δt u₀ - sspRK4StepNormalized L Δt u₀‖ = 1e-14 * ‖u₀‖ := by
  rw [sspRK4Step_sub_sspRK4StepNormalized, norm_smul, Real.norm_eq_abs]; norm_num

private lemma ssp_fe_le {V : Type*} [AddCommGroup V] [Module ℝ V] {J : V → ℝ} {L : V → V}
    {τ_FE Δt M r : ℝ} {u : V}
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ v : V, J (forwardEulerStep L τ v) ≤ J v)
    (hΔt0 : 0 ≤ Δt) (hΔt : Δt ≤ (3 / 2) * τ_FE) (hr0 : 0 ≤ r) (hr : r ≤ 2 / 3) (hu : J u ≤ M) :
    J (forwardEulerStep L (r * Δt) u) ≤ M :=
  (hFE (r * Δt) ⟨mul_nonneg hr0 hΔt0,
    by nlinarith [mul_le_mul hr hΔt hΔt0 (by norm_num : (0 : ℝ) ≤ 2 / 3)]⟩ u).trans hu

private lemma fe_smul_eq {V : Type*} [AddCommGroup V] [Module ℝ V] (L : V → V) {α β Δt : ℝ}
    (hα : α ≠ 0) (u : V) :
    α • forwardEulerStep L ((β / α) * Δt) u = α • u + (β * Δt) • L u := by
  rw [forwardEulerStep_apply, smul_add, smul_smul, show α * (β / α * Δt) = β * Δt by field_simp]

private lemma ssp_stage_le {V : Type*} [AddCommGroup V] [Module ℝ V] {J : V → ℝ} {L : V → V}
    {τ_FE Δt M a α β : ℝ} {x y : V} (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u : V, J (forwardEulerStep L τ u) ≤ J u)
    (hΔt0 : 0 ≤ Δt) (hΔt : Δt ≤ (3 / 2) * τ_FE) (ha : 0 ≤ a) (hα : 0 < α) (hab : a + α = 1)
    (hβ0 : 0 ≤ β) (hratio : β / α ≤ 2 / 3) (hx : J x ≤ M) (hy : J y ≤ M) :
    J (a • x + α • y + (β * Δt) • L y) ≤ M := by
  have hfe := ssp_fe_le hFE hΔt0 hΔt (div_nonneg hβ0 hα.le) hratio hy
  rw [add_assoc, ← fe_smul_eq L hα.ne' y]
  exact (hJ.2 trivial trivial ha hα.le hab).trans
    ((add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hfe hα.le)).trans (by linear_combination M * hab))

private lemma convexOn_four_le {V : Type*} [AddCommGroup V] [Module ℝ V] {J : V → ℝ}
    (hJ : ConvexOn ℝ Set.univ J) {w0 w1 w2 w3 M : ℝ} {z0 z1 z2 z3 : V}
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3) (hsum : w0 + w1 + w2 + w3 = 1)
    (hz0 : J z0 ≤ M) (hz1 : J z1 ≤ M) (hz2 : J z2 ≤ M) (hz3 : J z3 ≤ M) :
    J (w0 • z0 + w1 • z1 + w2 • z2 + w3 • z3) ≤ M := by
  let w : Fin 4 → ℝ := ![w0, w1, w2, w3]; let z : Fin 4 → V := ![z0, z1, z2, z3]
  have hwnn : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w i := fun i _ ↦ by
    fin_cases i <;> assumption
  have hw1' : ∑ i ∈ (Finset.univ : Finset (Fin 4)), w i = 1 := by
    simpa [Fin.sum_univ_four, w, add_assoc] using hsum
  have hzj : ∀ i : Fin 4, J (z i) ≤ M := fun i ↦ by fin_cases i <;> assumption
  rw [show w0 • z0 + w1 • z1 + w2 • z2 + w3 • z3 = ∑ i ∈ Finset.univ, w i • z i by
    simp [Fin.sum_univ_four, w, z, add_assoc]]
  exact (hJ.map_sum_le hwnn hw1' fun _ _ ↦ trivial).trans
    ((Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hzj i)
      (hwnn i (Finset.mem_univ i))).trans (by rw [← Finset.sum_mul, hw1', one_mul]))

/-- Strong stability preservation for `sspRK4StepNormalized` under `0 ≤ Δt ≤ (3 / 2) * τ_FE`
for any convex functional `J` preserved by `forwardEulerStep` up to `τ_FE`. -/
theorem sspRK4StepNormalized_strong_stability {V : Type*} [AddCommGroup V] [Module ℝ V]
    {J : V → ℝ} {L : V → V} {τ_FE Δt : ℝ} (u₀ : V) (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u : V, J (forwardEulerStep L τ u) ≤ J u)
    (hΔt_nonneg : 0 ≤ Δt) (hΔt_le : Δt ≤ (3 / 2) * τ_FE) :
    J (sspRK4StepNormalized L Δt u₀) ≤ J u₀ := by
  rw [sspRK4StepNormalized_apply]
  set u1 := u₀ + (0.39175222700392 * Δt) • L u₀
  set u2 := (0.44437049406734 : ℝ) • u₀ + (0.55562950593266 : ℝ) • u1 +
    (0.36841059262959 * Δt) • L u1
  set u3 := (0.62010185138540 : ℝ) • u₀ + (0.37989814861460 : ℝ) • u2 +
    (0.25189177424738 * Δt) • L u2
  set u4 := (0.17807995410773 : ℝ) • u₀ + (0.82192004589227 : ℝ) • u3 +
    (0.54497475021237 * Δt) • L u3
  have hu1 : J u1 ≤ J u₀ := by
    simpa [u1] using ssp_stage_le hJ hFE hΔt_nonneg hΔt_le (a := 0) (α := 1)
      (β := 0.39175222700392) (x := u₀) (y := u₀) le_rfl zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) le_rfl le_rfl
  have hu2 : J u2 ≤ J u₀ := ssp_stage_le hJ hFE hΔt_nonneg hΔt_le (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) le_rfl hu1
  have hu3 : J u3 ≤ J u₀ := ssp_stage_le hJ hFE hΔt_nonneg hΔt_le (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) le_rfl hu2
  have hu4 : J u4 ≤ J u₀ := ssp_stage_le hJ hFE hΔt_nonneg hΔt_le (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) le_rfl hu3
  have hstep : (0.00683325884040 : ℝ) • u₀ + (0.51723167208978 : ℝ) • u2 +
      (0.12759831133288 : ℝ) • u3 + (0.34833675773694 : ℝ) • u4 +
      (0.08460416338212 * Δt) • L u3 + (0.22600748319395 * Δt) • L u4 =
      (0.00683325884040 : ℝ) • u₀ + (0.51723167208978 : ℝ) • u2 +
      (0.12759831133288 : ℝ) •
        forwardEulerStep L ((0.08460416338212 / 0.12759831133288) * Δt) u3 +
      (0.34833675773694 : ℝ) •
        forwardEulerStep L ((0.22600748319395 / 0.34833675773694) * Δt) u4 := by
    rw [fe_smul_eq L (by norm_num) u3, fe_smul_eq L (by norm_num) u4]; abel
  rw [hstep]
  exact convexOn_four_le hJ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl hu2 (ssp_fe_le hFE hΔt_nonneg hΔt_le (by norm_num) (by norm_num) hu3)
    (ssp_fe_le hFE hΔt_nonneg hΔt_le (by norm_num) (by norm_num) hu4)

end ErratumE7

end Papers.arxiv_2310_09566
