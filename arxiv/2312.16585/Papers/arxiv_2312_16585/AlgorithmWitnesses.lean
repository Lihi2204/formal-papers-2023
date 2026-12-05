module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ruo Li, Yixiao Lu, Yanli Wang,
"A highly efficient asymptotic preserving IMEX method for the quantum BGK equation",
arXiv:2312.16585 (v1), https://arxiv.org/abs/2312.16585v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2312_16585.Algorithm

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Joint Non-Vacuity Witnesses for Full-Regime `Algorithm 1`

Non-vacuity witnesses instantiating `Algorithm 1` (`Algorithm.lean`) on concrete genuine states
across all four statistical regimes (Fermi equilibrium, classical Maxwellian, subcritical Bose,
Bose–Einstein condensation, and non-equilibrium anisotropic shear Riemann relaxation).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2312_16585`:

* Equilibrium & regime witnesses: `algorithm1_equilibrium_nonvacuous`,
  `algorithm1_classical_nonvacuous`, `algorithm1_bose_subcritical_nonvacuous`,
  `algorithm1_bose_condensate_nonvacuous`.
* Non-equilibrium Riemann shear relaxation: `algorithm1_shear_relaxation_nonvacuous`.

## Source correspondence

* `article_model.tex`: `\label{algo:algBGK}` (lines 159–174), Sections 3.2 and 4.2.

## Formalization Notes

None (see `README.md#formalization-notes`).
-/

public section

open Filter MeasureTheory
open scoped Matrix Nat Topology

namespace Papers.arxiv_2312_16585

private lemma boseRatio_one_bounds : (1 / 6 : ℝ) < boseRatio 1 ∧ boseRatio 1 < 18 := by
  have h52_pos := Real.boseEinsteinIntegral_one_right_pos (s := 5 / 2) (by norm_num)
  have h32_pos := Real.boseEinsteinIntegral_one_right_pos (s := 3 / 2) (by norm_num)
  have h52_lt : Real.boseEinsteinIntegral (5 / 2) 1 < 3 := by
    have hs52 := Real.hasSum_boseEinsteinIntegral_one (by norm_num : (1 : ℝ) < 5 / 2)
    have hs2 := Real.hasSum_boseEinsteinIntegral_one (by norm_num : (1 : ℝ) < 2)
    have hle : Real.boseEinsteinIntegral (5 / 2) 1 ≤ Real.boseEinsteinIntegral 2 1 := by
      rw [← hs52.tsum_eq, ← hs2.tsum_eq]
      exact hs52.summable.tsum_le_tsum (fun n ↦ div_le_div_of_nonneg_left zero_le_one
        (by positivity) (Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by norm_num : (2 : ℝ) ≤ 5 / 2))) hs2.summable
    rw [Real.boseEinsteinIntegral_two_one] at hle; nlinarith [Real.pi_pos, Real.pi_lt_four]
  have h32_gt : 1 < Real.boseEinsteinIntegral (3 / 2) 1 := by
    have hs32 := Real.hasSum_boseEinsteinIntegral_one (by norm_num : (1 : ℝ) < 3 / 2)
    have hsum2 := hs32.summable.sum_le_tsum (Finset.range 2) (fun _ _ ↦ by positivity)
    rw [hs32.tsum_eq] at hsum2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, Real.one_rpow, div_one] at hsum2
    linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ (3 / 2 : ℝ) by positivity]
  have h52_gt : 1 < Real.boseEinsteinIntegral (5 / 2) 1 := by
    have hs52 := Real.hasSum_boseEinsteinIntegral_one (by norm_num : (1 : ℝ) < 5 / 2)
    have hsum2 := hs52.summable.sum_le_tsum (Finset.range 2) (fun _ _ ↦ by positivity)
    rw [hs52.tsum_eq] at hsum2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, Real.one_rpow, div_one] at hsum2
    linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ (5 / 2 : ℝ) by positivity]
  have h32_le : Real.boseEinsteinIntegral (3 / 2) 1 ≤ 3 := by
    have hs32 := Real.hasSum_boseEinsteinIntegral_one (by norm_num : (1 : ℝ) < 3 / 2)
    refine le_of_tendsto hs32.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
    cases N with
    | zero => simp
    | succ M =>
      rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_add, Real.one_rpow, div_one]
      have hterm : ∀ k : ℕ, 1 / ((k + 1 : ℕ) + 1 : ℝ) ^ (3 / 2 : ℝ) ≤
          2 / Real.sqrt (k + 1 : ℝ) - 2 / Real.sqrt ((k + 1 : ℕ) + 1 : ℝ) := fun k ↦ by
        set u := Real.sqrt (k + 1 : ℝ)
        set v := Real.sqrt ((k + 1 : ℕ) + 1 : ℝ)
        have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
        have hv_pos : 0 < v := Real.sqrt_pos.mpr (by positivity)
        have hu_lt : u < v := Real.sqrt_lt_sqrt (by positivity) (by push_cast; linarith)
        have hv2 : v ^ 2 = ((k + 1 : ℕ) + 1 : ℝ) := Real.sq_sqrt (by positivity)
        have hu2 : u ^ 2 = (k + 1 : ℝ) := Real.sq_sqrt (by positivity)
        have hv3 : ((k + 1 : ℕ) + 1 : ℝ) ^ (3 / 2 : ℝ) = v ^ 3 := by
          rw [← hv2, ← Real.rpow_natCast v 2, ← Real.rpow_mul hv_pos.le,
            show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [hv3, show 2 / u - 2 / v = 2 * (v ^ 2 - u ^ 2) / (u * v * (v + u)) by
            field_simp [hu_pos.ne', hv_pos.ne']; ring,
          show v ^ 2 - u ^ 2 = 1 by rw [hv2, hu2]; push_cast; ring, mul_one,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_lt_mul_of_pos_right hu_lt (mul_pos hv_pos (add_pos hv_pos hu_pos)),
          show v * v * (v + v) = 2 * v ^ 3 by ring]
      have hsum_le : (∑ k ∈ Finset.range M, 1 / ((k + 1 : ℕ) + 1 : ℝ) ^ (3 / 2 : ℝ)) ≤
          2 - 2 / Real.sqrt (M + 1 : ℝ) := by
        calc _ ≤ ∑ k ∈ Finset.range M,
              (2 / Real.sqrt (k + 1 : ℝ) - 2 / Real.sqrt ((k + 1 : ℕ) + 1 : ℝ)) :=
            Finset.sum_le_sum fun k _ ↦ hterm k
          _ = 2 - 2 / Real.sqrt (M + 1 : ℝ) := by
            simpa using Finset.sum_range_sub' (fun k : ℕ ↦ 2 / Real.sqrt (k + 1 : ℝ)) M
      linarith [show (0 : ℝ) < 2 / Real.sqrt (M + 1 : ℝ) by positivity]
  refine ⟨?_, ?_⟩
  · rw [boseRatio_def]
    have hnum := Real.one_lt_rpow h32_gt (by positivity : (0 : ℝ) < 5 / 2)
    have hden : (Real.boseEinsteinIntegral (5 / 2) 1) ^ (3 / 2 : ℝ) < 6 := by
      have h3_lt : (3 : ℝ) ^ (3 / 2 : ℝ) < 6 := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
          ← Real.sqrt_eq_rpow]
        linarith [show Real.sqrt 3 < 2 by rw [Real.sqrt_lt' (by positivity)]; norm_num]
      exact (Real.rpow_lt_rpow h52_pos.le h52_lt (by positivity)).trans h3_lt
    rw [lt_div_iff₀ (Real.rpow_pos_of_pos h52_pos _)]; nlinarith
  · rw [boseRatio_def]
    have hnum : (Real.boseEinsteinIntegral (3 / 2) 1) ^ (5 / 2 : ℝ) < 18 := by
      have h3 : (3 : ℝ) ^ (5 / 2 : ℝ) < 18 := by
        rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
          show (3 : ℝ) ^ (2 : ℝ) = 9 by norm_num, ← Real.sqrt_eq_rpow]
        linarith [show Real.sqrt 3 < 2 by rw [Real.sqrt_lt' (by positivity)]; norm_num]
      exact (Real.rpow_le_rpow h32_pos.le h32_le (by positivity)).trans_lt h3
    have hden := Real.one_lt_rpow h52_gt (by positivity : (0 : ℝ) < 3 / 2)
    rw [div_lt_iff₀ (by positivity)]; linarith

/-- Constant reference-grid wave speed `hermiteMaxWaveSpeed 3 2 0 1` for benchmark witnesses. -/
noncomputable def constWaveSpeed : ℝ :=
  hermiteMaxWaveSpeed 3 2 (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Unfolding lemma for `constWaveSpeed`. -/
@[simp] theorem constWaveSpeed_def :
    constWaveSpeed = hermiteMaxWaveSpeed 3 2 (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rfl

/-- Constant reference-grid CFL time step (`dx = 1`, `ν = 1 / 2`) for benchmark witnesses. -/
noncomputable def constDt : ℝ :=
  hermiteFVMCFLTimeStep 2 (0 : EuclideanSpace ℝ (Fin 3)) 1 1 (1 / 2)

/-- Unfolding lemma for `constDt`. -/
@[simp] theorem constDt_def :
    constDt = hermiteFVMCFLTimeStep 2 (0 : EuclideanSpace ℝ (Fin 3)) 1 1 (1 / 2) := by
  rfl

/-- Post-convection intermediate cell state for spatially constant `c` on the reference grid. -/
noncomputable def constFStar (c : MultiIndexBound 3 2 → ℝ) :
    (Fin 3 → ℤ) → MultiIndexBound 3 2 → ℝ :=
  hermiteFVMUniformConvectionStep 2 (0 : EuclideanSpace ℝ (Fin 3)) 1 1 (1 / 2) (fun _ ↦ c)
    (fun d _ ↦ hermiteHLLFlux 3 2 0 1 d (-constWaveSpeed) constWaveSpeed c c)

/-- Unfolding lemma for `constFStar`. -/
@[simp] theorem constFStar_def (c : MultiIndexBound 3 2 → ℝ) :
    constFStar c =
      hermiteFVMUniformConvectionStep 2 (0 : EuclideanSpace ℝ (Fin 3)) 1 1 (1 / 2) (fun _ ↦ c)
        (fun d _ ↦ hermiteHLLFlux 3 2 0 1 d (-constWaveSpeed) constWaveSpeed c c) := by
  rfl

private lemma gaussian_const_macro (ρ₀ : ℝ) :
    let uBar : EuclideanSpace ℝ (Fin 3) := 0
    let c : MultiIndexBound 3 2 → ℝ := fun α ↦ if α.1 = 0 then ρ₀ else 0
    let L := constWaveSpeed
    let fStar := constFStar c
    L = Real.sqrt 3 ∧
      (∀ k : Fin 3 → ℤ,
        fStar k = c ∧
        hermiteMacroDensity (fStar k) = ρ₀ ∧
        hermiteMacroVelocity uBar 1 (fStar k) = 0 ∧
        hermiteMacroInternalEnergy 3 2 uBar 1 (fStar k) = 3 / 2) := by
  intro uBar c L fStar
  have hL : L = Real.sqrt 3 := by
    dsimp [L]
    rw [constWaveSpeed_def]
    have hspeed : ∀ d : Fin 3, hermiteConvectionSpeed 3 2 uBar 1 d = Real.sqrt 3 := fun d ↦ by
      rw [hermiteConvectionSpeed_eq]
      have h3 : Polynomial.probabilistsHermiteLargestZero 3 (by decide) = Real.sqrt 3 := by
        rw [Polynomial.probabilistsHermiteLargestZero_def]
        exact Polynomial.probabilistsHermiteZero_three.2.2
      simp [uBar, h3]
    refine le_antisymm ?_ ?_
    · rw [hermiteMaxWaveSpeed_le_iff]; exact ⟨Real.sqrt_nonneg 3, fun d ↦ (hspeed d).le⟩
    · have h0 := hermiteConvectionSpeed_le_hermiteMaxWaveSpeed 3 2 uBar 1 0
      rwa [hspeed 0] at h0
  refine ⟨hL, fun k ↦ ?_⟩
  have hfS : fStar k = c := by
    have hL_pos : 0 < constWaveSpeed := lt_of_lt_of_eq (Real.sqrt_pos.mpr (by norm_num)) hL.symm
    dsimp [fStar]
    rw [constFStar_def, hermiteFVMUniformConvectionStep_def, ← constDt_def]
    exact hermiteFVMConvectionStep_const 3 2 constDt (fun _ ↦ 1) uBar 1 (by linarith) c k
  have hρ : hermiteMacroDensity (fStar k) = ρ₀ := by
    rw [hermiteMacroDensity_apply, hfS]; simp [c]
  have hu : hermiteMacroVelocity uBar 1 (fStar k) = 0 := by
    ext d
    rw [hermiteMacroVelocity_apply, extendMomentZero_single (hm := (by decide : 1 ≤ 2)), hfS]
    simp [c, uBar]
  have he₀ : hermiteMacroInternalEnergy 3 2 uBar 1 (fStar k) = 3 / 2 := by
    rw [hermiteMacroInternalEnergy_def, hρ, hu]
    have hsum0 : (∑ d : Fin 3, extendMomentZero 2 (fStar k) (Pi.single d 2)) = 0 := by
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      rw [extendMomentZero_single (hm := (le_refl 2)), hfS]
      simp [c]
    rw [hsum0]; norm_num [uBar]
  exact ⟨hfS, hρ, hu, he₀⟩

/-- Joint equilibrium non-vacuity witness for `Algorithm 1` (`θ₀ = 1` Fermi steady state):
verifies `hermiteMaxWaveSpeed = √3`, `CFL = 1/2`, joint hypotheses of
`algorithm1_fermi_single_step`, and exact steady-state invariance `fNext = fStar = fCurr`. -/
theorem algorithm1_equilibrium_nonvacuous :
    let uBar : EuclideanSpace ℝ (Fin 3) := 0
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := quantumMaxwellian (1 / 2) uBar 1 1
    let c : MultiIndexBound 3 2 → ℝ := fun α ↦ hermiteCoeff uBar 1 f α.1
    let L := constWaveSpeed
    let dt := constDt
    let fStar := constFStar c
    let fNext := hermiteFVMCollisionStep 3 2 dt (1 / 4) fStar (fun _ ↦ c)
    L = Real.sqrt 3 ∧ 0 < dt ∧
      NumericalAnalysis.FiniteVolume.SatisfiesCFLCondition dt 1 L (1 / 2) ∧
      hermiteCFLNumber dt 1 3 2 uBar 1 = 1 / 2 ∧
      (∀ k : Fin 3 → ℤ,
        0 < hermiteMacroDensity (fStar k) ∧
        0 < hermiteMacroInternalEnergy 3 2 uBar 1 (fStar k) ∧
        1 * hermiteMacroDensity (fStar k) *
          (3 / (4 * Real.pi * hermiteMacroInternalEnergy 3 2 uBar 1 (fStar k))) ^ (3 / 2 : ℝ) <
          (5 / 3 : ℝ) * Real.sqrt (10 / Real.pi) ∧
        fStar k = c ∧ fNext k = c) := by
  intro uBar f c L dt fStar fNext
  have hL := (gaussian_const_macro 1).1
  have hL_pos : 0 < L := lt_of_lt_of_eq (Real.sqrt_pos.mpr (by norm_num)) hL.symm
  have hdt : 0 < dt := by
    dsimp [dt]; rw [constDt_def, hermiteFVMCFLTimeStep_def]
    exact NumericalAnalysis.FiniteVolume.cflTimeStep_pos (by norm_num : (0 : ℝ) < 1 / 2)
      one_pos hL_pos
  have hcfl : NumericalAnalysis.FiniteVolume.SatisfiesCFLCondition dt 1 L (1 / 2) := by
    dsimp [dt, L]; rw [constDt_def, hermiteFVMCFLTimeStep_def, constWaveSpeed_def]
    exact satisfiesCFLCondition_cflTimeStep_hermite (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num) one_pos (by decide : 0 < 3) (by decide : 1 ≤ 2) uBar one_pos
  have hnum : hermiteCFLNumber dt 1 3 2 uBar 1 = 1 / 2 := by
    dsimp [dt]; rw [constDt_def, hermiteFVMCFLTimeStep_def]
    exact hermiteCFLNumber_cflTimeStep_eq (1 / 2) one_ne_zero (by decide : 0 < 3)
      (by decide : 1 ≤ 2) uBar one_pos
  have hz : (0 : ℝ) < 1 / 2 := by norm_num
  have hθz : (0 : ℝ) < (1 / 2 : ℝ)⁻¹ + 1 := by norm_num
  obtain ⟨hf0, hf1, hf2⟩ :=
    quantumMaxwellian_three_coord_integrable (1 : ℝ) hz one_pos (by nlinarith) uBar
  have hf_rho : 0 < macroDensity f := macroDensity_quantumMaxwellian_pos hz one_pos hθz uBar
  have hf_2n : Integrable (fun v ↦ ‖v - macroVelocity f‖ ^ 2 * f v) :=
    integrable_norm_sub_sq_mul_of_moments hf0 hf1 hf2 _
  obtain ⟨hf_e0, _⟩ := fermi_pauli_moment_ineq one_pos
    (isPauliBounded_quantumMaxwellian one_pos hz one_pos uBar) hf0 hf_2n hf_rho
  have hf_strict := fermi_pauli_moment_strict_ineq_of_continuous one_pos
    (continuous_quantumMaxwellian hz one_pos hθz uBar)
    (isPauliBounded_quantumMaxwellian one_pos hz one_pos uBar) hf0 hf_2n hf_rho
  refine ⟨hL, hdt, hcfl, hnum, fun k ↦ ?_⟩
  have hfS : fStar k = c := by
    dsimp [fStar]
    rw [constFStar_def, hermiteFVMUniformConvectionStep_def, ← constDt_def]
    exact hermiteFVMConvectionStep_const 3 2 dt (fun _ ↦ 1) uBar 1 (by linarith) c k
  have hmacro : macroDensity f = hermiteMacroDensity (fStar k) ∧
      macroVelocity f = hermiteMacroVelocity uBar 1 (fStar k) ∧
      macroInternalEnergy f = hermiteMacroInternalEnergy 3 2 uBar 1 (fStar k) :=
    macro_eq_hermiteMacro_of_hermiteCoeff_eq one_pos (le_refl 2) hf0 hf1 hf2 hf_rho.ne'
      fun α _ ↦ by rw [hfS]
  have hfN : fNext k = c := by
    rw [show fNext k = hermiteFVMCollisionStep 3 2 dt (1 / 4) fStar (fun _ ↦ c) k from rfl,
      hermiteFVMCollisionStep_def, hfS, imex1CollisionExplicit_self (by linarith)]
  refine ⟨?_, ?_, ?_, hfS, hfN⟩
  · rwa [← hmacro.1]
  · rwa [← hmacro.2.2]
  · rwa [← hmacro.1, ← hmacro.2.2]

/-- Non-vacuity witness for classical `Algorithm 1` (`θ₀ = 0`, `ρ = 1`, `e₀ = 3/2`, `T = 1`)
jointly satisfying all hypotheses of `algorithm1_classical_single_step` on `[-1, 1]^3`. -/
theorem algorithm1_classical_nonvacuous :
    let uBar : EuclideanSpace ℝ (Fin 3) := 0
    let c : MultiIndexBound 3 2 → ℝ := fun α ↦ if α.1 = 0 then 1 else 0
    let L := constWaveSpeed
    let fStar := constFStar c
    let flux : Fin 3 → (Fin 3 → ℤ) → MultiIndexBound 3 2 → ℝ :=
      fun d _ ↦ hermiteHLLFlux 3 2 uBar 1 d (-L) L c c
    (∀ k : Fin 3 → ℤ,
      0 < hermiteMacroDensity (fStar k) ∧
      0 < hermiteMacroInternalEnergy 3 2 uBar 1 (fStar k) ∧
      (∀ d : Fin 3, flux d (Function.update k d 1) = flux d (Function.update k d (-2)))) ∧
    (0 < hermiteMacroDensity (fStar 0) ∧
      0 < (2 / (3 : ℝ)) * hermiteMacroInternalEnergy 3 2 uBar 1 (fStar 0) ∧
      MatchesMacroMoments
        (MeasureTheory.globalMaxwellian (hermiteMacroDensity (fStar 0))
          (hermiteMacroVelocity uBar 1 (fStar 0))
          ((2 / (3 : ℝ)) * hermiteMacroInternalEnergy 3 2 uBar 1 (fStar 0)))
        (hermiteCellDist uBar 1 2 (fStar 0))) := by
  intro uBar c L fStar flux
  obtain ⟨_, hspec⟩ := gaussian_const_macro 1
  have hρ : ∀ k : Fin 3 → ℤ, 0 < hermiteMacroDensity (fStar k) := fun k ↦ by
    rw [(hspec k).2.1]; exact one_pos
  have he₀ : ∀ k : Fin 3 → ℤ, 0 < hermiteMacroInternalEnergy 3 2 uBar 1 (fStar k) := fun k ↦ by
    rw [(hspec k).2.2.2]; norm_num
  have hρ' : ∀ k : Fin 3 → ℤ,
      0 < hermiteMacroDensity
        (hermiteFVMUniformConvectionStep 2 uBar 1 1 (1 / 2) (fun _ ↦ c) flux k) := by
    intro k; change 0 < hermiteMacroDensity (constFStar c k); exact hρ k
  have he₀' : ∀ k : Fin 3 → ℤ,
      0 < hermiteMacroInternalEnergy 3 2 uBar 1
        (hermiteFVMUniformConvectionStep 2 uBar 1 1 (1 / 2) (fun _ ↦ c) flux k) := by
    intro k; change 0 < hermiteMacroInternalEnergy 3 2 uBar 1 (constFStar c k); exact he₀ k
  have hflux : ∀ (d : Fin 3) (k : Fin 3 → ℤ),
      flux d (Function.update k d 1) = flux d (Function.update k d (-1 - 1)) := fun _ _ ↦ rfl
  obtain ⟨_, _, hres⟩ := algorithm1_classical_single_step (le_refl 2) uBar one_pos one_pos
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    (kMin := fun _ ↦ -1) (kMax := fun _ ↦ 1) (fun _ ↦ by norm_num) (fun _ ↦ c) flux hflux
    hρ' he₀'
  obtain ⟨hT, _, _, hmom, _⟩ := hres 0
  exact ⟨fun k ↦ ⟨hρ k, he₀ k, fun _ ↦ rfl⟩, ⟨hρ 0, hT, hmom⟩⟩

/-- Non-vacuity witness for normal Bose `Algorithm 1` (`θ₀ = -1`, `ρ = 1`, `e₀ = 3/2`): jointly
satisfies positivity and the strict subcritical inequality `< boseRatio 1`, instantiating
`algorithm1_bose_normal_single_step`. -/
theorem algorithm1_bose_subcritical_nonvacuous :
    let uBar : EuclideanSpace ℝ (Fin 3) := 0
    let c : MultiIndexBound 3 2 → ℝ := fun α ↦ if α.1 = 0 then 1 else 0
    let fStar := constFStar c
    (∀ k : Fin 3 → ℤ,
      0 < hermiteMacroDensity (fStar k) ∧
      0 < hermiteMacroInternalEnergy 3 2 uBar 1 (fStar k) ∧
      |(-1 : ℝ)| * hermiteMacroDensity (fStar k) *
        (3 / (4 * Real.pi * hermiteMacroInternalEnergy 3 2 uBar 1 (fStar k))) ^ (3 / 2 : ℝ) ≤
        boseRatio 1) ∧
      ∃! p : ℝ × ℝ, 0 < p.1 ∧ p.1 ≤ -((-1 : ℝ)⁻¹) ∧ 0 < p.2 ∧
        MatchesMacroMoments (quantumMaxwellian p.1 (hermiteMacroVelocity uBar 1 (fStar 0)) p.2 (-1))
          (hermiteCellDist uBar 1 2 (fStar 0)) ∧
        SatisfiesNonlinearSystem 3 (hermiteMacroDensity (fStar 0))
          (hermiteMacroInternalEnergy 3 2 uBar 1 (fStar 0)) (-1) p.1 p.2 := by
  intro uBar c fStar
  let flux : Fin 3 → (Fin 3 → ℤ) → MultiIndexBound 3 2 → ℝ :=
    fun d _ ↦ hermiteHLLFlux 3 2 uBar 1 d (-constWaveSpeed) constWaveSpeed c c
  obtain ⟨_, hspec⟩ := gaussian_const_macro 1
  have hρ : ∀ k : Fin 3 → ℤ, 0 < hermiteMacroDensity (fStar k) := fun k ↦ by
    rw [(hspec k).2.1]; exact one_pos
  have he₀ : ∀ k : Fin 3 → ℤ, 0 < hermiteMacroInternalEnergy 3 2 uBar 1 (fStar k) := fun k ↦ by
    rw [(hspec k).2.2.2]; norm_num
  have hbose : ∀ k : Fin 3 → ℤ, |(-1 : ℝ)| * hermiteMacroDensity (fStar k) *
      (3 / (4 * Real.pi * hermiteMacroInternalEnergy 3 2 uBar 1 (fStar k))) ^ (3 / 2 : ℝ) ≤
      boseRatio 1 := fun k ↦ by
    rw [(hspec k).2.1, (hspec k).2.2.2, abs_neg, abs_one, one_mul, one_mul]
    have hlt : 3 / (4 * Real.pi * (3 / 2 : ℝ)) < (1 / 6 : ℝ) := by
      have heq : 3 / (4 * Real.pi * (3 / 2 : ℝ)) = 1 / (2 * Real.pi) := by
        field_simp [Real.pi_pos.ne']; ring
      rw [heq, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith [Real.pi_gt_three]
    have hp1 := Real.rpow_lt_rpow (by positivity) hlt (by norm_num : (0 : ℝ) < 3 / 2)
    have hp2 : (1 / 6 : ℝ) ^ (3 / 2 : ℝ) < 1 / 6 := by
      simpa using Real.rpow_lt_rpow_of_exponent_gt (by positivity : (0 : ℝ) < 1 / 6)
        (by norm_num : (1 / 6 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3 / 2)
    exact (hp1.trans hp2).le.trans boseRatio_one_bounds.1.le
  have hρ' : ∀ k : Fin 3 → ℤ,
      0 < hermiteMacroDensity
        (hermiteFVMUniformConvectionStep 2 uBar 1 1 (1 / 2) (fun _ ↦ c) flux k) :=
    fun k ↦ hρ k
  have he₀' : ∀ k : Fin 3 → ℤ,
      0 < hermiteMacroInternalEnergy 3 2 uBar 1
        (hermiteFVMUniformConvectionStep 2 uBar 1 1 (1 / 2) (fun _ ↦ c) flux k) :=
    fun k ↦ he₀ k
  have hbose' : ∀ k : Fin 3 → ℤ,
      let fS := hermiteFVMUniformConvectionStep 2 uBar 1 1 (1 / 2) (fun _ ↦ c) flux
      |(-1 : ℝ)| * hermiteMacroDensity (fS k) *
        (3 / (4 * Real.pi * hermiteMacroInternalEnergy 3 2 uBar 1 (fS k))) ^ (3 / 2 : ℝ) ≤
        boseRatio 1 :=
    fun k ↦ hbose k
  obtain ⟨_, _, hsol, _⟩ := algorithm1_bose_normal_single_step (le_refl 2) uBar one_pos
    (by norm_num : (-1 : ℝ) < 0) one_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    (kMin := fun _ ↦ -1) (kMax := fun _ ↦ 1) (fun _ ↦ by norm_num) (fun _ ↦ c) flux
    (fun _ _ ↦ rfl) hρ' he₀' hbose'
  exact ⟨fun k ↦ ⟨hρ k, he₀ k, hbose k⟩, hsol 0⟩

/-- Non-vacuity witness for Bose–Einstein condensation `Algorithm 1` (`θ₀ = -1`, `ρ = 500`,
`e₀ = 3/2`): jointly satisfies positivity and strict supercriticality `boseRatio 1 < ...`,
instantiating `algorithm1_bose_condensate_single_step` with `0 < T` and `0 < m₀`. -/
theorem algorithm1_bose_condensate_nonvacuous :
    let uBar : EuclideanSpace ℝ (Fin 3) := 0
    let c : MultiIndexBound 3 2 → ℝ := fun α ↦ if α.1 = 0 then 500 else 0
    let fStar := constFStar c
    (∀ k : Fin 3 → ℤ,
      0 < hermiteMacroDensity (fStar k) ∧
      0 < hermiteMacroInternalEnergy 3 2 uBar 1 (fStar k) ∧
      boseRatio 1 < |(-1 : ℝ)| * hermiteMacroDensity (fStar k) *
        (3 / (4 * Real.pi * hermiteMacroInternalEnergy 3 2 uBar 1 (fStar k))) ^ (3 / 2 : ℝ)) ∧
    (0 < boseCondensateTemp 3 (hermiteMacroDensity (fStar 0))
        (hermiteMacroInternalEnergy 3 2 uBar 1 (fStar 0)) (-1) ∧
      0 < boseCondensateMass 3 (hermiteMacroDensity (fStar 0))
        (boseCondensateTemp 3 (hermiteMacroDensity (fStar 0))
          (hermiteMacroInternalEnergy 3 2 uBar 1 (fStar 0)) (-1)) (-1)) := by
  intro uBar c fStar
  let flux : Fin 3 → (Fin 3 → ℤ) → MultiIndexBound 3 2 → ℝ :=
    fun d _ ↦ hermiteHLLFlux 3 2 uBar 1 d (-constWaveSpeed) constWaveSpeed c c
  obtain ⟨_, hspec⟩ := gaussian_const_macro 500
  have hρ : ∀ k : Fin 3 → ℤ, 0 < hermiteMacroDensity (fStar k) := fun k ↦ by
    rw [(hspec k).2.1]; norm_num
  have he₀ : ∀ k : Fin 3 → ℤ, 0 < hermiteMacroInternalEnergy 3 2 uBar 1 (fStar k) := fun k ↦ by
    rw [(hspec k).2.2.2]; norm_num
  have hbec : ∀ k : Fin 3 → ℤ, boseRatio 1 < |(-1 : ℝ)| * hermiteMacroDensity (fStar k) *
      (3 / (4 * Real.pi * hermiteMacroInternalEnergy 3 2 uBar 1 (fStar k))) ^ (3 / 2 : ℝ) :=
    fun k ↦ by
      rw [(hspec k).2.1, (hspec k).2.2.2, abs_neg, abs_one, one_mul]
      have hlt : (1 / 9 : ℝ) < 3 / (4 * Real.pi * (3 / 2 : ℝ)) := by
        have heq : 3 / (4 * Real.pi * (3 / 2 : ℝ)) = 1 / (2 * Real.pi) := by
          field_simp [Real.pi_pos.ne']; ring
        rw [heq, div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith [Real.pi_lt_four]
      have hp1 := Real.rpow_lt_rpow (by positivity) hlt (by norm_num : (0 : ℝ) < 3 / 2)
      have hp2 : (1 / 9 : ℝ) ^ (3 / 2 : ℝ) = 1 / 27 := by
        rw [show (1 / 9 : ℝ) = (1 / 3 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity),
          show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      rw [hp2] at hp1
      have h18 : (18 : ℝ) < 500 * (3 / (4 * Real.pi * (3 / 2 : ℝ))) ^ (3 / 2 : ℝ) := by
        nlinarith
      exact boseRatio_one_bounds.2.trans h18
  have hρ' : ∀ k : Fin 3 → ℤ,
      0 < hermiteMacroDensity
        (hermiteFVMUniformConvectionStep 2 uBar 1 1 (1 / 2) (fun _ ↦ c) flux k) :=
    fun k ↦ hρ k
  have he₀' : ∀ k : Fin 3 → ℤ,
      0 < hermiteMacroInternalEnergy 3 2 uBar 1
        (hermiteFVMUniformConvectionStep 2 uBar 1 1 (1 / 2) (fun _ ↦ c) flux k) :=
    fun k ↦ he₀ k
  have hbec' : ∀ k : Fin 3 → ℤ,
      let fS := hermiteFVMUniformConvectionStep 2 uBar 1 1 (1 / 2) (fun _ ↦ c) flux
      boseRatio 1 < |(-1 : ℝ)| * hermiteMacroDensity (fS k) *
        (3 / (4 * Real.pi * hermiteMacroInternalEnergy 3 2 uBar 1 (fS k))) ^ (3 / 2 : ℝ) :=
    fun k ↦ hbec k
  obtain ⟨_, _, hres⟩ := algorithm1_bose_condensate_single_step (le_refl 2) uBar one_pos
    (by norm_num : (-1 : ℝ) < 0) one_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    (kMin := fun _ ↦ -1) (kMax := fun _ ↦ 1) (fun _ ↦ by norm_num) (fun _ ↦ c) flux
    (fun _ _ ↦ rfl) hρ' he₀' hbec'
  obtain ⟨hTk, hm₀, _⟩ := hres 0
  exact ⟨fun k ↦ ⟨hρ k, he₀ k, hbec k⟩, hTk, hm₀⟩

private lemma integrable_smul_quantumMaxwellian_alg {D : ℕ} {z T θ₀ : ℝ}
    (hz : 0 < z) (hT : 0 < T) (hθz : 0 < z⁻¹ + θ₀) (u : EuclideanSpace ℝ (Fin D)) :
    Integrable (fun v ↦ quantumMaxwellian z u T θ₀ v • v) := by
  have hdom : Integrable (fun v ↦ ‖v - u‖ ^ 1 * quantumMaxwellian z u T θ₀ v +
      ‖u‖ * quantumMaxwellian z u T θ₀ v) :=
    (integrable_norm_sub_pow_mul_quantumMaxwellian hz hT hθz u 1).add
      ((integrable_quantumMaxwellian hz hT hθz u).const_mul ‖u‖)
  refine hdom.mono'
    (((continuous_quantumMaxwellian hz hT hθz u).smul continuous_id).aestronglyMeasurable)
    (Eventually.of_forall fun v ↦ ?_)
  have hMq := (quantumMaxwellian_pos hz hT hθz u v).le
  rw [norm_smul, Real.norm_of_nonneg hMq]
  nlinarith [norm_le_norm_sub_add v u, pow_one ‖v - u‖]

/-- Genuine non-equilibrium anisotropic Riemann-step non-vacuity witness for `Algorithm 1`:
on `D = 3`, `M = 2`, `θ₀ = 1`, `uBar = 0`, `TBar = 1`, `dx = 1`, `ν = 1 / 2`, `ε = 1 / 4`, we
perturb `M₀ = quantumMaxwellian (1 / 2) 0 1 1` by the traceless odd-product shear mode
`g v = (1 / 16) * (v 0 * v 1) * exp (-‖v‖ ^ 2)`, setting `f_k = M₀ + g` on `k 0 < 0` and
`f_k = M₀ - g` on `0 ≤ k 0`. Verifies all cellwise Pauli/moment conditions and strict
non-equilibrium / convection / collision separation `fCurr ≠ Mq`, `fStar ≠ fCurr`, `fNext ≠ fStar`.
-/
theorem algorithm1_shear_relaxation_nonvacuous :
    let uBar : EuclideanSpace ℝ (Fin 3) := 0
    let M₀ : EuclideanSpace ℝ (Fin 3) → ℝ := quantumMaxwellian (1 / 2) uBar 1 1
    let g : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun v ↦ (1 / 16 : ℝ) * (v 0 * v 1) * Real.exp (-‖v‖ ^ 2)
    let fVel : (Fin 3 → ℤ) → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun k v ↦ if k 0 < 0 then M₀ v + g v else M₀ v - g v
    let fCurr : (Fin 3 → ℤ) → MultiIndexBound 3 2 → ℝ :=
      fun k α ↦ hermiteCoeff uBar 1 (fVel k) α.1
    let MqCoeff : (Fin 3 → ℤ) → MultiIndexBound 3 2 → ℝ :=
      fun _ α ↦ hermiteCoeff uBar 1 M₀ α.1
    let L := hermiteMaxWaveSpeed 3 2 uBar 1
    let dt := NumericalAnalysis.FiniteVolume.cflTimeStep (1 / 2) 1 L
    let flux : Fin 3 → (Fin 3 → ℤ) → MultiIndexBound 3 2 → ℝ := fun d k ↦
      hermiteHLLFlux 3 2 uBar 1 d (-L) L (fCurr k) (fCurr (Function.update k d (k d + 1)))
    let fStar := hermiteFVMConvectionStep 3 2 dt (fun _ ↦ 1) fCurr flux
    let fNext := hermiteFVMCollisionStep 3 2 dt (1 / 4) fStar MqCoeff
    let αShear : MultiIndexBound 3 2 := ⟨(Pi.single 0 1 : Fin 3 → ℕ) + Pi.single 1 1, by
      let s : Fin 3 → ℕ := Pi.single 0 1 + Pi.single 1 1
      have hs : (∑ j : Fin 3, s j) = 2 := by simp [s, Fin.sum_univ_three]
      change ∑ j : Fin 3, s j ≤ 2
      linarith⟩
    (∀ k : Fin 3 → ℤ, Continuous (fVel k) ∧ IsPauliBounded 1 (fVel k) ∧
      Integrable (fVel k) ∧ 0 < macroDensity (fVel k) ∧
      MatchesMacroMoments M₀ (fVel k) ∧
      ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
        MatchesMacroMoments (quantumMaxwellian p.1 (macroVelocity (fVel k)) p.2 1) (fVel k) ∧
        SatisfiesNonlinearSystem 3 (macroDensity (fVel k)) (macroInternalEnergy (fVel k))
          1 p.1 p.2) ∧
    (fCurr 0 αShear ≠ MqCoeff 0 αShear ∧
      fStar 0 αShear ≠ fCurr 0 αShear ∧
      fNext 0 αShear ≠ fStar 0 αShear ∧
      SatisfiesBGKCollisionStep dt (1 / 4) (fStar 0) (fNext 0) (MqCoeff 0)) := by
  intro uBar M₀ g fVel fCurr MqCoeff L dt flux fStar fNext αShear
  let βShear : Fin 3 → ℕ := Pi.single 0 1 + Pi.single 1 1
  have hz : (0 : ℝ) < 1 / 2 := by norm_num
  have hθz : (0 : ℝ) < (1 / 2 : ℝ)⁻¹ + 1 := by norm_num
  have hM₀_cont : Continuous M₀ := continuous_quantumMaxwellian hz one_pos hθz uBar
  have hM₀_int : Integrable M₀ := integrable_quantumMaxwellian hz one_pos hθz uBar
  have hM₀_vint : Integrable (fun v ↦ M₀ v • v) :=
    integrable_smul_quantumMaxwellian_alg hz one_pos hθz uBar
  have hM₀_2int : Integrable (fun v ↦ ‖v - macroVelocity M₀‖ ^ 2 * M₀ v) := by
    rw [macroVelocity_quantumMaxwellian hz one_pos hθz uBar]
    exact integrable_norm_sub_pow_mul_quantumMaxwellian hz one_pos hθz uBar 2
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hexp_eq : ∀ v : EuclideanSpace ℝ (Fin 3),
      quantumMaxwellian 1 uBar (1 / 2) 0 v = Real.exp (-‖v‖ ^ 2) := fun v ↦ by
    rw [quantumMaxwellian_def, show (1 : ℝ)⁻¹ = 1 by norm_num, one_mul, add_zero,
      show uBar = 0 from rfl, sub_zero, show (2 * (1 / 2 : ℝ)) = 1 by norm_num, div_one,
      Real.exp_neg]
  have hgauss_int : ∀ β : Fin 3 → ℕ, Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      velocityMonomial β v * Real.exp (-‖v‖ ^ 2)) := fun β ↦ by
    have heq : (fun v : EuclideanSpace ℝ (Fin 3) ↦
          velocityMonomial β v * Real.exp (-‖v‖ ^ 2)) =
        fun v ↦ quantumMaxwellian 1 uBar (1 / 2) 0 v * velocityMonomial β v := by
      ext v; rw [hexp_eq, mul_comm]
    rw [heq]
    exact integrable_quantumMaxwellian_mul_velocityMonomial one_pos (by norm_num) (by norm_num)
      uBar β
  have hg_int : Integrable g := by
    have heq : g = fun v ↦ (1 / 16 : ℝ) *
        (velocityMonomial βShear v * Real.exp (-‖v‖ ^ 2)) := by
      ext v; dsimp [g, βShear]; rw [velocityMonomial_def, Fin.prod_univ_three]
      simp; ring
    rw [heq]; exact (hgauss_int _).const_mul _
  have hg_vi : ∀ d : Fin 3, Integrable (fun v ↦ v d * g v) := fun d ↦ by
    let αd : Fin 3 → ℕ := Pi.single d 1
    have heq : (fun v ↦ v d * g v) = fun v ↦ (1 / 16 : ℝ) *
        (velocityMonomial (αd + βShear) v * Real.exp (-‖v‖ ^ 2)) := by
      ext v
      have hvd : v d = velocityMonomial αd v := by rw [velocityMonomial_single, pow_one]
      have h01 : v 0 * v 1 = velocityMonomial βShear v := by
        rw [velocityMonomial_def, Fin.prod_univ_three]; simp [βShear]
      dsimp [g]
      rw [velocityMonomial_def]
      have hprod : (∏ x : Fin 3, v x ^ (αd x + βShear x)) =
          velocityMonomial αd v * velocityMonomial βShear v := by
        simp_rw [pow_add, Finset.prod_mul_distrib, velocityMonomial_def]
      change v d * ((1 / 16 : ℝ) * (v 0 * v 1) * Real.exp (-‖v‖ ^ 2)) =
        (1 / 16 : ℝ) * ((∏ x : Fin 3, v x ^ (αd x + βShear x)) * Real.exp (-‖v‖ ^ 2))
      rw [hprod, ← hvd, ← h01]; ring
    rw [heq]; exact (hgauss_int _).const_mul _
  have hg_smul_int : Integrable (fun v ↦ g v • v) := by
    have heq : (fun v ↦ g v • v) =
        fun v ↦ ∑ d : Fin 3, (v d * g v) • EuclideanSpace.single d (1 : ℝ) := by
      ext v j
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      rw [Finset.sum_eq_single j (fun d _ hdj ↦ by simp [hdj.symm])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      simp [mul_comm]
    rw [heq]; exact integrable_finsetSum Finset.univ fun d _ ↦ (hg_vi d).smul_const _
  have hg_v2i : ∀ d : Fin 3, Integrable (fun v ↦ (v d) ^ 2 * g v) := fun d ↦ by
    let αd2 : Fin 3 → ℕ := Pi.single d 2
    have heq : (fun v ↦ (v d) ^ 2 * g v) = fun v ↦ (1 / 16 : ℝ) *
        (velocityMonomial (αd2 + βShear) v * Real.exp (-‖v‖ ^ 2)) := by
      ext v
      have hvd : (v d) ^ 2 = velocityMonomial αd2 v := by rw [velocityMonomial_single]
      have h01 : v 0 * v 1 = velocityMonomial βShear v := by
        rw [velocityMonomial_def, Fin.prod_univ_three]; simp [βShear]
      dsimp [g]
      rw [velocityMonomial_def]
      have hprod : (∏ x : Fin 3, v x ^ (αd2 x + βShear x)) =
          velocityMonomial αd2 v * velocityMonomial βShear v := by
        simp_rw [pow_add, Finset.prod_mul_distrib, velocityMonomial_def]
      change (v d) ^ 2 * ((1 / 16 : ℝ) * (v 0 * v 1) * Real.exp (-‖v‖ ^ 2)) =
        (1 / 16 : ℝ) * ((∏ x : Fin 3, v x ^ (αd2 x + βShear x)) * Real.exp (-‖v‖ ^ 2))
      rw [hprod, ← hvd, ← h01]; ring
    rw [heq]; exact (hgauss_int _).const_mul _
  have hg_norm2_int : Integrable (fun v ↦ ‖v‖ ^ 2 * g v) := by
    have heq : (fun v ↦ ‖v‖ ^ 2 * g v) = fun v ↦ ∑ d : Fin 3, (v d) ^ 2 * g v := by
      ext v; rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun d _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    rw [heq]; exact integrable_finsetSum Finset.univ fun d _ ↦ hg_v2i d
  let flipCoord : Fin 3 → EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun j ↦ LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 3 ↦
      if i = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  have hflip_same : ∀ (j : Fin 3) (v : EuclideanSpace ℝ (Fin 3)), (flipCoord j v) j = -v j :=
    fun j v ↦ by simp [flipCoord, LinearIsometryEquiv.piLpCongrRight_apply]
  have hflip_ne : ∀ {j i : Fin 3}, i ≠ j → ∀ v : EuclideanSpace ℝ (Fin 3),
      (flipCoord j v) i = v i := fun hne v ↦ by
    simp [flipCoord, LinearIsometryEquiv.piLpCongrRight_apply, hne]
  have hM₀_flip : ∀ (j : Fin 3) (v : EuclideanSpace ℝ (Fin 3)), M₀ (flipCoord j v) = M₀ v :=
    fun j v ↦ by
      dsimp [M₀]; rw [quantumMaxwellian_def, quantumMaxwellian_def, show uBar = 0 from rfl,
        sub_zero, sub_zero, (flipCoord j).norm_map v]
  have hg_flip : ∀ {j : Fin 3}, j = 0 ∨ j = 1 → ∀ v, g (flipCoord j v) = -g v := by
    intro j hj v
    dsimp [g]; rw [(flipCoord j).norm_map v]
    rcases hj with rfl | rfl
    · rw [hflip_same 0 v, hflip_ne (by decide : (1 : Fin 3) ≠ 0) v]; ring
    · rw [hflip_ne (by decide : (0 : Fin 3) ≠ 1) v, hflip_same 1 v]; ring
  have hg_int0 : (∫ v, g v) = 0 := by
    have hpres := (flipCoord 0).measurePreserving.integral_comp
      (flipCoord 0).toHomeomorph.measurableEmbedding g
    have heq : (∫ v, g v) = -(∫ v, g v) := by
      calc (∫ v, g v) = ∫ v, g (flipCoord 0 v) := hpres.symm
        _ = ∫ v, -g v := by simp_rw [hg_flip (Or.inl rfl)]
        _ = -(∫ v, g v) := integral_neg g
    linarith
  have hg_vint0 : (∫ v, g v • v) = 0 := by
    ext d
    let proji : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj d
    have hc := proji.integral_comp_comm hg_smul_int
    have hp : ∀ w : EuclideanSpace ℝ (Fin 3), proji w = w d := fun _ ↦ rfl
    have hj_choice : ∃ j : Fin 3, (j = 0 ∨ j = 1) ∧ j ≠ d := by
      fin_cases d
      · exact ⟨1, Or.inr rfl, by decide⟩
      · exact ⟨0, Or.inl rfl, by decide⟩
      · exact ⟨0, Or.inl rfl, by decide⟩
    rcases hj_choice with ⟨j, hj01, hjd⟩
    have hpres := (flipCoord j).measurePreserving.integral_comp
      (flipCoord j).toHomeomorph.measurableEmbedding (fun v ↦ v d * g v)
    have hodd : ∀ v, (flipCoord j v) d * g (flipCoord j v) = -(v d * g v) := fun v ↦ by
      rw [hflip_ne hjd.symm v, hg_flip hj01 v]; ring
    have heq : (∫ v, v d * g v) = -(∫ v, v d * g v) := by
      calc (∫ v, v d * g v) = ∫ v, (flipCoord j v) d * g (flipCoord j v) := hpres.symm
        _ = ∫ v, -(v d * g v) := by simp_rw [hodd]
        _ = -(∫ v, v d * g v) := integral_neg _
    have hvd0 : (∫ v, v d * g v) = 0 := by linarith
    change (∫ v, g v • v) d = 0
    rw [← hp, ← hc]
    simpa [hp, mul_comm] using hvd0
  have hg_2int0 : (∫ v, ‖v‖ ^ 2 * g v) = 0 := by
    have hpres := (flipCoord 0).measurePreserving.integral_comp
      (flipCoord 0).toHomeomorph.measurableEmbedding (fun v ↦ ‖v‖ ^ 2 * g v)
    have hodd : ∀ v, ‖flipCoord 0 v‖ ^ 2 * g (flipCoord 0 v) = -(‖v‖ ^ 2 * g v) := fun v ↦ by
      rw [(flipCoord 0).norm_map v, hg_flip (Or.inl rfl) v]; ring
    have heq : (∫ v, ‖v‖ ^ 2 * g v) = -(∫ v, ‖v‖ ^ 2 * g v) := by
      calc (∫ v, ‖v‖ ^ 2 * g v) =
            ∫ v, ‖flipCoord 0 v‖ ^ 2 * g (flipCoord 0 v) := hpres.symm
        _ = ∫ v, -(‖v‖ ^ 2 * g v) := by simp_rw [hodd]
        _ = -(∫ v, ‖v‖ ^ 2 * g v) := integral_neg _
    linarith
  have hg_abs_bound : ∀ v : EuclideanSpace ℝ (Fin 3),
      |g v| ≤ (1 / 8 : ℝ) * Real.exp (-‖v‖ ^ 2 / 2) := fun v ↦ by
    have hv0 : |v 0| ≤ ‖v‖ := PiLp.norm_apply_le v 0
    have hv1 : |v 1| ≤ ‖v‖ := PiLp.norm_apply_le v 1
    have hnorm_le : |v 0 * v 1| ≤ ‖v‖ ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul hv0 hv1 (abs_nonneg _) (norm_nonneg _)
    have hexp_ge : ‖v‖ ^ 2 / 2 + 1 ≤ Real.exp (‖v‖ ^ 2 / 2) := Real.add_one_le_exp (‖v‖ ^ 2 / 2)
    have hsq_exp : ‖v‖ ^ 2 * Real.exp (-‖v‖ ^ 2 / 2) ≤ 2 := by
      rw [neg_div, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
      nlinarith
    have hexp_le1 : Real.exp (-‖v‖ ^ 2 / 2) ≤ 1 := by
      rw [neg_div, Real.exp_neg, inv_le_one_iff₀]
      exact Or.inr (Real.one_le_exp (by positivity))
    have hexp_split : Real.exp (-‖v‖ ^ 2) =
        Real.exp (-‖v‖ ^ 2 / 2) * Real.exp (-‖v‖ ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp [g]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16),
      abs_of_pos (Real.exp_pos _), hexp_split]
    calc (1 / 16 : ℝ) * |v 0 * v 1| * (Real.exp (-‖v‖ ^ 2 / 2) * Real.exp (-‖v‖ ^ 2 / 2))
        = (1 / 16 : ℝ) * (|v 0 * v 1| * Real.exp (-‖v‖ ^ 2 / 2)) * Real.exp (-‖v‖ ^ 2 / 2) := by
          ring
      _ ≤ (1 / 16 : ℝ) * (‖v‖ ^ 2 * Real.exp (-‖v‖ ^ 2 / 2)) * Real.exp (-‖v‖ ^ 2 / 2) := by
          gcongr
      _ ≤ (1 / 16 : ℝ) * 2 * Real.exp (-‖v‖ ^ 2 / 2) := by gcongr
      _ = (1 / 8 : ℝ) * Real.exp (-‖v‖ ^ 2 / 2) := by norm_num
  have hM₀_bounds : ∀ v : EuclideanSpace ℝ (Fin 3),
      (1 / 3 : ℝ) * Real.exp (-‖v‖ ^ 2 / 2) ≤ M₀ v ∧ M₀ v ≤ 1 / 3 := fun v ↦ by
    have h1 : 1 ≤ Real.exp (‖v‖ ^ 2 / 2) := Real.one_le_exp (by positivity)
    have hden : M₀ v = (2 * Real.exp (‖v‖ ^ 2 / 2) + 1)⁻¹ := by
      dsimp [M₀]; rw [quantumMaxwellian_def, show uBar = 0 from rfl, sub_zero]; norm_num
    rw [hden]
    constructor
    · have hle : 2 * Real.exp (‖v‖ ^ 2 / 2) + 1 ≤ 3 * Real.exp (‖v‖ ^ 2 / 2) := by linarith
      calc (1 / 3 : ℝ) * Real.exp (-‖v‖ ^ 2 / 2)
          = (3 * Real.exp (‖v‖ ^ 2 / 2))⁻¹ := by
            rw [mul_inv, neg_div, Real.exp_neg]; ring
        _ ≤ (2 * Real.exp (‖v‖ ^ 2 / 2) + 1)⁻¹ := inv_anti₀ (by linarith) hle
    · rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
  have hfVel_pauli : ∀ k, IsPauliBounded 1 (fVel k) := fun k ↦ by
    rw [isPauliBounded_iff]
    intro v
    have hMb := hM₀_bounds v
    have hgb := hg_abs_bound v
    have hneg_ge : -(1 / 8 : ℝ) * Real.exp (-‖v‖ ^ 2 / 2) ≤ g v := by
      linarith [(abs_le.mp hgb).1]
    have hpos_le : g v ≤ (1 / 8 : ℝ) * Real.exp (-‖v‖ ^ 2 / 2) := (abs_le.mp hgb).2
    have hexp_le1 : Real.exp (-‖v‖ ^ 2 / 2) ≤ 1 := by
      rw [neg_div, Real.exp_neg, inv_le_one_iff₀]
      exact Or.inr (Real.one_le_exp (by positivity))
    dsimp [fVel]
    split_ifs with hk0
    · constructor
      · have h0 : 0 ≤ (1 / 3 - 1 / 8 : ℝ) * Real.exp (-‖v‖ ^ 2 / 2) :=
          mul_nonneg (by norm_num) (Real.exp_pos _).le
        linarith
      · rw [div_one]; nlinarith [hMb.2, hpos_le, hexp_le1]
    · constructor
      · have h0 : 0 ≤ (1 / 3 - 1 / 8 : ℝ) * Real.exp (-‖v‖ ^ 2 / 2) :=
          mul_nonneg (by norm_num) (Real.exp_pos _).le
        linarith
      · rw [div_one]; nlinarith [hMb.2, hneg_ge, hexp_le1]
  have hfVel_cell : ∀ k : Fin 3 → ℤ,
      Continuous (fVel k) ∧ IsPauliBounded 1 (fVel k) ∧
      Integrable (fVel k) ∧ 0 < macroDensity (fVel k) ∧
      MatchesMacroMoments M₀ (fVel k) ∧
      ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
        MatchesMacroMoments (quantumMaxwellian p.1 (macroVelocity (fVel k)) p.2 1) (fVel k) ∧
        SatisfiesNonlinearSystem 3 (macroDensity (fVel k)) (macroInternalEnergy (fVel k))
          1 p.1 p.2 := fun k ↦ by
    have hcont : Continuous (fVel k) := by
      dsimp [fVel]; split_ifs <;> [exact hM₀_cont.add hg_cont; exact hM₀_cont.sub hg_cont]
    have hint : Integrable (fVel k) := by
      dsimp [fVel]; split_ifs <;> [exact hM₀_int.add hg_int; exact hM₀_int.sub hg_int]
    have hmass : macroDensity (fVel k) = macroDensity M₀ := by
      rw [macroDensity_def, macroDensity_def]
      dsimp [fVel]
      split_ifs
      · rw [integral_add hM₀_int hg_int, hg_int0, add_zero]
      · rw [integral_sub hM₀_int hg_int, hg_int0, sub_zero]
    have hρ_pos : 0 < macroDensity (fVel k) := by
      rw [hmass]; exact macroDensity_quantumMaxwellian_pos hz one_pos hθz uBar
    have hvmom : (∫ v, fVel k v • v) = ∫ v, M₀ v • v := by
      dsimp [fVel]
      split_ifs
      · have heq : (fun v ↦ (M₀ v + g v) • v) = fun v ↦ M₀ v • v + g v • v := by
          ext v i; simp [add_smul]
        rw [heq, integral_add hM₀_vint hg_smul_int, hg_vint0, add_zero]
      · have heq : (fun v ↦ (M₀ v - g v) • v) = fun v ↦ M₀ v • v - g v • v := by
          ext v i; simp [sub_smul]
        rw [heq, integral_sub hM₀_vint hg_smul_int, hg_vint0, sub_zero]
    have hu_eq : macroVelocity (fVel k) = 0 := by
      rw [macroVelocity_def, hvmom, hmass, ← macroVelocity_def,
        macroVelocity_quantumMaxwellian hz one_pos hθz uBar]
    have hM₀_u0 : macroVelocity M₀ = 0 := macroVelocity_quantumMaxwellian hz one_pos hθz uBar
    have h2int : Integrable (fun v ↦ ‖v - macroVelocity (fVel k)‖ ^ 2 * fVel k v) := by
      rw [hu_eq]
      dsimp [fVel]
      split_ifs
      · have heq : (fun v ↦ ‖v - 0‖ ^ 2 * (M₀ v + g v)) =
            fun v ↦ ‖v - macroVelocity M₀‖ ^ 2 * M₀ v + ‖v‖ ^ 2 * g v := by
          ext v; rw [hM₀_u0, sub_zero]; ring
        rw [heq]; exact hM₀_2int.add hg_norm2_int
      · have heq : (fun v ↦ ‖v - 0‖ ^ 2 * (M₀ v - g v)) =
            fun v ↦ ‖v - macroVelocity M₀‖ ^ 2 * M₀ v - ‖v‖ ^ 2 * g v := by
          ext v; rw [hM₀_u0, sub_zero]; ring
        rw [heq]; exact hM₀_2int.sub hg_norm2_int
    have h2mom : (∫ v, ‖v - macroVelocity (fVel k)‖ ^ 2 * fVel k v) =
        ∫ v, ‖v - macroVelocity (fVel k)‖ ^ 2 * M₀ v := by
      rw [hu_eq]
      dsimp [fVel]
      split_ifs
      · have heq : (fun v ↦ ‖v - 0‖ ^ 2 * (M₀ v + g v)) =
            fun v ↦ ‖v - macroVelocity M₀‖ ^ 2 * M₀ v + ‖v‖ ^ 2 * g v := by
          ext v; rw [hM₀_u0, sub_zero]; ring
        rw [heq, integral_add hM₀_2int hg_norm2_int, hg_2int0, add_zero]
        simp_rw [hM₀_u0]
      · have heq : (fun v ↦ ‖v - 0‖ ^ 2 * (M₀ v - g v)) =
            fun v ↦ ‖v - macroVelocity M₀‖ ^ 2 * M₀ v - ‖v‖ ^ 2 * g v := by
          ext v; rw [hM₀_u0, sub_zero]; ring
        rw [heq, integral_sub hM₀_2int hg_norm2_int, hg_2int0, sub_zero]
        simp_rw [hM₀_u0]
    have hmom : MatchesMacroMoments M₀ (fVel k) := by
      rw [matchesMacroMoments_iff]
      exact ⟨hmass.symm, hvmom.symm, h2mom.symm⟩
    have huniq := existsUnique_fermi_quantumMaxwellian_of_continuous one_pos hcont
      (hfVel_pauli k) hint h2int hρ_pos
    exact ⟨hcont, hfVel_pauli k, hint, hρ_pos, hmom, huniq⟩
  have hPoly_shear : ∀ v : EuclideanSpace ℝ (Fin 3),
      hermitePolyMV αShear.1 uBar 1 v = v 0 * v 1 := fun v ↦ by
    have hα : αShear.1 0 = 1 ∧ αShear.1 1 = 1 ∧ αShear.1 2 = 0 := by
      dsimp [αShear]; simp
    rw [hermitePolyMV_apply, Fin.prod_univ_three, hα.1, hα.2.1, hα.2.2,
      Polynomial.hermite_one, Polynomial.hermite_zero]
    simp [uBar]
  have hfac_shear : (∏ d : Fin 3, ((αShear.1 d)! : ℝ)) = 1 := by
    have hα : αShear.1 0 = 1 ∧ αShear.1 1 = 1 ∧ αShear.1 2 = 0 := by
      dsimp [αShear]; simp
    rw [Fin.prod_univ_three, hα.1, hα.2.1, hα.2.2]; norm_num [Nat.factorial]
  have hc_pos : 0 < hermiteCoeff uBar 1 g αShear.1 := by
    rw [hermiteCoeff_apply, hfac_shear, inv_one, one_mul]
    let β22 : Fin 3 → ℕ := (Pi.single 0 2 : Fin 3 → ℕ) + Pi.single 1 2
    have hβ_even : ∀ d : Fin 3, Even (β22 d) := fun d ↦ by
      fin_cases d <;> simp [β22]
    have hpt : (fun v ↦ g v * hermitePolyMV αShear.1 uBar 1 v) =
        fun v ↦ (1 / 16 : ℝ) *
          (quantumMaxwellian (Real.pi ^ (3 / 2 : ℝ) * (2 * Real.pi * (1 / 2)) ^ (-(3 : ℝ) / 2))
            0 (1 / 2) 0 v * velocityMonomial β22 v) := by
      ext v
      have hrho : Real.pi ^ (3 / 2 : ℝ) * (2 * Real.pi * (1 / 2)) ^ (-(3 : ℝ) / 2) = 1 := by
        rw [show (2 * Real.pi * (1 / 2 : ℝ)) = Real.pi by ring, ← Real.rpow_add Real.pi_pos]
        norm_num
      rw [hrho, show (0 : EuclideanSpace ℝ (Fin 3)) = uBar from rfl, hexp_eq, hPoly_shear]
      have hvel : velocityMonomial β22 v = (v 0) ^ 2 * (v 1) ^ 2 := by
        rw [velocityMonomial_def, Fin.prod_univ_three]
        simp [β22]
      rw [hvel]; dsimp [g]; ring
    rw [hpt, integral_const_mul]
    have hval := maxwellianMonomialMoment_zero_theta (Real.rpow_pos_of_pos Real.pi_pos (3 / 2 : ℝ))
      (by norm_num : (0 : ℝ) < 1 / 2) hβ_even
    rw [← maxwellianMonomialMoment_def]
    push_cast at hval
    rw [hval]
    have hmg_pos : 0 < multiHalfGamma β22 := by
      rw [multiHalfGamma_def]
      exact Finset.prod_pos fun d _ ↦ Real.Gamma_pos_of_pos (by positivity)
    exact mul_pos (by norm_num) (mul_pos (mul_pos hmg_pos
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2 * (1 / 2)) _))
      (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _)
        (Real.rpow_pos_of_pos (by positivity) _)))
  have hMq_zero : hermiteCoeff uBar 1 M₀ αShear.1 = 0 := by
    rw [hermiteCoeff_apply, hfac_shear, inv_one, one_mul]
    have hpres := (flipCoord 0).measurePreserving.integral_comp
      (flipCoord 0).toHomeomorph.measurableEmbedding
      (fun v ↦ M₀ v * hermitePolyMV αShear.1 uBar 1 v)
    have hodd : ∀ v, M₀ (flipCoord 0 v) * hermitePolyMV αShear.1 uBar 1 (flipCoord 0 v) =
        -(M₀ v * hermitePolyMV αShear.1 uBar 1 v) := fun v ↦ by
      rw [hM₀_flip 0 v, hPoly_shear, hPoly_shear, hflip_same 0 v,
        hflip_ne (by decide : (1 : Fin 3) ≠ 0) v]
      ring
    have heq : (∫ v, M₀ v * hermitePolyMV αShear.1 uBar 1 v) =
        -(∫ v, M₀ v * hermitePolyMV αShear.1 uBar 1 v) := by
      calc (∫ v, M₀ v * hermitePolyMV αShear.1 uBar 1 v) =
            ∫ v, M₀ (flipCoord 0 v) * hermitePolyMV αShear.1 uBar 1 (flipCoord 0 v) := hpres.symm
        _ = ∫ v, -(M₀ v * hermitePolyMV αShear.1 uBar 1 v) := by simp_rw [hodd]
        _ = -(∫ v, M₀ v * hermitePolyMV αShear.1 uBar 1 v) := integral_neg _
    linarith
  have hM₀_p2 : Integrable (fun v ↦ M₀ v * hermitePolyMV αShear.1 uBar 1 v) := by
    have hpt : (fun v ↦ M₀ v * hermitePolyMV αShear.1 uBar 1 v) =
        fun v ↦ M₀ v * velocityMonomial αShear.1 v := by
      ext v; rw [hPoly_shear, velocityMonomial_def, Fin.prod_univ_three]
      dsimp [αShear]; simp
    rw [hpt]
    exact integrable_quantumMaxwellian_mul_velocityMonomial hz one_pos hθz uBar αShear.1
  have hg_p2 : Integrable (fun v ↦ g v * hermitePolyMV αShear.1 uBar 1 v) := by
    have hpt : (fun v ↦ g v * hermitePolyMV αShear.1 uBar 1 v) =
        fun v ↦ (1 / 16 : ℝ) *
          (velocityMonomial ((Pi.single 0 2 : Fin 3 → ℕ) + Pi.single 1 2) v *
            Real.exp (-‖v‖ ^ 2)) := by
      ext v; rw [hPoly_shear, velocityMonomial_def, Fin.prod_univ_three]
      simp only [Pi.add_apply, Pi.single_apply]
      norm_num; dsimp [g]; ring
    rw [hpt]; exact (hgauss_int _).const_mul _
  have hfCurr_shear : ∀ k : Fin 3 → ℤ,
      fCurr k αShear = if k 0 < 0 then hermiteCoeff uBar 1 g αShear.1
        else -hermiteCoeff uBar 1 g αShear.1 := fun k ↦ by
    have hMq0 : (∫ v, M₀ v * hermitePolyMV αShear.1 uBar 1 v) = 0 := by
      have h := hMq_zero
      rw [hermiteCoeff_apply, hfac_shear, inv_one, one_mul] at h
      exact h
    dsimp [fCurr, fVel]
    split_ifs
    · rw [hermiteCoeff_apply, hermiteCoeff_apply, hfac_shear, inv_one, one_mul, one_mul]
      have hlin : (fun v ↦ (M₀ v + g v) * hermitePolyMV αShear.1 uBar 1 v) =
          fun v ↦ M₀ v * hermitePolyMV αShear.1 uBar 1 v +
            g v * hermitePolyMV αShear.1 uBar 1 v := by ext v; ring
      rw [hlin, integral_add hM₀_p2 hg_p2, hMq0, zero_add]
    · rw [hermiteCoeff_apply, hermiteCoeff_apply, hfac_shear, inv_one, one_mul, one_mul]
      have hlin : (fun v ↦ (M₀ v - g v) * hermitePolyMV αShear.1 uBar 1 v) =
          fun v ↦ M₀ v * hermitePolyMV αShear.1 uBar 1 v -
            g v * hermitePolyMV αShear.1 uBar 1 v := by ext v; ring
      rw [hlin, integral_sub hM₀_p2 hg_p2, hMq0, zero_sub]
  have hfCurr_odd1 : ∀ (k : Fin 3 → ℤ) (i : Fin 3),
      fCurr k (multiIndexSingle i 1 (by decide : 1 ≤ 2)) = 0 := fun k i ↦ by
    dsimp [fCurr]
    rw [hermiteCoeff_apply, multiIndexSingle_coe]
    have hf_neg : ∀ v : EuclideanSpace ℝ (Fin 3), fVel k (-v) = fVel k v := fun v ↦ by
      have hMneg : M₀ (-v) = M₀ v := by
        dsimp [M₀]; rw [quantumMaxwellian_def, quantumMaxwellian_def, show uBar = 0 from rfl,
          sub_zero, sub_zero, norm_neg]
      have hgneg : g (-v) = g v := by dsimp [g]; rw [norm_neg]; simp
      dsimp [fVel]; split_ifs <;> rw [hMneg, hgneg]
    have hpoly_neg : ∀ v : EuclideanSpace ℝ (Fin 3),
        hermitePolyMV (Pi.single i 1) uBar 1 (-v) = -hermitePolyMV (Pi.single i 1) uBar 1 v :=
      fun v ↦ by rw [hermitePolyMV_single, hermitePolyMV_single, Polynomial.hermite_one]
                 simp [uBar]
    let negIso : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      LinearIsometryEquiv.neg ℝ
    have hpres := negIso.measurePreserving.integral_comp
      negIso.toHomeomorph.measurableEmbedding
      (fun v ↦ fVel k v * hermitePolyMV (Pi.single i 1) uBar 1 v)
    have hint0 : (∫ v, fVel k v * hermitePolyMV (Pi.single i 1) uBar 1 v) = 0 := by
      have heq : (∫ v, fVel k v * hermitePolyMV (Pi.single i 1) uBar 1 v) =
          -(∫ v, fVel k v * hermitePolyMV (Pi.single i 1) uBar 1 v) := by
        calc (∫ v, fVel k v * hermitePolyMV (Pi.single i 1) uBar 1 v) =
              ∫ v, fVel k (-v) * hermitePolyMV (Pi.single i 1) uBar 1 (-v) := hpres.symm
          _ = ∫ v, -(fVel k v * hermitePolyMV (Pi.single i 1) uBar 1 v) := by
              refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
              dsimp only; rw [hf_neg v, hpoly_neg v]; ring
          _ = -(∫ v, fVel k v * hermitePolyMV (Pi.single i 1) uBar 1 v) := integral_neg _
      linarith
    rw [hint0, mul_zero]
  have hconv_zero : ∀ (d : Fin 3) (k : Fin 3 → ℤ),
      (convectionMatrix 3 2 uBar 1 d *ᵥ fCurr k) αShear = 0 := fun d k ↦ by
    rw [convectionMatrix_mulVec_eq_hermiteMomentFlux, hermiteMomentFlux_apply]
    have hgt : 2 < ∑ j : Fin 3, (αShear.1 + Pi.single d 1 : Fin 3 → ℕ) j := by
      have hs : ∑ j : Fin 3, αShear.1 j = 2 := by
        dsimp [αShear]; simp [Fin.sum_univ_three]
      rw [show (∑ j : Fin 3, (αShear.1 + Pi.single d 1 : Fin 3 → ℕ) j) =
          ∑ j : Fin 3, (αShear.1 j + (Pi.single d 1 : Fin 3 → ℕ) j) from rfl,
        Finset.sum_add_distrib, hs]
      have h1 : ∑ j : Fin 3, (Pi.single d 1 : Fin 3 → ℕ) j = 1 := by
        rw [Finset.sum_eq_single d (fun j _ hjd ↦ by simp [hjd])
          (fun hd ↦ absurd (Finset.mem_univ d) hd), Pi.single_eq_same]
      omega
    rw [extendMomentZero_of_gt _ hgt, mul_zero, zero_add, show uBar d = 0 from rfl, zero_mul,
      zero_add]
    split_ifs with hd
    · have hsub1 : (αShear.1 - Pi.single d 1 : Fin 3 → ℕ) =
          if d = 0 then Pi.single 1 1 else Pi.single 0 1 := by
        fin_cases d
        · ext j; fin_cases j <;> simp [αShear]
        · ext j; fin_cases j <;> simp [αShear]
        · exfalso; simp [αShear] at hd
      rw [hsub1]
      split_ifs with hd0
      · rw [extendMomentZero_single (hm := (by decide : 1 ≤ 2)), hfCurr_odd1 k 1, mul_zero]
      · rw [extendMomentZero_single (hm := (by decide : 1 ≤ 2)), hfCurr_odd1 k 0, mul_zero]
    · rfl
  have hL_pos : 0 < L :=
    hermiteMaxWaveSpeed_pos_of_pos (by decide : 0 < 3) (by decide : 1 ≤ 2) uBar one_pos
  have hdt_pos : 0 < dt :=
    NumericalAnalysis.FiniteVolume.cflTimeStep_pos (by norm_num) one_pos hL_pos
  have hdt_L : dt * L = 1 / 2 := by
    dsimp [dt]; rw [NumericalAnalysis.FiniteVolume.cflTimeStep_def]; field_simp [hL_pos.ne']
  have hflux_shear : ∀ (d : Fin 3) (k : Fin 3 → ℤ),
      flux d k αShear =
        -(L / 2) * (fCurr (Function.update k d (k d + 1)) αShear - fCurr k αShear) :=
    fun d k ↦ by
      dsimp [flux]
      rw [hermiteHLLFlux_def,
        NumericalAnalysis.FiniteVolume.hllFlux_of_neg_of_pos (neg_lt_zero.mpr hL_pos) hL_pos,
        NumericalAnalysis.FiniteVolume.hllStarFlux_symm hL_pos.ne']
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hconv_zero d k,
        hconv_zero d (Function.update k d (k d + 1))]
      ring
  have hfStar_shear : fStar 0 αShear = -(1 / 2 : ℝ) * hermiteCoeff uBar 1 g αShear.1 := by
    dsimp [fStar]
    rw [hermiteFVMConvectionStep_apply, Fin.sum_univ_three]
    have hf0 : fCurr 0 αShear = -hermiteCoeff uBar 1 g αShear.1 := by
      rw [hfCurr_shear 0]; simp
    have hf_0_1 : fCurr (Function.update 0 0 (1 : ℤ)) αShear =
        -hermiteCoeff uBar 1 g αShear.1 := by
      rw [hfCurr_shear]; simp
    have hf_0_m1 : fCurr (Function.update 0 0 (-1 : ℤ)) αShear =
        hermiteCoeff uBar 1 g αShear.1 := by
      rw [hfCurr_shear]; simp
    have hf_1_1 : fCurr (Function.update 0 1 (1 : ℤ)) αShear =
        -hermiteCoeff uBar 1 g αShear.1 := by
      rw [hfCurr_shear]; simp
    have hf_2_1 : fCurr (Function.update 0 2 (1 : ℤ)) αShear =
        -hermiteCoeff uBar 1 g αShear.1 := by
      rw [hfCurr_shear]; simp
    have hfl0 : flux 0 0 αShear = 0 := by
      rw [hflux_shear 0 0]; simp [hf_0_1, hf0]
    have hfl0m : flux 0 (Function.update 0 0 (-1 : ℤ)) αShear =
        L * hermiteCoeff uBar 1 g αShear.1 := by
      rw [hflux_shear 0 (Function.update 0 0 (-1 : ℤ))]
      have hup : Function.update (Function.update (0 : Fin 3 → ℤ) 0 (-1)) 0
          ((Function.update (0 : Fin 3 → ℤ) 0 (-1)) 0 + 1) = 0 := by
        ext i; fin_cases i <;> simp
      rw [hup, hf0, hf_0_m1]; ring
    have hfl1 : flux 1 0 αShear = 0 := by
      rw [hflux_shear 1 0]; simp [hf_1_1, hf0]
    have hfl1m : flux 1 (Function.update 0 1 (-1 : ℤ)) αShear = 0 := by
      rw [hflux_shear 1 (Function.update 0 1 (-1 : ℤ))]
      have hup : (Function.update (Function.update (0 : Fin 3 → ℤ) 1 (-1)) 1
          ((Function.update (0 : Fin 3 → ℤ) 1 (-1)) 1 + 1)) 0 = 0 := by simp
      rw [hfCurr_shear, hfCurr_shear, hup]; simp
    have hfl2 : flux 2 0 αShear = 0 := by
      rw [hflux_shear 2 0]; simp [hf_2_1, hf0]
    have hfl2m : flux 2 (Function.update 0 2 (-1 : ℤ)) αShear = 0 := by
      rw [hflux_shear 2 (Function.update 0 2 (-1 : ℤ))]
      have hup : (Function.update (Function.update (0 : Fin 3 → ℤ) 2 (-1)) 2
          ((Function.update (0 : Fin 3 → ℤ) 2 (-1)) 2 + 1)) 0 = 0 := by simp
      rw [hfCurr_shear, hfCurr_shear, hup]; simp
    simp only [Pi.zero_apply, zero_sub, div_one] at hfl0m hfl1m hfl2m ⊢
    rw [hf0, hfl0, hfl0m, hfl1, hfl1m, hfl2, hfl2m]
    nlinarith [hdt_L]
  have hfCurr0 : fCurr 0 αShear = -hermiteCoeff uBar 1 g αShear.1 := by
    rw [hfCurr_shear 0]; simp
  have hMq0 : MqCoeff 0 αShear = 0 := hMq_zero
  have hfNext_shear : fNext 0 αShear = ((1 / 4 : ℝ) / (1 / 4 + dt)) * fStar 0 αShear := by
    rw [show fNext 0 = hermiteFVMCollisionStep 3 2 dt (1 / 4) fStar MqCoeff 0 from rfl,
      hermiteFVMCollisionStep_def, imex1CollisionExplicit_fn_apply, hMq0, mul_zero, add_zero]
  have hcol0 : SatisfiesBGKCollisionStep dt (1 / 4) (fStar 0) (fNext 0) (MqCoeff 0) :=
    (satisfiesBGKCollisionStep_iff_eq_fvmCollisionStep 3 2 hdt_pos.ne' (by norm_num)
      (by linarith) fStar fNext MqCoeff 0).mpr rfl
  refine ⟨hfVel_cell, ?_, ?_, ?_, hcol0⟩
  · rw [hfCurr0, hMq0]; linarith
  · rw [hfStar_shear, hfCurr0]; linarith
  · rw [hfNext_shear, hfStar_shear]
    intro h
    have hdiv : ((1 / 4 : ℝ) / (1 / 4 + dt)) = 1 := by
      have hne : -(1 / 2 : ℝ) * hermiteCoeff uBar 1 g αShear.1 ≠ 0 := by linarith
      exact mul_right_cancel₀ hne (by simpa [one_mul] using h)
    have : (1 / 4 : ℝ) = 1 / 4 + dt := (div_eq_one_iff_eq (by linarith)).mp hdiv
    linarith

end Papers.arxiv_2312_16585
