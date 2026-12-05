module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ruo Li, Yixiao Lu, Yanli Wang,
"A highly efficient asymptotic preserving IMEX method for the quantum BGK equation",
arXiv:2312.16585 (v1), https://arxiv.org/abs/2312.16585v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2312_16585.CellRecovery
public import Papers.arxiv_2312_16585.FiniteVolumeIMEX

/-!
# Full-Regime `Algorithm 1` Verification Across Classical, Fermi, Bose, and BEC Regimes

Formalization of `Algorithm 1` (`\label{algo:algBGK}`, Section 3.2 of Li, Lu, and Wang,
`arXiv:2312.16585v1`) across all four statistical regimes:
classical (`θ₀ = 0`), Fermi–Dirac (`0 < θ₀`), subcritical/critical Bose–Einstein (`θ₀ < 0`
below or at the BEC threshold), and Bose–Einstein condensation (`θ₀ < 0` above threshold).
Joint non-vacuity witnesses across all four regimes live in `AlgorithmWitnesses.lean`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2312_16585`:

* Helpers: `quantumMaxwellian_three_coord_integrable`, `algorithm1_conserved_fvm_collision_step`.
* Full-regime single-step `Algorithm 1` theorems (`D = 3`, `2 ≤ M`):
  `algorithm1_classical_single_step`, `algorithm1_fermi_single_step`,
  `algorithm1_fermi_from_continuous_vel_single_step`, `algorithm1_bose_normal_single_step`,
  `algorithm1_bose_condensate_single_step`, `algorithm1_single_step`.

## Source correspondence

* `article_model.tex`: `\label{algo:algBGK}` (lines 159–174), `\eqref{eq:exp-macro}`,
  `\eqref{eq:CFL}`, `\eqref{eq:FVM}`, `\eqref{eq:col_fin}`, and Sections 4.1–4.2.

## Formalization Notes

None (uses the repaired macroscopic internal energy formula in `\eqref{eq:exp-macro}`, the
repaired `(\alpha!)⁻¹` prefactor in `\eqref{eq:M_q_q}`, and the repaired BEC parameters
`(boseCondensateTemp, boseCondensateMass)`; see `README.md#formalization-notes`).
-/

public section

open Filter MeasureTheory
open scoped Matrix Nat Topology

namespace Papers.arxiv_2312_16585

/-! ### Section 1: Integrability, CFL/Box, and Collision-Step Helpers -/

section Helpers

/-- Integrability of `quantumMaxwellian z u T θ₀` and its 3D coordinate moments of degree `1`
and `2` across both subcritical `-1 < z * θ₀` and critical Bose `z * θ₀ = -1` (`D = 3`). -/
theorem quantumMaxwellian_three_coord_integrable {z T : ℝ} (θ₀ : ℝ) (hz : 0 < z) (hT : 0 < T)
    (hdom : -1 ≤ z * θ₀) (u : EuclideanSpace ℝ (Fin 3)) :
    Integrable (quantumMaxwellian z u T θ₀) ∧
      (∀ d : Fin 3, Integrable (fun v ↦ v d * quantumMaxwellian z u T θ₀ v)) ∧
      (∀ d : Fin 3, Integrable (fun v ↦ (v d) ^ 2 * quantumMaxwellian z u T θ₀ v)) := by
  rcases lt_or_eq_of_le hdom with hsub | hcrit
  · have hθz : 0 < z⁻¹ + θ₀ := by
      have : z * (z⁻¹ + θ₀) = 1 + z * θ₀ := by rw [mul_add, mul_inv_cancel₀ hz.ne']
      nlinarith
    refine ⟨integrable_quantumMaxwellian hz hT hθz u, fun d ↦ ?_, fun d ↦ ?_⟩
    · simpa [velocityMonomial_single, mul_comm] using
        integrable_quantumMaxwellian_mul_velocityMonomial hz hT hθz u (Pi.single d 1)
    · simpa [velocityMonomial_single, mul_comm] using
        integrable_quantumMaxwellian_mul_velocityMonomial hz hT hθz u (Pi.single d 2)
  · have hm : ∀ γ : Fin 3 → ℕ, Integrable
        (fun w : EuclideanSpace ℝ (Fin 3) ↦ quantumMaxwellian z 0 T θ₀ w * velocityMonomial γ w) :=
      fun γ ↦ integrable_quantumMaxwellian_mul_velocityMonomial_of_bose_critical hz hT hcrit.symm
        (by omega)
    have hm0 : Integrable (quantumMaxwellian (D := 3) z 0 T θ₀) := by
      simpa [velocityMonomial_zero] using hm 0
    have h0 : Integrable (quantumMaxwellian z u T θ₀) := by
      have hsh : quantumMaxwellian z u T θ₀ = fun v ↦ quantumMaxwellian z 0 T θ₀ (v - u) := by
        ext v; simp [quantumMaxwellian_def]
      rw [hsh]; exact hm0.comp_sub_right u
    have h1 : ∀ d : Fin 3, Integrable (fun v ↦ v d * quantumMaxwellian z u T θ₀ v) := fun d ↦ by
      have hvd : (fun v ↦ v d * quantumMaxwellian z u T θ₀ v) = fun v ↦
          ((fun w : EuclideanSpace ℝ (Fin 3) ↦ quantumMaxwellian z 0 T θ₀ w *
            velocityMonomial (Pi.single d 1) w) (v - u)) +
          u d * quantumMaxwellian z u T θ₀ v := by
        ext v; simp [velocityMonomial_single, quantumMaxwellian_def]; ring
      rw [hvd]; exact ((hm (Pi.single d 1)).comp_sub_right u).add (h0.const_mul _)
    have h2 : ∀ d : Fin 3, Integrable (fun v ↦ (v d) ^ 2 * quantumMaxwellian z u T θ₀ v) :=
      fun d ↦ by
        have hvd2 : (fun v ↦ (v d) ^ 2 * quantumMaxwellian z u T θ₀ v) = fun v ↦
            ((fun w : EuclideanSpace ℝ (Fin 3) ↦ quantumMaxwellian z 0 T θ₀ w *
              velocityMonomial (Pi.single d 2) w) (v - u)) +
            2 * u d * ((fun w : EuclideanSpace ℝ (Fin 3) ↦ quantumMaxwellian z 0 T θ₀ w *
              velocityMonomial (Pi.single d 1) w) (v - u)) +
            (u d) ^ 2 * quantumMaxwellian z u T θ₀ v := by
          ext v; simp [velocityMonomial_single, quantumMaxwellian_def]; ring
        rw [hvd2]
        exact (((hm (Pi.single d 2)).comp_sub_right u).add
          (((hm (Pi.single d 1)).comp_sub_right u).const_mul _)).add (h0.const_mul _)
    exact ⟨h0, h1, h2⟩

private lemma boseRatio_one_eq_condensate_threshold :
    (Real.boseEinsteinIntegral ((3 : ℝ) / 2) 1) ^ (1 + (3 : ℝ) / 2) /
      (Real.boseEinsteinIntegral (((3 + 2 : ℕ) : ℝ) / 2) 1) ^ ((3 : ℝ) / 2) = boseRatio 1 := by
  rw [boseRatio_def]
  have h1 : (1 : ℝ) + (3 : ℝ) / 2 = 5 / 2 := by norm_num
  have h2 : (((3 + 2 : ℕ) : ℝ) / 2) = 5 / 2 := by norm_num
  rw [h1, h2]

private lemma boseCondensateMass_three_pos_of_boseRatio_lt {ρ e₀ θ₀ : ℝ} (hρ : 0 < ρ)
    (he₀ : 0 < e₀) (hθ : θ₀ < 0)
    (hgt : boseRatio 1 < |θ₀| * ρ * (3 / (4 * Real.pi * e₀)) ^ (3 / 2 : ℝ)) :
    0 < boseCondensateMass 3 ρ (boseCondensateTemp 3 ρ e₀ θ₀) θ₀ := by
  rw [boseCondensateMass_pos_iff (by decide : 3 ≤ 3) hρ he₀ hθ]
  norm_num only
  rwa [← boseRatio_def]

/-- Uniform-grid directional CFL time step $\Delta t = \nu\,\Delta x / \max_d \lambda(\mathbf{A}_d)$
used in `Algorithm 1` (`\eqref{eq:CFL}`). -/
noncomputable def hermiteFVMCFLTimeStep (M : ℕ) (uBar : EuclideanSpace ℝ (Fin 3))
    (TBar dx ν : ℝ) : ℝ :=
  NumericalAnalysis.FiniteVolume.cflTimeStep ν dx (hermiteMaxWaveSpeed 3 M uBar TBar)

/-- Unfolding lemma for `hermiteFVMCFLTimeStep`. -/
@[simp] theorem hermiteFVMCFLTimeStep_def (M : ℕ) (uBar : EuclideanSpace ℝ (Fin 3))
    (TBar dx ν : ℝ) :
    hermiteFVMCFLTimeStep M uBar TBar dx ν =
      NumericalAnalysis.FiniteVolume.cflTimeStep ν dx (hermiteMaxWaveSpeed 3 M uBar TBar) := by
  rfl

/-- Post-convection intermediate cell state $\mathbf{f}^{n+1,\ast}$ of `Algorithm 1` on a uniform
grid of spacing `dx` under the CFL time step `hermiteFVMCFLTimeStep`. -/
noncomputable def hermiteFVMUniformConvectionStep (M : ℕ) (uBar : EuclideanSpace ℝ (Fin 3))
    (TBar dx ν : ℝ) (fCurr : (Fin 3 → ℤ) → MultiIndexBound 3 M → ℝ)
    (flux : Fin 3 → (Fin 3 → ℤ) → MultiIndexBound 3 M → ℝ) :
    (Fin 3 → ℤ) → MultiIndexBound 3 M → ℝ :=
  hermiteFVMConvectionStep 3 M (hermiteFVMCFLTimeStep M uBar TBar dx ν) (fun _ ↦ dx) fCurr flux

/-- Unfolding lemma for `hermiteFVMUniformConvectionStep`. -/
@[simp] theorem hermiteFVMUniformConvectionStep_def (M : ℕ) (uBar : EuclideanSpace ℝ (Fin 3))
    (TBar dx ν : ℝ) (fCurr : (Fin 3 → ℤ) → MultiIndexBound 3 M → ℝ)
    (flux : Fin 3 → (Fin 3 → ℤ) → MultiIndexBound 3 M → ℝ) :
    hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux =
      hermiteFVMConvectionStep 3 M (hermiteFVMCFLTimeStep M uBar TBar dx ν)
        (fun _ ↦ dx) fCurr flux := by
  rfl

/-- CFL stability and CFL-number identity for `hermiteFVMCFLTimeStep M uBar TBar dx ν`. -/
def SatisfiesUniformHermiteCFL (M : ℕ) (uBar : EuclideanSpace ℝ (Fin 3))
    (TBar dx ν : ℝ) : Prop :=
  let dt := hermiteFVMCFLTimeStep M uBar TBar dx ν
  0 < dt ∧
    NumericalAnalysis.FiniteVolume.SatisfiesCFLCondition
      dt dx (hermiteMaxWaveSpeed 3 M uBar TBar) ν ∧
    hermiteCFLNumber dt dx 3 M uBar TBar = ν ∧
    hermiteCFLNumber dt dx 3 M uBar TBar < 1

/-- Unfolding characterization of `SatisfiesUniformHermiteCFL`. -/
@[simp] theorem satisfiesUniformHermiteCFL_iff (M : ℕ) (uBar : EuclideanSpace ℝ (Fin 3))
    (TBar dx ν : ℝ) :
    SatisfiesUniformHermiteCFL M uBar TBar dx ν ↔
      (0 < hermiteFVMCFLTimeStep M uBar TBar dx ν ∧
        NumericalAnalysis.FiniteVolume.SatisfiesCFLCondition
          (hermiteFVMCFLTimeStep M uBar TBar dx ν) dx (hermiteMaxWaveSpeed 3 M uBar TBar) ν ∧
        hermiteCFLNumber (hermiteFVMCFLTimeStep M uBar TBar dx ν) dx 3 M uBar TBar = ν ∧
        hermiteCFLNumber (hermiteFVMCFLTimeStep M uBar TBar dx ν) dx 3 M uBar TBar < 1) := by
  rfl

/-- Cell-wise Step 2.6 BGK collision and asymptotic-preserving property for equilibrium moment
coefficients `Mq` at cell `k`: solves `SatisfiesBGKCollisionStep`, preserves Hermite conserved
moments and Step 2.3 macroscopic variables `(ρk, uk, ek)`, and relaxes to `Mq k` as `ε → 0⁺`. -/
def SatisfiesAlgorithm1CellStep {M : ℕ} (hM : 2 ≤ M) (uBar : EuclideanSpace ℝ (Fin 3))
    (TBar dt : ℝ) (fStar Mq : (Fin 3 → ℤ) → MultiIndexBound 3 M → ℝ)
    (k : Fin 3 → ℤ) : Prop :=
  let ρk := hermiteMacroDensity (fStar k)
  let uk := hermiteMacroVelocity uBar TBar (fStar k)
  let ek := hermiteMacroInternalEnergy 3 M uBar TBar (fStar k)
  let fNext := fun ε : ℝ ↦ hermiteFVMCollisionStep 3 M dt ε fStar Mq
  (∀ {ε : ℝ}, 0 < ε →
    SatisfiesBGKCollisionStep dt ε (fStar k) (fNext ε k) (Mq k) ∧
    fNext ε k ⟨0, by simp⟩ = fStar k ⟨0, by simp⟩ ∧
    (∀ d : Fin 3, fNext ε k (multiIndexSingle d 1 (by omega)) =
      fStar k (multiIndexSingle d 1 (by omega))) ∧
    ((∑ d : Fin 3, fNext ε k (multiIndexSingle d 2 hM)) =
      ∑ d : Fin 3, fStar k (multiIndexSingle d 2 hM)) ∧
    hermiteMacroDensity (fNext ε k) = ρk ∧
    hermiteMacroVelocity uBar TBar (fNext ε k) = uk ∧
    hermiteMacroInternalEnergy 3 M uBar TBar (fNext ε k) = ek) ∧
  Tendsto (fun ε : ℝ ↦ fNext ε k) (𝓝[>] 0) (𝓝 (Mq k))

/-- Unfolding characterization of `SatisfiesAlgorithm1CellStep`. -/
@[simp] theorem satisfiesAlgorithm1CellStep_iff {M : ℕ} (hM : 2 ≤ M)
    (uBar : EuclideanSpace ℝ (Fin 3)) (TBar dt : ℝ)
    (fStar Mq : (Fin 3 → ℤ) → MultiIndexBound 3 M → ℝ) (k : Fin 3 → ℤ) :
    SatisfiesAlgorithm1CellStep hM uBar TBar dt fStar Mq k ↔
      (∀ {ε : ℝ}, 0 < ε →
        SatisfiesBGKCollisionStep dt ε (fStar k)
          (hermiteFVMCollisionStep 3 M dt ε fStar Mq k) (Mq k) ∧
        hermiteFVMCollisionStep 3 M dt ε fStar Mq k ⟨0, by simp⟩ = fStar k ⟨0, by simp⟩ ∧
        (∀ d : Fin 3, hermiteFVMCollisionStep 3 M dt ε fStar Mq k
            (multiIndexSingle d 1 (by omega)) =
          fStar k (multiIndexSingle d 1 (by omega))) ∧
        ((∑ d : Fin 3, hermiteFVMCollisionStep 3 M dt ε fStar Mq k
            (multiIndexSingle d 2 hM)) =
          ∑ d : Fin 3, fStar k (multiIndexSingle d 2 hM)) ∧
        hermiteMacroDensity (hermiteFVMCollisionStep 3 M dt ε fStar Mq k) =
          hermiteMacroDensity (fStar k) ∧
        hermiteMacroVelocity uBar TBar (hermiteFVMCollisionStep 3 M dt ε fStar Mq k) =
          hermiteMacroVelocity uBar TBar (fStar k) ∧
        hermiteMacroInternalEnergy 3 M uBar TBar (hermiteFVMCollisionStep 3 M dt ε fStar Mq k) =
          hermiteMacroInternalEnergy 3 M uBar TBar (fStar k)) ∧
      Tendsto (fun ε : ℝ ↦ hermiteFVMCollisionStep 3 M dt ε fStar Mq k) (𝓝[>] 0) (𝓝 (Mq k)) := by
  rfl

/-- Periodic box `∏ d, [kMin d, kMax d]` of 3D finite-volume cell indices. -/
def hermiteFVMBox (kMin kMax : Fin 3 → ℤ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun d : Fin 3 ↦ Finset.Icc (kMin d) (kMax d)

/-- Unfolding lemma for `hermiteFVMBox`. -/
@[simp] theorem hermiteFVMBox_def (kMin kMax : Fin 3 → ℤ) :
    hermiteFVMBox kMin kMax =
      Fintype.piFinset fun d : Fin 3 ↦ Finset.Icc (kMin d) (kMax d) := by
  rfl

private lemma cfl_and_box_facts {M : ℕ} (hM : 2 ≤ M) (uBar : EuclideanSpace ℝ (Fin 3))
    {TBar dx ν : ℝ} (hTBar : 0 < TBar) (hdx : 0 < dx) (hν : 0 < ν) (hν1 : ν < 1)
    {kMin kMax : Fin 3 → ℤ} (hk : ∀ d : Fin 3, kMin d ≤ kMax d)
    (fCurr : (Fin 3 → ℤ) → MultiIndexBound 3 M → ℝ)
    (flux : Fin 3 → (Fin 3 → ℤ) → MultiIndexBound 3 M → ℝ)
    (hflux : ∀ (d : Fin 3) (k : Fin 3 → ℤ),
      flux d (Function.update k d (kMax d)) = flux d (Function.update k d (kMin d - 1))) :
    SatisfiesUniformHermiteCFL M uBar TBar dx ν ∧
    (∑ k ∈ hermiteFVMBox kMin kMax,
      hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux k =
      ∑ k ∈ hermiteFVMBox kMin kMax, fCurr k) := by
  have hM1 : 1 ≤ M := by omega
  have hdt := NumericalAnalysis.FiniteVolume.cflTimeStep_pos hν hdx
    (hermiteMaxWaveSpeed_pos_of_pos (by decide : 0 < 3) hM1 uBar hTBar)
  have hcfl := satisfiesCFLCondition_cflTimeStep_hermite hν hν1.le hdx (by decide : 0 < 3) hM1
    uBar hTBar
  have hnum := hermiteCFLNumber_cflTimeStep_eq ν hdx.ne' (by decide : 0 < 3) hM1 uBar hTBar
  have hbox := sum_box_hermiteFVMConvectionStep_eq_of_flux_eq 3 M
    (hermiteFVMCFLTimeStep M uBar TBar dx ν) (fun _ ↦ dx) fCurr flux hk hflux
  refine ⟨?_, ?_⟩
  · rw [satisfiesUniformHermiteCFL_iff, hermiteFVMCFLTimeStep_def]
    exact ⟨hdt, hcfl, hnum, by rw [hnum]; exact hν1⟩
  · rw [hermiteFVMBox_def, hermiteFVMUniformConvectionStep_def]
    exact hbox

/-- Shared Step 2.6 collision-update verification for any cell equilibrium coefficient family `Mq`
whose conserved moments (`0`, `e_d`, `∑ 2e_d`) match `fStar k` (`2 ≤ M`): solves
`SatisfiesBGKCollisionStep`, preserves both Hermite conserved moments and Step 2.3 macroscopic
variables `(ρ, u, e₀)`, and relaxes to `Mq k` as `ε → 0⁺`. -/
theorem algorithm1_conserved_fvm_collision_step {D M : ℕ} (hM : 2 ≤ M)
    (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) {dt : ℝ} (hdt : 0 < dt)
    (fStar Mq : (Fin D → ℤ) → MultiIndexBound D M → ℝ) (k : Fin D → ℤ)
    (h0 : Mq k ⟨0, by simp⟩ = fStar k ⟨0, by simp⟩)
    (h1 : ∀ d : Fin D, Mq k (multiIndexSingle d 1 (by omega)) =
      fStar k (multiIndexSingle d 1 (by omega)))
    (h2 : (∑ d : Fin D, Mq k (multiIndexSingle d 2 hM)) =
      ∑ d : Fin D, fStar k (multiIndexSingle d 2 hM)) :
    let fNext := fun ε : ℝ ↦ hermiteFVMCollisionStep D M dt ε fStar Mq
    (∀ {ε : ℝ}, 0 < ε →
      SatisfiesBGKCollisionStep dt ε (fStar k) (fNext ε k) (Mq k) ∧
      fNext ε k ⟨0, by simp⟩ = fStar k ⟨0, by simp⟩ ∧
      (∀ d : Fin D, fNext ε k (multiIndexSingle d 1 (by omega)) =
        fStar k (multiIndexSingle d 1 (by omega))) ∧
      ((∑ d : Fin D, fNext ε k (multiIndexSingle d 2 hM)) =
        ∑ d : Fin D, fStar k (multiIndexSingle d 2 hM)) ∧
      hermiteMacroDensity (fNext ε k) = hermiteMacroDensity (fStar k) ∧
      hermiteMacroVelocity uBar TBar (fNext ε k) = hermiteMacroVelocity uBar TBar (fStar k) ∧
      hermiteMacroInternalEnergy D M uBar TBar (fNext ε k) =
        hermiteMacroInternalEnergy D M uBar TBar (fStar k)) ∧
    Tendsto (fun ε : ℝ ↦ fNext ε k) (𝓝[>] 0) (𝓝 (Mq k)) := by
  intro fNext
  refine ⟨fun {ε} hε ↦ ?_, tendsto_hermiteFVMCollisionStep_at_zero D M hdt fStar Mq k⟩
  have hsum : ε + dt ≠ 0 := by linarith
  have hcol : SatisfiesBGKCollisionStep dt ε (fStar k) (fNext ε k) (Mq k) :=
    (satisfiesBGKCollisionStep_iff_eq_fvmCollisionStep D M hdt.ne' hε.ne' hsum fStar (fNext ε)
      Mq k).mpr rfl
  have hcv : ∀ α : MultiIndexBound D M,
      fNext ε k α = (ε / (ε + dt)) * fStar k α + (dt / (ε + dt)) * Mq k α := fun α ↦ by
    dsimp [fNext]
    rw [hermiteFVMCollisionStep_def, imex1CollisionExplicit_fn_apply]
  have hc0 : fNext ε k ⟨0, by simp⟩ = fStar k ⟨0, by simp⟩ := by
    rw [hcv, h0]; field_simp [hsum]
  have hc1 : ∀ d : Fin D, fNext ε k (multiIndexSingle d 1 (by omega)) =
      fStar k (multiIndexSingle d 1 (by omega)) := fun d ↦ by
    rw [hcv, h1 d]; field_simp [hsum]
  have hc2 : (∑ d : Fin D, fNext ε k (multiIndexSingle d 2 hM)) =
      ∑ d : Fin D, fStar k (multiIndexSingle d 2 hM) := by
    simp_rw [hcv, Finset.sum_add_distrib, ← Finset.mul_sum, h2]
    field_simp [hsum]
  have hρ_eq : hermiteMacroDensity (fNext ε k) = hermiteMacroDensity (fStar k) := by
    rw [hermiteMacroDensity_apply, hermiteMacroDensity_apply, hc0]
  have hu_eq : hermiteMacroVelocity uBar TBar (fNext ε k) =
      hermiteMacroVelocity uBar TBar (fStar k) := by
    ext d
    rw [hermiteMacroVelocity_apply, hermiteMacroVelocity_apply, hρ_eq,
      extendMomentZero_single (hm := (by omega : 1 ≤ M)),
      extendMomentZero_single (hm := (by omega : 1 ≤ M)), hc1 d]
  have he_eq : hermiteMacroInternalEnergy D M uBar TBar (fNext ε k) =
      hermiteMacroInternalEnergy D M uBar TBar (fStar k) := by
    rw [hermiteMacroInternalEnergy_def, hermiteMacroInternalEnergy_def, hρ_eq, hu_eq]
    simp_rw [extendMomentZero_single (hm := hM)]
    rw [hc2]
  exact ⟨hcol, hc0, hc1, hc2, hρ_eq, hu_eq, he_eq⟩

private lemma hermite_single_step_of_conserved_coe {M : ℕ} (hM : 2 ≤ M)
    (uBar : EuclideanSpace ℝ (Fin 3)) (TBar dx ν : ℝ)
    (hcfl : SatisfiesUniformHermiteCFL M uBar TBar dx ν)
    (fStar Mq : (Fin 3 → ℤ) → MultiIndexBound 3 M → ℝ) (k : Fin 3 → ℤ)
    (mRaw : (Fin 3 → ℕ) → ℝ) (hMq : ∀ α : MultiIndexBound 3 M, Mq k α = mRaw α.1)
    (hc0 : mRaw 0 = fStar k ⟨0, by simp⟩)
    (hc1 : ∀ d : Fin 3, mRaw (Pi.single d 1) = fStar k (multiIndexSingle d 1 (by omega)))
    (hc2 : (∑ d : Fin 3, mRaw (Pi.single d 2)) = ∑ d : Fin 3, fStar k (multiIndexSingle d 2 hM)) :
    SatisfiesAlgorithm1CellStep hM uBar TBar (hermiteFVMCFLTimeStep M uBar TBar dx ν)
      fStar Mq k := by
  have hdt : 0 < hermiteFVMCFLTimeStep M uBar TBar dx ν :=
    ((satisfiesUniformHermiteCFL_iff M uBar TBar dx ν).mp hcfl).1
  have hc0' : Mq k ⟨0, by simp⟩ = fStar k ⟨0, by simp⟩ := by rw [hMq, hc0]
  have hc1' : ∀ d : Fin 3, Mq k (multiIndexSingle d 1 (by omega)) =
      fStar k (multiIndexSingle d 1 (by omega)) := fun d ↦ by
    rw [hMq, multiIndexSingle_coe, hc1 d]
  have hc2' : (∑ d : Fin 3, Mq k (multiIndexSingle d 2 hM)) =
      ∑ d : Fin 3, fStar k (multiIndexSingle d 2 hM) := by
    simp_rw [hMq, multiIndexSingle_coe]; exact hc2
  exact algorithm1_conserved_fvm_collision_step hM uBar TBar hdt fStar Mq k hc0' hc1' hc2'

end Helpers

/-! ### Section 2: Full-Regime `Algorithm 1` Verification (`algo:algBGK`) -/

section Algorithm1FullRegime

/-- `Algorithm 1` single time-step verification in `D = 3` (`2 ≤ M`)
for a classical gas (`θ₀ = 0`): verifies CFL stability, multi-D HLL box conservation, Step 2.3
macroscopic recovery from `fStar`, unique `MeasureTheory.globalMaxwellian` equilibrium (`z = ρ
(2πT)^{-3/2}`, `T = (2/3) e₀`), Hermite expansion `\eqref{eq:M_q_q}`, explicit collision update
with Hermite & macroscopic conservation, and asymptotic relaxation to `Mq` as `ε → 0⁺`. -/
theorem algorithm1_classical_single_step {M : ℕ} (hM : 2 ≤ M)
    (uBar : EuclideanSpace ℝ (Fin 3)) {TBar dx ν : ℝ}
    (hTBar : 0 < TBar) (hdx : 0 < dx) (hν : 0 < ν) (hν1 : ν < 1)
    {kMin kMax : Fin 3 → ℤ} (hk : ∀ d : Fin 3, kMin d ≤ kMax d)
    (fCurr : (Fin 3 → ℤ) → MultiIndexBound 3 M → ℝ)
    (flux : Fin 3 → (Fin 3 → ℤ) → MultiIndexBound 3 M → ℝ)
    (hflux : ∀ (d : Fin 3) (k : Fin 3 → ℤ),
      flux d (Function.update k d (kMax d)) = flux d (Function.update k d (kMin d - 1)))
    (hρ : ∀ k : Fin 3 → ℤ,
      0 < hermiteMacroDensity (hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux k))
    (he₀ : ∀ k : Fin 3 → ℤ,
      0 < hermiteMacroInternalEnergy 3 M uBar TBar
        (hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux k)) :
    SatisfiesUniformHermiteCFL M uBar TBar dx ν ∧
    (∑ k ∈ hermiteFVMBox kMin kMax,
        hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux k =
      ∑ k ∈ hermiteFVMBox kMin kMax, fCurr k) ∧
    (∀ k : Fin 3 → ℤ,
      let fStar := hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux
      let dt := hermiteFVMCFLTimeStep M uBar TBar dx ν
      let ρk := hermiteMacroDensity (fStar k)
      let uk := hermiteMacroVelocity uBar TBar (fStar k)
      let ek := hermiteMacroInternalEnergy 3 M uBar TBar (fStar k)
      let Tk := (2 / (3 : ℝ)) * ek
      let zk := ρk * (2 * Real.pi * Tk) ^ (-(3 : ℝ) / 2)
      let MqDist := MeasureTheory.globalMaxwellian ρk uk Tk
      let Mq := fun k' : Fin 3 → ℤ ↦ fun α : MultiIndexBound 3 M ↦
        hermiteCoeff uBar TBar
          (MeasureTheory.globalMaxwellian (hermiteMacroDensity (fStar k'))
            (hermiteMacroVelocity uBar TBar (fStar k'))
            ((2 / (3 : ℝ)) * hermiteMacroInternalEnergy 3 M uBar TBar (fStar k'))) α.1
      0 < Tk ∧ 0 < zk ∧ MqDist = quantumMaxwellian zk uk Tk 0 ∧
        MatchesMacroMoments MqDist (hermiteCellDist uBar TBar M (fStar k)) ∧
        (∀ {ρ' T' : ℝ} {u' : EuclideanSpace ℝ (Fin 3)}, 0 < ρ' → 0 < T' →
          MatchesMacroMoments (MeasureTheory.globalMaxwellian ρ' u' T')
            (hermiteCellDist uBar TBar M (fStar k)) → ρ' = ρk ∧ u' = uk ∧ T' = Tk) ∧
        (∀ α : MultiIndexBound 3 M, Mq k α = (∏ d : Fin 3, ((α.1 d)! : ℝ))⁻¹ *
          ∑ β ∈ multiIndexBox α.1, hermiteShiftCoeff (uBar - uk) TBar α.1 β *
            maxwellianMonomialMoment zk 0 Tk 0 β) ∧
        SatisfiesAlgorithm1CellStep hM uBar TBar dt fStar Mq k) := by
  obtain ⟨hcfl, hbox⟩ := cfl_and_box_facts hM uBar hTBar hdx hν hν1 hk fCurr flux hflux
  refine ⟨hcfl, hbox, ?_⟩
  intro k fStar dt
  let ρk := hermiteMacroDensity (fStar k)
  let uk := hermiteMacroVelocity uBar TBar (fStar k)
  let ek := hermiteMacroInternalEnergy 3 M uBar TBar (fStar k)
  let Tk := (2 / (3 : ℝ)) * ek
  let zk := ρk * (2 * Real.pi * Tk) ^ (-(3 : ℝ) / 2)
  let MqDist := MeasureTheory.globalMaxwellian ρk uk Tk
  let Mq := fun k' : Fin 3 → ℤ ↦ fun α : MultiIndexBound 3 M ↦
    hermiteCoeff uBar TBar
      (MeasureTheory.globalMaxwellian (hermiteMacroDensity (fStar k'))
        (hermiteMacroVelocity uBar TBar (fStar k'))
        ((2 / (3 : ℝ)) * hermiteMacroInternalEnergy 3 M uBar TBar (fStar k'))) α.1
  obtain ⟨hTk, hzk, hq_eq, hM0, hM1, hM2, hMρ, hMu, hMe, hmom_fn, huniq_fn⟩ :=
    classical_globalMaxwellian_moments (by decide : 0 < 3) (hρ k) (he₀ k) uk
  have hmom := hmom_fn (g := hermiteCellDist uBar TBar M (fStar k))
    (macroDensity_hermiteCellDist uBar hTBar M (fStar k))
    (macroVelocity_hermiteCellDist uBar hTBar M (hρ k).ne')
    (macroInternalEnergy_hermiteCellDist uBar hTBar M (hρ k).ne')
  have huniq : ∀ {ρ' T' : ℝ} {u' : EuclideanSpace ℝ (Fin 3)}, 0 < ρ' → 0 < T' →
      MatchesMacroMoments (MeasureTheory.globalMaxwellian ρ' u' T')
        (hermiteCellDist uBar TBar M (fStar k)) → ρ' = ρk ∧ u' = uk ∧ T' = Tk := by
    intro ρ' T' u' hρ' hT' hm'
    obtain ⟨hmρ, hmu, hme⟩ := macro_eq_of_matchesMacroMoments hm'
    exact huniq_fn hρ' hT' (hmρ.trans (macroDensity_hermiteCellDist uBar hTBar M (fStar k)))
      (hmu.trans (macroVelocity_hermiteCellDist uBar hTBar M (hρ k).ne'))
      (hme.trans (macroInternalEnergy_hermiteCellDist uBar hTBar M (hρ k).ne'))
  have hcoeff : ∀ α : MultiIndexBound 3 M, Mq k α = (∏ d : Fin 3, ((α.1 d)! : ℝ))⁻¹ *
      ∑ β ∈ multiIndexBox α.1, hermiteShiftCoeff (uBar - uk) TBar α.1 β *
        maxwellianMonomialMoment zk 0 Tk 0 β := fun α ↦ by
    have heq := hermiteCoeff_quantumMaxwellian (θ₀ := 0) hzk hTk (by positivity) uk uBar TBar α.1
    rw [hq_eq] at heq
    exact heq
  obtain ⟨hc0, hc1, hc2⟩ := hermiteCoeff_conserved_eq_of_macro_eq hTBar hM (hρ k).ne'
    hM0 hM1 hM2 hMρ hMu hMe
  have hstep := hermite_single_step_of_conserved_coe hM uBar TBar dx ν hcfl fStar Mq k _
    (fun _ ↦ rfl) hc0 hc1 hc2
  exact ⟨hTk, hzk, hq_eq.symm, hmom, huniq, hcoeff, hstep⟩

/-- `Algorithm 1` single time-step verification in `D = 3` (`2 ≤ M`)
for a Fermi–Dirac gas (`0 < θ₀`) operating directly on the Step 2.2 Hermite moments `fStar`:
recovers `(ρ, u, e₀)` via Step 2.3 (`\eqref{eq:exp-macro}`), solves `\eqref{eq:z_T}` uniquely
for `(z, T)`, evaluates `\eqref{eq:M_q_q}`, advances `\eqref{eq:col_fin}`, preserves Hermite &
macroscopic moments, and relaxes as `ε → 0⁺`. -/
theorem algorithm1_fermi_single_step {M : ℕ} (hM : 2 ≤ M)
    (uBar : EuclideanSpace ℝ (Fin 3)) {TBar θ₀ dx ν : ℝ}
    (hTBar : 0 < TBar) (hθ : 0 < θ₀) (hdx : 0 < dx) (hν : 0 < ν) (hν1 : ν < 1)
    {kMin kMax : Fin 3 → ℤ} (hk : ∀ d : Fin 3, kMin d ≤ kMax d)
    (fCurr : (Fin 3 → ℤ) → MultiIndexBound 3 M → ℝ)
    (flux : Fin 3 → (Fin 3 → ℤ) → MultiIndexBound 3 M → ℝ)
    (hflux : ∀ (d : Fin 3) (k : Fin 3 → ℤ),
      flux d (Function.update k d (kMax d)) = flux d (Function.update k d (kMin d - 1)))
    (hρ : ∀ k : Fin 3 → ℤ,
      0 < hermiteMacroDensity (hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux k))
    (he₀ : ∀ k : Fin 3 → ℤ,
      0 < hermiteMacroInternalEnergy 3 M uBar TBar
        (hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux k))
    (hpauli : ∀ k : Fin 3 → ℤ,
      let fStar := hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux
      θ₀ * hermiteMacroDensity (fStar k) *
        (3 / (4 * Real.pi * hermiteMacroInternalEnergy 3 M uBar TBar (fStar k))) ^ (3 / 2 : ℝ) <
        (5 / 3 : ℝ) * Real.sqrt (10 / Real.pi)) :
    SatisfiesUniformHermiteCFL M uBar TBar dx ν ∧
    (∑ k ∈ hermiteFVMBox kMin kMax,
        hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux k =
      ∑ k ∈ hermiteFVMBox kMin kMax, fCurr k) ∧
    (∀ k : Fin 3 → ℤ,
      let fStar := hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux
      let ρk := hermiteMacroDensity (fStar k)
      let uk := hermiteMacroVelocity uBar TBar (fStar k)
      let ek := hermiteMacroInternalEnergy 3 M uBar TBar (fStar k)
      ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
        MatchesMacroMoments (quantumMaxwellian p.1 uk p.2 θ₀)
          (hermiteCellDist uBar TBar M (fStar k)) ∧
        SatisfiesNonlinearSystem 3 ρk ek θ₀ p.1 p.2) ∧
    (∀ (k : Fin 3 → ℤ) {z T : ℝ}, 0 < z → 0 < T →
      let fStar := hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux
      let dt := hermiteFVMCFLTimeStep M uBar TBar dx ν
      let ρk := hermiteMacroDensity (fStar k)
      let uk := hermiteMacroVelocity uBar TBar (fStar k)
      let ek := hermiteMacroInternalEnergy 3 M uBar TBar (fStar k)
      SatisfiesNonlinearSystem 3 ρk ek θ₀ z T →
      let Mq := fun _ : Fin 3 → ℤ ↦ fun α : MultiIndexBound 3 M ↦
        hermiteCoeff uBar TBar (quantumMaxwellian z uk T θ₀) α.1
      (∀ α : MultiIndexBound 3 M, Mq k α = (∏ d : Fin 3, ((α.1 d)! : ℝ))⁻¹ *
        ∑ β ∈ multiIndexBox α.1, hermiteShiftCoeff (uBar - uk) TBar α.1 β *
          maxwellianMonomialMoment z 0 T θ₀ β) ∧
      SatisfiesAlgorithm1CellStep hM uBar TBar dt fStar Mq k) := by
  obtain ⟨hcfl, hbox⟩ := cfl_and_box_facts hM uBar hTBar hdx hν hν1 hk fCurr flux hflux
  refine ⟨hcfl, hbox, ?_, ?_⟩
  · intro k fStar
    let ρk := hermiteMacroDensity (fStar k)
    let uk := hermiteMacroVelocity uBar TBar (fStar k)
    let ek := hermiteMacroInternalEnergy 3 M uBar TBar (fStar k)
    let fDist := hermiteCellDist uBar TBar M (fStar k)
    obtain ⟨⟨z₀, T₀⟩, ⟨hz₀, hT₀, hsys₀⟩, huniq⟩ :=
      existsUnique_sol_fermi_nonlinearSystem hθ (hρ k) (he₀ k) (hpauli k)
    have hm_sys : SatisfiesNonlinearSystem 3 (macroDensity fDist) (macroInternalEnergy fDist)
        θ₀ z₀ T₀ := by
      rwa [macroDensity_hermiteCellDist uBar hTBar M (fStar k),
        macroInternalEnergy_hermiteCellDist uBar hTBar M (hρ k).ne']
    have hmom₀ : MatchesMacroMoments (quantumMaxwellian z₀ uk T₀ θ₀) fDist := by
      have hu_eq : uk = macroVelocity fDist :=
        (macroVelocity_hermiteCellDist uBar hTBar M (hρ k).ne').symm
      rw [hu_eq]
      exact (matchesMacroMoments_quantumMaxwellian_iff_satisfiesNonlinearSystem hz₀ hT₀ hθ.ne'
        (Or.inl ⟨by nlinarith, by decide⟩)).mpr hm_sys
    refine ⟨(z₀, T₀), ⟨hz₀, hT₀, hmom₀, hsys₀⟩, ?_⟩
    rintro ⟨z, T⟩ ⟨hz, hT, _, hsys⟩
    exact huniq (z, T) ⟨hz, hT, hsys⟩
  · intro k z T hz hT fStar dt ρk uk ek hsys
    let fDist := hermiteCellDist uBar TBar M (fStar k)
    let MqDist := quantumMaxwellian z uk T θ₀
    let Mq := fun _ : Fin 3 → ℤ ↦ fun α : MultiIndexBound 3 M ↦
      hermiteCoeff uBar TBar MqDist α.1
    have hθz : 0 < z⁻¹ + θ₀ := by positivity
    have hcoeff : ∀ α : MultiIndexBound 3 M, Mq k α = (∏ d : Fin 3, ((α.1 d)! : ℝ))⁻¹ *
        ∑ β ∈ multiIndexBox α.1, hermiteShiftCoeff (uBar - uk) TBar α.1 β *
          maxwellianMonomialMoment z 0 T θ₀ β := fun α ↦
      hermiteCoeff_quantumMaxwellian hz hT hθz uk uBar TBar α.1
    have hm_sys : SatisfiesNonlinearSystem 3 (macroDensity fDist) (macroInternalEnergy fDist)
        θ₀ z T := by
      rwa [macroDensity_hermiteCellDist uBar hTBar M (fStar k),
        macroInternalEnergy_hermiteCellDist uBar hTBar M (hρ k).ne']
    have hmom : MatchesMacroMoments MqDist fDist := by
      have hu_eq : uk = macroVelocity fDist :=
        (macroVelocity_hermiteCellDist uBar hTBar M (hρ k).ne').symm
      dsimp [MqDist]; rw [hu_eq]
      exact (matchesMacroMoments_quantumMaxwellian_iff_satisfiesNonlinearSystem hz hT hθ.ne'
        (Or.inl ⟨by nlinarith, by decide⟩)).mpr hm_sys
    obtain ⟨hMρ, hMu, hMe⟩ := macro_eq_of_matchesMacroMoments hmom
    rw [macroDensity_hermiteCellDist uBar hTBar M (fStar k)] at hMρ
    rw [macroVelocity_hermiteCellDist uBar hTBar M (hρ k).ne'] at hMu
    rw [macroInternalEnergy_hermiteCellDist uBar hTBar M (hρ k).ne'] at hMe
    obtain ⟨h0, h1, h2⟩ := quantumMaxwellian_three_coord_integrable θ₀ hz hT (by nlinarith) uk
    obtain ⟨hc0, hc1, hc2⟩ :=
      hermiteCoeff_conserved_eq_of_macro_eq hTBar hM (hρ k).ne' h0 h1 h2 hMρ hMu hMe
    exact ⟨hcoeff, hermite_single_step_of_conserved_coe hM uBar TBar dx ν hcfl fStar _ k _
      (fun _ ↦ rfl) hc0 hc1 hc2⟩

/-- Corollary of `algorithm1_fermi_single_step` for cells realizing continuous
`IsPauliBounded θ₀` velocity distributions `fVelCell k` matching `fStar k` up to moment order `2`:
Lemma 1 (`fermi_pauli_moment_ineq` and `fermi_pauli_moment_strict_ineq_of_continuous`) automatically
deduces `0 < e₀` and the strict Pauli realizability inequality without external assumptions. -/
theorem algorithm1_fermi_from_continuous_vel_single_step {M : ℕ} (hM : 2 ≤ M)
    (uBar : EuclideanSpace ℝ (Fin 3)) {TBar θ₀ dx ν : ℝ}
    (hTBar : 0 < TBar) (hθ : 0 < θ₀) (hdx : 0 < dx) (hν : 0 < ν) (hν1 : ν < 1)
    {kMin kMax : Fin 3 → ℤ} (hk : ∀ d : Fin 3, kMin d ≤ kMax d)
    (fCurr : (Fin 3 → ℤ) → MultiIndexBound 3 M → ℝ)
    (flux : Fin 3 → (Fin 3 → ℤ) → MultiIndexBound 3 M → ℝ)
    (hflux : ∀ (d : Fin 3) (k : Fin 3 → ℤ),
      flux d (Function.update k d (kMax d)) = flux d (Function.update k d (kMin d - 1)))
    (fVelCell : (Fin 3 → ℤ) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf_cont : ∀ k, Continuous (fVelCell k))
    (hf_pauli : ∀ k, IsPauliBounded θ₀ (fVelCell k))
    (hf_int : ∀ k, Integrable (fVelCell k))
    (hf_v_int : ∀ k (d : Fin 3), Integrable (fun v ↦ v d * fVelCell k v))
    (hf_v2_int : ∀ k (d : Fin 3), Integrable (fun v ↦ (v d) ^ 2 * fVelCell k v))
    (hf_rho : ∀ k, 0 < macroDensity (fVelCell k))
    (hf_match : ∀ k (α : MultiIndexBound 3 M), ∑ d : Fin 3, α.1 d ≤ 2 →
      hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux k α =
        hermiteCoeff uBar TBar (fVelCell k) α.1) :
    SatisfiesUniformHermiteCFL M uBar TBar dx ν ∧
    (∑ k ∈ hermiteFVMBox kMin kMax,
        hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux k =
      ∑ k ∈ hermiteFVMBox kMin kMax, fCurr k) ∧
    (∀ k : Fin 3 → ℤ,
      let fStar := hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux
      0 < hermiteMacroDensity (fStar k) ∧
      0 < hermiteMacroInternalEnergy 3 M uBar TBar (fStar k) ∧
      θ₀ * hermiteMacroDensity (fStar k) *
        (3 / (4 * Real.pi * hermiteMacroInternalEnergy 3 M uBar TBar (fStar k))) ^ (3 / 2 : ℝ) <
        (5 / 3 : ℝ) * Real.sqrt (10 / Real.pi) ∧
      ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
        MatchesMacroMoments (quantumMaxwellian p.1 (macroVelocity (fVelCell k)) p.2 θ₀)
          (fVelCell k) ∧
        MatchesMacroMoments (quantumMaxwellian p.1 (hermiteMacroVelocity uBar TBar (fStar k)) p.2
          θ₀) (hermiteCellDist uBar TBar M (fStar k)) ∧
        SatisfiesNonlinearSystem 3 (hermiteMacroDensity (fStar k))
          (hermiteMacroInternalEnergy 3 M uBar TBar (fStar k)) θ₀ p.1 p.2) := by
  have hmacro : ∀ k : Fin 3 → ℤ,
      macroDensity (fVelCell k) = hermiteMacroDensity
        (hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux k) ∧
      macroVelocity (fVelCell k) = hermiteMacroVelocity uBar TBar
        (hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux k) ∧
      macroInternalEnergy (fVelCell k) = hermiteMacroInternalEnergy 3 M uBar TBar
        (hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux k) :=
    fun k ↦ macro_eq_hermiteMacro_of_hermiteCoeff_eq hTBar hM (hf_int k) (hf_v_int k) (hf_v2_int k)
      (hf_rho k).ne' (hf_match k)
  have hρ : ∀ k : Fin 3 → ℤ,
      0 < hermiteMacroDensity (hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux k) :=
    fun k ↦ by rw [← (hmacro k).1]; exact hf_rho k
  have hf2_int : ∀ k : Fin 3 → ℤ,
      Integrable (fun v ↦ ‖v - macroVelocity (fVelCell k)‖ ^ 2 * fVelCell k v) := fun k ↦
    integrable_norm_sub_sq_mul_of_moments (hf_int k) (hf_v_int k) (hf_v2_int k) _
  have hle_strict : ∀ k : Fin 3 → ℤ,
      0 < hermiteMacroInternalEnergy 3 M uBar TBar
          (hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux k) ∧
      θ₀ * hermiteMacroDensity (hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux k) *
        (3 / (4 * Real.pi * hermiteMacroInternalEnergy 3 M uBar TBar
          (hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux k))) ^ (3 / 2 : ℝ) <
        (5 / 3 : ℝ) * Real.sqrt (10 / Real.pi) := fun k ↦ by
    obtain ⟨he_vel, _⟩ :=
      fermi_pauli_moment_ineq hθ (hf_pauli k) (hf_int k) (hf2_int k) (hf_rho k)
    have hlt_vel := fermi_pauli_moment_strict_ineq_of_continuous hθ (hf_cont k) (hf_pauli k)
      (hf_int k) (hf2_int k) (hf_rho k)
    rw [← (hmacro k).1, ← (hmacro k).2.2]
    exact ⟨he_vel, hlt_vel⟩
  obtain ⟨hcfl, hbox, hsol, _⟩ := algorithm1_fermi_single_step hM uBar hTBar hθ hdx hν hν1 hk
    fCurr flux hflux hρ (fun k ↦ (hle_strict k).1) (fun k ↦ (hle_strict k).2)
  refine ⟨hcfl, hbox, ?_⟩
  intro k fStar
  refine ⟨hρ k, (hle_strict k).1, (hle_strict k).2, ?_⟩
  dsimp [fStar]
  obtain ⟨p₀, ⟨hp1, hp2, hm_cell, hsys₀⟩, huniq⟩ := hsol k
  have hm_vel : MatchesMacroMoments (quantumMaxwellian p₀.1 (macroVelocity (fVelCell k)) p₀.2 θ₀)
      (fVelCell k) := by
    have hm_sys : SatisfiesNonlinearSystem 3 (macroDensity (fVelCell k))
        (macroInternalEnergy (fVelCell k)) θ₀ p₀.1 p₀.2 := by
      rwa [(hmacro k).1, (hmacro k).2.2]
    exact (matchesMacroMoments_quantumMaxwellian_iff_satisfiesNonlinearSystem hp1 hp2 hθ.ne'
      (Or.inl ⟨by nlinarith, by decide⟩)).mpr hm_sys
  refine ⟨p₀, ⟨hp1, hp2, hm_vel, hm_cell, hsys₀⟩, ?_⟩
  rintro p ⟨hp1', hp2', _, hm_cell', hsys'⟩
  exact huniq p ⟨hp1', hp2', hm_cell', hsys'⟩

/-- `Algorithm 1` single time-step verification in `D = 3` (`2 ≤ M`)
for a subcritical or critical normal Bose–Einstein gas (`θ₀ < 0`,
`|\theta_0| \rho (3 / (4\pi e_0))^{3/2} \le \mathcal{B}(1)`): handles both `-1 < z θ₀` and the
critical Bose limit `z = -θ₀⁻¹`. -/
theorem algorithm1_bose_normal_single_step {M : ℕ} (hM : 2 ≤ M)
    (uBar : EuclideanSpace ℝ (Fin 3)) {TBar θ₀ dx ν : ℝ}
    (hTBar : 0 < TBar) (hθ : θ₀ < 0) (hdx : 0 < dx) (hν : 0 < ν) (hν1 : ν < 1)
    {kMin kMax : Fin 3 → ℤ} (hk : ∀ d : Fin 3, kMin d ≤ kMax d)
    (fCurr : (Fin 3 → ℤ) → MultiIndexBound 3 M → ℝ)
    (flux : Fin 3 → (Fin 3 → ℤ) → MultiIndexBound 3 M → ℝ)
    (hflux : ∀ (d : Fin 3) (k : Fin 3 → ℤ),
      flux d (Function.update k d (kMax d)) = flux d (Function.update k d (kMin d - 1)))
    (hρ : ∀ k : Fin 3 → ℤ,
      0 < hermiteMacroDensity (hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux k))
    (he₀ : ∀ k : Fin 3 → ℤ,
      0 < hermiteMacroInternalEnergy 3 M uBar TBar
        (hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux k))
    (hbose : ∀ k : Fin 3 → ℤ,
      let fStar := hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux
      |θ₀| * hermiteMacroDensity (fStar k) *
        (3 / (4 * Real.pi * hermiteMacroInternalEnergy 3 M uBar TBar (fStar k))) ^ (3 / 2 : ℝ) ≤
        boseRatio 1) :
    SatisfiesUniformHermiteCFL M uBar TBar dx ν ∧
    (∑ k ∈ hermiteFVMBox kMin kMax,
        hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux k =
      ∑ k ∈ hermiteFVMBox kMin kMax, fCurr k) ∧
    (∀ k : Fin 3 → ℤ,
      let fStar := hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux
      let ρk := hermiteMacroDensity (fStar k)
      let uk := hermiteMacroVelocity uBar TBar (fStar k)
      let ek := hermiteMacroInternalEnergy 3 M uBar TBar (fStar k)
      ∃! p : ℝ × ℝ, 0 < p.1 ∧ p.1 ≤ -θ₀⁻¹ ∧ 0 < p.2 ∧
        MatchesMacroMoments (quantumMaxwellian p.1 uk p.2 θ₀)
          (hermiteCellDist uBar TBar M (fStar k)) ∧
        SatisfiesNonlinearSystem 3 ρk ek θ₀ p.1 p.2) ∧
    (∀ (k : Fin 3 → ℤ) {z T : ℝ}, 0 < z → z ≤ -θ₀⁻¹ → 0 < T →
      let fStar := hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux
      let dt := hermiteFVMCFLTimeStep M uBar TBar dx ν
      let ρk := hermiteMacroDensity (fStar k)
      let uk := hermiteMacroVelocity uBar TBar (fStar k)
      let ek := hermiteMacroInternalEnergy 3 M uBar TBar (fStar k)
      SatisfiesNonlinearSystem 3 ρk ek θ₀ z T →
      let Mq := fun _ : Fin 3 → ℤ ↦ fun α : MultiIndexBound 3 M ↦
        hermiteCoeff uBar TBar (quantumMaxwellian z uk T θ₀) α.1
      (∀ α : MultiIndexBound 3 M, Mq k α = (∏ d : Fin 3, ((α.1 d)! : ℝ))⁻¹ *
        ∑ β ∈ multiIndexBox α.1, hermiteShiftCoeff (uBar - uk) TBar α.1 β *
          maxwellianMonomialMoment z 0 T θ₀ β) ∧
      SatisfiesAlgorithm1CellStep hM uBar TBar dt fStar Mq k) := by
  obtain ⟨hcfl, hbox⟩ := cfl_and_box_facts hM uBar hTBar hdx hν hν1 hk fCurr flux hflux
  refine ⟨hcfl, hbox, ?_, ?_⟩
  · intro k fStar
    let ρk := hermiteMacroDensity (fStar k)
    let uk := hermiteMacroVelocity uBar TBar (fStar k)
    let ek := hermiteMacroInternalEnergy 3 M uBar TBar (fStar k)
    let fDist := hermiteCellDist uBar TBar M (fStar k)
    obtain ⟨⟨z₀, T₀⟩, ⟨hz₀, hz₀_le, hT₀, hsys₀⟩, huniq⟩ :=
      existsUnique_sol_bose_nonlinearSystem hθ (hρ k) (he₀ k) (hbose k)
    have hdom₀ : (-1 < z₀ * θ₀ ∧ 0 < 3) ∨ (z₀ * θ₀ = -1 ∧ 3 ≤ 3) := by
      have hle : -1 ≤ z₀ * θ₀ := by
        have h1 : (-θ₀⁻¹) * (-θ₀) = 1 := by field_simp [hθ.ne]
        nlinarith [mul_le_mul_of_nonneg_right hz₀_le (neg_pos.mpr hθ).le]
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl ⟨hlt, by decide⟩
      · exact Or.inr ⟨heq.symm, by decide⟩
    have hm_sys : SatisfiesNonlinearSystem 3 (macroDensity fDist) (macroInternalEnergy fDist)
        θ₀ z₀ T₀ := by
      rwa [macroDensity_hermiteCellDist uBar hTBar M (fStar k),
        macroInternalEnergy_hermiteCellDist uBar hTBar M (hρ k).ne']
    have hmom₀ : MatchesMacroMoments (quantumMaxwellian z₀ uk T₀ θ₀) fDist := by
      have hu_eq : uk = macroVelocity fDist :=
        (macroVelocity_hermiteCellDist uBar hTBar M (hρ k).ne').symm
      rw [hu_eq]
      exact (matchesMacroMoments_quantumMaxwellian_iff_satisfiesNonlinearSystem hz₀ hT₀ hθ.ne
        hdom₀).mpr hm_sys
    refine ⟨(z₀, T₀), ⟨hz₀, hz₀_le, hT₀, hmom₀, hsys₀⟩, ?_⟩
    rintro ⟨z, T⟩ ⟨hz, hz_le, hT, _, hsys⟩
    exact huniq (z, T) ⟨hz, hz_le, hT, hsys⟩
  · intro k z T hz hz_le hT fStar dt ρk uk ek hsys
    let fDist := hermiteCellDist uBar TBar M (fStar k)
    let MqDist := quantumMaxwellian z uk T θ₀
    let Mq := fun _ : Fin 3 → ℤ ↦ fun α : MultiIndexBound 3 M ↦
      hermiteCoeff uBar TBar MqDist α.1
    have hdom_le : -1 ≤ z * θ₀ := by
      have h1 : (-θ₀⁻¹) * (-θ₀) = 1 := by field_simp [hθ.ne]
      nlinarith [mul_le_mul_of_nonneg_right hz_le (neg_pos.mpr hθ).le]
    have hdom : -1 < z * θ₀ ∨ (z * θ₀ = -1 ∧ 3 ≤ 3) :=
      (lt_or_eq_of_le hdom_le).elim Or.inl fun h ↦ Or.inr ⟨h.symm, by decide⟩
    have hdom' : (-1 < z * θ₀ ∧ 0 < 3) ∨ (z * θ₀ = -1 ∧ 3 ≤ 3) :=
      hdom.elim (fun h ↦ Or.inl ⟨h, by decide⟩) Or.inr
    have hcoeff : ∀ α : MultiIndexBound 3 M, Mq k α = (∏ d : Fin 3, ((α.1 d)! : ℝ))⁻¹ *
        ∑ β ∈ multiIndexBox α.1, hermiteShiftCoeff (uBar - uk) TBar α.1 β *
          maxwellianMonomialMoment z 0 T θ₀ β := fun α ↦
      hermiteCoeff_quantumMaxwellian_of_le hz hT hdom uk uBar TBar α.1
    have hm_sys : SatisfiesNonlinearSystem 3 (macroDensity fDist) (macroInternalEnergy fDist)
        θ₀ z T := by
      rwa [macroDensity_hermiteCellDist uBar hTBar M (fStar k),
        macroInternalEnergy_hermiteCellDist uBar hTBar M (hρ k).ne']
    have hmom : MatchesMacroMoments MqDist fDist := by
      have hu_eq : uk = macroVelocity fDist :=
        (macroVelocity_hermiteCellDist uBar hTBar M (hρ k).ne').symm
      dsimp [MqDist]; rw [hu_eq]
      exact (matchesMacroMoments_quantumMaxwellian_iff_satisfiesNonlinearSystem hz hT hθ.ne
        hdom').mpr hm_sys
    obtain ⟨hMρ, hMu, hMe⟩ := macro_eq_of_matchesMacroMoments hmom
    rw [macroDensity_hermiteCellDist uBar hTBar M (fStar k)] at hMρ
    rw [macroVelocity_hermiteCellDist uBar hTBar M (hρ k).ne'] at hMu
    rw [macroInternalEnergy_hermiteCellDist uBar hTBar M (hρ k).ne'] at hMe
    obtain ⟨h0, h1, h2⟩ := quantumMaxwellian_three_coord_integrable θ₀ hz hT hdom_le uk
    obtain ⟨hc0, hc1, hc2⟩ :=
      hermiteCoeff_conserved_eq_of_macro_eq hTBar hM (hρ k).ne' h0 h1 h2 hMρ hMu hMe
    exact ⟨hcoeff, hermite_single_step_of_conserved_coe hM uBar TBar dx ν hcfl fStar _ k _
      (fun _ ↦ rfl) hc0 hc1 hc2⟩

/-- `Algorithm 1` single time-step verification in `D = 3` (`2 ≤ M`)
in the Bose–Einstein condensation regime (`θ₀ < 0`,
`\mathcal{B}(1) < |\theta_0| \rho (3 / (4\pi e_0))^{3/2}`): uniquely solves for `(T, m₀)` with
`0 < T` and strict condensate mass `0 < m₀`, computes `boseCondensateHermiteCoeff`, advances
`\eqref{eq:col_fin}`, preserves Hermite & macroscopic moments, and relaxes as `ε → 0⁺`. -/
theorem algorithm1_bose_condensate_single_step {M : ℕ} (hM : 2 ≤ M)
    (uBar : EuclideanSpace ℝ (Fin 3)) {TBar θ₀ dx ν : ℝ}
    (hTBar : 0 < TBar) (hθ : θ₀ < 0) (hdx : 0 < dx) (hν : 0 < ν) (hν1 : ν < 1)
    {kMin kMax : Fin 3 → ℤ} (hk : ∀ d : Fin 3, kMin d ≤ kMax d)
    (fCurr : (Fin 3 → ℤ) → MultiIndexBound 3 M → ℝ)
    (flux : Fin 3 → (Fin 3 → ℤ) → MultiIndexBound 3 M → ℝ)
    (hflux : ∀ (d : Fin 3) (k : Fin 3 → ℤ),
      flux d (Function.update k d (kMax d)) = flux d (Function.update k d (kMin d - 1)))
    (hρ : ∀ k : Fin 3 → ℤ,
      0 < hermiteMacroDensity (hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux k))
    (he₀ : ∀ k : Fin 3 → ℤ,
      0 < hermiteMacroInternalEnergy 3 M uBar TBar
        (hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux k))
    (hbec : ∀ k : Fin 3 → ℤ,
      let fStar := hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux
      boseRatio 1 < |θ₀| * hermiteMacroDensity (fStar k) *
        (3 / (4 * Real.pi * hermiteMacroInternalEnergy 3 M uBar TBar (fStar k))) ^ (3 / 2 : ℝ)) :
    SatisfiesUniformHermiteCFL M uBar TBar dx ν ∧
    (∑ k ∈ hermiteFVMBox kMin kMax,
        hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux k =
      ∑ k ∈ hermiteFVMBox kMin kMax, fCurr k) ∧
    (∀ k : Fin 3 → ℤ,
      let fStar := hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux
      let dt := hermiteFVMCFLTimeStep M uBar TBar dx ν
      let ρk := hermiteMacroDensity (fStar k)
      let uk := hermiteMacroVelocity uBar TBar (fStar k)
      let ek := hermiteMacroInternalEnergy 3 M uBar TBar (fStar k)
      let Tk := boseCondensateTemp 3 ρk ek θ₀
      let m₀k := boseCondensateMass 3 ρk Tk θ₀
      let Mq := fun k' : Fin 3 → ℤ ↦ fun α : MultiIndexBound 3 M ↦
        boseCondensateHermiteCoeff uBar TBar
          (boseCondensateMass 3 (hermiteMacroDensity (fStar k'))
            (boseCondensateTemp 3 (hermiteMacroDensity (fStar k'))
              (hermiteMacroInternalEnergy 3 M uBar TBar (fStar k')) θ₀) θ₀)
          (hermiteMacroVelocity uBar TBar (fStar k'))
          (boseCondensateTemp 3 (hermiteMacroDensity (fStar k'))
            (hermiteMacroInternalEnergy 3 M uBar TBar (fStar k')) θ₀) θ₀ α.1
      0 < Tk ∧ 0 < m₀k ∧
        MatchesCondensateMoments m₀k uk Tk θ₀ (hermiteCellDist uBar TBar M (fStar k)) ∧
        (∃! p : {T : ℝ // 0 < T} × {m₀ : ℝ // 0 ≤ m₀},
          MatchesCondensateMoments p.2.1 uk p.1.1 θ₀ (hermiteCellDist uBar TBar M (fStar k))) ∧
        (∀ α : MultiIndexBound 3 M, Mq k α = (∏ d : Fin 3, ((α.1 d)! : ℝ))⁻¹ *
          (m₀k * hermitePolyMV α.1 uBar TBar uk +
            ∑ β ∈ multiIndexBox α.1, hermiteShiftCoeff (uBar - uk) TBar α.1 β *
              maxwellianMonomialMoment (-θ₀⁻¹) 0 Tk θ₀ β)) ∧
        SatisfiesAlgorithm1CellStep hM uBar TBar dt fStar Mq k) := by
  obtain ⟨hcfl, hbox⟩ := cfl_and_box_facts hM uBar hTBar hdx hν hν1 hk fCurr flux hflux
  refine ⟨hcfl, hbox, ?_⟩
  intro k fStar dt
  let ρk := hermiteMacroDensity (fStar k)
  let uk := hermiteMacroVelocity uBar TBar (fStar k)
  let ek := hermiteMacroInternalEnergy 3 M uBar TBar (fStar k)
  let Tk := boseCondensateTemp 3 ρk ek θ₀
  let m₀k := boseCondensateMass 3 ρk Tk θ₀
  let Mq := fun k' : Fin 3 → ℤ ↦ fun α : MultiIndexBound 3 M ↦
    boseCondensateHermiteCoeff uBar TBar
      (boseCondensateMass 3 (hermiteMacroDensity (fStar k'))
        (boseCondensateTemp 3 (hermiteMacroDensity (fStar k'))
          (hermiteMacroInternalEnergy 3 M uBar TBar (fStar k')) θ₀) θ₀)
      (hermiteMacroVelocity uBar TBar (fStar k'))
      (boseCondensateTemp 3 (hermiteMacroDensity (fStar k'))
        (hermiteMacroInternalEnergy 3 M uBar TBar (fStar k')) θ₀) θ₀ α.1
  have hTk : 0 < Tk := boseCondensateTemp_pos (by decide : 1 ≤ 3) (hρ k) (he₀ k) hθ.ne
  have hm₀_pos : 0 < m₀k :=
    boseCondensateMass_three_pos_of_boseRatio_lt (hρ k) (he₀ k) hθ (hbec k)
  have hm_iff := (boseCondensateMeasure_moments_iff (by decide : 3 ≤ 3) (hρ k) (he₀ k) hθ
    hTk hm₀_pos.le uk).mpr ⟨rfl, rfl⟩
  have hmatch₀ : MatchesCondensateMoments m₀k uk Tk θ₀ (hermiteCellDist uBar TBar M (fStar k)) :=
    (matchesCondensateMoments_hermiteCellDist_iff (by decide : 3 ≤ 3) hm₀_pos.le hTk hθ hTBar
      uBar (fStar k) (hρ k).ne').mpr hm_iff
  have huniq_cond : ∃! p : {T : ℝ // 0 < T} × {m₀ : ℝ // 0 ≤ m₀},
      MatchesCondensateMoments p.2.1 uk p.1.1 θ₀ (hermiteCellDist uBar TBar M (fStar k)) := by
    refine ⟨(⟨Tk, hTk⟩, ⟨m₀k, hm₀_pos.le⟩), hmatch₀, ?_⟩
    rintro ⟨⟨T', hT'⟩, ⟨m', hm'⟩⟩ hmatch'
    have hm'_eq := (matchesCondensateMoments_hermiteCellDist_iff (by decide : 3 ≤ 3) hm' hT'
      hθ hTBar uBar (fStar k) (hρ k).ne').mp hmatch'
    obtain ⟨hTeq, hmeq⟩ := (boseCondensateMeasure_moments_iff (by decide : 3 ≤ 3)
      (hρ k) (he₀ k) hθ hT' hm' uk).mp hm'_eq
    exact Prod.ext (Subtype.ext hTeq) (Subtype.ext hmeq)
  have hcoeff : ∀ α : MultiIndexBound 3 M, Mq k α = (∏ d : Fin 3, ((α.1 d)! : ℝ))⁻¹ *
      (m₀k * hermitePolyMV α.1 uBar TBar uk +
        ∑ β ∈ multiIndexBox α.1, hermiteShiftCoeff (uBar - uk) TBar α.1 β *
          maxwellianMonomialMoment (-θ₀⁻¹) 0 Tk θ₀ β) := fun α ↦
    boseCondensateHermiteCoeff_eq_sum_monomialMoment (by decide : 3 ≤ 3) hm₀_pos.le hTk hθ uk uBar
      TBar α.1
  obtain ⟨_, hc0, hc1, hc2⟩ := boseCondensateHermiteCoeff_conserved_eq (by decide : 3 ≤ 3)
    hm₀_pos.le hTk hθ hTBar hM uBar (fStar k) (hρ k).ne' hm_iff.1 hm_iff.2
  exact ⟨hTk, hm₀_pos, hmatch₀, huniq_cond, hcoeff,
    hermite_single_step_of_conserved_coe hM uBar TBar dx ν hcfl fStar _ k _
      (fun _ ↦ rfl) hc0 hc1 hc2⟩

/-- Unified full-regime `Algorithm 1` theorem on `D = 3`, `2 ≤ M` for any
statistics parameter `θ₀ : ℝ` (`θ₀ = 0` classical, `0 < θ₀` Fermi, `θ₀ < 0` normal Bose or BEC):
establishes CFL stability, multi-D HLL box conservation, and constructs the cell-wise equilibrium
moment field `Mq` realizing the exact local regime (`globalMaxwellian`, subcritical/critical
`quantumMaxwellian`, or `boseCondensateMeasure`) across mixed cells with full Hermite & macroscopic
conservation and `ε → 0⁺` AP relaxation. -/
theorem algorithm1_single_step {M : ℕ} (hM : 2 ≤ M)
    (uBar : EuclideanSpace ℝ (Fin 3)) {TBar θ₀ dx ν : ℝ}
    (hTBar : 0 < TBar) (hdx : 0 < dx) (hν : 0 < ν) (hν1 : ν < 1)
    {kMin kMax : Fin 3 → ℤ} (hk : ∀ d : Fin 3, kMin d ≤ kMax d)
    (fCurr : (Fin 3 → ℤ) → MultiIndexBound 3 M → ℝ)
    (flux : Fin 3 → (Fin 3 → ℤ) → MultiIndexBound 3 M → ℝ)
    (hflux : ∀ (d : Fin 3) (k : Fin 3 → ℤ),
      flux d (Function.update k d (kMax d)) = flux d (Function.update k d (kMin d - 1)))
    (hρ : ∀ k : Fin 3 → ℤ,
      0 < hermiteMacroDensity (hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux k))
    (he₀ : ∀ k : Fin 3 → ℤ,
      0 < hermiteMacroInternalEnergy 3 M uBar TBar
        (hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux k))
    (hfermi : 0 < θ₀ → ∀ k : Fin 3 → ℤ,
      let fStar := hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux
      θ₀ * hermiteMacroDensity (fStar k) *
        (3 / (4 * Real.pi * hermiteMacroInternalEnergy 3 M uBar TBar (fStar k))) ^ (3 / 2 : ℝ) <
        (5 / 3 : ℝ) * Real.sqrt (10 / Real.pi)) :
    SatisfiesUniformHermiteCFL M uBar TBar dx ν ∧
    (∑ k ∈ hermiteFVMBox kMin kMax,
        hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux k =
      ∑ k ∈ hermiteFVMBox kMin kMax, fCurr k) ∧
    let fStar := hermiteFVMUniformConvectionStep M uBar TBar dx ν fCurr flux
    let dt := hermiteFVMCFLTimeStep M uBar TBar dx ν
    ∃ Mq : (Fin 3 → ℤ) → MultiIndexBound 3 M → ℝ,
      (∀ k : Fin 3 → ℤ,
        let ρk := hermiteMacroDensity (fStar k)
        let uk := hermiteMacroVelocity uBar TBar (fStar k)
        let ek := hermiteMacroInternalEnergy 3 M uBar TBar (fStar k)
        (θ₀ = 0 →
          let Tk := (2 / (3 : ℝ)) * ek
          let MqDist := MeasureTheory.globalMaxwellian ρk uk Tk
          0 < Tk ∧ MatchesMacroMoments MqDist (hermiteCellDist uBar TBar M (fStar k)) ∧
            ∀ α : MultiIndexBound 3 M, Mq k α = hermiteCoeff uBar TBar MqDist α.1) ∧
        (0 < θ₀ → ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
          MatchesMacroMoments (quantumMaxwellian p.1 uk p.2 θ₀)
            (hermiteCellDist uBar TBar M (fStar k)) ∧
          SatisfiesNonlinearSystem 3 ρk ek θ₀ p.1 p.2 ∧
          ∀ α : MultiIndexBound 3 M,
            Mq k α = hermiteCoeff uBar TBar (quantumMaxwellian p.1 uk p.2 θ₀) α.1) ∧
        (θ₀ < 0 → |θ₀| * ρk * (3 / (4 * Real.pi * ek)) ^ (3 / 2 : ℝ) ≤ boseRatio 1 →
          ∃! p : ℝ × ℝ, 0 < p.1 ∧ p.1 ≤ -θ₀⁻¹ ∧ 0 < p.2 ∧
            MatchesMacroMoments (quantumMaxwellian p.1 uk p.2 θ₀)
              (hermiteCellDist uBar TBar M (fStar k)) ∧
            SatisfiesNonlinearSystem 3 ρk ek θ₀ p.1 p.2 ∧
            ∀ α : MultiIndexBound 3 M,
              Mq k α = hermiteCoeff uBar TBar (quantumMaxwellian p.1 uk p.2 θ₀) α.1) ∧
        (θ₀ < 0 → boseRatio 1 < |θ₀| * ρk * (3 / (4 * Real.pi * ek)) ^ (3 / 2 : ℝ) →
          let Tk := boseCondensateTemp 3 ρk ek θ₀
          let m₀k := boseCondensateMass 3 ρk Tk θ₀
          0 < Tk ∧ 0 < m₀k ∧
            MatchesCondensateMoments m₀k uk Tk θ₀ (hermiteCellDist uBar TBar M (fStar k)) ∧
            (∃! p : {T : ℝ // 0 < T} × {m₀ : ℝ // 0 ≤ m₀},
              MatchesCondensateMoments p.2.1 uk p.1.1 θ₀
                (hermiteCellDist uBar TBar M (fStar k))) ∧
            ∀ α : MultiIndexBound 3 M,
              Mq k α = boseCondensateHermiteCoeff uBar TBar m₀k uk Tk θ₀ α.1)) ∧
      (∀ (k : Fin 3 → ℤ) {ε : ℝ}, 0 < ε →
        let fNext := hermiteFVMCollisionStep 3 M dt ε fStar Mq
        SatisfiesBGKCollisionStep dt ε (fStar k) (fNext k) (Mq k) ∧
        fNext k ⟨0, by simp⟩ = fStar k ⟨0, by simp⟩ ∧
        (∀ d : Fin 3, fNext k (multiIndexSingle d 1 (by omega)) =
          fStar k (multiIndexSingle d 1 (by omega))) ∧
        ((∑ d : Fin 3, fNext k (multiIndexSingle d 2 hM)) =
          ∑ d : Fin 3, fStar k (multiIndexSingle d 2 hM)) ∧
        hermiteMacroDensity (fNext k) = hermiteMacroDensity (fStar k) ∧
        hermiteMacroVelocity uBar TBar (fNext k) = hermiteMacroVelocity uBar TBar (fStar k) ∧
        hermiteMacroInternalEnergy 3 M uBar TBar (fNext k) =
          hermiteMacroInternalEnergy 3 M uBar TBar (fStar k)) ∧
      (∀ k : Fin 3 → ℤ,
        Tendsto (fun ε : ℝ ↦ hermiteFVMCollisionStep 3 M dt ε fStar Mq k) (𝓝[>] 0) (𝓝 (Mq k))) := by
  obtain ⟨hcfl, hbox⟩ := cfl_and_box_facts hM uBar hTBar hdx hν hν1 hk fCurr flux hflux
  refine ⟨hcfl, hbox, ?_⟩
  intro fStar dt
  have hcell : ∀ k : Fin 3 → ℤ, ∃ m : MultiIndexBound 3 M → ℝ,
      let ρk := hermiteMacroDensity (fStar k)
      let uk := hermiteMacroVelocity uBar TBar (fStar k)
      let ek := hermiteMacroInternalEnergy 3 M uBar TBar (fStar k)
      (θ₀ = 0 →
        let Tk := (2 / (3 : ℝ)) * ek
        let MqDist := MeasureTheory.globalMaxwellian ρk uk Tk
        0 < Tk ∧ MatchesMacroMoments MqDist (hermiteCellDist uBar TBar M (fStar k)) ∧
          ∀ α : MultiIndexBound 3 M, m α = hermiteCoeff uBar TBar MqDist α.1) ∧
      (0 < θ₀ → ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
        MatchesMacroMoments (quantumMaxwellian p.1 uk p.2 θ₀)
          (hermiteCellDist uBar TBar M (fStar k)) ∧
        SatisfiesNonlinearSystem 3 ρk ek θ₀ p.1 p.2 ∧
        ∀ α : MultiIndexBound 3 M,
          m α = hermiteCoeff uBar TBar (quantumMaxwellian p.1 uk p.2 θ₀) α.1) ∧
      (θ₀ < 0 → |θ₀| * ρk * (3 / (4 * Real.pi * ek)) ^ (3 / 2 : ℝ) ≤ boseRatio 1 →
        ∃! p : ℝ × ℝ, 0 < p.1 ∧ p.1 ≤ -θ₀⁻¹ ∧ 0 < p.2 ∧
          MatchesMacroMoments (quantumMaxwellian p.1 uk p.2 θ₀)
            (hermiteCellDist uBar TBar M (fStar k)) ∧
          SatisfiesNonlinearSystem 3 ρk ek θ₀ p.1 p.2 ∧
          ∀ α : MultiIndexBound 3 M,
            m α = hermiteCoeff uBar TBar (quantumMaxwellian p.1 uk p.2 θ₀) α.1) ∧
      (θ₀ < 0 → boseRatio 1 < |θ₀| * ρk * (3 / (4 * Real.pi * ek)) ^ (3 / 2 : ℝ) →
        let Tk := boseCondensateTemp 3 ρk ek θ₀
        let m₀k := boseCondensateMass 3 ρk Tk θ₀
        0 < Tk ∧ 0 < m₀k ∧
          MatchesCondensateMoments m₀k uk Tk θ₀ (hermiteCellDist uBar TBar M (fStar k)) ∧
          (∃! p : {T : ℝ // 0 < T} × {m₀ : ℝ // 0 ≤ m₀},
            MatchesCondensateMoments p.2.1 uk p.1.1 θ₀
              (hermiteCellDist uBar TBar M (fStar k))) ∧
          ∀ α : MultiIndexBound 3 M,
            m α = boseCondensateHermiteCoeff uBar TBar m₀k uk Tk θ₀ α.1) ∧
      m ⟨0, by simp⟩ = fStar k ⟨0, by simp⟩ ∧
      (∀ d : Fin 3, m (multiIndexSingle d 1 (by omega)) =
        fStar k (multiIndexSingle d 1 (by omega))) ∧
      ((∑ d : Fin 3, m (multiIndexSingle d 2 hM)) =
        ∑ d : Fin 3, fStar k (multiIndexSingle d 2 hM)) := fun k ↦ by
    let ρk := hermiteMacroDensity (fStar k)
    let uk := hermiteMacroVelocity uBar TBar (fStar k)
    let ek := hermiteMacroInternalEnergy 3 M uBar TBar (fStar k)
    let fDist := hermiteCellDist uBar TBar M (fStar k)
    rcases lt_trichotomy θ₀ 0 with hθn | rfl | hθp
    · by_cases hb : |θ₀| * ρk * (3 / (4 * Real.pi * ek)) ^ (3 / 2 : ℝ) ≤ boseRatio 1
      · obtain ⟨⟨z₀, T₀⟩, ⟨hz₀, hz₀_le, hT₀, hsys₀⟩, huniq⟩ :=
          existsUnique_sol_bose_nonlinearSystem hθn (hρ k) (he₀ k) hb
        let m : MultiIndexBound 3 M → ℝ :=
          fun α ↦ hermiteCoeff uBar TBar (quantumMaxwellian z₀ uk T₀ θ₀) α.1
        have hdom_le : -1 ≤ z₀ * θ₀ := by
          have h1 : (-θ₀⁻¹) * (-θ₀) = 1 := by field_simp [hθn.ne]
          nlinarith [mul_le_mul_of_nonneg_right hz₀_le (neg_pos.mpr hθn).le]
        have hdom' : (-1 < z₀ * θ₀ ∧ 0 < 3) ∨ (z₀ * θ₀ = -1 ∧ 3 ≤ 3) :=
          (lt_or_eq_of_le hdom_le).elim (fun h ↦ Or.inl ⟨h, by decide⟩)
            (fun h ↦ Or.inr ⟨h.symm, by decide⟩)
        have hm_sys : SatisfiesNonlinearSystem 3 (macroDensity fDist) (macroInternalEnergy fDist)
            θ₀ z₀ T₀ := by
          rwa [macroDensity_hermiteCellDist uBar hTBar M (fStar k),
            macroInternalEnergy_hermiteCellDist uBar hTBar M (hρ k).ne']
        have hmom : MatchesMacroMoments (quantumMaxwellian z₀ uk T₀ θ₀) fDist := by
          have hu_eq : uk = macroVelocity fDist :=
            (macroVelocity_hermiteCellDist uBar hTBar M (hρ k).ne').symm
          rw [hu_eq]
          exact (matchesMacroMoments_quantumMaxwellian_iff_satisfiesNonlinearSystem hz₀ hT₀ hθn.ne
            hdom').mpr hm_sys
        obtain ⟨hMρ, hMu, hMe⟩ := macro_eq_of_matchesMacroMoments hmom
        rw [macroDensity_hermiteCellDist uBar hTBar M (fStar k)] at hMρ
        rw [macroVelocity_hermiteCellDist uBar hTBar M (hρ k).ne'] at hMu
        rw [macroInternalEnergy_hermiteCellDist uBar hTBar M (hρ k).ne'] at hMe
        obtain ⟨h0, h1, h2⟩ := quantumMaxwellian_three_coord_integrable θ₀ hz₀ hT₀ hdom_le uk
        obtain ⟨hc0, hc1, hc2⟩ :=
          hermiteCoeff_conserved_eq_of_macro_eq hTBar hM (hρ k).ne' h0 h1 h2 hMρ hMu hMe
        have hc1' : ∀ d : Fin 3, m (multiIndexSingle d 1 (by omega)) =
            fStar k (multiIndexSingle d 1 (by omega)) := fun d ↦ by
          dsimp [m]; rw [multiIndexSingle_coe]; exact hc1 d
        have hc2' : (∑ d : Fin 3, m (multiIndexSingle d 2 hM)) =
            ∑ d : Fin 3, fStar k (multiIndexSingle d 2 hM) := by
          dsimp [m]; simp_rw [multiIndexSingle_coe]; exact hc2
        refine ⟨m, fun h ↦ absurd h hθn.ne, fun h ↦ absurd h hθn.not_gt, fun _ _ ↦ ?_,
          fun _ hgt ↦ absurd hgt hb.not_gt, hc0, hc1', hc2'⟩
        refine ⟨(z₀, T₀), ⟨hz₀, hz₀_le, hT₀, hmom, hsys₀, fun _ ↦ rfl⟩, ?_⟩
        rintro ⟨z', T'⟩ ⟨hz', hz'_le, hT', _, hsys', _⟩
        exact huniq (z', T') ⟨hz', hz'_le, hT', hsys'⟩
      · have hgt : boseRatio 1 < |θ₀| * ρk * (3 / (4 * Real.pi * ek)) ^ (3 / 2 : ℝ) :=
          lt_of_not_ge hb
        let Tk := boseCondensateTemp 3 ρk ek θ₀
        let m₀k := boseCondensateMass 3 ρk Tk θ₀
        let m : MultiIndexBound 3 M → ℝ :=
          fun α ↦ boseCondensateHermiteCoeff uBar TBar m₀k uk Tk θ₀ α.1
        have hTk : 0 < Tk := boseCondensateTemp_pos (by decide : 1 ≤ 3) (hρ k) (he₀ k) hθn.ne
        have hm₀ : 0 < m₀k :=
          boseCondensateMass_three_pos_of_boseRatio_lt (hρ k) (he₀ k) hθn hgt
        have hm_iff := (boseCondensateMeasure_moments_iff (by decide : 3 ≤ 3) (hρ k) (he₀ k) hθn
          hTk hm₀.le uk).mpr ⟨rfl, rfl⟩
        obtain ⟨hmom, hc0, hc1, hc2⟩ := boseCondensateHermiteCoeff_conserved_eq (by decide : 3 ≤ 3)
          hm₀.le hTk hθn hTBar hM uBar (fStar k) (hρ k).ne' hm_iff.1 hm_iff.2
        have hc1' : ∀ d : Fin 3, m (multiIndexSingle d 1 (by omega)) =
            fStar k (multiIndexSingle d 1 (by omega)) := fun d ↦ by
          dsimp [m]; rw [multiIndexSingle_coe]; exact hc1 d
        have hc2' : (∑ d : Fin 3, m (multiIndexSingle d 2 hM)) =
            ∑ d : Fin 3, fStar k (multiIndexSingle d 2 hM) := by
          dsimp [m]; simp_rw [multiIndexSingle_coe]; exact hc2
        have huniq_cond : ∃! p : {T : ℝ // 0 < T} × {m₀ : ℝ // 0 ≤ m₀},
            MatchesCondensateMoments p.2.1 uk p.1.1 θ₀ fDist := by
          refine ⟨(⟨Tk, hTk⟩, ⟨m₀k, hm₀.le⟩), hmom, ?_⟩
          rintro ⟨⟨T', hT'⟩, ⟨m', hm'⟩⟩ hmatch'
          have hm'_eq := (matchesCondensateMoments_hermiteCellDist_iff (by decide : 3 ≤ 3) hm' hT'
            hθn hTBar uBar (fStar k) (hρ k).ne').mp hmatch'
          obtain ⟨hTeq, hmeq⟩ := (boseCondensateMeasure_moments_iff (by decide : 3 ≤ 3)
            (hρ k) (he₀ k) hθn hT' hm' uk).mp hm'_eq
          exact Prod.ext (Subtype.ext hTeq) (Subtype.ext hmeq)
        exact ⟨m, fun h ↦ absurd h hθn.ne, fun h ↦ absurd h hθn.not_gt,
          fun _ hle ↦ absurd hle hgt.not_ge, fun _ _ ↦ ⟨hTk, hm₀, hmom, huniq_cond, fun _ ↦ rfl⟩,
          hc0, hc1', hc2'⟩
    · let Tk := (2 / (3 : ℝ)) * ek
      let MqDist := MeasureTheory.globalMaxwellian ρk uk Tk
      let m : MultiIndexBound 3 M → ℝ := fun α ↦ hermiteCoeff uBar TBar MqDist α.1
      obtain ⟨hTk, _, _, hM0, hM1, hM2, hMρ, hMu, hMe, hmom_fn, _⟩ :=
        classical_globalMaxwellian_moments (by decide : 0 < 3) (hρ k) (he₀ k) uk
      have hmom := hmom_fn (g := fDist) (macroDensity_hermiteCellDist uBar hTBar M (fStar k))
        (macroVelocity_hermiteCellDist uBar hTBar M (hρ k).ne')
        (macroInternalEnergy_hermiteCellDist uBar hTBar M (hρ k).ne')
      obtain ⟨hc0, hc1, hc2⟩ :=
        hermiteCoeff_conserved_eq_of_macro_eq hTBar hM (hρ k).ne' hM0 hM1 hM2 hMρ hMu hMe
      have hc1' : ∀ d : Fin 3, m (multiIndexSingle d 1 (by omega)) =
          fStar k (multiIndexSingle d 1 (by omega)) := fun d ↦ by
        dsimp [m]; rw [multiIndexSingle_coe]; exact hc1 d
      have hc2' : (∑ d : Fin 3, m (multiIndexSingle d 2 hM)) =
          ∑ d : Fin 3, fStar k (multiIndexSingle d 2 hM) := by
        dsimp [m]; simp_rw [multiIndexSingle_coe]; exact hc2
      exact ⟨m, fun _ ↦ ⟨hTk, hmom, fun _ ↦ rfl⟩, fun h ↦ absurd h (lt_irrefl _),
        fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _), hc0, hc1', hc2'⟩
    · obtain ⟨⟨z₀, T₀⟩, ⟨hz₀, hT₀, hsys₀⟩, huniq⟩ :=
        existsUnique_sol_fermi_nonlinearSystem hθp (hρ k) (he₀ k) (hfermi hθp k)
      let m : MultiIndexBound 3 M → ℝ :=
        fun α ↦ hermiteCoeff uBar TBar (quantumMaxwellian z₀ uk T₀ θ₀) α.1
      have hm_sys : SatisfiesNonlinearSystem 3 (macroDensity fDist) (macroInternalEnergy fDist)
          θ₀ z₀ T₀ := by
        rwa [macroDensity_hermiteCellDist uBar hTBar M (fStar k),
          macroInternalEnergy_hermiteCellDist uBar hTBar M (hρ k).ne']
      have hmom : MatchesMacroMoments (quantumMaxwellian z₀ uk T₀ θ₀) fDist := by
        have hu_eq : uk = macroVelocity fDist :=
          (macroVelocity_hermiteCellDist uBar hTBar M (hρ k).ne').symm
        rw [hu_eq]
        exact (matchesMacroMoments_quantumMaxwellian_iff_satisfiesNonlinearSystem hz₀ hT₀ hθp.ne'
          (Or.inl ⟨by nlinarith, by decide⟩)).mpr hm_sys
      obtain ⟨hMρ, hMu, hMe⟩ := macro_eq_of_matchesMacroMoments hmom
      rw [macroDensity_hermiteCellDist uBar hTBar M (fStar k)] at hMρ
      rw [macroVelocity_hermiteCellDist uBar hTBar M (hρ k).ne'] at hMu
      rw [macroInternalEnergy_hermiteCellDist uBar hTBar M (hρ k).ne'] at hMe
      obtain ⟨h0, h1, h2⟩ := quantumMaxwellian_three_coord_integrable θ₀ hz₀ hT₀ (by nlinarith) uk
      obtain ⟨hc0, hc1, hc2⟩ :=
        hermiteCoeff_conserved_eq_of_macro_eq hTBar hM (hρ k).ne' h0 h1 h2 hMρ hMu hMe
      have hc1' : ∀ d : Fin 3, m (multiIndexSingle d 1 (by omega)) =
          fStar k (multiIndexSingle d 1 (by omega)) := fun d ↦ by
        dsimp [m]; rw [multiIndexSingle_coe]; exact hc1 d
      have hc2' : (∑ d : Fin 3, m (multiIndexSingle d 2 hM)) =
          ∑ d : Fin 3, fStar k (multiIndexSingle d 2 hM) := by
        dsimp [m]; simp_rw [multiIndexSingle_coe]; exact hc2
      refine ⟨m, fun h ↦ absurd h hθp.ne', fun _ ↦ ?_, fun h ↦ absurd h hθp.asymm,
        fun h ↦ absurd h hθp.asymm, hc0, hc1', hc2'⟩
      refine ⟨(z₀, T₀), ⟨hz₀, hT₀, hmom, hsys₀, fun _ ↦ rfl⟩, ?_⟩
      rintro ⟨z', T'⟩ ⟨hz', hT', _, hsys', _⟩
      exact huniq (z', T') ⟨hz', hT', hsys'⟩
  choose Mq hMq using hcell
  refine ⟨Mq, fun k ↦ ?_, fun k {ε} hε ↦ ?_, fun k ↦ ?_⟩
  · exact ⟨(hMq k).1, (hMq k).2.1, (hMq k).2.2.1, (hMq k).2.2.2.1⟩
  · exact (algorithm1_conserved_fvm_collision_step hM uBar TBar hcfl.1 fStar Mq k
      (hMq k).2.2.2.2.1 (hMq k).2.2.2.2.2.1 (hMq k).2.2.2.2.2.2).1 hε
  · exact tendsto_hermiteFVMCollisionStep_at_zero 3 M hcfl.1 fStar Mq k

end Algorithm1FullRegime

end Papers.arxiv_2312_16585
