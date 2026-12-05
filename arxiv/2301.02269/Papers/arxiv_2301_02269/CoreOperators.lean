module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Burgarth, Paolo Facchi, Robin
   Hillier, Marilena Ligabò, "Taming the Rotating Wave Approximation", arXiv:2301.02269 (v1),
   https://arxiv.org/abs/2301.02269v1, DOI: https://doi.org/10.22331/q-2024-02-21-1262. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import PaperLib.Analysis.UnboundedOperator.Multiplication
public import PaperLib.Analysis.UnboundedOperator.SpectralPowers
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import Papers.arxiv_2301_02269.SpinBoson
public import TauCeti.Analysis.Semigroups.Group.Unitary

import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval

/-!
# Core Spin-Boson Operators, Diagonal Self-Adjoint Realizations, and `H₀` Flow

Defines the spin-boson operators on `SpinBosonCore` (`ℂ² ⊗ 𝓢(ℝ, ℂ)`), proves the
interaction-picture conjugation identities, ladder `L²`-norm formulas, and core Kato–Rellich
relative bound, constructs the diagonal self-adjoint operators `diagSpinBosonOp`, `numberOp`,
`NtotOp`, and `H0Op` on `SpinBosonH` (`ℂ² ⊗ L²(ℝ; ℂ)`), proves they equal the closures of
their Schwartz-core restrictions, and constructs the unitary propagator `evolH0` matching
`coreH0Flow` on `schwartzCore`, under standard Lean axioms.

## Main declarations

- **Core spin-boson operators & conjugation**:
  - `Papers.arxiv_2301_02269.annihilCoreOp`, `Papers.arxiv_2301_02269.createCoreOp`,
    `Papers.arxiv_2301_02269.numberCoreOp`, `Papers.arxiv_2301_02269.NtotCoreOp`,
    `Papers.arxiv_2301_02269.H0Core`, `Papers.arxiv_2301_02269.H2Core`,
    `Papers.arxiv_2301_02269.HRWACore`, `Papers.arxiv_2301_02269.HCore`,
    `Papers.arxiv_2301_02269.H1Core`, `Papers.arxiv_2301_02269.coreH0Flow`
  - `Papers.arxiv_2301_02269.HRWACore_eq_H0Core_add_H2Core`,
    `Papers.arxiv_2301_02269.coreH0Flow_conj_H_sub_H0`,
    `Papers.arxiv_2301_02269.coreH0Flow_conj_HRWA_sub_H0`,
    `Papers.arxiv_2301_02269.coreToHilbert_norm_sq_annihilCoreOp`,
    `Papers.arxiv_2301_02269.coreToHilbert_norm_sq_createCoreOp`,
    `Papers.arxiv_2301_02269.core_posSpin_relative_bound`
- **Diagonal self-adjoint realizations & closures**:
  - `Papers.arxiv_2301_02269.diagSpinBosonOp`, `Papers.arxiv_2301_02269.numberOp`,
    `Papers.arxiv_2301_02269.NtotOp`, `Papers.arxiv_2301_02269.H0Op`
  - `Papers.arxiv_2301_02269.isSelfAdjoint_diagSpinBosonOp`,
    `Papers.arxiv_2301_02269.isSelfAdjoint_numberOp`,
    `Papers.arxiv_2301_02269.isSelfAdjoint_NtotOp`,
    `Papers.arxiv_2301_02269.isSelfAdjoint_H0Op`,
    `Papers.arxiv_2301_02269.isNonnegative_numberOp`,
    `Papers.arxiv_2301_02269.isNonnegative_NtotOp`
  - `Papers.arxiv_2301_02269.closure_liftCorePMap_numberCoreOp`,
    `Papers.arxiv_2301_02269.closure_liftCorePMap_NtotCoreOp`,
    `Papers.arxiv_2301_02269.closure_liftCorePMap_H0Core`,
    `Papers.arxiv_2301_02269.H0Op_domain_of_ne_zero`,
    `Papers.arxiv_2301_02269.NtotOp_eq_numberOp_add_projPlus`
- **Unitary `H₀` flow**:
  - `Papers.arxiv_2301_02269.toUnitaryCLM`, `Papers.arxiv_2301_02269.unitaryGroupH0`,
    `Papers.arxiv_2301_02269.evolH0`, `Papers.arxiv_2301_02269.evolH0_fockState`,
    `Papers.arxiv_2301_02269.evolH0_coreToHilbert`

## Source correspondence

Formalizes `RWA_22_12_31_arXiv7.tex` (`arXiv:2301.02269v1`):
- Appendix, `lines 344–365`: `H`, `H_RWA`, and `H_0` on `ℂ² ⊗ 𝓢(ℝ, ℂ)` and their closures.
- Appendix, `lines 376–403`: `H_1(t) = e^{it H_0}(H - H_0)e^{-it H_0}` and
  `H_2 = e^{it H_0}(H_RWA - H_0)e^{-it H_0}`.
- Section 2.1, `lines 561–571`: `‖(I ⊗ a) Ψ‖²`, `‖(I ⊗ a†) Ψ‖²`, and `𝒩 = P_+ + N`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_02269

open Filter MeasureTheory SchwartzMap ContinuousLinearMap
open scoped InnerProductSpace TensorProduct Topology

/-! ### 1. Core Operators on `SpinBosonCore` (`ℂ² ⊗ 𝓢(ℝ, ℂ)`) -/

/-- Bosonic annihilation operator `I ⊗ a` on `SpinBosonCore`. -/
noncomputable def annihilCoreOp : SpinBosonCore →ₗ[ℂ] SpinBosonCore :=
  coreTensorOp (.id ℂ _) annihilCLM

/-- Bosonic creation operator `I ⊗ a†` on `SpinBosonCore`. -/
noncomputable def createCoreOp : SpinBosonCore →ₗ[ℂ] SpinBosonCore :=
  coreTensorOp (.id ℂ _) createCLM

/-- Bosonic number operator `I ⊗ a†a` on `SpinBosonCore`. -/
noncomputable def numberCoreOp : SpinBosonCore →ₗ[ℂ] SpinBosonCore :=
  coreTensorOp (.id ℂ _) numberCLM

/-- Total excitation number operator `𝒩 = P_+ ⊗ I + I ⊗ N` on `SpinBosonCore`. -/
noncomputable def NtotCoreOp : SpinBosonCore →ₗ[ℂ] SpinBosonCore :=
  coreTensorOp projPlus (.id ℂ _) + numberCoreOp

/-- Uncoupled spin-boson Hamiltonian `H₀ = (ω/2) σ_z ⊗ I + ω (I ⊗ N)` on `SpinBosonCore`. -/
noncomputable def H0Core (ω : ℝ) : SpinBosonCore →ₗ[ℂ] SpinBosonCore :=
  ((ω / 2 : ℝ) : ℂ) • coreTensorOp sigmaZ (.id ℂ _) + (ω : ℂ) • numberCoreOp

/-- Interaction-picture Jaynes–Cummings Hamiltonian `H₂` on `SpinBosonCore`. -/
noncomputable def H2Core (lam Δ : ℝ) : SpinBosonCore →ₗ[ℂ] SpinBosonCore :=
  ((Δ / 2 : ℝ) : ℂ) • coreTensorOp sigmaZ (.id ℂ _) +
    (lam : ℂ) • (coreTensorOp sigmaPlus annihilCLM + coreTensorOp sigmaMinus createCLM)

/-- Rotating-wave (Jaynes–Cummings) Hamiltonian `H_RWA` on `SpinBosonCore`. -/
noncomputable def HRWACore (lam ω Ω : ℝ) : SpinBosonCore →ₗ[ℂ] SpinBosonCore :=
  ((Ω / 2 : ℝ) : ℂ) • coreTensorOp sigmaZ (.id ℂ _) + (ω : ℂ) • numberCoreOp +
    (lam : ℂ) • (coreTensorOp sigmaPlus annihilCLM + coreTensorOp sigmaMinus createCLM)

/-- Quantum Rabi Hamiltonian `H` on `SpinBosonCore`. -/
noncomputable def HCore (lam ω Ω : ℝ) : SpinBosonCore →ₗ[ℂ] SpinBosonCore :=
  ((Ω / 2 : ℝ) : ℂ) • coreTensorOp sigmaZ (.id ℂ _) + (ω : ℂ) • numberCoreOp +
    (lam : ℂ) • (coreTensorOp sigmaX (annihilCLM + createCLM))

/-- Time-dependent interaction-picture Rabi Hamiltonian `H₁(t)` on `SpinBosonCore`. -/
noncomputable def H1Core (lam ω Ω t : ℝ) : SpinBosonCore →ₗ[ℂ] SpinBosonCore :=
  (((Ω - ω) / 2 : ℝ) : ℂ) • coreTensorOp sigmaZ (.id ℂ _) +
    (lam : ℂ) • (coreTensorOp sigmaPlus annihilCLM + coreTensorOp sigmaMinus createCLM +
      Complex.exp (2 * Complex.I * (t : ℂ) * (ω : ℂ)) • coreTensorOp sigmaPlus createCLM +
      Complex.exp (-(2 * Complex.I * (t : ℂ) * (ω : ℂ))) • coreTensorOp sigmaMinus annihilCLM)

/-- Free unitary evolution `exp(-i t H₀)` on `SpinBosonCore`. -/
noncomputable def coreH0Flow (ω t : ℝ) : SpinBosonCore →ₗ[ℂ] SpinBosonCore :=
  coreTensorOp (qubitPhase (ω * t)) (oscillatorPhase (ω * t))

theorem annihilCoreOp_def : annihilCoreOp = coreTensorOp (.id ℂ _) annihilCLM := by rfl
theorem createCoreOp_def : createCoreOp = coreTensorOp (.id ℂ _) createCLM := by rfl
theorem numberCoreOp_def : numberCoreOp = coreTensorOp (.id ℂ _) numberCLM := by rfl
theorem NtotCoreOp_def : NtotCoreOp = coreTensorOp projPlus (.id ℂ _) + numberCoreOp := by rfl
theorem H0Core_def (ω : ℝ) :
    H0Core ω = ((ω / 2 : ℝ) : ℂ) • coreTensorOp sigmaZ (.id ℂ _) + (ω : ℂ) • numberCoreOp := by
  rfl
theorem H2Core_def (lam Δ : ℝ) :
    H2Core lam Δ = ((Δ / 2 : ℝ) : ℂ) • coreTensorOp sigmaZ (.id ℂ _) +
      (lam : ℂ) • (coreTensorOp sigmaPlus annihilCLM + coreTensorOp sigmaMinus createCLM) := by
  rfl
theorem HRWACore_def (lam ω Ω : ℝ) :
    HRWACore lam ω Ω = ((Ω / 2 : ℝ) : ℂ) • coreTensorOp sigmaZ (.id ℂ _) +
      (ω : ℂ) • numberCoreOp +
      (lam : ℂ) • (coreTensorOp sigmaPlus annihilCLM + coreTensorOp sigmaMinus createCLM) := by
  rfl
theorem HCore_def (lam ω Ω : ℝ) :
    HCore lam ω Ω = ((Ω / 2 : ℝ) : ℂ) • coreTensorOp sigmaZ (.id ℂ _) +
      (ω : ℂ) • numberCoreOp + (lam : ℂ) • (coreTensorOp sigmaX (annihilCLM + createCLM)) := by
  rfl
theorem H1Core_def (lam ω Ω t : ℝ) :
    H1Core lam ω Ω t = (((Ω - ω) / 2 : ℝ) : ℂ) • coreTensorOp sigmaZ (.id ℂ _) +
      (lam : ℂ) • (coreTensorOp sigmaPlus annihilCLM + coreTensorOp sigmaMinus createCLM +
        Complex.exp (2 * Complex.I * (t : ℂ) * (ω : ℂ)) • coreTensorOp sigmaPlus createCLM +
        Complex.exp (-(2 * Complex.I * (t : ℂ) * (ω : ℂ))) •
          coreTensorOp sigmaMinus annihilCLM) := by rfl
theorem coreH0Flow_def (ω t : ℝ) :
    coreH0Flow ω t = coreTensorOp (qubitPhase (ω * t)) (oscillatorPhase (ω * t)) := by rfl

@[simp] theorem annihilCoreOp_tmul (v : EuclideanSpace ℂ (Fin 2)) (ψ : 𝓢(ℝ, ℂ)) :
    annihilCoreOp (v ⊗ₜ[ℂ] ψ) = v ⊗ₜ[ℂ] annihilCLM ψ := by rw [annihilCoreOp_def]; simp
@[simp] theorem createCoreOp_tmul (v : EuclideanSpace ℂ (Fin 2)) (ψ : 𝓢(ℝ, ℂ)) :
    createCoreOp (v ⊗ₜ[ℂ] ψ) = v ⊗ₜ[ℂ] createCLM ψ := by rw [createCoreOp_def]; simp
@[simp] theorem numberCoreOp_tmul (v : EuclideanSpace ℂ (Fin 2)) (ψ : 𝓢(ℝ, ℂ)) :
    numberCoreOp (v ⊗ₜ[ℂ] ψ) = v ⊗ₜ[ℂ] numberCLM ψ := by rw [numberCoreOp_def]; simp
@[simp] theorem NtotCoreOp_tmul (v : EuclideanSpace ℂ (Fin 2)) (ψ : 𝓢(ℝ, ℂ)) :
    NtotCoreOp (v ⊗ₜ[ℂ] ψ) = projPlus v ⊗ₜ[ℂ] ψ + v ⊗ₜ[ℂ] numberCLM ψ := by
  rw [NtotCoreOp_def]; simp
@[simp] theorem H0Core_tmul (ω : ℝ) (v : EuclideanSpace ℂ (Fin 2)) (ψ : 𝓢(ℝ, ℂ)) :
    H0Core ω (v ⊗ₜ[ℂ] ψ) =
      ((ω / 2 : ℝ) : ℂ) • (sigmaZ v ⊗ₜ[ℂ] ψ) + (ω : ℂ) • (v ⊗ₜ[ℂ] numberCLM ψ) := by
  rw [H0Core_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, coreTensorOp_tmul, id_apply,
    numberCoreOp_tmul]
@[simp] theorem H2Core_tmul (lam Δ : ℝ) (v : EuclideanSpace ℂ (Fin 2)) (ψ : 𝓢(ℝ, ℂ)) :
    H2Core lam Δ (v ⊗ₜ[ℂ] ψ) = ((Δ / 2 : ℝ) : ℂ) • (sigmaZ v ⊗ₜ[ℂ] ψ) +
      (lam : ℂ) • (sigmaPlus v ⊗ₜ[ℂ] annihilCLM ψ + sigmaMinus v ⊗ₜ[ℂ] createCLM ψ) := by
  rw [H2Core_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, coreTensorOp_tmul, id_apply]
@[simp] theorem HRWACore_tmul (lam ω Ω : ℝ) (v : EuclideanSpace ℂ (Fin 2)) (ψ : 𝓢(ℝ, ℂ)) :
    HRWACore lam ω Ω (v ⊗ₜ[ℂ] ψ) = ((Ω / 2 : ℝ) : ℂ) • (sigmaZ v ⊗ₜ[ℂ] ψ) +
      (ω : ℂ) • (v ⊗ₜ[ℂ] numberCLM ψ) +
      (lam : ℂ) • (sigmaPlus v ⊗ₜ[ℂ] annihilCLM ψ + sigmaMinus v ⊗ₜ[ℂ] createCLM ψ) := by
  rw [HRWACore_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, coreTensorOp_tmul, id_apply,
    numberCoreOp_tmul]
@[simp] theorem HCore_tmul (lam ω Ω : ℝ) (v : EuclideanSpace ℂ (Fin 2)) (ψ : 𝓢(ℝ, ℂ)) :
    HCore lam ω Ω (v ⊗ₜ[ℂ] ψ) = ((Ω / 2 : ℝ) : ℂ) • (sigmaZ v ⊗ₜ[ℂ] ψ) +
      (ω : ℂ) • (v ⊗ₜ[ℂ] numberCLM ψ) +
      (lam : ℂ) • (sigmaX v ⊗ₜ[ℂ] (annihilCLM ψ + createCLM ψ)) := by
  rw [HCore_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, coreTensorOp_tmul, id_apply,
    numberCoreOp_tmul, add_apply]
@[simp] theorem H1Core_tmul (lam ω Ω t : ℝ) (v : EuclideanSpace ℂ (Fin 2)) (ψ : 𝓢(ℝ, ℂ)) :
    H1Core lam ω Ω t (v ⊗ₜ[ℂ] ψ) = (((Ω - ω) / 2 : ℝ) : ℂ) • (sigmaZ v ⊗ₜ[ℂ] ψ) +
      (lam : ℂ) • (sigmaPlus v ⊗ₜ[ℂ] annihilCLM ψ + sigmaMinus v ⊗ₜ[ℂ] createCLM ψ +
        Complex.exp (2 * Complex.I * (t : ℂ) * (ω : ℂ)) • (sigmaPlus v ⊗ₜ[ℂ] createCLM ψ) +
        Complex.exp (-(2 * Complex.I * (t : ℂ) * (ω : ℂ))) •
          (sigmaMinus v ⊗ₜ[ℂ] annihilCLM ψ)) := by
  rw [H1Core_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, coreTensorOp_tmul, id_apply]
@[simp] theorem coreH0Flow_tmul (ω t : ℝ) (v : EuclideanSpace ℂ (Fin 2)) (ψ : 𝓢(ℝ, ℂ)) :
    coreH0Flow ω t (v ⊗ₜ[ℂ] ψ) = qubitPhase (ω * t) v ⊗ₜ[ℂ] oscillatorPhase (ω * t) ψ := by
  rw [coreH0Flow_def]; simp

private theorem single_zero_eq_e1 : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) = e₁ := by
  ext i; fin_cases i <;> simp
private theorem single_one_eq_e2 : EuclideanSpace.single (1 : Fin 2) (1 : ℂ) = e₂ := by
  ext i; fin_cases i <;> simp
private theorem fockCore_zero (n : ℕ) : fockCore 0 n = e₁ ⊗ₜ[ℂ] hermiteSchwartzC n := by
  rw [fockCore_def, single_zero_eq_e1]
private theorem fockCore_one (n : ℕ) : fockCore 1 n = e₂ ⊗ₜ[ℂ] hermiteSchwartzC n := by
  rw [fockCore_def, single_one_eq_e2]
private theorem inner_e₁_e₁ : ⟪e₁, e₁⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) e₁, norm_e₁]; norm_num
private theorem inner_e₂_e₂ : ⟪e₂, e₂⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) e₂, norm_e₂]; norm_num

private theorem qubitPhase_zero :
    qubitPhase 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
  apply clm_fin2_ext <;> simp

private theorem qubitPhase_add (θ₁ θ₂ : ℝ) :
    qubitPhase (θ₁ + θ₂) = (qubitPhase θ₁).comp (qubitPhase θ₂) := by
  apply clm_fin2_ext <;>
  · simp only [comp_apply, qubitPhase_e₁, qubitPhase_e₂, map_smul, smul_smul, ← Complex.exp_add]
    congr 2; push_cast; ring

private theorem qubitPhase_sigmaZ (θ : ℝ) (v : EuclideanSpace ℂ (Fin 2)) :
    qubitPhase (-θ) (sigmaZ (qubitPhase θ v)) = sigmaZ v := by
  have h : (qubitPhase (-θ)).comp (sigmaZ.comp (qubitPhase θ)) = sigmaZ := by
    apply clm_fin2_ext
    · simp only [comp_apply, qubitPhase_e₁, map_smul, sigmaZ_e₁, smul_smul, ← Complex.exp_add]
      rw [show -(Complex.I * ((θ / 2 : ℝ) : ℂ)) + -(Complex.I * ((-θ / 2 : ℝ) : ℂ)) = 0 by
        push_cast; ring, Complex.exp_zero, one_smul]
    · simp only [comp_apply, qubitPhase_e₂, map_smul, sigmaZ_e₂, map_neg, smul_neg, smul_smul,
        ← Complex.exp_add]
      rw [show Complex.I * ((θ / 2 : ℝ) : ℂ) + Complex.I * ((-θ / 2 : ℝ) : ℂ) = 0 by
        push_cast; ring, Complex.exp_zero, one_smul]
  simpa [comp_apply] using DFunLike.congr_fun h v

private theorem qubitPhase_sigmaPlus (θ : ℝ) (v : EuclideanSpace ℂ (Fin 2)) :
    qubitPhase (-θ) (sigmaPlus (qubitPhase θ v)) =
      Complex.exp (Complex.I * (θ : ℂ)) • sigmaPlus v := by
  have h : (qubitPhase (-θ)).comp (sigmaPlus.comp (qubitPhase θ)) =
      Complex.exp (Complex.I * (θ : ℂ)) • sigmaPlus := by
    apply clm_fin2_ext
    · simp
    · simp only [comp_apply, smul_apply, qubitPhase_e₂, map_smul, sigmaPlus_e₂, qubitPhase_e₁,
        smul_smul, ← Complex.exp_add]
      congr 2; push_cast; ring
  simpa [comp_apply] using DFunLike.congr_fun h v

private theorem qubitPhase_sigmaMinus (θ : ℝ) (v : EuclideanSpace ℂ (Fin 2)) :
    qubitPhase (-θ) (sigmaMinus (qubitPhase θ v)) =
      Complex.exp (-(Complex.I * (θ : ℂ))) • sigmaMinus v := by
  have h : (qubitPhase (-θ)).comp (sigmaMinus.comp (qubitPhase θ)) =
      Complex.exp (-(Complex.I * (θ : ℂ))) • sigmaMinus := by
    apply clm_fin2_ext
    · simp only [comp_apply, smul_apply, qubitPhase_e₁, map_smul, sigmaMinus_e₁, qubitPhase_e₂,
        smul_smul, ← Complex.exp_add]
      congr 2; push_cast; ring
    · simp
  simpa [comp_apply] using DFunLike.congr_fun h v

@[simp] theorem annihilCoreOp_fockCore (j : Fin 2) (n : ℕ) :
    annihilCoreOp (fockCore j n) = ((Real.sqrt (n : ℝ) : ℝ) : ℂ) • fockCore j (n - 1) := by
  rw [fockCore_def, annihilCoreOp_tmul, annihilCLM_hermiteSchwartzC, TensorProduct.tmul_smul,
    ← fockCore_def]

@[simp] theorem createCoreOp_fockCore (j : Fin 2) (n : ℕ) :
    createCoreOp (fockCore j n) =
      ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • fockCore j (n + 1) := by
  rw [fockCore_def, createCoreOp_tmul, createCLM_hermiteSchwartzC, TensorProduct.tmul_smul,
    ← fockCore_def]

@[simp] theorem numberCoreOp_fockCore (j : Fin 2) (n : ℕ) :
    numberCoreOp (fockCore j n) = (n : ℂ) • fockCore j n := by
  rw [fockCore_def, numberCoreOp_tmul, numberCLM_hermiteSchwartzC, TensorProduct.tmul_smul,
    ← fockCore_def]

@[simp] theorem NtotCoreOp_fockCore (j : Fin 2) (n : ℕ) :
    NtotCoreOp (fockCore j n) =
      (((n : ℝ) + if j = 0 then 1 else 0 : ℝ) : ℂ) • fockCore j n := by
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, fockCore_zero, NtotCoreOp_tmul, projPlus_e₁,
      numberCLM_hermiteSchwartzC, TensorProduct.tmul_smul, ↓reduceIte]
    push_cast; rw [add_smul, one_smul, add_comm]
  · simp [fockCore_one, NtotCoreOp_tmul, TensorProduct.tmul_smul]

@[simp] theorem H0Core_fockCore (ω : ℝ) (j : Fin 2) (n : ℕ) :
    H0Core ω (fockCore j n) =
      ((ω * ((if j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) + (n : ℝ)) : ℝ) : ℂ) •
        fockCore j n := by
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, fockCore_zero, H0Core_tmul, sigmaZ_e₁,
      numberCLM_hermiteSchwartzC, TensorProduct.tmul_smul, smul_smul, ↓reduceIte, ← add_smul]
    congr 1; push_cast; ring
  · simp only [Fin.mk_one, Fin.isValue, fockCore_one, H0Core_tmul, sigmaZ_e₂,
      TensorProduct.neg_tmul, smul_neg, numberCLM_hermiteSchwartzC, TensorProduct.tmul_smul,
      smul_smul, one_ne_zero, ↓reduceIte, ← neg_smul, ← add_smul]
    congr 1; push_cast; ring

@[simp] theorem coreH0Flow_fockCore (ω t : ℝ) (j : Fin 2) (n : ℕ) :
    coreH0Flow ω t (fockCore j n) =
      Complex.exp (-(Complex.I * (t : ℂ) *
        ((ω * ((if j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) + (n : ℝ)) : ℝ) : ℂ))) •
        fockCore j n := by
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, fockCore_zero, coreH0Flow_tmul, qubitPhase_e₁,
      oscillatorPhase_hermiteSchwartzC, TensorProduct.smul_tmul_smul, ← Complex.exp_add, ↓reduceIte]
    congr 2; push_cast; ring
  · simp only [Fin.mk_one, Fin.isValue, fockCore_one, coreH0Flow_tmul, qubitPhase_e₂,
      oscillatorPhase_hermiteSchwartzC, TensorProduct.smul_tmul_smul, ← Complex.exp_add,
      one_ne_zero, ↓reduceIte]
    congr 2; push_cast; ring

@[simp] theorem coreH0Flow_zero (ω : ℝ) (Φ : SpinBosonCore) : coreH0Flow ω 0 Φ = Φ := by
  refine TensorProduct.inductionOn (motive := fun Φ ↦ coreH0Flow ω 0 Φ = Φ) Φ
    (fun v ψ ↦ by simp [qubitPhase_zero]) (fun x y hx hy ↦ by rw [map_add, hx, hy])

@[simp] theorem coreH0Flow_add (ω t₁ t₂ : ℝ) (Φ : SpinBosonCore) :
    coreH0Flow ω (t₁ + t₂) Φ = coreH0Flow ω t₁ (coreH0Flow ω t₂ Φ) := by
  refine TensorProduct.inductionOn
    (motive := fun Φ ↦ coreH0Flow ω (t₁ + t₂) Φ = coreH0Flow ω t₁ (coreH0Flow ω t₂ Φ)) Φ
    (fun v ψ ↦ by
      simp only [coreH0Flow_tmul, mul_add, qubitPhase_add, comp_apply, oscillatorPhase_add])
    (fun x y hx hy ↦ by rw [map_add, map_add, map_add, hx, hy])

@[simp] theorem coreH0Flow_neg (ω t : ℝ) (Φ : SpinBosonCore) :
    coreH0Flow ω (-t) (coreH0Flow ω t Φ) = Φ := by
  rw [← coreH0Flow_add, neg_add_cancel, coreH0Flow_zero]

/-- Algebraic decomposition `H_RWA = H₀ + H₂(Δ)` on `SpinBosonCore` with `Δ = Ω - ω`. -/
theorem HRWACore_eq_H0Core_add_H2Core (lam ω Ω : ℝ) :
    HRWACore lam ω Ω = H0Core ω + H2Core lam (Ω - ω) := by
  apply TensorProduct.ext'; intro v ψ
  simp only [LinearMap.add_apply, HRWACore_tmul, H0Core_tmul, H2Core_tmul]
  rw [show ((Ω / 2 : ℝ) : ℂ) = ((ω / 2 : ℝ) : ℂ) + (((Ω - ω) / 2 : ℝ) : ℂ) by
    push_cast; ring, add_smul]; module

/-- Interaction-picture conjugation `e^{it H₀}(H - H₀)e^{-it H₀} = H₁(t)` on `SpinBosonCore`. -/
theorem coreH0Flow_conj_H_sub_H0 (lam ω Ω t : ℝ) (Φ : SpinBosonCore) :
    coreH0Flow ω (-t) ((HCore lam ω Ω - H0Core ω) (coreH0Flow ω t Φ)) = H1Core lam ω Ω t Φ := by
  refine TensorProduct.inductionOn (motive := fun Φ ↦
      coreH0Flow ω (-t) ((HCore lam ω Ω - H0Core ω) (coreH0Flow ω t Φ)) = H1Core lam ω Ω t Φ)
    Φ (fun v ψ ↦ ?_) (fun x y hx hy ↦ by simp only [map_add, hx, hy])
  simp only [LinearMap.sub_apply, coreH0Flow_tmul, HCore_tmul, H0Core_tmul, H1Core_tmul,
    map_sub, map_add, map_smul, mul_neg]
  rw [← sigmaPlus_add_sigmaMinus, add_apply, map_add, TensorProduct.add_tmul,
    TensorProduct.tmul_add, TensorProduct.tmul_add, qubitPhase_sigmaZ,
    qubitPhase_sigmaPlus, qubitPhase_sigmaMinus, oscillatorPhase_neg, oscillatorPhase_annihilCLM,
    oscillatorPhase_createCLM]
  simp only [TensorProduct.smul_tmul_smul, ← Complex.exp_add]
  have h1 : Complex.I * ((ω * t : ℝ) : ℂ) + -(Complex.I * ((ω * t : ℝ) : ℂ)) = 0 := by ring
  have h2 : -(Complex.I * ((ω * t : ℝ) : ℂ)) + Complex.I * ((ω * t : ℝ) : ℂ) = 0 := by ring
  have h3 : Complex.I * ((ω * t : ℝ) : ℂ) + Complex.I * ((ω * t : ℝ) : ℂ) =
      2 * Complex.I * (t : ℂ) * (ω : ℂ) := by push_cast; ring
  have h4 : -(Complex.I * ((ω * t : ℝ) : ℂ)) + -(Complex.I * ((ω * t : ℝ) : ℂ)) =
      -(2 * Complex.I * (t : ℂ) * (ω : ℂ)) := by push_cast; ring
  simp only [h1, h2, h3, h4, Complex.exp_zero, one_smul]
  rw [show (((Ω - ω) / 2 : ℝ) : ℂ) = ((Ω / 2 : ℝ) : ℂ) - ((ω / 2 : ℝ) : ℂ) by
    push_cast; ring, sub_smul]
  module

/-- Interaction-picture conjugation `e^{it H₀}(H_RWA - H₀)e^{-it H₀} = H₂` on `SpinBosonCore`. -/
theorem coreH0Flow_conj_HRWA_sub_H0 (lam ω Ω t : ℝ) (Φ : SpinBosonCore) :
    coreH0Flow ω (-t) ((HRWACore lam ω Ω - H0Core ω) (coreH0Flow ω t Φ)) =
      H2Core lam (Ω - ω) Φ := by
  rw [show HRWACore lam ω Ω - H0Core ω = H2Core lam (Ω - ω) from
    sub_eq_of_eq_add' (HRWACore_eq_H0Core_add_H2Core lam ω Ω)]
  refine TensorProduct.inductionOn (motive := fun Φ ↦
      coreH0Flow ω (-t) (H2Core lam (Ω - ω) (coreH0Flow ω t Φ)) = H2Core lam (Ω - ω) Φ)
    Φ (fun v ψ ↦ ?_) (fun x y hx hy ↦ by simp only [map_add, hx, hy])
  simp only [coreH0Flow_tmul, H2Core_tmul, map_add, map_smul, mul_neg]
  rw [qubitPhase_sigmaZ, qubitPhase_sigmaPlus, qubitPhase_sigmaMinus, oscillatorPhase_neg,
    oscillatorPhase_annihilCLM, oscillatorPhase_createCLM]
  simp only [TensorProduct.smul_tmul_smul, ← Complex.exp_add]
  have h1 : Complex.I * ((ω * t : ℝ) : ℂ) + -(Complex.I * ((ω * t : ℝ) : ℂ)) = 0 := by ring
  have h2 : -(Complex.I * ((ω * t : ℝ) : ℂ)) + Complex.I * ((ω * t : ℝ) : ℂ) = 0 := by ring
  simp only [h1, h2, Complex.exp_zero, one_smul]

private theorem spinBoson_norm_sq_split (f₁ f₂ : L2C) :
    ‖e₁ ⊗ₜ[ℂ] f₁ + e₂ ⊗ₜ[ℂ] f₂‖ ^ 2 = ‖f₁‖ ^ 2 + ‖f₂‖ ^ 2 := by
  have hperp : ⟪e₁ ⊗ₜ[ℂ] f₁, e₂ ⊗ₜ[ℂ] f₂⟫_ℂ = 0 := by
    rw [TensorProduct.inner_tmul, inner_e₁_e₂, zero_mul]
  simp [norm_add_sq (𝕜 := ℂ), hperp, TensorProduct.norm_tmul, norm_e₁, norm_e₂]

private theorem spinBoson_inner_split (f₁ f₂ g₁ g₂ : L2C) :
    ⟪e₁ ⊗ₜ[ℂ] f₁ + e₂ ⊗ₜ[ℂ] f₂, e₁ ⊗ₜ[ℂ] g₁ + e₂ ⊗ₜ[ℂ] g₂⟫_ℂ = ⟪f₁, g₁⟫_ℂ + ⟪f₂, g₂⟫_ℂ := by
  simp only [inner_add_left, inner_add_right, TensorProduct.inner_tmul, inner_e₁_e₁, inner_e₁_e₂,
    inner_e₂_e₁, inner_e₂_e₂, one_mul, zero_mul, add_zero, zero_add]

/-- Left scalar linearity of the inner product on `SpinBosonH`. -/
theorem spinBoson_inner_smul_left (r : ℂ) (Ψ Ξ : SpinBosonH) :
    ⟪r • Ψ, Ξ⟫_ℂ = starRingEnd ℂ r * ⟪Ψ, Ξ⟫_ℂ := by
  refine TensorProduct.inductionOn
    (motive := fun Ψ ↦ ⟪r • Ψ, Ξ⟫_ℂ = starRingEnd ℂ r * ⟪Ψ, Ξ⟫_ℂ)
    Ψ (fun v f ↦ ?_)
    (fun x y hx hy ↦ by rw [smul_add, inner_add_left, inner_add_left, hx, hy]; ring)
  refine TensorProduct.inductionOn
    (motive := fun Ξ ↦ ⟪r • (v ⊗ₜ[ℂ] f), Ξ⟫_ℂ = starRingEnd ℂ r * ⟪v ⊗ₜ[ℂ] f, Ξ⟫_ℂ)
    Ξ (fun w g ↦ ?_)
    (fun x y hx hy ↦ by rw [inner_add_right, inner_add_right, hx, hy]; ring)
  rw [TensorProduct.smul_tmul', TensorProduct.inner_tmul, TensorProduct.inner_tmul,
    inner_smul_left, mul_assoc]

/-- Right scalar linearity of the inner product on `SpinBosonH`. -/
theorem spinBoson_inner_smul_right (r : ℂ) (Ψ Ξ : SpinBosonH) :
    ⟪Ψ, r • Ξ⟫_ℂ = r * ⟪Ψ, Ξ⟫_ℂ := by
  refine TensorProduct.inductionOn
    (motive := fun Ψ ↦ ⟪Ψ, r • Ξ⟫_ℂ = r * ⟪Ψ, Ξ⟫_ℂ)
    Ψ (fun v f ↦ ?_)
    (fun x y hx hy ↦ by rw [inner_add_left, inner_add_left, hx, hy]; ring)
  refine TensorProduct.inductionOn
    (motive := fun Ξ ↦ ⟪v ⊗ₜ[ℂ] f, r • Ξ⟫_ℂ = r * ⟪v ⊗ₜ[ℂ] f, Ξ⟫_ℂ)
    Ξ (fun w g ↦ ?_)
    (fun x y hx hy ↦ by rw [smul_add, inner_add_right, inner_add_right, hx, hy]; ring)
  rw [TensorProduct.smul_tmul', TensorProduct.inner_tmul, TensorProduct.inner_tmul,
    inner_smul_right, mul_assoc]

/-- Norm-square identity `‖(I ⊗ a) Φ‖² = Re ⟪Φ, (I ⊗ N) Φ⟫` on `SpinBosonCore`. -/
theorem coreToHilbert_norm_sq_annihilCoreOp (Φ : SpinBosonCore) :
    ‖coreToHilbert (annihilCoreOp Φ)‖ ^ 2 =
      (⟪coreToHilbert Φ, coreToHilbert (numberCoreOp Φ)⟫_ℂ).re := by
  set ψ₁ := (coreProdEquiv Φ).1; set ψ₂ := (coreProdEquiv Φ).2
  conv_lhs => rw [spinBosonCore_decomp Φ]
  conv_rhs => rw [spinBosonCore_decomp Φ]
  simp only [map_add, annihilCoreOp_tmul, numberCoreOp_tmul, coreToHilbert_tmul]
  rw [spinBoson_norm_sq_split, spinBoson_inner_split, Complex.add_re,
    norm_sq_annihilCLM_toL2 ψ₁, norm_sq_annihilCLM_toL2 ψ₂]

/-- Norm-square identity `‖(I ⊗ a†) Φ‖² = Re ⟪Φ, (I ⊗ N) Φ⟫ + ‖Φ‖²` on `SpinBosonCore`. -/
theorem coreToHilbert_norm_sq_createCoreOp (Φ : SpinBosonCore) :
    ‖coreToHilbert (createCoreOp Φ)‖ ^ 2 =
      (⟪coreToHilbert Φ, coreToHilbert (numberCoreOp Φ)⟫_ℂ).re + ‖coreToHilbert Φ‖ ^ 2 := by
  set ψ₁ := (coreProdEquiv Φ).1; set ψ₂ := (coreProdEquiv Φ).2
  conv_lhs => rw [spinBosonCore_decomp Φ]
  conv_rhs => rw [spinBosonCore_decomp Φ]
  simp only [map_add, createCoreOp_tmul, numberCoreOp_tmul, coreToHilbert_tmul]
  rw [spinBoson_norm_sq_split, spinBoson_inner_split, spinBoson_norm_sq_split, Complex.add_re,
    norm_sq_createCLM_toL2 ψ₁, norm_sq_createCLM_toL2 ψ₂]; ring

/-- Core Kato–Rellich relative bound (`< 1`): for `ω ≠ 0`, `λ σ_x ⊗ (a + a†)` is `H₀`-bounded. -/
theorem core_posSpin_relative_bound (lam ω : ℝ) (hω : ω ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Φ : SpinBosonCore,
      ‖(lam : ℂ) • coreToHilbert (coreTensorOp sigmaX (annihilCLM + createCLM) Φ)‖ ≤
        C * ‖coreToHilbert Φ‖ + (1 / 2 : ℝ) * ‖coreToHilbert (H0Core ω Φ)‖ := by
  refine ⟨4 * lam ^ 2 / |ω| + 2 * |lam|, by positivity, fun Φ ↦ ?_⟩
  set x : ℝ := ‖coreToHilbert Φ‖; set y : ℝ := ‖coreToHilbert (H0Core ω Φ)‖
  set ψ₁ := (coreProdEquiv Φ).1; set ψ₂ := (coreProdEquiv Φ).2
  have hΦ : Φ = e₁ ⊗ₜ[ℂ] ψ₁ + e₂ ⊗ₜ[ℂ] ψ₂ := spinBosonCore_decomp Φ
  have hnorm_x : x ^ 2 = ‖toL2CLM ψ₁‖ ^ 2 + ‖toL2CLM ψ₂‖ ^ 2 := by
    dsimp only [x]; conv_lhs => rw [hΦ]
    simp only [map_add, coreToHilbert_tmul, spinBoson_norm_sq_split]
  have hpar (u v : L2C) : ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2; nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  have hV_sq : ‖coreToHilbert (coreTensorOp sigmaX (annihilCLM + createCLM) Φ)‖ ^ 2 ≤
      4 * (⟪coreToHilbert Φ, coreToHilbert (numberCoreOp Φ)⟫_ℂ).re + 2 * x ^ 2 := by
    have hV_eq : ‖coreToHilbert (coreTensorOp sigmaX (annihilCLM + createCLM) Φ)‖ ^ 2 =
        ‖toL2CLM (annihilCLM ψ₁) + toL2CLM (createCLM ψ₁)‖ ^ 2 +
          ‖toL2CLM (annihilCLM ψ₂) + toL2CLM (createCLM ψ₂)‖ ^ 2 := by
      conv_lhs =>
        rw [hΦ, map_add, map_add, coreTensorOp_tmul, coreTensorOp_tmul, sigmaX_e₁, sigmaX_e₂,
          coreToHilbert_tmul, coreToHilbert_tmul, add_comm (e₂ ⊗ₜ[ℂ] _),
          spinBoson_norm_sq_split, add_comm]
      simp only [add_apply, map_add]
    have ha : ‖toL2CLM (annihilCLM ψ₁)‖ ^ 2 + ‖toL2CLM (annihilCLM ψ₂)‖ ^ 2 =
        ‖coreToHilbert (annihilCoreOp Φ)‖ ^ 2 := by
      conv_rhs => rw [hΦ]; simp only [map_add, annihilCoreOp_tmul, coreToHilbert_tmul,
        spinBoson_norm_sq_split]
    have hc : ‖toL2CLM (createCLM ψ₁)‖ ^ 2 + ‖toL2CLM (createCLM ψ₂)‖ ^ 2 =
        ‖coreToHilbert (createCoreOp Φ)‖ ^ 2 := by
      conv_rhs => rw [hΦ]; simp only [map_add, createCoreOp_tmul, coreToHilbert_tmul,
        spinBoson_norm_sq_split]
    rw [hV_eq]
    calc _ ≤ 2 * (‖coreToHilbert (annihilCoreOp Φ)‖ ^ 2 + ‖coreToHilbert (createCoreOp Φ)‖ ^ 2) :=
          by linarith [hpar (toL2CLM (annihilCLM ψ₁)) (toL2CLM (createCLM ψ₁)),
            hpar (toL2CLM (annihilCLM ψ₂)) (toL2CLM (createCLM ψ₂)), ha, hc]
      _ = 4 * (⟪coreToHilbert Φ, coreToHilbert (numberCoreOp Φ)⟫_ℂ).re + 2 * x ^ 2 := by
          rw [coreToHilbert_norm_sq_annihilCoreOp, coreToHilbert_norm_sq_createCoreOp]; ring
  have hZ_norm : ‖coreToHilbert (coreTensorOp sigmaZ (.id ℂ _) Φ)‖ = x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    conv_lhs =>
      rw [hΦ]
      simp only [map_add, coreTensorOp_tmul, sigmaZ_e₁, sigmaZ_e₂, id_apply, TensorProduct.neg_tmul,
        map_neg, coreToHilbert_tmul, ← TensorProduct.tmul_neg, spinBoson_norm_sq_split, norm_neg]
    exact hnorm_x.symm
  have hN_le : ‖coreToHilbert (numberCoreOp Φ)‖ ≤ |ω|⁻¹ * y + (1 / 2 : ℝ) * x := by
    have hH0_eq : (ω : ℂ) • coreToHilbert (numberCoreOp Φ) = coreToHilbert (H0Core ω Φ) -
        ((ω / 2 : ℝ) : ℂ) • coreToHilbert (coreTensorOp sigmaZ (.id ℂ _) Φ) := by
      rw [H0Core_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        map_add, map_smul, map_smul]; abel
    have hω_mul : |ω| * ‖coreToHilbert (numberCoreOp Φ)‖ ≤ y + (|ω| / 2) * x := by
      calc |ω| * ‖coreToHilbert (numberCoreOp Φ)‖
          = ‖(ω : ℂ) • coreToHilbert (numberCoreOp Φ)‖ := by
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ y + ‖((ω / 2 : ℝ) : ℂ) • coreToHilbert (coreTensorOp sigmaZ (.id ℂ _) Φ)‖ := by
              rw [hH0_eq]; exact norm_sub_le _ _
        _ = y + (|ω| / 2) * x := by
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div,
                abs_of_pos (by norm_num : (0 : ℝ) < 2), hZ_norm]
    have hωpos : 0 < |ω| := abs_pos.mpr hω
    calc ‖coreToHilbert (numberCoreOp Φ)‖
        = |ω|⁻¹ * (|ω| * ‖coreToHilbert (numberCoreOp Φ)‖) := by field_simp [hωpos.ne']
      _ ≤ |ω|⁻¹ * (y + (|ω| / 2) * x) := mul_le_mul_of_nonneg_left hω_mul (by positivity)
      _ = |ω|⁻¹ * y + (1 / 2 : ℝ) * x := by field_simp [hωpos.ne']
  have hre_le : (⟪coreToHilbert Φ, coreToHilbert (numberCoreOp Φ)⟫_ℂ).re ≤
      x * (|ω|⁻¹ * y + (1 / 2 : ℝ) * x) :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hN_le (norm_nonneg _)))
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hV_le : ‖coreToHilbert (coreTensorOp sigmaX (annihilCLM + createCLM) Φ)‖ ^ 2 ≤
      4 * (x * (|ω|⁻¹ * y + (1 / 2 : ℝ) * x)) + 2 * x ^ 2 :=
    hV_sq.trans (by linarith [hre_le])
  have hV2 : lam ^ 2 * ‖coreToHilbert (coreTensorOp sigmaX (annihilCLM + createCLM) Φ)‖ ^ 2 ≤
      (4 * lam ^ 2 / |ω|) * x * y + 4 * lam ^ 2 * x ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hV_le (sq_nonneg lam)).trans_eq ?_; ring
  set C : ℝ := 4 * lam ^ 2 / |ω| + 2 * |lam|
  have hC1 : 4 * lam ^ 2 / |ω| ≤ C := by dsimp only [C]; linarith [abs_nonneg lam]
  have hC2 : 4 * lam ^ 2 ≤ C ^ 2 := by
    have h2 : 2 * |lam| ≤ C := by
      dsimp only [C]; linarith [show 0 ≤ 4 * lam ^ 2 / |ω| by positivity]
    calc 4 * lam ^ 2 = (2 * |lam|) ^ 2 := by rw [mul_pow, sq_abs]; ring
      _ ≤ C ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hC1) (norm_nonneg (coreToHilbert Φ)))
    (norm_nonneg (coreToHilbert (H0Core ω Φ))),
    mul_nonneg (sub_nonneg.mpr hC2) (sq_nonneg x), sq_nonneg y]

/-! ### 2. Diagonal Self-Adjoint Operators on `SpinBosonH` and Unitary `H₀` Flow -/

/-- Fock eigenvalue map `(j, n) ↦ n` for `I ⊗ N`. -/
def numberEig (p : Fin 2 × ℕ) : ℝ := (p.2 : ℝ)

/-- Fock eigenvalue map `(j, n) ↦ n + δ_{j,0}` for `𝒩 = P_+ + N`. -/
def ntotEig (p : Fin 2 × ℕ) : ℝ := (p.2 : ℝ) + if p.1 = 0 then 1 else 0

/-- Fock eigenvalue map `(j, n) ↦ ω (±1/2 + n)` for `H₀`. -/
noncomputable def h0Eig (ω : ℝ) (p : Fin 2 × ℕ) : ℝ :=
  ω * ((if p.1 = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) + (p.2 : ℝ))

theorem numberEig_def : numberEig = fun p : Fin 2 × ℕ ↦ (p.2 : ℝ) := by rfl
theorem ntotEig_def :
    ntotEig = fun p : Fin 2 × ℕ ↦ (p.2 : ℝ) + if p.1 = 0 then 1 else 0 := by rfl
theorem h0Eig_def (ω : ℝ) :
    h0Eig ω = fun p : Fin 2 × ℕ ↦
      ω * ((if p.1 = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) + (p.2 : ℝ)) := by rfl

@[simp] theorem numberEig_apply (p : Fin 2 × ℕ) : numberEig p = (p.2 : ℝ) := by rfl
@[simp] theorem ntotEig_apply (p : Fin 2 × ℕ) :
    ntotEig p = (p.2 : ℝ) + if p.1 = 0 then 1 else 0 := by rfl
@[simp] theorem h0Eig_apply (ω : ℝ) (p : Fin 2 × ℕ) :
    h0Eig ω p = ω * ((if p.1 = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) + (p.2 : ℝ)) := by rfl

/-- Maximal diagonal operator on `SpinBosonH` with real eigenvalues `Λ : Fin 2 × ℕ → ℝ`. -/
noncomputable def diagSpinBosonOp (Λ : Fin 2 × ℕ → ℝ) : SpinBosonH →ₗ.[ℂ] SpinBosonH :=
  LinearPMap.unitaryConj fockHilbertBasis.repr.symm
    (MeasureTheory.lpDiagonalOp fun p ↦ (Λ p : ℂ))

/-- Maximal self-adjoint bosonic number operator `N = I ⊗ a†a` on `SpinBosonH`. -/
noncomputable def numberOp : SpinBosonH →ₗ.[ℂ] SpinBosonH := diagSpinBosonOp numberEig

/-- Maximal self-adjoint total excitation number operator `𝒩 = P_+ ⊗ I + I ⊗ N` on `SpinBosonH`.
-/
noncomputable def NtotOp : SpinBosonH →ₗ.[ℂ] SpinBosonH := diagSpinBosonOp ntotEig

/-- Maximal self-adjoint uncoupled Hamiltonian `H₀` on `SpinBosonH`. -/
noncomputable def H0Op (ω : ℝ) : SpinBosonH →ₗ.[ℂ] SpinBosonH := diagSpinBosonOp (h0Eig ω)

theorem diagSpinBosonOp_def (Λ : Fin 2 × ℕ → ℝ) :
    diagSpinBosonOp Λ = LinearPMap.unitaryConj fockHilbertBasis.repr.symm
      (MeasureTheory.lpDiagonalOp fun p ↦ (Λ p : ℂ)) := by rfl
theorem numberOp_def : numberOp = diagSpinBosonOp numberEig := by rfl
theorem NtotOp_def : NtotOp = diagSpinBosonOp ntotEig := by rfl
theorem H0Op_def (ω : ℝ) : H0Op ω = diagSpinBosonOp (h0Eig ω) := by rfl

theorem isSelfAdjoint_diagSpinBosonOp (Λ : Fin 2 × ℕ → ℝ) : IsSelfAdjoint (diagSpinBosonOp Λ) :=
  MeasureTheory.isSelfAdjoint_unitaryConj_lpDiagonalOp_ofReal Λ fockHilbertBasis.repr.symm
theorem isSelfAdjoint_numberOp : IsSelfAdjoint numberOp := isSelfAdjoint_diagSpinBosonOp numberEig
theorem isSelfAdjoint_NtotOp : IsSelfAdjoint NtotOp := isSelfAdjoint_diagSpinBosonOp ntotEig
theorem isSelfAdjoint_H0Op (ω : ℝ) : IsSelfAdjoint (H0Op ω) :=
  isSelfAdjoint_diagSpinBosonOp (h0Eig ω)

theorem mem_diagSpinBosonOp_domain_iff (Λ : Fin 2 × ℕ → ℝ) (Ψ : SpinBosonH) :
    Ψ ∈ (diagSpinBosonOp Λ).domain ↔
      Summable fun p : Fin 2 × ℕ ↦ (Λ p) ^ 2 * ‖⟪fockState p.1 p.2, Ψ⟫_ℂ‖ ^ 2 := by
  rw [diagSpinBosonOp_def, LinearPMap.mem_unitaryConj_domain_iff]
  change fockHilbertBasis.repr Ψ ∈ MeasureTheory.lpDiagonalOpDomain (fun p ↦ (Λ p : ℂ)) ↔ _
  rw [MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, fockHilbertBasis_repr_apply]

theorem fockState_mem_diagSpinBosonOp_domain (Λ : Fin 2 × ℕ → ℝ) (j : Fin 2) (n : ℕ) :
    fockState j n ∈ (diagSpinBosonOp Λ).domain := by
  rw [diagSpinBosonOp_def, LinearPMap.mem_unitaryConj_domain_iff]
  have hfst : fockState j n = fockHilbertBasis (j, n) := by simp
  change fockHilbertBasis.repr (fockState j n) ∈
    (MeasureTheory.lpDiagonalOp fun p ↦ (Λ p : ℂ)).domain
  rw [hfst, fockHilbertBasis.repr_self]
  exact MeasureTheory.lpDiagonalOp_single_mem (fun p ↦ (Λ p : ℂ)) (j, n) 1

theorem diagSpinBosonOp_fockState (Λ : Fin 2 × ℕ → ℝ) (j : Fin 2) (n : ℕ) :
    diagSpinBosonOp Λ ⟨fockState j n, fockState_mem_diagSpinBosonOp_domain Λ j n⟩ =
      (Λ (j, n) : ℂ) • fockState j n := by
  have hsym : fockHilbertBasis.repr.symm (lp.single 2 (j, n) (1 : ℂ)) = fockState j n := by
    rw [← fockHilbertBasis.repr_self (j, n), fockHilbertBasis.repr.symm_apply_apply]; simp
  let v₀ : (MeasureTheory.lpDiagonalOp fun p ↦ (Λ p : ℂ)).domain :=
    ⟨lp.single 2 (j, n) (1 : ℂ), MeasureTheory.lpDiagonalOp_single_mem _ (j, n) 1⟩
  have hmap := LinearPMap.unitaryConj_apply_map fockHilbertBasis.repr.symm
    (MeasureTheory.lpDiagonalOp fun p ↦ (Λ p : ℂ)) v₀
  simp only [v₀, MeasureTheory.lpDiagonalOp_single, map_smul, hsym] at hmap
  have hmem : fockState j n ∈
      (LinearPMap.unitaryConj fockHilbertBasis.repr.symm
        (MeasureTheory.lpDiagonalOp fun p ↦ (Λ p : ℂ))).domain :=
    fockState_mem_diagSpinBosonOp_domain Λ j n
  change LinearPMap.unitaryConj fockHilbertBasis.repr.symm
      (MeasureTheory.lpDiagonalOp fun p ↦ (Λ p : ℂ)) ⟨fockState j n, hmem⟩ =
    (Λ (j, n) : ℂ) • fockState j n
  exact hmap

theorem realSpectralPVM_diagSpinBosonOp (Λ : Fin 2 × ℕ → ℝ) :
    (diagSpinBosonOp Λ).realSpectralPVM (isSelfAdjoint_diagSpinBosonOp Λ) =
      TauCeti.ProjValMeasure.eigenbasisPVM fockHilbertBasis Λ := by
  refine LinearPMap.realSpectralPVM_eq_eigenbasisPVM (isSelfAdjoint_diagSpinBosonOp Λ)
    fockHilbertBasis fun p ↦ ?_
  simp only [coe_fockHilbertBasis]
  exact ⟨fockState_mem_diagSpinBosonOp_domain Λ p.1 p.2, diagSpinBosonOp_fockState Λ p.1 p.2⟩

theorem norm_sq_diagSpinBosonOp_eq_tsum (Λ : Fin 2 × ℕ → ℝ) (Ψ : (diagSpinBosonOp Λ).domain) :
    ‖diagSpinBosonOp Λ Ψ‖ ^ 2 =
      ∑' p : Fin 2 × ℕ, (Λ p) ^ 2 * ‖⟪fockState p.1 p.2, (Ψ : SpinBosonH)⟫_ℂ‖ ^ 2 := by
  simpa only [coe_fockHilbertBasis] using
    LinearPMap.norm_sq_apply_eq_tsum_of_hilbertBasis (isSelfAdjoint_diagSpinBosonOp Λ)
      fockHilbertBasis (fun p ↦ by
        simp only [coe_fockHilbertBasis]
        exact ⟨fockState_mem_diagSpinBosonOp_domain Λ p.1 p.2, diagSpinBosonOp_fockState Λ p.1 p.2⟩)
      Ψ

private theorem inner_fockState_diagSpinBosonOp (Λ : Fin 2 × ℕ → ℝ)
    (Ψ : (diagSpinBosonOp Λ).domain) (p : Fin 2 × ℕ) :
    ⟪fockState p.1 p.2, diagSpinBosonOp Λ Ψ⟫_ℂ =
      (Λ p : ℂ) * ⟪fockState p.1 p.2, (Ψ : SpinBosonH)⟫_ℂ := by
  have hsym := (isSelfAdjoint_diagSpinBosonOp Λ).isFormalAdjoint
    ⟨fockState p.1 p.2, fockState_mem_diagSpinBosonOp_domain Λ p.1 p.2⟩ Ψ
  rw [← hsym, diagSpinBosonOp_fockState]
  rw [spinBoson_inner_smul_left, Complex.conj_ofReal]

theorem inner_diagSpinBosonOp_eq_tsum (Λ : Fin 2 × ℕ → ℝ)
    (Ξ : SpinBosonH) (Ψ : (diagSpinBosonOp Λ).domain) :
    ⟪Ξ, diagSpinBosonOp Λ Ψ⟫_ℂ =
      ∑' p : Fin 2 × ℕ, (Λ p : ℂ) *
        (⟪Ξ, fockState p.1 p.2⟫_ℂ * ⟪fockState p.1 p.2, (Ψ : SpinBosonH)⟫_ℂ) := by
  refine (fockHilbertBasis.hasSum_inner_mul_inner Ξ (diagSpinBosonOp Λ Ψ)).tsum_eq.symm.trans
    (tsum_congr fun p ↦ ?_)
  simp only [coe_fockHilbertBasis, inner_fockState_diagSpinBosonOp]; ring

theorem re_inner_diagSpinBosonOp_eq_tsum (Λ : Fin 2 × ℕ → ℝ) (Ψ : (diagSpinBosonOp Λ).domain) :
    (⟪(Ψ : SpinBosonH), diagSpinBosonOp Λ Ψ⟫_ℂ).re =
      ∑' p : Fin 2 × ℕ, Λ p * ‖⟪fockState p.1 p.2, (Ψ : SpinBosonH)⟫_ℂ‖ ^ 2 := by
  have hre := Complex.reCLM.hasSum
    (fockHilbertBasis.hasSum_inner_mul_inner (Ψ : SpinBosonH) (diagSpinBosonOp Λ Ψ))
  simp only [Complex.reCLM_apply] at hre
  refine hre.tsum_eq.symm.trans (tsum_congr fun p ↦ ?_)
  simp only [coe_fockHilbertBasis, inner_fockState_diagSpinBosonOp]
  set w : ℂ := ⟪(Ψ : SpinBosonH), fockState p.1 p.2⟫_ℂ
  rw [(inner_conj_symm (𝕜 := ℂ) (fockState p.1 p.2) (Ψ : SpinBosonH)).symm,
    show (w * ((Λ p : ℂ) * starRingEnd ℂ w)) = (((Λ p * ‖w‖ ^ 2 : ℝ) : ℂ)) by
      rw [mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring,
    Complex.ofReal_re, Complex.norm_conj]

theorem isNonnegative_diagSpinBosonOp {Λ : Fin 2 × ℕ → ℝ} (hΛ : ∀ p, 0 ≤ Λ p) :
    (diagSpinBosonOp Λ).IsNonnegative := by
  rw [LinearPMap.isNonnegative_iff]; intro Ψ
  change 0 ≤ (⟪(Ψ : SpinBosonH), diagSpinBosonOp Λ Ψ⟫_ℂ).re
  rw [re_inner_diagSpinBosonOp_eq_tsum]
  exact tsum_nonneg fun p ↦ mul_nonneg (hΛ p) (sq_nonneg _)

theorem isNonnegative_numberOp : numberOp.IsNonnegative :=
  isNonnegative_diagSpinBosonOp fun p ↦ Nat.cast_nonneg p.2

theorem isNonnegative_NtotOp : NtotOp.IsNonnegative :=
  isNonnegative_diagSpinBosonOp fun p ↦ by rw [ntotEig_apply]; split_ifs <;> positivity

private theorem liftCorePMap_le_diagSpinBosonOp_of_tmul
    (T : SpinBosonCore →ₗ[ℂ] SpinBosonCore) (Λ : Fin 2 × ℕ → ℝ)
    (htmul : ∀ (j : Fin 2) (n : ℕ) (v : EuclideanSpace ℂ (Fin 2)) (ψ : 𝓢(ℝ, ℂ)),
      ⟪fockState j n, coreToHilbert (T (v ⊗ₜ[ℂ] ψ))⟫_ℂ =
        (Λ (j, n) : ℂ) * ⟪fockState j n, coreToHilbert (v ⊗ₜ[ℂ] ψ)⟫_ℂ) :
    liftCorePMap T ≤ diagSpinBosonOp Λ := by
  have hcoord : ∀ (Φ : SpinBosonCore) (p : Fin 2 × ℕ),
      ⟪fockState p.1 p.2, coreToHilbert (T Φ)⟫_ℂ =
        (Λ p : ℂ) * ⟪fockState p.1 p.2, coreToHilbert Φ⟫_ℂ := fun Φ ⟨j, n⟩ ↦
    TensorProduct.inductionOn (motive := fun Φ ↦ ⟪fockState j n, coreToHilbert (T Φ)⟫_ℂ =
        (Λ (j, n) : ℂ) * ⟪fockState j n, coreToHilbert Φ⟫_ℂ)
      Φ (htmul j n) (fun x y hx hy ↦ by simp only [map_add, inner_add_right, hx, hy]; ring)
  have hdom : ∀ Ψ ∈ (liftCorePMap T).domain, Ψ ∈ (diagSpinBosonOp Λ).domain := by
    rintro _ ⟨Φ, rfl⟩
    rw [mem_diagSpinBosonOp_domain_iff]
    refine (fockHilbertBasis.hasSum_norm_sq_inner (coreToHilbert (T Φ))).summable.congr fun p ↦ ?_
    simp only [coe_fockHilbertBasis, hcoord Φ p, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
  refine ⟨hdom, fun x y hxy ↦ ?_⟩
  obtain ⟨Φ, hΦ⟩ := (mem_schwartzCore_iff (x : SpinBosonH)).mp x.2
  have hx : x = ⟨coreToHilbert Φ, coreToHilbert_mem_schwartzCore Φ⟩ := Subtype.ext hΦ.symm
  have hy : y = ⟨coreToHilbert Φ, hdom _ (hΦ ▸ x.2)⟩ := Subtype.ext (hxy.symm.trans hΦ.symm)
  rw [hx, hy, liftCorePMap_coreToHilbert]
  apply fockHilbertBasis.repr.injective; ext p
  rw [fockHilbertBasis_repr_apply, fockHilbertBasis_repr_apply, hcoord Φ p,
    inner_fockState_diagSpinBosonOp]

private theorem inner_fockState_coreToHilbert_tmul (j : Fin 2) (n : ℕ)
    (v : EuclideanSpace ℂ (Fin 2)) (ψ : 𝓢(ℝ, ℂ)) :
    ⟪fockState j n, coreToHilbert (v ⊗ₜ[ℂ] ψ)⟫_ℂ =
      ⟪EuclideanSpace.single j (1 : ℂ), v⟫_ℂ * ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ := by
  rw [fockState_def, coreToHilbert_tmul, TensorProduct.inner_tmul]

theorem core_le_numberOp : liftCorePMap numberCoreOp ≤ numberOp := by
  refine liftCorePMap_le_diagSpinBosonOp_of_tmul numberCoreOp numberEig fun j n v ψ ↦ ?_
  rw [numberCoreOp_tmul, inner_fockState_coreToHilbert_tmul, inner_fockState_coreToHilbert_tmul,
    inner_hermiteFunctionLp_toL2CLM_numberCLM, numberEig_apply]; push_cast; ring

theorem core_le_NtotOp : liftCorePMap NtotCoreOp ≤ NtotOp := by
  refine liftCorePMap_le_diagSpinBosonOp_of_tmul NtotCoreOp ntotEig fun j n v ψ ↦ ?_
  rw [NtotCoreOp_tmul, map_add, inner_add_right, inner_fockState_coreToHilbert_tmul,
    inner_fockState_coreToHilbert_tmul, inner_fockState_coreToHilbert_tmul,
    inner_hermiteFunctionLp_toL2CLM_numberCLM, ntotEig_apply, euclidean_fin2_decomp v]
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, single_zero_eq_e1, map_add, map_smul, projPlus_e₁,
      projPlus_e₂, smul_zero, add_zero, inner_add_right, inner_smul_right, inner_e₁_e₁, inner_e₁_e₂,
      mul_one, mul_zero, ↓reduceIte]; push_cast; ring
  · simp only [Fin.mk_one, Fin.isValue, single_one_eq_e2, map_add, map_smul, projPlus_e₁,
      projPlus_e₂, smul_zero, add_zero, inner_add_right, inner_smul_right, inner_e₂_e₁, inner_e₂_e₂,
      mul_zero, mul_one, zero_add, one_ne_zero, ↓reduceIte]; push_cast; ring

theorem core_le_H0Op (ω : ℝ) : liftCorePMap (H0Core ω) ≤ H0Op ω := by
  refine liftCorePMap_le_diagSpinBosonOp_of_tmul (H0Core ω) (h0Eig ω) fun j n v ψ ↦ ?_
  rw [H0Core_tmul, map_add, map_smul, map_smul, inner_add_right, spinBoson_inner_smul_right,
    spinBoson_inner_smul_right, inner_fockState_coreToHilbert_tmul,
    inner_fockState_coreToHilbert_tmul, inner_fockState_coreToHilbert_tmul,
    inner_hermiteFunctionLp_toL2CLM_numberCLM, h0Eig_apply, euclidean_fin2_decomp v]
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, single_zero_eq_e1, map_add, map_smul, sigmaZ_e₁,
      sigmaZ_e₂, smul_neg, inner_add_right, inner_smul_right, inner_neg_right, inner_e₁_e₁,
      inner_e₁_e₂, mul_one, mul_zero, neg_zero, add_zero, ↓reduceIte]; push_cast; ring
  · simp only [Fin.mk_one, Fin.isValue, single_one_eq_e2, map_add, map_smul, sigmaZ_e₁,
      sigmaZ_e₂, smul_neg, inner_add_right, inner_smul_right, inner_neg_right, inner_e₂_e₁,
      inner_e₂_e₂, mul_zero, mul_one, zero_add, one_ne_zero, ↓reduceIte]; push_cast; ring

private theorem tendsto_fin2_prod_range :
    Tendsto (fun N : ℕ ↦ (Finset.univ ×ˢ Finset.range N : Finset (Fin 2 × ℕ))) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro s
  refine ⟨(s.sup Prod.snd) + 1, fun N hN p hp ↦ ?_⟩
  simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
  exact Nat.lt_of_le_of_lt (Finset.le_sup (f := Prod.snd) hp)
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hN)

private theorem closure_liftCorePMap_eq_diagSpinBosonOp
    (T : SpinBosonCore →ₗ[ℂ] SpinBosonCore) (Λ : Fin 2 × ℕ → ℝ)
    (hle : liftCorePMap T ≤ diagSpinBosonOp Λ) :
    (liftCorePMap T).closure = diagSpinBosonOp Λ := by
  set A := diagSpinBosonOp Λ
  have hA : IsSelfAdjoint A := isSelfAdjoint_diagSpinBosonOp Λ
  have hc : (liftCorePMap T).IsClosable :=
    LinearPMap.isClosable_iff_exists_closed_extension.mpr ⟨A, hA.isClosed, hle⟩
  refine le_antisymm
    (by simpa only [hA.isClosed.closure_eq] using hA.isClosed.isClosable.closure_mono hle) ?_
  have hmem_cl : ∀ Ψ : A.domain, ((Ψ : SpinBosonH), A Ψ) ∈ ((liftCorePMap T).closure).graph := by
    intro Ψ
    rw [← SetLike.mem_coe, ← hc.graph_closure_eq_closure_graph, Submodule.topologicalClosure_coe]
    let Φ : ℕ → SpinBosonCore := fun N ↦ ∑ p ∈ (Finset.univ ×ˢ Finset.range N : Finset _),
      ⟪fockState p.1 p.2, (Ψ : SpinBosonH)⟫_ℂ • fockCore p.1 p.2
    have hfst : Tendsto (fun N : ℕ ↦ coreToHilbert (Φ N)) atTop (𝓝 (Ψ : SpinBosonH)) := by
      refine ((fockHilbertBasis.hasSum_repr (Ψ : SpinBosonH)).comp
        tendsto_fin2_prod_range).congr fun N ↦ ?_
      simp only [Function.comp_apply, Φ, map_sum, map_smul, coreToHilbert_fockCore,
        fockHilbertBasis_repr_apply, coe_fockHilbertBasis]
    have hsnd : Tendsto (fun N : ℕ ↦ coreToHilbert (T (Φ N))) atTop (𝓝 (A Ψ)) := by
      refine ((fockHilbertBasis.hasSum_repr (A Ψ)).comp tendsto_fin2_prod_range).congr fun N ↦ ?_
      simp only [Function.comp_apply, Φ, map_sum, map_smul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hfp : coreToHilbert (T (fockCore p.1 p.2)) = (Λ p : ℂ) • fockState p.1 p.2 := by
        have hl : coreToHilbert (T (fockCore p.1 p.2)) =
            A ⟨fockState p.1 p.2, hle.1 (fockState_mem_schwartzCore p.1 p.2)⟩ := by
          rw [← liftCorePMap_coreToHilbert T (fockCore p.1 p.2)]
          exact hle.2 (coreToHilbert_fockCore p.1 p.2)
        exact hl.trans (diagSpinBosonOp_fockState Λ p.1 p.2)
      rw [hfp, fockHilbertBasis_repr_apply, coe_fockHilbertBasis,
        inner_fockState_diagSpinBosonOp, smul_smul, mul_comm]
    refine mem_closure_of_tendsto (hfst.prodMk_nhds hsnd) (Eventually.of_forall fun N ↦ ?_)
    rw [SetLike.mem_coe, (liftCorePMap T).mem_graph_iff]
    exact ⟨⟨coreToHilbert (Φ N), coreToHilbert_mem_schwartzCore (Φ N)⟩, rfl,
      liftCorePMap_coreToHilbert T (Φ N)⟩
  have hdom : A.domain ≤ (liftCorePMap T).closure.domain := fun x hx ↦ by
    obtain ⟨y, hy1, _⟩ := ((liftCorePMap T).closure.mem_graph_iff).mp (hmem_cl ⟨x, hx⟩)
    dsimp only at hy1; exact hy1 ▸ y.2
  refine ⟨hdom, fun x y hxy ↦ ?_⟩
  obtain ⟨z, hz1, hz2⟩ := ((liftCorePMap T).closure.mem_graph_iff).mp (hmem_cl x)
  dsimp only at hz1 hz2; rw [← hz2, Subtype.ext (hz1.trans hxy)]

theorem closure_liftCorePMap_numberCoreOp : (liftCorePMap numberCoreOp).closure = numberOp :=
  closure_liftCorePMap_eq_diagSpinBosonOp numberCoreOp numberEig core_le_numberOp

theorem closure_liftCorePMap_NtotCoreOp : (liftCorePMap NtotCoreOp).closure = NtotOp :=
  closure_liftCorePMap_eq_diagSpinBosonOp NtotCoreOp ntotEig core_le_NtotOp

theorem closure_liftCorePMap_H0Core (ω : ℝ) : (liftCorePMap (H0Core ω)).closure = H0Op ω :=
  closure_liftCorePMap_eq_diagSpinBosonOp (H0Core ω) (h0Eig ω) (core_le_H0Op ω)

theorem H0Op_domain_of_ne_zero {ω : ℝ} (hω : ω ≠ 0) : (H0Op ω).domain = numberOp.domain := by
  ext Ψ
  rw [H0Op_def, numberOp_def, mem_diagSpinBosonOp_domain_iff, mem_diagSpinBosonOp_domain_iff]
  have hnorm_sum : Summable fun p : Fin 2 × ℕ ↦ ‖⟪fockState p.1 p.2, Ψ⟫_ℂ‖ ^ 2 := by
    simpa only [coe_fockHilbertBasis] using (fockHilbertBasis.hasSum_norm_sq_inner Ψ).summable
  constructor
  · intro hH0
    refine (hH0.mul_left (2 * ω⁻¹ ^ 2) |>.add (hnorm_sum.mul_left (1 / 2 : ℝ))).of_nonneg_of_le
      (fun _ ↦ by positivity) fun p ↦ ?_
    set c : ℝ := if p.1 = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
    have hc : c ^ 2 = (1 / 4 : ℝ) := by dsimp only [c]; split_ifs <;> norm_num
    have hnp : numberEig p = ω⁻¹ * h0Eig ω p - c := by
      simp only [h0Eig_apply, numberEig_apply]; field_simp [hω]; dsimp only [c]; ring
    have hrel : (numberEig p) ^ 2 ≤ 2 * ω⁻¹ ^ 2 * (h0Eig ω p) ^ 2 + (1 / 2 : ℝ) := by
      calc (numberEig p) ^ 2 = (ω⁻¹ * h0Eig ω p - c) ^ 2 := by rw [hnp]
        _ ≤ 2 * ((ω⁻¹ * h0Eig ω p) ^ 2 + c ^ 2) := by nlinarith [sq_nonneg (ω⁻¹ * h0Eig ω p + c)]
        _ = 2 * ω⁻¹ ^ 2 * (h0Eig ω p) ^ 2 + (1 / 2 : ℝ) := by rw [hc]; ring
    nlinarith [sq_nonneg ‖⟪fockState p.1 p.2, Ψ⟫_ℂ‖]
  · intro hN
    refine (hN.mul_left (2 * ω ^ 2) |>.add (hnorm_sum.mul_left (ω ^ 2 / 2))).of_nonneg_of_le
      (fun _ ↦ by positivity) fun p ↦ ?_
    have hle : ((if p.1 = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) + (p.2 : ℝ)) ^ 2 ≤
        2 * ((1 / 4 : ℝ) + (p.2 : ℝ) ^ 2) := by
      split_ifs <;> nlinarith [sq_nonneg ((p.2 : ℝ) - 1 / 2), sq_nonneg ((p.2 : ℝ) + 1 / 2)]
    have hrel : (h0Eig ω p) ^ 2 ≤ 2 * ω ^ 2 * (numberEig p) ^ 2 + ω ^ 2 / 2 := by
      rw [h0Eig_apply, numberEig_apply, mul_pow]; nlinarith [sq_nonneg ω]
    nlinarith [sq_nonneg ‖⟪fockState p.1 p.2, Ψ⟫_ℂ‖]

private theorem isSelfAdjoint_projPlus : IsSelfAdjoint projPlus := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', projPlus_def]
  apply clm_fin2_ext <;> apply ext_inner_left ℂ <;> intro u <;>
    rw [euclidean_fin2_decomp u, ContinuousLinearMap.adjoint_inner_right] <;>
    simp [inner_add_left, inner_smul_left]

theorem NtotOp_eq_numberOp_add_projPlus :
    NtotOp = numberOp.addBounded (boundedSpinOp projPlus) := by
  have hsa_rhs : IsSelfAdjoint (numberOp.addBounded (boundedSpinOp projPlus)) :=
    LinearPMap.isSelfAdjoint_addBounded isSelfAdjoint_numberOp
      (by rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_boundedSpinOp,
        ContinuousLinearMap.isSelfAdjoint_iff'.mp isSelfAdjoint_projPlus])
  have hle_core : liftCorePMap NtotCoreOp ≤ numberOp.addBounded (boundedSpinOp projPlus) := by
    have hdom : (liftCorePMap NtotCoreOp).domain ≤
        (numberOp.addBounded (boundedSpinOp projPlus)).domain := by
      rw [LinearPMap.addBounded_domain]; exact core_le_numberOp.1
    refine ⟨hdom, fun x y hxy ↦ ?_⟩
    obtain ⟨Φ, hΦ⟩ := (mem_schwartzCore_iff (x : SpinBosonH)).mp x.2
    have hx : x = ⟨coreToHilbert Φ, coreToHilbert_mem_schwartzCore Φ⟩ := Subtype.ext hΦ.symm
    have hy : y = ⟨coreToHilbert Φ, hdom (hΦ ▸ x.2)⟩ := Subtype.ext (hxy.symm.trans hΦ.symm)
    rw [hx, hy, liftCorePMap_coreToHilbert, LinearPMap.addBounded_apply, NtotCoreOp_def,
      LinearMap.add_apply, map_add, ← boundedSpinOp_coreToHilbert,
      ← liftCorePMap_coreToHilbert numberCoreOp Φ,
      core_le_numberOp.2 (x := ⟨coreToHilbert Φ, coreToHilbert_mem_schwartzCore Φ⟩)
        (y := ⟨coreToHilbert Φ, core_le_numberOp.1 (coreToHilbert_mem_schwartzCore Φ)⟩) rfl,
      add_comm]
  have hle : NtotOp ≤ numberOp.addBounded (boundedSpinOp projPlus) := by
    rw [← closure_liftCorePMap_NtotCoreOp]
    simpa only [hsa_rhs.isClosed.closure_eq] using hsa_rhs.isClosed.isClosable.closure_mono hle_core
  exact isSelfAdjoint_NtotOp.eq_of_le hsa_rhs hle

/-- Promotes a unitary strongly continuous group on `SpinBosonH` to `SpinBosonH →L[ℂ] SpinBosonH`.
-/
noncomputable def toUnitaryCLM
    (U : TauCeti.Semigroups.StronglyContinuousGroup SpinBosonH) (hU : U.IsUnitary) (t : ℝ) :
    SpinBosonH →L[ℂ] SpinBosonH where
  toFun := U t
  map_add' x y := (U t).map_add x y
  map_smul' c x := hU.map_smul t c x
  cont := (U t).continuous

section
variable (U : TauCeti.Semigroups.StronglyContinuousGroup SpinBosonH) (hU : U.IsUnitary)

theorem toUnitaryCLM_def (t : ℝ) : ⇑(toUnitaryCLM U hU t) = ⇑(U t) := by rfl

@[simp] theorem toUnitaryCLM_apply (t : ℝ) (Ψ : SpinBosonH) :
    toUnitaryCLM U hU t Ψ = U t Ψ := by rfl

theorem norm_toUnitaryCLM_le_one (t : ℝ) : ‖toUnitaryCLM U hU t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Ψ ↦ by
    rw [one_mul, toUnitaryCLM_apply, hU.norm_map]

theorem isometry_toUnitaryCLM (t : ℝ) : Isometry (toUnitaryCLM U hU t) := hU.isometry t

theorem norm_toUnitaryCLM (t : ℝ) (Ψ : SpinBosonH) : ‖toUnitaryCLM U hU t Ψ‖ = ‖Ψ‖ :=
  hU.norm_map t Ψ

theorem inner_toUnitaryCLM (t : ℝ) (Ψ Ξ : SpinBosonH) :
    ⟪toUnitaryCLM U hU t Ψ, toUnitaryCLM U hU t Ξ⟫_ℂ = ⟪Ψ, Ξ⟫_ℂ := hU.inner_map_map t Ψ Ξ

@[simp] theorem toUnitaryCLM_zero :
    toUnitaryCLM U hU 0 = ContinuousLinearMap.id ℂ SpinBosonH := by ext Ψ; simp

theorem toUnitaryCLM_add (s t : ℝ) :
    toUnitaryCLM U hU (s + t) = (toUnitaryCLM U hU s).comp (toUnitaryCLM U hU t) := by ext Ψ; simp

@[simp] theorem adjoint_toUnitaryCLM (t : ℝ) :
    ContinuousLinearMap.adjoint (toUnitaryCLM U hU t) = toUnitaryCLM U hU (-t) := by
  ext Ψ; apply ext_inner_left ℂ; intro Ξ
  rw [ContinuousLinearMap.adjoint_inner_right, toUnitaryCLM_apply, toUnitaryCLM_apply,
    ← hU.inner_map_map (-t) (U t Ξ) Ψ, U.map_neg_apply_map_apply]

end

/-- Strongly continuous unitary group generated by `H₀` via Stone's theorem. -/
noncomputable def unitaryGroupH0 (ω : ℝ) :
    TauCeti.Semigroups.StronglyContinuousGroup SpinBosonH :=
  TauCeti.ProjValMeasure.pvmUnitaryGroup ((H0Op ω).realSpectralPVM (isSelfAdjoint_H0Op ω))

theorem unitaryGroupH0_def (ω : ℝ) :
    unitaryGroupH0 ω =
      TauCeti.ProjValMeasure.pvmUnitaryGroup ((H0Op ω).realSpectralPVM (isSelfAdjoint_H0Op ω)) :=
  by rfl

theorem isUnitary_unitaryGroupH0 (ω : ℝ) : (unitaryGroupH0 ω).IsUnitary :=
  TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup _

/-- Unitary propagator `e^{-i t H₀}` on `SpinBosonH`. -/
noncomputable def evolH0 (ω t : ℝ) : SpinBosonH →L[ℂ] SpinBosonH :=
  toUnitaryCLM (unitaryGroupH0 ω) (isUnitary_unitaryGroupH0 ω) (-t)

theorem evolH0_def (ω t : ℝ) :
    evolH0 ω t = toUnitaryCLM (unitaryGroupH0 ω) (isUnitary_unitaryGroupH0 ω) (-t) := by rfl

@[simp] theorem evolH0_fockState (ω t : ℝ) (j : Fin 2) (n : ℕ) :
    evolH0 ω t (fockState j n) =
      Complex.exp (-(Complex.I * (t : ℂ) * (h0Eig ω (j, n) : ℂ))) • fockState j n := by
  have heig : ∀ p : Fin 2 × ℕ, ∃ h : fockHilbertBasis p ∈ (H0Op ω).domain,
      H0Op ω ⟨fockHilbertBasis p, h⟩ = (h0Eig ω p : ℂ) • fockHilbertBasis p := fun p ↦ by
    simp only [coe_fockHilbertBasis, H0Op_def]
    exact ⟨fockState_mem_diagSpinBosonOp_domain (h0Eig ω) p.1 p.2,
      diagSpinBosonOp_fockState (h0Eig ω) p.1 p.2⟩
  have hfst : fockState j n = fockHilbertBasis (j, n) := by simp
  rw [evolH0_def, toUnitaryCLM_apply, unitaryGroupH0_def,
    TauCeti.ProjValMeasure.pvmUnitaryGroup_apply, hfst,
    LinearPMap.integral_realSpectralPVM_eigenbasis (isSelfAdjoint_H0Op ω) fockHilbertBasis heig]
  simp [TauCeti.ProjValMeasure.expISymbol_apply]

@[simp] theorem evolH0_zero (ω : ℝ) : evolH0 ω 0 = ContinuousLinearMap.id ℂ SpinBosonH := by
  rw [evolH0_def, neg_zero, toUnitaryCLM_zero]

theorem evolH0_add (ω t₁ t₂ : ℝ) :
    evolH0 ω (t₁ + t₂) = (evolH0 ω t₁).comp (evolH0 ω t₂) := by
  rw [evolH0_def, evolH0_def, evolH0_def, neg_add, toUnitaryCLM_add]

@[simp] theorem evolH0_adjoint (ω t : ℝ) :
    ContinuousLinearMap.adjoint (evolH0 ω t) = evolH0 ω (-t) := by
  rw [evolH0_def, evolH0_def, adjoint_toUnitaryCLM]

@[simp] theorem norm_evolH0 (ω t : ℝ) (Ψ : SpinBosonH) : ‖evolH0 ω t Ψ‖ = ‖Ψ‖ :=
  norm_toUnitaryCLM _ _ _ _

@[simp] theorem inner_evolH0 (ω t : ℝ) (Ψ Ξ : SpinBosonH) :
    ⟪evolH0 ω t Ψ, evolH0 ω t Ξ⟫_ℂ = ⟪Ψ, Ξ⟫_ℂ := inner_toUnitaryCLM _ _ _ _ _

theorem evolH0_coreToHilbert (ω t : ℝ) (Φ : SpinBosonCore) :
    evolH0 ω t (coreToHilbert Φ) = coreToHilbert (coreH0Flow ω t Φ) := by
  apply fockHilbertBasis.repr.injective; ext ⟨j, n⟩
  rw [fockHilbertBasis_repr_apply, fockHilbertBasis_repr_apply]
  have hadj : ⟪fockState j n, evolH0 ω t (coreToHilbert Φ)⟫_ℂ =
      ⟪evolH0 ω (-t) (fockState j n), coreToHilbert Φ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, evolH0_adjoint]
  rw [hadj, evolH0_fockState, spinBoson_inner_smul_left, ← Complex.exp_conj,
    show starRingEnd ℂ (-(Complex.I * ((-t : ℝ) : ℂ) * (h0Eig ω (j, n) : ℂ))) =
      -(Complex.I * (t : ℂ) * (h0Eig ω (j, n) : ℂ)) by simp [mul_assoc]]
  refine TensorProduct.inductionOn (motive := fun Φ ↦
      Complex.exp (-(Complex.I * (t : ℂ) * (h0Eig ω (j, n) : ℂ))) *
        ⟪fockState j n, coreToHilbert Φ⟫_ℂ =
        ⟪fockState j n, coreToHilbert (coreH0Flow ω t Φ)⟫_ℂ)
    Φ (fun v ψ ↦ ?_) (fun x y hx hy ↦ by simp only [map_add, inner_add_right, mul_add, hx, hy])
  rw [coreH0Flow_tmul, inner_fockState_coreToHilbert_tmul, inner_fockState_coreToHilbert_tmul,
    inner_hermiteFunctionLp_toL2CLM_oscillatorPhase, euclidean_fin2_decomp v]
  have hexp (x a b y : ℂ) : x * Complex.exp a * (Complex.exp b * y) =
      Complex.exp (a + b) * (x * y) := by rw [Complex.exp_add]; ring
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, single_zero_eq_e1, map_add, map_smul, qubitPhase_e₁,
      qubitPhase_e₂, inner_add_right, inner_smul_right, inner_e₁_e₁, inner_e₁_e₂, mul_one,
      mul_zero, add_zero, h0Eig_apply, ↓reduceIte]
    rw [hexp]; congr 2; push_cast; ring
  · simp only [Fin.mk_one, Fin.isValue, single_one_eq_e2, map_add, map_smul, qubitPhase_e₁,
      qubitPhase_e₂, inner_add_right, inner_smul_right, inner_e₂_e₁, inner_e₂_e₂, mul_zero,
      mul_one, zero_add, h0Eig_apply, one_ne_zero, ↓reduceIte]
    rw [hexp]; congr 2; push_cast; ring

end Papers.arxiv_2301_02269
