module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Janković, Jean-Gabriel Hartmann,
   Mario Ruben, Paul-Antoine Hervieux, "Noisy Qudit vs Multiple Qubits : Conditions on Gate
   Efficiency for Enhancing Fidelity", arXiv:2302.04543 (v4), https://arxiv.org/abs/2302.04543,
   DOI: https://doi.org/10.1038/s41534-024-00829-6. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import PaperLib.InformationTheory.UnitaryDesign.GateFidelity
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Normed.Operator.NormedSpace
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Core Definitions and Lindblad Semigroup APIs for Noisy Qudit vs. Multiple Qubits

Core mathematical definitions and basic APIs for the formalization of `arXiv:2302.04543v4`
(Janković, Hartmann, Ruben, Hervieux, *Noisy Qudit vs Multiple Qubits : Conditions on Gate
Efficiency for Enhancing Fidelity*). Built directly on canonical `Mathlib`, `TauCeti`, and
`PaperLib` matrix/quantum-channel carriers inside `Papers.arxiv_2302_04543`.

## Main declarations

* `IsPureState`: pure quantum state predicate (`IsHermitian`, unit trace, idempotent).
* `jozsaFidelity`, `infidelity`: Jozsa state fidelity and infidelity (`1 - \mathcal{F}`).
* `stateExpectation`, `collapseVariance`: operator expectation `\mathrm{Tr}(\rho A)` and
  collapse-operator variance
  `\Delta_\rho L = \mathrm{Tr}(\rho L^\dagger L) - |\mathrm{Tr}(\rho L)|^2`.
* `hamiltonianMap`, `dissipatorTerm`, `dissipatorOp`, `lindbladGenerator`,
  `multiLindbladGenerator`: Lindblad master equation generators on `Matrix d d ℂ`.
* `expLinearMap`, `unitaryEvol`, `unitaryEvolUnitary`, `expLindbladPropagator`,
  `expMultiLindbladPropagator`: operator exponentials, unitary evolution, and trace-preserving
  Lindblad propagators with calculus (`HasDerivAt`) and Duhamel perturbation APIs.
* `krausPerturbationM`, `singleKrausOps`, `multiKrausOps`: first-order Lindblad perturbation matrix
  and discrete first-order Kraus families.
* `spinJz`, `spinJPlus`, `spinJx`, `spinJy`, `qubitDephasingOp`, `quditLocalOp`: spin-$j$ matrix
  generators and multipartite subsystem-lift collapse operators.
* `quditAGISlope`, `spinJzAGISlope`, `qubitsAGISlope`, `quditsHomogAGISlope`,
  `quditsInhomogAGISlope`, `quditProcessSlope`, `criticalTauRatio`: first-order average gate
  infidelity slopes, process infidelity slopes, and the critical coherence-time ratio
  `(d^2 - 1) / (3 \log_2 d)`.

## Source correspondence

Corresponds to definitions across Sections 2.1--2.4, 3.3--3.4, and Appendix A of
`aipsamp.tex` (`arXiv:2302.04543v4`):
* `\label{eq:master}` (L222): `hamiltonianMap`, `dissipatorTerm`, `lindbladGenerator`,
  `multiLindbladGenerator`.
* `\label{eq:rhopertresult}` (L236): `krausPerturbationM`.
* `\label{eq:deffid}`, `\label{eq:flucdissip}` (L242--L259): `jozsaFidelity`,
  `infidelity`, `stateExpectation`, `collapseVariance`.
* `\label{eq:krausop}` (L294), `\label{eq:Lkqubit}` (L333), `\label{eq:krausopqubits}` (L340):
  `singleKrausOps`, `qubitDephasingOp`, `multiKrausOps`, `quditLocalOp`.
* `\label{eq:avEqudits}`,
  `\label{eq:d^Ngene}` (L310--L381, L397, L418): `quditAGISlope`, `spinJzAGISlope`,
  `qubitsAGISlope`, `quditsHomogAGISlope`, `quditsInhomogAGISlope`, `quditProcessSlope`,
  `criticalTauRatio`.

## Formalization Notes

None (all source discrepancies are documented and witnessed in `HigherOrderExpansion.lean`).
-/

public section

noncomputable section

open MeasureTheory NormedSpace
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Papers.arxiv_2302_04543

/-! ### 1. Pure quantum states -/

section PureStates

variable {d : Type*} [Fintype d]

/-- A matrix `ρ : Matrix d d ℂ` represents a *pure quantum state* when it is Hermitian, has unit
trace, and is idempotent (`ρ * ρ = ρ`). -/
def IsPureState (ρ : Matrix d d ℂ) : Prop :=
  ρ.IsHermitian ∧ ρ.trace = 1 ∧ ρ * ρ = ρ

/-- Definitional expansion of `IsPureState`. -/
theorem isPureState_def (ρ : Matrix d d ℂ) :
    IsPureState ρ = (ρ.IsHermitian ∧ ρ.trace = 1 ∧ ρ * ρ = ρ) := by rfl

/-- Equivalent characterization of `IsPureState`. -/
@[simp]
theorem isPureState_iff {ρ : Matrix d d ℂ} :
    IsPureState ρ ↔ ρ.IsHermitian ∧ ρ.trace = 1 ∧ ρ * ρ = ρ := by rfl

theorem IsPureState.isHermitian {ρ : Matrix d d ℂ} (hρ : IsPureState ρ) : ρ.IsHermitian := hρ.1

theorem IsPureState.trace {ρ : Matrix d d ℂ} (hρ : IsPureState ρ) : ρ.trace = 1 := hρ.2.1

theorem IsPureState.mul_self {ρ : Matrix d d ℂ} (hρ : IsPureState ρ) : ρ * ρ = ρ := hρ.2.2

/-- Every pure state is positive semidefinite. -/
theorem IsPureState.posSemidef {ρ : Matrix d d ℂ} (hρ : IsPureState ρ) : ρ.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hρ.isHermitian fun x ↦ ?_
  have h1 : star x ⬝ᵥ (ρ *ᵥ x) = star (ρ *ᵥ x) ⬝ᵥ (ρ *ᵥ x) := by
    calc
      star x ⬝ᵥ (ρ *ᵥ x) = star x ⬝ᵥ ((ρ * ρ) *ᵥ x) := by rw [hρ.mul_self]
      _ = star x ⬝ᵥ (ρᴴ *ᵥ (ρ *ᵥ x)) := by rw [hρ.isHermitian.eq, Matrix.mulVec_mulVec]
      _ = star (ρ *ᵥ x) ⬝ᵥ (ρ *ᵥ x) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  rw [h1]
  simp only [dotProduct, Pi.star_apply, Complex.star_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Complex.conj_mul']
  simp [Complex.le_def]

/-- Every pure state is a density matrix (`Matrix.IsDensityMatrix`). -/
theorem IsPureState.isDensityMatrix {ρ : Matrix d d ℂ} (hρ : IsPureState ρ) :
    ρ.IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨hρ.posSemidef, hρ.trace⟩

/-- Unitary conjugation preserves `IsPureState`. -/
theorem IsPureState.conj_unitary [DecidableEq d] {ρ : Matrix d d ℂ} (hρ : IsPureState ρ)
    (U : Matrix.unitaryGroup d ℂ) :
    IsPureState ((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ) := by
  have hUU : (U : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Unitary.star_mul_self_of_mem U.2]
  refine ⟨?_, ?_, ?_⟩
  · exact Matrix.isHermitian_conj_iff_of_conjTranspose_mul_self hUU |>.mpr hρ.isHermitian
  · rw [Matrix.trace_conj_of_conjTranspose_mul_self hUU, hρ.trace]
  · calc
      ((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ) *
          ((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ)
        = (U : Matrix d d ℂ) * ρ * ((U : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ)) *
            ρ * (U : Matrix d d ℂ)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (U : Matrix d d ℂ) * (ρ * ρ) * (U : Matrix d d ℂ)ᴴ := by
            rw [hUU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = (U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ := by rw [hρ.mul_self]

/-- Any rank-one computational-basis projector `Matrix.single i i 1` is a pure state. -/
theorem isPureState_single [DecidableEq d] (i : d) :
    IsPureState (Matrix.single i i (1 : ℂ)) := by
  refine ⟨?_, by simp, ?_⟩
  · ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.single_apply, apply_ite star, star_one, star_zero]
    by_cases h1 : i = a <;> by_cases h2 : i = b <;> simp [h1, h2]
  · ext a b
    simp only [Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i]
    · by_cases ha : i = a <;> by_cases hb : i = b <;> simp [ha, hb]
    · intro k _ hk; simp [Ne.symm hk]
    · simp

end PureStates

/-! ### 2. Jozsa fidelity, infidelity, and collapse-operator variance -/

section FidelityAndVariance

variable {d : Type*} [Fintype d]

/-- **Jozsa state fidelity** between two matrices `ρ σ : Matrix d d ℂ`,
`\mathcal{F}(\rho, \sigma) = (\mathrm{Re}\,\mathrm{Tr}(\sqrt{\sqrt{\rho}\sigma\sqrt{\rho}}))^2`. -/
def jozsaFidelity [DecidableEq d] (ρ σ : Matrix d d ℂ) : ℝ :=
  (RCLike.re (CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ)).trace) ^ 2

/-- Definitional expansion of `jozsaFidelity`. -/
theorem jozsaFidelity_def [DecidableEq d] (ρ σ : Matrix d d ℂ) :
    jozsaFidelity ρ σ = (RCLike.re (CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ)).trace) ^ 2 := by
  rfl

/-- **State infidelity** relative to a target state,
`\mathscr{E}(\rho, \sigma) = 1 - \mathcal{F}(\rho, \sigma)`. -/
def infidelity [DecidableEq d] (ρ σ : Matrix d d ℂ) : ℝ :=
  1 - jozsaFidelity ρ σ

/-- Definitional expansion of `infidelity`. -/
theorem infidelity_def [DecidableEq d] (ρ σ : Matrix d d ℂ) :
    infidelity ρ σ = 1 - jozsaFidelity ρ σ := by rfl

/-- `jozsaFidelity` is always nonnegative. -/
theorem jozsaFidelity_nonneg [DecidableEq d] (ρ σ : Matrix d d ℂ) :
    0 ≤ jozsaFidelity ρ σ :=
  sq_nonneg _

/-- Complex expectation value `\langle A \rangle_\rho = \mathrm{Tr}(\rho A)`. -/
def stateExpectation (A ρ : Matrix d d ℂ) : ℂ :=
  (ρ * A).trace

/-- Definitional expansion of `stateExpectation`. -/
theorem stateExpectation_def (A ρ : Matrix d d ℂ) :
    stateExpectation A ρ = (ρ * A).trace := by rfl

/-- Evaluation lemma for `stateExpectation`. -/
theorem stateExpectation_apply (A ρ : Matrix d d ℂ) :
    stateExpectation A ρ = (ρ * A).trace := by rfl

@[simp]
theorem stateExpectation_zero_left (ρ : Matrix d d ℂ) : stateExpectation 0 ρ = 0 := by
  simp [stateExpectation_def]

@[simp]
theorem stateExpectation_zero_right (A : Matrix d d ℂ) : stateExpectation A 0 = 0 := by
  simp [stateExpectation_def]

/-- **Collapse-operator variance**
`\Delta_\rho L = \mathrm{Re}\,\mathrm{Tr}(\rho L^\dagger L) - |\mathrm{Tr}(\rho L)|^2`. -/
def collapseVariance (L ρ : Matrix d d ℂ) : ℝ :=
  RCLike.re (ρ * (Lᴴ * L)).trace - ‖(ρ * L).trace‖ ^ 2

/-- Definitional expansion of `collapseVariance`. -/
theorem collapseVariance_def (L ρ : Matrix d d ℂ) :
    collapseVariance L ρ = RCLike.re (ρ * (Lᴴ * L)).trace - ‖(ρ * L).trace‖ ^ 2 := by rfl

@[simp]
theorem collapseVariance_zero_left (ρ : Matrix d d ℂ) : collapseVariance 0 ρ = 0 := by
  simp [collapseVariance_def]

@[simp]
theorem collapseVariance_zero_right (L : Matrix d d ℂ) : collapseVariance L 0 = 0 := by
  simp [collapseVariance_def]

/-- For a Hermitian state `ρ`, `(collapseVariance L ρ : ℂ)` equals
`\mathrm{Tr}(\rho L^\dagger L) - \mathrm{Tr}(\rho L^\dagger)\mathrm{Tr}(\rho L)`. -/
theorem ofReal_collapseVariance_of_isHermitian {L ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) :
    (collapseVariance L ρ : ℂ) =
      (ρ * (Lᴴ * L)).trace - (ρ * Lᴴ).trace * (ρ * L).trace := by
  have hstar_tr : star (ρ * (Lᴴ * L)).trace = (ρ * (Lᴴ * L)).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hρ.eq, Matrix.trace_mul_comm]
  have hre : (RCLike.re (ρ * (Lᴴ * L)).trace : ℂ) = (ρ * (Lᴴ * L)).trace := by
    apply Complex.ext
    · rfl
    · have him := congrArg Complex.im hstar_tr
      simp only [Complex.star_def, Complex.conj_im] at him
      simpa using (by linarith : (ρ * (Lᴴ * L)).trace.im = 0).symm
  have hconj_tr : (ρ * Lᴴ).trace = star (ρ * L).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ.eq, Matrix.trace_mul_comm]
  rw [collapseVariance_def, Complex.ofReal_sub, hre, hconj_tr, Complex.star_def, Complex.conj_mul',
    Complex.ofReal_pow]

/-- Unitary conjugation invariance of `collapseVariance`:
`\Delta_{U \rho U^\dagger} L = \Delta_\rho (U^\dagger L U)`. -/
theorem collapseVariance_conj_unitary [DecidableEq d] (L ρ : Matrix d d ℂ)
    (U : Matrix.unitaryGroup d ℂ) :
    collapseVariance L ((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ) =
      collapseVariance ((U : Matrix d d ℂ)ᴴ * L * (U : Matrix d d ℂ)) ρ := by
  have hUU : (U : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Unitary.star_mul_self_of_mem U.2]
  have hUU' : (U : Matrix d d ℂ) * (U : Matrix d d ℂ)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem U.2]
  have htr1 : (((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ) * (Lᴴ * L)).trace =
      (ρ * (((U : Matrix d d ℂ)ᴴ * L * (U : Matrix d d ℂ))ᴴ *
        ((U : Matrix d d ℂ)ᴴ * L * (U : Matrix d d ℂ)))).trace := by
    calc
      (((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ) * (Lᴴ * L)).trace
        = ((U : Matrix d d ℂ) * (ρ * (U : Matrix d d ℂ)ᴴ * (Lᴴ * L))).trace := by
            simp only [Matrix.mul_assoc]
      _ = (ρ * (U : Matrix d d ℂ)ᴴ * (Lᴴ * L) * (U : Matrix d d ℂ)).trace := by
            rw [Matrix.trace_mul_comm]
      _ = (ρ * (((U : Matrix d d ℂ)ᴴ * Lᴴ * (U : Matrix d d ℂ)) *
            ((U : Matrix d d ℂ)ᴴ * L * (U : Matrix d d ℂ)))).trace := by
            simp only [Matrix.mul_assoc]
            congr 2
            calc
              (U : Matrix d d ℂ)ᴴ * (Lᴴ * (L * (U : Matrix d d ℂ)))
                = (U : Matrix d d ℂ)ᴴ *
                    (Lᴴ * ((1 : Matrix d d ℂ) * (L * (U : Matrix d d ℂ)))) := by
                    rw [Matrix.one_mul]
              _ = (U : Matrix d d ℂ)ᴴ * (Lᴴ * (((U : Matrix d d ℂ) * (U : Matrix d d ℂ)ᴴ) *
                    (L * (U : Matrix d d ℂ)))) := by rw [hUU']
              _ = (U : Matrix d d ℂ)ᴴ * (Lᴴ * ((U : Matrix d d ℂ) *
                    ((U : Matrix d d ℂ)ᴴ * (L * (U : Matrix d d ℂ))))) := by
                    simp only [Matrix.mul_assoc]
      _ = (ρ * (((U : Matrix d d ℂ)ᴴ * L * (U : Matrix d d ℂ))ᴴ *
            ((U : Matrix d d ℂ)ᴴ * L * (U : Matrix d d ℂ)))).trace := by
            simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have htr2 : (((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ) * L).trace =
      (ρ * ((U : Matrix d d ℂ)ᴴ * L * (U : Matrix d d ℂ))).trace := by
    calc
      (((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ) * L).trace
        = ((U : Matrix d d ℂ) * (ρ * ((U : Matrix d d ℂ)ᴴ * L))).trace := by
            simp only [Matrix.mul_assoc]
      _ = (ρ * ((U : Matrix d d ℂ)ᴴ * L) * (U : Matrix d d ℂ)).trace := by
            rw [Matrix.trace_mul_comm]
      _ = (ρ * ((U : Matrix d d ℂ)ᴴ * L * (U : Matrix d d ℂ))).trace := by
            simp only [Matrix.mul_assoc]
  simp only [collapseVariance_def, htr1, htr2]

/-- Entrywise Frobenius norm-square formula for `RCLike.re (Aᴴ * A).trace`. -/
theorem re_trace_conjTranspose_mul_self (A : Matrix d d ℂ) :
    RCLike.re (Aᴴ * A).trace = ∑ i : d, ∑ j : d, ‖A i j‖ ^ 2 := by
  have htr : (Aᴴ * A).trace = ∑ i : d, ∑ j : d, ((‖A j i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul']
    push_cast
    rfl
  rw [htr, Finset.sum_comm]
  simp [RCLike.re_to_complex, -Complex.ofReal_pow]

/-- Nonnegativity of `(Aᴴ * A).trace` for any matrix `A`. -/
theorem re_trace_conjTranspose_mul_self_nonneg (A : Matrix d d ℂ) :
    0 ≤ RCLike.re (Aᴴ * A).trace := by
  rw [re_trace_conjTranspose_mul_self]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Complex identity `(Aᴴ * A).trace = (RCLike.re (Aᴴ * A).trace : ℂ)`. -/
theorem trace_conjTranspose_mul_self_eq_ofReal (A : Matrix d d ℂ) :
    (Aᴴ * A).trace = (RCLike.re (Aᴴ * A).trace : ℂ) := by
  have hstar : star (Aᴴ * A).trace = (Aᴴ * A).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  apply Complex.ext
  · rfl
  · have him := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at him
    simpa using (by linarith : (Aᴴ * A).trace.im = 0)

end FidelityAndVariance

/-! ### 3. Lindblad master equation generators and semigroup propagators -/

section LindbladGenerators

variable {d : Type*} [Fintype d]

/-- Hamiltonian commutator superoperator `\rho \mapsto -i [H, \rho]`. -/
def hamiltonianMap (H : Matrix d d ℂ) : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ where
  toFun ρ := -Complex.I • (H * ρ - ρ * H)
  map_add' ρ σ := by
    simp only [Matrix.mul_add, Matrix.add_mul]
    rw [← smul_add, sub_add_sub_comm]
  map_smul' c ρ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, ← smul_sub]
    exact smul_comm (-Complex.I) c (H * ρ - ρ * H)

/-- Definitional expansion of `hamiltonianMap`. -/
theorem hamiltonianMap_def (H : Matrix d d ℂ) :
    hamiltonianMap H = {
      toFun := fun ρ ↦ -Complex.I • (H * ρ - ρ * H)
      map_add' := fun ρ σ ↦ by
        simp only [Matrix.mul_add, Matrix.add_mul]
        rw [← smul_add, sub_add_sub_comm]
      map_smul' := fun c ρ ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, ← smul_sub]
        exact smul_comm (-Complex.I) c (H * ρ - ρ * H) } := by rfl

/-- Evaluation of `hamiltonianMap`. -/
@[simp]
theorem hamiltonianMap_apply (H ρ : Matrix d d ℂ) :
    hamiltonianMap H ρ = -Complex.I • (H * ρ - ρ * H) := by rfl

@[simp]
theorem hamiltonianMap_zero : hamiltonianMap (0 : Matrix d d ℂ) = 0 := by
  ext1 ρ; simp

/-- `hamiltonianMap H` is traceless for any `H` and `ρ`. -/
theorem trace_hamiltonianMap (H ρ : Matrix d d ℂ) : (hamiltonianMap H ρ).trace = 0 := by
  simp only [hamiltonianMap_apply, Matrix.trace_smul, Matrix.trace_sub,
    Matrix.trace_mul_comm H ρ, sub_self, smul_zero]

/-- If `H` is Hermitian, `hamiltonianMap H` commutes with conjugate transposition. -/
theorem hamiltonianMap_conjTranspose {H : Matrix d d ℂ} (hH : H.IsHermitian) (ρ : Matrix d d ℂ) :
    (hamiltonianMap H ρ)ᴴ = hamiltonianMap H ρᴴ := by
  simp only [hamiltonianMap_apply, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, hH.eq, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
  rw [← neg_sub (H * ρᴴ) (ρᴴ * H), smul_neg, neg_smul]

/-- Lindblad dissipator term
`\mathcal{D}_L[\rho] = L \rho L^\dagger - \frac{1}{2} \{L^\dagger L, \rho\}`. -/
def dissipatorTerm (L ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  L * ρ * Lᴴ - (1 / 2 : ℂ) • (Lᴴ * L * ρ + ρ * (Lᴴ * L))

/-- Definitional expansion of `dissipatorTerm`. -/
theorem dissipatorTerm_def (L ρ : Matrix d d ℂ) :
    dissipatorTerm L ρ = L * ρ * Lᴴ - (1 / 2 : ℂ) • (Lᴴ * L * ρ + ρ * (Lᴴ * L)) := by rfl

@[simp]
theorem dissipatorTerm_zero_left (ρ : Matrix d d ℂ) : dissipatorTerm 0 ρ = 0 := by
  simp [dissipatorTerm_def]

@[simp]
theorem dissipatorTerm_zero_right (L : Matrix d d ℂ) : dissipatorTerm L 0 = 0 := by
  simp [dissipatorTerm_def]

/-- Scaling the collapse operator `L ↦ c • L` scales `dissipatorTerm` by `‖c‖ ^ 2`. -/
theorem dissipatorTerm_smul_left (c : ℂ) (L ρ : Matrix d d ℂ) :
    dissipatorTerm (c • L) ρ = (‖c‖ ^ 2 : ℂ) • dissipatorTerm L ρ := by
  simp only [dissipatorTerm_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul,
    smul_smul, Complex.star_def]
  have hmul : c * (starRingEnd ℂ) c = (‖c‖ ^ 2 : ℂ) := Complex.mul_conj' c
  have hmul' : (starRingEnd ℂ) c * c = (‖c‖ ^ 2 : ℂ) := Complex.conj_mul' c
  rw [hmul, hmul', ← smul_add, smul_comm (1 / 2 : ℂ) (‖c‖ ^ 2 : ℂ), ← smul_sub]

/-- `dissipatorTerm L ρ` is traceless for any `L` and `ρ`. -/
@[simp]
theorem trace_dissipatorTerm (L ρ : Matrix d d ℂ) : (dissipatorTerm L ρ).trace = 0 := by
  simp only [dissipatorTerm_def, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
    smul_eq_mul]
  have h1 : (L * ρ * Lᴴ).trace = (Lᴴ * L * ρ).trace := by
    rw [Matrix.trace_mul_comm (L * ρ) Lᴴ]
    simp only [Matrix.mul_assoc]
  have h2 : (ρ * (Lᴴ * L)).trace = (Lᴴ * L * ρ).trace := by
    rw [Matrix.trace_mul_comm]
  rw [h1, h2]
  ring

/-- `dissipatorTerm` commutes with conjugate transposition. -/
theorem dissipatorTerm_conjTranspose (L ρ : Matrix d d ℂ) :
    (dissipatorTerm L ρ)ᴴ = dissipatorTerm L ρᴴ := by
  simp only [dissipatorTerm_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hs : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    rw [Complex.star_def, map_div₀, map_one, map_ofNat]
  rw [hs, add_comm (ρᴴ * (Lᴴ * L)) (Lᴴ * L * ρᴴ)]
  simp only [Matrix.mul_assoc]

/-- Linear map packaging of the Lindblad dissipator `\mathcal{D}_L`. -/
def dissipatorOp (L : Matrix d d ℂ) : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ where
  toFun := dissipatorTerm L
  map_add' ρ σ := by
    simp only [dissipatorTerm_def, Matrix.mul_add, Matrix.add_mul, smul_add]
    abel
  map_smul' c ρ := by
    simp only [dissipatorTerm_def, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
      smul_comm (1 / 2 : ℂ) c, ← smul_sub, RingHom.id_apply]

/-- Definitional expansion of `dissipatorOp`. -/
theorem dissipatorOp_def (L : Matrix d d ℂ) :
    dissipatorOp L = {
      toFun := dissipatorTerm L
      map_add' := fun ρ σ ↦ by
        simp only [dissipatorTerm_def, Matrix.mul_add, Matrix.add_mul, smul_add]; abel
      map_smul' := fun c ρ ↦ by
        simp only [dissipatorTerm_def, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
          smul_comm (1 / 2 : ℂ) c, ← smul_sub, RingHom.id_apply] } := by rfl

/-- Evaluation of `dissipatorOp`. -/
@[simp]
theorem dissipatorOp_apply (L ρ : Matrix d d ℂ) : dissipatorOp L ρ = dissipatorTerm L ρ := by rfl

@[simp]
theorem dissipatorOp_zero : dissipatorOp (0 : Matrix d d ℂ) = 0 := by
  ext1 ρ; simp

/-- Single-channel Lindblad generator
`\mathcal{L}(\rho) = -i[H, \rho] + \gamma \mathcal{D}_L[\rho]`. -/
def lindbladGenerator (H : Matrix d d ℂ) (γ : ℝ) (L : Matrix d d ℂ) :
    Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ :=
  hamiltonianMap H + (γ : ℂ) • dissipatorOp L

/-- Definitional expansion of `lindbladGenerator`. -/
theorem lindbladGenerator_def (H : Matrix d d ℂ) (γ : ℝ) (L : Matrix d d ℂ) :
    lindbladGenerator H γ L = hamiltonianMap H + (γ : ℂ) • dissipatorOp L := by rfl

/-- Evaluation of `lindbladGenerator`. -/
@[simp]
theorem lindbladGenerator_apply (H : Matrix d d ℂ) (γ : ℝ) (L ρ : Matrix d d ℂ) :
    lindbladGenerator H γ L ρ = hamiltonianMap H ρ + (γ : ℂ) • dissipatorTerm L ρ := by rfl

theorem lindbladGenerator_zero_noise (H L : Matrix d d ℂ) :
    lindbladGenerator H 0 L = hamiltonianMap H := by
  ext1 ρ; simp

theorem trace_lindbladGenerator (H : Matrix d d ℂ) (γ : ℝ) (L ρ : Matrix d d ℂ) :
    (lindbladGenerator H γ L ρ).trace = 0 := by
  simp [Matrix.trace_mul_comm H ρ]

theorem lindbladGenerator_conjTranspose {H : Matrix d d ℂ} (hH : H.IsHermitian) (γ : ℝ)
    (L ρ : Matrix d d ℂ) :
    (lindbladGenerator H γ L ρ)ᴴ = lindbladGenerator H γ L ρᴴ := by
  simp only [lindbladGenerator_apply, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    hamiltonianMap_conjTranspose hH, dissipatorTerm_conjTranspose, Complex.star_def,
    Complex.conj_ofReal]

/-- Multi-channel Lindblad generator
`\mathcal{L}(\rho) = -i[H, \rho] + \sum_{k} \gamma_k \mathcal{D}_{L_k}[\rho]`. -/
def multiLindbladGenerator {ι : Type*} [Fintype ι] (H : Matrix d d ℂ) (γ : ι → ℝ)
    (L : ι → Matrix d d ℂ) : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ :=
  hamiltonianMap H + ∑ k : ι, (γ k : ℂ) • dissipatorOp (L k)

/-- Definitional expansion of `multiLindbladGenerator`. -/
theorem multiLindbladGenerator_def {ι : Type*} [Fintype ι] (H : Matrix d d ℂ) (γ : ι → ℝ)
    (L : ι → Matrix d d ℂ) :
    multiLindbladGenerator H γ L =
      hamiltonianMap H + ∑ k : ι, (γ k : ℂ) • dissipatorOp (L k) := by rfl

/-- Evaluation of `multiLindbladGenerator`. -/
@[simp]
theorem multiLindbladGenerator_apply {ι : Type*} [Fintype ι] (H : Matrix d d ℂ) (γ : ι → ℝ)
    (L : ι → Matrix d d ℂ) (ρ : Matrix d d ℂ) :
    multiLindbladGenerator H γ L ρ =
      hamiltonianMap H ρ + ∑ k : ι, (γ k : ℂ) • dissipatorTerm (L k) ρ := by
  simp [multiLindbladGenerator_def]

theorem trace_multiLindbladGenerator {ι : Type*} [Fintype ι] (H : Matrix d d ℂ) (γ : ι → ℝ)
    (L : ι → Matrix d d ℂ) (ρ : Matrix d d ℂ) :
    (multiLindbladGenerator H γ L ρ).trace = 0 := by
  simp [Matrix.trace_mul_comm H ρ]

theorem multiLindbladGenerator_conjTranspose {ι : Type*} [Fintype ι] {H : Matrix d d ℂ}
    (hH : H.IsHermitian) (γ : ι → ℝ) (L : ι → Matrix d d ℂ) (ρ : Matrix d d ℂ) :
    (multiLindbladGenerator H γ L ρ)ᴴ = multiLindbladGenerator H γ L ρᴴ := by
  simp only [multiLindbladGenerator_apply, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, hamiltonianMap_conjTranspose hH, dissipatorTerm_conjTranspose,
    Complex.star_def, Complex.conj_ofReal]

theorem multiLindbladGenerator_unique {ι : Type*} [Fintype ι] [Unique ι] (H : Matrix d d ℂ)
    (γ : ι → ℝ) (L : ι → Matrix d d ℂ) :
    multiLindbladGenerator H γ L = lindbladGenerator H (γ default) (L default) := by
  ext1 ρ; simp

/-- First-order Lindblad perturbation matrix
`M = \frac{1}{2} \{L^\dagger L, \rho^*\} - L \rho^* L^\dagger = -\mathcal{D}_L[\rho^*]`. -/
def krausPerturbationM (L ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  (1 / 2 : ℂ) • (Lᴴ * L * ρ + ρ * (Lᴴ * L)) - L * ρ * Lᴴ

/-- Definitional expansion of `krausPerturbationM`. -/
theorem krausPerturbationM_def (L ρ : Matrix d d ℂ) :
    krausPerturbationM L ρ = (1 / 2 : ℂ) • (Lᴴ * L * ρ + ρ * (Lᴴ * L)) - L * ρ * Lᴴ := by rfl

theorem krausPerturbationM_eq_neg_dissipatorTerm (L ρ : Matrix d d ℂ) :
    krausPerturbationM L ρ = -dissipatorTerm L ρ := by
  rw [krausPerturbationM_def, dissipatorTerm_def, neg_sub]

end LindbladGenerators

/-! ### 4. Semigroup exponentials and unitary propagators -/

section SemigroupPropagators

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Exponential `exp(\Phi)` of a `ℂ`-linear superoperator `Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ`,
packaged back as a `ℂ`-linear map. -/
def expLinearMap (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ :=
  (NormedSpace.exp (Φ.toContinuousLinearMap)).toLinearMap

/-- Definitional expansion of `expLinearMap`. -/
theorem expLinearMap_def (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    expLinearMap Φ = (NormedSpace.exp (Φ.toContinuousLinearMap)).toLinearMap := by rfl

@[simp]
theorem expLinearMap_zero :
    expLinearMap (0 : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) = LinearMap.id := by
  rw [expLinearMap_def, map_zero, NormedSpace.exp_zero]
  rfl

/-- Multiplicative composition law for commuting superoperator exponentials. -/
theorem expLinearMap_add_commute {Φ Ψ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ}
    (hcomm : Φ.comp Ψ = Ψ.comp Φ) :
    expLinearMap (Φ + Ψ) = (expLinearMap Φ).comp (expLinearMap Ψ) := by
  have hc : Commute Φ.toContinuousLinearMap Ψ.toContinuousLinearMap := by
    ext1 ρ
    exact LinearMap.congr_fun hcomm ρ
  let +nondep : NormedAlgebra ℚ (Matrix d d ℂ →L[ℂ] Matrix d d ℂ) := .restrictScalars ℚ ℂ _
  simp only [expLinearMap_def, map_add, NormedSpace.exp_add_of_commute hc]
  rfl

/-- Semigroup property `exp((s + t) • Φ) = exp(s • Φ) ∘ exp(t • Φ)`. -/
theorem expLinearMap_smul_add (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (s t : ℝ) :
    expLinearMap ((s + t) • Φ) =
      (expLinearMap (s • Φ)).comp (expLinearMap (t • Φ)) := by
  rw [add_smul]
  refine expLinearMap_add_commute ?_
  ext1 ρ
  simp only [LinearMap.comp_apply, LinearMap.smul_apply]
  rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, smul_comm s t]

private lemma isBoundedBilinearMap_clmApply (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] :
    IsBoundedBilinearMap ℝ (fun p : (E →L[ℂ] E) × E ↦ p.1 p.2) :=
  { add_left := fun _ _ _ ↦ rfl
    smul_left := fun _ _ _ ↦ rfl
    add_right := fun L _ _ ↦ L.map_add _ _
    smul_right := fun c L x ↦ L.map_smul_of_tower c x
    bound := ⟨1, one_pos, fun L x ↦ by simpa using L.le_opNorm x⟩ }

private lemma hasDerivAt_eval_clm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {f : ℝ → (E →L[ℂ] E)} {f' : E →L[ℂ] E} {v : ℝ → E} {v' : E} {t : ℝ}
    (hf : HasDerivAt f f' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s : ℝ ↦ (f s) (v s)) (f' (v t) + (f t) v') t := by
  have hbd := (((isBoundedBilinearMap_clmApply E).hasFDerivAt (f t, v t)).comp t
    (hf.hasFDerivAt.prodMk hv.hasFDerivAt)).hasDerivAt
  refine hbd.congr_deriv ?_
  simp [IsBoundedBilinearMap.deriv, add_comm]

/-- Real-time derivative of `t ↦ expLinearMap (t • Φ) ρ`. -/
theorem hasDerivAt_expLinearMap (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (ρ : Matrix d d ℂ)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ expLinearMap (s • Φ) ρ) (Φ (expLinearMap (t • Φ) ρ)) t := by
  have hclm : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • Φ.toContinuousLinearMap))
      (Φ.toContinuousLinearMap * NormedSpace.exp (t • Φ.toContinuousLinearMap)) t :=
    hasDerivAt_exp_smul_const' Φ.toContinuousLinearMap t
  have hsm : ∀ s : ℝ, (s • Φ).toContinuousLinearMap = s • Φ.toContinuousLinearMap :=
    fun s ↦ by ext1 x; simp
  have heval := hasDerivAt_eval_clm hclm (hasDerivAt_const t ρ)
  refine heval.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · simp [expLinearMap_def, hsm]
  · simp [expLinearMap_def, hsm]

/-- Real-time derivative of `t ↦ expLinearMap (t • Φ) ρ` in the commuted form
`expLinearMap (t • Φ) (Φ ρ)`. -/
theorem hasDerivAt_expLinearMap' (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (ρ : Matrix d d ℂ)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ expLinearMap (s • Φ) ρ) (expLinearMap (t • Φ) (Φ ρ)) t := by
  have hclm : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • Φ.toContinuousLinearMap))
      (NormedSpace.exp (t • Φ.toContinuousLinearMap) * Φ.toContinuousLinearMap) t :=
    hasDerivAt_exp_smul_const Φ.toContinuousLinearMap t
  have hsm : ∀ s : ℝ, (s • Φ).toContinuousLinearMap = s • Φ.toContinuousLinearMap :=
    fun s ↦ by ext1 x; simp
  have heval := hasDerivAt_eval_clm hclm (hasDerivAt_const t ρ)
  refine heval.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · simp [expLinearMap_def, hsm]
  · simp [expLinearMap_def, hsm]

private def traceCLM (m : Type*) [Fintype m] [DecidableEq m] : Matrix m m ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := Matrix.trace
      map_add' := fun _ _ ↦ Matrix.trace_add _ _
      map_smul' := fun _ _ ↦ Matrix.trace_smul _ _ }
    (Fintype.card m : ℝ) fun X ↦ by
      simpa [RingHom.id_apply] using Matrix.norm_trace_le_card_mul_l2_opNorm X

/-- If `Φ` is traceless (`∀ X, (Φ X).trace = 0`), then `expLinearMap Φ` is trace-preserving. -/
theorem isTracePreservingMap_expLinearMap {Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ}
    (htr : ∀ X, (Φ X).trace = 0) :
    Matrix.IsTracePreservingMap (expLinearMap Φ) := by
  rw [Matrix.isTracePreservingMap_iff]
  intro ρ
  have hg := fun t : ℝ ↦
    (((traceCLM d).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_expLinearMap Φ ρ t)).congr_deriv
      (show ((traceCLM d).restrictScalars ℝ) (Φ (expLinearMap (t • Φ) ρ)) = 0 by
        simp [traceCLM, htr])
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hg t).differentiableAt)
    (fun t ↦ (hg t).deriv) 1 0
  simpa [traceCLM] using hconst

/-- If `Φ` is star-preserving (`∀ X, Φ Xᴴ = (Φ X)ᴴ`), then `expLinearMap Φ` is
star-preserving. -/
theorem isStarPreservingMap_expLinearMap {Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ}
    (hstar : ∀ X, Φ Xᴴ = (Φ X)ᴴ) :
    Matrix.IsStarPreservingMap (expLinearMap Φ) := by
  rw [Matrix.isStarPreservingMap_iff]
  intro ρ
  let F : ℝ → Matrix d d ℂ := fun t ↦ expLinearMap (t • Φ) ρᴴ - (expLinearMap (t • Φ) ρ)ᴴ
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (Φ (F t)) t := fun t ↦ by
    have h1 := hasDerivAt_expLinearMap Φ ρᴴ t
    have h2 : HasDerivAt (fun s : ℝ ↦ (expLinearMap (s • Φ) ρ)ᴴ)
        ((Φ (expLinearMap (t • Φ) ρ))ᴴ) t :=
      ((starL' ℝ :
        Matrix d d ℂ ≃L[ℝ] Matrix d d ℂ).toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt
          t (hasDerivAt_expLinearMap Φ ρ t)
    have heq : Φ (expLinearMap (t • Φ) ρᴴ) - (Φ (expLinearMap (t • Φ) ρ))ᴴ = Φ (F t) := by
      rw [← hstar, ← map_sub]
    exact (h1.sub h2).congr_deriv heq
  let B : ℝ → (Matrix d d ℂ →L[ℂ] Matrix d d ℂ) :=
    fun s ↦ NormedSpace.exp ((-s) • Φ.toContinuousLinearMap)
  have hB_deriv : ∀ s : ℝ, HasDerivAt B (-B s * Φ.toContinuousLinearMap) s := fun s ↦ by
    have hneg : HasDerivAt (fun u : ℝ ↦ -u) (-1) s := (hasDerivAt_id s).neg
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • Φ.toContinuousLinearMap))
        (NormedSpace.exp ((-s) • Φ.toContinuousLinearMap) * Φ.toContinuousLinearMap) (-s) :=
      hasDerivAt_exp_smul_const Φ.toContinuousLinearMap (-s)
    refine (hexp.scomp s hneg).congr_deriv ?_
    simp [B]
  let g : ℝ → Matrix d d ℂ := fun s ↦ B s (F s)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hclm := hasDerivAt_eval_clm (hB_deriv s) (hF_deriv s)
    refine hclm.congr_deriv ?_
    change (-(B s * Φ.toContinuousLinearMap)) (F s) + B s (Φ (F s)) = 0
    simp [B]
  have hconst : g 1 = g 0 := is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
    (fun s ↦ (hg_deriv s).deriv) 1 0
  have hg0 : g 0 = 0 := by simp [g, B, F]
  rw [hg0] at hconst
  have hF1 : F 1 = 0 := by
    have hid : F 1 = expLinearMap Φ (g 1) := by
      have hleft : Φ.toContinuousLinearMap.expEquiv
          (Φ.toContinuousLinearMap.expEquiv.symm (F 1)) = F 1 :=
        Φ.toContinuousLinearMap.expEquiv.apply_symm_apply (F 1)
      have hB1 : B 1 = NormedSpace.exp (-Φ.toContinuousLinearMap) := by simp [B]
      change _ = (NormedSpace.exp Φ.toContinuousLinearMap) (B 1 (F 1))
      rw [hB1]
      simpa using hleft.symm
    rw [hid, hconst, map_zero]
  simpa [F] using sub_eq_zero.mp hF1

/-- First-order Duhamel derivative of `γ ↦ expLinearMap (Φ + γ • Ψ) ρ` at `γ = 0`. -/
theorem hasDerivAt_expLinearMap_perturbation (Φ Ψ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ)
    (ρ : Matrix d d ℂ) :
    HasDerivAt (fun γ : ℝ ↦ expLinearMap (Φ + γ • Ψ) ρ)
      (∫ s in (0 : ℝ)..1,
        expLinearMap ((1 - s) • Φ) (Ψ (expLinearMap (s • Φ) ρ))) 0 := by
  let A := Φ.toContinuousLinearMap
  let B := Ψ.toContinuousLinearMap
  have hline : HasDerivAt (fun γ : ℝ ↦ A + γ • B) B 0 := by
    have hsm : HasDerivAt (fun γ : ℝ ↦ γ • B) ((1 : ℝ) • B) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const B
    simpa using hsm.const_add A
  have hexp := (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (A + (0 : ℝ) • B)).comp_hasDerivAt 0 hline
  rw [zero_smul, add_zero] at hexp
  have heval := hasDerivAt_eval_clm hexp (hasDerivAt_const 0 ρ)
  have hint_eq : (TauCeti.expFDeriv ℝ A B) ρ =
      ∫ s in (0 : ℝ)..1, expLinearMap ((1 - s) • Φ) (Ψ (expLinearMap (s • Φ) ρ)) := by
    rw [TauCeti.expFDeriv_apply_eq_integral]
    have hint : IntervalIntegrable
        (fun s : ℝ ↦ NormedSpace.exp ((1 - s) • A) * B * NormedSpace.exp (s • A)) volume 0 1 :=
      TauCeti.intervalIntegrable_exp_smul_mul_mul_exp_smul A B A
    have happ := (ContinuousLinearMap.apply ℂ (Matrix d d ℂ) ρ).intervalIntegral_comp_comm hint
    change (ContinuousLinearMap.apply ℂ (Matrix d d ℂ) ρ)
        (∫ s in (0 : ℝ)..1, NormedSpace.exp ((1 - s) • A) * B * NormedSpace.exp (s • A)) = _
    rw [← happ]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have h1 : ((1 - s) • Φ).toContinuousLinearMap = (1 - s) • A := by
      ext1 x; simp [A]
    have h2 : (s • Φ).toContinuousLinearMap = s • A := by
      ext1 x; simp [A]
    simp only [expLinearMap_def, h1, h2]
    rfl
  refine heval.congr_of_eventuallyEq (Filter.Eventually.of_forall fun γ ↦ ?_) |>.congr_deriv ?_
  · have hlin : (Φ + γ • Ψ).toContinuousLinearMap = A + γ • B := by
      ext1 x; simp [A, B]
    simp only [expLinearMap_def, hlin]
    rfl
  · rw [hint_eq]
    simp

/-- Unitary time-evolution operator `U(t) = \exp(-i t H)` generated by a Hamiltonian `H`. -/
def unitaryEvol (H : Matrix d d ℂ) (t : ℝ) : Matrix d d ℂ :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)

/-- Definitional expansion of `unitaryEvol`. -/
theorem unitaryEvol_def (H : Matrix d d ℂ) (t : ℝ) :
    unitaryEvol H t = NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) := by rfl

@[simp]
theorem unitaryEvol_zero (H : Matrix d d ℂ) : unitaryEvol H 0 = 1 := by
  simp [unitaryEvol_def]

/-- Addition law `unitaryEvol H (s + t) = unitaryEvol H s * unitaryEvol H t`. -/
theorem unitaryEvol_add (H : Matrix d d ℂ) (s t : ℝ) :
    unitaryEvol H (s + t) = unitaryEvol H s * unitaryEvol H t := by
  let +nondep : NormedAlgebra ℚ (Matrix d d ℂ) := .restrictScalars ℚ ℂ _
  simp only [unitaryEvol_def, Complex.ofReal_add, mul_add, add_smul]
  exact NormedSpace.exp_add_of_commute (Commute.smul_left (Commute.smul_right (Commute.refl H) _) _)

/-- For a Hermitian Hamiltonian `H`, `(unitaryEvol H t)ᴴ = unitaryEvol H (-t)`. -/
theorem unitaryEvol_conjTranspose_of_isHermitian {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (t : ℝ) :
    (unitaryEvol H t)ᴴ = unitaryEvol H (-t) := by
  rw [unitaryEvol_def, unitaryEvol_def, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul,
    hH.eq]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, map_neg, Complex.conj_I, neg_neg,
    Complex.ofReal_neg, mul_neg]
  rw [← neg_mul, neg_neg]

/-- For a Hermitian Hamiltonian `H`, `unitaryEvol H t` belongs to `Matrix.unitaryGroup d ℂ`. -/
theorem unitaryEvol_mem_unitaryGroup {H : Matrix d d ℂ} (hH : H.IsHermitian) (t : ℝ) :
    unitaryEvol H t ∈ Matrix.unitaryGroup d ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    unitaryEvol_conjTranspose_of_isHermitian hH t, ← unitaryEvol_add, add_neg_cancel,
    unitaryEvol_zero]

/-- Packaged `Matrix.unitaryGroup d ℂ` element for `unitaryEvol H t` when `H` is Hermitian. -/
def unitaryEvolUnitary {H : Matrix d d ℂ} (hH : H.IsHermitian) (t : ℝ) :
    Matrix.unitaryGroup d ℂ :=
  ⟨unitaryEvol H t, unitaryEvol_mem_unitaryGroup hH t⟩

@[simp]
theorem coe_unitaryEvolUnitary {H : Matrix d d ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (unitaryEvolUnitary hH t : Matrix d d ℂ) = unitaryEvol H t := by rfl

/-- Real-time derivative of `unitaryEvol H t`. -/
theorem hasDerivAt_unitaryEvol (H : Matrix d d ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ unitaryEvol H s) ((-Complex.I • H) * unitaryEvol H t) t := by
  have heq : (fun s : ℝ ↦ unitaryEvol H s) =
      fun s : ℝ ↦ NormedSpace.exp (s • (-Complex.I • H)) := by
    funext s
    rw [unitaryEvol_def, mul_comm (-Complex.I) (s : ℂ), ← Complex.real_smul, smul_assoc]
  have ht : NormedSpace.exp (t • (-Complex.I • H)) = unitaryEvol H t := (congrFun heq t).symm
  have hd := hasDerivAt_exp_smul_const' (-Complex.I • H) t
  rw [← heq, ht] at hd
  exact hd

/-- Unitary conjugation propagator equals the Hamiltonian commutator semigroup:
`expLinearMap (t • hamiltonianMap H) = Matrix.unitaryChannel (unitaryEvol H t)`. -/
theorem expLinearMap_hamiltonianMap_eq_unitaryChannel {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (t : ℝ) :
    expLinearMap (t • hamiltonianMap H) = Matrix.unitaryChannel (unitaryEvol H t) := by
  ext1 ρ
  let F : ℝ → Matrix d d ℂ := fun s ↦ Matrix.unitaryChannel (unitaryEvol H s) ρ
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (hamiltonianMap H (F s)) s := fun s ↦ by
    have hL := hasDerivAt_unitaryEvol H s
    have hR : HasDerivAt (fun u : ℝ ↦ (unitaryEvol H u)ᴴ)
        (((-Complex.I • H) * unitaryEvol H s)ᴴ) s :=
      ((starL' ℝ :
        Matrix d d ℂ ≃L[ℝ] Matrix d d ℂ).toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt
          s hL
    have hLR := (hL.mul_const ρ).mul hR
    refine hLR.congr_deriv ?_
    have hR_simp : ((-Complex.I • H) * unitaryEvol H s)ᴴ =
        (unitaryEvol H s)ᴴ * (Complex.I • H) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hH.eq, star_neg,
        Complex.star_def, Complex.conj_I, neg_neg]
    rw [hR_simp]
    simp only [F, Matrix.unitaryChannel_apply, hamiltonianMap_apply, Matrix.mul_smul, smul_sub,
      Matrix.mul_assoc, neg_smul, sub_neg_eq_add]
    rw [neg_mul, Matrix.smul_mul]
  let B : ℝ → (Matrix d d ℂ →L[ℂ] Matrix d d ℂ) :=
    fun s ↦ NormedSpace.exp ((-s) • (hamiltonianMap H).toContinuousLinearMap)
  have hB_deriv : ∀ s : ℝ, HasDerivAt B (-B s * (hamiltonianMap H).toContinuousLinearMap) s :=
    fun s ↦ by
      have hneg : HasDerivAt (fun u : ℝ ↦ -u) (-1) s := (hasDerivAt_id s).neg
      have hexp := hasDerivAt_exp_smul_const (hamiltonianMap H).toContinuousLinearMap (-s)
      refine (hexp.scomp s hneg).congr_deriv ?_
      simp [B]
  let g : ℝ → Matrix d d ℂ := fun s ↦ B s (F s)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hclm := hasDerivAt_eval_clm (hB_deriv s) (hF_deriv s)
    refine hclm.congr_deriv ?_
    change (-(B s * (hamiltonianMap H).toContinuousLinearMap)) (F s) +
      B s (hamiltonianMap H (F s)) = 0
    simp [B]
  have hconst : g t = g 0 := is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
    (fun s ↦ (hg_deriv s).deriv) t 0
  have hg0 : g 0 = ρ := by simp [g, B, F]
  rw [hg0] at hconst
  let Φt := (t • (hamiltonianMap H).toContinuousLinearMap)
  have hBt : B t = NormedSpace.exp (-Φt) := by
    simp [B, Φt]
  have hleft : (NormedSpace.exp Φt) (g t) = F t := by
    have hid := Φt.expEquiv.apply_symm_apply (F t)
    change (NormedSpace.exp Φt) (B t (F t)) = F t
    rw [hBt]
    simpa using hid
  have happ : (NormedSpace.exp Φt) (g t) = (NormedSpace.exp Φt) ρ :=
    congrArg (fun M ↦ (NormedSpace.exp Φt) M) hconst
  have hclm_eq : (t • hamiltonianMap H).toContinuousLinearMap = Φt := by
    ext1 x; simp [Φt]
  have hrhs : (NormedSpace.exp Φt) ρ = expLinearMap (t • hamiltonianMap H) ρ := by
    rw [expLinearMap_def, hclm_eq]
    rfl
  change expLinearMap (t • hamiltonianMap H) ρ = F t
  rw [← hleft, ← hrhs]
  exact happ.symm

/-- Single-channel Lindblad semigroup propagator
`\exp(t (\mathcal{H}_H + \gamma \mathcal{D}_L))`. -/
def expLindbladPropagator (H : Matrix d d ℂ) (γ : ℝ) (L : Matrix d d ℂ) (t : ℝ) :
    Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ :=
  expLinearMap (t • lindbladGenerator H γ L)

/-- Definitional expansion of `expLindbladPropagator`. -/
theorem expLindbladPropagator_def (H : Matrix d d ℂ) (γ : ℝ) (L : Matrix d d ℂ) (t : ℝ) :
    expLindbladPropagator H γ L t = expLinearMap (t • lindbladGenerator H γ L) := by rfl

@[simp]
theorem expLindbladPropagator_zero (H : Matrix d d ℂ) (γ : ℝ) (L : Matrix d d ℂ) :
    expLindbladPropagator H γ L 0 = LinearMap.id := by
  simp [expLindbladPropagator_def]

theorem expLindbladPropagator_zero_noise {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (L : Matrix d d ℂ) (t : ℝ) :
    expLindbladPropagator H 0 L t = Matrix.unitaryChannel (unitaryEvol H t) := by
  rw [expLindbladPropagator_def, lindbladGenerator_zero_noise,
    expLinearMap_hamiltonianMap_eq_unitaryChannel hH t]

/-- `expLindbladPropagator` is trace-preserving for all `H`, `γ`, `L`, `t`. -/
theorem isTracePreservingMap_expLindbladPropagator (H : Matrix d d ℂ) (γ : ℝ) (L : Matrix d d ℂ)
    (t : ℝ) :
    Matrix.IsTracePreservingMap (expLindbladPropagator H γ L t) := by
  rw [expLindbladPropagator_def]
  refine isTracePreservingMap_expLinearMap fun X ↦ ?_
  simp [LinearMap.smul_apply, Matrix.trace_smul, Matrix.trace_mul_comm H X]

/-- `expLindbladPropagator` is star-preserving whenever `H` is Hermitian. -/
theorem isStarPreservingMap_expLindbladPropagator {H : Matrix d d ℂ} (hH : H.IsHermitian) (γ : ℝ)
    (L : Matrix d d ℂ) (t : ℝ) :
    Matrix.IsStarPreservingMap (expLindbladPropagator H γ L t) := by
  rw [expLindbladPropagator_def]
  refine isStarPreservingMap_expLinearMap fun X ↦ ?_
  simp only [LinearMap.smul_apply, Matrix.conjTranspose_smul, star_trivial,
    lindbladGenerator_conjTranspose hH]

/-- Multi-channel Lindblad semigroup propagator. -/
def expMultiLindbladPropagator {ι : Type*} [Fintype ι] (H : Matrix d d ℂ) (γ : ι → ℝ)
    (L : ι → Matrix d d ℂ) (t : ℝ) : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ :=
  expLinearMap (t • multiLindbladGenerator H γ L)

/-- Definitional expansion of `expMultiLindbladPropagator`. -/
theorem expMultiLindbladPropagator_def {ι : Type*} [Fintype ι] (H : Matrix d d ℂ) (γ : ι → ℝ)
    (L : ι → Matrix d d ℂ) (t : ℝ) :
    expMultiLindbladPropagator H γ L t = expLinearMap (t • multiLindbladGenerator H γ L) := by rfl

@[simp]
theorem expMultiLindbladPropagator_zero {ι : Type*} [Fintype ι] (H : Matrix d d ℂ) (γ : ι → ℝ)
    (L : ι → Matrix d d ℂ) :
    expMultiLindbladPropagator H γ L 0 = LinearMap.id := by
  simp [expMultiLindbladPropagator_def]

theorem isTracePreservingMap_expMultiLindbladPropagator {ι : Type*} [Fintype ι] (H : Matrix d d ℂ)
    (γ : ι → ℝ) (L : ι → Matrix d d ℂ) (t : ℝ) :
    Matrix.IsTracePreservingMap (expMultiLindbladPropagator H γ L t) := by
  rw [expMultiLindbladPropagator_def]
  refine isTracePreservingMap_expLinearMap fun X ↦ ?_
  simp [LinearMap.smul_apply, Matrix.trace_smul, Matrix.trace_mul_comm H X]

theorem isStarPreservingMap_expMultiLindbladPropagator {ι : Type*} [Fintype ι] {H : Matrix d d ℂ}
    (hH : H.IsHermitian) (γ : ι → ℝ) (L : ι → Matrix d d ℂ) (t : ℝ) :
    Matrix.IsStarPreservingMap (expMultiLindbladPropagator H γ L t) := by
  rw [expMultiLindbladPropagator_def]
  refine isStarPreservingMap_expLinearMap fun X ↦ ?_
  simp only [LinearMap.smul_apply, Matrix.conjTranspose_smul, star_trivial,
    multiLindbladGenerator_conjTranspose hH]

end SemigroupPropagators

/-! ### 5. First-order Kraus operators -/

section FirstOrderKraus

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- First-order Kraus pair `(E₀, E₁)` approximating the single-channel Lindblad evolution to first
order in `γ * t`: `E₀ = 1 - (γ t / 2) Lᴴ L` and `E₁ = \sqrt{γ t} L`. -/
def singleKrausOps (γ t : ℝ) (L : Matrix d d ℂ) : Fin 2 → Matrix d d ℂ :=
  fun k ↦ if k = 0 then (1 : Matrix d d ℂ) - ((γ * t / 2 : ℝ) : ℂ) • (Lᴴ * L)
    else (Real.sqrt (γ * t) : ℂ) • L

/-- Definitional expansion of `singleKrausOps`. -/
theorem singleKrausOps_def (γ t : ℝ) (L : Matrix d d ℂ) :
    singleKrausOps γ t L = fun k ↦
      if k = 0 then (1 : Matrix d d ℂ) - ((γ * t / 2 : ℝ) : ℂ) • (Lᴴ * L)
      else (Real.sqrt (γ * t) : ℂ) • L := by rfl

@[simp]
theorem singleKrausOps_zero (γ t : ℝ) (L : Matrix d d ℂ) :
    singleKrausOps γ t L 0 = (1 : Matrix d d ℂ) - ((γ * t / 2 : ℝ) : ℂ) • (Lᴴ * L) := by rfl

@[simp]
theorem singleKrausOps_one (γ t : ℝ) (L : Matrix d d ℂ) :
    singleKrausOps γ t L 1 = (Real.sqrt (γ * t) : ℂ) • L := by rfl

/-- First-order Kraus family `E : Option ι → Matrix d d ℂ` for multiple noise channels
`(γ k, L k)`: `E none = 1 - (t / 2) ∑_k γ_k L_kᴴ L_k` and `E (some k) = \sqrt{γ_k t} L_k`. -/
def multiKrausOps {ι : Type*} [Fintype ι] (γ : ι → ℝ) (t : ℝ)
    (L : ι → Matrix d d ℂ) : Option ι → Matrix d d ℂ
  | none => (1 : Matrix d d ℂ) - ((t / 2 : ℝ) : ℂ) • ∑ k : ι, (γ k : ℂ) • ((L k)ᴴ * L k)
  | some k => (Real.sqrt (γ k * t) : ℂ) • L k

/-- Definitional expansion of `multiKrausOps`. -/
theorem multiKrausOps_def {ι : Type*} [Fintype ι] (γ : ι → ℝ) (t : ℝ)
    (L : ι → Matrix d d ℂ) :
    multiKrausOps γ t L = fun x ↦ match x with
      | none => (1 : Matrix d d ℂ) - ((t / 2 : ℝ) : ℂ) • ∑ k : ι, (γ k : ℂ) • ((L k)ᴴ * L k)
      | some k => (Real.sqrt (γ k * t) : ℂ) • L k := by
  funext x
  cases x <;> rfl

@[simp]
theorem multiKrausOps_none {ι : Type*} [Fintype ι] (γ : ι → ℝ) (t : ℝ)
    (L : ι → Matrix d d ℂ) :
    multiKrausOps γ t L none =
      (1 : Matrix d d ℂ) - ((t / 2 : ℝ) : ℂ) • ∑ k : ι, (γ k : ℂ) • ((L k)ᴴ * L k) := by rfl

@[simp]
theorem multiKrausOps_some {ι : Type*} [Fintype ι] (γ : ι → ℝ) (t : ℝ)
    (L : ι → Matrix d d ℂ) (k : ι) :
    multiKrausOps γ t L (some k) = (Real.sqrt (γ k * t) : ℂ) • L k := by rfl

end FirstOrderKraus

/-! ### 6. Spin-j operators and multi-subsystem collapse lifts -/

section SpinAndMultipartite

/-- Spin-`j` diagonal dephasing matrix `J_z` (`j = (d - 1)/2`) on `Fin d`, with diagonal entries
`(d - 1 - 2k) / 2` for `k = 0, ..., d - 1`. -/
def spinJz (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun k : Fin d ↦ (((d : ℂ) - 1 - 2 * (k : ℂ)) / 2)

/-- Definitional expansion of `spinJz`. -/
theorem spinJz_def (d : ℕ) :
    spinJz d = Matrix.diagonal fun k : Fin d ↦ (((d : ℂ) - 1 - 2 * (k : ℂ)) / 2) := by rfl

@[simp]
theorem spinJz_apply (d : ℕ) (i j : Fin d) :
    spinJz d i j = if i = j then (((d : ℂ) - 1 - 2 * (i : ℂ)) / 2) else 0 := by
  simp [spinJz_def, Matrix.diagonal_apply]

/-- `spinJz d` is Hermitian. -/
theorem isHermitian_spinJz (d : ℕ) : (spinJz d).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, spinJz_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · have hji : j ≠ i := fun h ↦ hij h.symm
    simp [hij, hji]

/-- `spinJz 2` equals `(1 / 2) • Pauli Z`. -/
theorem spinJz_two_eq_pauliZ :
    spinJz 2 = (1 / 2 : ℂ) • QuantumInformation.pauliZMat.map Complex.ofReal := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [QuantumInformation.pauliZMat_apply_zero_zero, QuantumInformation.pauliZMat_apply_zero_one,
      QuantumInformation.pauliZMat_apply_one_zero, QuantumInformation.pauliZMat_apply_one_one] <;>
    norm_num

/-- Spin-`j` raising ladder operator `J_+` on `Fin d`, mapping
`|k+1⟩ ↦ \sqrt{(k+1)(d-1-k)} |k⟩`. -/
def spinJPlus (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j : Fin d ↦
    if (i : ℕ) + 1 = (j : ℕ) then
      ((Real.sqrt (((i : ℝ) + 1) * ((d : ℝ) - 1 - (i : ℝ))) : ℝ) : ℂ)
    else 0

/-- Definitional expansion of `spinJPlus`. -/
theorem spinJPlus_def (d : ℕ) :
    spinJPlus d = Matrix.of fun i j : Fin d ↦
      if (i : ℕ) + 1 = (j : ℕ) then
        ((Real.sqrt (((i : ℝ) + 1) * ((d : ℝ) - 1 - (i : ℝ))) : ℝ) : ℂ)
      else 0 := by rfl

@[simp]
theorem spinJPlus_apply (d : ℕ) (i j : Fin d) :
    spinJPlus d i j =
      if (i : ℕ) + 1 = (j : ℕ) then
        ((Real.sqrt (((i : ℝ) + 1) * ((d : ℝ) - 1 - (i : ℝ))) : ℝ) : ℂ)
      else 0 := by rfl

/-- Spin-`j` `x`-component `J_x = \frac{1}{2}(J_+ + J_-)`. -/
def spinJx (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  (1 / 2 : ℂ) • (spinJPlus d + (spinJPlus d)ᴴ)

/-- Definitional expansion of `spinJx`. -/
theorem spinJx_def (d : ℕ) :
    spinJx d = (1 / 2 : ℂ) • (spinJPlus d + (spinJPlus d)ᴴ) := by rfl

/-- Spin-`j` `y`-component `J_y = \frac{1}{2i}(J_+ - J_-)`. -/
def spinJy (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  (-(Complex.I / 2)) • (spinJPlus d - (spinJPlus d)ᴴ)

/-- Definitional expansion of `spinJy`. -/
theorem spinJy_def (d : ℕ) :
    spinJy d = (-(Complex.I / 2)) • (spinJPlus d - (spinJPlus d)ᴴ) := by rfl

theorem isHermitian_spinJx (d : ℕ) : (spinJx d).IsHermitian := by
  rw [Matrix.IsHermitian, spinJx_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose]
  have hs : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    rw [Complex.star_def, map_div₀, map_one, map_ofNat]
  rw [hs, add_comm]

theorem isHermitian_spinJy (d : ℕ) : (spinJy d).IsHermitian := by
  rw [Matrix.IsHermitian, spinJy_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose]
  have hs : star (-(Complex.I / 2)) = Complex.I / 2 := by
    rw [star_neg, Complex.star_def, map_div₀, Complex.conj_I, map_ofNat, neg_div, neg_neg]
  rw [hs, ← neg_sub (spinJPlus d) (spinJPlus d)ᴴ, smul_neg, ← neg_smul]

/-- `J_+ = J_x + i J_y`. -/
theorem spinJx_add_I_smul_spinJy (d : ℕ) :
    spinJx d + Complex.I • spinJy d = spinJPlus d := by
  rw [spinJx_def, spinJy_def, smul_smul]
  have hmul : Complex.I * -(Complex.I / 2) = (1 / 2 : ℂ) := by
    rw [mul_neg, mul_div_assoc', Complex.I_mul_I]
    norm_num
  rw [hmul, ← smul_add]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- `spinJx 2` equals `(1 / 2) • Pauli X`. -/
theorem spinJx_two_eq_pauliX :
    spinJx 2 = (1 / 2 : ℂ) • QuantumInformation.pauliXMat.map Complex.ofReal := by
  ext i j
  rw [spinJx_def]
  fin_cases i <;> fin_cases j <;>
    simp [QuantumInformation.pauliXMat_apply_zero_zero, QuantumInformation.pauliXMat_apply_zero_one,
      QuantumInformation.pauliXMat_apply_one_zero, QuantumInformation.pauliXMat_apply_one_one] <;>
    norm_num

/-- `spinJy 2` equals `(1 / 2) • Pauli Y`. -/
theorem spinJy_two_eq_pauliY :
    spinJy 2 = (1 / 2 : ℂ) • QuantumInformation.pauliYMat := by
  ext i j
  rw [spinJy_def]
  fin_cases i <;> fin_cases j <;>
    simp [QuantumInformation.pauliYMat_apply_zero_zero, QuantumInformation.pauliYMat_apply_zero_one,
      QuantumInformation.pauliYMat_apply_one_zero, QuantumInformation.pauliYMat_apply_one_one] <;>
    norm_num <;>
    ring

/-- Local dephasing collapse operator on qubit `k` of an `n`-qubit register,
`L_k = I_2^{\otimes(k-1)} \otimes S_z \otimes I_2^{\otimes(n-k)}`. -/
def qubitDephasingOp (n : ℕ) (k : Fin n) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.subsystemLift (α := fun _ : Fin n ↦ Fin 2) k (spinJz 2)

/-- Definitional expansion of `qubitDephasingOp`. -/
theorem qubitDephasingOp_def (n : ℕ) (k : Fin n) :
    qubitDephasingOp n k = Matrix.subsystemLift (α := fun _ : Fin n ↦ Fin 2) k (spinJz 2) := by
  rfl

@[simp]
theorem qubitDephasingOp_apply (n : ℕ) (k : Fin n) (σ τ : Fin n → Fin 2) :
    qubitDephasingOp n k σ τ =
      if ∀ j, j ≠ k → σ j = τ j then spinJz 2 (σ k) (τ k) else 0 := by
  rw [qubitDephasingOp_def, Matrix.subsystemLift_apply]
  split_ifs <;> rfl

/-- Single-qudit collapse operator `L` lifted to site `k` of an `N`-qudit register
(`Fin N → Fin d`). -/
def quditLocalOp (N d : ℕ) (k : Fin N) (L : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  Matrix.subsystemLift (α := fun _ : Fin N ↦ Fin d) k L

/-- Definitional expansion of `quditLocalOp`. -/
theorem quditLocalOp_def (N d : ℕ) (k : Fin N) (L : Matrix (Fin d) (Fin d) ℂ) :
    quditLocalOp N d k L = Matrix.subsystemLift (α := fun _ : Fin N ↦ Fin d) k L := by rfl

@[simp]
theorem quditLocalOp_apply (N d : ℕ) (k : Fin N) (L : Matrix (Fin d) (Fin d) ℂ)
    (σ τ : Fin N → Fin d) :
    quditLocalOp N d k L σ τ =
      if ∀ j, j ≠ k → σ j = τ j then L (σ k) (τ k) else 0 := by
  rw [quditLocalOp_def, Matrix.subsystemLift_apply]
  split_ifs <;> rfl

end SpinAndMultipartite

/-! ### 7. First-order AGI slopes, process slopes, and critical coherence-time ratio -/

section AGISlopes

/-- General first-order average gate infidelity slope
`\frac{1}{|d| + 1}\left(\mathrm{Re}\,\mathrm{Tr}(L^\dagger L) -`
`\frac{1}{|d|}|\mathrm{Tr}(L)|^2\right)` for a collapse operator `L : Matrix α α ℂ`. -/
def quditAGISlope {α : Type*} [Fintype α] (L : Matrix α α ℂ) : ℝ :=
  ((Fintype.card α : ℝ) + 1)⁻¹ *
    (RCLike.re (Lᴴ * L).trace - (Fintype.card α : ℝ)⁻¹ * ‖L.trace‖ ^ 2)

/-- Definitional expansion of `quditAGISlope`. -/
theorem quditAGISlope_def {α : Type*} [Fintype α] (L : Matrix α α ℂ) :
    quditAGISlope L = ((Fintype.card α : ℝ) + 1)⁻¹ *
      (RCLike.re (Lᴴ * L).trace - (Fintype.card α : ℝ)⁻¹ * ‖L.trace‖ ^ 2) := by rfl

@[simp]
theorem quditAGISlope_zero {α : Type*} [Fintype α] :
    quditAGISlope (0 : Matrix α α ℂ) = 0 := by
  simp [quditAGISlope_def]

/-- Scaling `L ↦ c • L` scales `quditAGISlope` by `‖c‖ ^ 2`. -/
theorem quditAGISlope_smul {α : Type*} [Fintype α] (c : ℂ) (L : Matrix α α ℂ) :
    quditAGISlope (c • L) = ‖c‖ ^ 2 * quditAGISlope L := by
  have h1 : RCLike.re ((c • L)ᴴ * (c • L)).trace = ‖c‖ ^ 2 * RCLike.re (Lᴴ * L).trace := by
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.trace_smul, smul_eq_mul]
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, RCLike.re_to_complex,
      Complex.re_ofReal_mul, RCLike.re_to_complex]
  have h2 : ‖(c • L).trace‖ ^ 2 = ‖c‖ ^ 2 * ‖L.trace‖ ^ 2 := by
    rw [Matrix.trace_smul, smul_eq_mul, norm_mul, mul_pow]
  rw [quditAGISlope_def, quditAGISlope_def, h1, h2]
  ring

/-- Unitary basis invariance of `quditAGISlope`. -/
theorem quditAGISlope_conj_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) (L : Matrix α α ℂ) :
    quditAGISlope ((U : Matrix α α ℂ)ᴴ * L * (U : Matrix α α ℂ)) = quditAGISlope L := by
  have hUU : (U : Matrix α α ℂ) * (U : Matrix α α ℂ)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem U.2]
  have htr1 : (((U : Matrix α α ℂ)ᴴ * L * (U : Matrix α α ℂ))ᴴ *
      ((U : Matrix α α ℂ)ᴴ * L * (U : Matrix α α ℂ))).trace = (Lᴴ * L).trace := by
    calc
      (((U : Matrix α α ℂ)ᴴ * L * (U : Matrix α α ℂ))ᴴ *
          ((U : Matrix α α ℂ)ᴴ * L * (U : Matrix α α ℂ))).trace
        = ((U : Matrix α α ℂ)ᴴ * Lᴴ * ((U : Matrix α α ℂ) * (U : Matrix α α ℂ)ᴴ) *
            L * (U : Matrix α α ℂ)).trace := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = ((U : Matrix α α ℂ)ᴴ * ((Lᴴ * L) * (U : Matrix α α ℂ))).trace := by
            rw [hUU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = (Lᴴ * L * ((U : Matrix α α ℂ) * (U : Matrix α α ℂ)ᴴ)).trace := by
            rw [Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
      _ = (Lᴴ * L).trace := by rw [hUU, Matrix.mul_one]
  have htr2 : ((U : Matrix α α ℂ)ᴴ * L * (U : Matrix α α ℂ)).trace = L.trace := by
    rw [Matrix.trace_mul_comm ((U : Matrix α α ℂ)ᴴ * L) (U : Matrix α α ℂ), ← Matrix.mul_assoc,
      hUU, Matrix.one_mul]
  simp only [quditAGISlope_def, htr1, htr2]

/-- Replacing `L` by its traceless shift `L - (Tr(L) / |α|) • 1` preserves `quditAGISlope`. -/
theorem quditAGISlope_sub_trace_smul_one {α : Type*} [Fintype α] [DecidableEq α]
    (L : Matrix α α ℂ) :
    quditAGISlope (L - (L.trace / (Fintype.card α : ℂ)) • (1 : Matrix α α ℂ)) =
      quditAGISlope L := by
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp h0
    simp [quditAGISlope_def]
  · have hdC : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    let μ : ℂ := L.trace / (Fintype.card α : ℂ)
    have htr0 : (L - μ • (1 : Matrix α α ℂ)).trace = 0 := by
      simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, μ]
      field_simp [hdC]
      ring
    have hprod : ((L - μ • (1 : Matrix α α ℂ))ᴴ * (L - μ • (1 : Matrix α α ℂ))).trace =
        (Lᴴ * L).trace - ((‖L.trace‖ ^ 2 / (Fintype.card α : ℝ) : ℝ) : ℂ) := by
      have hLHS : ((L - μ • (1 : Matrix α α ℂ))ᴴ * (L - μ • (1 : Matrix α α ℂ))).trace =
          (Lᴴ * L).trace - star μ * L.trace - μ * Lᴴ.trace +
            (star μ * μ) * (Fintype.card α : ℂ) := by
        simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
        ring
      have hμ : star μ * μ = ((‖L.trace‖ ^ 2 / (Fintype.card α : ℝ) ^ 2 : ℝ) : ℂ) := by
        simp only [μ, Complex.star_def, map_div₀, map_natCast, div_mul_div_comm,
          Complex.conj_mul', ← sq]
        push_cast
        rfl
      have hcross : star μ * L.trace + μ * Lᴴ.trace =
          2 * ((‖L.trace‖ ^ 2 / (Fintype.card α : ℝ) : ℝ) : ℂ) := by
        rw [Matrix.trace_conjTranspose]
        simp only [μ, Complex.star_def, map_div₀, map_natCast]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, Complex.conj_mul',
          Complex.mul_conj']
        push_cast
        ring
      have hterm : star μ * μ * (Fintype.card α : ℂ) =
          ((‖L.trace‖ ^ 2 / (Fintype.card α : ℝ) : ℝ) : ℂ) := by
        rw [hμ]
        push_cast
        field_simp [hdC]
      rw [hLHS, hterm]
      have hsub2 : (Lᴴ * L).trace - star μ * L.trace - μ * Lᴴ.trace +
          ((‖L.trace‖ ^ 2 / (Fintype.card α : ℝ) : ℝ) : ℂ) =
          (Lᴴ * L).trace - (star μ * L.trace + μ * Lᴴ.trace) +
            ((‖L.trace‖ ^ 2 / (Fintype.card α : ℝ) : ℝ) : ℂ) := by ring
      rw [hsub2, hcross]
      ring
    rw [quditAGISlope_def, quditAGISlope_def, htr0, norm_zero, sq, mul_zero, mul_zero, sub_zero,
      hprod, map_sub]
    simp only [RCLike.re_to_complex, Complex.ofReal_re, div_eq_inv_mul,
      mul_comm _ (‖L.trace‖ ^ 2)]

/-- `quditAGISlope L` is always nonnegative. -/
theorem quditAGISlope_nonneg {α : Type*} [Fintype α] (L : Matrix α α ℂ) :
    0 ≤ quditAGISlope L := by
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp h0
    simp [quditAGISlope_def]
  · have hcs : ‖L.trace‖ ^ 2 ≤ (Fintype.card α : ℝ) * RCLike.re (Lᴴ * L).trace := by
      calc
        ‖L.trace‖ ^ 2 = ‖∑ i : α, L i i‖ ^ 2 := by simp [Matrix.trace, Matrix.diag_apply]
        _ ≤ (∑ i : α, ‖L i i‖) ^ 2 := by
            exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ = (∑ i : α, (1 : ℝ) * ‖L i i‖) ^ 2 := by simp
        _ ≤ (∑ _i : α, (1 : ℝ) ^ 2) * (∑ i : α, ‖L i i‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ = (Fintype.card α : ℝ) * ∑ i : α, ‖L i i‖ ^ 2 := by simp
        _ ≤ (Fintype.card α : ℝ) * ∑ i : α, ∑ j : α, ‖L i j‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖L i j‖)) (Finset.mem_univ i)
        _ = (Fintype.card α : ℝ) * RCLike.re (Lᴴ * L).trace := by
            rw [re_trace_conjTranspose_mul_self]
    have hdpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr hpos
    have hsub : 0 ≤ RCLike.re (Lᴴ * L).trace - (Fintype.card α : ℝ)⁻¹ * ‖L.trace‖ ^ 2 := by
      have hdiv : (Fintype.card α : ℝ)⁻¹ * ‖L.trace‖ ^ 2 ≤ RCLike.re (Lᴴ * L).trace := by
        rw [inv_mul_le_iff₀ hdpos]
        exact hcs
      linarith
    rw [quditAGISlope_def]
    exact mul_nonneg (inv_nonneg.mpr (by positivity)) hsub

/-- Closed-form first-order AGI slope `c_d(J_z) = d(d - 1) / 12` for a single dephasing
qudit (`L = J_z`). -/
def spinJzAGISlope (d : ℕ) : ℝ :=
  (d : ℝ) * ((d : ℝ) - 1) / 12

theorem spinJzAGISlope_def (d : ℕ) :
    spinJzAGISlope d = (d : ℝ) * ((d : ℝ) - 1) / 12 := by rfl

/-- Closed-form first-order AGI slope `c_{b,n} = n 2^n / (4 (2^n + 1))` for `n` identically
dephasing qubits. -/
def qubitsAGISlope (n : ℕ) : ℝ :=
  (n : ℝ) * (2 : ℝ) ^ n / (4 * ((2 : ℝ) ^ n + 1))

theorem qubitsAGISlope_def (n : ℕ) :
    qubitsAGISlope n = (n : ℝ) * (2 : ℝ) ^ n / (4 * ((2 : ℝ) ^ n + 1)) := by rfl

/-- Closed-form first-order AGI slope for `N` qudits of dimension `d` undergoing homogeneous
local noise `L`. -/
def quditsHomogAGISlope (N d : ℕ) (L : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (N : ℝ) * ((d : ℝ) ^ (N - 1) / ((d : ℝ) ^ N + 1)) *
    (RCLike.re (Lᴴ * L).trace - (d : ℝ)⁻¹ * ‖L.trace‖ ^ 2)

theorem quditsHomogAGISlope_def (N d : ℕ) (L : Matrix (Fin d) (Fin d) ℂ) :
    quditsHomogAGISlope N d L =
      (N : ℝ) * ((d : ℝ) ^ (N - 1) / ((d : ℝ) ^ N + 1)) *
        (RCLike.re (Lᴴ * L).trace - (d : ℝ)⁻¹ * ‖L.trace‖ ^ 2) := by rfl

/-- Closed-form first-order AGI linear coefficient for `N` qudits of dimension `d` with
inhomogeneous site collapse operators `(γ_k, L_k)`. -/
def quditsInhomogAGISlope (N d : ℕ) (γ : Fin N → ℝ)
    (L : Fin N → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ((d : ℝ) ^ (N - 1) / ((d : ℝ) ^ N + 1)) *
    ∑ k : Fin N, γ k * (RCLike.re ((L k)ᴴ * L k).trace - (d : ℝ)⁻¹ * ‖(L k).trace‖ ^ 2)

theorem quditsInhomogAGISlope_def (N d : ℕ) (γ : Fin N → ℝ)
    (L : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    quditsInhomogAGISlope N d γ L =
      ((d : ℝ) ^ (N - 1) / ((d : ℝ) ^ N + 1)) *
        ∑ k : Fin N, γ k * (RCLike.re ((L k)ᴴ * L k).trace - (d : ℝ)⁻¹ * ‖(L k).trace‖ ^ 2) := by
  rfl

/-- General first-order process/entanglement infidelity slope
`\frac{1}{|d|}\left(\mathrm{Re}\,\mathrm{Tr}(L^\dagger L) -`
`\frac{1}{|d|}|\mathrm{Tr}(L)|^2\right)`. -/
def quditProcessSlope {α : Type*} [Fintype α] (L : Matrix α α ℂ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ *
    (RCLike.re (Lᴴ * L).trace - (Fintype.card α : ℝ)⁻¹ * ‖L.trace‖ ^ 2)

theorem quditProcessSlope_def {α : Type*} [Fintype α] (L : Matrix α α ℂ) :
    quditProcessSlope L = (Fintype.card α : ℝ)⁻¹ *
      (RCLike.re (Lᴴ * L).trace - (Fintype.card α : ℝ)⁻¹ * ‖L.trace‖ ^ 2) := by rfl

/-- Exact Horodecki proportionality `|α| * quditProcessSlope L = (|α| + 1) * quditAGISlope L`. -/
theorem horodecki_slope_relation {α : Type*} [Fintype α] [Nonempty α] (L : Matrix α α ℂ) :
    (Fintype.card α : ℝ) * quditProcessSlope L =
      ((Fintype.card α : ℝ) + 1) * quditAGISlope L := by
  have hd : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdp1 : (Fintype.card α : ℝ) + 1 ≠ 0 := by positivity
  rw [quditProcessSlope_def, quditAGISlope_def]
  field_simp [hd, hdp1]

/-- Critical coherence-time efficiency ratio `(d^2 - 1) / (3 \log_2 d)`. -/
def criticalTauRatio (d : ℕ) : ℝ :=
  ((d : ℝ) ^ 2 - 1) / (3 * Real.logb 2 (d : ℝ))

theorem criticalTauRatio_def (d : ℕ) :
    criticalTauRatio d = ((d : ℝ) ^ 2 - 1) / (3 * Real.logb 2 (d : ℝ)) := by rfl

end AGISlopes

end Papers.arxiv_2302_04543
