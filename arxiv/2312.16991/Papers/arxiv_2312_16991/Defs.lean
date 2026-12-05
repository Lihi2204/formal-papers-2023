module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanchen Zhao, Dong E. Liu, "Extracting
   Error Thresholds through the Framework of Approximate Quantum Error Correction Condition",
   arXiv:2312.16991 (v1), https://arxiv.org/abs/2312.16991, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.043258. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_16991/README.md.
-/

public import Papers.arxiv_2312_16991.Channel
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import TauCeti.Analysis.Matrix.Entropy
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Matrix.Basis
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Core Quantum Error Correction and AQEC Relative Entropy Definitions

Formalizes universe-polymorphic quantum error-correcting code systems `QECSystem`, encoding,
physical noise, and canonical left-inverse decoding channels, purification circuit states,
coherent information, physical and logical entanglement fidelities with exact bridge identities,
the generalized Knill–Laflamme (AQEC) decomposition, the AQEC density matrices `Λ` and `Λ + B`,
the AQEC relative entropy `S(Λ + B ‖ Λ)` and its exact zero-characterizations, intrinsic error
threshold predicates, and the quantum Fano bound function `binaryQuantumFano`. All results are
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_16991.QECSystem`: universe-polymorphic encoding isometry `V : Q ← CodeIdx`
  and noise Kraus operators `Eᵤ : Q → Q`, with code projector `codeProj` and channels
  `encodingChannel`, `noiseChannel`, and `decodeChannel`.
- `Papers.arxiv_2312_16991.QECSystem.encodedBellState`, `postErrorState`, `envState`,
  `ancillaEnvState`, `coherentInformation`: circuit states and coherent information (SI Eqs.
  S1–S10).
- `Papers.arxiv_2312_16991.QECSystem.entanglementFidelity`, `logicalEntanglementFidelity`,
  `entanglementFidelity_encodingChannel_comp`,
  `entanglementFidelity_le_logicalEntanglementFidelity_decodeChannel`: physical-output and
  logical-output recovery entanglement fidelities and their bridge theorems.
- `Papers.arxiv_2312_16991.QECSystem.aqecLambdaScalar`, `aqecErrorOp`, `aqecLambdaMatrix`,
  `aqecTotalMatrix`, `aqecBMatrix`: generalized Knill–Laflamme scalars `λᵤᵥ`, error operators
  `Bᵤᵥ`, and density matrices `Λ` and `Λ + B` (Main Text Eqs. 1–2, SI Eq. S11).
- `Papers.arxiv_2312_16991.QECSystem.aqecRelativeEntropy`, `aqecRelativeEntropyDensity`,
  `aqecRelativeEntropy_eq_zero_iff`, `aqecRelativeEntropy_eq_zero_iff_forall_errorOp`: AQEC
  relative entropy `S(Λ + B ‖ Λ)` and exact QEC zero-characterizations.
- `Papers.arxiv_2312_16991.IsBelowIntrinsicThreshold`, `IsAboveIntrinsicThreshold`,
  `binaryQuantumFano`: asymptotic intrinsic error threshold predicates and quantum Fano function.

## Source correspondence

Corresponds to Yuanchen Zhao and Dong E. Liu, *"Extracting Error Thresholds through the Framework
of Approximate Quantum Error Correction Condition"*, `arXiv:2312.16991v1`, Main Text Eqs. (1)–(6)
and Supplemental Information Sec. SI (Eqs. S1–S13).
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2312_16991

/-! ### Section 1: Universe-Polymorphic QEC System and Code Subspace -/

/-- A quantum error-correcting code system `(C, N)` consisting of an encoding isometry
`encodeIso : Q ← CodeIdx` into the physical Hilbert space `Q` together with a CPTP noise channel
given by Kraus operators `kraus : ErrIdx → Matrix Q Q ℂ`. -/
structure QECSystem.{uQ, uC, uE} where
  /-- Physical Hilbert space basis type `Q`. -/
  Q : Type uQ
  /-- Logical code basis type `CodeIdx`. -/
  CodeIdx : Type uC
  /-- Error / Kraus index type `ErrIdx`. -/
  ErrIdx : Type uE
  /-- Fintype instance for physical basis `Q`. -/
  [fintypeQ : Fintype Q]
  /-- Decidable equality for physical basis `Q`. -/
  [decQ : DecidableEq Q]
  /-- Fintype instance for logical basis `CodeIdx`. -/
  [fintypeCode : Fintype CodeIdx]
  /-- Decidable equality for logical basis `CodeIdx`. -/
  [decCode : DecidableEq CodeIdx]
  /-- Nonemptiness of logical basis `CodeIdx`. -/
  [nonemptyCode : Nonempty CodeIdx]
  /-- Fintype instance for Kraus index type `ErrIdx`. -/
  [fintypeErr : Fintype ErrIdx]
  /-- Decidable equality for Kraus index type `ErrIdx`. -/
  [decErr : DecidableEq ErrIdx]
  /-- Encoding isometry `V : CodeIdx → Q` whose `q`-th column is the codeword `|q⟩_C`. -/
  encodeIso : Matrix Q CodeIdx ℂ
  /-- Isometric condition `Vᴴ * V = 1` on the code subspace. -/
  isometry : encodeIsoᴴ * encodeIso = 1
  /-- Kraus operators `{Eᵤ}` of the physical noise channel `N`. -/
  kraus : ErrIdx → Matrix Q Q ℂ
  /-- Trace-preservation condition `∑ u, Eᵤᴴ * Eᵤ = 1`. -/
  trace_preserving : ∑ u, (kraus u)ᴴ * kraus u = 1

attribute [scoped instance] QECSystem.fintypeQ QECSystem.decQ QECSystem.fintypeCode
  QECSystem.decCode QECSystem.nonemptyCode QECSystem.fintypeErr QECSystem.decErr

namespace QECSystem

variable (S : QECSystem)

/-- Code subspace dimension `K = card CodeIdx`. -/
def codeDim : ℕ := Fintype.card S.CodeIdx

/-- Definitional expansion of `QECSystem.codeDim`. -/
theorem codeDim_def : S.codeDim = Fintype.card S.CodeIdx := by rfl

/-- The code subspace dimension `K` is strictly positive. -/
@[simp]
theorem codeDim_pos : 0 < S.codeDim := Fintype.card_pos

/-- The code subspace dimension `K` is nonzero as a natural number. -/
@[simp]
theorem codeDim_nat_ne_zero : S.codeDim ≠ 0 := S.codeDim_pos.ne'

/-- Real cast of `codeDim` is nonzero. -/
theorem codeDim_ne_zero : (S.codeDim : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr S.codeDim_pos.ne'

/-- Complex cast of `codeDim` is nonzero. -/
theorem codeDim_complex_ne_zero : (S.codeDim : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr S.codeDim_pos.ne'

/-- Orthogonal projector `P = V * Vᴴ` onto the code subspace `C ⊆ ℂ^Q`. -/
def codeProj : Matrix S.Q S.Q ℂ := S.encodeIso * S.encodeIsoᴴ

/-- Definitional expansion of `QECSystem.codeProj`. -/
theorem codeProj_def : S.codeProj = S.encodeIso * S.encodeIsoᴴ := by rfl

/-- The code projector `P` is Hermitian. -/
@[simp]
theorem isHermitian_codeProj : S.codeProj.IsHermitian := by
  rw [Matrix.IsHermitian, codeProj_def, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

/-- The code projector `P` is positive semidefinite. -/
theorem posSemidef_codeProj : S.codeProj.PosSemidef := by
  have h : S.encodeIso * (1 : Matrix S.CodeIdx S.CodeIdx ℂ) * S.encodeIsoᴴ = S.codeProj := by
    rw [Matrix.mul_one, S.codeProj_def]
  rw [← h]
  exact Matrix.PosDef.one.posSemidef.mul_mul_conjTranspose_same S.encodeIso

/-- Idempotence `P * P = P` of the code projector. -/
@[simp]
theorem codeProj_mul_self : S.codeProj * S.codeProj = S.codeProj := by
  rw [codeProj_def, Matrix.mul_assoc, ← Matrix.mul_assoc S.encodeIsoᴴ, S.isometry, Matrix.one_mul]

/-- Left projection absorption `P * V = V`. -/
@[simp]
theorem codeProj_mul_encodeIso : S.codeProj * S.encodeIso = S.encodeIso := by
  rw [codeProj_def, Matrix.mul_assoc, S.isometry, Matrix.mul_one]

/-- Right projection absorption `Vᴴ * P = Vᴴ`. -/
@[simp]
theorem encodeIso_conjTranspose_mul_codeProj : S.encodeIsoᴴ * S.codeProj = S.encodeIsoᴴ := by
  rw [codeProj_def, ← Matrix.mul_assoc, S.isometry, Matrix.one_mul]

/-- Trace of the code projector equals `K`. -/
@[simp]
theorem trace_codeProj : S.codeProj.trace = (S.codeDim : ℂ) := by
  rw [codeProj_def, Matrix.trace_mul_comm, S.isometry, Matrix.trace_one, codeDim_def]

/-! ### Section 2: Encoding, Noise, Decoding Channels, and Circuit States -/

/-- Trace-preservation identity for the single-Kraus encoding isometry family. -/
theorem sum_unit_conjTranspose_mul_encodeIso :
    ∑ _ : Unit, S.encodeIsoᴴ * S.encodeIso = 1 := by
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  exact S.isometry

/-- Encoding channel `E(ρ₀) = V * ρ₀ * Vᴴ` mapping logical states on `CodeIdx` to `Q`. -/
def encodingChannel : QuantumChannel S.CodeIdx S.Q :=
  QuantumChannel.ofKraus (fun _ : Unit ↦ S.encodeIso) S.sum_unit_conjTranspose_mul_encodeIso

/-- Definitional expansion of `QECSystem.encodingChannel`. -/
theorem encodingChannel_def :
    S.encodingChannel =
      QuantumChannel.ofKraus (fun _ : Unit ↦ S.encodeIso)
        S.sum_unit_conjTranspose_mul_encodeIso := by
  rfl

/-- Applying `encodingChannel` conjugates by `encodeIso`. -/
@[simp, grind =]
theorem encodingChannel_apply (ρ₀ : Matrix S.CodeIdx S.CodeIdx ℂ) :
    S.encodingChannel.apply ρ₀ = S.encodeIso * ρ₀ * S.encodeIsoᴴ := by
  rw [encodingChannel_def, QuantumChannel.ofKraus_apply]
  simp

/-- Physical noise channel `N(ρ) = ∑ u, Eᵤ * ρ * Eᵤᴴ` on `Q`. -/
def noiseChannel : QuantumChannel S.Q S.Q :=
  QuantumChannel.ofKraus S.kraus S.trace_preserving

/-- Definitional expansion of `QECSystem.noiseChannel`. -/
theorem noiseChannel_def :
    S.noiseChannel = QuantumChannel.ofKraus S.kraus S.trace_preserving := by
  rfl

/-- Applying `noiseChannel` sums `Eᵤ * ρ * Eᵤᴴ` over `ErrIdx`. -/
@[simp, grind =]
theorem noiseChannel_apply (ρ : Matrix S.Q S.Q ℂ) :
    S.noiseChannel.apply ρ = ∑ u, S.kraus u * ρ * (S.kraus u)ᴴ := by
  rw [noiseChannel_def, QuantumChannel.ofKraus_apply]

/-- Kraus operators of the canonical left-inverse decoding channel from `Q` to `CodeIdx` resetting
orthogonal-complement states to `|q₀⟩`: `none ↦ Vᴴ` and `some x ↦ |q₀⟩⟨x| (1 - P)`. -/
def decodeKraus (q₀ : S.CodeIdx) : Option S.Q → Matrix S.CodeIdx S.Q ℂ
  | none => S.encodeIsoᴴ
  | some x => Matrix.single q₀ x (1 : ℂ) * (1 - S.codeProj)

/-- Evaluation of `decodeKraus` at `none`. -/
@[simp, grind =]
theorem decodeKraus_none (q₀ : S.CodeIdx) : S.decodeKraus q₀ none = S.encodeIsoᴴ := by rfl

/-- Evaluation of `decodeKraus` at `some x`. -/
@[simp, grind =]
theorem decodeKraus_some (q₀ : S.CodeIdx) (x : S.Q) :
    S.decodeKraus q₀ (some x) = Matrix.single q₀ x (1 : ℂ) * (1 - S.codeProj) := by rfl

/-- Trace-preservation identity `∑ o, (decodeKraus q₀ o)ᴴ * decodeKraus q₀ o = 1`. -/
theorem sum_conjTranspose_mul_decodeKraus (q₀ : S.CodeIdx) :
    ∑ o : Option S.Q, (S.decodeKraus q₀ o)ᴴ * S.decodeKraus q₀ o = 1 := by
  rw [Fintype.sum_option, decodeKraus_none, Matrix.conjTranspose_conjTranspose, ← S.codeProj_def]
  have hsingle : ∑ x : S.Q,
      (Matrix.single q₀ x (1 : ℂ))ᴴ * Matrix.single q₀ x (1 : ℂ) = 1 := by
    ext y₁ y₂
    simp only [Matrix.sum_apply, Matrix.conjTranspose_single, star_one,
      Matrix.single_mul_single_same, one_mul, Matrix.one_apply]
    by_cases hy : y₁ = y₂
    · subst hy
      rw [Finset.sum_eq_single y₁]
      · simp
      · intro x _ hx
        simp only [Matrix.single_apply, and_self]
        split_ifs with h
        · exact (hx h).elim
        · rfl
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hy, ↓reduceIte]
      exact Finset.sum_eq_zero fun x _ ↦ by
        simp only [Matrix.single_apply]
        split_ifs with h
        · exact (hy (h.1.symm.trans h.2)).elim
        · rfl
  have hterm : ∀ x : S.Q,
      (S.decodeKraus q₀ (some x))ᴴ * S.decodeKraus q₀ (some x) =
        (1 - S.codeProj) *
          ((Matrix.single q₀ x (1 : ℂ))ᴴ * Matrix.single q₀ x (1 : ℂ)) *
          (1 - S.codeProj) := fun x ↦ by
    rw [decodeKraus_some, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, S.isHermitian_codeProj.eq]
    simp only [Matrix.mul_assoc]
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x, ← Matrix.sum_mul, ← Matrix.mul_sum, hsingle,
    Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    S.codeProj_mul_self, sub_self, sub_zero, add_sub_cancel]

/-- Canonical CPTP decoding channel `D_{q₀} : Q → CodeIdx` projecting the code subspace via `Vᴴ`
and resetting its orthogonal complement `1 - P` to `|q₀⟩⟨q₀|`. -/
def decodeChannel (q₀ : S.CodeIdx) : QuantumChannel S.Q S.CodeIdx :=
  QuantumChannel.ofKraus (S.decodeKraus q₀) (S.sum_conjTranspose_mul_decodeKraus q₀)

/-- Definitional expansion of `QECSystem.decodeChannel`. -/
theorem decodeChannel_def (q₀ : S.CodeIdx) :
    S.decodeChannel q₀ =
      QuantumChannel.ofKraus (S.decodeKraus q₀) (S.sum_conjTranspose_mul_decodeKraus q₀) := by
  rfl

/-- Applying `decodeChannel q₀` to `ρ` yields `Vᴴ ρ V + Tr((1 - P) ρ (1 - P)) |q₀⟩⟨q₀|`. -/
@[simp, grind =]
theorem decodeChannel_apply (q₀ : S.CodeIdx) (ρ : Matrix S.Q S.Q ℂ) :
    (S.decodeChannel q₀).apply ρ =
      S.encodeIsoᴴ * ρ * S.encodeIso +
        ∑ x : S.Q,
          (Matrix.single q₀ x (1 : ℂ) * (1 - S.codeProj)) * ρ *
            (Matrix.single q₀ x (1 : ℂ) * (1 - S.codeProj))ᴴ := by
  rw [decodeChannel_def, QuantumChannel.ofKraus_apply, Fintype.sum_option, decodeKraus_none,
    Matrix.conjTranspose_conjTranspose]
  exact congrArg (S.encodeIsoᴴ * ρ * S.encodeIso + ·)
    (Finset.sum_congr rfl fun x _ ↦ by rw [decodeKraus_some])

/-- `decodeChannel q₀` is an exact CPTP left inverse of `encodingChannel`. -/
@[simp]
theorem decodeChannel_comp_encodingChannel (q₀ : S.CodeIdx) :
    (S.decodeChannel q₀).comp S.encodingChannel = QuantumChannel.id S.CodeIdx := by
  refine QuantumChannel.ext_apply fun ρ₀ ↦ ?_
  rw [QuantumChannel.comp_apply, QuantumChannel.id_apply, encodingChannel_apply,
    decodeChannel_apply]
  have horth : (1 - S.codeProj) * S.encodeIso = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, S.codeProj_mul_encodeIso, sub_self]
  have hsum : (∑ x : S.Q,
      (Matrix.single q₀ x (1 : ℂ) * (1 - S.codeProj)) * (S.encodeIso * ρ₀ * S.encodeIsoᴴ) *
        (Matrix.single q₀ x (1 : ℂ) * (1 - S.codeProj))ᴴ) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have h0 : (Matrix.single q₀ x (1 : ℂ) * (1 - S.codeProj)) *
        (S.encodeIso * ρ₀ * S.encodeIsoᴴ) = 0 := by
      calc (Matrix.single q₀ x (1 : ℂ) * (1 - S.codeProj)) * (S.encodeIso * ρ₀ * S.encodeIsoᴴ)
          = Matrix.single q₀ x (1 : ℂ) * ((1 - S.codeProj) * S.encodeIso) * ρ₀ *
              S.encodeIsoᴴ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [horth, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
    rw [h0, Matrix.zero_mul]
  rw [hsum, add_zero]
  calc S.encodeIsoᴴ * (S.encodeIso * ρ₀ * S.encodeIsoᴴ) * S.encodeIso
      = (S.encodeIsoᴴ * S.encodeIso) * ρ₀ * (S.encodeIsoᴴ * S.encodeIso) := by
          simp only [Matrix.mul_assoc]
    _ = ρ₀ := by rw [S.isometry, Matrix.one_mul, Matrix.mul_one]

/-- Maximally mixed logical state `I_K / K` on `CodeIdx`. -/
def maxMixedLogical : Matrix S.CodeIdx S.CodeIdx ℂ :=
  (S.codeDim : ℝ)⁻¹ • (1 : Matrix S.CodeIdx S.CodeIdx ℂ)

/-- Definitional expansion of `QECSystem.maxMixedLogical`. -/
theorem maxMixedLogical_def :
    S.maxMixedLogical = (S.codeDim : ℝ)⁻¹ • (1 : Matrix S.CodeIdx S.CodeIdx ℂ) := by rfl

/-- `maxMixedLogical` is a density matrix on `CodeIdx`. -/
theorem isDensityMatrix_maxMixedLogical : S.maxMixedLogical.IsDensityMatrix := by
  rw [maxMixedLogical_def, codeDim_def]
  exact Matrix.isDensityMatrix_inv_card_smul_one

/-- The von Neumann entropy of `maxMixedLogical` equals `log K`. -/
@[simp]
theorem vonNeumannEntropy_maxMixedLogical :
    S.maxMixedLogical.vonNeumannEntropy = Real.log S.codeDim := by
  rw [maxMixedLogical_def, codeDim_def]
  exact Matrix.vonNeumannEntropy_inv_card_smul_one

/-- Unencoded maximally entangled Bell state `|Φ_K⁺⟩⟨Φ_K⁺| = bellState CodeIdx` (SI Eq. S5). -/
def logicalBellState : Matrix (S.CodeIdx × S.CodeIdx) (S.CodeIdx × S.CodeIdx) ℂ :=
  bellState S.CodeIdx

/-- Definitional expansion of `QECSystem.logicalBellState`. -/
theorem logicalBellState_def : S.logicalBellState = bellState S.CodeIdx := by rfl

/-- Entrywise evaluation of `QECSystem.logicalBellState`. -/
@[simp, grind =]
theorem logicalBellState_apply (q₁ r₁ q₂ r₂ : S.CodeIdx) :
    S.logicalBellState (q₁, r₁) (q₂, r₂) =
      if q₁ = r₁ ∧ q₂ = r₂ then (S.codeDim : ℂ)⁻¹ else 0 := by
  rw [logicalBellState_def, bellState_apply, codeDim_def]

/-- `logicalBellState` is a density matrix. -/
theorem isDensityMatrix_logicalBellState : S.logicalBellState.IsDensityMatrix := by
  rw [logicalBellState_def]
  exact isDensityMatrix_bellState

/-- Right partial trace of `logicalBellState` equals `maxMixedLogical`. -/
@[simp]
theorem partialTraceRight_logicalBellState :
    S.logicalBellState.partialTraceRight = S.maxMixedLogical := by
  rw [logicalBellState_def, partialTraceRight_bellState, maxMixedLogical_def, codeDim_def]

/-- Left partial trace of `logicalBellState` equals `maxMixedLogical`. -/
@[simp]
theorem partialTraceLeft_logicalBellState :
    S.logicalBellState.partialTraceLeft = S.maxMixedLogical := by
  rw [logicalBellState_def, partialTraceLeft_bellState, maxMixedLogical_def, codeDim_def]

/-- Encoded maximally entangled state `|Ψ_AQ⟩⟨Ψ_AQ| = (I_A ⊗ E)(|Φ_K⁺⟩⟨Φ_K⁺|)` on `CodeIdx × Q`
(SI Eq. S5). -/
def encodedBellState : Matrix (S.CodeIdx × S.Q) (S.CodeIdx × S.Q) ℂ :=
  (S.encodingChannel.tensorLeft S.CodeIdx).apply S.logicalBellState

/-- Definitional expansion of `QECSystem.encodedBellState`. -/
theorem encodedBellState_def :
    S.encodedBellState = (S.encodingChannel.tensorLeft S.CodeIdx).apply S.logicalBellState := by
  rfl

/-- Entrywise evaluation of `QECSystem.encodedBellState`. -/
@[simp, grind =]
theorem encodedBellState_apply (q₁ : S.CodeIdx) (x₁ : S.Q) (q₂ : S.CodeIdx) (x₂ : S.Q) :
    S.encodedBellState (q₁, x₁) (q₂, x₂) =
      (S.codeDim : ℂ)⁻¹ * S.encodeIso x₁ q₁ * star (S.encodeIso x₂ q₂) := by
  rw [encodedBellState_def, QuantumChannel.tensorLeft_apply]
  simp only [encodingChannel_def, QuantumChannel.choi_ofKraus_apply,
    Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, logicalBellState_apply]
  rw [Finset.sum_eq_single q₁]
  · simp only [true_and]
    rw [Finset.sum_eq_single q₂]
    · simp only [↓reduceIte]; ring
    · intro r₂ _ hr₂; simp [hr₂.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro r₁ _ hr₁; simp [hr₁.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- `encodedBellState` is a density matrix on `CodeIdx × Q`. -/
theorem isDensityMatrix_encodedBellState : S.encodedBellState.IsDensityMatrix := by
  rw [encodedBellState_def]
  exact (S.encodingChannel.tensorLeft S.CodeIdx).isDensityMatrix_apply
    S.isDensityMatrix_logicalBellState

/-- Right partial trace of `encodedBellState` (tracing out `Q`) yields `maxMixedLogical`. -/
@[simp]
theorem partialTraceRight_encodedBellState :
    S.encodedBellState.partialTraceRight = S.maxMixedLogical := by
  rw [encodedBellState_def, QuantumChannel.partialTraceRight_tensorLeft,
    S.partialTraceRight_logicalBellState]

/-- Left partial trace of `encodedBellState` (tracing out `A`) yields `K⁻¹ • P` (SI Eq. S6). -/
@[simp]
theorem partialTraceLeft_encodedBellState :
    S.encodedBellState.partialTraceLeft = (S.codeDim : ℝ)⁻¹ • S.codeProj := by
  rw [encodedBellState_def, QuantumChannel.partialTraceLeft_tensorLeft,
    S.partialTraceLeft_logicalBellState, encodingChannel_apply, maxMixedLogical_def,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← S.codeProj_def]

/-- Post-error bipartite state `ρ_AQ = (I_A ⊗ (N ∘ E))(|Φ_K⁺⟩⟨Φ_K⁺|)` on `CodeIdx × Q`
(SI Eq. S1). -/
def postErrorState : Matrix (S.CodeIdx × S.Q) (S.CodeIdx × S.Q) ℂ :=
  (S.noiseChannel.tensorLeft S.CodeIdx).apply S.encodedBellState

/-- Definitional expansion of `QECSystem.postErrorState`. -/
theorem postErrorState_def :
    S.postErrorState = (S.noiseChannel.tensorLeft S.CodeIdx).apply S.encodedBellState := by rfl

/-- Entrywise evaluation of `QECSystem.postErrorState`. -/
@[simp, grind =]
theorem postErrorState_apply (q₁ : S.CodeIdx) (x₁ : S.Q) (q₂ : S.CodeIdx) (x₂ : S.Q) :
    S.postErrorState (q₁, x₁) (q₂, x₂) =
      (S.codeDim : ℂ)⁻¹ * ∑ u : S.ErrIdx,
        (S.kraus u * S.encodeIso) x₁ q₁ * star ((S.kraus u * S.encodeIso) x₂ q₂) := by
  rw [postErrorState_def, QuantumChannel.tensorLeft_apply]
  simp only [noiseChannel_def, QuantumChannel.choi_ofKraus_apply, encodedBellState_apply]
  rw [Finset.mul_sum]
  calc
    (∑ y₁ : S.Q, ∑ y₂ : S.Q,
        (∑ u : S.ErrIdx, S.kraus u x₁ y₁ * star (S.kraus u x₂ y₂)) *
          ((S.codeDim : ℂ)⁻¹ * S.encodeIso y₁ q₁ * star (S.encodeIso y₂ q₂)))
      = ∑ u : S.ErrIdx, ∑ y₁ : S.Q, ∑ y₂ : S.Q,
          (S.kraus u x₁ y₁ * star (S.kraus u x₂ y₂)) *
            ((S.codeDim : ℂ)⁻¹ * S.encodeIso y₁ q₁ * star (S.encodeIso y₂ q₂)) := by
          have hy₁ : ∀ y₁ : S.Q,
              (∑ y₂ : S.Q, (∑ u : S.ErrIdx, S.kraus u x₁ y₁ * star (S.kraus u x₂ y₂)) *
                ((S.codeDim : ℂ)⁻¹ * S.encodeIso y₁ q₁ * star (S.encodeIso y₂ q₂))) =
              ∑ u : S.ErrIdx, ∑ y₂ : S.Q,
                (S.kraus u x₁ y₁ * star (S.kraus u x₂ y₂)) *
                  ((S.codeDim : ℂ)⁻¹ * S.encodeIso y₁ q₁ *
                    star (S.encodeIso y₂ q₂)) := fun y₁ ↦ by
            simp_rw [Finset.sum_mul]
            exact Finset.sum_comm
          rw [Finset.sum_congr rfl fun y₁ _ ↦ hy₁ y₁, Finset.sum_comm]
    _ = ∑ u : S.ErrIdx, (S.codeDim : ℂ)⁻¹ *
          ((S.kraus u * S.encodeIso) x₁ q₁ * star ((S.kraus u * S.encodeIso) x₂ q₂)) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp only [Matrix.mul_apply, star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
          rw [eq_comm, Finset.sum_comm]
          exact Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ by ring

/-- `postErrorState` is a density matrix on `CodeIdx × Q`. -/
theorem isDensityMatrix_postErrorState : S.postErrorState.IsDensityMatrix := by
  rw [postErrorState_def]
  exact (S.noiseChannel.tensorLeft S.CodeIdx).isDensityMatrix_apply
    S.isDensityMatrix_encodedBellState

/-- Right partial trace of `postErrorState` (tracing out `Q`) equals `maxMixedLogical`. -/
@[simp]
theorem partialTraceRight_postErrorState :
    S.postErrorState.partialTraceRight = S.maxMixedLogical := by
  rw [postErrorState_def, QuantumChannel.partialTraceRight_tensorLeft,
    S.partialTraceRight_encodedBellState]

/-- Left partial trace of `postErrorState` (tracing out `A`) equals `N(K⁻¹ • P)`. -/
theorem partialTraceLeft_postErrorState :
    S.postErrorState.partialTraceLeft =
      S.noiseChannel.apply ((S.codeDim : ℝ)⁻¹ • S.codeProj) := by
  rw [postErrorState_def, QuantumChannel.partialTraceLeft_tensorLeft,
    S.partialTraceLeft_encodedBellState]

/-- Coherent information `I_c(I_K / K, N ∘ E) = S(ρ_Q) - S(ρ_AQ)` (SI Eq. S2). -/
def coherentInformation : ℝ :=
  S.postErrorState.partialTraceLeft.vonNeumannEntropy - S.postErrorState.vonNeumannEntropy

/-- Definitional expansion of `QECSystem.coherentInformation`. -/
theorem coherentInformation_def :
    S.coherentInformation =
      S.postErrorState.partialTraceLeft.vonNeumannEntropy -
        S.postErrorState.vonNeumannEntropy := by
  rfl

/-! ### Section 3: Physical and Logical Entanglement Fidelities and Bridge Lemmas -/

/-- Physical-output entanglement fidelity
`F_e(I_K / K, R ∘ N ∘ E) = ⟨Ψ_AQ | (I_A ⊗ R)(ρ_AQ) | Ψ_AQ⟩` for `R : Q → Q` (SI Eq. S4). -/
def entanglementFidelity (R : QuantumChannel S.Q S.Q) : ℝ :=
  RCLike.re (S.encodedBellState * (R.tensorLeft S.CodeIdx).apply S.postErrorState).trace

/-- Definitional expansion of `QECSystem.entanglementFidelity`. -/
theorem entanglementFidelity_def (R : QuantumChannel S.Q S.Q) :
    S.entanglementFidelity R =
      RCLike.re (S.encodedBellState * (R.tensorLeft S.CodeIdx).apply S.postErrorState).trace := by
  rfl

private lemma trace_codeProj_mul_eq_trace_encodeIso (A : Matrix S.Q S.Q ℂ) :
    (S.codeProj * A * S.codeProj).trace = (S.encodeIsoᴴ * A * S.encodeIso).trace := by
  have hconj : S.codeProj * A * S.codeProj =
      S.encodeIso * (S.encodeIsoᴴ * A * S.encodeIso) * S.encodeIsoᴴ := by
    rw [codeProj_def]
    simp only [Matrix.mul_assoc]
  rw [hconj, Matrix.trace_conj_of_conjTranspose_mul_self S.isometry]

/-- Kraus trace-square formula for physical-output recovery entanglement fidelity:
`S.entanglementFidelity (ofKraus F hF) = ∑ w, ∑ u, ‖K⁻¹ * Tr(P * F w * E u * P)‖²`. -/
theorem entanglementFidelity_ofKraus {κ : Type*} [Fintype κ]
    (F : κ → Matrix S.Q S.Q ℂ) (hF : ∑ w : κ, (F w)ᴴ * F w = 1) :
    S.entanglementFidelity (QuantumChannel.ofKraus F hF) =
      ∑ w : κ, ∑ u : S.ErrIdx,
        ‖(S.codeDim : ℂ)⁻¹ * (S.codeProj * F w * S.kraus u * S.codeProj).trace‖ ^ 2 := by
  have hact : ∀ q₂ : S.CodeIdx, ∀ x₂ : S.Q, ∀ q₁ : S.CodeIdx, ∀ x₁ : S.Q,
      ((QuantumChannel.ofKraus F hF).tensorLeft S.CodeIdx).apply S.postErrorState
        (q₂, x₂) (q₁, x₁) =
        ∑ w : κ, ∑ u : S.ErrIdx, (S.codeDim : ℂ)⁻¹ *
          (F w * S.kraus u * S.encodeIso) x₂ q₂ *
            star ((F w * S.kraus u * S.encodeIso) x₁ q₁) := by
    intro q₂ x₂ q₁ x₁
    rw [QuantumChannel.tensorLeft_apply]
    simp only [QuantumChannel.choi_ofKraus_apply, postErrorState_apply]
    calc
      (∑ y₁ : S.Q, ∑ y₂ : S.Q,
          (∑ w : κ, F w x₂ y₁ * star (F w x₁ y₂)) *
            ((S.codeDim : ℂ)⁻¹ * ∑ u : S.ErrIdx,
              (S.kraus u * S.encodeIso) y₁ q₂ * star ((S.kraus u * S.encodeIso) y₂ q₁)))
        = ∑ y₁ : S.Q, ∑ y₂ : S.Q, ∑ w : κ, ∑ u : S.ErrIdx,
            (F w x₂ y₁ * star (F w x₁ y₂)) *
              ((S.codeDim : ℂ)⁻¹ *
                ((S.kraus u * S.encodeIso) y₁ q₂ * star ((S.kraus u * S.encodeIso) y₂ q₁))) := by
            refine Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun w _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]
      _ = ∑ w : κ, ∑ u : S.ErrIdx, ∑ y₁ : S.Q, ∑ y₂ : S.Q,
            (F w x₂ y₁ * star (F w x₁ y₂)) *
              ((S.codeDim : ℂ)⁻¹ *
                ((S.kraus u * S.encodeIso) y₁ q₂ * star ((S.kraus u * S.encodeIso) y₂ q₁))) := by
            have hy₁ : ∀ y₁ : S.Q,
                (∑ y₂ : S.Q, ∑ w : κ, ∑ u : S.ErrIdx,
                  (F w x₂ y₁ * star (F w x₁ y₂)) *
                    ((S.codeDim : ℂ)⁻¹ * ((S.kraus u * S.encodeIso) y₁ q₂ *
                      star ((S.kraus u * S.encodeIso) y₂ q₁)))) =
                ∑ w : κ, ∑ u : S.ErrIdx, ∑ y₂ : S.Q,
                  (F w x₂ y₁ * star (F w x₁ y₂)) *
                    ((S.codeDim : ℂ)⁻¹ * ((S.kraus u * S.encodeIso) y₁ q₂ *
                      star ((S.kraus u * S.encodeIso) y₂ q₁))) := fun y₁ ↦ by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_comm
            rw [Finset.sum_congr rfl fun y₁ _ ↦ hy₁ y₁, Finset.sum_comm]
            exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_comm
      _ = ∑ w : κ, ∑ u : S.ErrIdx, (S.codeDim : ℂ)⁻¹ *
            ((F w * (S.kraus u * S.encodeIso)) x₂ q₂ *
              star ((F w * (S.kraus u * S.encodeIso)) x₁ q₁)) := by
            refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Matrix.mul_apply, Matrix.mul_apply, star_sum]
            simp only [star_mul, Finset.mul_sum, Finset.sum_mul]
            rw [eq_comm, Finset.sum_comm]
            exact Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ by ring
      _ = ∑ w : κ, ∑ u : S.ErrIdx, (S.codeDim : ℂ)⁻¹ *
            (F w * S.kraus u * S.encodeIso) x₂ q₂ *
              star ((F w * S.kraus u * S.encodeIso) x₁ q₁) := by
            refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
            rw [← Matrix.mul_assoc, mul_assoc]
  have htr_prod : ∀ M : Matrix S.Q S.CodeIdx ℂ,
      (∑ p₁ : S.CodeIdx × S.Q, ∑ p₂ : S.CodeIdx × S.Q,
        ((S.codeDim : ℂ)⁻¹ * S.encodeIso p₁.2 p₁.1 * star (S.encodeIso p₂.2 p₂.1)) *
          ((S.codeDim : ℂ)⁻¹ * M p₂.2 p₂.1 * star (M p₁.2 p₁.1))) =
      ((S.codeDim : ℂ)⁻¹ * (S.encodeIsoᴴ * M).trace) *
        star ((S.codeDim : ℂ)⁻¹ * (S.encodeIsoᴴ * M).trace) := by
    intro M
    have hinner : (S.encodeIsoᴴ * M).trace =
        ∑ p : S.CodeIdx × S.Q, star (S.encodeIso p.2 p.1) * M p.2 p.1 := by
      rw [Matrix.trace, Fintype.sum_prod_type]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hinner]
    simp only [RCLike.star_def, map_mul, map_inv₀, map_natCast, map_sum,
      RingHomCompTriple.comp_apply, RingHom.id_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ by ring
  rw [entanglementFidelity_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  have hswap :
      (∑ p₁ : S.CodeIdx × S.Q, ∑ p₂ : S.CodeIdx × S.Q,
        S.encodedBellState p₁ p₂ *
          ((QuantumChannel.ofKraus F hF).tensorLeft S.CodeIdx).apply S.postErrorState p₂ p₁) =
      ∑ w : κ, ∑ u : S.ErrIdx,
        ((S.codeDim : ℂ)⁻¹ * (S.encodeIsoᴴ * (F w * S.kraus u * S.encodeIso)).trace) *
          star ((S.codeDim : ℂ)⁻¹ * (S.encodeIsoᴴ * (F w * S.kraus u * S.encodeIso)).trace) := by
    have hentry : ∀ p₁ p₂ : S.CodeIdx × S.Q,
        S.encodedBellState p₁ p₂ *
          ((QuantumChannel.ofKraus F hF).tensorLeft S.CodeIdx).apply S.postErrorState p₂ p₁ =
        ∑ w : κ, ∑ u : S.ErrIdx,
          ((S.codeDim : ℂ)⁻¹ * S.encodeIso p₁.2 p₁.1 * star (S.encodeIso p₂.2 p₂.1)) *
            ((S.codeDim : ℂ)⁻¹ * (F w * S.kraus u * S.encodeIso) p₂.2 p₂.1 *
              star ((F w * S.kraus u * S.encodeIso) p₁.2 p₁.1)) := fun ⟨q₁, x₁⟩ ⟨q₂, x₂⟩ ↦ by
      rw [encodedBellState_apply, hact, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ ↦ Finset.mul_sum _ _ _
    simp_rw [hentry]
    have hp₁ : ∀ p₁ : S.CodeIdx × S.Q,
        (∑ p₂ : S.CodeIdx × S.Q, ∑ w : κ, ∑ u : S.ErrIdx,
          ((S.codeDim : ℂ)⁻¹ * S.encodeIso p₁.2 p₁.1 * star (S.encodeIso p₂.2 p₂.1)) *
            ((S.codeDim : ℂ)⁻¹ * (F w * S.kraus u * S.encodeIso) p₂.2 p₂.1 *
              star ((F w * S.kraus u * S.encodeIso) p₁.2 p₁.1))) =
        ∑ w : κ, ∑ u : S.ErrIdx, ∑ p₂ : S.CodeIdx × S.Q,
          ((S.codeDim : ℂ)⁻¹ * S.encodeIso p₁.2 p₁.1 * star (S.encodeIso p₂.2 p₂.1)) *
            ((S.codeDim : ℂ)⁻¹ * (F w * S.kraus u * S.encodeIso) p₂.2 p₂.1 *
              star ((F w * S.kraus u * S.encodeIso) p₁.2 p₁.1)) := fun p₁ ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_comm
    rw [Finset.sum_congr rfl fun p₁ _ ↦ hp₁ p₁, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ htr_prod (F w * S.kraus u * S.encodeIso)
  rw [hswap, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have htr_eq : (S.encodeIsoᴴ * (F w * S.kraus u * S.encodeIso)).trace =
      (S.codeProj * F w * S.kraus u * S.codeProj).trace := by
    have hassoc : S.codeProj * F w * S.kraus u * S.codeProj =
        S.codeProj * (F w * S.kraus u) * S.codeProj := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, S.trace_codeProj_mul_eq_trace_encodeIso]
    simp only [Matrix.mul_assoc]
  rw [htr_eq, mul_comm, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self,
    RCLike.re_eq_complex_re, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Canonical Kraus trace-square expansion of `S.entanglementFidelity R`. -/
theorem entanglementFidelity_eq_sum_krausOp (R : QuantumChannel S.Q S.Q) :
    S.entanglementFidelity R =
      ∑ w : S.Q × S.Q, ∑ u : S.ErrIdx,
        ‖(S.codeDim : ℂ)⁻¹ * (S.codeProj * R.krausOp w * S.kraus u * S.codeProj).trace‖ ^ 2 := by
  conv_lhs => rw [R.eq_ofKraus_krausOp]
  exact S.entanglementFidelity_ofKraus R.krausOp R.sum_conjTranspose_mul_krausOp

/-- Physical-output entanglement fidelity is always nonnegative. -/
theorem entanglementFidelity_nonneg (R : QuantumChannel S.Q S.Q) :
    0 ≤ S.entanglementFidelity R := by
  rw [S.entanglementFidelity_eq_sum_krausOp]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Logical-output entanglement fidelity `F_e(R ∘ N ∘ E)` for a recovery map
`R : QuantumChannel S.Q S.CodeIdx` returning directly to the logical space (Main Text Eq. 4). -/
def logicalEntanglementFidelity (R : QuantumChannel S.Q S.CodeIdx) : ℝ :=
  (R.comp (S.noiseChannel.comp S.encodingChannel)).entanglementFidelity

/-- Definitional expansion of `QECSystem.logicalEntanglementFidelity`. -/
theorem logicalEntanglementFidelity_def (R : QuantumChannel S.Q S.CodeIdx) :
    S.logicalEntanglementFidelity R =
      (R.comp (S.noiseChannel.comp S.encodingChannel)).entanglementFidelity := by rfl

/-- Kraus trace-square formula for logical-output recovery entanglement fidelity:
`S.logicalEntanglementFidelity (ofKraus G hG) = ∑ w, ∑ u, ‖K⁻¹ * Tr(G w * E u * V)‖²`. -/
theorem logicalEntanglementFidelity_ofKraus {κ : Type*} [Fintype κ]
    (G : κ → Matrix S.CodeIdx S.Q ℂ) (hG : ∑ w : κ, (G w)ᴴ * G w = 1) :
    S.logicalEntanglementFidelity (QuantumChannel.ofKraus G hG) =
      ∑ w : κ, ∑ u : S.ErrIdx,
        ‖(S.codeDim : ℂ)⁻¹ * (G w * S.kraus u * S.encodeIso).trace‖ ^ 2 := by
  rw [logicalEntanglementFidelity_def, noiseChannel_def, encodingChannel_def,
    QuantumChannel.ofKraus_comp_ofKraus, QuantumChannel.ofKraus_comp_ofKraus,
    QuantumChannel.entanglementFidelity_ofKraus, Fintype.sum_prod_type, ← S.codeDim_def]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp [Matrix.mul_assoc]

/-- Logical-output entanglement fidelity is always nonnegative. -/
theorem logicalEntanglementFidelity_nonneg (R : QuantumChannel S.Q S.CodeIdx) :
    0 ≤ S.logicalEntanglementFidelity R :=
  (R.comp (S.noiseChannel.comp S.encodingChannel)).entanglementFidelity_nonneg

/-- Logical-output entanglement fidelity never exceeds `1`. -/
theorem logicalEntanglementFidelity_le_one (R : QuantumChannel S.Q S.CodeIdx) :
    S.logicalEntanglementFidelity R ≤ 1 :=
  (R.comp (S.noiseChannel.comp S.encodingChannel)).entanglementFidelity_le_one

/-- Re-encoding a logical recovery channel `R : Q → CodeIdx` via `encodingChannel ∘ R : Q → Q`
preserves entanglement fidelity identically. -/
theorem entanglementFidelity_encodingChannel_comp (R : QuantumChannel S.Q S.CodeIdx) :
    S.entanglementFidelity (S.encodingChannel.comp R) = S.logicalEntanglementFidelity R := by
  conv_lhs => rw [R.eq_ofKraus_krausOp, encodingChannel_def, QuantumChannel.ofKraus_comp_ofKraus]
  conv_rhs => rw [R.eq_ofKraus_krausOp]
  rw [S.entanglementFidelity_ofKraus, S.logicalEntanglementFidelity_ofKraus,
    Fintype.sum_prod_type]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  have htr : (S.codeProj * (S.encodeIso * R.krausOp k) * S.kraus u * S.codeProj).trace =
      (R.krausOp k * S.kraus u * S.encodeIso).trace := by
    have hmul : S.codeProj * (S.encodeIso * R.krausOp k) * S.kraus u * S.codeProj =
        S.encodeIso * (R.krausOp k * S.kraus u * S.encodeIso) * S.encodeIsoᴴ := by
      calc S.codeProj * (S.encodeIso * R.krausOp k) * S.kraus u * S.codeProj
          = (S.codeProj * S.encodeIso) * R.krausOp k * S.kraus u *
              (S.encodeIso * S.encodeIsoᴴ) := by
              rw [S.codeProj_def]; simp only [Matrix.mul_assoc]
        _ = S.encodeIso * (R.krausOp k * S.kraus u * S.encodeIso) * S.encodeIsoᴴ := by
              rw [S.codeProj_mul_encodeIso]; simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_conj_of_conjTranspose_mul_self S.isometry]
  rw [htr]

/-- Post-composing any physical recovery channel `R : Q → Q` with `decodeChannel q₀` can only
increase entanglement fidelity. -/
theorem entanglementFidelity_le_logicalEntanglementFidelity_decodeChannel
    (q₀ : S.CodeIdx) (R : QuantumChannel S.Q S.Q) :
    S.entanglementFidelity R ≤ S.logicalEntanglementFidelity ((S.decodeChannel q₀).comp R) := by
  rw [S.entanglementFidelity_eq_sum_krausOp]
  conv_rhs =>
    rw [R.eq_ofKraus_krausOp, S.decodeChannel_def, QuantumChannel.ofKraus_comp_ofKraus,
      S.logicalEntanglementFidelity_ofKraus, Fintype.sum_prod_type, Fintype.sum_option]
  have hnone :
      (∑ k : S.Q × S.Q, ∑ u : S.ErrIdx,
        ‖(S.codeDim : ℂ)⁻¹ *
          ((S.decodeKraus q₀ none * R.krausOp k) * S.kraus u * S.encodeIso).trace‖ ^ 2) =
      ∑ k : S.Q × S.Q, ∑ u : S.ErrIdx,
        ‖(S.codeDim : ℂ)⁻¹ * (S.codeProj * R.krausOp k * S.kraus u * S.codeProj).trace‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    have hassoc : S.codeProj * R.krausOp k * S.kraus u * S.codeProj =
        S.codeProj * (R.krausOp k * S.kraus u) * S.codeProj := by
      simp only [Matrix.mul_assoc]
    rw [decodeKraus_none, hassoc, S.trace_codeProj_mul_eq_trace_encodeIso]
    simp only [Matrix.mul_assoc]
  rw [hnone]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _)

/-- Physical-output entanglement fidelity never exceeds `1`. -/
theorem entanglementFidelity_le_one (R : QuantumChannel S.Q S.Q) :
    S.entanglementFidelity R ≤ 1 := by
  obtain ⟨q₀⟩ := S.nonemptyCode
  exact (S.entanglementFidelity_le_logicalEntanglementFidelity_decodeChannel q₀ R).trans
    (S.logicalEntanglementFidelity_le_one ((S.decodeChannel q₀).comp R))

/-! ### Section 4: Generalized Knill–Laflamme Condition and AQEC Density Matrices -/

/-- Scalar part `λᵤᵥ = K⁻¹ Tr(P Eᵤ† Eᵥ P)` in the generalized Knill–Laflamme condition
`P Eᵤ† Eᵥ P = λᵤᵥ P + P Bᵤᵥ P` (Main Text Eq. 1). -/
def aqecLambdaScalar (u v : S.ErrIdx) : ℂ :=
  (S.codeDim : ℂ)⁻¹ * (S.codeProj * (S.kraus u)ᴴ * S.kraus v * S.codeProj).trace

/-- Definitional expansion of `QECSystem.aqecLambdaScalar`. -/
theorem aqecLambdaScalar_def (u v : S.ErrIdx) :
    S.aqecLambdaScalar u v =
      (S.codeDim : ℂ)⁻¹ * (S.codeProj * (S.kraus u)ᴴ * S.kraus v * S.codeProj).trace := by
  rfl

/-- Operator error term `Bᵤᵥ = Eᵤ† Eᵥ - λᵤᵥ I` in `P Eᵤ† Eᵥ P = λᵤᵥ P + P Bᵤᵥ P`
(Main Text Eq. 1). -/
def aqecErrorOp (u v : S.ErrIdx) : Matrix S.Q S.Q ℂ :=
  (S.kraus u)ᴴ * S.kraus v - S.aqecLambdaScalar u v • (1 : Matrix S.Q S.Q ℂ)

/-- Definitional expansion of `QECSystem.aqecErrorOp`. -/
theorem aqecErrorOp_def (u v : S.ErrIdx) :
    S.aqecErrorOp u v =
      (S.kraus u)ᴴ * S.kraus v - S.aqecLambdaScalar u v • (1 : Matrix S.Q S.Q ℂ) := by
  rfl

/-- Generalized Knill–Laflamme decomposition `P Eᵤ† Eᵥ P = λᵤᵥ P + P Bᵤᵥ P` (Main Text Eq. 1). -/
theorem aqec_kl_decomp (u v : S.ErrIdx) :
    S.codeProj * (S.kraus u)ᴴ * S.kraus v * S.codeProj =
      S.aqecLambdaScalar u v • S.codeProj + S.codeProj * S.aqecErrorOp u v * S.codeProj := by
  rw [aqecErrorOp_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, S.codeProj_mul_self]
  simp only [Matrix.mul_assoc]
  abel

/-- The projected error operator `P Bᵤᵥ P` has zero trace on the code subspace. -/
@[simp]
theorem trace_codeProj_mul_aqecErrorOp (u v : S.ErrIdx) :
    (S.codeProj * S.aqecErrorOp u v * S.codeProj).trace = 0 := by
  have h := congrArg Matrix.trace (S.aqec_kl_decomp u v)
  rw [Matrix.trace_add, Matrix.trace_smul, S.trace_codeProj, smul_eq_mul, aqecLambdaScalar_def,
    mul_comm _ (S.codeDim : ℂ), ← mul_assoc,
    mul_inv_cancel₀ S.codeDim_complex_ne_zero, one_mul] at h
  linear_combination -h

/-- Uniqueness of the scalar `λᵤᵥ` and projected logical error operator `P Bᵤᵥ P` under
`Tr(P B' P) = 0`. -/
theorem aqecLambdaScalar_unique (u v : S.ErrIdx) (lam : ℂ) (B' : Matrix S.Q S.Q ℂ)
    (hdecomp : S.codeProj * (S.kraus u)ᴴ * S.kraus v * S.codeProj =
      lam • S.codeProj + S.codeProj * B' * S.codeProj)
    (htr : (S.codeProj * B' * S.codeProj).trace = 0) :
    lam = S.aqecLambdaScalar u v ∧
      S.codeProj * B' * S.codeProj = S.codeProj * S.aqecErrorOp u v * S.codeProj := by
  have htrace := congrArg Matrix.trace hdecomp
  rw [Matrix.trace_add, Matrix.trace_smul, S.trace_codeProj, htr, add_zero, smul_eq_mul] at htrace
  have hlam : lam = S.aqecLambdaScalar u v := by
    rw [aqecLambdaScalar_def, htrace, mul_comm, mul_inv_cancel_right₀ S.codeDim_complex_ne_zero]
  refine ⟨hlam, ?_⟩
  have h2 := hdecomp.symm.trans (S.aqec_kl_decomp u v)
  rw [hlam] at h2
  exact add_left_cancel h2

/-- Alternative formula `λᵤᵥ = K⁻¹ Tr(Vᴴ Eᵤ† Eᵥ V)`. -/
theorem aqecLambdaScalar_eq_trace_encodeIso (u v : S.ErrIdx) :
    S.aqecLambdaScalar u v =
      (S.codeDim : ℂ)⁻¹ * (S.encodeIsoᴴ * (S.kraus u)ᴴ * S.kraus v * S.encodeIso).trace := by
  have hassoc : S.codeProj * (S.kraus u)ᴴ * S.kraus v * S.codeProj =
      S.codeProj * ((S.kraus u)ᴴ * S.kraus v) * S.codeProj := by
    simp only [Matrix.mul_assoc]
  rw [aqecLambdaScalar_def, hassoc, S.trace_codeProj_mul_eq_trace_encodeIso]
  simp only [Matrix.mul_assoc]

/-- Conjugate symmetry `λᵥᵤ = star λᵤᵥ` (Main Text Eq. 1). -/
theorem aqecLambdaScalar_symm (u v : S.ErrIdx) :
    S.aqecLambdaScalar v u = star (S.aqecLambdaScalar u v) := by
  rw [S.aqecLambdaScalar_eq_trace_encodeIso, S.aqecLambdaScalar_eq_trace_encodeIso, star_mul,
    mul_comm _ (star (S.codeDim : ℂ)⁻¹), RCLike.star_def, map_inv₀, map_natCast,
    ← RCLike.star_def, ← Matrix.trace_conjTranspose]
  congr 1
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Conjugate-transpose symmetry `Bᵥᵤ = Bᵤᵥᴴ` (Main Text Eq. 1). -/
theorem aqecErrorOp_symm (u v : S.ErrIdx) :
    S.aqecErrorOp v u = (S.aqecErrorOp u v)ᴴ := by
  rw [aqecErrorOp_def, aqecErrorOp_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    aqecLambdaScalar_symm]

private lemma trace_encodeIso_kraus_mul (u v : S.ErrIdx) :
    (S.encodeIsoᴴ * (S.kraus u)ᴴ * S.kraus v * S.encodeIso).trace =
      ∑ x : S.Q, ∑ r : S.CodeIdx,
        star ((S.kraus u * S.encodeIso) x r) * (S.kraus v * S.encodeIso) x r := by
  have hassoc : S.encodeIsoᴴ * (S.kraus u)ᴴ * S.kraus v * S.encodeIso =
      (S.kraus u * S.encodeIso)ᴴ * (S.kraus v * S.encodeIso) := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

/-- Reduced environment state `ρ_E` on `ErrIdx` with entries `(ρ_E)_{u, v} = λ_{v, u}`
(SI Eq. S9). -/
def envState : Matrix S.ErrIdx S.ErrIdx ℂ :=
  Matrix.of fun u v ↦ S.aqecLambdaScalar v u

/-- Definitional expansion of `QECSystem.envState`. -/
theorem envState_def : S.envState = Matrix.of fun u v ↦ S.aqecLambdaScalar v u := by rfl

/-- Entrywise evaluation of `QECSystem.envState`. -/
@[simp, grind =]
theorem envState_apply (u v : S.ErrIdx) : S.envState u v = S.aqecLambdaScalar v u := by rfl

/-- Reduced ancilla-environment state `ρ_AE` on `ErrIdx × CodeIdx` with entries
`(ρ_AE)_{(u, q₁), (v, q₂)} = K⁻¹ ⟨q₂|_C Eᵥ† Eᵤ |q₁⟩_C` (SI Eq. S10). -/
def ancillaEnvState : Matrix (S.ErrIdx × S.CodeIdx) (S.ErrIdx × S.CodeIdx) ℂ :=
  Matrix.of fun p₁ p₂ ↦
    (S.codeDim : ℂ)⁻¹ * (S.encodeIsoᴴ * (S.kraus p₂.1)ᴴ * S.kraus p₁.1 * S.encodeIso) p₂.2 p₁.2

/-- Definitional expansion of `QECSystem.ancillaEnvState`. -/
theorem ancillaEnvState_def :
    S.ancillaEnvState = Matrix.of fun p₁ p₂ ↦
      (S.codeDim : ℂ)⁻¹ *
        (S.encodeIsoᴴ * (S.kraus p₂.1)ᴴ * S.kraus p₁.1 * S.encodeIso) p₂.2 p₁.2 := by
  rfl

/-- Entrywise evaluation of `QECSystem.ancillaEnvState`. -/
@[simp, grind =]
theorem ancillaEnvState_apply (u : S.ErrIdx) (q₁ : S.CodeIdx) (v : S.ErrIdx) (q₂ : S.CodeIdx) :
    S.ancillaEnvState (u, q₁) (v, q₂) =
      (S.codeDim : ℂ)⁻¹ * (S.encodeIsoᴴ * (S.kraus v)ᴴ * S.kraus u * S.encodeIso) q₂ q₁ := by
  rfl

/-- Right partial trace of `ancillaEnvState` (tracing out `A`) recovers `envState` (SI Eq. S9). -/
@[simp]
theorem partialTraceRight_ancillaEnvState : S.ancillaEnvState.partialTraceRight = S.envState := by
  ext u v
  rw [Matrix.partialTraceRight_apply, envState_apply, S.aqecLambdaScalar_eq_trace_encodeIso,
    Matrix.trace]
  simp only [ancillaEnvState_apply, Matrix.diag_apply, Finset.mul_sum]

/-- Left partial trace of `ancillaEnvState` (tracing out `E`) recovers `maxMixedLogical`. -/
@[simp]
theorem partialTraceLeft_ancillaEnvState :
    S.ancillaEnvState.partialTraceLeft = S.maxMixedLogical := by
  ext q₁ q₂
  rw [Matrix.partialTraceLeft_apply]
  simp_rw [ancillaEnvState_apply, ← Finset.mul_sum]
  have hsum : (∑ u : S.ErrIdx,
      (S.encodeIsoᴴ * (S.kraus u)ᴴ * S.kraus u * S.encodeIso) q₂ q₁) =
      (1 : Matrix S.CodeIdx S.CodeIdx ℂ) q₂ q₁ := by
    have hmat : (∑ u : S.ErrIdx, S.encodeIsoᴴ * (S.kraus u)ᴴ * S.kraus u * S.encodeIso) = 1 := by
      have hassoc : ∀ u : S.ErrIdx,
          S.encodeIsoᴴ * (S.kraus u)ᴴ * S.kraus u * S.encodeIso =
            S.encodeIsoᴴ * ((S.kraus u)ᴴ * S.kraus u) * S.encodeIso := fun u ↦ by
        simp only [Matrix.mul_assoc]
      rw [Finset.sum_congr rfl fun u _ ↦ hassoc u, ← Matrix.sum_mul, ← Matrix.mul_sum,
        S.trace_preserving, Matrix.mul_one, S.isometry]
    simpa only [Matrix.sum_apply] using congr_fun₂ hmat q₂ q₁
  rw [hsum, maxMixedLogical_def, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply,
    RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv, RCLike.ofReal_natCast]
  by_cases hq : q₁ = q₂
  · subst hq; simp
  · simp [hq, mt Eq.symm hq]

/-- The matrix `Λ` with entries `Λ_{(u, q₁), (v, q₂)} = K⁻¹ λᵤᵥ δ_{q₁, q₂}` (Main Text Eq. 2). -/
def aqecLambdaMatrix : Matrix (S.ErrIdx × S.CodeIdx) (S.ErrIdx × S.CodeIdx) ℂ :=
  Matrix.of fun p₁ p₂ ↦
    if p₁.2 = p₂.2 then (S.codeDim : ℂ)⁻¹ * S.aqecLambdaScalar p₁.1 p₂.1 else 0

/-- Definitional expansion of `QECSystem.aqecLambdaMatrix`. -/
theorem aqecLambdaMatrix_def :
    S.aqecLambdaMatrix = Matrix.of fun p₁ p₂ ↦
      if p₁.2 = p₂.2 then (S.codeDim : ℂ)⁻¹ * S.aqecLambdaScalar p₁.1 p₂.1 else 0 := by
  rfl

/-- Entrywise evaluation of `QECSystem.aqecLambdaMatrix`. -/
@[simp, grind =]
theorem aqecLambdaMatrix_apply (u : S.ErrIdx) (q₁ : S.CodeIdx) (v : S.ErrIdx) (q₂ : S.CodeIdx) :
    S.aqecLambdaMatrix (u, q₁) (v, q₂) =
      if q₁ = q₂ then (S.codeDim : ℂ)⁻¹ * S.aqecLambdaScalar u v else 0 := by
  rfl

/-- The matrix `Λ + B` with entries `(Λ + B)_{(u, q₁), (v, q₂)} = K⁻¹ ⟨q₁|_C Eᵤ† Eᵥ |q₂⟩_C`
(Main Text Eq. 2). -/
def aqecTotalMatrix : Matrix (S.ErrIdx × S.CodeIdx) (S.ErrIdx × S.CodeIdx) ℂ :=
  Matrix.of fun p₁ p₂ ↦
    (S.codeDim : ℂ)⁻¹ * (S.encodeIsoᴴ * (S.kraus p₁.1)ᴴ * S.kraus p₂.1 * S.encodeIso) p₁.2 p₂.2

/-- Definitional expansion of `QECSystem.aqecTotalMatrix`. -/
theorem aqecTotalMatrix_def :
    S.aqecTotalMatrix = Matrix.of fun p₁ p₂ ↦
      (S.codeDim : ℂ)⁻¹ *
        (S.encodeIsoᴴ * (S.kraus p₁.1)ᴴ * S.kraus p₂.1 * S.encodeIso) p₁.2 p₂.2 := by
  rfl

/-- Entrywise evaluation of `QECSystem.aqecTotalMatrix`. -/
@[simp, grind =]
theorem aqecTotalMatrix_apply (u : S.ErrIdx) (q₁ : S.CodeIdx) (v : S.ErrIdx) (q₂ : S.CodeIdx) :
    S.aqecTotalMatrix (u, q₁) (v, q₂) =
      (S.codeDim : ℂ)⁻¹ * (S.encodeIsoᴴ * (S.kraus u)ᴴ * S.kraus v * S.encodeIso) q₁ q₂ := by
  rfl

/-- The logical-error deviation matrix `B = (Λ + B) - Λ` with entries
`B_{(u, q₁), (v, q₂)} = K⁻¹ ⟨q₁|_C Bᵤᵥ |q₂⟩_C` (Main Text Eq. 2). -/
def aqecBMatrix : Matrix (S.ErrIdx × S.CodeIdx) (S.ErrIdx × S.CodeIdx) ℂ :=
  S.aqecTotalMatrix - S.aqecLambdaMatrix

/-- Definitional expansion of `QECSystem.aqecBMatrix`. -/
theorem aqecBMatrix_def : S.aqecBMatrix = S.aqecTotalMatrix - S.aqecLambdaMatrix := by rfl

/-- `Λ + B` decomposes additively as `aqecLambdaMatrix + aqecBMatrix`. -/
@[simp]
theorem aqecLambdaMatrix_add_aqecBMatrix :
    S.aqecLambdaMatrix + S.aqecBMatrix = S.aqecTotalMatrix := by
  rw [aqecBMatrix_def, add_sub_cancel]

/-- Entrywise evaluation of `QECSystem.aqecBMatrix`. -/
@[simp, grind =]
theorem aqecBMatrix_apply (u : S.ErrIdx) (q₁ : S.CodeIdx) (v : S.ErrIdx) (q₂ : S.CodeIdx) :
    S.aqecBMatrix (u, q₁) (v, q₂) =
      (S.codeDim : ℂ)⁻¹ * (S.encodeIsoᴴ * S.aqecErrorOp u v * S.encodeIso) q₁ q₂ := by
  rw [aqecBMatrix_def, Matrix.sub_apply, aqecTotalMatrix_apply, aqecLambdaMatrix_apply,
    aqecErrorOp_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, S.isometry]
  simp only [Matrix.mul_assoc, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hq : q₁ = q₂
  · subst hq; simp [mul_sub]
  · simp [hq]

/-- SI Eq. (S11) identity `Λ = (ρ_E ⊗ ρ_A)ᵀ`. -/
theorem aqecLambdaMatrix_eq_transpose_kronecker :
    S.aqecLambdaMatrix = (S.envState ⊗ₖ S.maxMixedLogical)ᵀ := by
  ext ⟨u, q₁⟩ ⟨v, q₂⟩
  rw [aqecLambdaMatrix_apply, Matrix.transpose_apply, Matrix.kronecker_apply, envState_apply,
    maxMixedLogical_def, Matrix.smul_apply, Matrix.one_apply, RCLike.real_smul_eq_coe_mul,
    RCLike.ofReal_inv, RCLike.ofReal_natCast]
  by_cases hq : q₁ = q₂
  · subst hq; simp [mul_comm]
  · simp [hq, mt Eq.symm hq]

/-- SI Eq. (S11) identity `Λ + B = ρ_AEᵀ`. -/
theorem aqecTotalMatrix_eq_transpose_ancillaEnvState :
    S.aqecTotalMatrix = S.ancillaEnvStateᵀ := by
  ext ⟨u, q₁⟩ ⟨v, q₂⟩
  rfl

/-- `Λ + B` is a density matrix on `ErrIdx × CodeIdx` (SI Eq. S11). -/
theorem isDensityMatrix_aqecTotalMatrix : S.aqecTotalMatrix.IsDensityMatrix := by
  let W : Matrix S.Q (S.ErrIdx × S.CodeIdx) ℂ :=
    Matrix.of fun x p ↦ (((Real.sqrt S.codeDim)⁻¹ : ℝ) : ℂ) * (S.kraus p.1 * S.encodeIso) x p.2
  have hsq : (((Real.sqrt S.codeDim)⁻¹ : ℝ) : ℂ) * (((Real.sqrt S.codeDim)⁻¹ : ℝ) : ℂ) =
      (S.codeDim : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_inv, Complex.ofReal_natCast]
  have hW : Wᴴ * W = S.aqecTotalMatrix := by
    ext ⟨u, q₁⟩ ⟨v, q₂⟩
    have hmul : (S.encodeIsoᴴ * (S.kraus u)ᴴ * S.kraus v * S.encodeIso) q₁ q₂ =
        ∑ x : S.Q, (starRingEnd ℂ) ((S.kraus u * S.encodeIso) x q₁) *
          (S.kraus v * S.encodeIso) x q₂ := by
      have hassoc : S.encodeIsoᴴ * (S.kraus u)ᴴ * S.kraus v * S.encodeIso =
          (S.kraus u * S.encodeIso)ᴴ * (S.kraus v * S.encodeIso) := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply, RCLike.star_def]
    rw [aqecTotalMatrix_apply, hmul, Finset.mul_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [W, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul, RCLike.star_def,
      Complex.conj_ofReal]
    linear_combination
      (starRingEnd ℂ) ((S.kraus u * S.encodeIso) x q₁) * (S.kraus v * S.encodeIso) x q₂ * hsq
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨by rw [← hW]; exact Matrix.posSemidef_conjTranspose_mul_self W, ?_⟩
  rw [S.aqecTotalMatrix_eq_transpose_ancillaEnvState, Matrix.trace_transpose,
    ← Matrix.trace_partialTraceLeft, S.partialTraceLeft_ancillaEnvState,
    S.isDensityMatrix_maxMixedLogical.trace]

/-- `ancillaEnvState` (`ρ_AE`) is a density matrix on `ErrIdx × CodeIdx`. -/
theorem isDensityMatrix_ancillaEnvState : S.ancillaEnvState.IsDensityMatrix := by
  have heq : S.ancillaEnvState = S.aqecTotalMatrixᵀ := by
    rw [S.aqecTotalMatrix_eq_transpose_ancillaEnvState, Matrix.transpose_transpose]
  rw [heq, Matrix.isDensityMatrix_iff]
  exact ⟨S.isDensityMatrix_aqecTotalMatrix.posSemidef.transpose,
    (Matrix.trace_transpose _).trans S.isDensityMatrix_aqecTotalMatrix.trace⟩

/-- `envState` (`ρ_E`) is a density matrix on `ErrIdx`. -/
theorem isDensityMatrix_envState : S.envState.IsDensityMatrix := by
  rw [← S.partialTraceRight_ancillaEnvState, Matrix.isDensityMatrix_iff]
  exact ⟨S.isDensityMatrix_ancillaEnvState.posSemidef.partialTraceRight,
    (Matrix.trace_partialTraceRight _).trans S.isDensityMatrix_ancillaEnvState.trace⟩

/-- `Λ` is a density matrix on `ErrIdx × CodeIdx` (SI Eq. S11). -/
theorem isDensityMatrix_aqecLambdaMatrix : S.aqecLambdaMatrix.IsDensityMatrix := by
  rw [S.aqecLambdaMatrix_eq_transpose_kronecker, Matrix.isDensityMatrix_iff]
  refine ⟨(S.isDensityMatrix_envState.posSemidef.kronecker
    S.isDensityMatrix_maxMixedLogical.posSemidef).transpose, ?_⟩
  rw [Matrix.trace_transpose, Matrix.trace_kronecker, S.isDensityMatrix_envState.trace,
    S.isDensityMatrix_maxMixedLogical.trace, one_mul]

/-- Right partial trace of `aqecTotalMatrix` (over `CodeIdx`) equals `envStateᵀ`. -/
@[simp]
theorem partialTraceRight_aqecTotalMatrix :
    S.aqecTotalMatrix.partialTraceRight = S.envStateᵀ := by
  ext u v
  rw [Matrix.partialTraceRight_apply, Matrix.transpose_apply, envState_apply,
    S.aqecLambdaScalar_eq_trace_encodeIso, Matrix.trace]
  simp only [aqecTotalMatrix_apply, Matrix.diag_apply, Finset.mul_sum]

/-- Right partial trace of `aqecLambdaMatrix` (over `CodeIdx`) equals `envStateᵀ`. -/
@[simp]
theorem partialTraceRight_aqecLambdaMatrix :
    S.aqecLambdaMatrix.partialTraceRight = S.envStateᵀ := by
  ext u v
  rw [Matrix.partialTraceRight_apply, Matrix.transpose_apply, envState_apply]
  simp only [aqecLambdaMatrix_apply, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    ← S.codeDim_def, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ S.codeDim_complex_ne_zero,
    one_mul]

/-- Right partial trace of `aqecBMatrix` (over `CodeIdx`) vanishes: `Tr_C(B) = 0`. -/
@[simp]
theorem partialTraceRight_aqecBMatrix : S.aqecBMatrix.partialTraceRight = 0 := by
  ext u v
  have h := congr_fun₂ (Matrix.partialTraceRight_add S.aqecLambdaMatrix S.aqecBMatrix) u v
  rw [S.aqecLambdaMatrix_add_aqecBMatrix, S.partialTraceRight_aqecTotalMatrix,
    S.partialTraceRight_aqecLambdaMatrix, Matrix.add_apply] at h
  simp only [Matrix.zero_apply]
  linear_combination -h

/-- Left partial trace of `aqecTotalMatrix` (over `ErrIdx`) equals `maxMixedLogical`. -/
@[simp]
theorem partialTraceLeft_aqecTotalMatrix :
    S.aqecTotalMatrix.partialTraceLeft = S.maxMixedLogical := by
  ext q₁ q₂
  have h := congr_fun₂ S.partialTraceLeft_ancillaEnvState q₂ q₁
  rw [Matrix.partialTraceLeft_apply] at h ⊢
  simp only [ancillaEnvState_apply] at h
  simp only [aqecTotalMatrix_apply]
  rw [h, maxMixedLogical_def, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.one_apply]
  by_cases hq : q₁ = q₂
  · subst hq; rfl
  · simp [hq, mt Eq.symm hq]

/-- Left partial trace of `aqecLambdaMatrix` (over `ErrIdx`) equals `maxMixedLogical`. -/
@[simp]
theorem partialTraceLeft_aqecLambdaMatrix :
    S.aqecLambdaMatrix.partialTraceLeft = S.maxMixedLogical := by
  ext q₁ q₂
  rw [Matrix.partialTraceLeft_apply]
  simp only [aqecLambdaMatrix_apply]
  by_cases hq : q₁ = q₂
  · subst hq
    simp only [↓reduceIte, ← Finset.mul_sum]
    have htr := S.isDensityMatrix_envState.trace
    rw [Matrix.trace] at htr
    simp only [Matrix.diag_apply, envState_apply] at htr
    rw [htr, mul_one]
    simp [maxMixedLogical_def]
  · simp [hq, maxMixedLogical_def]

/-- The support condition `ker Λ ≤ ker (Λ + B)` holds unconditionally for every `QECSystem`,
ensuring `S(Λ + B ‖ Λ)` is always finite. -/
theorem ker_aqecLambdaMatrix_le_ker_aqecTotalMatrix :
    LinearMap.ker S.aqecLambdaMatrix.mulVecLin ≤ LinearMap.ker S.aqecTotalMatrix.mulVecLin := by
  intro z hz
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hz ⊢
  have hdot : ∀ q : S.CodeIdx, ∀ x : S.Q, ∀ r : S.CodeIdx,
      (∑ v : S.ErrIdx, (S.kraus v * S.encodeIso) x r * z (v, q)) = 0 := by
    intro q
    have hq0 : (∑ u : S.ErrIdx, star (z (u, q)) *
        ∑ v : S.ErrIdx, S.aqecLambdaScalar u v * z (v, q)) = 0 := by
      have hzq : ∀ u : S.ErrIdx,
          (S.codeDim : ℂ)⁻¹ * ∑ v : S.ErrIdx, S.aqecLambdaScalar u v * z (v, q) = 0 := by
        intro u
        have hzu := congr_fun hz (u, q)
        simp only [Matrix.mulVec, dotProduct, aqecLambdaMatrix_apply, Fintype.sum_prod_type,
          Pi.zero_apply] at hzu
        have hinner : ∀ v : S.ErrIdx,
            (∑ q₂ : S.CodeIdx,
              (if q = q₂ then (S.codeDim : ℂ)⁻¹ * S.aqecLambdaScalar u v else 0) * z (v, q₂)) =
            (S.codeDim : ℂ)⁻¹ * (S.aqecLambdaScalar u v * z (v, q)) := fun v ↦ by
          rw [Finset.sum_eq_single q]
          · simp [mul_assoc]
          · intro q₂ _ hq₂; simp [hq₂.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        simp_rw [hinner, ← Finset.mul_sum] at hzu
        exact hzu
      exact Finset.sum_eq_zero fun u _ ↦ by
        rw [(mul_eq_zero.mp (hzq u)).resolve_left (inv_ne_zero S.codeDim_complex_ne_zero),
          mul_zero]
    have hexpand : (∑ u : S.ErrIdx, star (z (u, q)) *
        ∑ v : S.ErrIdx, S.aqecLambdaScalar u v * z (v, q)) =
        (S.codeDim : ℂ)⁻¹ * ∑ x : S.Q, ∑ r : S.CodeIdx,
          ((‖∑ v : S.ErrIdx, (S.kraus v * S.encodeIso) x r * z (v, q)‖ ^ 2 : ℝ) : ℂ) := by
      calc (∑ u : S.ErrIdx, star (z (u, q)) *
              ∑ v : S.ErrIdx, S.aqecLambdaScalar u v * z (v, q))
          = ∑ u : S.ErrIdx, ∑ v : S.ErrIdx, ∑ x : S.Q, ∑ r : S.CodeIdx,
              (S.codeDim : ℂ)⁻¹ *
                (star ((S.kraus u * S.encodeIso) x r * z (u, q)) *
                  ((S.kraus v * S.encodeIso) x r * z (v, q))) := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [S.aqecLambdaScalar_eq_trace_encodeIso, S.trace_encodeIso_kraus_mul,
                Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [star_mul]; ring
        _ = ∑ x : S.Q, ∑ r : S.CodeIdx, ∑ u : S.ErrIdx, ∑ v : S.ErrIdx,
              (S.codeDim : ℂ)⁻¹ *
                (star ((S.kraus u * S.encodeIso) x r * z (u, q)) *
                  ((S.kraus v * S.encodeIso) x r * z (v, q))) := by
              have hu : ∀ u : S.ErrIdx,
                  (∑ v : S.ErrIdx, ∑ x : S.Q, ∑ r : S.CodeIdx,
                    (S.codeDim : ℂ)⁻¹ *
                      (star ((S.kraus u * S.encodeIso) x r * z (u, q)) *
                        ((S.kraus v * S.encodeIso) x r * z (v, q)))) =
                  ∑ x : S.Q, ∑ r : S.CodeIdx, ∑ v : S.ErrIdx,
                    (S.codeDim : ℂ)⁻¹ *
                      (star ((S.kraus u * S.encodeIso) x r * z (u, q)) *
                        ((S.kraus v * S.encodeIso) x r * z (v, q))) := fun u ↦ by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
              rw [Finset.sum_congr rfl fun u _ ↦ hu u, Finset.sum_comm]
              exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
        _ = (S.codeDim : ℂ)⁻¹ * ∑ x : S.Q, ∑ r : S.CodeIdx,
              ((‖∑ v : S.ErrIdx, (S.kraus v * S.encodeIso) x r * z (v, q)‖ ^ 2 : ℝ) : ℂ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              have hnorm :
                  ((‖∑ v : S.ErrIdx, (S.kraus v * S.encodeIso) x r * z (v, q)‖ ^ 2 : ℝ) : ℂ) =
                    (∑ u : S.ErrIdx, star ((S.kraus u * S.encodeIso) x r * z (u, q))) *
                      (∑ v : S.ErrIdx, (S.kraus v * S.encodeIso) x r * z (v, q)) := by
                rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, map_sum]
                simp only [map_mul, RCLike.star_def]
              rw [hnorm, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
    rw [hexpand, mul_eq_zero] at hq0
    rcases hq0 with h0 | hsum
    · exact (S.codeDim_complex_ne_zero (inv_eq_zero.mp h0)).elim
    · intro x r
      have hre := congrArg Complex.re hsum
      simp_rw [Complex.re_sum, Complex.ofReal_re, Complex.zero_re] at hre
      have hx0 := Finset.sum_eq_zero_iff_of_nonneg (fun (y : S.Q) _ ↦
        Finset.sum_nonneg fun (r' : S.CodeIdx) _ ↦
          sq_nonneg ‖∑ v : S.ErrIdx, (S.kraus v * S.encodeIso) y r' * z (v, q)‖) |>.mp
        hre x (Finset.mem_univ _)
      have hr0 := Finset.sum_eq_zero_iff_of_nonneg (fun (r' : S.CodeIdx) _ ↦
        sq_nonneg ‖∑ v : S.ErrIdx, (S.kraus v * S.encodeIso) x r' * z (v, q)‖) |>.mp
        hx0 r (Finset.mem_univ _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hr0)
  ext ⟨u, q₁⟩
  simp only [Matrix.mulVec, dotProduct, aqecTotalMatrix_apply, Fintype.sum_prod_type,
    Pi.zero_apply]
  have htr : ∀ v : S.ErrIdx, ∀ q₂ : S.CodeIdx,
      (S.encodeIsoᴴ * (S.kraus u)ᴴ * S.kraus v * S.encodeIso) q₁ q₂ =
        ∑ x : S.Q, star ((S.kraus u * S.encodeIso) x q₁) * (S.kraus v * S.encodeIso) x q₂ := by
    intro v q₂
    have hassoc : S.encodeIsoᴴ * (S.kraus u)ᴴ * S.kraus v * S.encodeIso =
        (S.kraus u * S.encodeIso)ᴴ * (S.kraus v * S.encodeIso) := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
  simp_rw [htr, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun q₂ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hcomb : (∑ v : S.ErrIdx,
      (S.codeDim : ℂ)⁻¹ * (star ((S.kraus u * S.encodeIso) x q₁) *
        (S.kraus v * S.encodeIso) x q₂) * z (v, q₂)) =
      (S.codeDim : ℂ)⁻¹ * star ((S.kraus u * S.encodeIso) x q₁) *
        ∑ v : S.ErrIdx, (S.kraus v * S.encodeIso) x q₂ * z (v, q₂) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hcomb, hdot q₂ x q₂, mul_zero]

/-! ### Section 5: AQEC Relative Entropy and Exact QEC Zero-Characterizations -/

/-- The AQEC relative entropy `S(Λ + B ‖ Λ) = Tr((Λ + B)(log(Λ + B) - log Λ))`
(Main Text Eq. 2). -/
def aqecRelativeEntropy : ℝ :=
  (Matrix.relativeEntropy S.aqecTotalMatrix S.aqecLambdaMatrix).toReal

/-- Definitional expansion of `QECSystem.aqecRelativeEntropy`. -/
theorem aqecRelativeEntropy_def :
    S.aqecRelativeEntropy =
      (Matrix.relativeEntropy S.aqecTotalMatrix S.aqecLambdaMatrix).toReal := by
  rfl

/-- Exact coercion identity `(S.aqecRelativeEntropy : EReal) = Matrix.relativeEntropy (Λ + B) Λ`.
-/
@[simp]
theorem coe_aqecRelativeEntropy :
    (S.aqecRelativeEntropy : EReal) =
      Matrix.relativeEntropy S.aqecTotalMatrix S.aqecLambdaMatrix := by
  rw [aqecRelativeEntropy_def, EReal.coe_toReal]
  · rw [ne_eq, Matrix.relativeEntropy_eq_top_iff, not_not]
    exact S.ker_aqecLambdaMatrix_le_ker_aqecTotalMatrix
  · have hnn := S.isDensityMatrix_aqecTotalMatrix.relativeEntropy_nonneg
      S.isDensityMatrix_aqecLambdaMatrix
    exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hnn)

/-- Nonnegativity `0 ≤ S(Λ + B ‖ Λ)` (Main Text Eq. 3). -/
@[simp]
theorem aqecRelativeEntropy_nonneg : 0 ≤ S.aqecRelativeEntropy := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_zero, S.coe_aqecRelativeEntropy]
  exact S.isDensityMatrix_aqecTotalMatrix.relativeEntropy_nonneg
    S.isDensityMatrix_aqecLambdaMatrix

/-- Density of AQEC relative entropy `s(Λ + B ‖ Λ) = S(Λ + B ‖ Λ) / log K`
(Main Text Theorem 1(3)). -/
def aqecRelativeEntropyDensity : ℝ :=
  S.aqecRelativeEntropy / Real.log S.codeDim

/-- Definitional expansion of `QECSystem.aqecRelativeEntropyDensity`. -/
theorem aqecRelativeEntropyDensity_def :
    S.aqecRelativeEntropyDensity = S.aqecRelativeEntropy / Real.log S.codeDim := by rfl

/-- Exact QEC zero-characterization: `S(Λ + B ‖ Λ) = 0` iff `B = 0` (Main Text p. 2). -/
theorem aqecRelativeEntropy_eq_zero_iff :
    S.aqecRelativeEntropy = 0 ↔ S.aqecBMatrix = 0 := by
  rw [← EReal.coe_eq_zero, S.coe_aqecRelativeEntropy,
    S.isDensityMatrix_aqecTotalMatrix.relativeEntropy_eq_zero_iff
      S.isDensityMatrix_aqecLambdaMatrix,
    ← sub_eq_zero, ← S.aqecBMatrix_def]

/-- Exact QEC zero-characterization in terms of projected Knill–Laflamme error operators:
`S(Λ + B ‖ Λ) = 0 ↔ ∀ u v, P Bᵤᵥ P = 0` (Main Text Eqs. 1–3). -/
theorem aqecRelativeEntropy_eq_zero_iff_forall_errorOp :
    S.aqecRelativeEntropy = 0 ↔
      ∀ u v : S.ErrIdx, S.codeProj * S.aqecErrorOp u v * S.codeProj = 0 := by
  rw [S.aqecRelativeEntropy_eq_zero_iff]
  refine ⟨fun hB u v ↦ ?_, fun herr ↦ ?_⟩
  · have hV : S.encodeIsoᴴ * S.aqecErrorOp u v * S.encodeIso = 0 := by
      ext q₁ q₂
      have hentry := congr_fun₂ hB (u, q₁) (v, q₂)
      rw [aqecBMatrix_apply, Matrix.zero_apply, mul_eq_zero] at hentry
      exact hentry.resolve_left (inv_ne_zero S.codeDim_complex_ne_zero)
    calc S.codeProj * S.aqecErrorOp u v * S.codeProj
        = S.encodeIso * (S.encodeIsoᴴ * S.aqecErrorOp u v * S.encodeIso) * S.encodeIsoᴴ := by
            rw [S.codeProj_def]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hV, Matrix.mul_zero, Matrix.zero_mul]
  · ext ⟨u, q₁⟩ ⟨v, q₂⟩
    rw [aqecBMatrix_apply, Matrix.zero_apply]
    have hV : S.encodeIsoᴴ * S.aqecErrorOp u v * S.encodeIso = 0 := by
      calc S.encodeIsoᴴ * S.aqecErrorOp u v * S.encodeIso
          = (S.encodeIsoᴴ * S.codeProj) * S.aqecErrorOp u v * (S.codeProj * S.encodeIso) := by
              rw [S.encodeIso_conjTranspose_mul_codeProj, S.codeProj_mul_encodeIso]
        _ = S.encodeIsoᴴ * (S.codeProj * S.aqecErrorOp u v * S.codeProj) * S.encodeIso := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [herr u v, Matrix.mul_zero, Matrix.zero_mul]
    rw [hV, Matrix.zero_apply, mul_zero]

end QECSystem

/-! ### Section 6: Intrinsic Error Threshold Predicates and Quantum Fano Function -/

/-- A family of QEC systems `{S_n}` is *below the intrinsic error threshold* when its AQEC
relative entropy converges to `0` as `n → ∞` (Main Text p. 2). -/
def IsBelowIntrinsicThreshold (fam : ℕ → QECSystem) : Prop :=
  Filter.Tendsto (fun n ↦ (fam n).aqecRelativeEntropy) Filter.atTop (nhds 0)

/-- Definitional expansion of `IsBelowIntrinsicThreshold`. -/
theorem isBelowIntrinsicThreshold_def (fam : ℕ → QECSystem) :
    IsBelowIntrinsicThreshold fam =
      Filter.Tendsto (fun n ↦ (fam n).aqecRelativeEntropy) Filter.atTop (nhds 0) := by
  rfl

/-- Logical equivalence unfolding `IsBelowIntrinsicThreshold`. -/
@[simp, grind =]
theorem isBelowIntrinsicThreshold_iff {fam : ℕ → QECSystem} :
    IsBelowIntrinsicThreshold fam ↔
      Filter.Tendsto (fun n ↦ (fam n).aqecRelativeEntropy) Filter.atTop (nhds 0) := by
  rfl

/-- A family of QEC systems `{S_n}` is *above the intrinsic error threshold* when its AQEC
relative entropy does not converge to `0` as `n → ∞` (Main Text p. 2). -/
def IsAboveIntrinsicThreshold (fam : ℕ → QECSystem) : Prop :=
  ¬ IsBelowIntrinsicThreshold fam

/-- Definitional expansion of `IsAboveIntrinsicThreshold`. -/
theorem isAboveIntrinsicThreshold_def (fam : ℕ → QECSystem) :
    IsAboveIntrinsicThreshold fam = ¬ IsBelowIntrinsicThreshold fam := by
  rfl

/-- Logical equivalence unfolding `IsAboveIntrinsicThreshold`. -/
@[simp, grind =]
theorem isAboveIntrinsicThreshold_iff {fam : ℕ → QECSystem} :
    IsAboveIntrinsicThreshold fam ↔
      ¬ Filter.Tendsto (fun n ↦ (fam n).aqecRelativeEntropy) Filter.atTop (nhds 0) := by
  rfl

/-- The quantum Fano / entropy-exchange upper-bound function
`h_K(x) = -x log x - (1 - x) log(1 - x) + x log(K² - 1)` (Main Text Eq. 6, SI Eq. S16). -/
def binaryQuantumFano (K : ℕ) (x : ℝ) : ℝ :=
  Real.negMulLog x + Real.negMulLog (1 - x) + x * Real.log ((K : ℝ) ^ 2 - 1)

/-- Definitional expansion of `binaryQuantumFano`. -/
theorem binaryQuantumFano_def (K : ℕ) (x : ℝ) :
    binaryQuantumFano K x =
      Real.negMulLog x + Real.negMulLog (1 - x) + x * Real.log ((K : ℝ) ^ 2 - 1) := by
  rfl

/-- Value of `binaryQuantumFano K` at `x = 0`. -/
@[simp]
theorem binaryQuantumFano_zero (K : ℕ) : binaryQuantumFano K 0 = 0 := by
  simp [binaryQuantumFano_def]

/-- Value of `binaryQuantumFano K` at `x = 1`. -/
@[simp]
theorem binaryQuantumFano_one (K : ℕ) : binaryQuantumFano K 1 = Real.log ((K : ℝ) ^ 2 - 1) := by
  simp [binaryQuantumFano_def]

/-- Nonnegativity `0 ≤ binaryQuantumFano K x` on `[0, 1]` for `2 ≤ K`. -/
theorem binaryQuantumFano_nonneg {K : ℕ} (hK : 2 ≤ K) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ binaryQuantumFano K x := by
  rw [binaryQuantumFano_def]
  have h1 : 0 ≤ Real.negMulLog x := Real.negMulLog_nonneg hx0 hx1
  have h2 : 0 ≤ Real.negMulLog (1 - x) := Real.negMulLog_nonneg (sub_nonneg.mpr hx1) (by linarith)
  have hK2 : (1 : ℝ) ≤ (K : ℝ) ^ 2 - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    nlinarith
  have h3 : 0 ≤ x * Real.log ((K : ℝ) ^ 2 - 1) := mul_nonneg hx0 (Real.log_nonneg hK2)
  linarith

/-- Continuity of `binaryQuantumFano K` on `ℝ`. -/
theorem continuous_binaryQuantumFano (K : ℕ) : Continuous (binaryQuantumFano K) := by
  have hfun : binaryQuantumFano K = fun x : ℝ ↦
      Real.negMulLog x + Real.negMulLog (1 - x) + x * Real.log ((K : ℝ) ^ 2 - 1) :=
    funext (binaryQuantumFano_def K)
  rw [hfun]
  exact (Real.continuous_negMulLog.add
    (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).add
    (continuous_id.mul continuous_const)

/-- Continuity at `0` gives `lim_{x → 0} binaryQuantumFano K x = 0`. -/
theorem tendsto_binaryQuantumFano_zero (K : ℕ) :
    Filter.Tendsto (binaryQuantumFano K) (nhds 0) (nhds 0) := by
  have h := ((continuous_binaryQuantumFano K).continuousAt (x := 0)).tendsto
  rwa [binaryQuantumFano_zero] at h

private lemma hasDerivAt_binaryQuantumFano (K : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (binaryQuantumFano K)
      (Real.log (1 - x) - Real.log x + Real.log ((K : ℝ) ^ 2 - 1)) x := by
  have hfun : binaryQuantumFano K = fun y : ℝ ↦
      Real.negMulLog y + Real.negMulLog (1 - y) + y * Real.log ((K : ℝ) ^ 2 - 1) :=
    funext (binaryQuantumFano_def K)
  rw [hfun]
  have hd1 : HasDerivAt (fun y : ℝ ↦ Real.negMulLog y) (-Real.log x - 1) x :=
    Real.hasDerivAt_negMulLog hx0.ne'
  have hd2 : HasDerivAt (fun y : ℝ ↦ Real.negMulLog (1 - y))
      ((-Real.log (1 - x) - 1) * (0 - 1)) x :=
    (Real.hasDerivAt_negMulLog (sub_ne_zero.mpr hx1.ne')).comp x
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
  have hd3 : HasDerivAt (fun y : ℝ ↦ y * Real.log ((K : ℝ) ^ 2 - 1))
      (1 * Real.log ((K : ℝ) ^ 2 - 1)) x :=
    (hasDerivAt_id x).mul_const (Real.log ((K : ℝ) ^ 2 - 1))
  have hd := (hd1.add hd2).add hd3
  have hd_eq : (-Real.log x - 1) + (-Real.log (1 - x) - 1) * (0 - 1) +
      1 * Real.log ((K : ℝ) ^ 2 - 1) =
      Real.log (1 - x) - Real.log x + Real.log ((K : ℝ) ^ 2 - 1) := by ring
  rwa [hd_eq] at hd

/-- `binaryQuantumFano K` is monotonically increasing on `[0, 1 - K⁻²]` for `2 ≤ K`. -/
theorem monotoneOn_binaryQuantumFano {K : ℕ} (hK : 2 ≤ K) :
    MonotoneOn (binaryQuantumFano K) (Set.Icc 0 (1 - ((K : ℝ) ^ 2)⁻¹)) := by
  have hK_real : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_sq_pos : 0 < (K : ℝ) ^ 2 := by positivity
  have hK_sub_pos : 0 < (K : ℝ) ^ 2 - 1 := by nlinarith
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (continuous_binaryQuantumFano K).continuousOn
    ?_ ?_
  · rw [interior_Icc]
    intro x hx
    have hx1 : x < 1 := lt_of_lt_of_le hx.2 (sub_le_self 1 (inv_nonneg.mpr hK_sq_pos.le))
    exact (hasDerivAt_binaryQuantumFano K hx.1 hx1).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    have hx1 : x < 1 := lt_of_lt_of_le hx.2 (sub_le_self 1 (inv_nonneg.mpr hK_sq_pos.le))
    rw [(hasDerivAt_binaryQuantumFano K hx.1 hx1).deriv]
    have hlog_add : Real.log (1 - x) + Real.log ((K : ℝ) ^ 2 - 1) =
        Real.log ((1 - x) * ((K : ℝ) ^ 2 - 1)) :=
      (Real.log_mul (sub_pos.mpr hx1).ne' hK_sub_pos.ne').symm
    have hle : x ≤ (1 - x) * ((K : ℝ) ^ 2 - 1) := by
      have hmul : x * (K : ℝ) ^ 2 < (1 - ((K : ℝ) ^ 2)⁻¹) * (K : ℝ) ^ 2 :=
        mul_lt_mul_of_pos_right hx.2 hK_sq_pos
      have hrhs : (1 - ((K : ℝ) ^ 2)⁻¹) * (K : ℝ) ^ 2 = (K : ℝ) ^ 2 - 1 := by
        rw [sub_mul, one_mul, inv_mul_cancel₀ hK_sq_pos.ne']
      linarith
    have hlog_le : Real.log x ≤ Real.log ((1 - x) * ((K : ℝ) ^ 2 - 1)) :=
      Real.log_le_log hx.1 hle
    linarith

/-- `binaryQuantumFano K` is monotonically decreasing on `[1 - K⁻², 1]` for `2 ≤ K`. -/
theorem antitoneOn_binaryQuantumFano {K : ℕ} (hK : 2 ≤ K) :
    AntitoneOn (binaryQuantumFano K) (Set.Icc (1 - ((K : ℝ) ^ 2)⁻¹) 1) := by
  have hK_real : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_sq_pos : 0 < (K : ℝ) ^ 2 := by positivity
  have hK_sub_pos : 0 < (K : ℝ) ^ 2 - 1 := by nlinarith
  have hinv_lt_one : ((K : ℝ) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (continuous_binaryQuantumFano K).continuousOn
    ?_ ?_
  · rw [interior_Icc]
    intro x hx
    have hx0 : 0 < x := lt_trans (sub_pos.mpr hinv_lt_one) hx.1
    exact (hasDerivAt_binaryQuantumFano K hx0 hx.2).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    have hx0 : 0 < x := lt_trans (sub_pos.mpr hinv_lt_one) hx.1
    rw [(hasDerivAt_binaryQuantumFano K hx0 hx.2).deriv]
    have hlog_add : Real.log (1 - x) + Real.log ((K : ℝ) ^ 2 - 1) =
        Real.log ((1 - x) * ((K : ℝ) ^ 2 - 1)) :=
      (Real.log_mul (sub_pos.mpr hx.2).ne' hK_sub_pos.ne').symm
    have hle : (1 - x) * ((K : ℝ) ^ 2 - 1) ≤ x := by
      have hmul : (1 - ((K : ℝ) ^ 2)⁻¹) * (K : ℝ) ^ 2 < x * (K : ℝ) ^ 2 :=
        mul_lt_mul_of_pos_right hx.1 hK_sq_pos
      have hlhs : (1 - ((K : ℝ) ^ 2)⁻¹) * (K : ℝ) ^ 2 = (K : ℝ) ^ 2 - 1 := by
        rw [sub_mul, one_mul, inv_mul_cancel₀ hK_sq_pos.ne']
      linarith
    have hlog_le : Real.log ((1 - x) * ((K : ℝ) ^ 2 - 1)) ≤ Real.log x :=
      Real.log_le_log (mul_pos (sub_pos.mpr hx.2) hK_sub_pos) hle
    linarith

end Papers.arxiv_2312_16991
