module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Crépeau, John Stuart,
   "Zero-Knowledge MIPs using Homomorphic Commitment Schemes", arXiv:2304.09784,
   https://arxiv.org/abs/2304.09784. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp

/-!
# Malicious Quantum Verifier and Perfect Zero-Knowledge Framework

Formalization of the two-prover, single-malicious-quantum-verifier interaction model used in the
perfect zero-knowledge proofs of Section 4 (`main.tex:415-511`) and Section 5 (`main.tex:767-886`)
of Claude Crépeau and John Stuart, *Zero-Knowledge MIPs using Homomorphic Commitment Schemes*
(`arXiv:2304.09784`).

Following `main.tex:420-428` and `main.tex:773-782`, a malicious quantum verifier $V^* = (V_1^*,
V_2^*)$ is modeled by two arbitrary finite-dimensional quantum instruments (Kraus families)
interacting sequentially with the two provers in either order (Case 1: P1 then P2; Case 2: P2 then
P1), maintaining classical query/response registers $Q_1, R_1, Q_2, R_2$ (with basis states
$D(x) := |x\rangle\langle x|$) alongside an arbitrary private quantum register $V$.

## Main definitions

* `Papers.arxiv_2304_09784.classicalState`: the classical basis density matrix
  $D(x) = |x\rangle\langle x|$.
* `Papers.arxiv_2304_09784.QuantumInstrument`: a finite-dimensional CPTP quantum instrument
  producing a classical outcome and a post-measurement quantum register.
* `Papers.arxiv_2304_09784.MaliciousQuantumVerifier`: an arbitrary two-round adaptive malicious
  quantum verifier $(V_1^*, V_2^*)$.
* `Papers.arxiv_2304_09784.twoRoundHonestView`: the final density matrix $\sigma_4$ of a
  malicious quantum verifier interacting with honest provers sharing uniform classical randomness.
* `Papers.arxiv_2304_09784.twoRoundSimView`: the final density matrix $\sigma_4'$ produced by a
  two-stage black-box simulator using only query access to $(V_1^*, V_2^*)$ and no prover witness.

## Main results

* `Papers.arxiv_2304_09784.isDensityMatrix_twoRoundHonestView` and
  `Papers.arxiv_2304_09784.isDensityMatrix_twoRoundSimView`: both honest and simulated final
  views are valid density matrices (`Cslib.Quantum.IsDensityMatrix`).
* `Papers.arxiv_2304_09784.twoRoundHonestView_eq_simView_of_equiv`: bijection criterion for
  exact density-matrix equality $\sigma_4 = \sigma_4'$ (perfect zero knowledge against arbitrary
  malicious quantum verifiers).
-/

public section

namespace Papers.arxiv_2304_09784

open Cslib.Quantum Finset Matrix
open scoped BigOperators Kronecker ComplexOrder

/-! ### Classical basis density matrices $D(x) = |x\rangle\langle x|$ -/

/-- The classical basis density matrix $D(x) := |x\rangle\langle x|$ (`main.tex:428`, `782`). -/
@[expose] noncomputable def classicalState {α : Type*} [DecidableEq α] (x : α) :
    Matrix α α ℂ :=
  Matrix.single x x (1 : ℂ)

/-- `classicalState x` equals `pureState (EuclideanSpace.single x 1)`. -/
theorem classicalState_eq_pureState {α : Type*} [DecidableEq α] (x : α) :
    classicalState x = pureState (EuclideanSpace.single x (1 : ℂ)) := by
  ext i j
  simp only [classicalState, Matrix.single_apply, pureState_apply, EuclideanSpace.single]
  change (if x = i ∧ x = j then (1 : ℂ) else 0) =
    (Pi.single x (1 : ℂ) : α → ℂ) i * star ((Pi.single x (1 : ℂ) : α → ℂ) j)
  by_cases hi : i = x <;> by_cases hj : j = x
  · subst hi; subst hj; simp
  · subst hi; simp [hj, Ne.symm hj]
  · subst hj; simp [hi, Ne.symm hi]
  · simp [hi, hj, Ne.symm hi, Ne.symm hj]

/-- `classicalState x` is positive semidefinite. -/
theorem posSemidef_classicalState {α : Type*} [DecidableEq α] (x : α) :
    (classicalState x).PosSemidef := by
  rw [classicalState_eq_pureState]
  exact posSemidef_pureState _

/-- `classicalState x` has trace `1`. -/
@[simp]
theorem trace_classicalState {α : Type*} [Fintype α] [DecidableEq α] (x : α) :
    (classicalState x).trace = 1 := by
  simp [classicalState, Matrix.trace_single_eq_same]

/-- `classicalState x` is a density matrix (`Cslib.Quantum.IsDensityMatrix`). -/
theorem isDensityMatrix_classicalState {α : Type*} [Fintype α] [DecidableEq α] (x : α) :
    IsDensityMatrix (classicalState x) :=
  ⟨posSemidef_classicalState x, trace_classicalState x⟩

/-! ### Quantum instruments and adaptive malicious quantum verifiers -/

/-- A finite-dimensional quantum instrument mapping a quantum state on `ℂ^{ιIn}` to a classical
message `q : Q` together with an updated quantum state on `ℂ^{ιOut}`, specified by Kraus operators
`kraus q k` satisfying `∑ q, ∑ k, (kraus q k)ᴴ * kraus q k = 1`. -/
@[ext]
structure QuantumInstrument (Q ιIn ιOut κ : Type*)
    [Fintype Q] [Fintype ιIn] [DecidableEq ιIn] [Fintype ιOut] [Fintype κ] where
  /-- Kraus operators `K_{q, k}` associated to classical outcome `q` and Kraus index `k`. -/
  kraus : Q → κ → Matrix ιOut ιIn ℂ
  /-- Trace-preservation (completeness) relation `∑ q, ∑ k, K_{q,k}ᴴ K_{q,k} = 1`. -/
  complete : ∑ q : Q, ∑ k : κ, (kraus q k)ᴴ * kraus q k = 1

namespace QuantumInstrument

variable {Q ιIn ιOut κ : Type*}
  [Fintype Q] [Fintype ιIn] [DecidableEq ιIn] [Fintype ιOut] [Fintype κ]

/-- The unnormalized post-measurement quantum state `∑ k, K_{q,k} ρ K_{q,k}ᴴ` on classical outcome
`q`, representing `p_q • ρ(q)_V` in `main.tex:437, 449, 791, 804`. -/
noncomputable def branch (I : QuantumInstrument Q ιIn ιOut κ) (ρ : Matrix ιIn ιIn ℂ) (q : Q) :
    Matrix ιOut ιOut ℂ :=
  ∑ k : κ, I.kraus q k * ρ * (I.kraus q k)ᴴ

/-- The full classical-quantum output state `∑ q, D(q) ⊗ branch ρ q` of the instrument. -/
noncomputable def apply [DecidableEq Q] (I : QuantumInstrument Q ιIn ιOut κ)
    (ρ : Matrix ιIn ιIn ℂ) : Matrix (Q × ιOut) (Q × ιOut) ℂ :=
  ∑ q : Q, classicalState q ⊗ₖ I.branch ρ q

/-- Each post-measurement branch of a positive semidefinite matrix is positive semidefinite. -/
theorem posSemidef_branch (I : QuantumInstrument Q ιIn ιOut κ) {ρ : Matrix ιIn ιIn ℂ}
    (hρ : ρ.PosSemidef) (q : Q) : (I.branch ρ q).PosSemidef :=
  posSemidef_sum _ fun k _ => hρ.mul_mul_conjTranspose_same (I.kraus q k)

/-- The branch traces sum to the input trace (trace preservation). -/
theorem sum_trace_branch (I : QuantumInstrument Q ιIn ιOut κ) (ρ : Matrix ιIn ιIn ℂ) :
    ∑ q : Q, (I.branch ρ q).trace = ρ.trace := by
  have hterm (q : Q) (k : κ) :
      (I.kraus q k * ρ * (I.kraus q k)ᴴ).trace = ((I.kraus q k)ᴴ * I.kraus q k * ρ).trace := by
    rw [Matrix.trace_mul_cycle]
  simp only [branch, Matrix.trace_sum]
  simp_rw [hterm, ← Matrix.trace_sum, ← Finset.sum_mul]
  rw [I.complete, Matrix.one_mul]

/-- A quantum instrument maps every density matrix to a classical-quantum density matrix. -/
theorem isDensityMatrix_apply [DecidableEq Q] (I : QuantumInstrument Q ιIn ιOut κ)
    {ρ : Matrix ιIn ιIn ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (I.apply ρ) := by
  refine ⟨posSemidef_sum _ fun q _ =>
    (posSemidef_classicalState q).kronecker (I.posSemidef_branch hρ.posSemidef q), ?_⟩
  simp only [apply, Matrix.trace_sum, Matrix.trace_kronecker, trace_classicalState, one_mul,
    I.sum_trace_branch, hρ.trace_eq_one]

/-- Construct a deterministic classical-output unitary instrument from a fixed query `q₀` and a
unitary `U ∈ unitaryGroup ι ℂ` (used for concrete verifier instantiations). -/
noncomputable def ofUnitary [DecidableEq Q] (q₀ : Q) (U : Matrix ιIn ιIn ℂ)
    (hU : U ∈ unitaryGroup ιIn ℂ) : QuantumInstrument Q ιIn ιIn Unit where
  kraus q _ := if q = q₀ then U else 0
  complete := by
    rw [Finset.sum_eq_single q₀]
    · simp only [Fintype.sum_unique, ↓reduceIte]
      exact (mem_unitaryGroup_iff').mp hU
    · intro q _ hq
      simp [hq]
    · intro h
      exact absurd (mem_univ q₀) h

end QuantumInstrument

/-- A two-round adaptive malicious quantum verifier $V^* = (V_1^*, V_2^*)$ querying one prover
with `Q₁` (receiving `R₁`) and then the other prover with `Q₂` (receiving `R₂`), with private
quantum registers of arbitrary finite dimensions `ι₀, ι₁, ι₂` (`main.tex:420, 773`). -/
structure MaliciousQuantumVerifier (Q₁ R₁ Q₂ R₂ ι₀ ι₁ ι₂ κ₁ κ₂ : Type*)
    [Fintype Q₁] [Fintype Q₂] [Fintype ι₀] [DecidableEq ι₀]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂] where
  /-- First-round quantum circuit $V_1^*$ producing query `q₁ : Q₁` and updated state on `ι₁`. -/
  first : QuantumInstrument Q₁ ι₀ ι₁ κ₁
  /-- Adaptive second-round quantum circuit $V_2^*$ depending on `(q₁, r₁)` and producing `q₂ : Q₂`
  and updated state on `ι₂`. -/
  second : Q₁ → R₁ → QuantumInstrument Q₂ ι₁ ι₂ κ₂

/-! ### Honest-prover and black-box simulated views -/

section Views

variable {Q₁ R₁ Q₂ R₂ ι₀ ι₁ ι₂ κ₁ κ₂ : Type*}
  [Fintype Q₁] [DecidableEq Q₁] [DecidableEq R₁]
  [Fintype Q₂] [DecidableEq Q₂] [DecidableEq R₂]
  [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
  [Fintype κ₁] [Fintype κ₂]

/-- The final classical-quantum view $\sigma_4$ of a malicious quantum verifier `V` interacting
sequentially with two honest provers sharing uniform randomness `ω : Ω`, answering `resp₁ ω q₁`
in round 1 and `resp₂ ω q₁ q₂` in round 2 (`main.tex:454-456`, `main.tex:810-812`). -/
noncomputable def twoRoundHonestView {Ω : Type*} [Fintype Ω]
    (V : MaliciousQuantumVerifier Q₁ R₁ Q₂ R₂ ι₀ ι₁ ι₂ κ₁ κ₂)
    (ρV : Matrix ι₀ ι₀ ℂ)
    (resp₁ : Ω → Q₁ → R₁) (resp₂ : Ω → Q₁ → Q₂ → R₂) :
    Matrix (((R₁ × Q₁) × (Q₂ × R₂)) × ι₂) (((R₁ × Q₁) × (Q₂ × R₂)) × ι₂) ℂ :=
  ((Fintype.card Ω : ℂ))⁻¹ •
    ∑ ω : Ω, ∑ q₁ : Q₁, ∑ q₂ : Q₂,
      ((classicalState (resp₁ ω q₁) ⊗ₖ classicalState q₁) ⊗ₖ
        (classicalState q₂ ⊗ₖ classicalState (resp₂ ω q₁ q₂))) ⊗ₖ
        (V.second q₁ (resp₁ ω q₁)).branch (V.first.branch ρV q₁) q₂

/-- The final classical-quantum view $\sigma_4'$ produced by a two-stage black-box simulator using
only query access to `V` and initial state `ρV`, sampling round-1 randomness `ω₁ : Ω₁ q₁` to answer
`simR₁ q₁ ω₁`, querying `V.second`, and sampling round-2 randomness `ω₂ : Ω₂ q₁` to answer
`simR₂ q₁ q₂ ω₁ ω₂` (`main.tex:501-503`, `main.tex:878-880`). -/
noncomputable def twoRoundSimView
    (Ω₁ Ω₂ : Q₁ → Type*) [∀ q₁, Fintype (Ω₁ q₁)]
    [∀ q₁, Fintype (Ω₂ q₁)]
    (V : MaliciousQuantumVerifier Q₁ R₁ Q₂ R₂ ι₀ ι₁ ι₂ κ₁ κ₂)
    (ρV : Matrix ι₀ ι₀ ℂ)
    (simR₁ : ∀ q₁ : Q₁, Ω₁ q₁ → R₁)
    (simR₂ : ∀ q₁ : Q₁, Q₂ → Ω₁ q₁ → Ω₂ q₁ → R₂) :
    Matrix (((R₁ × Q₁) × (Q₂ × R₂)) × ι₂) (((R₁ × Q₁) × (Q₂ × R₂)) × ι₂) ℂ :=
  ∑ q₁ : Q₁, ((Fintype.card (Ω₁ q₁) : ℂ) * (Fintype.card (Ω₂ q₁) : ℂ))⁻¹ •
    ∑ ω₁ : Ω₁ q₁, ∑ q₂ : Q₂, ∑ ω₂ : Ω₂ q₁,
      ((classicalState (simR₁ q₁ ω₁) ⊗ₖ classicalState q₁) ⊗ₖ
        (classicalState q₂ ⊗ₖ classicalState (simR₂ q₁ q₂ ω₁ ω₂))) ⊗ₖ
        (V.second q₁ (simR₁ q₁ ω₁)).branch (V.first.branch ρV q₁) q₂

/-- The honest-prover final view is a valid density matrix whenever the verifier's initial state
`ρV` is a density matrix. -/
theorem isDensityMatrix_twoRoundHonestView [Fintype R₁] [Fintype R₂] {Ω : Type*} [Fintype Ω]
    [Nonempty Ω]
    (V : MaliciousQuantumVerifier Q₁ R₁ Q₂ R₂ ι₀ ι₁ ι₂ κ₁ κ₂)
    {ρV : Matrix ι₀ ι₀ ℂ} (hρV : IsDensityMatrix ρV)
    (resp₁ : Ω → Q₁ → R₁) (resp₂ : Ω → Q₁ → Q₂ → R₂) :
    IsDensityMatrix (twoRoundHonestView V ρV resp₁ resp₂) := by
  have hcard : (Fintype.card Ω : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hinv_real : ((Fintype.card Ω : ℂ))⁻¹ = ((((Fintype.card Ω : ℝ)⁻¹ : ℝ) : ℂ)) := by
    push_cast; rfl
  constructor
  · rw [twoRoundHonestView, hinv_real]
    have hsmul :
        ((((Fintype.card Ω : ℝ)⁻¹ : ℝ) : ℂ)) •
          ∑ ω : Ω, ∑ q₁ : Q₁, ∑ q₂ : Q₂,
            ((classicalState (resp₁ ω q₁) ⊗ₖ classicalState q₁) ⊗ₖ
              (classicalState q₂ ⊗ₖ classicalState (resp₂ ω q₁ q₂))) ⊗ₖ
              (V.second q₁ (resp₁ ω q₁)).branch (V.first.branch ρV q₁) q₂ =
        ((Fintype.card Ω : ℝ)⁻¹) •
          ∑ ω : Ω, ∑ q₁ : Q₁, ∑ q₂ : Q₂,
            ((classicalState (resp₁ ω q₁) ⊗ₖ classicalState q₁) ⊗ₖ
              (classicalState q₂ ⊗ₖ classicalState (resp₂ ω q₁ q₂))) ⊗ₖ
              (V.second q₁ (resp₁ ω q₁)).branch (V.first.branch ρV q₁) q₂ := rfl
    rw [hsmul]
    refine PosSemidef.smul ?_ (by positivity)
    exact posSemidef_sum _ fun ω _ => posSemidef_sum _ fun q₁ _ => posSemidef_sum _ fun q₂ _ =>
      (((posSemidef_classicalState _).kronecker (posSemidef_classicalState _)).kronecker
        ((posSemidef_classicalState _).kronecker (posSemidef_classicalState _))).kronecker
        ((V.second q₁ (resp₁ ω q₁)).posSemidef_branch
          (V.first.posSemidef_branch hρV.posSemidef q₁) q₂)
  · simp only [twoRoundHonestView, Matrix.trace_smul, Matrix.trace_sum, Matrix.trace_kronecker,
      trace_classicalState, one_mul, QuantumInstrument.sum_trace_branch, hρV.trace_eq_one,
      Finset.sum_const, card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact inv_mul_cancel₀ hcard

/-- The black-box simulated final view is a valid density matrix whenever the verifier's initial
state `ρV` is a density matrix. -/
theorem isDensityMatrix_twoRoundSimView [Fintype R₁] [Fintype R₂]
    (Ω₁ Ω₂ : Q₁ → Type*) [∀ q₁, Fintype (Ω₁ q₁)] [∀ q₁, Nonempty (Ω₁ q₁)]
    [∀ q₁, Fintype (Ω₂ q₁)] [∀ q₁, Nonempty (Ω₂ q₁)]
    (V : MaliciousQuantumVerifier Q₁ R₁ Q₂ R₂ ι₀ ι₁ ι₂ κ₁ κ₂)
    {ρV : Matrix ι₀ ι₀ ℂ} (hρV : IsDensityMatrix ρV)
    (simR₁ : ∀ q₁ : Q₁, Ω₁ q₁ → R₁)
    (simR₂ : ∀ q₁ : Q₁, Q₂ → Ω₁ q₁ → Ω₂ q₁ → R₂) :
    IsDensityMatrix (twoRoundSimView Ω₁ Ω₂ V ρV simR₁ simR₂) := by
  constructor
  · refine posSemidef_sum _ fun q₁ _ => ?_
    have hinv :
        ((Fintype.card (Ω₁ q₁) : ℂ) * (Fintype.card (Ω₂ q₁) : ℂ))⁻¹ =
          ((((Fintype.card (Ω₁ q₁) : ℝ) * (Fintype.card (Ω₂ q₁) : ℝ))⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hinv]
    have hsmul :
        ((((Fintype.card (Ω₁ q₁) : ℝ) * (Fintype.card (Ω₂ q₁) : ℝ))⁻¹ : ℝ) : ℂ) •
          ∑ ω₁ : Ω₁ q₁, ∑ q₂ : Q₂, ∑ ω₂ : Ω₂ q₁,
            ((classicalState (simR₁ q₁ ω₁) ⊗ₖ classicalState q₁) ⊗ₖ
              (classicalState q₂ ⊗ₖ classicalState (simR₂ q₁ q₂ ω₁ ω₂))) ⊗ₖ
              (V.second q₁ (simR₁ q₁ ω₁)).branch (V.first.branch ρV q₁) q₂ =
        ((Fintype.card (Ω₁ q₁) : ℝ) * (Fintype.card (Ω₂ q₁) : ℝ))⁻¹ •
          ∑ ω₁ : Ω₁ q₁, ∑ q₂ : Q₂, ∑ ω₂ : Ω₂ q₁,
            ((classicalState (simR₁ q₁ ω₁) ⊗ₖ classicalState q₁) ⊗ₖ
              (classicalState q₂ ⊗ₖ classicalState (simR₂ q₁ q₂ ω₁ ω₂))) ⊗ₖ
              (V.second q₁ (simR₁ q₁ ω₁)).branch (V.first.branch ρV q₁) q₂ := rfl
    rw [hsmul]
    refine PosSemidef.smul ?_ (by positivity)
    exact posSemidef_sum _ fun ω₁ _ => posSemidef_sum _ fun q₂ _ => posSemidef_sum _ fun ω₂ _ =>
      (((posSemidef_classicalState _).kronecker (posSemidef_classicalState _)).kronecker
        ((posSemidef_classicalState _).kronecker (posSemidef_classicalState _))).kronecker
        ((V.second q₁ (simR₁ q₁ ω₁)).posSemidef_branch
          (V.first.posSemidef_branch hρV.posSemidef q₁) q₂)
  · simp only [twoRoundSimView, Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_kronecker,
      trace_classicalState, one_mul, Finset.sum_const, card_univ, nsmul_eq_mul, smul_eq_mul]
    have hq1 (q₁ : Q₁) :
        ((Fintype.card (Ω₁ q₁) : ℂ) * (Fintype.card (Ω₂ q₁) : ℂ))⁻¹ *
          ∑ ω₁ : Ω₁ q₁, ∑ q₂ : Q₂,
            (Fintype.card (Ω₂ q₁) : ℂ) *
              ((V.second q₁ (simR₁ q₁ ω₁)).branch (V.first.branch ρV q₁) q₂).trace =
          (V.first.branch ρV q₁).trace := by
      have h1 : (Fintype.card (Ω₁ q₁) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have h2 : (Fintype.card (Ω₂ q₁) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp_rw [← Finset.mul_sum, QuantumInstrument.sum_trace_branch, Finset.sum_const, card_univ,
        nsmul_eq_mul]
      field_simp [h1, h2]
    simp_rw [hq1, V.first.sum_trace_branch, hρV.trace_eq_one]

/-- **Perfect Zero-Knowledge Bijection Principle**: if for every query pair `(q₁, q₂)` there is a
bijection `e q₁ q₂ : Ω ≃ Ω₁ q₁ × Ω₂ q₁` matching both prover responses with the simulator's
responses, then the honest final view $\sigma_4$ and simulated final view $\sigma_4'$ are
identically equal as density matrices for every verifier `V` and every initial state `ρV`. -/
theorem twoRoundHonestView_eq_simView_of_equiv {Ω : Type*} [Fintype Ω]
    (Ω₁ Ω₂ : Q₁ → Type*) [∀ q₁, Fintype (Ω₁ q₁)]
    [∀ q₁, Fintype (Ω₂ q₁)]
    (V : MaliciousQuantumVerifier Q₁ R₁ Q₂ R₂ ι₀ ι₁ ι₂ κ₁ κ₂)
    (ρV : Matrix ι₀ ι₀ ℂ)
    (resp₁ : Ω → Q₁ → R₁) (resp₂ : Ω → Q₁ → Q₂ → R₂)
    (simR₁ : ∀ q₁ : Q₁, Ω₁ q₁ → R₁)
    (simR₂ : ∀ q₁ : Q₁, Q₂ → Ω₁ q₁ → Ω₂ q₁ → R₂)
    (e : ∀ (q₁ : Q₁) (_q₂ : Q₂), Ω ≃ Ω₁ q₁ × Ω₂ q₁)
    (h1 : ∀ q₁ q₂ ω, resp₁ ω q₁ = simR₁ q₁ (e q₁ q₂ ω).1)
    (h2 : ∀ q₁ q₂ ω, resp₂ ω q₁ q₂ = simR₂ q₁ q₂ (e q₁ q₂ ω).1 (e q₁ q₂ ω).2) :
    twoRoundHonestView V ρV resp₁ resp₂ = twoRoundSimView Ω₁ Ω₂ V ρV simR₁ simR₂ := by
  unfold twoRoundHonestView twoRoundSimView
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q₁ _ => ?_
  by_cases hQ2 : Nonempty Q₂
  · obtain ⟨q₂₀⟩ := hQ2
    have hcard' : (Fintype.card Ω : ℂ) =
        (Fintype.card (Ω₁ q₁) : ℂ) * (Fintype.card (Ω₂ q₁) : ℂ) := by
      have hc := Fintype.card_congr (e q₁ q₂₀)
      rw [Fintype.card_prod] at hc
      exact_mod_cast hc
    rw [hcard']
    congr 1
    rw [Finset.sum_comm]
    have hinner (q₂ : Q₂) :
        ∑ ω : Ω,
          ((classicalState (resp₁ ω q₁) ⊗ₖ classicalState q₁) ⊗ₖ
            (classicalState q₂ ⊗ₖ classicalState (resp₂ ω q₁ q₂))) ⊗ₖ
            (V.second q₁ (resp₁ ω q₁)).branch (V.first.branch ρV q₁) q₂ =
        ∑ ω₁ : Ω₁ q₁, ∑ ω₂ : Ω₂ q₁,
          ((classicalState (simR₁ q₁ ω₁) ⊗ₖ classicalState q₁) ⊗ₖ
            (classicalState q₂ ⊗ₖ classicalState (simR₂ q₁ q₂ ω₁ ω₂))) ⊗ₖ
            (V.second q₁ (simR₁ q₁ ω₁)).branch (V.first.branch ρV q₁) q₂ := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (e q₁ q₂) _ _ fun ω => ?_
      rw [h1 q₁ q₂ ω, h2 q₁ q₂ ω]
    simp_rw [hinner]
    exact Finset.sum_comm
  · rw [not_nonempty_iff] at hQ2
    simp

end Views

end Papers.arxiv_2304_09784
