module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao-Ting Lin, "A Note on Quantum Phase
   Estimation", arXiv:2304.02241, https://arxiv.org/abs/2304.02241. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Measurement.Readout
public import CslibFrontier.Foundations.Quantum.Register
public import Papers.arxiv_2304_02241.Fourier
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions for Oracle-Aided Quantum Phase Estimation and Phase Distinguishing

This module formalizes the core definitions of Yao-Ting Lin, *A Note on Quantum Phase
Estimation* (`arXiv:2304.02241`, Section 2.2):

* **Controlled unitary (`main.tex:882`)**: `controlledUnitary U` implementing
  `c-U = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U` on `Bool × τ`, extended to the algorithm register
  `(Bool × τ) × ω` via `Cslib.Quantum.onFirst`.
* **Definition 2.2 (`main.tex:870-880`)**: `OracleQuantumAlgorithm τ ω O q` specifying `q + 1`
  interleaved unitaries `A₀, …, A_q` and a classical computational-basis readout `readout`,
  together with `evalAt` and `finalState` computing `A_q O ⋯ A_1 O A_0 |φ₀⟩`.
* **Definition 2.3 (`def:PE`, `main.tex:883-892`)**: `IsPhaseEigenstate` and `EstimatesPhase`
  for the worst-case phase estimation problem.
* **Definition 2.4 (`main.tex:899-909`)**: `IsSupportedOnEigenstate`, `avgEstProb`, and
  `AvgEstimatesPhase` for the average-input phase estimation problem.
* **Definition 2.5 (`def:PD`, `main.tex:913-937`)**: `phaseUnitary N u hu y` implementing
  `U_y = ω_N^y |u⟩⟨u| + ∑_{i ≥ 2} |e_i⟩⟨e_i| = I + (ω_N^y - 1) |u⟩⟨u|`, `uniformPhaseDist`,
  `pdSuccessProb`, and `SolvesPD`.
* **Definition 2.8 (`main.tex:948-957`)**: `coherentOracle`, `coherentPowerOracle`,
  `purifiedInitState`, `purifiedFinalState`, and the exact equivalence `pdSuccessProb_eq_purified`
  between the standard and purified views of `PD_N`.

## Main definitions

* `Papers.arxiv_2304_02241.applyUnitary`
* `Papers.arxiv_2304_02241.controlledUnitary`
* `Papers.arxiv_2304_02241.OracleQuantumAlgorithm`
* `Papers.arxiv_2304_02241.IsPhaseEigenstate`
* `Papers.arxiv_2304_02241.EstimatesPhase`
* `Papers.arxiv_2304_02241.AvgEstimatesPhase`
* `Papers.arxiv_2304_02241.phaseUnitary`
* `Papers.arxiv_2304_02241.SolvesPD`
* `Papers.arxiv_2304_02241.coherentOracle`
* `Papers.arxiv_2304_02241.purifiedFinalState`

## Main results

* `Papers.arxiv_2304_02241.controlledUnitary_eq_proj_add`: `c-U = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U`.
* `Papers.arxiv_2304_02241.IsPhaseEigenstate.phase_unique`: uniqueness of `θ ∈ [0, 1)`.
* `Papers.arxiv_2304_02241.phaseUnitary_eq_eigenbasis_sum`: orthonormal eigenbasis formula.
* `Papers.arxiv_2304_02241.pdSuccessProb_eq_purified`: equivalence of standard and purified
  views of `PD_N`.
-/

public section

namespace Papers.arxiv_2304_02241

open Matrix Finset Cslib.Quantum
open scoped Real Kronecker

section UnitaryAction

variable {ι κ : Type*}

/-- Apply a unitary matrix `U ∈ U(ι)` to a state vector `ψ ∈ ℂ^ι`. -/
noncomputable def applyUnitary [Fintype ι] [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ)
    (ψ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 ((U : Matrix ι ι ℂ) *ᵥ ψ.ofLp)

/-- Coordinate formula for `applyUnitary`. -/
theorem applyUnitary_apply [Fintype ι] [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ)
    (ψ : EuclideanSpace ℂ ι) (i : ι) :
    (applyUnitary U ψ).ofLp i = ((U : Matrix ι ι ℂ) *ᵥ ψ.ofLp) i := by
  rfl

/-- `applyUnitary` is additive. -/
theorem applyUnitary_add [Fintype ι] [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ)
    (ψ φ : EuclideanSpace ℂ ι) :
    applyUnitary U (ψ + φ) = applyUnitary U ψ + applyUnitary U φ := by
  ext i
  simp [applyUnitary_apply, mulVec_add]

/-- `applyUnitary` is `ℂ`-homogeneous. -/
theorem applyUnitary_smul [Fintype ι] [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ)
    (c : ℂ) (ψ : EuclideanSpace ℂ ι) :
    applyUnitary U (c • ψ) = c • applyUnitary U ψ := by
  ext i
  simp [applyUnitary_apply, mulVec_smul]

/-- `applyUnitary` distributes over finite sums. -/
theorem applyUnitary_sum [Fintype ι] [DecidableEq ι] {α : Type*} (s : Finset α)
    (U : Matrix.unitaryGroup ι ℂ) (f : α → EuclideanSpace ℂ ι) :
    applyUnitary U (∑ a ∈ s, f a) = ∑ a ∈ s, applyUnitary U (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext i
    simp [applyUnitary_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, applyUnitary_add, ih]

/-- Applying the identity unitary leaves any state unchanged. -/
@[simp]
theorem applyUnitary_one [Fintype ι] [DecidableEq ι] (ψ : EuclideanSpace ℂ ι) :
    applyUnitary (1 : Matrix.unitaryGroup ι ℂ) ψ = ψ := by
  ext i
  simp [applyUnitary_apply]

/-- Composition of unitary actions equals matrix multiplication. -/
theorem applyUnitary_mul [Fintype ι] [DecidableEq ι] (U V : Matrix.unitaryGroup ι ℂ)
    (ψ : EuclideanSpace ℂ ι) :
    applyUnitary (U * V) ψ = applyUnitary U (applyUnitary V ψ) := by
  ext i
  rw [applyUnitary_apply, applyUnitary_apply, Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
  rfl

/-- Unitary operators preserve Euclidean norms. -/
theorem norm_applyUnitary [Fintype ι] [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ)
    (ψ : EuclideanSpace ℂ ι) :
    ‖applyUnitary U ψ‖ = ‖ψ‖ := by
  have hU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  exact Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self hU ψ

/-- Action of `U ⊗ I` (`Cslib.Quantum.onFirst U`) on a product state `ψ ⊗ φ`. -/
theorem applyUnitary_onFirst_prodState [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (U : Matrix.unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ) :
    applyUnitary (Cslib.Quantum.onFirst (κ := κ) U) (prodState ψ φ) =
      prodState (applyUnitary U ψ) φ := by
  ext ⟨i, k⟩
  rw [applyUnitary_apply, Cslib.Quantum.coe_onFirst, Matrix.kronecker_one_mulVec_apply]
  simp only [prodState_apply, applyUnitary_apply, mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Action of `I ⊗ V` (`Cslib.Quantum.onSecond V`) on a product state `ψ ⊗ φ`. -/
theorem applyUnitary_onSecond_prodState [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (V : Matrix.unitaryGroup κ ℂ) (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ) :
    applyUnitary (Cslib.Quantum.onSecond (ι := ι) V) (prodState ψ φ) =
      prodState ψ (applyUnitary V φ) := by
  ext ⟨i, k⟩
  rw [applyUnitary_apply, Cslib.Quantum.coe_onSecond, Matrix.one_kronecker_mulVec_apply]
  simp only [prodState_apply, applyUnitary_apply, mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Coordinate formula for `Cslib.Quantum.onFirst U` acting on an arbitrary bipartite state. -/
theorem applyUnitary_onFirst_apply [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (U : Matrix.unitaryGroup ι ℂ) (Ψ : EuclideanSpace ℂ (ι × κ)) (i : ι) (k : κ) :
    (applyUnitary (Cslib.Quantum.onFirst (κ := κ) U) Ψ).ofLp (i, k) =
      ((U : Matrix ι ι ℂ) *ᵥ fun j => Ψ.ofLp (j, k)) i := by
  rw [applyUnitary_apply, Cslib.Quantum.coe_onFirst, Matrix.kronecker_one_mulVec_apply]

end UnitaryAction

section ControlledUnitary

variable {τ : Type*} [Fintype τ] [DecidableEq τ]

/-- Underlying matrix of the controlled unitary `c-U = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U` on `Bool × τ`. -/
private def controlledMatrix (U : Matrix τ τ ℂ) : Matrix (Bool × τ) (Bool × τ) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then
      if p.1 then U p.2 q.2 else if p.2 = q.2 then 1 else 0
    else 0

private theorem controlledMatrix_mem_unitaryGroup (U : Matrix.unitaryGroup τ ℂ) :
    controlledMatrix (U : Matrix τ τ ℂ) ∈ Matrix.unitaryGroup (Bool × τ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hU : (U : Matrix τ τ ℂ) * star (U : Matrix τ τ ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  ext ⟨b₁, t₁⟩ ⟨b₂, t₂⟩
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [controlledMatrix, Matrix.star_apply, Matrix.of_apply, Prod.mk.injEq]
  cases b₁ <;> cases b₂
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, star_zero, Finset.sum_const_zero,
      zero_add, true_and]
    rw [Finset.sum_eq_single t₁ (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
    by_cases h : t₁ = t₂ <;> simp [h, eq_comm]
  · simp
  · simp
  · simp only [Bool.true_eq_false, ↓reduceIte, zero_mul, star_zero, Finset.sum_const_zero,
      add_zero, true_and]
    have h1 := congrFun (congrFun hU t₁) t₂
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    simpa [Matrix.star_apply] using h1

/-- The controlled unitary `c-U = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U` on `Bool × τ` (`main.tex:882`). -/
noncomputable def controlledUnitary (U : Matrix.unitaryGroup τ ℂ) :
    Matrix.unitaryGroup (Bool × τ) ℂ :=
  ⟨controlledMatrix (U : Matrix τ τ ℂ), controlledMatrix_mem_unitaryGroup U⟩

/-- Entry of `controlledUnitary U` when the control qubit is `false` (`|0⟩`). -/
theorem controlledUnitary_apply_false (U : Matrix.unitaryGroup τ ℂ) (t : τ) (b' : Bool) (t' : τ) :
    (controlledUnitary U : Matrix (Bool × τ) (Bool × τ) ℂ) (false, t) (b', t') =
      if b' = false ∧ t = t' then 1 else 0 := by
  cases b' <;> simp [controlledUnitary, controlledMatrix]

/-- Entry of `controlledUnitary U` when the control qubit is `true` (`|1⟩`). -/
theorem controlledUnitary_apply_true (U : Matrix.unitaryGroup τ ℂ) (t : τ) (b' : Bool) (t' : τ) :
    (controlledUnitary U : Matrix (Bool × τ) (Bool × τ) ℂ) (true, t) (b', t') =
      if b' = true then (U : Matrix τ τ ℂ) t t' else 0 := by
  cases b' <;> simp [controlledUnitary, controlledMatrix]

/-- Exact operator decomposition `c-U = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U` (`main.tex:882`). -/
theorem controlledUnitary_eq_proj_add (U : Matrix.unitaryGroup τ ℂ) :
    (controlledUnitary U : Matrix (Bool × τ) (Bool × τ) ℂ) =
      (Matrix.single false false (1 : ℂ)) ⊗ₖ (1 : Matrix τ τ ℂ) +
        (Matrix.single true true (1 : ℂ)) ⊗ₖ (U : Matrix τ τ ℂ) := by
  ext ⟨b₁, t₁⟩ ⟨b₂, t₂⟩
  cases b₁ <;> cases b₂ <;>
    simp [controlledUnitary, controlledMatrix, Matrix.single, Matrix.one_apply]

/-- `c-U` acts as the identity when the control qubit is `|0⟩`. -/
theorem applyUnitary_controlledUnitary_prodState_false (U : Matrix.unitaryGroup τ ℂ)
    (v : EuclideanSpace ℂ τ) :
    applyUnitary (controlledUnitary U) (prodState (ket false) v) = prodState (ket false) v := by
  ext ⟨b, t⟩
  rw [applyUnitary_apply, mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool]
  cases b
  · simp only [controlledUnitary_apply_false, Bool.true_eq_false, false_and, ↓reduceIte, zero_mul,
      Finset.sum_const_zero, zero_add, true_and, prodState_apply, ket_apply, one_mul]
    rw [Finset.sum_eq_single t (fun t' _ ht' => by simp [Ne.symm ht']) (by simp)]
    simp
  · simp [controlledUnitary_apply_true, prodState_apply, ket_apply]

/-- `c-U` acts as `U` on the target register when the control qubit is `|1⟩`. -/
theorem applyUnitary_controlledUnitary_prodState_true (U : Matrix.unitaryGroup τ ℂ)
    (v : EuclideanSpace ℂ τ) :
    applyUnitary (controlledUnitary U) (prodState (ket true) v) =
      prodState (ket true) (applyUnitary U v) := by
  ext ⟨b, t⟩
  rw [applyUnitary_apply, mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool]
  cases b
  · simp [controlledUnitary_apply_false, prodState_apply, ket_apply]
  · simp only [controlledUnitary_apply_true, ↓reduceIte, Bool.false_eq_true, zero_mul,
      Finset.sum_const_zero, add_zero, prodState_apply, ket_apply, one_mul, applyUnitary_apply,
      mulVec, dotProduct]

/-- `controlledUnitary` preserves the identity. -/
theorem controlledUnitary_one :
    controlledUnitary (1 : Matrix.unitaryGroup τ ℂ) = 1 := by
  ext ⟨b₁, t₁⟩ ⟨b₂, t₂⟩
  cases b₁ <;> cases b₂ <;> simp [controlledUnitary, controlledMatrix, Matrix.one_apply]

/-- `controlledUnitary` preserves unitary multiplication. -/
theorem controlledUnitary_mul (U V : Matrix.unitaryGroup τ ℂ) :
    controlledUnitary (U * V) = controlledUnitary U * controlledUnitary V := by
  apply Subtype.ext
  ext ⟨b₁, t₁⟩ ⟨b₂, t₂⟩
  simp only [Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  cases b₁ <;> cases b₂
  · simp only [controlledUnitary_apply_false, Bool.true_eq_false, false_and, ↓reduceIte, zero_mul,
      Finset.sum_const_zero, zero_add, true_and, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single t₁ (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
    simp
  · simp [controlledUnitary_apply_false, controlledUnitary_apply_true]
  · simp [controlledUnitary_apply_false, controlledUnitary_apply_true]
  · simp [controlledUnitary_apply_true, Matrix.mul_apply]

end ControlledUnitary

section AlgorithmDefs

/-- The controlled-`U` oracle extended by the identity to the workspace register `ω`:
`c-U ⊗ I_ω` (`main.tex:882, 914`). -/
noncomputable def oracleOp {τ : Type*} (ω : Type*) [Fintype τ] [DecidableEq τ]
    [Fintype ω] [DecidableEq ω] (U : Matrix.unitaryGroup τ ℂ) :
    Matrix.unitaryGroup ((Bool × τ) × ω) ℂ :=
  Cslib.Quantum.onFirst (κ := ω) (controlledUnitary U)

/-- `oracleOp ω U` equals `Cslib.Quantum.onFirst (controlledUnitary U)`. -/
theorem oracleOp_eq_onFirst {τ : Type*} (ω : Type*) [Fintype τ] [DecidableEq τ]
    [Fintype ω] [DecidableEq ω] (U : Matrix.unitaryGroup τ ℂ) :
    oracleOp ω U = Cslib.Quantum.onFirst (κ := ω) (controlledUnitary U) := by
  rfl

/-- State after `k` oracle queries in a `q`-query algorithm:
`A_k O ⋯ A_1 O A_0 |φ₀⟩` (Definition 2.2, `main.tex:874`). -/
noncomputable def evalAt {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (A : Fin (q + 1) → Matrix.unitaryGroup ι ℂ) (O : Matrix.unitaryGroup ι ℂ)
    (φ₀ : EuclideanSpace ℂ ι) : (k : ℕ) → k ≤ q → EuclideanSpace ℂ ι
  | 0, _ => applyUnitary (A ⟨0, Nat.zero_lt_succ q⟩) φ₀
  | k + 1, hk =>
      applyUnitary (A ⟨k + 1, Nat.lt_succ_of_le hk⟩)
        (applyUnitary O (evalAt A O φ₀ k (Nat.le_of_succ_le hk)))

/-- Evaluation at `k = 0` applies `A₀`. -/
theorem evalAt_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (A : Fin (q + 1) → Matrix.unitaryGroup ι ℂ) (O : Matrix.unitaryGroup ι ℂ)
    (φ₀ : EuclideanSpace ℂ ι) :
    evalAt A O φ₀ 0 (Nat.zero_le q) = applyUnitary (A ⟨0, Nat.zero_lt_succ q⟩) φ₀ := by
  rfl

/-- Evaluation step `k + 1` applies `O` then `A_{k+1}`. -/
theorem evalAt_succ {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (A : Fin (q + 1) → Matrix.unitaryGroup ι ℂ) (O : Matrix.unitaryGroup ι ℂ)
    (φ₀ : EuclideanSpace ℂ ι) {k : ℕ} (hk : k + 1 ≤ q) :
    evalAt A O φ₀ (k + 1) hk =
      applyUnitary (A ⟨k + 1, Nat.lt_succ_of_le hk⟩)
        (applyUnitary O (evalAt A O φ₀ k (Nat.le_of_succ_le hk))) := by
  rfl

/-- `evalAt` preserves the Euclidean norm of the initial state. -/
theorem norm_evalAt {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (A : Fin (q + 1) → Matrix.unitaryGroup ι ℂ) (O : Matrix.unitaryGroup ι ℂ)
    (φ₀ : EuclideanSpace ℂ ι) (k : ℕ) (hk : k ≤ q) :
    ‖evalAt A O φ₀ k hk‖ = ‖φ₀‖ := by
  induction k with
  | zero => exact norm_applyUnitary _ _
  | succ k ih =>
    rw [evalAt_succ, norm_applyUnitary, norm_applyUnitary]
    exact ih (Nat.le_of_succ_le hk)

/-- A `q`-query oracle-aided quantum algorithm acting on register `(Bool × τ) × ω` with classical
computational-basis readout `readout` into outcome type `O` (Definition 2.2, `main.tex:870-880`,
and measurement convention `main.tex:1065`). -/
@[ext]
structure OracleQuantumAlgorithm (τ ω O : Type*) [Fintype τ] [DecidableEq τ]
    [Fintype ω] [DecidableEq ω] (q : ℕ) where
  /-- The `q + 1` interleaved unitary operators `A₀, …, A_q` on the algorithm register. -/
  unitaries : Fin (q + 1) → Matrix.unitaryGroup ((Bool × τ) × ω) ℂ
  /-- Classical readout map assigning an output in `O` to each computational basis state. -/
  readout : (Bool × τ) × ω → O

namespace OracleQuantumAlgorithm

variable {τ ω O O' : Type*} [Fintype τ] [DecidableEq τ] [Fintype ω] [DecidableEq ω] {q : ℕ}

/-- Final quantum state `A_q (c-U) ⋯ A_1 (c-U) A_0 |φ₀⟩` of `alg` given oracle `c-U` and
initial state `φ₀` (Definition 2.2, `main.tex:874`). -/
noncomputable def finalState (alg : OracleQuantumAlgorithm τ ω O q)
    (U : Matrix.unitaryGroup τ ℂ) (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) :
    EuclideanSpace ℂ ((Bool × τ) × ω) :=
  evalAt alg.unitaries (oracleOp ω U) φ₀ q le_rfl

/-- The final state has the same norm as the initial state `φ₀`. -/
theorem norm_finalState (alg : OracleQuantumAlgorithm τ ω O q) (U : Matrix.unitaryGroup τ ℂ)
    (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) :
    ‖alg.finalState U φ₀‖ = ‖φ₀‖ :=
  norm_evalAt alg.unitaries (oracleOp ω U) φ₀ q le_rfl

/-- Output distribution `PMF O` obtained by measuring `alg.finalState U φ₀` in the computational
basis and applying `alg.readout`. -/
noncomputable def outputPMF (alg : OracleQuantumAlgorithm τ ω O q) (U : Matrix.unitaryGroup τ ℂ)
    (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) (hφ₀ : ‖φ₀‖ = 1) : PMF O :=
  Cslib.Quantum.measureOut (alg.finalState U φ₀) (by rw [alg.norm_finalState, hφ₀]) alg.readout

/-- Probability that the measured readout satisfies a decidable predicate `P : O → Prop`. -/
noncomputable def probEvent (alg : OracleQuantumAlgorithm τ ω O q) (U : Matrix.unitaryGroup τ ℂ)
    (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) (P : O → Prop) [DecidablePred P] : ℝ :=
  Cslib.Quantum.measureProb (alg.finalState U φ₀) (Finset.univ.filter fun a => P (alg.readout a))

/-- `probEvent` is nonnegative. -/
theorem probEvent_nonneg (alg : OracleQuantumAlgorithm τ ω O q) (U : Matrix.unitaryGroup τ ℂ)
    (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) (P : O → Prop) [DecidablePred P] :
    0 ≤ alg.probEvent U φ₀ P :=
  Cslib.Quantum.measureProb_nonneg _ _

/-- `probEvent` is bounded above by `‖φ₀‖ ^ 2`. -/
theorem probEvent_le_norm_sq (alg : OracleQuantumAlgorithm τ ω O q) (U : Matrix.unitaryGroup τ ℂ)
    (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) (P : O → Prop) [DecidablePred P] :
    alg.probEvent U φ₀ P ≤ ‖φ₀‖ ^ 2 := by
  calc alg.probEvent U φ₀ P
      ≤ Cslib.Quantum.measureProb (alg.finalState U φ₀) Finset.univ :=
        Cslib.Quantum.measureProb_le_measureProb_univ _ _
    _ = ‖alg.finalState U φ₀‖ ^ 2 := Cslib.Quantum.measureProb_univ _
    _ = ‖φ₀‖ ^ 2 := by rw [alg.norm_finalState]

/-- `probEvent` is at most `1` on unit initial states. -/
theorem probEvent_le_one (alg : OracleQuantumAlgorithm τ ω O q) (U : Matrix.unitaryGroup τ ℂ)
    (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) (hφ₀ : ‖φ₀‖ = 1)
    (P : O → Prop) [DecidablePred P] :
    alg.probEvent U φ₀ P ≤ 1 := by
  simpa [hφ₀] using alg.probEvent_le_norm_sq U φ₀ P

/-- Event probabilities under `outputPMF` agree with `ENNReal.ofReal` of `probEvent`. -/
theorem outputPMF_toOuterMeasure_apply (alg : OracleQuantumAlgorithm τ ω O q)
    (U : Matrix.unitaryGroup τ ℂ) (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) (hφ₀ : ‖φ₀‖ = 1)
    (P : O → Prop) [DecidablePred P] :
    (alg.outputPMF U φ₀ hφ₀).toOuterMeasure {o | P o} =
      ENNReal.ofReal (alg.probEvent U φ₀ P) :=
  Cslib.Quantum.measureOut_toOuterMeasure_apply _ _ _ P

/-- Monotonicity of `probEvent` under implication of predicates. -/
theorem probEvent_mono (alg : OracleQuantumAlgorithm τ ω O q) (U : Matrix.unitaryGroup τ ℂ)
    (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) {P Q : O → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ o, P o → Q o) :
    alg.probEvent U φ₀ P ≤ alg.probEvent U φ₀ Q := by
  apply Cslib.Quantum.measureProb_mono
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  exact hPQ _ ha

/-- If every readout value satisfies `P` and `‖φ₀‖ = 1`, then `probEvent` equals `1`. -/
theorem probEvent_eq_one_of_forall (alg : OracleQuantumAlgorithm τ ω O q)
    (U : Matrix.unitaryGroup τ ℂ) (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) (hφ₀ : ‖φ₀‖ = 1)
    {P : O → Prop} [DecidablePred P] (hP : ∀ a, P (alg.readout a)) :
    alg.probEvent U φ₀ P = 1 := by
  have hfilt : (Finset.univ.filter fun a => P (alg.readout a)) = Finset.univ := by
    ext a
    simp [hP a]
  rw [probEvent, hfilt, Cslib.Quantum.measureProb_univ, alg.norm_finalState, hφ₀, one_pow]

/-- Post-processing the classical readout of `alg` by `f : O → O'` preserves the query count `q`
and the unitary operations. -/
def mapReadout (alg : OracleQuantumAlgorithm τ ω O q) (f : O → O') :
    OracleQuantumAlgorithm τ ω O' q where
  unitaries := alg.unitaries
  readout := f ∘ alg.readout

/-- Post-processing does not alter the final quantum state. -/
theorem mapReadout_finalState (alg : OracleQuantumAlgorithm τ ω O q) (f : O → O')
    (U : Matrix.unitaryGroup τ ℂ) (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) :
    (alg.mapReadout f).finalState U φ₀ = alg.finalState U φ₀ := by
  rfl

/-- Event probability after post-processing equals the preimage event probability. -/
theorem mapReadout_probEvent (alg : OracleQuantumAlgorithm τ ω O q) (f : O → O')
    (U : Matrix.unitaryGroup τ ℂ) (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω))
    (P : O' → Prop) [DecidablePred P] :
    (alg.mapReadout f).probEvent U φ₀ P = alg.probEvent U φ₀ (fun o => P (f o)) := by
  rfl

end OracleQuantumAlgorithm

end AlgorithmDefs

section PhaseProblems

variable {τ ω : Type*} [Fintype τ] [DecidableEq τ] [Fintype ω] [DecidableEq ω]

/-- `u` is a unit eigenstate of `U` with eigenvalue `e^{2π i θ}` and phase `θ ∈ [0, 1)`
(Definition 2.3, `main.tex:884`). -/
def IsPhaseEigenstate (U : Matrix.unitaryGroup τ ℂ) (u : EuclideanSpace ℂ τ) (θ : ℝ) : Prop :=
  ‖u‖ = 1 ∧ θ ∈ Set.Ico (0 : ℝ) 1 ∧
    applyUnitary U u = Complex.exp (2 * π * Complex.I * θ) • u

/-- Characterization of `IsPhaseEigenstate`. -/
theorem isPhaseEigenstate_iff (U : Matrix.unitaryGroup τ ℂ) (u : EuclideanSpace ℂ τ) (θ : ℝ) :
    IsPhaseEigenstate U u θ ↔
      ‖u‖ = 1 ∧ θ ∈ Set.Ico (0 : ℝ) 1 ∧
        applyUnitary U u = Complex.exp (2 * π * Complex.I * θ) • u := by
  rfl

/-- A phase eigenstate has unit norm. -/
theorem IsPhaseEigenstate.norm_eq_one {U : Matrix.unitaryGroup τ ℂ} {u : EuclideanSpace ℂ τ}
    {θ : ℝ} (h : IsPhaseEigenstate U u θ) : ‖u‖ = 1 :=
  h.1

/-- The phase of a phase eigenstate lies in `[0, 1)`. -/
theorem IsPhaseEigenstate.phase_mem {U : Matrix.unitaryGroup τ ℂ} {u : EuclideanSpace ℂ τ}
    {θ : ℝ} (h : IsPhaseEigenstate U u θ) : θ ∈ Set.Ico (0 : ℝ) 1 :=
  h.2.1

/-- Eigenvalue equation `U |u⟩ = e^{2π i θ} |u⟩`. -/
theorem IsPhaseEigenstate.apply_eq {U : Matrix.unitaryGroup τ ℂ} {u : EuclideanSpace ℂ τ}
    {θ : ℝ} (h : IsPhaseEigenstate U u θ) :
    applyUnitary U u = Complex.exp (2 * π * Complex.I * θ) • u :=
  h.2.2

/-- The phase `θ ∈ [0, 1)` of a unit eigenstate `u` of `U` is unique. -/
theorem IsPhaseEigenstate.phase_unique {U : Matrix.unitaryGroup τ ℂ} {u : EuclideanSpace ℂ τ}
    {θ₁ θ₂ : ℝ} (h₁ : IsPhaseEigenstate U u θ₁) (h₂ : IsPhaseEigenstate U u θ₂) :
    θ₁ = θ₂ := by
  have hu : u ≠ 0 := by
    intro h0
    have := h₁.1
    simp [h0] at this
  have hsmul : Complex.exp (2 * π * Complex.I * θ₁) • u =
      Complex.exp (2 * π * Complex.I * θ₂) • u := h₁.2.2.symm.trans h₂.2.2
  have hexp : Complex.exp (2 * π * Complex.I * θ₁) = Complex.exp (2 * π * Complex.I * θ₂) :=
    smul_left_injective ℂ hu hsmul
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have h2piI : (2 * π * Complex.I : ℂ) ≠ 0 := by
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  have heq : (θ₁ : ℂ) = (θ₂ : ℂ) + (n : ℂ) := by
    apply mul_left_cancel₀ h2piI
    calc (2 * π * Complex.I : ℂ) * θ₁
        = 2 * π * Complex.I * θ₂ + n * (2 * π * Complex.I) := hn
      _ = 2 * π * Complex.I * (θ₂ + n) := by ring
  have hre : θ₁ = θ₂ + n := by
    have := congrArg Complex.re heq
    simpa using this
  have hn0 : n = 0 := by
    have hlt : (-1 : ℝ) < (n : ℝ) := by linarith [h₁.2.1.1, h₂.2.1.2]
    have hgt : (n : ℝ) < 1 := by linarith [h₁.2.1.2, h₂.2.1.1]
    have h1 : (-1 : ℤ) < n := by exact_mod_cast hlt
    have h2 : n < (1 : ℤ) := by exact_mod_cast hgt
    omega
  subst hn0
  simpa using hre

/-- Definition 2.3 (`def:PE`, `main.tex:883-892`): algorithm `alg` with input-state preparation
`init` `(ε, p)`-estimates the phase if for every unitary `U`, unit eigenstate `u`, and phase
`θ ∈ [0, 1)` with `U |u⟩ = e^{2π i θ} |u⟩`, it outputs `est` satisfying `|est - θ| ≤ ε` with
probability at least `p`. -/
def EstimatesPhase {q : ℕ} (alg : OracleQuantumAlgorithm τ ω ℝ q)
    (init : (u : EuclideanSpace ℂ τ) → ‖u‖ = 1 → EuclideanSpace ℂ ((Bool × τ) × ω))
    (ε p : ℝ) : Prop :=
  ∀ (U : Matrix.unitaryGroup τ ℂ) (u : EuclideanSpace ℂ τ) (θ : ℝ)
    (h : IsPhaseEigenstate U u θ),
    p ≤ alg.probEvent U (init u h.norm_eq_one) (fun est => |est - θ| ≤ ε)

/-- Characterization of `EstimatesPhase`. -/
theorem estimatesPhase_iff {q : ℕ} (alg : OracleQuantumAlgorithm τ ω ℝ q)
    (init : (u : EuclideanSpace ℂ τ) → ‖u‖ = 1 → EuclideanSpace ℂ ((Bool × τ) × ω))
    (ε p : ℝ) :
    EstimatesPhase alg init ε p ↔
      ∀ (U : Matrix.unitaryGroup τ ℂ) (u : EuclideanSpace ℂ τ) (θ : ℝ)
        (h : IsPhaseEigenstate U u θ),
        p ≤ alg.probEvent U (init u h.norm_eq_one) (fun est => |est - θ| ≤ ε) := by
  rfl

/-- A distribution `μ` over unitary operators is supported on unitaries sharing the common
eigenstate `u` (Definition 2.4, `main.tex:900`). -/
def IsSupportedOnEigenstate (μ : PMF (Matrix.unitaryGroup τ ℂ)) (u : EuclideanSpace ℂ τ) : Prop :=
  ∀ U ∈ μ.support, ∃ θ : ℝ, IsPhaseEigenstate U u θ

/-- Characterization of `IsSupportedOnEigenstate`. -/
theorem isSupportedOnEigenstate_iff (μ : PMF (Matrix.unitaryGroup τ ℂ))
    (u : EuclideanSpace ℂ τ) :
    IsSupportedOnEigenstate μ u ↔ ∀ U ∈ μ.support, ∃ θ : ℝ, IsPhaseEigenstate U u θ := by
  rfl

/-- Joint distribution of `(U, est)` when `U ← μ` and `est ← alg^{c-U}(|φ₀⟩)`. -/
noncomputable def avgEstJointPMF {q : ℕ} (μ : PMF (Matrix.unitaryGroup τ ℂ))
    (alg : OracleQuantumAlgorithm τ ω ℝ q) (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω))
    (hφ₀ : ‖φ₀‖ = 1) : PMF (Matrix.unitaryGroup τ ℂ × ℝ) :=
  μ.bind fun U => (alg.outputPMF U φ₀ hφ₀).map fun est => (U, est)

/-- Success probability of `alg` in the average-input phase estimation problem with input
distribution `μ` and tolerance `ε` (Definition 2.4, `main.tex:904`). -/
noncomputable def avgEstProb {q : ℕ} (μ : PMF (Matrix.unitaryGroup τ ℂ))
    (u : EuclideanSpace ℂ τ) (alg : OracleQuantumAlgorithm τ ω ℝ q)
    (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) (hφ₀ : ‖φ₀‖ = 1) (ε : ℝ) : ℝ :=
  ((avgEstJointPMF μ alg φ₀ hφ₀).toOuterMeasure
    {x | ∃ θ : ℝ, IsPhaseEigenstate x.1 u θ ∧ |x.2 - θ| ≤ ε}).toReal

/-- `avgEstProb` lies in `[0, 1]`. -/
theorem avgEstProb_le_one {q : ℕ} (μ : PMF (Matrix.unitaryGroup τ ℂ))
    (u : EuclideanSpace ℂ τ) (alg : OracleQuantumAlgorithm τ ω ℝ q)
    (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) (hφ₀ : ‖φ₀‖ = 1) (ε : ℝ) :
    avgEstProb μ u alg φ₀ hφ₀ ε ≤ 1 := by
  unfold avgEstProb
  have hle := Cslib.Probability.PMF.toOuterMeasure_le_one (avgEstJointPMF μ alg φ₀ hφ₀)
    {x | ∃ θ : ℝ, IsPhaseEigenstate x.1 u θ ∧ |x.2 - θ| ≤ ε}
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

/-- Definition 2.4 (`main.tex:899-909`): algorithm `alg` `(ε, p)`-average estimates the phase
with input distribution `μ` and common eigenstate `u`. -/
def AvgEstimatesPhase {q : ℕ} (μ : PMF (Matrix.unitaryGroup τ ℂ))
    (u : EuclideanSpace ℂ τ) (alg : OracleQuantumAlgorithm τ ω ℝ q)
    (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) (hφ₀ : ‖φ₀‖ = 1) (ε p : ℝ) : Prop :=
  p ≤ avgEstProb μ u alg φ₀ hφ₀ ε

/-- Characterization of `AvgEstimatesPhase`. -/
theorem avgEstimatesPhase_iff {q : ℕ} (μ : PMF (Matrix.unitaryGroup τ ℂ))
    (u : EuclideanSpace ℂ τ) (alg : OracleQuantumAlgorithm τ ω ℝ q)
    (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) (hφ₀ : ‖φ₀‖ = 1) (ε p : ℝ) :
    AvgEstimatesPhase μ u alg φ₀ hφ₀ ε p ↔ p ≤ avgEstProb μ u alg φ₀ hφ₀ ε := by
  rfl

/-! ### Phase Distinguishing Problem (`def:PD`) -/

/-- Rank-one outer product `|u⟩⟨u|` as a matrix on `τ`. -/
def ketBra (u : EuclideanSpace ℂ τ) : Matrix τ τ ℂ :=
  Matrix.of fun i j => u.ofLp i * star (u.ofLp j)

omit [Fintype τ] [DecidableEq τ] in
/-- `ketBra u` is Hermitian. -/
theorem star_ketBra (u : EuclideanSpace ℂ τ) : star (ketBra u) = ketBra u := by
  ext i j
  simp [ketBra, Matrix.star_apply, mul_comm]

omit [DecidableEq τ] in
/-- `ketBra u` is idempotent whenever `‖u‖ = 1`. -/
theorem ketBra_mul_self {u : EuclideanSpace ℂ τ} (hu : ‖u‖ = 1) :
    ketBra u * ketBra u = ketBra u := by
  have hnorm : ∑ k : τ, star (u.ofLp k) * u.ofLp k = (1 : ℂ) := by
    have h := EuclideanSpace.star_dotProduct_self_eq_norm_sq u
    simpa [dotProduct, hu] using h
  ext i j
  rw [Matrix.mul_apply]
  simp only [ketBra, Matrix.of_apply]
  calc ∑ k : τ, u.ofLp i * star (u.ofLp k) * (u.ofLp k * star (u.ofLp j))
      = u.ofLp i * star (u.ofLp j) * ∑ k : τ, star (u.ofLp k) * u.ofLp k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
    _ = u.ofLp i * star (u.ofLp j) := by rw [hnorm, mul_one]

/-- Matrix of `U_y = I + (ω_N^y - 1) |u⟩⟨u|`. -/
private noncomputable def phaseUnitaryMatrix (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ)
    (y : ZMod N) : Matrix τ τ ℂ :=
  (1 : Matrix τ τ ℂ) + ((ZMod.stdAddChar y : ℂ) - 1) • ketBra u

private theorem phaseUnitaryMatrix_mul (N : ℕ) [NeZero N] {u : EuclideanSpace ℂ τ}
    (hu : ‖u‖ = 1) (y₁ y₂ : ZMod N) :
    phaseUnitaryMatrix N u y₁ * phaseUnitaryMatrix N u y₂ =
      phaseUnitaryMatrix N u (y₁ + y₂) := by
  simp only [phaseUnitaryMatrix, add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ketBra_mul_self hu]
  rw [AddChar.map_add_eq_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

omit [Fintype τ] in
private theorem phaseUnitaryMatrix_zero (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) :
    phaseUnitaryMatrix N u 0 = 1 := by
  simp [phaseUnitaryMatrix]

omit [Fintype τ] in
private theorem star_phaseUnitaryMatrix (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ)
    (y : ZMod N) :
    star (phaseUnitaryMatrix N u y) = phaseUnitaryMatrix N u (-y) := by
  simp only [phaseUnitaryMatrix, star_add, star_smul, star_ketBra, star_sub, Complex.star_def,
    ← AddChar.map_neg_eq_conj, star_one]
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_one]

private theorem phaseUnitaryMatrix_mem_unitaryGroup (N : ℕ) [NeZero N] {u : EuclideanSpace ℂ τ}
    (hu : ‖u‖ = 1) (y : ZMod N) :
    phaseUnitaryMatrix N u y ∈ Matrix.unitaryGroup τ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_phaseUnitaryMatrix, phaseUnitaryMatrix_mul N hu,
    add_neg_cancel, phaseUnitaryMatrix_zero]

/-- The unitary operator `U_y = ω_N^y |u⟩⟨u| + ∑_{i ≥ 2} |e_i⟩⟨e_i| = I + (ω_N^y - 1) |u⟩⟨u|`
of the `N`-phase distinguishing problem `PD_N` (Definition 2.5, `main.tex:921`). -/
noncomputable def phaseUnitary (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1)
    (y : ZMod N) : Matrix.unitaryGroup τ ℂ :=
  ⟨phaseUnitaryMatrix N u y, phaseUnitaryMatrix_mem_unitaryGroup N hu y⟩

/-- Coordinate formula for `phaseUnitary`. -/
theorem phaseUnitary_apply (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1)
    (y : ZMod N) (i j : τ) :
    (phaseUnitary N u hu y : Matrix τ τ ℂ) i j =
      (if i = j then 1 else 0) +
        ((ZMod.stdAddChar y : ℂ) - 1) * (u.ofLp i * star (u.ofLp j)) := by
  simp [phaseUnitary, phaseUnitaryMatrix, Matrix.one_apply, ketBra]

/-- `U_0 = I`. -/
theorem phaseUnitary_zero (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1) :
    phaseUnitary N u hu 0 = 1 := by
  ext i j
  exact congrFun (congrFun (phaseUnitaryMatrix_zero N u) i) j

/-- `U_{y₁} U_{y₂} = U_{y₁ + y₂}`. -/
theorem phaseUnitary_mul (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1)
    (y₁ y₂ : ZMod N) :
    phaseUnitary N u hu y₁ * phaseUnitary N u hu y₂ = phaseUnitary N u hu (y₁ + y₂) := by
  ext i j
  exact congrFun (congrFun (phaseUnitaryMatrix_mul N hu y₁ y₂) i) j

/-- `U_y⁻¹ = U_{-y}`. -/
theorem phaseUnitary_inv (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1)
    (y : ZMod N) :
    (phaseUnitary N u hu y)⁻¹ = phaseUnitary N u hu (-y) := by
  apply inv_eq_of_mul_eq_one_right
  rw [phaseUnitary_mul, add_neg_cancel, phaseUnitary_zero]

/-- `U_y ^ n = U_{n * y}` for every integer power `n : ℤ`. -/
theorem phaseUnitary_zpow (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1)
    (y : ZMod N) (n : ℤ) :
    (phaseUnitary N u hu y) ^ n = phaseUnitary N u hu ((n : ZMod N) * y) := by
  induction n using Int.induction_on with
  | zero => simp [phaseUnitary_zero]
  | succ k ih =>
    rw [_root_.zpow_add_one, ih, phaseUnitary_mul]
    congr 1
    push_cast
    ring
  | pred k ih =>
    rw [_root_.zpow_sub_one, ih, phaseUnitary_inv, phaseUnitary_mul]
    congr 1
    push_cast
    ring

/-- `U_y |v⟩ = |v⟩ + (ω_N^y - 1) ⟨u | v⟩ |u⟩` for every vector `v`. -/
theorem applyUnitary_phaseUnitary (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1)
    (y : ZMod N) (v : EuclideanSpace ℂ τ) :
    applyUnitary (phaseUnitary N u hu y) v =
      v + (((ZMod.stdAddChar y : ℂ) - 1) * inner ℂ u v) • u := by
  ext i
  rw [applyUnitary_apply, mulVec, dotProduct, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [phaseUnitary_apply, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.star_apply]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `U_y |u⟩ = ω_N^y |u⟩`. -/
theorem applyUnitary_phaseUnitary_self (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1)
    (y : ZMod N) :
    applyUnitary (phaseUnitary N u hu y) u = (ZMod.stdAddChar y : ℂ) • u := by
  rw [applyUnitary_phaseUnitary, inner_self_eq_norm_sq_to_K, hu]
  ext i
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Complex.coe_algebraMap, Complex.ofReal_one, one_pow]
  ring

/-- `U_y |v⟩ = |v⟩` for every vector `v` orthogonal to `u` (`main.tex:1057`). -/
theorem applyUnitary_phaseUnitary_of_inner_eq_zero (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ)
    (hu : ‖u‖ = 1) (y : ZMod N) {v : EuclideanSpace ℂ τ} (hv : inner ℂ u v = 0) :
    applyUnitary (phaseUnitary N u hu y) v = v := by
  rw [applyUnitary_phaseUnitary, hv, mul_zero, zero_smul, add_zero]

/-- `u` is a phase eigenstate of `U_y` with phase `y.val / N ∈ [0, 1)`. -/
theorem phaseUnitary_isPhaseEigenstate (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1)
    (y : ZMod N) :
    IsPhaseEigenstate (phaseUnitary N u hu y) u ((y.val : ℝ) / N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  refine ⟨hu, ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_lt_one hNpos]
    exact_mod_cast ZMod.val_lt y
  · rw [applyUnitary_phaseUnitary_self]
    congr 1
    have hy : y = ((y.val : ℕ) : ZMod N) := by simp
    conv_lhs => rw [hy]
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
    push_cast
    congr 1
    ring

/-- Expansion of `U_y` in any orthonormal basis `{|u⟩, |e_2⟩, …, |e_m⟩}` extending `|u⟩`
(Definition 2.5, `main.tex:921`). -/
theorem phaseUnitary_eq_eigenbasis_sum (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1)
    (y : ZMod N) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ τ)) (i₀ : ι) (hb : b i₀ = u) :
    (phaseUnitary N u hu y : Matrix τ τ ℂ) =
      (ZMod.stdAddChar y : ℂ) • ketBra u +
        ∑ i ∈ Finset.univ.erase i₀, ketBra (b i) := by
  have hcomp : ∑ i : ι, ketBra (b i) = (1 : Matrix τ τ ℂ) := by
    ext j k
    have hrepr := congrArg (fun v : EuclideanSpace ℂ τ => v.ofLp j) (b.sum_repr' (ket k))
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ket_apply, Matrix.sum_apply, ketBra, Matrix.of_apply, Matrix.one_apply] at hrepr ⊢
    rw [← hrepr]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [ket_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Pi.star_apply]
    ring
  have herase : ∑ i ∈ Finset.univ.erase i₀, ketBra (b i) = (1 : Matrix τ τ ℂ) - ketBra u := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun i => ketBra (b i)) (Finset.mem_univ i₀)
    rw [hb, hcomp] at hsplit
    exact eq_sub_of_add_eq' hsplit
  rw [herase]
  ext j k
  simp [phaseUnitary_apply, ketBra, Matrix.one_apply]
  ring

/-- The map `y ↦ U_y` is injective on `ZMod N`. -/
theorem phaseUnitary_injective (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1) :
    Function.Injective (phaseUnitary N u hu) := by
  intro y₁ y₂ h
  have h1 := phaseUnitary_isPhaseEigenstate N u hu y₁
  have h2 := phaseUnitary_isPhaseEigenstate N u hu y₂
  rw [h] at h1
  have hval := IsPhaseEigenstate.phase_unique h1 h2
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hnat : y₁.val = y₂.val := by
    have hreal : (y₁.val : ℝ) = (y₂.val : ℝ) := by
      field_simp [hN] at hval
      exact hval
    exact_mod_cast hreal
  exact ZMod.val_injective N hnat

/-- The uniform distribution over `{U_y}_{y ∈ ZMod N}` (Lemmas 2.6 and 2.7, `main.tex:941`). -/
noncomputable def uniformPhaseDist (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1) :
    PMF (Matrix.unitaryGroup τ ℂ) :=
  (Cslib.Probability.PMF.uniformOfFintype (ZMod N)).map (phaseUnitary N u hu)

/-- `uniformPhaseDist N u hu` is supported on unitaries sharing the common eigenstate `u`. -/
theorem isSupportedOnEigenstate_uniformPhaseDist (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ)
    (hu : ‖u‖ = 1) :
    IsSupportedOnEigenstate (uniformPhaseDist N u hu) u := by
  intro U hU
  rw [uniformPhaseDist, PMF.mem_support_map_iff] at hU
  obtain ⟨y, _, rfl⟩ := hU
  exact ⟨(y.val : ℝ) / N, phaseUnitary_isPhaseEigenstate N u hu y⟩

/-- Success probability of `alg` in the `N`-phase distinguishing problem `PD_N`
(Definition 2.5, `main.tex:933`). -/
noncomputable def pdSuccessProb {q : ℕ} (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1)
    (alg : OracleQuantumAlgorithm τ ω (ZMod N) q) (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ y : ZMod N, alg.probEvent (phaseUnitary N u hu y) φ₀ (· = y)

/-- `pdSuccessProb` is at most `1` on unit initial states. -/
theorem pdSuccessProb_le_one {q : ℕ} (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1)
    (alg : OracleQuantumAlgorithm τ ω (ZMod N) q) (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω))
    (hφ₀ : ‖φ₀‖ = 1) :
    pdSuccessProb N u hu alg φ₀ ≤ 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  unfold pdSuccessProb
  calc (N : ℝ)⁻¹ * ∑ y : ZMod N, alg.probEvent (phaseUnitary N u hu y) φ₀ (· = y)
      ≤ (N : ℝ)⁻¹ * ∑ _y : ZMod N, (1 : ℝ) := by
          gcongr with y _
          exact alg.probEvent_le_one _ _ hφ₀ _
    _ = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
          exact inv_mul_cancel₀ (ne_of_gt hNpos)

/-- Definition 2.5 (`def:PD`, `main.tex:929-935`): `alg` `p`-solves `PD_N` if its success
probability is at least `p`. -/
def SolvesPD {q : ℕ} (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1)
    (alg : OracleQuantumAlgorithm τ ω (ZMod N) q) (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω))
    (p : ℝ) : Prop :=
  p ≤ pdSuccessProb N u hu alg φ₀

/-- Characterization of `SolvesPD`. -/
theorem solvesPD_iff {q : ℕ} (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1)
    (alg : OracleQuantumAlgorithm τ ω (ZMod N) q) (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω))
    (p : ℝ) :
    SolvesPD N u hu alg φ₀ p ↔ p ≤ pdSuccessProb N u hu alg φ₀ := by
  rfl

/-- Explicit sum formula for `pdSuccessProb`. -/
theorem pdSuccessProb_eq_avg {q : ℕ} (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1)
    (alg : OracleQuantumAlgorithm τ ω (ZMod N) q) (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) :
    pdSuccessProb N u hu alg φ₀ =
      (N : ℝ)⁻¹ * ∑ y : ZMod N, alg.probEvent (phaseUnitary N u hu y) φ₀ (· = y) := by
  rfl

/-- Exact formula for `avgEstProb` under the uniform distribution `uniformPhaseDist N u hu`. -/
theorem avgEstProb_uniformPhaseDist {q : ℕ} (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ)
    (hu : ‖u‖ = 1) (alg : OracleQuantumAlgorithm τ ω ℝ q)
    (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) (hφ₀ : ‖φ₀‖ = 1) (ε : ℝ) :
    avgEstProb (uniformPhaseDist N u hu) u alg φ₀ hφ₀ ε =
      (N : ℝ)⁻¹ *
        ∑ y : ZMod N,
          alg.probEvent (phaseUnitary N u hu y) φ₀ (fun est => |est - (y.val : ℝ) / N| ≤ ε) := by
  classical
  set S : Set (Matrix.unitaryGroup τ ℂ × ℝ) :=
    {x | ∃ θ : ℝ, IsPhaseEigenstate x.1 u θ ∧ |x.2 - θ| ≤ ε}
  have hbind : (avgEstJointPMF (uniformPhaseDist N u hu) alg φ₀ hφ₀).toOuterMeasure S =
      ∑' y : ZMod N,
        (Cslib.Probability.PMF.uniformOfFintype (ZMod N) y) *
          ((alg.outputPMF (phaseUnitary N u hu y) φ₀ hφ₀).map
            fun est => (phaseUnitary N u hu y, est)).toOuterMeasure S := by
    rw [avgEstJointPMF, uniformPhaseDist, PMF.bind_map]
    exact PMF.toOuterMeasure_bind_apply _ _ _
  have hterm : ∀ y : ZMod N,
      ((alg.outputPMF (phaseUnitary N u hu y) φ₀ hφ₀).map
          fun est => (phaseUnitary N u hu y, est)).toOuterMeasure S =
        ENNReal.ofReal (alg.probEvent (phaseUnitary N u hu y) φ₀
          (fun est => |est - (y.val : ℝ) / N| ≤ ε)) := fun y => by
    rw [PMF.toOuterMeasure_map_apply]
    have hpre : (fun est : ℝ => (phaseUnitary N u hu y, est)) ⁻¹' S =
        {est : ℝ | |est - (y.val : ℝ) / N| ≤ ε} := by
      ext est
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S]
      constructor
      · rintro ⟨θ, hθ, hdist⟩
        have heq := IsPhaseEigenstate.phase_unique hθ (phaseUnitary_isPhaseEigenstate N u hu y)
        rwa [← heq]
      · intro hdist
        exact ⟨(y.val : ℝ) / N, phaseUnitary_isPhaseEigenstate N u hu y, hdist⟩
    rw [hpre, alg.outputPMF_toOuterMeasure_apply]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hsum : (avgEstJointPMF (uniformPhaseDist N u hu) alg φ₀ hφ₀).toOuterMeasure S =
      ENNReal.ofReal ((N : ℝ)⁻¹ *
        ∑ y : ZMod N, alg.probEvent (phaseUnitary N u hu y) φ₀
          (fun est => |est - (y.val : ℝ) / N| ≤ ε)) := by
    rw [hbind, tsum_fintype]
    simp_rw [hterm, Cslib.Probability.PMF.uniformOfFintype_apply, ZMod.card]
    rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun y _ => alg.probEvent_nonneg _ _ _),
      ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hNpos)), ENNReal.ofReal_inv_of_pos hNpos,
      ENNReal.ofReal_natCast]
  unfold avgEstProb
  rw [hsum, ENNReal.toReal_ofReal]
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt hNpos))
    (Finset.sum_nonneg fun y _ => alg.probEvent_nonneg _ _ _)

end PhaseProblems

section PurifiedView

variable {τ ω O : Type*} [Fintype τ] [DecidableEq τ] [Fintype ω] [DecidableEq ω]

/-- Underlying block-diagonal matrix of the coherent power oracle
`c-U^n = ∑_{y ∈ [N]} (c-U_y^n ⊗ I_ω) ⊗ |y⟩⟨y|_C`. -/
private noncomputable def coherentPowerMatrix (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ)
    (hu : ‖u‖ = 1) (n : ℤ) :
    Matrix (((Bool × τ) × ω) × ZMod N) (((Bool × τ) × ω) × ZMod N) ℂ :=
  Matrix.of fun p q =>
    if p.2 = q.2 then
      (oracleOp ω (phaseUnitary N u hu ((n : ZMod N) * p.2)) :
        Matrix ((Bool × τ) × ω) ((Bool × τ) × ω) ℂ) p.1 q.1
    else 0

private theorem coherentPowerMatrix_mem_unitaryGroup (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ)
    (hu : ‖u‖ = 1) (n : ℤ) :
    coherentPowerMatrix (ω := ω) N u hu n ∈
      Matrix.unitaryGroup (((Bool × τ) × ω) × ZMod N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨a₁, y₁⟩ ⟨a₂, y₂⟩
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp only [coherentPowerMatrix, Matrix.star_apply, Matrix.of_apply, Prod.mk.injEq]
  by_cases hy : y₁ = y₂
  · subst hy
    simp only [and_true]
    have hinner : ∀ a : (Bool × τ) × ω,
        ∑ y : ZMod N,
          (if y₁ = y then
            (oracleOp ω (phaseUnitary N u hu ((n : ZMod N) * y₁)) : Matrix _ _ ℂ) a₁ a
          else 0) *
          star (if y₁ = y then
            (oracleOp ω (phaseUnitary N u hu ((n : ZMod N) * y₁)) : Matrix _ _ ℂ) a₂ a
          else 0) =
        (oracleOp ω (phaseUnitary N u hu ((n : ZMod N) * y₁)) : Matrix _ _ ℂ) a₁ a *
          star ((oracleOp ω (phaseUnitary N u hu ((n : ZMod N) * y₁)) : Matrix _ _ ℂ) a₂ a) :=
      fun a => by
        rw [Finset.sum_eq_single y₁ (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
        simp
    rw [Finset.sum_congr rfl fun a _ => hinner a]
    have hU := Matrix.mem_unitaryGroup_iff.mp
      (oracleOp ω (phaseUnitary N u hu ((n : ZMod N) * y₁))).2
    have h1 := congrFun (congrFun hU a₁) a₂
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    simpa [Matrix.star_apply] using h1
  · simp only [hy, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases h1 : y₁ = y
    · subst h1
      simp [Ne.symm hy]
    · simp [h1]

/-- The coherent power oracle `c-U^n = ∑_{y ∈ [N]} (c-U_y^n ⊗ I_ω) ⊗ |y⟩⟨y|_C` on the purified
register `A × C` (Definition 2.8 and Remark 3.6, `main.tex:955, 1060-1062`). -/
noncomputable def coherentPowerOracle (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1)
    (n : ℤ) : Matrix.unitaryGroup (((Bool × τ) × ω) × ZMod N) ℂ :=
  ⟨coherentPowerMatrix (ω := ω) N u hu n, coherentPowerMatrix_mem_unitaryGroup N u hu n⟩

/-- The coherent oracle `c-U = ∑_{y ∈ [N]} (c-U_y ⊗ I_ω) ⊗ |y⟩⟨y|_C`
(Definition 2.8, `main.tex:955`). -/
noncomputable def coherentOracle (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1) :
    Matrix.unitaryGroup (((Bool × τ) × ω) × ZMod N) ℂ :=
  coherentPowerOracle (ω := ω) N u hu 1

/-- `coherentOracle` is the `n = 1` case of `coherentPowerOracle`. -/
theorem coherentOracle_eq_power_one (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1) :
    coherentOracle (ω := ω) N u hu = coherentPowerOracle (ω := ω) N u hu 1 := by
  rfl

/-- Coordinate action of `coherentPowerOracle` on any bipartite state `Ψ` on `A × C`. -/
theorem applyUnitary_coherentPowerOracle_apply (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ)
    (hu : ‖u‖ = 1) (n : ℤ) (Ψ : EuclideanSpace ℂ (((Bool × τ) × ω) × ZMod N))
    (a : (Bool × τ) × ω) (y : ZMod N) :
    (applyUnitary (coherentPowerOracle N u hu n) Ψ).ofLp (a, y) =
      ((oracleOp ω (phaseUnitary N u hu ((n : ZMod N) * y)) : Matrix _ _ ℂ) *ᵥ
        fun a' => Ψ.ofLp (a', y)) a := by
  rw [applyUnitary_apply, mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [coherentPowerOracle, coherentPowerMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_eq_single y (fun y' _ hy' => by simp [Ne.symm hy']) (by simp)]
  simp

/-- Coordinate action of `coherentOracle` on any bipartite state `Ψ` on `A × C`. -/
theorem applyUnitary_coherentOracle_apply (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ)
    (hu : ‖u‖ = 1) (Ψ : EuclideanSpace ℂ (((Bool × τ) × ω) × ZMod N))
    (a : (Bool × τ) × ω) (y : ZMod N) :
    (applyUnitary (coherentOracle N u hu) Ψ).ofLp (a, y) =
      ((oracleOp ω (phaseUnitary N u hu y) : Matrix _ _ ℂ) *ᵥ fun a' => Ψ.ofLp (a', y)) a := by
  simpa [coherentOracle] using applyUnitary_coherentPowerOracle_apply N u hu 1 Ψ a y

/-- Initial state `|φ₀⟩_A ⊗ |0̂⟩_C` of the purified view (Definition 2.8, `main.tex:953`). -/
noncomputable def purifiedInitState (N : ℕ) [NeZero N]
    (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) :
    EuclideanSpace ℂ (((Bool × τ) × ω) × ZMod N) :=
  Cslib.Quantum.prodState φ₀ (fourierKet N 0)

omit [Fintype τ] [DecidableEq τ] [Fintype ω] [DecidableEq ω] in
/-- Product-state formula for `purifiedInitState`. -/
theorem purifiedInitState_eq_prodState (N : ℕ) [NeZero N]
    (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) :
    purifiedInitState N φ₀ = Cslib.Quantum.prodState φ₀ (fourierKet N 0) := by
  rfl

omit [DecidableEq τ] [DecidableEq ω] in
/-- The purified initial state preserves the norm of `φ₀`. -/
theorem norm_purifiedInitState (N : ℕ) [NeZero N] (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) :
    ‖purifiedInitState N φ₀‖ = ‖φ₀‖ := by
  rw [purifiedInitState, Cslib.Quantum.norm_prodState, norm_fourierKet, mul_one]

/-- State after `k ≤ q` queries in the purified view of `PD_N`
(Definition 2.8, `main.tex:953`). -/
noncomputable def purifiedEvalAt {q : ℕ} (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1)
    (alg : OracleQuantumAlgorithm τ ω O q) (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω))
    (k : ℕ) (hk : k ≤ q) : EuclideanSpace ℂ (((Bool × τ) × ω) × ZMod N) :=
  evalAt (fun i => Cslib.Quantum.onFirst (κ := ZMod N) (alg.unitaries i))
    (coherentOracle N u hu) (purifiedInitState N φ₀) k hk

/-- Expansion of `purifiedEvalAt` in terms of `evalAt`. -/
theorem purifiedEvalAt_eq_evalAt {q : ℕ} (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1)
    (alg : OracleQuantumAlgorithm τ ω O q) (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω))
    (k : ℕ) (hk : k ≤ q) :
    purifiedEvalAt N u hu alg φ₀ k hk =
      evalAt (fun i => Cslib.Quantum.onFirst (κ := ZMod N) (alg.unitaries i))
        (coherentOracle N u hu) (purifiedInitState N φ₀) k hk := by
  rfl

/-- Final state `A_q (c-U) ⋯ (c-U) A_0 |φ₀⟩_A |0̂⟩_C` of `alg` in the purified view of `PD_N`
(Definition 2.8, `main.tex:953`). -/
noncomputable def purifiedFinalState {q : ℕ} (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ)
    (hu : ‖u‖ = 1) (alg : OracleQuantumAlgorithm τ ω O q)
    (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) :
    EuclideanSpace ℂ (((Bool × τ) × ω) × ZMod N) :=
  purifiedEvalAt N u hu alg φ₀ q le_rfl

/-- `purifiedFinalState` equals `purifiedEvalAt` at `k = q`. -/
theorem purifiedFinalState_eq_evalAt {q : ℕ} (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ)
    (hu : ‖u‖ = 1) (alg : OracleQuantumAlgorithm τ ω O q)
    (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) :
    purifiedFinalState N u hu alg φ₀ = purifiedEvalAt N u hu alg φ₀ q le_rfl := by
  rfl

/-- Norm of `purifiedEvalAt` equals `‖φ₀‖`. -/
theorem norm_purifiedEvalAt {q : ℕ} (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1)
    (alg : OracleQuantumAlgorithm τ ω O q) (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω))
    (k : ℕ) (hk : k ≤ q) :
    ‖purifiedEvalAt N u hu alg φ₀ k hk‖ = ‖φ₀‖ := by
  rw [purifiedEvalAt, norm_evalAt, norm_purifiedInitState]

/-- The `y`-slice of `purifiedEvalAt` equals `(√N)⁻¹` times the standard `y`-oracle state. -/
theorem purifiedEvalAt_apply {q : ℕ} (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1)
    (alg : OracleQuantumAlgorithm τ ω O q) (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω))
    (k : ℕ) (hk : k ≤ q) (a : (Bool × τ) × ω) (y : ZMod N) :
    (purifiedEvalAt N u hu alg φ₀ k hk).ofLp (a, y) =
      (((Real.sqrt N)⁻¹ : ℝ) : ℂ) *
        (evalAt alg.unitaries (oracleOp ω (phaseUnitary N u hu y)) φ₀ k hk).ofLp a := by
  induction k generalizing a with
  | zero =>
    rw [purifiedEvalAt, evalAt_zero, evalAt_zero, applyUnitary_onFirst_apply, applyUnitary_apply]
    have hslice : (fun j => (purifiedInitState N φ₀).ofLp (j, y)) =
        (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • φ₀.ofLp := by
      ext j
      simp [purifiedInitState, Cslib.Quantum.prodState_apply, fourierKet_zero_apply, mul_comm]
    rw [hslice, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  | succ k ih =>
    rw [purifiedEvalAt, evalAt_succ, applyUnitary_onFirst_apply]
    have hstep : (fun j => (applyUnitary (coherentOracle N u hu)
        (purifiedEvalAt N u hu alg φ₀ k (Nat.le_of_succ_le hk))).ofLp (j, y)) =
        (((Real.sqrt N)⁻¹ : ℝ) : ℂ) •
          (applyUnitary (oracleOp ω (phaseUnitary N u hu y))
            (evalAt alg.unitaries (oracleOp ω (phaseUnitary N u hu y)) φ₀ k
              (Nat.le_of_succ_le hk))).ofLp := by
      ext j
      rw [applyUnitary_coherentOracle_apply, Pi.smul_apply, smul_eq_mul, applyUnitary_apply]
      have hprev :
          (fun a' => (purifiedEvalAt N u hu alg φ₀ k (Nat.le_of_succ_le hk)).ofLp (a', y)) =
            (((Real.sqrt N)⁻¹ : ℝ) : ℂ) •
              (evalAt alg.unitaries (oracleOp ω (phaseUnitary N u hu y)) φ₀ k
                (Nat.le_of_succ_le hk)).ofLp := by
        ext a'
        exact ih (Nat.le_of_succ_le hk) a'
      rw [hprev, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    change ((alg.unitaries ⟨k + 1, Nat.lt_succ_of_le hk⟩ : Matrix _ _ ℂ) *ᵥ
      fun j => (applyUnitary (coherentOracle N u hu)
        (purifiedEvalAt N u hu alg φ₀ k (Nat.le_of_succ_le hk))).ofLp (j, y)) a = _
    rw [hstep, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, evalAt_succ, applyUnitary_apply]

/-- The `y`-slice of `purifiedFinalState` equals `(√N)⁻¹` times the standard final state on
oracle `U_y`. -/
theorem purifiedFinalState_apply {q : ℕ} (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1)
    (alg : OracleQuantumAlgorithm τ ω O q) (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω))
    (a : (Bool × τ) × ω) (y : ZMod N) :
    (purifiedFinalState N u hu alg φ₀).ofLp (a, y) =
      (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * (alg.finalState (phaseUnitary N u hu y) φ₀).ofLp a :=
  purifiedEvalAt_apply N u hu alg φ₀ q le_rfl a y

/-- Output-register projector `Π_O^y` restricting amplitudes on register `A` to computational basis
states whose classical readout equals `y` (`main.tex:1067`). -/
noncomputable def outputProj {N : ℕ} (readout : ((Bool × τ) × ω) → ZMod N)
    (y : ZMod N) : EuclideanSpace ℂ ((Bool × τ) × ω) →ₗ[ℂ] EuclideanSpace ℂ ((Bool × τ) × ω) where
  toFun ψ := WithLp.toLp 2 fun a => if readout a = y then ψ.ofLp a else 0
  map_add' ψ φ := by
    ext a
    by_cases h : readout a = y <;> simp [h]
  map_smul' c ψ := by
    ext a
    by_cases h : readout a = y <;> simp [h]

omit [Fintype τ] [DecidableEq τ] [Fintype ω] [DecidableEq ω] in
/-- Coordinate formula for `outputProj`. -/
theorem outputProj_apply {N : ℕ} (readout : ((Bool × τ) × ω) → ZMod N)
    (y : ZMod N) (ψ : EuclideanSpace ℂ ((Bool × τ) × ω)) (a : (Bool × τ) × ω) :
    (outputProj readout y ψ).ofLp a = if readout a = y then ψ.ofLp a else 0 := by
  rfl

omit [DecidableEq τ] [DecidableEq ω] in
/-- Completeness of the output projectors `{Π_O^y}_{y ∈ [N]}` (`main.tex:1079, 1082`):
`∑_y ‖Π_O^y |ψ⟩‖² = ‖|ψ⟩‖²`. -/
theorem sum_norm_sq_outputProj {N : ℕ} [NeZero N] (readout : ((Bool × τ) × ω) → ZMod N)
    (ψ : EuclideanSpace ℂ ((Bool × τ) × ω)) :
    ∑ y : ZMod N, ‖outputProj readout y ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq, outputProj_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (readout a) (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
  simp

/-- Joint projector `Π_O^y ⊗ Π_C^y` on the purified space `A × C` (`main.tex:1074`). -/
noncomputable def jointProj {N : ℕ} (readout : ((Bool × τ) × ω) → ZMod N)
    (y : ZMod N) :
    EuclideanSpace ℂ (((Bool × τ) × ω) × ZMod N) →ₗ[ℂ]
      EuclideanSpace ℂ (((Bool × τ) × ω) × ZMod N) where
  toFun Ψ := WithLp.toLp 2 fun p => if readout p.1 = y ∧ p.2 = y then Ψ.ofLp p else 0
  map_add' Ψ Φ := by
    ext p
    by_cases h : readout p.1 = y ∧ p.2 = y <;> simp [h]
  map_smul' c Ψ := by
    ext p
    by_cases h : readout p.1 = y ∧ p.2 = y <;> simp [h]

omit [Fintype τ] [DecidableEq τ] [Fintype ω] [DecidableEq ω] in
/-- Coordinate formula for `jointProj`. -/
theorem jointProj_apply {N : ℕ} (readout : ((Bool × τ) × ω) → ZMod N)
    (y : ZMod N) (Ψ : EuclideanSpace ℂ (((Bool × τ) × ω) × ZMod N))
    (p : ((Bool × τ) × ω) × ZMod N) :
    (jointProj readout y Ψ).ofLp p = if readout p.1 = y ∧ p.2 = y then Ψ.ofLp p else 0 := by
  rfl

omit [Fintype τ] [DecidableEq τ] [Fintype ω] [DecidableEq ω] in
/-- Action of `Π_O^y ⊗ Π_C^y` on a product state `|ψ⟩_A ⊗ |φ⟩_C`. -/
theorem jointProj_prodState {N : ℕ} (readout : ((Bool × τ) × ω) → ZMod N)
    (y : ZMod N) (ψ : EuclideanSpace ℂ ((Bool × τ) × ω)) (φ : EuclideanSpace ℂ (ZMod N)) :
    jointProj readout y (Cslib.Quantum.prodState ψ φ) =
      Cslib.Quantum.prodState (φ.ofLp y • outputProj readout y ψ) (ket y) := by
  ext ⟨a, z⟩
  by_cases ha : readout a = y <;> by_cases hz : z = y <;>
    simp [jointProj_apply, outputProj_apply, Cslib.Quantum.prodState_apply, ket_apply, ha, hz,
      mul_comm]

/-- Equivalence of the standard and purified views of `PD_N` (`main.tex:948, 1073-1074`):
`pdSuccessProb N u hu alg φ₀ = ∑_y ‖(Π_O^y ⊗ Π_C^y) |ψ⟩_AC‖²`. -/
theorem pdSuccessProb_eq_purified {q : ℕ} (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1)
    (alg : OracleQuantumAlgorithm τ ω (ZMod N) q) (φ₀ : EuclideanSpace ℂ ((Bool × τ) × ω)) :
    pdSuccessProb N u hu alg φ₀ =
      ∑ y : ZMod N, ‖jointProj alg.readout y (purifiedFinalState N u hu alg φ₀)‖ ^ 2 := by
  unfold pdSuccessProb
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hinner : ∀ a : (Bool × τ) × ω,
      ∑ z : ZMod N, ‖(jointProj alg.readout y (purifiedFinalState N u hu alg φ₀)).ofLp (a, z)‖ ^ 2 =
        if alg.readout a = y then
          (N : ℝ)⁻¹ * ‖(alg.finalState (phaseUnitary N u hu y) φ₀).ofLp a‖ ^ 2
        else 0 := fun a => by
    rw [Finset.sum_eq_single y (fun z _ hz => by simp [jointProj_apply, hz]) (by simp)]
    simp only [jointProj_apply, and_true]
    by_cases ha : alg.readout a = y
    · simp only [ha, ↓reduceIte, purifiedFinalState_apply, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    · simp [ha]
  rw [Finset.sum_congr rfl fun a _ => hinner a, ← Finset.sum_filter, ← Finset.mul_sum]
  rfl

end PurifiedView

end Papers.arxiv_2304_02241
