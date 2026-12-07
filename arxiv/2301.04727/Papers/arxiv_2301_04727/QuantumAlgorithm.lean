module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iain Burge, Michel Barbeau, Joaquin
   Garcia-Alfaro, "A Quantum Algorithm for Shapley Value Estimation", arXiv:2301.04727 (v4),
   https://arxiv.org/abs/2301.04727v4, DOI: https://doi.org/10.1109/QCE57702.2023.00024. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.QuantumQuery.PhaseEstimation
public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.LinearAlgebra.Matrix.MonomialPower
public import Papers.arxiv_2301_04727.BetaRiemann
public import Papers.arxiv_2301_04727.NaiveQuantum
import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Register Quantum Shapley Algorithm, Partial Trace, and Convergence

Formalization of Section VI Part 2 (`\label{sec:algorithm}`, lines 536–690) of Iain Burge,
Michel Barbeau, and Joaquin Garcia-Alfaro, *Quantum Algorithms for Shapley Value Calculation*
(`arXiv:2301.04727v4`) with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Error bounds, classical Monte Carlo sampling, and BHMT Quantum Amplitude Estimation follow in
`Papers.arxiv_2301_04727.QuantumEstimation`.

## Main declarations

- `ThreeRegIndex`, `totalQubitCount`, `psi0State`–`psi3State`, `partitionKet`, `prepPtUnitaryEquiv`,
  `prepPtMatrix`, `prepPtStepUnitary`, `singleQubitStep1Gate`, `step1RotUnitary`,
  `rotCircuitGateCount`, `utilityKet`, `utilityRotBlock`, `utilityOracleUnitary`: three-register
  Hilbert space, `QuantumQuery.unitaryFromZeroReal` partition preparation,
  `Matrix.kroneckerPowerMat` and `controlledRotationCircuit` wiring, and explicit unitary evolution.
- `playerRotationState`, `sum_playerRotationState_eq_hammingShell`, `sum_playerRotationState_two`,
  `toEuclideanLin_kroneckerPowerMat_ryGate_two*`, `psi3DensityMatrix`, `partialTracePtPl`,
  `limitingUtilityDensityMatrix`, `utilityMeasurementExpectation`, `quantumShapleyEstimator`:
  Example 1 ket formulas, canonical `Matrix.pureStateDensity` / `Matrix.partialTraceLeft`
  reduction, and asymptotic convergence.

## Source correspondence & errata

`main.tex`, Section VI (`\label{sec:algorithm}`, lines 536–690).
Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2301_04727

open scoped Matrix Kronecker InnerProductSpace
open GameTheory
open QuantumInformation (IsNormalizedState isNormalizedState_iff expectationValue
  expectationValue_apply pauliZProjector)
open QuantumQuery (unitaryFromZeroReal unitaryFromZeroReal_zero)

private lemma kronecker_mem_unitaryGroup {m n : Type*} [DecidableEq m] [DecidableEq n]
    [Fintype m] [Fintype n] {U₁ : Matrix m m ℂ} {U₂ : Matrix n n ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup m ℂ) (hU₂ : U₂ ∈ Matrix.unitaryGroup n ℂ) :
    U₁ ⊗ₖ U₂ ∈ Matrix.unitaryGroup (m × n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU₁ hU₂
  rw [hU₁, hU₂, Matrix.one_kronecker_one]

private lemma kronMat_mem_unitaryGroup {a b : ℕ} {A : Matrix (Fin a) (Fin a) ℂ}
    {B : Matrix (Fin b) (Fin b) ℂ} (hA : A ∈ Matrix.unitaryGroup (Fin a) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin b) ℂ) :
    Matrix.kronMat A B ∈ Matrix.unitaryGroup (Fin (a * b)) ℂ := by
  rw [Matrix.kronMat_def, Matrix.reindex_apply]
  exact Matrix.submatrix_equiv_mem_unitary.mpr (kronecker_mem_unitaryGroup hA hB)

/-! ### Three-register Hilbert space and explicit unitary state evolution -/

/-- Joint computational basis `Fin (2 ^ ℓ) × Fin (2 ^ n) × Fin 2` for `(Pt, Pl, Ut)`. -/
abbrev ThreeRegIndex (ℓ n : ℕ) : Type := Fin (2 ^ ℓ) × Fin (2 ^ n) × Fin 2

/-- Total number of qubits $\ell + n + 1$ across the three registers. -/
def totalQubitCount (ℓ n : ℕ) : ℕ := ℓ + n + 1
lemma totalQubitCount_def (ℓ n : ℕ) : totalQubitCount ℓ n = ℓ + n + 1 := by rfl
theorem card_threeRegIndex (ℓ n : ℕ) :
    Fintype.card (ThreeRegIndex ℓ n) = 2 ^ totalQubitCount ℓ n := by
  simp only [Fintype.card_prod, Fintype.card_fin, totalQubitCount_def, pow_add, pow_one, mul_assoc]

/-- Initial state $|\psi_0\rangle = |0\rangle_{\text{Pt}} |0\rangle_{\text{Pl}}
|0\rangle_{\text{Ut}}$ in `EuclideanSpace ℂ (ThreeRegIndex ℓ n)`. -/
noncomputable def psi0State (ℓ n : ℕ) : EuclideanSpace ℂ (ThreeRegIndex ℓ n) :=
  EuclideanSpace.single ((0 : Fin (2 ^ ℓ)), (0 : Fin (2 ^ n)), (0 : Fin 2)) 1
lemma psi0State_def (ℓ n : ℕ) : psi0State ℓ n =
    EuclideanSpace.single ((0 : Fin (2 ^ ℓ)), (0 : Fin (2 ^ n)), (0 : Fin 2)) 1 := by rfl
@[simp] lemma psi0State_apply (ℓ n : ℕ) (x : ThreeRegIndex ℓ n) : (psi0State ℓ n).ofLp x =
    if x = ((0 : Fin (2 ^ ℓ)), (0 : Fin (2 ^ n)), (0 : Fin 2)) then 1 else 0 := by
  simp [psi0State_def]
theorem isNormalizedState_psi0State (ℓ n : ℕ) : IsNormalizedState (psi0State ℓ n) := by
  simp [psi0State_def, isNormalizedState_iff]

/-- Partition-register ket $\sum_{k=0}^{2^\ell - 1} \sqrt{w_\ell(k)} |k\rangle_{\text{Pt}}$
(`main.tex:559–561`). -/
noncomputable def partitionKet (ℓ : ℕ) : EuclideanSpace ℂ (Fin (2 ^ ℓ)) :=
  WithLp.toLp 2 fun k ↦ ((Real.sqrt (trigWidth ℓ k.val) : ℝ) : ℂ)
lemma partitionKet_def (ℓ : ℕ) : partitionKet ℓ =
    WithLp.toLp 2 fun k ↦ ((Real.sqrt (trigWidth ℓ k.val) : ℝ) : ℂ) := by rfl
@[simp] lemma partitionKet_apply (ℓ : ℕ) (k : Fin (2 ^ ℓ)) :
    (partitionKet ℓ).ofLp k = ((Real.sqrt (trigWidth ℓ k.val) : ℝ) : ℂ) := by rfl
theorem isNormalizedState_partitionKet (ℓ : ℕ) : IsNormalizedState (partitionKet ℓ) := by
  rw [isNormalizedState_iff, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    EuclideanSpace.norm_sq_eq]
  change (∑ k : Fin (2 ^ ℓ), ‖(partitionKet ℓ).ofLp k‖ ^ 2) = 1
  simp only [partitionKet_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsq (k : Fin (2 ^ ℓ)) : Real.sqrt (trigWidth ℓ k.val) ^ 2 = trigWidth ℓ k.val :=
    Real.sq_sqrt (trigWidth_nonneg k.isLt)
  simp_rw [hsq, Fin.sum_univ_eq_sum_range (fun k ↦ trigWidth ℓ k), sum_trigWidth]

/-- Unitary operator on the partition register sending $|0\rangle_{\text{Pt}}$ to
`partitionKet ℓ` via `QuantumQuery.unitaryFromZeroReal` (`main.tex:543, 558–565`). -/
noncomputable def prepPtUnitaryEquiv (ℓ : ℕ) :
    EuclideanSpace ℂ (Fin (2 ^ ℓ)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 ^ ℓ)) :=
  unitaryFromZeroReal (Nat.two_pow_pos ℓ) (partitionKet ℓ)
    ((isNormalizedState_iff _).mp (isNormalizedState_partitionKet ℓ))
    ⟨Real.sqrt (trigWidth ℓ 0), Real.sqrt_nonneg _, partitionKet_apply ℓ 0⟩
lemma prepPtUnitaryEquiv_def (ℓ : ℕ) : prepPtUnitaryEquiv ℓ =
    unitaryFromZeroReal (Nat.two_pow_pos ℓ) (partitionKet ℓ)
      ((isNormalizedState_iff _).mp (isNormalizedState_partitionKet ℓ))
      ⟨Real.sqrt (trigWidth ℓ 0), Real.sqrt_nonneg _, partitionKet_apply ℓ 0⟩ := by rfl

/-- Standard-basis unitary matrix of `prepPtUnitaryEquiv ℓ` on `Fin (2 ^ ℓ)`. -/
noncomputable def prepPtMatrix (ℓ : ℕ) : Matrix (Fin (2 ^ ℓ)) (Fin (2 ^ ℓ)) ℂ :=
  Matrix.toEuclideanLin.symm (prepPtUnitaryEquiv ℓ).toLinearIsometry.toLinearMap
lemma prepPtMatrix_def (ℓ : ℕ) : prepPtMatrix ℓ =
    Matrix.toEuclideanLin.symm (prepPtUnitaryEquiv ℓ).toLinearIsometry.toLinearMap := by rfl
theorem prepPtMatrix_mem_unitaryGroup (ℓ : ℕ) :
    prepPtMatrix ℓ ∈ Matrix.unitaryGroup (Fin (2 ^ ℓ)) ℂ := by
  rw [prepPtMatrix_def, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact (prepPtUnitaryEquiv ℓ).toMatrix_mem_unitaryGroup
    (EuclideanSpace.basisFun (Fin (2 ^ ℓ)) ℂ) (EuclideanSpace.basisFun (Fin (2 ^ ℓ)) ℂ)
private lemma prepPtMatrix_col_zero (ℓ : ℕ) (k : Fin (2 ^ ℓ)) :
    prepPtMatrix ℓ k 0 = ((Real.sqrt (trigWidth ℓ k.val) : ℝ) : ℂ) := by
  have hact : (prepPtMatrix ℓ).toEuclideanLin (EuclideanSpace.single (0 : Fin (2 ^ ℓ)) 1) =
      partitionKet ℓ := by
    rw [prepPtMatrix_def, Matrix.toEuclideanLin.apply_symm_apply]
    change prepPtUnitaryEquiv ℓ (EuclideanSpace.single (0 : Fin (2 ^ ℓ)) 1) = partitionKet ℓ
    rw [prepPtUnitaryEquiv_def]
    exact unitaryFromZeroReal_zero (Nat.two_pow_pos ℓ) (partitionKet ℓ)
      ((isNormalizedState_iff _).mp (isNormalizedState_partitionKet ℓ))
      ⟨Real.sqrt (trigWidth ℓ 0), Real.sqrt_nonneg _, partitionKet_apply ℓ 0⟩
  have hk := congrArg (fun v : EuclideanSpace ℂ (Fin (2 ^ ℓ)) ↦ v.ofLp k) hact
  rw [Matrix.toLpLin_apply 2 2] at hk
  change (∑ y : Fin (2 ^ ℓ), prepPtMatrix ℓ k y *
      (EuclideanSpace.single (0 : Fin (2 ^ ℓ)) (1 : ℂ)).ofLp y) = _ at hk
  rw [Finset.sum_eq_single (0 : Fin (2 ^ ℓ)) (fun y _ hy ↦ by simp [hy])
    (fun h0 ↦ absurd (Finset.mem_univ 0) h0)] at hk
  simpa using hk

/-- Partition-preparation unitary $U_{\mathrm{Pt}} \otimes I_{\mathrm{Pl},\mathrm{Ut}}$
taking $|\psi_0\rangle$ to $|\psi_1\rangle$ (`main.tex:543, 558–565`). -/
noncomputable def prepPtStepUnitary (ℓ n : ℕ) :
    Matrix (ThreeRegIndex ℓ n) (ThreeRegIndex ℓ n) ℂ :=
  prepPtMatrix ℓ ⊗ₖ (1 : Matrix (Fin (2 ^ n) × Fin 2) (Fin (2 ^ n) × Fin 2) ℂ)
lemma prepPtStepUnitary_def (ℓ n : ℕ) : prepPtStepUnitary ℓ n =
    prepPtMatrix ℓ ⊗ₖ (1 : Matrix (Fin (2 ^ n) × Fin 2) (Fin (2 ^ n) × Fin 2) ℂ) := by rfl
theorem prepPtStepUnitary_mem_unitaryGroup (ℓ n : ℕ) :
    prepPtStepUnitary ℓ n ∈ Matrix.unitaryGroup (ThreeRegIndex ℓ n) ℂ :=
  kronecker_mem_unitaryGroup (prepPtMatrix_mem_unitaryGroup ℓ) (Submonoid.one_mem _)

/-- Partition-prepared state $|\psi_1\rangle = \sum_k \sqrt{w_\ell(k)}
|k\rangle_{\text{Pt}} |0\rangle_{\text{Pl}} |0\rangle_{\text{Ut}}$. -/
noncomputable def psi1State (ℓ n : ℕ) : EuclideanSpace ℂ (ThreeRegIndex ℓ n) :=
  WithLp.toLp 2 fun ⟨k, h, u⟩ ↦
    if h = 0 ∧ u = 0 then ((Real.sqrt (trigWidth ℓ k.val) : ℝ) : ℂ) else 0
lemma psi1State_def (ℓ n : ℕ) : psi1State ℓ n = WithLp.toLp 2 fun ⟨k, h, u⟩ ↦
    if h = 0 ∧ u = 0 then ((Real.sqrt (trigWidth ℓ k.val) : ℝ) : ℂ) else 0 := by rfl
@[simp] lemma psi1State_apply (ℓ n : ℕ) (k : Fin (2 ^ ℓ)) (h : Fin (2 ^ n)) (u : Fin 2) :
    (psi1State ℓ n).ofLp (k, h, u) =
      if h = 0 ∧ u = 0 then ((Real.sqrt (trigWidth ℓ k.val) : ℝ) : ℂ) else 0 := by rfl
theorem prepPtStepUnitary_mulVec_psi0State (ℓ n : ℕ) :
    Matrix.mulVec (prepPtStepUnitary ℓ n) (psi0State ℓ n).ofLp = (psi1State ℓ n).ofLp := by
  ext ⟨k, h, u⟩
  dsimp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single ((0 : Fin (2 ^ ℓ)), (0 : Fin (2 ^ n)), (0 : Fin 2))
    (fun y _ hy ↦ by simp [psi0State_apply, hy]) (fun h0 ↦ absurd (Finset.mem_univ _) h0)]
  rw [prepPtStepUnitary_def, Matrix.kronecker_apply, psi0State_apply,
    ite_eq_left_iff.mpr (fun hc ↦ absurd rfl hc), mul_one, prepPtMatrix_col_zero,
    psi1State_apply, Matrix.one_apply]
  by_cases hhu : h = 0 ∧ u = 0
  · simp [hhu]
  · simp [hhu]
theorem toEuclideanLin_prepPtStepUnitary_psi0State (ℓ n : ℕ) :
    (prepPtStepUnitary ℓ n).toEuclideanLin (psi0State ℓ n) = psi1State ℓ n := by
  rw [Matrix.toLpLin_apply, prepPtStepUnitary_mulVec_psi0State]
theorem sum_sq_psi1State (ℓ n : ℕ) :
    ∑ x : ThreeRegIndex ℓ n, ‖(psi1State ℓ n).ofLp x‖ ^ 2 = 1 := by
  rw [Fintype.sum_prod_type]
  have hterm (k : Fin (2 ^ ℓ)) :
      (∑ y : Fin (2 ^ n) × Fin 2, ‖(psi1State ℓ n).ofLp (k, y)‖ ^ 2) = trigWidth ℓ k.val := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin (2 ^ n))
      (fun h _ hh ↦ by simp [psi1State_apply, hh]) (fun hh ↦ absurd (Finset.mem_univ 0) hh),
      Fin.sum_univ_two]
    simp [psi1State_apply, Real.sq_sqrt (trigWidth_nonneg k.isLt)]
  simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun k ↦ trigWidth ℓ k), sum_trigWidth]
theorem isNormalizedState_psi1State (ℓ n : ℕ) : IsNormalizedState (psi1State ℓ n) := by
  rw [isNormalizedState_iff, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    EuclideanSpace.norm_sq_eq]; exact sum_sq_psi1State ℓ n

/-- Amplitude $\sqrt{t'_\ell(k)^{c(h)}(1 - t'_\ell(k))^{n - c(h)}}$ of $|h\rangle_{\text{Pl}}$. -/
noncomputable def playerRotationState (ℓ n k : ℕ) (h : Fin (2 ^ n)) : ℝ :=
  Real.sqrt (betaIntegrand n (bitCount n h) (trigSample ℓ k))
lemma playerRotationState_def (ℓ n k : ℕ) (h : Fin (2 ^ n)) : playerRotationState ℓ n k h =
    Real.sqrt (betaIntegrand n (bitCount n h) (trigSample ℓ k)) := by rfl
lemma betaIntegrand_trigSample_nonneg (ℓ n m k : ℕ) :
    0 ≤ betaIntegrand n m (trigSample ℓ k) := by
  rw [betaIntegrand_def]; exact mul_nonneg (pow_nonneg (trigSample_nonneg ℓ k) m)
    (pow_nonneg (sub_nonneg.mpr (trigSample_le_one ℓ k)) (n - m))

/-- Grouping the rotated player register state by Hamming shells $H_m$ ($0 \le m \le n$). -/
theorem sum_playerRotationState_eq_hammingShell (ℓ n k : ℕ) (ξ : Fin (2 ^ n) → ℝ) :
    ∑ h : Fin (2 ^ n), playerRotationState ℓ n k h * ξ h =
      ∑ m ∈ Finset.range (n + 1),
        Real.sqrt (betaIntegrand n m (trigSample ℓ k)) * ∑ h ∈ hammingShell n m, ξ h := by
  rw [← sum_hammingShell (fun h ↦ playerRotationState ℓ n k h * ξ h)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun h hh ↦ by rw [playerRotationState_def, (mem_hammingShell h).mp hh]

theorem sum_sq_playerRotationState (ℓ n k : ℕ) :
    ∑ h : Fin (2 ^ n), (playerRotationState ℓ n k h) ^ 2 = 1 := by
  have hbinom := add_pow (trigSample ℓ k) (1 - trigSample ℓ k) n
  rw [add_sub_cancel, one_pow] at hbinom
  rw [← sum_hammingShell (fun h ↦ (playerRotationState ℓ n k h) ^ 2)]
  refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans hbinom.symm
  rw [Finset.sum_congr rfl fun h hh ↦ by
      rw [playerRotationState_def, (mem_hammingShell h).mp hh,
        Real.sq_sqrt (betaIntegrand_trigSample_nonneg ℓ n m k)],
    Finset.sum_const, card_hammingShell, nsmul_eq_mul, mul_comm, betaIntegrand_def]

/-! ### Example 1: $n = 2$ Hamming decomposition -/

lemma hammingShell_two_zero : hammingShell 2 0 = {0} := by decide
lemma hammingShell_two_one : hammingShell 2 1 = {1, 2} := by decide
lemma hammingShell_two_two : hammingShell 2 2 = {3} := by decide

/-- **Example 1**: for $n = 2$, the rotated player state decomposes
over $H_0 = \{00\}$, $H_1 = \{01, 10\}$, and $H_2 = \{11\}$. -/
theorem sum_playerRotationState_two (ℓ k : ℕ) (ξ : Fin (2 ^ 2) → ℝ) :
    ∑ h : Fin (2 ^ 2), playerRotationState ℓ 2 k h * ξ h =
      Real.sqrt ((1 - trigSample ℓ k) ^ 2) * (∑ h ∈ hammingShell 2 0, ξ h) +
        Real.sqrt (trigSample ℓ k * (1 - trigSample ℓ k)) * (∑ h ∈ hammingShell 2 1, ξ h) +
        Real.sqrt (trigSample ℓ k ^ 2) * (∑ h ∈ hammingShell 2 2, ξ h) := by
  rw [sum_playerRotationState_eq_hammingShell]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    betaIntegrand_zero_right, betaIntegrand_self]
  rw [show betaIntegrand 2 1 (trigSample ℓ k) = trigSample ℓ k * (1 - trigSample ℓ k) by
    rw [betaIntegrand_def]; ring]

/-! ### Explicit $n$-qubit player rotation matrix and controlled unitary evolution -/

/-- Tensor-power player rotation $R_y(\theta)^{\otimes n}$ via `Matrix.kroneckerPowerMat` is
unitary in $\mathrm{U}(2^n)$. -/
theorem kroneckerPowerMat_ryGate_mem_unitaryGroup (n : ℕ) (θ : ℝ) :
    Matrix.kroneckerPowerMat (ryGate θ) n ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  induction n with
  | zero => rw [Matrix.kroneckerPowerMat_zero]; exact Submonoid.one_mem _
  | succ n ih =>
    rw [Matrix.kroneckerPowerMat_succ]
    exact kronMat_mem_unitaryGroup ih (ryGate_mem_unitaryGroup θ)

/-- Hamming weight decomposes over the least-significant bit under `finProdFinEquiv.symm`. -/
lemma bitCount_finProdFinEquiv_symm {n : ℕ} (h : Fin (2 ^ (n + 1))) :
    let h' : Fin (2 ^ n * 2) := ⟨h.val, by rw [← pow_succ]; exact h.isLt⟩
    let p := finProdFinEquiv.symm h'
    bitCount (n + 1) h = bitCount n p.1 + p.2.val := by
  intro h' p
  have hkval : h.val = p.2.val + 2 * p.1.val :=
    (congrArg Fin.val (finProdFinEquiv.apply_symm_apply h')).symm
  have hz : (if h.val.testBit (0 : Fin (n + 1)).val then 1 else 0) = p.2.val := by
    rw [Fin.val_zero, hkval, Nat.testBit_zero]
    cases hp2 : p.2 using Fin.cases with
    | zero => simp
    | succ i =>
      have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt); subst hi; simp
  have hs (j : Fin n) : (if h.val.testBit j.succ.val then 1 else 0) =
      if p.1.val.testBit j.val then 1 else 0 := by
    rw [Fin.val_succ, hkval, Nat.testBit_add_one, show (p.2.val + 2 * p.1.val) / 2 = p.1.val by
      omega]
  rw [bitCount_def, show bitSupport (n + 1) h =
      Finset.univ.filter fun j : Fin (n + 1) ↦ h.val.testBit j.val by ext j; simp,
    Finset.card_filter, Fin.sum_univ_succ, hz]; simp_rw [hs]
  rw [← Finset.card_filter,
    ← show bitSupport n p.1 = Finset.univ.filter fun j : Fin n ↦ p.1.val.testBit j.val by
      ext j; simp,
    ← bitCount_def, add_comm]

/-- Applying `Matrix.kroneckerPowerMat (ryGate (controlledRotationAngle ℓ k.val)) n` to
$|0\rangle_{\text{Pl}}$ yields `playerRotationState ℓ n k.val h`. -/
theorem kroneckerPowerMat_ryGate_controlledRotationAngle_apply_zero {ℓ n : ℕ} (k : Fin (2 ^ ℓ))
    (h : Fin (2 ^ n)) :
    Matrix.kroneckerPowerMat (ryGate (controlledRotationAngle ℓ k.val)) n h 0 =
      ((playerRotationState ℓ n k.val h : ℝ) : ℂ) := by
  induction n with
  | zero =>
    have hh : h = 0 := Fin.ext (Nat.lt_one_iff.mp h.isLt); subst hh
    have hc : bitCount 0 (0 : Fin (2 ^ 0)) = 0 := by have := bitCount_le 0 0; omega
    simp [Matrix.kroneckerPowerMat_zero, playerRotationState_def, hc]
  | succ n ih =>
    let h' : Fin (2 ^ n * 2) := ⟨h.val, by rw [← pow_succ]; exact h.isLt⟩
    let p := finProdFinEquiv.symm h'
    have h0 : finProdFinEquiv.symm (0 : Fin (2 ^ n * 2)) =
        ((0 : Fin (2 ^ n)), (0 : Fin 2)) :=
      (Equiv.symm_apply_eq finProdFinEquiv).mpr (by ext; simp)
    have hstep :
        Matrix.kroneckerPowerMat (ryGate (controlledRotationAngle ℓ k.val)) (n + 1) h 0 =
          Matrix.kronMat
            (Matrix.kroneckerPowerMat (ryGate (controlledRotationAngle ℓ k.val)) n)
            (ryGate (controlledRotationAngle ℓ k.val)) h' (0 : Fin (2 ^ n * 2)) := by
      rw [Matrix.kroneckerPowerMat_succ]; rfl
    rw [hstep, Matrix.kronMat_apply, h0, ih p.1]
    have hvec := ryGate_controlledRotationAngle_zero k.isLt
    have hry0 : ryGate (controlledRotationAngle ℓ k.val) 0 0 =
        (Real.sqrt (1 - trigSample ℓ k.val) : ℂ) := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hvec 0
    have hry1 : ryGate (controlledRotationAngle ℓ k.val) 1 0 =
        (Real.sqrt (trigSample ℓ k.val) : ℂ) := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hvec 1
    have hbc : bitCount (n + 1) h = bitCount n p.1 + p.2.val := bitCount_finProdFinEquiv_symm h
    have hba := bitCount_le n p.1
    cases hp2 : p.2 using Fin.cases with
    | zero =>
      rw [hp2] at hbc; simp only [Fin.val_zero, Nat.add_zero] at hbc
      change ((playerRotationState ℓ n k.val p.1 : ℝ) : ℂ) *
          ryGate (controlledRotationAngle ℓ k.val) 0 0 = _
      rw [hry0, ← Complex.ofReal_mul, playerRotationState_def, playerRotationState_def,
        ← Real.sqrt_mul (betaIntegrand_trigSample_nonneg _ _ _ _)]; congr 2
      rw [betaIntegrand_def, betaIntegrand_def, hbc,
        show n + 1 - bitCount n p.1 = (n - bitCount n p.1) + 1 by omega, pow_succ]; ring
    | succ i =>
      have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt); subst hi
      rw [hp2] at hbc; simp only [Fin.val_succ, Fin.val_zero, zero_add] at hbc
      change ((playerRotationState ℓ n k.val p.1 : ℝ) : ℂ) *
          ryGate (controlledRotationAngle ℓ k.val) 1 0 = _
      rw [hry1, ← Complex.ofReal_mul, playerRotationState_def, playerRotationState_def,
        ← Real.sqrt_mul (betaIntegrand_trigSample_nonneg _ _ _ _)]; congr 2
      rw [betaIntegrand_def, betaIntegrand_def, hbc,
        show n + 1 - (bitCount n p.1 + 1) = n - bitCount n p.1 by omega, pow_succ]; ring

/-- **Example 1** (`\label{ex:rotationexample}`, `main.tex:608–616`): explicit two-qubit ket
$(\sqrt{1 - t'_\ell(k)} |0\rangle + \sqrt{t'_\ell(k)} |1\rangle)^{\otimes 2}$ in
`EuclideanSpace ℂ (Fin (2 ^ 2))`. -/
theorem toEuclideanLin_kroneckerPowerMat_ryGate_two_basis {ℓ : ℕ} (k : Fin (2 ^ ℓ)) :
    (Matrix.kroneckerPowerMat (ryGate (controlledRotationAngle ℓ k.val)) 2).toEuclideanLin
        (EuclideanSpace.single (0 : Fin (2 ^ 2)) (1 : ℂ)) =
      ((Real.sqrt ((1 - trigSample ℓ k.val) ^ 2) : ℝ) : ℂ) •
          EuclideanSpace.single (0 : Fin (2 ^ 2)) (1 : ℂ) +
        ((Real.sqrt (trigSample ℓ k.val * (1 - trigSample ℓ k.val)) : ℝ) : ℂ) •
          EuclideanSpace.single (1 : Fin (2 ^ 2)) (1 : ℂ) +
        ((Real.sqrt (trigSample ℓ k.val * (1 - trigSample ℓ k.val)) : ℝ) : ℂ) •
          EuclideanSpace.single (2 : Fin (2 ^ 2)) (1 : ℂ) +
        ((Real.sqrt (trigSample ℓ k.val ^ 2) : ℝ) : ℂ) •
          EuclideanSpace.single (3 : Fin (2 ^ 2)) (1 : ℂ) := by
  ext h
  rw [Matrix.toLpLin_apply 2 2]
  change (∑ y : Fin (2 ^ 2),
      Matrix.kroneckerPowerMat (ryGate (controlledRotationAngle ℓ k.val)) 2 h y *
        (EuclideanSpace.single (0 : Fin (2 ^ 2)) (1 : ℂ)).ofLp y) = _
  rw [Finset.sum_eq_single (0 : Fin (2 ^ 2)) (fun y _ hy ↦ by simp [hy])
    (fun h0 ↦ absurd (Finset.mem_univ 0) h0)]
  simp only [PiLp.single_apply, ↓reduceIte, mul_one,
    kroneckerPowerMat_ryGate_controlledRotationAngle_apply_zero, playerRotationState_def]
  fin_cases h <;>
    simp [show bitCount 2 (0 : Fin (2 ^ 2)) = 0 by decide,
      show bitCount 2 (1 : Fin (2 ^ 2)) = 1 by decide,
      show bitCount 2 (2 : Fin (2 ^ 2)) = 1 by decide,
      show bitCount 2 (3 : Fin (2 ^ 2)) = 2 by decide, betaIntegrand_def, mul_comm]

/-- **Example 1** (`\label{ex:rotationexample}`, `main.tex:630–638`): Hamming-shell form over
$H_0 = \{00\}$, $H_1 = \{01, 10\}$, and $H_2 = \{11\}$. -/
theorem toEuclideanLin_kroneckerPowerMat_ryGate_two_hammingShell {ℓ : ℕ} (k : Fin (2 ^ ℓ)) :
    (Matrix.kroneckerPowerMat (ryGate (controlledRotationAngle ℓ k.val)) 2).toEuclideanLin
        (EuclideanSpace.single (0 : Fin (2 ^ 2)) (1 : ℂ)) =
      ((Real.sqrt ((1 - trigSample ℓ k.val) ^ 2) : ℝ) : ℂ) •
          (∑ h ∈ hammingShell 2 0, EuclideanSpace.single h (1 : ℂ)) +
        ((Real.sqrt (trigSample ℓ k.val * (1 - trigSample ℓ k.val)) : ℝ) : ℂ) •
          (∑ h ∈ hammingShell 2 1, EuclideanSpace.single h (1 : ℂ)) +
        ((Real.sqrt (trigSample ℓ k.val ^ 2) : ℝ) : ℂ) •
          (∑ h ∈ hammingShell 2 2, EuclideanSpace.single h (1 : ℂ)) := by
  have h12 : (1 : Fin (2 ^ 2)) ≠ 2 := by decide
  rw [toEuclideanLin_kroneckerPowerMat_ryGate_two_basis, hammingShell_two_zero,
    hammingShell_two_one, hammingShell_two_two, Finset.sum_singleton, Finset.sum_pair h12,
    Finset.sum_singleton, smul_add]
  abel

/-- Controlled player-rotation unitary on `ThreeRegIndex ℓ n`. -/
noncomputable def step1RotUnitary (ℓ n : ℕ) : Matrix (ThreeRegIndex ℓ n) (ThreeRegIndex ℓ n) ℂ :=
  Matrix.of fun x y ↦ if x.1 = y.1 then
    (Matrix.kroneckerPowerMat (ryGate (controlledRotationAngle ℓ x.1.val)) n ⊗ₖ
      (1 : Matrix (Fin 2) (Fin 2) ℂ)) x.2 y.2 else 0
lemma step1RotUnitary_def (ℓ n : ℕ) : step1RotUnitary ℓ n = Matrix.of fun x y ↦
    if x.1 = y.1 then (Matrix.kroneckerPowerMat (ryGate (controlledRotationAngle ℓ x.1.val)) n ⊗ₖ
      (1 : Matrix (Fin 2) (Fin 2) ℂ)) x.2 y.2 else 0 := by rfl
lemma step1RotUnitary_apply (ℓ n : ℕ) (x y : ThreeRegIndex ℓ n) :
    step1RotUnitary ℓ n x y = if x.1 = y.1 then
      (Matrix.kroneckerPowerMat (ryGate (controlledRotationAngle ℓ x.1.val)) n ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) x.2 y.2 else 0 := by rfl
theorem step1RotUnitary_mem_unitaryGroup (ℓ n : ℕ) :
    step1RotUnitary ℓ n ∈ Matrix.unitaryGroup (ThreeRegIndex ℓ n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; ext ⟨k₁, y₁⟩ ⟨k₂, y₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hk : k₁ = k₂
  · subst hk; rw [Finset.sum_eq_single k₁ (fun k' _ hk' ↦ by
        simp [step1RotUnitary_apply, Matrix.star_apply, Ne.symm hk'])
      (fun h ↦ absurd (Finset.mem_univ k₁) h)]
    have hblk := Matrix.mem_unitaryGroup_iff.mp (kronecker_mem_unitaryGroup
      (kroneckerPowerMat_ryGate_mem_unitaryGroup n (controlledRotationAngle ℓ k₁.val))
      (Submonoid.one_mem (Matrix.unitaryGroup (Fin 2) ℂ)))
    simpa [Matrix.mul_apply, Matrix.star_apply, step1RotUnitary_apply,
      Matrix.one_apply, Prod.ext_iff] using congrFun (congrFun hblk y₁) y₂
  · rw [Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun p' _ ↦ by
        simp only [step1RotUnitary_apply, Matrix.star_apply]
        split_ifs with h1 h2 <;> [exact absurd (h1.trans h2.symm) hk; simp; simp; simp],
      Matrix.one_apply, ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Prod.fst h) hk]

/-- Reindexing equivalence isolating qubit `r` of `Pl` alongside `Pt`, the remaining player
qubits, and `Ut`. -/
def splitPlayerQubitEquiv (ℓ n : ℕ) (r : Fin n) :
    ThreeRegIndex ℓ n ≃
      (Fin (2 ^ ℓ) × Fin 2) × (({j : Fin n // j ≠ r} → Fin 2) × Fin 2) where
  toFun p :=
    let v := (Matrix.finTupleProdEquiv 2 n).symm p.2.1
    ((p.1, v r), (fun j ↦ v j.1, p.2.2))
  invFun q :=
    (q.1.1, Matrix.finTupleProdEquiv 2 n fun j ↦ if hj : j = r then q.1.2 else q.2.1 ⟨j, hj⟩,
      q.2.2)
  left_inv p := by
    rcases p with ⟨k, h, u⟩
    dsimp only
    congr 1; congr 1
    conv_rhs => rw [← (Matrix.finTupleProdEquiv 2 n).apply_symm_apply h]
    congr 1
    ext j
    split_ifs with hj
    · subst hj; rfl
    · rfl
  right_inv q := by
    rcases q with ⟨⟨k, b⟩, ⟨g, u⟩⟩
    dsimp only
    rw [(Matrix.finTupleProdEquiv 2 n).symm_apply_apply]
    refine Prod.ext (Prod.ext rfl (by simp)) (Prod.ext (funext fun j ↦ ?_) rfl)
    simp [j.2]

/-- Single controlled-rotation step applying `controlledRotationCircuit ℓ` to `(Pt, Pl_r)`
while acting as identity on the remaining player qubits and `Ut` (`main.tex:583`). -/
noncomputable def singleQubitStep1Gate (ℓ n : ℕ) (r : Fin n) :
    Matrix (ThreeRegIndex ℓ n) (ThreeRegIndex ℓ n) ℂ :=
  Matrix.reindex (splitPlayerQubitEquiv ℓ n r).symm (splitPlayerQubitEquiv ℓ n r).symm
    (controlledRotationCircuit ℓ ⊗ₖ
      (1 : Matrix (({j : Fin n // j ≠ r} → Fin 2) × Fin 2)
        (({j : Fin n // j ≠ r} → Fin 2) × Fin 2) ℂ))
lemma singleQubitStep1Gate_def (ℓ n : ℕ) (r : Fin n) :
    singleQubitStep1Gate ℓ n r =
      Matrix.reindex (splitPlayerQubitEquiv ℓ n r).symm (splitPlayerQubitEquiv ℓ n r).symm
        (controlledRotationCircuit ℓ ⊗ₖ
          (1 : Matrix (({j : Fin n // j ≠ r} → Fin 2) × Fin 2)
            (({j : Fin n // j ≠ r} → Fin 2) × Fin 2) ℂ)) := by rfl
theorem singleQubitStep1Gate_mem_unitaryGroup (ℓ n : ℕ) (r : Fin n) :
    singleQubitStep1Gate ℓ n r ∈ Matrix.unitaryGroup (ThreeRegIndex ℓ n) ℂ := by
  rw [singleQubitStep1Gate_def, Matrix.reindex_apply]
  exact Matrix.submatrix_equiv_mem_unitary.mpr (kronecker_mem_unitaryGroup
    (controlledRotationCircuit_mem_unitaryGroup ℓ) (Submonoid.one_mem _))

private lemma singleQubitStep1Gate_apply (ℓ n : ℕ) (r : Fin n)
    (k₁ k₂ : Fin (2 ^ ℓ)) (h₁ h₂ : Fin (2 ^ n)) (u₁ u₂ : Fin 2) :
    singleQubitStep1Gate ℓ n r (k₁, h₁, u₁) (k₂, h₂, u₂) =
      let v₁ := (Matrix.finTupleProdEquiv 2 n).symm h₁
      let v₂ := (Matrix.finTupleProdEquiv 2 n).symm h₂
      if k₁ = k₂ ∧ u₁ = u₂ ∧ (∀ j : Fin n, j ≠ r → v₁ j = v₂ j) then
        ryGate (controlledRotationAngle ℓ k₁.val) (v₁ r) (v₂ r)
      else 0 := by
  rw [singleQubitStep1Gate_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  change controlledRotationCircuit ℓ
      (k₁, (Matrix.finTupleProdEquiv 2 n).symm h₁ r)
      (k₂, (Matrix.finTupleProdEquiv 2 n).symm h₂ r) *
    (1 : Matrix (({j : Fin n // j ≠ r} → Fin 2) × Fin 2)
      (({j : Fin n // j ≠ r} → Fin 2) × Fin 2) ℂ)
      (fun j ↦ (Matrix.finTupleProdEquiv 2 n).symm h₁ j.1, u₁)
      (fun j ↦ (Matrix.finTupleProdEquiv 2 n).symm h₂ j.1, u₂) = _
  rw [controlledRotationCircuit_apply, Matrix.one_apply]
  have hprod_eq :
      ((fun j : {j : Fin n // j ≠ r} ↦ (Matrix.finTupleProdEquiv 2 n).symm h₁ j.1, u₁) =
        (fun j : {j : Fin n // j ≠ r} ↦ (Matrix.finTupleProdEquiv 2 n).symm h₂ j.1, u₂)) ↔
      (u₁ = u₂ ∧ ∀ j : Fin n, j ≠ r →
        (Matrix.finTupleProdEquiv 2 n).symm h₁ j =
          (Matrix.finTupleProdEquiv 2 n).symm h₂ j) := by
    simp only [Prod.ext_iff, funext_iff, Subtype.forall, and_comm]
  simp only [hprod_eq]
  by_cases hk : k₁ = k₂ <;>
    by_cases hrest : u₁ = u₂ ∧ ∀ j : Fin n, j ≠ r →
      (Matrix.finTupleProdEquiv 2 n).symm h₁ j = (Matrix.finTupleProdEquiv 2 n).symm h₂ j <;>
    simp [hk, hrest]

private lemma list_take_finRange_succ (n t : ℕ) (ht : t < n) :
    (List.finRange n).take (t + 1) = (List.finRange n).take t ++ [⟨t, ht⟩] := by
  refine List.ext_getElem? fun i ↦ ?_
  rcases lt_trichotomy i t with hlt | rfl | hgt
  · have hi1 : i < t + 1 := by omega
    have hlen : i < ((List.finRange n).take t).length := by simp; omega
    rw [List.getElem?_append_left hlen, List.getElem?_take, List.getElem?_take]
    simp only [hi1, hlt, ↓reduceIte]
  · have hlen : ((List.finRange n).take i).length = i := by simp [Nat.le_of_lt ht]
    rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self, List.getElem?_take]
    simp [ht]
  · have hlen : ((List.finRange n).take t).length = t := by simp [Nat.le_of_lt ht]
    have hnot : ¬ i < t + 1 := by omega
    have hnone : ([⟨t, ht⟩] : List (Fin n))[i - t]? = none :=
      List.getElem?_eq_none (by simp; omega)
    rw [List.getElem?_append_right (by rw [hlen]; omega), hlen, hnone, List.getElem?_take]
    simp only [hnot, ↓reduceIte]

private lemma take_singleQubitStep1Gate_prod_apply (ℓ n t : ℕ) (ht : t ≤ n)
    (k₁ k₂ : Fin (2 ^ ℓ)) (h₁ h₂ : Fin (2 ^ n)) (u₁ u₂ : Fin 2) :
    (((List.finRange n).take t).map (singleQubitStep1Gate ℓ n)).prod
        (k₁, h₁, u₁) (k₂, h₂, u₂) =
      let v₁ := (Matrix.finTupleProdEquiv 2 n).symm h₁
      let v₂ := (Matrix.finTupleProdEquiv 2 n).symm h₂
      if k₁ = k₂ ∧ u₁ = u₂ ∧ (∀ j : Fin n, t ≤ j.val → v₁ j = v₂ j) then
        ∏ j : Fin n,
          if j.val < t then ryGate (controlledRotationAngle ℓ k₁.val) (v₁ j) (v₂ j) else 1
      else 0 := by
  induction t generalizing k₁ k₂ h₁ h₂ u₁ u₂ with
  | zero =>
    simp only [List.take_zero, List.map_nil, List.prod_nil, Nat.zero_le, forall_const,
      Nat.not_lt_zero, ↓reduceIte, Finset.prod_const_one, Matrix.one_apply, Prod.mk.injEq]
    have heq : (k₁ = k₂ ∧ h₁ = h₂ ∧ u₁ = u₂) ↔
        (k₁ = k₂ ∧ u₁ = u₂ ∧ ∀ j : Fin n,
          (Matrix.finTupleProdEquiv 2 n).symm h₁ j =
            (Matrix.finTupleProdEquiv 2 n).symm h₂ j) := by
      rw [← funext_iff, Equiv.apply_eq_iff_eq]; tauto
    by_cases hc : k₁ = k₂ ∧ h₁ = h₂ ∧ u₁ = u₂
    · simp [hc]
    · have hnc : ¬ (k₁ = k₂ ∧ u₁ = u₂ ∧ ∀ j : Fin n,
          (Matrix.finTupleProdEquiv 2 n).symm h₁ j =
            (Matrix.finTupleProdEquiv 2 n).symm h₂ j) := fun h ↦ hc (heq.mpr h)
      simp [hc, hnc]
  | succ t ih =>
    have ht0 : t < n := ht
    let r₀ : Fin n := ⟨t, ht0⟩
    rw [list_take_finRange_succ n t ht0, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, Matrix.mul_apply]
    let v₁ := (Matrix.finTupleProdEquiv 2 n).symm h₁
    let v₂ := (Matrix.finTupleProdEquiv 2 n).symm h₂
    let v' : Fin n → Fin 2 := fun j ↦ if j = r₀ then v₁ r₀ else v₂ j
    let h' : Fin (2 ^ n) := Matrix.finTupleProdEquiv 2 n v'
    have hv' : (Matrix.finTupleProdEquiv 2 n).symm h' = v' :=
      (Matrix.finTupleProdEquiv 2 n).symm_apply_apply v'
    by_cases hc : k₁ = k₂ ∧ u₁ = u₂ ∧ ∀ j : Fin n, t + 1 ≤ j.val → v₁ j = v₂ j
    · rcases hc with ⟨rfl, rfl, hge⟩
      have hsum_single :
          (∑ p : ThreeRegIndex ℓ n,
            (((List.finRange n).take t).map (singleQubitStep1Gate ℓ n)).prod (k₁, h₁, u₁) p *
              singleQubitStep1Gate ℓ n r₀ p (k₁, h₂, u₁)) =
            (((List.finRange n).take t).map (singleQubitStep1Gate ℓ n)).prod
                (k₁, h₁, u₁) (k₁, h', u₁) *
              singleQubitStep1Gate ℓ n r₀ (k₁, h', u₁) (k₁, h₂, u₁) := by
        refine Finset.sum_eq_single (k₁, h', u₁) (fun ⟨kp, hp, up⟩ _ hpne ↦ ?_)
          (fun hm ↦ absurd (Finset.mem_univ _) hm)
        rw [ih (Nat.le_of_lt ht0) k₁ kp h₁ hp u₁ up,
          singleQubitStep1Gate_apply ℓ n r₀ kp k₁ hp h₂ up u₁]
        by_cases hp1 : k₁ = kp ∧ u₁ = up ∧ ∀ j : Fin n, t ≤ j.val →
            (Matrix.finTupleProdEquiv 2 n).symm h₁ j = (Matrix.finTupleProdEquiv 2 n).symm hp j
        · by_cases hp2 : kp = k₁ ∧ up = u₁ ∧ ∀ j : Fin n, j ≠ r₀ →
              (Matrix.finTupleProdEquiv 2 n).symm hp j = (Matrix.finTupleProdEquiv 2 n).symm h₂ j
          · exfalso; apply hpne
            rcases hp1 with ⟨rfl, rfl, hpa⟩; rcases hp2 with ⟨_, _, hpb⟩
            have hvp : (Matrix.finTupleProdEquiv 2 n).symm hp = v' := by
              funext j; dsimp only [v']
              split_ifs with hj
              · subst hj; exact (hpa r₀ (le_refl t)).symm
              · exact hpb j hj
            have hpeq : hp = h' := (Equiv.symm_apply_eq _).mp hvp
            simp [hpeq]
          · simp [hp2]
        · simp [hp1]
      rw [hsum_single, ih (Nat.le_of_lt ht0) k₁ k₁ h₁ h' u₁ u₁,
        singleQubitStep1Gate_apply ℓ n r₀ k₁ k₁ h' h₂ u₁ u₁, hv']
      have hc1 : ∀ j : Fin n, t ≤ j.val →
          (Matrix.finTupleProdEquiv 2 n).symm h₁ j = v' j := by
        intro j hj
        dsimp only [v']; split_ifs with hjr
        · subst hjr; rfl
        · exact hge j (by have : j.val ≠ t := fun ht' ↦ hjr (Fin.ext ht'); omega)
      have hc2 : ∀ j : Fin n, j ≠ r₀ →
          v' j = (Matrix.finTupleProdEquiv 2 n).symm h₂ j :=
        fun j hjr ↦ by dsimp only [v', v₂]; simp [hjr]
      have hge' : ∀ j : Fin n, t + 1 ≤ j.val →
          (Matrix.finTupleProdEquiv 2 n).symm h₁ j = (Matrix.finTupleProdEquiv 2 n).symm h₂ j :=
        hge
      simp only [eq_true hc1, eq_true hc2, eq_true hge', true_and, ↓reduceIte]
      have hvr' : v' r₀ = v₁ r₀ := by simp [v']
      rw [hvr']
      have hprod1 : (∏ j : Fin n, if j.val < t then
            ryGate (controlledRotationAngle ℓ k₁.val) (v₁ j) (v' j) else 1) =
          ∏ j ∈ Finset.univ.erase r₀, if j.val < t then
            ryGate (controlledRotationAngle ℓ k₁.val) (v₁ j) (v₂ j) else 1 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
        have hr0_lt : ¬ r₀.val < t := by simp [r₀]
        simp only [hr0_lt, ↓reduceIte, one_mul]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjr : j ≠ r₀ := (Finset.mem_erase.mp hj).1
        dsimp only [v']; simp [hjr]
      have hprod2 : (∏ j : Fin n, if j.val < t + 1 then
            ryGate (controlledRotationAngle ℓ k₁.val) (v₁ j) (v₂ j) else 1) =
          (∏ j ∈ Finset.univ.erase r₀, if j.val < t then
            ryGate (controlledRotationAngle ℓ k₁.val) (v₁ j) (v₂ j) else 1) *
            ryGate (controlledRotationAngle ℓ k₁.val) (v₁ r₀) (v₂ r₀) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀), mul_comm]
        have hr0_lt : r₀.val < t + 1 := by simp [r₀]
        simp only [hr0_lt, ↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjr : j.val ≠ t := fun hvt ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hvt)
        have hiff : j.val < t + 1 ↔ j.val < t := by omega
        simp [hiff]
      rw [hprod1, hprod2]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
      refine Finset.sum_eq_zero fun ⟨kp, hp, up⟩ _ ↦ ?_
      rw [ih (Nat.le_of_lt ht0) k₁ kp h₁ hp u₁ up,
        singleQubitStep1Gate_apply ℓ n r₀ kp k₂ hp h₂ up u₂]
      by_cases h1 : k₁ = kp ∧ u₁ = up ∧ ∀ j : Fin n, t ≤ j.val →
          (Matrix.finTupleProdEquiv 2 n).symm h₁ j = (Matrix.finTupleProdEquiv 2 n).symm hp j
      · by_cases h2 : kp = k₂ ∧ up = u₂ ∧ ∀ j : Fin n, j ≠ r₀ →
            (Matrix.finTupleProdEquiv 2 n).symm hp j = (Matrix.finTupleProdEquiv 2 n).symm h₂ j
        · exfalso; apply hc
          rcases h1 with ⟨rfl, rfl, hpa⟩; rcases h2 with ⟨rfl, rfl, hpb⟩
          refine ⟨rfl, rfl, fun j hj ↦ ?_⟩
          have hjr : j ≠ r₀ := fun hjr ↦ by subst hjr; simp [r₀] at hj
          exact (hpa j (by omega)).trans (hpb j hjr)
        · simp [h2]
      · simp [h1]

/-- Circuit decomposition (`main.tex:583`): the $n$-qubit product of single-qubit controlled
rotations `singleQubitStep1Gate ℓ n r` equals `step1RotUnitary ℓ n`. -/
theorem list_prod_singleQubitStep1Gate_eq_step1RotUnitary (ℓ n : ℕ) :
    ((List.finRange n).map (singleQubitStep1Gate ℓ n)).prod = step1RotUnitary ℓ n := by
  ext ⟨k₁, h₁, u₁⟩ ⟨k₂, h₂, u₂⟩
  have htake : (List.finRange n).take n = List.finRange n :=
    List.take_of_length_le (by simp)
  rw [← htake, take_singleQubitStep1Gate_prod_apply ℓ n n (le_refl n) k₁ k₂ h₁ h₂ u₁ u₂,
    step1RotUnitary_apply]
  have hnle : ∀ j : Fin n, n ≤ j.val →
      (Matrix.finTupleProdEquiv 2 n).symm h₁ j =
        (Matrix.finTupleProdEquiv 2 n).symm h₂ j := fun j hj ↦ absurd j.isLt (not_lt_of_ge hj)
  by_cases hku : k₁ = k₂ ∧ u₁ = u₂
  · rcases hku with ⟨rfl, rfl⟩
    simp only [eq_true hnle, true_and, ↓reduceIte, Matrix.kronecker_apply, Matrix.one_apply,
      mul_one]
    have hjlt (j : Fin n) : j.val < n := j.isLt
    simp only [hjlt, ↓reduceIte]
    have hmat := Matrix.kroneckerPowerMat_eq_reindex
      (ryGate (controlledRotationAngle ℓ k₁.val)) n
    have hentry := congrFun (congrFun hmat h₁) h₂
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerPower_apply] at hentry
    exact hentry.symm
  · have hnk : ¬ (k₁ = k₂ ∧ u₁ = u₂ ∧ ∀ j : Fin n, n ≤ j.val →
        (Matrix.finTupleProdEquiv 2 n).symm h₁ j =
          (Matrix.finTupleProdEquiv 2 n).symm h₂ j) := fun h ↦ hku ⟨h.1, h.2.1⟩
    simp only [hnk, ↓reduceIte]
    by_cases hk : k₁ = k₂
    · have hu : u₁ ≠ u₂ := fun h ↦ hku ⟨hk, h⟩
      simp [hk, hu]
    · simp [hk]

/-- Elementary controlled and unconditional rotation gate count $n(\ell + 1)$. -/
def rotCircuitGateCount (ℓ n : ℕ) : ℕ := n * controlledRotationGateCount ℓ
lemma rotCircuitGateCount_def (ℓ n : ℕ) :
    rotCircuitGateCount ℓ n = n * controlledRotationGateCount ℓ := by rfl
theorem rotCircuitGateCount_eq (ℓ n : ℕ) : rotCircuitGateCount ℓ n = n * (ℓ + 1) := by
  rw [rotCircuitGateCount_def, controlledRotationGateCount_def]

/-- Quantum state $|\psi_2\rangle$ after controlled player-register rotations. -/
noncomputable def psi2State (ℓ n : ℕ) : EuclideanSpace ℂ (ThreeRegIndex ℓ n) :=
  WithLp.toLp 2 fun ⟨k, h, u⟩ ↦ if u = 0 then ((Real.sqrt (trigWidth ℓ k.val *
    betaIntegrand n (bitCount n h) (trigSample ℓ k.val)) : ℝ) : ℂ) else 0
lemma psi2State_def (ℓ n : ℕ) : psi2State ℓ n = WithLp.toLp 2 fun ⟨k, h, u⟩ ↦ if u = 0 then
    ((Real.sqrt (trigWidth ℓ k.val *
      betaIntegrand n (bitCount n h) (trigSample ℓ k.val)) : ℝ) : ℂ) else 0 := by rfl
@[simp] lemma psi2State_apply (ℓ n : ℕ) (k : Fin (2 ^ ℓ)) (h : Fin (2 ^ n)) (u : Fin 2) :
    (psi2State ℓ n).ofLp (k, h, u) = if u = 0 then ((Real.sqrt (trigWidth ℓ k.val *
      betaIntegrand n (bitCount n h) (trigSample ℓ k.val)) : ℝ) : ℂ) else 0 := by rfl
lemma psi2State_apply_zero (ℓ n : ℕ) (k : Fin (2 ^ ℓ)) (h : Fin (2 ^ n)) :
    (psi2State ℓ n).ofLp (k, h, 0) =
      ((Real.sqrt (trigWidth ℓ k.val) * playerRotationState ℓ n k.val h : ℝ) : ℂ) := by
  simp only [psi2State_apply, ↓reduceIte, playerRotationState_def]
  congr 1; exact Real.sqrt_mul (trigWidth_nonneg k.isLt) _
theorem step1RotUnitary_mulVec_psi1State (ℓ n : ℕ) :
    Matrix.mulVec (step1RotUnitary ℓ n) (psi1State ℓ n).ofLp = (psi2State ℓ n).ofLp := by
  ext ⟨k, h, u⟩
  change (∑ y : ThreeRegIndex ℓ n, step1RotUnitary ℓ n (k, h, u) y * (psi1State ℓ n).ofLp y) = _
  rw [Finset.sum_eq_single (k, (0 : Fin (2 ^ n)), (0 : Fin 2)) (fun ⟨k', h', u'⟩ _ hy ↦ by
      by_cases hk : k = k'
      · subst hk; have hne : ¬ (h' = 0 ∧ u' = 0) := fun h0 ↦ hy (by simp [h0.1, h0.2])
        rw [psi1State_apply, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne), mul_zero]
      · simp [step1RotUnitary_apply, hk]) (fun hk ↦ absurd (Finset.mem_univ _) hk),
    step1RotUnitary_apply, ite_eq_left_iff.mpr (fun hc ↦ absurd rfl hc), Matrix.kronecker_apply,
    psi1State_apply, ite_eq_left_iff.mpr (fun hc ↦ absurd ⟨rfl, rfl⟩ hc),
    kroneckerPowerMat_ryGate_controlledRotationAngle_apply_zero k h]
  revert u; rw [Fin.forall_fin_two]; constructor
  · rw [Matrix.one_apply_eq, mul_one, psi2State_apply_zero, ← Complex.ofReal_mul, mul_comm]
  · simp [psi2State_apply]
theorem toEuclideanLin_step1RotUnitary_psi1State (ℓ n : ℕ) :
    (step1RotUnitary ℓ n).toEuclideanLin (psi1State ℓ n) = psi2State ℓ n := by
  rw [Matrix.toLpLin_apply, step1RotUnitary_mulVec_psi1State]
theorem toEuclideanLin_list_prod_singleQubitStep1Gate_psi1State (ℓ n : ℕ) :
    ((List.finRange n).map (singleQubitStep1Gate ℓ n)).prod.toEuclideanLin (psi1State ℓ n) =
      psi2State ℓ n := by
  rw [list_prod_singleQubitStep1Gate_eq_step1RotUnitary, toEuclideanLin_step1RotUnitary_psi1State]
theorem isNormalizedState_psi2State (ℓ n : ℕ) : IsNormalizedState (psi2State ℓ n) := by
  rw [show psi2State ℓ n = Matrix.UnitaryGroup.toLinearIsometryEquiv
      ⟨step1RotUnitary ℓ n, step1RotUnitary_mem_unitaryGroup ℓ n⟩ (psi1State ℓ n) by
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, step1RotUnitary_mulVec_psi1State]]
  exact (isNormalizedState_psi1State ℓ n).map_linearIsometryEquiv _
theorem sum_sq_psi2State (ℓ n : ℕ) :
    ∑ x : ThreeRegIndex ℓ n, ‖(psi2State ℓ n).ofLp x‖ ^ 2 = 1 := by
  rw [← EuclideanSpace.norm_sq_eq]; exact (isNormalizedState_psi2State ℓ n).norm_sq_eq_one

/-- Single-qubit utility state $|W(h)\rangle = \sqrt{1 - \hat{W}(h)}|0\rangle +
\sqrt{\hat{W}(h)}|1\rangle$ in `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def utilityKet {n : ℕ} (G : CooperativeGame (Fin (n + 1))) (i : Fin (n + 1))
    (Wmax : ℝ) (h : Fin (2 ^ n)) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![(Real.sqrt (1 - normalizedMarginal G i Wmax h) : ℂ),
    (Real.sqrt (normalizedMarginal G i Wmax h) : ℂ)]
lemma utilityKet_def {n : ℕ} (G : CooperativeGame (Fin (n + 1))) (i : Fin (n + 1))
    (Wmax : ℝ) (h : Fin (2 ^ n)) : utilityKet G i Wmax h = WithLp.toLp 2
      ![(Real.sqrt (1 - normalizedMarginal G i Wmax h) : ℂ),
        (Real.sqrt (normalizedMarginal G i Wmax h) : ℂ)] := by rfl
@[simp] lemma utilityKet_zero {n : ℕ} (G : CooperativeGame (Fin (n + 1))) (i : Fin (n + 1))
    (Wmax : ℝ) (h : Fin (2 ^ n)) : (utilityKet G i Wmax h).ofLp 0 =
      (Real.sqrt (1 - normalizedMarginal G i Wmax h) : ℂ) := by rfl
@[simp] lemma utilityKet_one {n : ℕ} (G : CooperativeGame (Fin (n + 1))) (i : Fin (n + 1))
    (Wmax : ℝ) (h : Fin (2 ^ n)) : (utilityKet G i Wmax h).ofLp 1 =
      (Real.sqrt (normalizedMarginal G i Wmax h) : ℂ) := by rfl
lemma sum_sq_utilityKet {n : ℕ} {G : CooperativeGame (Fin (n + 1))} (hG : IsMonotonic G)
    (i : Fin (n + 1)) {Wmax : ℝ} (hW : IsValidWMax G i Wmax) (h : Fin (2 ^ n)) :
    ∑ u : Fin 2, ‖(utilityKet G i Wmax h).ofLp u‖ ^ 2 = 1 := by
  rw [Fin.sum_univ_two, utilityKet_zero, utilityKet_one]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (sub_nonneg.mpr (normalizedMarginal_le_one i hW h)),
    Real.sq_sqrt (normalizedMarginal_nonneg hG i hW h)]; ring
theorem isNormalizedState_utilityKet {n : ℕ} {G : CooperativeGame (Fin (n + 1))}
    (hG : IsMonotonic G) (i : Fin (n + 1)) {Wmax : ℝ} (hW : IsValidWMax G i Wmax)
    (h : Fin (2 ^ n)) : IsNormalizedState (utilityKet G i Wmax h) := by
  rw [isNormalizedState_iff, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    EuclideanSpace.norm_sq_eq]; exact sum_sq_utilityKet hG i hW h

/-- Single-qubit $2 \times 2$ utility block with $\hat{W}(h) = w \in [0, 1]$. -/
noncomputable def utilityRotBlock (w : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 0 => (Real.sqrt (1 - w) : ℂ)
    | 0, 1 => -(Real.sqrt w : ℂ)
    | 1, 0 => (Real.sqrt w : ℂ)
    | 1, 1 => (Real.sqrt (1 - w) : ℂ)
lemma utilityRotBlock_def (w : ℝ) : utilityRotBlock w =
    Matrix.of fun r c ↦ match r, c with
      | 0, 0 => (Real.sqrt (1 - w) : ℂ)
      | 0, 1 => -(Real.sqrt w : ℂ)
      | 1, 0 => (Real.sqrt w : ℂ)
      | 1, 1 => (Real.sqrt (1 - w) : ℂ) := by rfl
@[simp] lemma utilityRotBlock_zero_zero (w : ℝ) :
    utilityRotBlock w 0 0 = (Real.sqrt (1 - w) : ℂ) := by rfl
@[simp] lemma utilityRotBlock_zero_one (w : ℝ) :
    utilityRotBlock w 0 1 = -(Real.sqrt w : ℂ) := by rfl
@[simp] lemma utilityRotBlock_one_zero (w : ℝ) :
    utilityRotBlock w 1 0 = (Real.sqrt w : ℂ) := by rfl
@[simp] lemma utilityRotBlock_one_one (w : ℝ) :
    utilityRotBlock w 1 1 = (Real.sqrt (1 - w) : ℂ) := by rfl
theorem utilityRotBlock_mem_unitaryGroup {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    utilityRotBlock w ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; have h10 : 0 ≤ 1 - w := sub_nonneg.mpr hw1
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hw0, Real.mul_self_sqrt h10, mul_comm (Real.sqrt w)]

/-- Controlled utility-oracle unitary $U_W$ on `ThreeRegIndex ℓ n`. -/
noncomputable def utilityOracleUnitary {n : ℕ} (G : CooperativeGame (Fin (n + 1)))
    (i : Fin (n + 1)) (Wmax : ℝ) (ℓ : ℕ) : Matrix (ThreeRegIndex ℓ n) (ThreeRegIndex ℓ n) ℂ :=
  Matrix.of fun x y ↦ if x.1 = y.1 ∧ x.2.1 = y.2.1 then
    utilityRotBlock (normalizedMarginal G i Wmax x.2.1) x.2.2 y.2.2 else 0
lemma utilityOracleUnitary_def {n : ℕ} (G : CooperativeGame (Fin (n + 1))) (i : Fin (n + 1))
    (Wmax : ℝ) (ℓ : ℕ) : utilityOracleUnitary G i Wmax ℓ = Matrix.of fun x y ↦
      if x.1 = y.1 ∧ x.2.1 = y.2.1 then
        utilityRotBlock (normalizedMarginal G i Wmax x.2.1) x.2.2 y.2.2 else 0 := by rfl
lemma utilityOracleUnitary_apply {n : ℕ} (G : CooperativeGame (Fin (n + 1))) (i : Fin (n + 1))
    (Wmax : ℝ) (ℓ : ℕ) (x y : ThreeRegIndex ℓ n) : utilityOracleUnitary G i Wmax ℓ x y =
      if x.1 = y.1 ∧ x.2.1 = y.2.1 then
        utilityRotBlock (normalizedMarginal G i Wmax x.2.1) x.2.2 y.2.2 else 0 := by rfl
theorem utilityOracleUnitary_mem_unitaryGroup {n : ℕ} {G : CooperativeGame (Fin (n + 1))}
    (hG : IsMonotonic G) (i : Fin (n + 1)) {Wmax : ℝ} (hW : IsValidWMax G i Wmax) (ℓ : ℕ) :
    utilityOracleUnitary G i Wmax ℓ ∈ Matrix.unitaryGroup (ThreeRegIndex ℓ n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; ext ⟨k₁, h₁, u₁⟩ ⟨k₂, h₂, u₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hkh : k₁ = k₂ ∧ h₁ = h₂
  · rcases hkh with ⟨rfl, rfl⟩
    rw [Finset.sum_eq_single k₁ (fun k' _ hk' ↦ by
        simp [utilityOracleUnitary_apply, Matrix.star_apply, Ne.symm hk'])
        (fun h ↦ absurd (Finset.mem_univ k₁) h),
      Fintype.sum_prod_type, Finset.sum_eq_single h₁ (fun h' _ hh' ↦ by
        simp [utilityOracleUnitary_apply, Matrix.star_apply, Ne.symm hh'])
        (fun h ↦ absurd (Finset.mem_univ h₁) h)]
    have hblk := Matrix.mem_unitaryGroup_iff.mp (utilityRotBlock_mem_unitaryGroup
      (normalizedMarginal_nonneg hG i hW h₁) (normalizedMarginal_le_one i hW h₁))
    simpa [Matrix.mul_apply, Matrix.star_apply, utilityOracleUnitary_apply,
      Matrix.one_apply, Prod.ext_iff] using congrFun (congrFun hblk u₁) u₂
  · rw [Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun ⟨h', u'⟩ _ ↦ by
        simp only [utilityOracleUnitary_apply, Matrix.star_apply]
        split_ifs with h1 h2
        · exact absurd ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩ hkh
        all_goals simp,
      Matrix.one_apply, ite_eq_right_iff.mpr fun heq ↦ False.elim (hkh
        ⟨congrArg Prod.fst heq, congrArg (fun p : ThreeRegIndex ℓ n ↦ p.2.1) heq⟩)]

/-- Final quantum state $|\psi_3\rangle$ in `EuclideanSpace ℂ (ThreeRegIndex ℓ n)`. -/
noncomputable def psi3State {n : ℕ} (G : CooperativeGame (Fin (n + 1))) (i : Fin (n + 1))
    (Wmax : ℝ) (ℓ : ℕ) : EuclideanSpace ℂ (ThreeRegIndex ℓ n) :=
  WithLp.toLp 2 fun ⟨k, h, u⟩ ↦ ((Real.sqrt (trigWidth ℓ k.val *
    betaIntegrand n (bitCount n h) (trigSample ℓ k.val)) : ℝ) : ℂ) * (utilityKet G i Wmax h).ofLp u
lemma psi3State_def {n : ℕ} (G : CooperativeGame (Fin (n + 1))) (i : Fin (n + 1))
    (Wmax : ℝ) (ℓ : ℕ) : psi3State G i Wmax ℓ = WithLp.toLp 2 fun ⟨k, h, u⟩ ↦
      ((Real.sqrt (trigWidth ℓ k.val * betaIntegrand n (bitCount n h)
        (trigSample ℓ k.val)) : ℝ) : ℂ) * (utilityKet G i Wmax h).ofLp u := by rfl
@[simp] lemma psi3State_apply {n : ℕ} (G : CooperativeGame (Fin (n + 1))) (i : Fin (n + 1))
    (Wmax : ℝ) (ℓ : ℕ) (k : Fin (2 ^ ℓ)) (h : Fin (2 ^ n)) (u : Fin 2) :
    (psi3State G i Wmax ℓ).ofLp (k, h, u) = ((Real.sqrt (trigWidth ℓ k.val *
      betaIntegrand n (bitCount n h) (trigSample ℓ k.val)) : ℝ) : ℂ) *
        (utilityKet G i Wmax h).ofLp u := by rfl
theorem utilityOracleUnitary_mulVec_psi2State {n : ℕ} (G : CooperativeGame (Fin (n + 1)))
    (i : Fin (n + 1)) (Wmax : ℝ) (ℓ : ℕ) :
    Matrix.mulVec (utilityOracleUnitary G i Wmax ℓ) (psi2State ℓ n).ofLp =
      (psi3State G i Wmax ℓ).ofLp := by
  ext ⟨k, h, u⟩
  change (∑ y : ThreeRegIndex ℓ n,
    utilityOracleUnitary G i Wmax ℓ (k, h, u) y * (psi2State ℓ n).ofLp y) = _
  rw [Finset.sum_eq_single (k, h, (0 : Fin 2)) (fun ⟨k', h', u'⟩ _ hy ↦ by
      by_cases hkh : k = k' ∧ h = h'
      · rcases hkh with ⟨rfl, rfl⟩
        have hu' : u' ≠ 0 := fun h0 ↦ hy (by simp [h0])
        rw [psi2State_apply, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hu'), mul_zero]
      · rw [utilityOracleUnitary_apply, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hkh), zero_mul])
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem),
    utilityOracleUnitary_apply, ite_eq_left_iff.mpr (fun hc ↦ absurd ⟨rfl, rfl⟩ hc),
    psi2State_apply, ite_eq_left_iff.mpr (fun hc ↦ absurd rfl hc), psi3State_apply, mul_comm]
  fin_cases u <;> simp [utilityRotBlock_zero_zero, utilityRotBlock_one_zero]
theorem toEuclideanLin_utilityOracleUnitary_psi2State {n : ℕ}
    (G : CooperativeGame (Fin (n + 1))) (i : Fin (n + 1)) (Wmax : ℝ) (ℓ : ℕ) :
    (utilityOracleUnitary G i Wmax ℓ).toEuclideanLin (psi2State ℓ n) = psi3State G i Wmax ℓ := by
  rw [Matrix.toLpLin_apply, utilityOracleUnitary_mulVec_psi2State]
theorem isNormalizedState_psi3State {n : ℕ} {G : CooperativeGame (Fin (n + 1))}
    (hG : IsMonotonic G) (i : Fin (n + 1)) {Wmax : ℝ} (hW : IsValidWMax G i Wmax) (ℓ : ℕ) :
    IsNormalizedState (psi3State G i Wmax ℓ) := by
  rw [show psi3State G i Wmax ℓ = Matrix.UnitaryGroup.toLinearIsometryEquiv
      ⟨utilityOracleUnitary G i Wmax ℓ, utilityOracleUnitary_mem_unitaryGroup hG i hW ℓ⟩
      (psi2State ℓ n) by
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, utilityOracleUnitary_mulVec_psi2State]]
  exact (isNormalizedState_psi2State ℓ n).map_linearIsometryEquiv _
theorem sum_sq_psi3State {n : ℕ} {G : CooperativeGame (Fin (n + 1))} (hG : IsMonotonic G)
    (i : Fin (n + 1)) {Wmax : ℝ} (hW : IsValidWMax G i Wmax) (ℓ : ℕ) :
    ∑ x : ThreeRegIndex ℓ n, ‖(psi3State G i Wmax ℓ).ofLp x‖ ^ 2 = 1 := by
  rw [← EuclideanSpace.norm_sq_eq]; exact (isNormalizedState_psi3State hG i hW ℓ).norm_sq_eq_one

/-! ### Canonical density matrix, partial trace, and asymptotic recovery -/

/-- Reindexing equivalence splitting `ThreeRegIndex ℓ n` into `(Pt × Pl) × Ut`. -/
def threeRegToBipartite (ℓ n : ℕ) : ThreeRegIndex ℓ n ≃ (Fin (2 ^ ℓ) × Fin (2 ^ n)) × Fin 2 :=
  (Equiv.prodAssoc (Fin (2 ^ ℓ)) (Fin (2 ^ n)) (Fin 2)).symm
lemma threeRegToBipartite_def (ℓ n : ℕ) : threeRegToBipartite ℓ n =
    (Equiv.prodAssoc (Fin (2 ^ ℓ)) (Fin (2 ^ n)) (Fin 2)).symm := by rfl

/-- Canonical pure-state density matrix $|\psi_3\rangle\langle\psi_3|$. -/
noncomputable def psi3DensityMatrix {n : ℕ} (G : CooperativeGame (Fin (n + 1))) (i : Fin (n + 1))
    (Wmax : ℝ) (ℓ : ℕ) : Matrix (ThreeRegIndex ℓ n) (ThreeRegIndex ℓ n) ℂ :=
  Matrix.pureStateDensity (psi3State G i Wmax ℓ)
lemma psi3DensityMatrix_def {n : ℕ} (G : CooperativeGame (Fin (n + 1))) (i : Fin (n + 1))
    (Wmax : ℝ) (ℓ : ℕ) :
    psi3DensityMatrix G i Wmax ℓ = Matrix.pureStateDensity (psi3State G i Wmax ℓ) := by rfl
theorem isDensityMatrix_psi3DensityMatrix {n : ℕ} {G : CooperativeGame (Fin (n + 1))}
    (hG : IsMonotonic G) (i : Fin (n + 1)) {Wmax : ℝ} (hW : IsValidWMax G i Wmax) (ℓ : ℕ) :
    (psi3DensityMatrix G i Wmax ℓ).IsDensityMatrix := by
  rw [psi3DensityMatrix_def]
  exact Matrix.isDensityMatrix_pureStateDensity
    ((isNormalizedState_iff _).mp (isNormalizedState_psi3State hG i hW ℓ))

/-- Partial trace $\mathrm{tr}_{\text{Pt},\text{Pl}}(|\psi\rangle\langle\psi|)$ via
`Matrix.partialTraceLeft` and `Matrix.pureStateDensity`. -/
noncomputable def partialTracePtPl {ℓ n : ℕ} (ψ : EuclideanSpace ℂ (ThreeRegIndex ℓ n)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.partialTraceLeft (Matrix.pureStateDensity (WithLp.toLp 2 fun
    p : (Fin (2 ^ ℓ) × Fin (2 ^ n)) × Fin 2 ↦ ψ.ofLp (Equiv.prodAssoc _ _ _ p)))
lemma partialTracePtPl_def {ℓ n : ℕ} (ψ : EuclideanSpace ℂ (ThreeRegIndex ℓ n)) :
    partialTracePtPl ψ = Matrix.partialTraceLeft (Matrix.pureStateDensity (WithLp.toLp 2 fun
      p : (Fin (2 ^ ℓ) × Fin (2 ^ n)) × Fin 2 ↦ ψ.ofLp (Equiv.prodAssoc _ _ _ p))) := by rfl
lemma partialTracePtPl_apply {ℓ n : ℕ} (ψ : EuclideanSpace ℂ (ThreeRegIndex ℓ n)) (r c : Fin 2) :
    partialTracePtPl ψ r c =
      ∑ k : Fin (2 ^ ℓ), ∑ h : Fin (2 ^ n), ψ.ofLp (k, h, r) * star (ψ.ofLp (k, h, c)) := by
  rw [partialTracePtPl_def, Matrix.partialTraceLeft_apply, Fintype.sum_prod_type]
  simp [Matrix.pureStateDensity_apply]
theorem isDensityMatrix_partialTracePtPl {ℓ n : ℕ} {ψ : EuclideanSpace ℂ (ThreeRegIndex ℓ n)}
    (hψ : IsNormalizedState ψ) : (partialTracePtPl ψ).IsDensityMatrix := by
  have hnorm : ‖WithLp.toLp 2 (fun p : (Fin (2 ^ ℓ) × Fin (2 ^ n)) × Fin 2 ↦
      ψ.ofLp (Equiv.prodAssoc _ _ _ p))‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
    exact (Fintype.sum_equiv (Equiv.prodAssoc _ _ _) _ _ (fun _ ↦ rfl)).trans
      ((EuclideanSpace.norm_sq_eq ψ).symm.trans hψ.norm_sq_eq_one)
  rw [partialTracePtPl_def]; exact (Matrix.isDensityMatrix_pureStateDensity hnorm).partialTraceLeft

/-- Partial trace decomposition of $|\psi_3\rangle$ over Hamming shells. -/
theorem partialTracePtPl_psi3State_eq_hammingSum {n : ℕ} (G : CooperativeGame (Fin (n + 1)))
    (i : Fin (n + 1)) (Wmax : ℝ) (ℓ : ℕ) :
    partialTracePtPl (psi3State G i Wmax ℓ) =
      ∑ m ∈ Finset.range (n + 1), ∑ h ∈ hammingShell n m,
        (betaRiemannApprox ℓ n m : ℂ) • Matrix.pureStateDensity (utilityKet G i Wmax h) := by
  ext r c; rw [partialTracePtPl_apply, Finset.sum_comm]
  have hterm (h : Fin (2 ^ n)) : (∑ k : Fin (2 ^ ℓ),
      (psi3State G i Wmax ℓ).ofLp (k, h, r) * star ((psi3State G i Wmax ℓ).ofLp (k, h, c))) =
      (betaRiemannApprox ℓ n (bitCount n h) : ℂ) *
        Matrix.pureStateDensity (utilityKet G i Wmax h) r c := by
    have hk (k : Fin (2 ^ ℓ)) : (psi3State G i Wmax ℓ).ofLp (k, h, r) *
        star ((psi3State G i Wmax ℓ).ofLp (k, h, c)) = ((trigWidth ℓ k.val *
          betaIntegrand n (bitCount n h) (trigSample ℓ k.val) : ℝ) : ℂ) *
            Matrix.pureStateDensity (utilityKet G i Wmax h) r c := by
      have hsq : ((Real.sqrt (trigWidth ℓ k.val *
            betaIntegrand n (bitCount n h) (trigSample ℓ k.val)) : ℝ) : ℂ) ^ 2 =
          ((trigWidth ℓ k.val * betaIntegrand n (bitCount n h) (trigSample ℓ k.val) : ℝ) : ℂ) := by
        rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg (trigWidth_nonneg k.isLt)
          (betaIntegrand_trigSample_nonneg ℓ n (bitCount n h) k.val))]
      simp only [psi3State_apply, Matrix.pureStateDensity_apply, star_mul', Complex.star_def,
        Complex.conj_ofReal]
      change ((Real.sqrt (trigWidth ℓ k.val *
          betaIntegrand n (bitCount n h) (trigSample ℓ k.val)) : ℝ) : ℂ) *
          (utilityKet G i Wmax h).ofLp r *
          (((Real.sqrt (trigWidth ℓ k.val *
            betaIntegrand n (bitCount n h) (trigSample ℓ k.val)) : ℝ) : ℂ) *
            star ((utilityKet G i Wmax h).ofLp c)) =
        ((trigWidth ℓ k.val * betaIntegrand n (bitCount n h) (trigSample ℓ k.val) : ℝ) : ℂ) *
          ((utilityKet G i Wmax h).ofLp r * star ((utilityKet G i Wmax h).ofLp c))
      rw [← hsq]; ring
    simp_rw [hk]; rw [← Finset.sum_mul, ← Complex.ofReal_sum, Fin.sum_univ_eq_sum_range
      (fun k ↦ trigWidth ℓ k * betaIntegrand n (bitCount n h) (trigSample ℓ k)),
      ← betaRiemannApprox_def]
  simp_rw [hterm]
  rw [← sum_hammingShell fun h ↦ (betaRiemannApprox ℓ n (bitCount n h) : ℂ) *
    Matrix.pureStateDensity (utilityKet G i Wmax h) r c]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun h hh ↦
    congrArg (fun x ↦ (betaRiemannApprox ℓ n x : ℂ) * _) ((mem_hammingShell h).mp hh)

/-- Limiting reduced density matrix
$\sum_{m, h \in H_m} \gamma(n, m)|W(h)\rangle\langle W(h)|$. -/
noncomputable def limitingUtilityDensityMatrix {n : ℕ} (G : CooperativeGame (Fin (n + 1)))
    (i : Fin (n + 1)) (Wmax : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ m ∈ Finset.range (n + 1), ∑ h ∈ hammingShell n m,
    (shapleyWeight n m : ℂ) • Matrix.pureStateDensity (utilityKet G i Wmax h)
lemma limitingUtilityDensityMatrix_def {n : ℕ} (G : CooperativeGame (Fin (n + 1)))
    (i : Fin (n + 1)) (Wmax : ℝ) : limitingUtilityDensityMatrix G i Wmax =
    ∑ m ∈ Finset.range (n + 1), ∑ h ∈ hammingShell n m,
      (shapleyWeight n m : ℂ) • Matrix.pureStateDensity (utilityKet G i Wmax h) := by rfl
theorem tendsto_partialTracePtPl_psi3State {n : ℕ} (G : CooperativeGame (Fin (n + 1)))
    (i : Fin (n + 1)) (Wmax : ℝ) (r c : Fin 2) :
    Filter.Tendsto (fun ℓ ↦ partialTracePtPl (psi3State G i Wmax ℓ) r c)
      Filter.atTop (nhds (limitingUtilityDensityMatrix G i Wmax r c)) := by
  simp_rw [partialTracePtPl_psi3State_eq_hammingSum, limitingUtilityDensityMatrix_def,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact tendsto_finsetSum _ fun m hm ↦ tendsto_finsetSum _ fun h _ ↦
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_betaRiemannApprox_shapleyWeight
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))).mul_const _

/-- Computational-basis $|1\rangle\langle 1|$ projector matrix on the utility register. -/
noncomputable def utilityQubitProjMat (ℓ n : ℕ) :
    Matrix (ThreeRegIndex ℓ n) (ThreeRegIndex ℓ n) ℂ :=
  (1 : Matrix (Fin (2 ^ ℓ)) (Fin (2 ^ ℓ)) ℂ) ⊗ₖ
    ((1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ⊗ₖ (pauliZProjector.map Complex.ofReal))
lemma utilityQubitProjMat_def (ℓ n : ℕ) : utilityQubitProjMat ℓ n =
    (1 : Matrix (Fin (2 ^ ℓ)) (Fin (2 ^ ℓ)) ℂ) ⊗ₖ
      ((1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ⊗ₖ (pauliZProjector.map Complex.ofReal)) := by rfl
private lemma pauliZProj_ofReal_isHermitian :
    (pauliZProjector.map Complex.ofReal).IsHermitian := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [QuantumInformation.pauliZProjector_apply_zero_zero,
      QuantumInformation.pauliZProjector_apply_zero_one,
      QuantumInformation.pauliZProjector_apply_one_zero,
      QuantumInformation.pauliZProjector_apply_one_one]
private lemma pauliZProj_ofReal_mul_self :
    pauliZProjector.map Complex.ofReal * pauliZProjector.map Complex.ofReal =
      pauliZProjector.map Complex.ofReal := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two,
      QuantumInformation.pauliZProjector_apply_zero_zero,
      QuantumInformation.pauliZProjector_apply_zero_one,
      QuantumInformation.pauliZProjector_apply_one_zero,
      QuantumInformation.pauliZProjector_apply_one_one]
theorem utilityQubitProjMat_mul_self (ℓ n : ℕ) :
    utilityQubitProjMat ℓ n * utilityQubitProjMat ℓ n = utilityQubitProjMat ℓ n := by
  rw [utilityQubitProjMat_def, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, pauliZProj_ofReal_mul_self]

/-- Hermitian operator $I_{2^\ell} \otimes I_{2^n} \otimes |1\rangle\langle 1|$ measuring Ut. -/
noncomputable def utilityQubitProj (ℓ n : ℕ) :
    EuclideanSpace ℂ (ThreeRegIndex ℓ n) →ₗ[ℂ] EuclideanSpace ℂ (ThreeRegIndex ℓ n) :=
  (utilityQubitProjMat ℓ n).toEuclideanLin
lemma utilityQubitProj_def (ℓ n : ℕ) :
    utilityQubitProj ℓ n = (utilityQubitProjMat ℓ n).toEuclideanLin := by rfl
theorem utilityQubitProj_isSymmetric (ℓ n : ℕ) : (utilityQubitProj ℓ n).IsSymmetric := by
  have hH : (utilityQubitProjMat ℓ n).IsHermitian := by
    rw [utilityQubitProjMat_def]; ext ⟨k₁, h₁, u₁⟩ ⟨k₂, h₂, u₂⟩
    by_cases hk : k₂ = k₁ <;> by_cases hh : h₂ = h₁
    · subst hk hh
      simpa [Matrix.conjTranspose_apply, Matrix.kronecker_apply] using
        congrFun (congrFun pauliZProj_ofReal_isHermitian.eq u₁) u₂
    · simp [hk, hh, Ne.symm hh]
    · simp [hk, Ne.symm hk]
    · simp [hk, Ne.symm hk]
  rw [utilityQubitProj_def, LinearMap.isSymmetric_iff_isSelfAdjoint]
  change (utilityQubitProjMat ℓ n).toEuclideanLin.adjoint = (utilityQubitProjMat ℓ n).toEuclideanLin
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hH.eq]
theorem utilityQubitProj_comp_self (ℓ n : ℕ) :
    utilityQubitProj ℓ n ∘ₗ utilityQubitProj ℓ n = utilityQubitProj ℓ n := by
  rw [utilityQubitProj_def, ← Matrix.toLpLin_mul_same, utilityQubitProjMat_mul_self]
private lemma utilityQubitProj_apply_ofLp (ℓ n : ℕ) (ψ : EuclideanSpace ℂ (ThreeRegIndex ℓ n))
    (k : Fin (2 ^ ℓ)) (h : Fin (2 ^ n)) (u : Fin 2) :
    (utilityQubitProj ℓ n ψ).ofLp (k, h, u) = if u = 1 then ψ.ofLp (k, h, 1) else 0 := by
  rw [utilityQubitProj_def, Matrix.toLpLin_apply 2 2]
  change (∑ y : ThreeRegIndex ℓ n, utilityQubitProjMat ℓ n (k, h, u) y * ψ.ofLp y) = _
  rw [utilityQubitProjMat_def, Fintype.sum_prod_type, Finset.sum_eq_single k
    (fun k' _ hk' ↦ by simp [Ne.symm hk']) (fun hk ↦ absurd (Finset.mem_univ k) hk),
    Fintype.sum_prod_type, Finset.sum_eq_single h
    (fun h' _ hh' ↦ by simp [Ne.symm hh']) (fun hh ↦ absurd (Finset.mem_univ h) hh),
    Fin.sum_univ_two]
  fin_cases u <;> simp [QuantumInformation.pauliZProjector_apply_zero_zero,
    QuantumInformation.pauliZProjector_apply_zero_one,
    QuantumInformation.pauliZProjector_apply_one_zero,
    QuantumInformation.pauliZProjector_apply_one_one]

/-- Born expected value of measuring the utility register of $|\psi_3(\ell)\rangle$. -/
noncomputable def utilityMeasurementExpectation {n : ℕ} (G : CooperativeGame (Fin (n + 1)))
    (i : Fin (n + 1)) (Wmax : ℝ) (ℓ : ℕ) : ℝ :=
  expectationValue (utilityQubitProj ℓ n) (psi3State G i Wmax ℓ)
lemma utilityMeasurementExpectation_def {n : ℕ} (G : CooperativeGame (Fin (n + 1)))
    (i : Fin (n + 1)) (Wmax : ℝ) (ℓ : ℕ) : utilityMeasurementExpectation G i Wmax ℓ =
      expectationValue (utilityQubitProj ℓ n) (psi3State G i Wmax ℓ) := by rfl
lemma utilityMeasurementExpectation_eq_sum_sq {n : ℕ}
    (G : CooperativeGame (Fin (n + 1))) (i : Fin (n + 1)) (Wmax : ℝ) (ℓ : ℕ) :
    utilityMeasurementExpectation G i Wmax ℓ =
      ∑ k : Fin (2 ^ ℓ), ∑ h : Fin (2 ^ n), ‖(psi3State G i Wmax ℓ).ofLp (k, h, 1)‖ ^ 2 := by
  rw [utilityMeasurementExpectation_def, expectationValue_apply, PiLp.inner_apply,
    Fintype.sum_prod_type]; simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Fin.sum_univ_two, RCLike.inner_apply', RCLike.inner_apply', utilityQubitProj_apply_ofLp,
    utilityQubitProj_apply_ofLp]
  simp only [Fin.isValue, zero_ne_one, ↓reduceIte, mul_zero, Complex.zero_re, zero_add]
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
theorem utilityMeasurementExpectation_eq_re_partialTrace {n : ℕ}
    (G : CooperativeGame (Fin (n + 1))) (i : Fin (n + 1)) (Wmax : ℝ) (ℓ : ℕ) :
    utilityMeasurementExpectation G i Wmax ℓ =
      (partialTracePtPl (psi3State G i Wmax ℓ) 1 1).re := by
  rw [utilityMeasurementExpectation_eq_sum_sq, partialTracePtPl_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun h _ ↦ by
    rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
lemma utilityMeasurementExpectation_nonneg {n : ℕ} (G : CooperativeGame (Fin (n + 1)))
    (i : Fin (n + 1)) (Wmax : ℝ) (ℓ : ℕ) : 0 ≤ utilityMeasurementExpectation G i Wmax ℓ := by
  rw [utilityMeasurementExpectation_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
lemma utilityMeasurementExpectation_le_one {n : ℕ} {G : CooperativeGame (Fin (n + 1))}
    (hG : IsMonotonic G) (i : Fin (n + 1)) {Wmax : ℝ} (hW : IsValidWMax G i Wmax) (ℓ : ℕ) :
    utilityMeasurementExpectation G i Wmax ℓ ≤ 1 := by
  rw [utilityMeasurementExpectation_eq_sum_sq, ← sum_sq_psi3State hG i hW ℓ, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun k _ ↦ ?_; rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun h _ ↦ by
    rw [Fin.sum_univ_two]; linarith [sq_nonneg ‖(psi3State G i Wmax ℓ).ofLp (k, h, 0)‖]
theorem utilityMeasurementExpectation_eq_hammingSum {n : ℕ} {G : CooperativeGame (Fin (n + 1))}
    (hG : IsMonotonic G) (i : Fin (n + 1)) {Wmax : ℝ} (hW : IsValidWMax G i Wmax) (ℓ : ℕ) :
    utilityMeasurementExpectation G i Wmax ℓ =
      ∑ m ∈ Finset.range (n + 1), ∑ h ∈ hammingShell n m,
        betaRiemannApprox ℓ n m * normalizedMarginal G i Wmax h := by
  rw [utilityMeasurementExpectation_eq_re_partialTrace, partialTracePtPl_psi3State_eq_hammingSum]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.pureStateDensity_apply,
    Complex.re_sum, RCLike.star_def]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
  change (((betaRiemannApprox ℓ n m : ℂ) *
    ((utilityKet G i Wmax h).ofLp 1 * (starRingEnd ℂ) ((utilityKet G i Wmax h).ofLp 1))).re) = _
  rw [utilityKet_one, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.ofReal_re, Real.mul_self_sqrt (normalizedMarginal_nonneg hG i hW h)]
theorem limitingUtilityDensityMatrix_one_one {n : ℕ} {G : CooperativeGame (Fin (n + 1))}
    (hG : IsMonotonic G) (i : Fin (n + 1)) {Wmax : ℝ} (hW : IsValidWMax G i Wmax) :
    limitingUtilityDensityMatrix G i Wmax 1 1 = ((shapleyValue G i / Wmax : ℝ) : ℂ) := by
  rw [limitingUtilityDensityMatrix_def]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.pureStateDensity_apply,
    RCLike.star_def]
  have hterm (m : ℕ) (_ : m ∈ Finset.range (n + 1)) (h : Fin (2 ^ n))
      (hh : h ∈ hammingShell n m) :
      (shapleyWeight n m : ℂ) *
        (utilityKet G i Wmax h 1 * (starRingEnd ℂ) (utilityKet G i Wmax h 1)) =
      ((blockPhi G i Wmax h : ℝ) : ℂ) := by
    rw [utilityKet_one, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (normalizedMarginal_nonneg hG i hW h),
      ← (mem_hammingShell h).mp hh, ← blockPhi_def]
  rw [Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun h hh ↦ hterm m hm h hh]
  simp_rw [← Complex.ofReal_sum]
  congr 1; rw [sum_hammingShell, sum_blockPhi_eq_shapleyValue_div]
theorem re_limitingUtilityDensityMatrix_one_one {n : ℕ} {G : CooperativeGame (Fin (n + 1))}
    (hG : IsMonotonic G) (i : Fin (n + 1)) {Wmax : ℝ} (hW : IsValidWMax G i Wmax) :
    (limitingUtilityDensityMatrix G i Wmax 1 1).re = shapleyValue G i / Wmax := by
  rw [limitingUtilityDensityMatrix_one_one hG i hW, Complex.ofReal_re]
theorem tendsto_utilityMeasurementExpectation {n : ℕ} {G : CooperativeGame (Fin (n + 1))}
    (hG : IsMonotonic G) (i : Fin (n + 1)) {Wmax : ℝ} (hW : IsValidWMax G i Wmax) :
    Filter.Tendsto (fun ℓ ↦ utilityMeasurementExpectation G i Wmax ℓ)
      Filter.atTop (nhds (shapleyValue G i / Wmax)) := by
  simp_rw [utilityMeasurementExpectation_eq_re_partialTrace]
  rw [← re_limitingUtilityDensityMatrix_one_one hG i hW]
  exact Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_partialTracePtPl_psi3State G i Wmax 1 1)

/-- Quantum Shapley estimator $\tilde{\Phi}_i(\ell) = W_{\max} \cdot
\mathbb{E}_{\psi_3(\ell)}[\text{Ut}]$. -/
noncomputable def quantumShapleyEstimator {n : ℕ} (G : CooperativeGame (Fin (n + 1)))
    (i : Fin (n + 1)) (Wmax : ℝ) (ℓ : ℕ) : ℝ :=
  Wmax * utilityMeasurementExpectation G i Wmax ℓ
lemma quantumShapleyEstimator_def {n : ℕ} (G : CooperativeGame (Fin (n + 1)))
    (i : Fin (n + 1)) (Wmax : ℝ) (ℓ : ℕ) :
    quantumShapleyEstimator G i Wmax ℓ = Wmax * utilityMeasurementExpectation G i Wmax ℓ := by rfl
theorem quantumShapleyEstimator_eq_hammingSum {n : ℕ} {G : CooperativeGame (Fin (n + 1))}
    (hG : IsMonotonic G) (i : Fin (n + 1)) {Wmax : ℝ} (hW : IsValidWMax G i Wmax) (ℓ : ℕ) :
    quantumShapleyEstimator G i Wmax ℓ =
      ∑ m ∈ Finset.range (n + 1), ∑ h ∈ hammingShell n m,
        betaRiemannApprox ℓ n m * marginalContribution G i (coalitionOfIndex i h) := by
  rw [quantumShapleyEstimator_def, utilityMeasurementExpectation_eq_hammingSum hG i hW ℓ,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum ..).trans (Finset.sum_congr rfl fun h _ ↦ by
    rw [normalizedMarginal_def]; have hW_ne : Wmax ≠ 0 := ne_of_gt hW.pos; field_simp)
theorem tendsto_quantumShapleyEstimator_shapleyValue {n : ℕ} {G : CooperativeGame (Fin (n + 1))}
    (hG : IsMonotonic G) (i : Fin (n + 1)) {Wmax : ℝ} (hW : IsValidWMax G i Wmax) :
    Filter.Tendsto (fun ℓ ↦ quantumShapleyEstimator G i Wmax ℓ)
      Filter.atTop (nhds (shapleyValue G i)) := by
  rw [← mul_div_cancel₀ (shapleyValue G i) (ne_of_gt hW.pos)]; simp_rw [quantumShapleyEstimator_def]
  exact (tendsto_utilityMeasurementExpectation hG i hW).const_mul Wmax

end Papers.arxiv_2301_04727
