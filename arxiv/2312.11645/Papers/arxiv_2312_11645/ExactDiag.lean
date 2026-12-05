module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Münch, Fritz Schinkel, Sebastian
   Zielinski, Stefan Walter, "Transformation-Dependent Performance-Enhancement of Digital
   Annealer for 3-SAT", arXiv:2312.11645, https://arxiv.org/abs/2312.11645. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2312_11645.Chancellor
public import Papers.arxiv_2312_11645.CountTrue
public import Papers.arxiv_2312_11645.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Diagonalization Matrix Lifting and Eigenstate Hamming Distance

This module formalizes Section 4.1 ("Exact Diagonalization", Eqs. (8)–(10), `main.tex:423–478`)
and the structural Hamming-distance properties of ground-state configurations in Section 4.2
("Hamming Distance", `main.tex:497–538`) of `arXiv:2312.11645`.

## Main definitions

* `Papers.arxiv_2312_11645.bitBasisVec`, `Papers.arxiv_2312_11645.configVec`: single-bit
  embedding `fᵢ(u) = (u, 1 - u)ᵀ` (Eq. (8)) and its `n`-fold tensor product `F(x) ∈ ℝ^(2^n)`.
* `Papers.arxiv_2312_11645.pauliZReal`, `Papers.arxiv_2312_11645.bitProjMatrix`: real
  Pauli-`z` matrix `Z = diag(1, -1)` (linked to `Cslib.Quantum.pauliZ`) and `(I + Z) / 2`.
* `Papers.arxiv_2312_11645.kronProd`, `Papers.arxiv_2312_11645.liftedLinearOp`,
  `Papers.arxiv_2312_11645.liftedQuadOp`, `Papers.arxiv_2312_11645.quboHamiltonian`:
  `n`-fold Kronecker products (Eqs. (9)–(10)) and the total `2^n × 2^n` QUBO Hamiltonian matrix.

## Main results

* `Papers.arxiv_2312_11645.pauliZReal_cast_eq_cslib_pauliZ`: exact agreement between the real
  Pauli-`z` matrix `diag(1, -1)` and `Cslib.Quantum.pauliZ`.
* `Papers.arxiv_2312_11645.kronProd_succ_eq_kronecker`: recursive agreement with Mathlib's
  `Matrix.kronecker`.
* `Papers.arxiv_2312_11645.quboHamiltonian_isDiag`,
  `Papers.arxiv_2312_11645.quboHamiltonian_mulVec_configVec`,
  `Papers.arxiv_2312_11645.quboHamiltonian_eigenvalue_multiplicity`,
  `Papers.arxiv_2312_11645.eq_qi_map_x_index_bound_witness`: the lifted Hamiltonian
  matrix is diagonal, acts on `F(x)` with eigenvalue `H_Q(x)`, preserves every eigenvalue
  multiplicity (ground-state degeneracy) exactly, and witnesses the corrected `0 ≤ α < i`
  lower index bound in Eqs. (9)–(10).
* `Papers.arxiv_2312_11645.hammingDist_combineVar`,
  `Papers.arxiv_2312_11645.chancellor_gt_one_distinct_groundStates_hammingDist`,
  `Papers.arxiv_2312_11645.countTrue_distinct_groundStates_hammingDist`,
  `Papers.arxiv_2312_11645.unique_solution_implies_unique_groundState`: Hamming-distance
  consequences using Mathlib's `hammingDist`.
-/

public section

namespace Papers.arxiv_2312_11645

open Cslib.Logic.PL
open scoped Matrix

/-! ### Single-Bit Embedding and Pauli-`z` Projector (Eq. (8), `main.tex:428–434`) -/

/-- Single-bit embedding `fᵢ : {0, 1} → ℝ²`, `u ↦ (u, 1 - u)ᵀ` from Eq. (8) (`eqn:ed11`,
`main.tex:429`). -/
def bitBasisVec (b : Bool) : Fin 2 → ℝ :=
  fun a ↦ if a = 0 then bitVal b else 1 - bitVal b

/-- Real Pauli-`z` matrix `Z = diag(1, -1)` on `ℝ²` (`main.tex:434`). -/
def pauliZReal : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, -1]

/-- Under the index correspondence `0 ↦ false`, `1 ↦ true`, the complex cast of `pauliZReal`
equals `Cslib.Quantum.pauliZ` (`CslibFrontier.Foundations.Quantum.Pauli`). -/
theorem pauliZReal_cast_eq_cslib_pauliZ (i j : Fin 2) :
    (pauliZReal i j : ℂ) = Cslib.Quantum.pauliZ (i == 1) (j == 1) := by
  fin_cases i <;> fin_cases j <;>
    simp [pauliZReal, Cslib.Quantum.pauliZ_apply]

/-- Single-qubit bit projector `(I + Z) / 2` (`main.tex:433–434`). -/
noncomputable def bitProjMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) + pauliZReal)

/-- `(I + Z) / 2 = diag(1, 0)`. -/
theorem bitProjMatrix_eq_diagonal : bitProjMatrix = Matrix.diagonal ![1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bitProjMatrix, pauliZReal]
  norm_num

/-- `bitProjMatrix` has eigenvector `bitBasisVec b` with eigenvalue `bitVal b ∈ {0, 1}`. -/
theorem bitProjMatrix_mulVec_bitBasisVec (b : Bool) :
    bitProjMatrix *ᵥ bitBasisVec b = bitVal b • bitBasisVec b := by
  rw [bitProjMatrix_eq_diagonal]
  funext i
  rw [Matrix.mulVec_diagonal]
  fin_cases i <;> cases b <;> simp [bitBasisVec]

/-! ### `n`-Fold Tensor Products and Matrix Lifting (Eqs. (9)–(10), `main.tex:426–449`) -/

/-- `n`-fold tensor product of vectors `v₀ ⊗ ⋯ ⊗ v_{n-1} ∈ ℝ^(2^n)` indexed by
`Fin n → Fin 2`. -/
def vecTensor {n : ℕ} (v : Fin n → Fin 2 → ℝ) (a : Fin n → Fin 2) : ℝ :=
  ∏ k : Fin n, v k (a k)

/-- `n`-fold Kronecker product `M₀ ⊗ ⋯ ⊗ M_{n-1}` of `2 × 2` real matrices. -/
def kronProd {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℝ :=
  Matrix.of fun a b ↦ ∏ k : Fin n, M k (a k) (b k)

/-- Recursive agreement between `kronProd` and Mathlib's `Matrix.kronecker`. -/
theorem kronProd_succ_eq_kronecker {n : ℕ} (M : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℝ)
    (a₀ b₀ : Fin 2) (a' b' : Fin n → Fin 2) :
    kronProd M (Fin.cons a₀ a') (Fin.cons b₀ b') =
      Matrix.kronecker (M 0) (kronProd (M ∘ Fin.succ)) (a₀, a') (b₀, b') := by
  simp only [kronProd, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.of_apply,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Function.comp_apply]

/-- Action of an `n`-fold Kronecker product on a tensor-product vector:
`(⨂ₖ Mₖ) (⨂ₖ vₖ) = ⨂ₖ (Mₖ vₖ)`. -/
theorem kronProd_mulVec_vecTensor {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℝ)
    (v : Fin n → Fin 2 → ℝ) :
    kronProd M *ᵥ vecTensor v = vecTensor (fun k ↦ M k *ᵥ v k) := by
  funext a
  simp only [Matrix.mulVec, dotProduct, kronProd, Matrix.of_apply, vecTensor]
  calc
    ∑ b : Fin n → Fin 2, (∏ k : Fin n, M k (a k) (b k)) * ∏ k : Fin n, v k (b k)
      = ∑ b : Fin n → Fin 2, ∏ k : Fin n, M k (a k) (b k) * v k (b k) := by
        refine Finset.sum_congr rfl fun b _ ↦ (Finset.prod_mul_distrib).symm
    _ = ∏ k : Fin n, ∑ x : Fin 2, M k (a k) x * v k x :=
        (Fintype.prod_sum fun k x ↦ M k (a k) x * v k x).symm

/-- A Kronecker product of diagonal `2 × 2` matrices is diagonal. -/
theorem kronProd_diagonal {n : ℕ} (d : Fin n → Fin 2 → ℝ) :
    kronProd (fun k ↦ Matrix.diagonal (d k)) =
      Matrix.diagonal (fun a : Fin n → Fin 2 ↦ ∏ k : Fin n, d k (a k)) := by
  ext a b
  by_cases hab : a = b
  · subst hab
    simp [kronProd, Matrix.diagonal_apply]
  · rw [Matrix.diagonal_apply_ne _ hab]
    have hex : ∃ k : Fin n, a k ≠ b k := by
      by_contra hall
      push Not at hall
      exact hab (funext hall)
    obtain ⟨k, hk⟩ := hex
    simp only [kronProd, Matrix.of_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.diagonal_apply_ne (d k) hk)

/-- Index in `Fin n → Fin 2` corresponding to binary configuration `x : Fin n → Bool`
(mapping `true ↦ 0` and `false ↦ 1`, matching `fᵢ(1) = e₀` and `fᵢ(0) = e₁` in Eq. (8)). -/
def configIndex {n : ℕ} (x : Fin n → Bool) : Fin n → Fin 2 :=
  fun i ↦ if x i then 0 else 1

/-- Bijection between binary configurations `Fin n → Bool` and basis indices `Fin n → Fin 2`. -/
def configIndexEquiv (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Fin 2) where
  toFun := configIndex
  invFun a i := decide (a i = 0)
  left_inv x := by
    funext i
    cases h : x i <;> simp [configIndex, h]
  right_inv a := by
    funext i
    simp only [configIndex]
    have h01 : a i = 0 ∨ a i = 1 := by omega
    rcases h01 with h | h <;> simp [h]

/-- Basis vector `F(x) := ⨂ᵢ fᵢ(xᵢ) ∈ ℝ^(2^n)` from `main.tex:426`. -/
def configVec {n : ℕ} (x : Fin n → Bool) : (Fin n → Fin 2) → ℝ :=
  vecTensor fun i ↦ bitBasisVec (x i)

/-- `configVec x` is the standard basis vector at `configIndex x`. -/
theorem configVec_apply {n : ℕ} (x : Fin n → Bool) (a : Fin n → Fin 2) :
    configVec x a = if a = configIndex x then 1 else 0 := by
  by_cases ha : a = configIndex x
  · subst ha
    simp only [configVec, vecTensor, ↓reduceIte]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    cases h : x i <;> simp [configIndex, bitBasisVec, h]
  · simp only [ha, ↓reduceIte, configVec, vecTensor]
    have hex : ∃ i : Fin n, a i ≠ configIndex x i := by
      by_contra hall
      push Not at hall
      exact ha (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    generalize a i = ai at hi ⊢
    fin_cases ai <;> cases hxi : x i <;>
      simp_all [configIndex, bitBasisVec]

/-- The embedded basis vectors `{F(x) | x ∈ {0, 1}ⁿ}` form an orthonormal basis of `ℝ^(2^n)`. -/
theorem configVec_orthonormal {n : ℕ} (x y : Fin n → Bool) :
    configVec x ⬝ᵥ configVec y = if x = y then 1 else 0 := by
  simp only [dotProduct, configVec_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
  · simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases hax : a = configIndex x
    · subst hax
      have hne : configIndex x ≠ configIndex y := fun h ↦ hxy ((configIndexEquiv n).injective h)
      simp [hne]
    · simp [hax]

/-- Lifted linear operator `xᵢ ↦ (⨂_{0 ≤ α < i} I_α) ⊗ (Iᵢ + Zᵢ)/2 ⊗ (⨂_{i < β ≤ n-1} I_β)`
from Eq. (9) (`eqn:qi_map_x`, `main.tex:438`, with the corrected lower bound `0 ≤ α < i`). -/
noncomputable def liftedLinearOp (n : ℕ) (i : Fin n) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℝ :=
  kronProd fun k ↦ if k = i then bitProjMatrix else 1

/-- Lifted quadratic operator for `xᵢ xⱼ` (`i < j`) from Eq. (10) (`eqn:qi_map_xx`,
`main.tex:443–446`, with the corrected lower bound `0 ≤ α < i`). -/
noncomputable def liftedQuadOp (n : ℕ) (i j : Fin n) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℝ :=
  kronProd fun k ↦ if k = i ∨ k = j then bitProjMatrix else 1

/-- `liftedLinearOp n i` is diagonal. -/
theorem liftedLinearOp_isDiag (n : ℕ) (i : Fin n) {a b : Fin n → Fin 2} (hab : a ≠ b) :
    liftedLinearOp n i a b = 0 := by
  have hdiag : liftedLinearOp n i =
      kronProd (fun k ↦ Matrix.diagonal (if k = i then ![1, 0] else ![1, 1])) := by
    unfold liftedLinearOp
    congr 1
    funext k
    split_ifs
    · exact bitProjMatrix_eq_diagonal
    · ext p q
      fin_cases p <;> fin_cases q <;> simp
  rw [hdiag, kronProd_diagonal, Matrix.diagonal_apply_ne _ hab]

/-- `liftedQuadOp n i j` is diagonal. -/
theorem liftedQuadOp_isDiag (n : ℕ) (i j : Fin n) {a b : Fin n → Fin 2} (hab : a ≠ b) :
    liftedQuadOp n i j a b = 0 := by
  have hdiag : liftedQuadOp n i j =
      kronProd (fun k ↦ Matrix.diagonal (if k = i ∨ k = j then ![1, 0] else ![1, 1])) := by
    unfold liftedQuadOp
    congr 1
    funext k
    split_ifs
    · exact bitProjMatrix_eq_diagonal
    · ext p q
      fin_cases p <;> fin_cases q <;> simp
  rw [hdiag, kronProd_diagonal, Matrix.diagonal_apply_ne _ hab]

/-- `liftedLinearOp n i` acts on `F(x)` with eigenvalue `xᵢ`. -/
theorem liftedLinearOp_mulVec_configVec {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    liftedLinearOp n i *ᵥ configVec x = bitVal (x i) • configVec x := by
  rw [liftedLinearOp, configVec, kronProd_mulVec_vecTensor]
  funext a
  simp only [vecTensor, Pi.smul_apply, smul_eq_mul]
  have hstep : ∀ k : Fin n,
      ((if k = i then bitProjMatrix else 1) *ᵥ bitBasisVec (x k)) (a k) =
        (if k = i then bitVal (x i) else 1) * bitBasisVec (x k) (a k) := by
    intro k
    split_ifs with hk
    · subst hk
      rw [bitProjMatrix_mulVec_bitBasisVec]
      simp
    · simp
  simp_rw [hstep, Finset.prod_mul_distrib]
  congr 1
  simp [Finset.prod_ite_eq']

/-- For `i < j`, `liftedQuadOp n i j` acts on `F(x)` with eigenvalue `xᵢ xⱼ`. -/
theorem liftedQuadOp_mulVec_configVec {n : ℕ} {i j : Fin n} (hij : i < j) (x : Fin n → Bool) :
    liftedQuadOp n i j *ᵥ configVec x = (bitVal (x i) * bitVal (x j)) • configVec x := by
  rw [liftedQuadOp, configVec, kronProd_mulVec_vecTensor]
  funext a
  simp only [vecTensor, Pi.smul_apply, smul_eq_mul]
  have hstep : ∀ k : Fin n,
      ((if k = i ∨ k = j then bitProjMatrix else 1) *ᵥ bitBasisVec (x k)) (a k) =
        (if k = i then bitVal (x i) else if k = j then bitVal (x j) else 1) *
          bitBasisVec (x k) (a k) := by
    intro k
    by_cases hki : k = i
    · subst hki
      simp only [true_or, ↓reduceIte, bitProjMatrix_mulVec_bitBasisVec, Pi.smul_apply,
        smul_eq_mul]
    · by_cases hkj : k = j
      · subst hkj
        simp only [or_true, ↓reduceIte, hki, bitProjMatrix_mulVec_bitBasisVec, Pi.smul_apply,
          smul_eq_mul]
      · simp [hki, hkj]
  simp_rw [hstep, Finset.prod_mul_distrib]
  congr 1
  have hne : i ≠ j := ne_of_lt hij
  have hprod :
      (∏ k : Fin n, if k = i then bitVal (x i) else if k = j then bitVal (x j) else 1) =
        bitVal (x i) * bitVal (x j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    congr 1
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
    simp only [hne.symm, ↓reduceIte]
    have hrest :
        (∏ k ∈ (Finset.univ.erase i).erase j,
          if k = i then bitVal (x i) else if k = j then bitVal (x j) else 1) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      simp [hk.1, hk.2.1]
    rw [hrest, mul_one]
  exact hprod

/-- Total `2^n × 2^n` lifted QUBO Hamiltonian matrix (`main.tex:449`). -/
noncomputable def quboHamiltonian {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℝ :=
  ∑ i : Fin n, Q i i • liftedLinearOp n i +
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), Q i j • liftedQuadOp n i j

/-- **Diagonality Theorem (`main.tex:449`)**: The lifted QUBO Hamiltonian matrix is diagonal. -/
theorem quboHamiltonian_isDiag {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    {a b : Fin n → Fin 2} (hab : a ≠ b) : quboHamiltonian Q a b = 0 := by
  simp only [quboHamiltonian, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
  · intro i _
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [liftedQuadOp_isDiag n i j hab, mul_zero]
  · intro i _
    rw [liftedLinearOp_isDiag n i hab, mul_zero]

/-- **Exact Diagonalization Eigenvector Theorem (Section 4.1, `main.tex:425–450`)**: Every
embedded binary configuration `F(x)` is an eigenvector of `quboHamiltonian Q` with eigenvalue
`quboEnergy Q x`. -/
theorem quboHamiltonian_mulVec_configVec {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → Bool) :
    quboHamiltonian Q *ᵥ configVec x = quboEnergy Q x • configVec x := by
  rw [quboHamiltonian, quboEnergy_eq_sum, Matrix.add_mulVec, add_smul]
  congr 1
  · rw [Matrix.sum_mulVec, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.smul_mulVec, liftedLinearOp_mulVec_configVec, smul_smul]
  · rw [Matrix.sum_mulVec, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.sum_mulVec, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [Matrix.smul_mulVec, liftedQuadOp_mulVec_configVec hj, smul_smul, mul_assoc]

/-- The diagonal entry of `quboHamiltonian Q` at `configIndex x` equals `quboEnergy Q x`. -/
theorem quboHamiltonian_diag_configIndex {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → Bool) :
    quboHamiltonian Q (configIndex x) (configIndex x) = quboEnergy Q x := by
  have h := congrFun (quboHamiltonian_mulVec_configVec Q x) (configIndex x)
  simp only [Matrix.mulVec, dotProduct, configVec_apply, Pi.smul_apply, smul_eq_mul, ↓reduceIte,
    mul_one, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ] at h
  exact h

/-- **Exact Spectral Multiplicity Theorem (`main.tex:471`)**: For every `E ∈ ℝ`, the
multiplicity of `E` on the diagonal of `quboHamiltonian Q` equals the number of binary
configurations `x : Fin n → Bool` with QUBO energy `quboEnergy Q x = E`. -/
theorem quboHamiltonian_eigenvalue_multiplicity {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (E : ℝ) :
    Nat.card {a : Fin n → Fin 2 // quboHamiltonian Q a a = E} =
      Nat.card {x : Fin n → Bool // quboEnergy Q x = E} := by
  refine Nat.card_congr ?_
  refine
    { toFun := fun a ↦ ⟨(configIndexEquiv n).symm a.1, by
        have h := quboHamiltonian_diag_configIndex Q ((configIndexEquiv n).symm a.1)
        have heq : configIndex ((configIndexEquiv n).symm a.1) = a.1 :=
          (configIndexEquiv n).apply_symm_apply a.1
        rw [heq] at h
        exact h.symm.trans a.2⟩
      invFun := fun x ↦ ⟨configIndex x.1,
        (quboHamiltonian_diag_configIndex Q x.1).trans x.2⟩
      left_inv := fun a ↦ Subtype.ext ((configIndexEquiv n).apply_symm_apply a.1)
      right_inv := fun x ↦ Subtype.ext ((configIndexEquiv n).symm_apply_apply x.1) }

/-- Witness for the index-bound note on Eqs. (9)–(10) (`main.tex:438, 444`): with the literal
strict lower bound `0 < α < i` at `n = 2, i = 1`, the tensor product has only `1` factor
(dimension `2`) rather than `n = 2` factors (dimension `4`), whereas `0 ≤ α < i` yields all
`n = 2` factors and `liftedLinearOp 2 1` acts on `configVec (fun i ↦ i == 1)` with eigenvalue
`1`. -/
theorem eq_qi_map_x_index_bound_witness :
    (Finset.univ.filter fun α : Fin 2 ↦ (0 : Fin 2) < α ∧ α < 1).card + 1 +
        (Finset.univ.filter fun β : Fin 2 ↦ (1 : Fin 2) < β).card = 1 ∧
      (Finset.univ.filter fun α : Fin 2 ↦ α < (1 : Fin 2)).card + 1 +
        (Finset.univ.filter fun β : Fin 2 ↦ (1 : Fin 2) < β).card = 2 ∧
      liftedLinearOp 2 1 *ᵥ configVec (fun i : Fin 2 ↦ i == 1) =
        configVec (fun i : Fin 2 ↦ i == 1) := by
  refine ⟨by decide, by decide, ?_⟩
  simpa using liftedLinearOp_mulVec_configVec (1 : Fin 2) (fun i : Fin 2 ↦ i == 1)

/-! ### Hamming Distance on Eigenstate Configurations (Section 4.2, `main.tex:497–538`) -/

/-- Additive decomposition of Mathlib's `hammingDist` under splitting into original problem
variables and auxiliary variables. -/
theorem hammingDist_combineVar {n k : ℕ} (x₁ x₂ : Fin n → Bool) (a₁ a₂ : Fin k → Bool) :
    hammingDist (combineVar x₁ a₁) (combineVar x₂ a₂) =
      hammingDist x₁ x₂ + hammingDist a₁ a₂ := by
  simp only [hammingDist]
  let e : Fin (n + k) ≃ Fin n ⊕ Fin k := finSumFinEquiv.symm
  have hcard :
      (Finset.univ.filter fun i : Fin (n + k) ↦
          combineVar x₁ a₁ i ≠ combineVar x₂ a₂ i).card =
        (Finset.univ.filter fun s : Fin n ⊕ Fin k ↦
          combineVar x₁ a₁ (finSumFinEquiv s) ≠ combineVar x₂ a₂ (finSumFinEquiv s)).card := by
    refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa [e] using hi
    · intro i₁ _ i₂ _ h
      exact e.injective h
    · intro s hs
      refine ⟨finSumFinEquiv s, ?_, by simp [e]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact hs
  rw [hcard]
  have hsum :
      (Finset.univ.filter fun s : Fin n ⊕ Fin k ↦
          combineVar x₁ a₁ (finSumFinEquiv s) ≠ combineVar x₂ a₂ (finSumFinEquiv s)) =
        (Finset.univ.filter fun i : Fin n ↦ x₁ i ≠ x₂ i).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (Finset.univ.filter fun j : Fin k ↦ a₁ j ≠ a₂ j).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext s
    cases s with
    | inl i =>
      simp [finSumFinEquiv_apply_left, ← restrictVar_apply]
    | inr j =>
      simp [finSumFinEquiv_apply_right, ← restrictAux_apply]
  have hdisj :
      Disjoint
        ((Finset.univ.filter fun i : Fin n ↦ x₁ i ≠ x₂ i).map ⟨Sum.inl, Sum.inl_injective⟩)
        ((Finset.univ.filter fun j : Fin k ↦ a₁ j ≠ a₂ j).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hs₁ hs₂
    rcases hs₁ with ⟨i, -, rfl⟩
    rcases hs₂ with ⟨j, -, h⟩
    cases h
  rw [hsum, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

/-- For `Chancellor(J > 1)` (including `ChancellorJ5`), any two distinct ground states of a
satisfiable formula differ on at least one original 3-SAT variable, and their full Hamming
distance is at least the Hamming distance of their restricted 3-SAT assignments. -/
theorem chancellor_gt_one_distinct_groundStates_hammingDist {n : ℕ} {J : ℝ} (hJ : 1 < J)
    (φ : ThreeFormula n) (hsat : φ.toCNF.Satisfiable)
    {z₁ z₂ : Fin (n + φ.length) → Bool}
    (hz₁ : IsQuboGroundState (chanFormulaQubo J φ) z₁)
    (hz₂ : IsQuboGroundState (chanFormulaQubo J φ) z₂) (hne : z₁ ≠ z₂) :
    0 < hammingDist (restrictVar z₁) (restrictVar z₂) ∧
      hammingDist (restrictVar z₁) (restrictVar z₂) ≤ hammingDist z₁ z₂ := by
  have hvar_ne : restrictVar z₁ ≠ restrictVar z₂ := by
    intro heq
    have hinj := (chanFormula_groundState_bijective_of_gt_one hJ φ hsat).1
    have hsub : (⟨z₁, hz₁⟩ : {z // IsQuboGroundState (chanFormulaQubo J φ) z}) = ⟨z₂, hz₂⟩ :=
      hinj (Subtype.ext heq)
    exact hne (congrArg Subtype.val hsub)
  refine ⟨hammingDist_pos.mpr hvar_ne, ?_⟩
  have hhd : hammingDist z₁ z₂ =
      hammingDist (restrictVar z₁) (restrictVar z₂) +
        hammingDist (restrictAux z₁) (restrictAux z₂) := by
    conv_lhs =>
      rw [← combineVar_restrictVar_restrictAux z₁, ← combineVar_restrictVar_restrictAux z₂]
    exact hammingDist_combineVar _ _ _ _
  omega

/-- For `CountTrue`, any two distinct ground states of a satisfiable formula differ on at least
one original 3-SAT variable, and their full Hamming distance is at least the Hamming distance
of their restricted 3-SAT assignments. -/
theorem countTrue_distinct_groundStates_hammingDist {n : ℕ} (φ : ThreeFormula n)
    (hsat : φ.toCNF.Satisfiable)
    {z₁ z₂ : Fin (n + (countTrueAuxPairs φ).length) → Bool}
    (hz₁ : IsQuboGroundState (countTrueQubo φ) z₁)
    (hz₂ : IsQuboGroundState (countTrueQubo φ) z₂) (hne : z₁ ≠ z₂) :
    0 < hammingDist (restrictVar z₁) (restrictVar z₂) ∧
      hammingDist (restrictVar z₁) (restrictVar z₂) ≤ hammingDist z₁ z₂ := by
  have hvar_ne : restrictVar z₁ ≠ restrictVar z₂ := by
    intro heq
    have hinj := (countTrueQubo_groundState_bijective φ hsat).1
    have hsub : (⟨z₁, hz₁⟩ : {z // IsQuboGroundState (countTrueQubo φ) z}) = ⟨z₂, hz₂⟩ :=
      hinj (Subtype.ext heq)
    exact hne (congrArg Subtype.val hsub)
  refine ⟨hammingDist_pos.mpr hvar_ne, ?_⟩
  have hhd : hammingDist z₁ z₂ =
      hammingDist (restrictVar z₁) (restrictVar z₂) +
        hammingDist (restrictAux z₁) (restrictAux z₂) := by
    conv_lhs =>
      rw [← combineVar_restrictVar_restrictAux z₁, ← combineVar_restrictVar_restrictAux z₂]
    exact hammingDist_combineVar _ _ _ _
  omega

/-- **Unique-Solution Ground-State Rigidity (`main.tex:526–527`)**: When a 3-SAT formula `φ`
admits a unique satisfying assignment, both `ChancellorJ5` and `CountTrue` have a unique ground
state (zero distinct ground-state pairs at positive Hamming distance). -/
theorem unique_solution_implies_unique_groundState {n : ℕ} (φ : ThreeFormula n)
    (huniq : Nat.card {σ : Fin n → Bool // φ.toCNF.eval σ = true} = 1) :
    (∀ z₁ z₂, IsQuboGroundState (chancellorJ5Qubo φ) z₁ →
        IsQuboGroundState (chancellorJ5Qubo φ) z₂ → hammingDist z₁ z₂ = 0) ∧
      (∀ z₁ z₂, IsQuboGroundState (countTrueQubo φ) z₁ →
        IsQuboGroundState (countTrueQubo φ) z₂ → hammingDist z₁ z₂ = 0) := by
  have hne_sat : Nonempty {σ : Fin n → Bool // φ.toCNF.eval σ = true} :=
    Nat.card_pos_iff.mp (by omega) |>.1
  have hsat : φ.toCNF.Satisfiable := ⟨hne_sat.some.1, hne_sat.some.2⟩
  constructor
  · intro z₁ z₂ hz₁ hz₂
    have hcard : Nat.card {z : Fin (n + φ.length) → Bool //
        IsQuboGroundState (chancellorJ5Qubo φ) z} = 1 := by
      rw [chancellorJ5_groundState_card φ hsat, huniq]
    have hsub : Subsingleton {z : Fin (n + φ.length) → Bool //
        IsQuboGroundState (chancellorJ5Qubo φ) z} :=
      Finite.card_le_one_iff_subsingleton.mp (by omega)
    have heq : z₁ = z₂ := congrArg Subtype.val (hsub.elim ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩)
    rw [heq, hammingDist_self]
  · intro z₁ z₂ hz₁ hz₂
    have hcard : Nat.card {z : Fin (n + (countTrueAuxPairs φ).length) → Bool //
        IsQuboGroundState (countTrueQubo φ) z} = 1 := by
      rw [countTrueQubo_groundState_card φ hsat, huniq]
    have hsub : Subsingleton {z : Fin (n + (countTrueAuxPairs φ).length) → Bool //
        IsQuboGroundState (countTrueQubo φ) z} :=
      Finite.card_le_one_iff_subsingleton.mp (by omega)
    have heq : z₁ = z₂ := congrArg Subtype.val (hsub.elim ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩)
    rw [heq, hammingDist_self]

end Papers.arxiv_2312_11645
