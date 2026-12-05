module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivam Nadimpalli, Natalie Parham,
   Francisca Vasconcelos, Henry Yuen, "On the Pauli Spectrum of QAC0", arXiv:2311.09631,
   https://arxiv.org/abs/2311.09631, DOI: https://doi.org/10.1145/3618260.3649662. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pauli Decomposition, Frobenius Norm, and Partial Trace

This module formalizes Section 2.1 (and Definition 1) of *On the Pauli Spectrum of QAC0*
(`arXiv:2311.09631`):
- Partial trace `partialTraceSet` over an arbitrary qubit subset `S : Finset (Fin n)`
  (Definition 1, `def:partial-trace`), built directly over `Cslib.Quantum.partialTraceLeft`.
- Single-qubit Pauli operators `SinglePauli` (`I, X, Y, Z`) reusing `Cslib.Quantum.pauliX` and
  `Cslib.Quantum.pauliZ`, and `n`-qubit Pauli strings `PauliString n := Fin n → SinglePauli`
  with support `supp`, degree `degree`, and matrix realization `toMatrix`.
- Hilbert--Schmidt inner product `hsInner`, squared Frobenius norm `frobeniusNormSq`, and
  Frobenius norm `frobeniusNorm`, with unitary invariance and orthogonal projector contraction.
- Pauli coefficients `pauliCoeff`, Pauli expansion, Plancherel's identity, Parseval's identity,
  Pauli spectral weights `pauliWeightEq` / `pauliWeightLe` / `pauliWeightGt`
  (Definition 2, `def:pauli-weight`), and the computational-basis measurement channel `measChannel`.

## Main definitions

* `Papers.arxiv_2311_09631.SinglePauli`, `Papers.arxiv_2311_09631.PauliString`:
  single-qubit and `n`-qubit Pauli operators.
* `Papers.arxiv_2311_09631.hsInner`, `Papers.arxiv_2311_09631.frobeniusNormSq`,
  `Papers.arxiv_2311_09631.frobeniusNorm`: Hilbert--Schmidt inner product and Frobenius norm.
* `Papers.arxiv_2311_09631.pauliCoeff`, `Papers.arxiv_2311_09631.pauliWeightEq`,
  `Papers.arxiv_2311_09631.pauliWeightLe`, `Papers.arxiv_2311_09631.pauliWeightGt`:
  Pauli decomposition and spectral weights.
* `Papers.arxiv_2311_09631.partialTraceSet`, `Papers.arxiv_2311_09631.measChannel`:
  arbitrary-subset partial trace and computational-basis measurement channel.

## Main results

* `Papers.arxiv_2311_09631.pauli_orthonormal`, `Papers.arxiv_2311_09631.pauli_expansion`,
  `Papers.arxiv_2311_09631.pauli_plancherel`, `Papers.arxiv_2311_09631.pauli_parseval`:
  orthonormality, expansion, Plancherel, and Parseval identities for the Pauli basis.
* `Papers.arxiv_2311_09631.frobeniusNorm_mul_unitary`,
  `Papers.arxiv_2311_09631.frobeniusNorm_unitary_mul`,
  `Papers.arxiv_2311_09631.frobeniusNorm_projector_mul_le`:
  unitary invariance and projector contraction for the Frobenius norm.
* `Papers.arxiv_2311_09631.pauliWeightGt_measChannel_le`:
  computational-basis measurement does not increase Pauli weight at any level.
-/

public section

namespace Papers.arxiv_2311_09631

open Matrix Finset
open scoped BigOperators Kronecker ComplexOrder

/-! ### Partial trace over an arbitrary subset of qubits (Definition 1) -/

/-- Equivalence splitting a bit string `Fin n → Bool` into the coordinates in `S` and those
outside `S`. -/
noncomputable def subsetSplitEquiv {n : ℕ} (S : Finset (Fin n)) :
    (Fin n → Bool) ≃ ({i : Fin n // i ∈ S} → Bool) × ({i : Fin n // i ∉ S} → Bool) :=
  Equiv.piEquivPiSubtypeProd (fun i : Fin n => i ∈ S) (fun _ => Bool)

@[simp] theorem subsetSplitEquiv_apply_fst {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    (subsetSplitEquiv S x).1 = fun i => x i.1 := by
  rfl

@[simp] theorem subsetSplitEquiv_apply_snd {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    (subsetSplitEquiv S x).2 = fun i => x i.1 := by
  rfl

/-- **Definition 1 (`def:partial-trace`)**: partial trace `Tr_S(M)` over the subset of qubits
`S : Finset (Fin n)`, returning an operator on the remaining qubits `{i // i ∉ S}`. -/
noncomputable def partialTraceSet {n : ℕ} (S : Finset (Fin n))
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix ({i : Fin n // i ∉ S} → Bool) ({i : Fin n // i ∉ S} → Bool) ℂ :=
  Cslib.Quantum.partialTraceLeft (M.submatrix (subsetSplitEquiv S).symm (subsetSplitEquiv S).symm)

theorem partialTraceSet_apply {n : ℕ} (S : Finset (Fin n))
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (y y' : {i : Fin n // i ∉ S} → Bool) :
    partialTraceSet S M y y' =
      ∑ k : {i : Fin n // i ∈ S} → Bool,
        M ((subsetSplitEquiv S).symm (k, y)) ((subsetSplitEquiv S).symm (k, y')) := by
  simp [partialTraceSet, Cslib.Quantum.partialTraceLeft_apply]

theorem partialTraceSet_add {n : ℕ} (S : Finset (Fin n))
    (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    partialTraceSet S (A + B) = partialTraceSet S A + partialTraceSet S B := by
  ext y y'
  simp [partialTraceSet_apply, Finset.sum_add_distrib]

theorem partialTraceSet_smul {n : ℕ} (S : Finset (Fin n)) (c : ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    partialTraceSet S (c • A) = c • partialTraceSet S A := by
  ext y y'
  simp [partialTraceSet_apply, Finset.mul_sum]

theorem trace_partialTraceSet {n : ℕ} (S : Finset (Fin n))
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (partialTraceSet S M).trace = M.trace := by
  rw [partialTraceSet, Cslib.Quantum.trace_partialTraceLeft]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp (subsetSplitEquiv S).symm (fun x => M x x)

theorem posSemidef_partialTraceSet {n : ℕ} (S : Finset (Fin n))
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hM : M.PosSemidef) :
    (partialTraceSet S M).PosSemidef :=
  Cslib.Quantum.posSemidef_partialTraceLeft (hM.submatrix _)

/-! ### Single-qubit and multi-qubit Pauli operators -/

/-- The four single-qubit Pauli operators `I, X, Y, Z`. -/
inductive SinglePauli : Type
  | I
  | X
  | Y
  | Z
  deriving DecidableEq, Repr

instance : Fintype SinglePauli where
  elems := {.I, .X, .Y, .Z}
  complete p := by cases p <;> simp

@[simp] theorem card_singlePauli : Fintype.card SinglePauli = 4 := rfl

/-- The Pauli matrix `Y = [[0, -i], [i, 0]]`, indexed by `Bool`. -/
noncomputable def pauliY : Matrix Bool Bool ℂ :=
  fun b c => if b = !c then (if c then -Complex.I else Complex.I) else 0

/-- Matrix realization of a single-qubit Pauli operator, reusing `Cslib.Quantum.pauliX` and
`Cslib.Quantum.pauliZ`. -/
noncomputable def SinglePauli.toMatrix : SinglePauli → Matrix Bool Bool ℂ
  | .I => 1
  | .X => Cslib.Quantum.pauliX
  | .Y => pauliY
  | .Z => Cslib.Quantum.pauliZ

@[simp] theorem SinglePauli.toMatrix_I : SinglePauli.I.toMatrix = 1 := by rfl
@[simp] theorem SinglePauli.toMatrix_X : SinglePauli.X.toMatrix = Cslib.Quantum.pauliX := by rfl
@[simp] theorem SinglePauli.toMatrix_Y : SinglePauli.Y.toMatrix = pauliY := by rfl
@[simp] theorem SinglePauli.toMatrix_Z : SinglePauli.Z.toMatrix = Cslib.Quantum.pauliZ := by rfl

theorem SinglePauli.toMatrix_isHermitian (p : SinglePauli) : p.toMatrix.IsHermitian := by
  cases p with
  | I => exact isHermitian_one
  | X => exact Cslib.Quantum.pauliX_isHermitian
  | Y =>
    ext b c
    cases b <;> cases c <;> simp [SinglePauli.toMatrix, pauliY, Matrix.conjTranspose_apply]
  | Z => exact Cslib.Quantum.pauliZ_isHermitian

theorem SinglePauli.toMatrix_mul_self (p : SinglePauli) : p.toMatrix * p.toMatrix = 1 := by
  cases p with
  | I => simp
  | X => exact Cslib.Quantum.pauliX_mul_self
  | Y =>
    ext b c
    cases b <;> cases c <;> simp [SinglePauli.toMatrix, pauliY, Matrix.mul_apply]
  | Z => exact Cslib.Quantum.pauliZ_mul_self

theorem SinglePauli.toMatrix_mem_unitaryGroup (p : SinglePauli) :
    p.toMatrix ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, p.toMatrix_isHermitian.eq,
    p.toMatrix_mul_self]

theorem SinglePauli.trace_toMatrix (p : SinglePauli) :
    p.toMatrix.trace = if p = .I then 2 else 0 := by
  cases p <;>
    simp [SinglePauli.toMatrix, pauliY, Matrix.trace, Matrix.diag_apply]

theorem SinglePauli.trace_mul_toMatrix (p q : SinglePauli) :
    (p.toMatrix * q.toMatrix).trace = if p = q then 2 else 0 := by
  cases p <;> cases q <;>
    simp [SinglePauli.toMatrix, pauliY, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] <;>
    norm_num

theorem SinglePauli.transpose_toMatrix (p : SinglePauli) :
    p.toMatrixᵀ = (if p = .Y then (-1 : ℂ) else 1) • p.toMatrix := by
  cases p with
  | I => simp
  | X =>
    ext b c; cases b <;> cases c <;> simp [SinglePauli.toMatrix]
  | Y =>
    ext b c; cases b <;> cases c <;> simp [SinglePauli.toMatrix, pauliY]
  | Z =>
    ext b c; cases b <;> cases c <;> simp [SinglePauli.toMatrix]

/-- Single-qubit Pauli basis expansion: `M = ½ ∑_{p} Tr(p M) p`. -/
theorem SinglePauli.basis_expansion (M : Matrix Bool Bool ℂ) :
    M = (2 : ℂ)⁻¹ • ∑ p : SinglePauli, (p.toMatrix * M).trace • p.toMatrix := by
  have huniv : (Finset.univ : Finset SinglePauli) = {.I, .X, .Y, .Z} := rfl
  ext b c
  rw [Matrix.smul_apply, Matrix.sum_apply, huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_singleton, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_bool]
  cases b <;> cases c
  · simp [SinglePauli.toMatrix, pauliY]; ring
  · simp [SinglePauli.toMatrix, pauliY]; ring_nf; simp only [Complex.I_sq]; ring
  · simp [SinglePauli.toMatrix, pauliY]; ring_nf; simp only [Complex.I_sq]; ring
  · simp [SinglePauli.toMatrix, pauliY]; ring

/-- An `n`-qubit Pauli string `P ∈ {I, X, Y, Z}^{⊗ n}`. -/
abbrev PauliString (n : ℕ) : Type := Fin n → SinglePauli

namespace PauliString

/-- The support `supp(P) = {i ∈ [n] : P_i ≠ I}` of an `n`-qubit Pauli string. -/
def supp {n : ℕ} (P : PauliString n) : Finset (Fin n) :=
  Finset.univ.filter fun i => P i ≠ .I

@[simp] theorem mem_supp_iff {n : ℕ} (P : PauliString n) (i : Fin n) :
    i ∈ P.supp ↔ P i ≠ .I := by
  simp [supp]

/-- The degree `|P| = |supp(P)|` of an `n`-qubit Pauli string. -/
def degree {n : ℕ} (P : PauliString n) : ℕ :=
  (supp P).card

theorem degree_eq_card_supp {n : ℕ} (P : PauliString n) : P.degree = P.supp.card := by
  rfl

/-- Matrix realization `P = ⊗_{i=1}^n P_i ∈ M_{2^n}` of an `n`-qubit Pauli string. -/
noncomputable def toMatrix {n : ℕ} (P : PauliString n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun x y => ∏ i : Fin n, (P i).toMatrix (x i) (y i)

@[simp] theorem toMatrix_apply {n : ℕ} (P : PauliString n) (x y : Fin n → Bool) :
    P.toMatrix x y = ∏ i : Fin n, (P i).toMatrix (x i) (y i) := by rfl

theorem toMatrix_isHermitian {n : ℕ} (P : PauliString n) : P.toMatrix.IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, toMatrix_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := (P i).toMatrix_isHermitian
  simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h (x i)) (y i)

theorem toMatrix_mul {n : ℕ} (P Q : PauliString n) (x z : Fin n → Bool) :
    (P.toMatrix * Q.toMatrix) x z =
      ∏ i : Fin n, ((P i).toMatrix * (Q i).toMatrix) (x i) (z i) := by
  simp only [Matrix.mul_apply, toMatrix_apply]
  have h : (∑ y : Fin n → Bool, (∏ i : Fin n, (P i).toMatrix (x i) (y i)) *
      (∏ i : Fin n, (Q i).toMatrix (y i) (z i))) =
      ∑ y : Fin n → Bool, ∏ i : Fin n, (P i).toMatrix (x i) (y i) * (Q i).toMatrix (y i) (z i) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.prod_mul_distrib]
  rw [h]
  exact (Fintype.prod_sum (fun i b => (P i).toMatrix (x i) b * (Q i).toMatrix b (z i))).symm

theorem toMatrix_mul_self {n : ℕ} (P : PauliString n) : P.toMatrix * P.toMatrix = 1 := by
  ext x z
  rw [toMatrix_mul, Matrix.one_apply]
  simp only [SinglePauli.toMatrix_mul_self, Matrix.one_apply]
  by_cases h : x = z
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem toMatrix_mem_unitaryGroup {n : ℕ} (P : PauliString n) :
    P.toMatrix ∈ unitaryGroup (Fin n → Bool) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, P.toMatrix_isHermitian.eq, P.toMatrix_mul_self]

theorem trace_toMatrix_mul {n : ℕ} (P Q : PauliString n) :
    (P.toMatrix * Q.toMatrix).trace = if P = Q then (2 : ℂ) ^ n else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, toMatrix_mul]
  rw [show (∑ i : Fin n → Bool, ∏ j : Fin n,
        ((P j).toMatrix * (Q j).toMatrix) (i j) (i j)) =
      ∏ j : Fin n, ∑ b : Bool, ((P j).toMatrix * (Q j).toMatrix) b b from
    (Fintype.prod_sum (fun j b => ((P j).toMatrix * (Q j).toMatrix) b b)).symm]
  have h (i : Fin n) :
      (∑ b : Bool, ((P i).toMatrix * (Q i).toMatrix) b b) = if P i = Q i then 2 else 0 := by
    simpa [Matrix.trace, Matrix.diag_apply] using SinglePauli.trace_mul_toMatrix (P i) (Q i)
  simp only [h]
  by_cases hPQ : P = Q
  · subst hPQ; simp
  · rw [ite_eq_right hPQ]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hPQ
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem toMatrix_one_eq {n : ℕ} :
    PauliString.toMatrix (fun _ : Fin n => SinglePauli.I) =
      (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  ext x y
  simp only [toMatrix_apply, SinglePauli.toMatrix_I, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem trace_toMatrix {n : ℕ} (P : PauliString n) :
    P.toMatrix.trace = if P = (fun _ => .I) then (2 : ℂ) ^ n else 0 := by
  have h2 := trace_toMatrix_mul (fun _ => .I) P
  rw [toMatrix_one_eq, Matrix.one_mul] at h2
  rw [h2]
  exact if_congr eq_comm rfl rfl

theorem transpose_toMatrix {n : ℕ} (P : PauliString n) :
    P.toMatrixᵀ = ((-1 : ℂ) ^ #{i : Fin n | P i = .Y}) • P.toMatrix := by
  ext x y
  simp only [Matrix.transpose_apply, toMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  have h (i : Fin n) :
      (P i).toMatrix (y i) (x i) = (if P i =
        .Y then (-1 : ℂ) else 1) * (P i).toMatrix (x i) (y i) := by
    have ht := SinglePauli.transpose_toMatrix (P i)
    simpa [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] using
      congrFun (congrFun ht (x i)) (y i)
  simp_rw [h, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const]

/-- The Pauli string `Z_S = ⊗_{i=1}^n Z^{1_{i ∈ S}}` (Equation `eq:pauli-subset-notation`). -/
def zSubset {n : ℕ} (S : Finset (Fin n)) : PauliString n :=
  fun i => if i ∈ S then .Z else .I

@[simp] theorem degree_zSubset {n : ℕ} (S : Finset (Fin n)) :
    (zSubset S).degree = S.card := by
  simp [degree, supp, zSubset]

theorem zSubset_toMatrix_apply {n : ℕ} (S : Finset (Fin n)) (x y : Fin n → Bool) :
    (zSubset S).toMatrix x y =
      if x = y then (Cslib.BitString.chi ℝ S x : ℂ) else 0 := by
  simp only [toMatrix_apply, zSubset, Cslib.BitString.chi]
  by_cases h : x = y
  · subst h
    simp only [↓reduceIte]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ S)]
    have h1 : ∏ i ∈ Finset.univ.filter (fun i => i ∈ S),
        (if i ∈ S then SinglePauli.Z else SinglePauli.I).toMatrix (x i) (x i) =
        ∏ i ∈ S, (-1 : ℂ) ^ (x i).toNat := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [ite_eq_left hi]
      cases x i <;> simp [SinglePauli.toMatrix]
    have h2 : ∏ i ∈ Finset.univ.filter (fun i => i ∉ S),
        (if i ∈ S then SinglePauli.Z else SinglePauli.I).toMatrix (x i) (x i) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      rw [ite_eq_right (Finset.mem_filter.mp hi).2]
      simp [SinglePauli.toMatrix]
    rw [h1, h2, mul_one]
    push_cast; rfl
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    split_ifs <;> simp [SinglePauli.toMatrix, hi]

/-- The Pauli string `Z_S` coincides with `Cslib.Quantum.pauliZPow`. -/
theorem zSubset_toMatrix_eq_pauliZPow {n : ℕ} (S : Finset (Fin n)) :
    (zSubset S).toMatrix = Cslib.Quantum.pauliZPow (fun i => decide (i ∈ S)) := by
  ext x y
  rw [zSubset_toMatrix_apply, Cslib.Quantum.pauliZPow_apply]
  split_ifs with h
  · subst h
    congr 1
    rw [Cslib.BitString.chi_eq_neg_one_pow_parityOn, Cslib.BitString.signVal_eq_neg_one_pow]
    congr 1
    rw [Cslib.parityOn_eq_sum]
    have hdot : (fun i : Fin n => decide (i ∈ S)) ⬝ᵥ x = ∑ i ∈ S, x i := by
      change ∑ i : Fin n, decide (i ∈ S) * x i = ∑ i ∈ S, x i
      have hterm : ∀ i : Fin n, decide (i ∈ S) * x i = if i ∈ S then x i else 0 := by
        intro i
        by_cases hi : i ∈ S
        · simp only [hi, decide_true, ↓reduceIte]; cases x i <;> decide
        · simp only [hi, decide_false, ↓reduceIte]; cases x i <;> decide
      simp_rw [hterm]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hdot]
  · rfl

end PauliString

/-! ### Hilbert--Schmidt inner product and Frobenius norm -/

/-- The **Hilbert--Schmidt inner product** `⟨A, B⟩ = Tr(A† B)` on finite matrices. -/
def hsInner {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) : ℂ :=
  (Aᴴ * B).trace

theorem hsInner_eq_trace {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    hsInner A B = (Aᴴ * B).trace := by
  rfl

/-- The squared **Frobenius norm** `‖A‖_F² = ∑_{i, j} |A_{i, j}|²`. -/
noncomputable def frobeniusNormSq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : ℝ :=
  ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2

theorem frobeniusNormSq_eq_sum {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    frobeniusNormSq A = ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2 := by
  rfl

/-- The **Frobenius norm** `‖A‖_F = √(∑_{i, j} |A_{i, j}|²)`. -/
noncomputable def frobeniusNorm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (frobeniusNormSq A)

theorem frobeniusNormSq_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobeniusNorm_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    0 ≤ frobeniusNorm A :=
  Real.sqrt_nonneg _

@[simp] theorem frobeniusNorm_sq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    frobeniusNorm A ^ 2 = frobeniusNormSq A :=
  Real.sq_sqrt (frobeniusNormSq_nonneg A)

theorem hsInner_self_eq_frobeniusNormSq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    hsInner A A = (frobeniusNormSq A : ℂ) := by
  simp only [hsInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    frobeniusNormSq, Complex.ofReal_sum, Complex.ofReal_pow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  let a : ℂ := A i j
  change star a * a = (‖a‖ : ℂ) ^ 2
  rw [Complex.star_def, Complex.conj_mul']

theorem frobeniusNormSq_eq_zero_iff {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    frobeniusNormSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have hi : ∑ k : ι, ‖A i k‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        Finset.sum_nonneg fun l _ => sq_nonneg _).mp h i (Finset.mem_univ i)
    have hij : ‖A i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  · rintro rfl
    simp [frobeniusNormSq]

theorem frobeniusNorm_eq_zero_iff {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    frobeniusNorm A = 0 ↔ A = 0 := by
  rw [frobeniusNorm, Real.sqrt_eq_zero (frobeniusNormSq_nonneg A), frobeniusNormSq_eq_zero_iff]

theorem frobeniusNormSq_conjTranspose {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    frobeniusNormSq Aᴴ = frobeniusNormSq A := by
  simp only [frobeniusNormSq, Matrix.conjTranspose_apply, norm_star]
  exact Finset.sum_comm

theorem frobeniusNormSq_transpose {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    frobeniusNormSq Aᵀ = frobeniusNormSq A := by
  simp only [frobeniusNormSq, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem frobeniusNormSq_conj {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    frobeniusNormSq (A.map star) = frobeniusNormSq A := by
  simp [frobeniusNormSq]

@[simp] theorem frobeniusNormSq_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    frobeniusNormSq (1 : Matrix ι ι ℂ) = Fintype.card ι := by
  have h : ∀ i : ι, ∑ j : ι, ‖(1 : Matrix ι ι ℂ) i j‖ ^ 2 = 1 := fun i => by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp
  simp [frobeniusNormSq, h]

theorem frobeniusNormSq_smul {ι : Type*} [Fintype ι] (c : ℂ) (A : Matrix ι ι ℂ) :
    frobeniusNormSq (c • A) = ‖c‖ ^ 2 * frobeniusNormSq A := by
  simp only [frobeniusNormSq, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    ← Finset.mul_sum]

theorem frobeniusNormSq_kronecker {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    frobeniusNormSq (A ⊗ₖ B) = frobeniusNormSq A * frobeniusNormSq B := by
  simp only [frobeniusNormSq, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, norm_mul, mul_pow]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  have h1 : ∀ k : ι,
      (∑ j : κ, ∑ l : κ, ‖A i k‖ ^ 2 * ‖B j l‖ ^ 2) =
        ‖A i k‖ ^ 2 * ∑ j : κ, ∑ l : κ, ‖B j l‖ ^ 2 := fun k => by
    simp only [← Finset.mul_sum]
  have h2 : ∑ j : κ, ∑ k : ι, ∑ l : κ, ‖A i k‖ ^ 2 * ‖B j l‖ ^ 2 =
      ∑ k : ι, ∑ j : κ, ∑ l : κ, ‖A i k‖ ^ 2 * ‖B j l‖ ^ 2 := Finset.sum_comm
  rw [h2]
  exact Finset.sum_congr rfl fun k _ => h1 k

theorem frobeniusNormSq_unitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    frobeniusNormSq (U * A) = frobeniusNormSq A := by
  have h : (hsInner (U * A) (U * A)) = hsInner A A := by
    simp only [hsInner, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hU' : Uᴴ * U = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
    rw [← Matrix.mul_assoc Uᴴ U A, hU', Matrix.one_mul]
  rw [hsInner_self_eq_frobeniusNormSq, hsInner_self_eq_frobeniusNormSq] at h
  exact Complex.ofReal_injective h

theorem frobeniusNormSq_mul_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    frobeniusNormSq (A * U) = frobeniusNormSq A := by
  have hUs : Uᴴ ∈ unitaryGroup ι ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  rw [← frobeniusNormSq_conjTranspose (A * U), Matrix.conjTranspose_mul,
    frobeniusNormSq_unitary_mul hUs, frobeniusNormSq_conjTranspose]

theorem frobeniusNorm_unitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    frobeniusNorm (U * A) = frobeniusNorm A := by
  simp [frobeniusNorm, frobeniusNormSq_unitary_mul hU]

theorem frobeniusNorm_mul_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    frobeniusNorm (A * U) = frobeniusNorm A := by
  simp [frobeniusNorm, frobeniusNormSq_mul_unitary A hU]

/-- Orthogonal projectors do not increase the squared Frobenius norm: if `Pᴴ = P` and `P * P = P`,
then `‖P A‖_F² ≤ ‖A‖_F²`. -/
theorem frobeniusNormSq_projector_mul_le {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hP : P * P = P) (A : Matrix ι ι ℂ) :
    frobeniusNormSq (P * A) ≤ frobeniusNormSq A := by
  classical
  have hdiff : frobeniusNormSq A - frobeniusNormSq (P * A) = frobeniusNormSq ((1 - P) * A) := by
    apply Complex.ofReal_injective
    push_cast
    rw [← hsInner_self_eq_frobeniusNormSq, ← hsInner_self_eq_frobeniusNormSq,
      ← hsInner_self_eq_frobeniusNormSq]
    simp only [hsInner, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, hH.eq, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc, Matrix.trace_sub]
    have hPA : P * (P * A) = P * A := by rw [← Matrix.mul_assoc, hP]
    rw [hPA]
    ring
  linarith [frobeniusNormSq_nonneg ((1 - P) * A)]

theorem frobeniusNorm_projector_mul_le {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hP : P * P = P) (A : Matrix ι ι ℂ) :
    frobeniusNorm (P * A) ≤ frobeniusNorm A :=
  Real.sqrt_le_sqrt (frobeniusNormSq_projector_mul_le hH hP A)

theorem frobeniusNorm_triangle {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    frobeniusNorm (A + B) ≤ frobeniusNorm A + frobeniusNorm B := by
  have hA := frobeniusNorm_nonneg A
  have hB := frobeniusNorm_nonneg B
  rw [← sq_le_sq₀ (frobeniusNorm_nonneg _) (by linarith)]
  rw [frobeniusNorm_sq, add_sq, frobeniusNorm_sq, frobeniusNorm_sq]
  have hcs : ∑ i : ι, ∑ j : ι, ‖A i j‖ * ‖B i j‖ ≤ frobeniusNorm A * frobeniusNorm B := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (ι × ι))
      (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
    simpa [Fintype.sum_prod_type, frobeniusNorm, frobeniusNormSq] using h1
  have hpt : frobeniusNormSq (A + B) ≤
      frobeniusNormSq A + 2 * (∑ i : ι, ∑ j : ι, ‖A i j‖ * ‖B i j‖) + frobeniusNormSq B := by
    simp only [frobeniusNormSq, Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have htri := norm_add_le (A i j) (B i j)
    nlinarith [norm_nonneg (A i j), norm_nonneg (B i j), norm_nonneg (A i j + B i j)]
  linarith

theorem frobeniusNorm_sub_triangle {ι : Type*} [Fintype ι] (A B C : Matrix ι ι ℂ) :
    frobeniusNorm (A - C) ≤ frobeniusNorm (A - B) + frobeniusNorm (B - C) := by
  simpa [sub_add_sub_cancel] using frobeniusNorm_triangle (A - B) (B - C)

theorem frobeniusNorm_sum_le {ι α : Type*} [Fintype ι] (s : Finset α)
    (f : α → Matrix ι ι ℂ) :
    frobeniusNorm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, frobeniusNorm (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobeniusNorm, frobeniusNormSq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (frobeniusNorm_triangle _ _).trans (add_le_add le_rfl ih)

theorem frobeniusNormSq_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (A : Matrix ι ι ℂ) :
    frobeniusNormSq (A.submatrix e e) = frobeniusNormSq A := by
  simp only [frobeniusNormSq, Matrix.submatrix_apply]
  calc ∑ i : κ, ∑ j : κ, ‖A (e i) (e j)‖ ^ 2
      = ∑ i : κ, ∑ j : ι, ‖A (e i) j‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => Equiv.sum_comp e (fun j => ‖A (e i) j‖ ^ 2)
    _ = ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2 :=
        Equiv.sum_comp e (fun i => ∑ j : ι, ‖A i j‖ ^ 2)

/-! ### Pauli decomposition, Plancherel, Parseval, and Pauli weights -/

/-- The **Pauli coefficient** `Â(P) = 2⁻ⁿ ⟨P, A⟩ = 2⁻ⁿ Tr(P A)` of `A ∈ M_{2^n}` at `P`. -/
noncomputable def pauliCoeff {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (P : PauliString n) : ℂ :=
  ((2 : ℂ) ^ n)⁻¹ * hsInner P.toMatrix A

theorem pauliCoeff_eq_trace {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (P : PauliString n) :
    pauliCoeff A P = ((2 : ℂ) ^ n)⁻¹ * (P.toMatrix * A).trace := by
  simp [pauliCoeff, hsInner, P.toMatrix_isHermitian.eq]

theorem pauliCoeff_add {n : ℕ} (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (P : PauliString n) :
    pauliCoeff (A + B) P = pauliCoeff A P + pauliCoeff B P := by
  simp [pauliCoeff_eq_trace, Matrix.trace_add, mul_add]

theorem pauliCoeff_sub {n : ℕ} (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (P : PauliString n) :
    pauliCoeff (A - B) P = pauliCoeff A P - pauliCoeff B P := by
  simp [pauliCoeff_eq_trace, Matrix.trace_sub, mul_sub]

theorem pauliCoeff_smul {n : ℕ} (c : ℂ) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (P : PauliString n) :
    pauliCoeff (c • A) P = c * pauliCoeff A P := by
  simp [pauliCoeff_eq_trace, Matrix.trace_smul, smul_eq_mul]
  ring

theorem pauliCoeff_sum {n : ℕ} {α : Type*} (s : Finset α)
    (f : α → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (P : PauliString n) :
    pauliCoeff (∑ a ∈ s, f a) P = ∑ a ∈ s, pauliCoeff (f a) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pauliCoeff_eq_trace]
  | insert a s ha ih => simp [Finset.sum_insert ha, pauliCoeff_add, ih]

theorem pauliCoeff_pauliString {n : ℕ} (Q P : PauliString n) :
    pauliCoeff Q.toMatrix P = if P = Q then 1 else 0 := by
  rw [pauliCoeff_eq_trace, PauliString.trace_toMatrix_mul]
  split_ifs
  · exact inv_mul_cancel₀ (pow_ne_zero n (by norm_num))
  · simp

theorem pauliCoeff_hermitian_conj {n : ℕ} {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : A.IsHermitian) (P : PauliString n) :
    star (pauliCoeff A P) = pauliCoeff A P := by
  rw [pauliCoeff_eq_trace, star_mul', star_inv₀, star_pow, Complex.star_def,
    map_ofNat (starRingEnd ℂ) 2, ← Complex.star_def,
    ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, P.toMatrix_isHermitian.eq,
    Matrix.trace_mul_comm]

/-- **Pauli expansion**: every `2^n × 2^n` complex matrix equals `∑_P Â(P) P`. -/
theorem pauli_expansion {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    A = ∑ P : PauliString n, pauliCoeff A P • P.toMatrix := by
  induction n with
  | zero =>
    ext x y
    have hx : x = Fin.elim0 := funext fun i => i.elim0
    have hy : y = Fin.elim0 := funext fun i => i.elim0
    subst hx; subst hy
    have hP : (Finset.univ : Finset (PauliString 0)) = {Fin.elim0} := by
      ext P; simp [funext_iff]
    rw [Matrix.sum_apply, hP, Finset.sum_singleton]
    simp only [pauliCoeff_eq_trace, pow_zero, inv_one, one_mul, Matrix.smul_apply, smul_eq_mul,
      PauliString.toMatrix_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    have hfin : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext u; simp [funext_iff]
    rw [hfin, Finset.sum_singleton, Finset.sum_singleton]
  | succ n ih =>
    let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
      (Fin.consEquiv (fun _ => Bool)).symm
    let eP : PauliString (n + 1) ≃ SinglePauli × PauliString n :=
      (Fin.consEquiv (fun _ => SinglePauli)).symm
    have hsplit (P : PauliString (n + 1)) (x y : Fin (n + 1) → Bool) :
        P.toMatrix x y = (P 0).toMatrix (x 0) (y 0) *
          PauliString.toMatrix (fun i : Fin n => P i.succ) (fun i => x i.succ)
            (fun i => y i.succ) := by
      simp [PauliString.toMatrix_apply, Fin.prod_univ_succ]
    ext x y
    rw [Matrix.sum_apply]
    let B : Bool → Bool → Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      fun b c u v => A (Fin.cons b u) (Fin.cons c v)
    have h1 : ∀ u v, B (x 0) (y 0) u v =
        (2 : ℂ)⁻¹ * ∑ p : SinglePauli,
          (∑ b : Bool, ∑ c : Bool, p.toMatrix b c * B c b u v) * p.toMatrix (x 0) (y 0) := by
      intro u v
      let M : Matrix Bool Bool ℂ := fun b c => B b c u v
      have hM := SinglePauli.basis_expansion M
      have hMx := congrFun (congrFun hM (x 0)) (y 0)
      simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply, smul_eq_mul, Finset.mul_sum] at hMx
      simpa [M, Finset.mul_sum] using hMx
    have htail : ∀ p : SinglePauli,
        (∑ b : Bool, ∑ c : Bool, p.toMatrix b c • B c b) =
        ∑ Q : PauliString n, pauliCoeff (∑ b : Bool, ∑ c : Bool, p.toMatrix b c • B c b) Q •
          Q.toMatrix :=
      fun p => ih _
    have hmain := h1 (fun i => x i.succ) (fun i => y i.succ)
    have hBxy : B (x 0) (y 0) (fun i => x i.succ) (fun i => y i.succ) = A x y := by
      change A (Fin.cons (x 0) (Fin.tail x)) (Fin.cons (y 0) (Fin.tail y)) = A x y
      rw [Fin.cons_self_tail x, Fin.cons_self_tail y]
    rw [hBxy] at hmain
    rw [hmain]
    conv_rhs => rw [← eP.symm.sum_comp, Fintype.sum_prod_type]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hht := congrFun (congrFun (htail p) (fun i => x i.succ)) (fun i => y i.succ)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hht
    calc (2 : ℂ)⁻¹ *
          ((∑ b : Bool, ∑ c : Bool,
            p.toMatrix b c * B c b (fun i => x i.succ) (fun i => y i.succ)) *
            p.toMatrix (x 0) (y 0))
        = (2 : ℂ)⁻¹ * ((∑ Q : PauliString n,
            pauliCoeff (∑ b : Bool, ∑ c : Bool, p.toMatrix b c • B c b) Q *
              Q.toMatrix (fun i => x i.succ) (fun i => y i.succ)) * p.toMatrix (x 0) (y 0)) := by
          rw [← hht]
      _ = ∑ Q : PauliString n,
            pauliCoeff A (eP.symm (p, Q)) * (eP.symm (p, Q)).toMatrix x y := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun Q _ => ?_
          have hcoeff : pauliCoeff A (eP.symm (p, Q)) =
              (2 : ℂ)⁻¹ * pauliCoeff (∑ b : Bool, ∑ c : Bool, p.toMatrix b c • B c b) Q := by
            have hP0 : eP.symm (p, Q) 0 = p := rfl
            have hPs : (fun i : Fin n => eP.symm (p, Q) i.succ) = Q := rfl
            have htr : ((eP.symm (p, Q)).toMatrix * A).trace =
                (Q.toMatrix * ∑ b : Bool, ∑ c : Bool, p.toMatrix b c • B c b).trace := by
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
              rw [← e.symm.sum_comp, Fintype.sum_prod_type]
              have hstep (b : Bool) (u : Fin n → Bool) :
                  (∑ w : Fin (n + 1) → Bool,
                    (eP.symm (p, Q)).toMatrix (e.symm (b, u)) w * A w (e.symm (b, u))) =
                  ∑ c : Bool, p.toMatrix b c *
                    ∑ v : Fin n → Bool, Q.toMatrix u v * B c b v u := by
                rw [← e.symm.sum_comp, Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun c _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [hsplit (eP.symm (p, Q)), hP0, hPs]
                simp only [e, Equiv.symm_symm, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ,
                  B, mul_assoc]
              simp_rw [hstep]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => ?_
              simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
              conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun c _ => by ring
            rw [pauliCoeff_eq_trace, pauliCoeff_eq_trace, htr, pow_succ, mul_inv]
            ring
          rw [hcoeff, hsplit (eP.symm (p, Q))]
          have hP0 : eP.symm (p, Q) 0 = p := rfl
          have hPs : (fun i : Fin n => eP.symm (p, Q) i.succ) = Q := rfl
          rw [hP0, hPs]
          ring

/-- **Plancherel's identity**: `2⁻ⁿ ⟨A, B⟩ = ∑_P Â(P)* B̂(P)`. -/
theorem pauli_plancherel {n : ℕ} (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ((2 : ℂ) ^ n)⁻¹ * hsInner A B =
      ∑ P : PauliString n, star (pauliCoeff A P) * pauliCoeff B P := by
  have hA := pauli_expansion A
  have hB := pauli_expansion B
  calc ((2 : ℂ) ^ n)⁻¹ * hsInner A B
      = ((2 : ℂ) ^ n)⁻¹ *
          (∑ P : PauliString n, ∑ Q : PauliString n,
            star (pauliCoeff A P) * pauliCoeff B Q * (P.toMatrix * Q.toMatrix).trace) := by
        congr 1
        conv_lhs => rw [hA, hB]
        simp only [hsInner, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
          Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum,
          Matrix.trace_smul, smul_eq_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Q _ => ?_
        rw [Q.toMatrix_isHermitian.eq]
        ring
    _ = ∑ P : PauliString n, star (pauliCoeff A P) * pauliCoeff B P := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun P _ => ?_
        simp only [PauliString.trace_toMatrix_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
        have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
        field_simp [h2]

/-- **Parseval's identity** (`eq:qu_parseval_plancharel`):
`2⁻ⁿ ‖A‖_F² = ∑_P |Â(P)|²`. -/
theorem pauli_parseval {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ((2 : ℝ) ^ n)⁻¹ * frobeniusNormSq A = ∑ P : PauliString n, ‖pauliCoeff A P‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  rw [← hsInner_self_eq_frobeniusNormSq, pauli_plancherel]
  refine Finset.sum_congr rfl fun P _ => ?_
  let c : ℂ := pauliCoeff A P
  change star c * c = (‖c‖ : ℂ) ^ 2
  rw [Complex.star_def, Complex.conj_mul']

/-- **Definition 2 (`def:pauli-weight`)**: Pauli weight at level `k`. -/
noncomputable def pauliWeightEq {n : ℕ} (k : ℕ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : ℝ :=
  ∑ P : PauliString n with P.degree = k, ‖pauliCoeff A P‖ ^ 2

/-- Pauli weight at degree at most `k`. -/
noncomputable def pauliWeightLe {n : ℕ} (k : ℕ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : ℝ :=
  ∑ P : PauliString n with P.degree ≤ k, ‖pauliCoeff A P‖ ^ 2

/-- Pauli weight at degree strictly greater than `k`. -/
noncomputable def pauliWeightGt {n : ℕ} (k : ℕ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : ℝ :=
  ∑ P : PauliString n with k < P.degree, ‖pauliCoeff A P‖ ^ 2

theorem pauliWeightGt_eq_sum {n : ℕ} (k : ℕ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pauliWeightGt k A = ∑ P : PauliString n with k < P.degree, ‖pauliCoeff A P‖ ^ 2 := by
  rfl

@[simp] theorem pauliWeightGt_zero {n : ℕ} (k : ℕ) :
    pauliWeightGt k (0 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 0 := by
  simp [pauliWeightGt, pauliCoeff_eq_trace]

theorem pauliWeightGt_nonneg {n : ℕ} (k : ℕ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : 0 ≤ pauliWeightGt k A :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem pauliWeightGt_le_total {n : ℕ} (k : ℕ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pauliWeightGt k A ≤ ∑ P : PauliString n, ‖pauliCoeff A P‖ ^ 2 :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _

theorem pauliWeightGt_le_parseval {n : ℕ} (k : ℕ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pauliWeightGt k A ≤ ((2 : ℝ) ^ n)⁻¹ * frobeniusNormSq A := by
  rw [pauli_parseval]
  exact pauliWeightGt_le_total k A

theorem pauliWeightGt_antitone {n : ℕ} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pauliWeightGt k₂ A ≤ pauliWeightGt k₁ A := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun P hP => ?_) fun _ _ _ => sq_nonneg _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
  omega

theorem pauliWeightGt_smul {n : ℕ} (k : ℕ) (c : ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pauliWeightGt k (c • A) = ‖c‖ ^ 2 * pauliWeightGt k A := by
  simp only [pauliWeightGt, pauliCoeff_smul, norm_mul, mul_pow, ← Finset.mul_sum]

/-- Triangle inequality for high-degree Pauli weight:
`√(W^{>k}[A + B]) ≤ √(W^{>k}[A]) + √(W^{>k}[B])`. -/
theorem sqrt_pauliWeightGt_add_le {n : ℕ} (k : ℕ)
    (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Real.sqrt (pauliWeightGt k (A + B)) ≤
      Real.sqrt (pauliWeightGt k A) + Real.sqrt (pauliWeightGt k B) := by
  set s := Finset.univ.filter (fun P : PauliString n => k < P.degree)
  rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity),
    Real.sq_sqrt (pauliWeightGt_nonneg k _), add_sq,
    Real.sq_sqrt (pauliWeightGt_nonneg k A), Real.sq_sqrt (pauliWeightGt_nonneg k B)]
  have hcs : ∑ P ∈ s, ‖pauliCoeff A P‖ * ‖pauliCoeff B P‖ ≤
      Real.sqrt (pauliWeightGt k A) * Real.sqrt (pauliWeightGt k B) :=
    Real.sum_mul_le_sqrt_mul_sqrt s (fun P => ‖pauliCoeff A P‖) (fun P => ‖pauliCoeff B P‖)
  have hpt : pauliWeightGt k (A + B) ≤
      pauliWeightGt k A + 2 * (∑ P ∈ s, ‖pauliCoeff A P‖ * ‖pauliCoeff B P‖) +
        pauliWeightGt k B := by
    simp only [pauliWeightGt, pauliCoeff_add, Finset.mul_sum]
    change ∑ P ∈ s, ‖pauliCoeff A P + pauliCoeff B P‖ ^ 2 ≤
      (∑ P ∈ s, ‖pauliCoeff A P‖ ^ 2) +
        (∑ P ∈ s, 2 * (‖pauliCoeff A P‖ * ‖pauliCoeff B P‖)) +
        ∑ P ∈ s, ‖pauliCoeff B P‖ ^ 2
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun P _ => ?_
    have htri := norm_add_le (pauliCoeff A P) (pauliCoeff B P)
    nlinarith [norm_nonneg (pauliCoeff A P), norm_nonneg (pauliCoeff B P),
      norm_nonneg (pauliCoeff A P + pauliCoeff B P)]
  linarith

theorem pauliWeightGt_add_le {n : ℕ} (k : ℕ)
    (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pauliWeightGt k (A + B) ≤
      (Real.sqrt (pauliWeightGt k A) + Real.sqrt (pauliWeightGt k B)) ^ 2 := by
  have h := sqrt_pauliWeightGt_add_le k A B
  rw [← Real.sq_sqrt (pauliWeightGt_nonneg k (A + B))]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

/-- Reverse triangle inequality for high-degree Pauli weight:
`√(W^{>k}[A - B]) ≥ √(W^{>k}[A]) - √(W^{>k}[B])`. -/
theorem sqrt_pauliWeightGt_sub_ge {n : ℕ} (k : ℕ)
    (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Real.sqrt (pauliWeightGt k A) - Real.sqrt (pauliWeightGt k B) ≤
      Real.sqrt (pauliWeightGt k (A - B)) := by
  have h := sqrt_pauliWeightGt_add_le k (A - B) B
  rw [sub_add_cancel] at h
  linarith

/-! ### Computational-basis measurement channel -/

/-- The `n`-qubit computational-basis measurement channel `M_n(A)` zeroes all off-diagonal entries
and preserves the diagonal. -/
def measChannel (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ] Matrix (Fin n → Bool) (Fin n → Bool) ℂ where
  toFun A := Matrix.diagonal A.diag
  map_add' A B := by ext x y; simp [Matrix.diagonal_apply]; split_ifs <;> simp
  map_smul' c A := by ext x y; simp [Matrix.diagonal_apply]

@[simp] theorem measChannel_apply {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x y : Fin n → Bool) :
    measChannel n A x y = if x = y then A x x else 0 := by
  simp [measChannel, Matrix.diagonal_apply]

/-- Pauli coefficients under the measurement channel: `M_n` preserves `{I, Z}^{⊗ n}` and kills
every Pauli containing `X` or `Y`. -/
theorem pauliCoeff_measChannel {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (P : PauliString n) :
    pauliCoeff (measChannel n A) P =
      if ∀ i, P i = .I ∨ P i = .Z then pauliCoeff A P else 0 := by
  rw [pauliCoeff_eq_trace, pauliCoeff_eq_trace]
  split_ifs with hP
  · congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, measChannel_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hdiag : ∀ y, P.toMatrix x y * (if y = x then A y y else 0) =
        P.toMatrix x y * A y x := by
      intro y
      by_cases hy : y = x
      · subst hy; simp
      · rw [ite_eq_right hy, mul_zero]
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
        have hPi : P.toMatrix x y = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          rcases hP i with h | h <;>
            simp [h, SinglePauli.toMatrix, Ne.symm hi]
        rw [hPi, zero_mul]
    simp_rw [hdiag]
  · simp only [mul_eq_zero, inv_eq_zero, pow_eq_zero_iff', OfNat.ofNat_ne_zero, ne_eq,
      false_and, false_or]
    push Not at hP
    obtain ⟨i, hiI, hiZ⟩ := hP
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, measChannel_apply]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases hy : y = x
    · subst hy
      have hPi : P.toMatrix y y = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        cases h : P i with
        | I => exact absurd h hiI
        | Z => exact absurd h hiZ
        | X => simp [SinglePauli.toMatrix]
        | Y => simp [SinglePauli.toMatrix, pauliY]
      rw [ite_eq_left rfl, hPi, zero_mul]
    · simp [hy]

theorem pauliWeightGt_measChannel_le {n : ℕ} (k : ℕ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pauliWeightGt k (measChannel n A) ≤ pauliWeightGt k A := by
  refine Finset.sum_le_sum fun P _ => ?_
  rw [pauliCoeff_measChannel]
  split_ifs <;> simp

end Papers.arxiv_2311_09631
