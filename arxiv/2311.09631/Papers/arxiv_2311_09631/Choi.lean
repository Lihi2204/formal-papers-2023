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

public import Papers.arxiv_2311_09631.Pauli
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Channels, Choi Representations, Auxiliary Postselection, and Linear Combinations

This module formalizes Sections 2.2--2.4, Section 3.2, and Appendix A of
*On the Pauli Spectrum of QAC0* (`arXiv:2311.09631`):
- Register splitting equivalences `finAddEquiv`, tensor products `qubitKron`, and input/output
  partial traces `partialTraceIn` / `partialTraceOut`.
- `QuantumChannel n l`: completely positive trace-preserving (CPTP) maps, with Choi's theorem
  equivalence between complete positivity and positive semidefiniteness of the Choi matrix.
- Choi representation `choiRep` and Choi state `choiState` (Definition 3, `def:choi-rep`).
- `choiRep_to_output` (Fact 4, `fact:choirep-to-output`).
- `choiRep_weight_bounds` (Fact 5, `fact:weight-bounds`), proved directly from PSD + TP.
- Single-output unitary channels `unitaryChannel` and `unitaryChoiRep`
  (Definition 6, `def:U-channel-with-ancilla`, `def:U-aux-choirep`), and `unitaryChoiRep_altdef`
  (Fact 7, `fact:choirep-altdef`).
- Auxiliary state postselection (Section 3.2): clean (`prop:conc_change_choi_anc`), dirty
  (Eq. `eq:dirty-change`), and arbitrary auxiliary states (`prop:choi_anc_collapse_general`,
  `prop:conc_change_choi_anc_general`).
- Linear combinations of channels (Appendix A, `appendix:lin-comb-channels`), including both
  nonnegative and general signed-weight bounds plus a signed-weight counterexample.

## Main definitions

* `Papers.arxiv_2311_09631.QuantumChannel`: CPTP linear map between qubit matrix algebras.
* `Papers.arxiv_2311_09631.choiRep`, `Papers.arxiv_2311_09631.choiState`:
  Choi representation and Choi state of a quantum channel.
* `Papers.arxiv_2311_09631.unitaryChannel`, `Papers.arxiv_2311_09631.unitaryChoiRep`:
  single-output channel from an `(n + a)`-qubit unitary and `a`-qubit auxiliary state.
* `Papers.arxiv_2311_09631.auxChannel`: channel restricted by fixing `a` auxiliary input qubits.

## Main results

* `Papers.arxiv_2311_09631.choiRep_to_output`: Fact 4 (`fact:choirep-to-output`).
* `Papers.arxiv_2311_09631.choiRep_weight_bounds`: Fact 5 (`fact:weight-bounds`).
* `Papers.arxiv_2311_09631.unitaryChoiRep_altdef`: Fact 7 (`fact:choirep-altdef`).
* `Papers.arxiv_2311_09631.pauliWeightGt_clean_aux_le`,
  `Papers.arxiv_2311_09631.pauliWeightGt_dirty_aux_le`,
  `Papers.arxiv_2311_09631.choiRep_aux_collapse`,
  `Papers.arxiv_2311_09631.pauliWeightGt_aux_le`:
  Section 3.2 auxiliary-state postselection bounds.
* `Papers.arxiv_2311_09631.pauliWeightGt_linearComb_le`: Appendix A lemma.
-/

public section

namespace Papers.arxiv_2311_09631

open Matrix Finset
open scoped BigOperators Kronecker ComplexOrder

/-! ### Register splitting, Kronecker product, and input/output partial traces -/

/-- Canonical equivalence `(Fin (n + l) → Bool) ≃ (Fin n → Bool) × (Fin l → Bool)` splitting an
`(n + l)`-qubit bit string into its first `n` and last `l` qubits. -/
noncomputable def finAddEquiv (n l : ℕ) :
    (Fin (n + l) → Bool) ≃ (Fin n → Bool) × (Fin l → Bool) :=
  (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool)).symm.trans
    (Equiv.sumArrowEquivProdArrow (Fin n) (Fin l) Bool)

@[simp] theorem finAddEquiv_apply_fst {n l : ℕ} (z : Fin (n + l) → Bool) (i : Fin n) :
    (finAddEquiv n l z).1 i = z (Fin.castAdd l i) := by
  simp [finAddEquiv]

@[simp] theorem finAddEquiv_apply_snd {n l : ℕ} (z : Fin (n + l) → Bool) (j : Fin l) :
    (finAddEquiv n l z).2 j = z (Fin.natAdd n j) := by
  simp [finAddEquiv]

@[simp] theorem finAddEquiv_symm_castAdd {n l : ℕ} (x : Fin n → Bool) (y : Fin l → Bool)
    (i : Fin n) : (finAddEquiv n l).symm (x, y) (Fin.castAdd l i) = x i := by
  have h := congrFun (congrArg Prod.fst ((finAddEquiv n l).apply_symm_apply (x, y))) i
  rw [finAddEquiv_apply_fst] at h
  exact h

@[simp] theorem finAddEquiv_symm_natAdd {n l : ℕ} (x : Fin n → Bool) (y : Fin l → Bool)
    (j : Fin l) : (finAddEquiv n l).symm (x, y) (Fin.natAdd n j) = y j := by
  have h := congrFun (congrArg Prod.snd ((finAddEquiv n l).apply_symm_apply (x, y))) j
  rw [finAddEquiv_apply_snd] at h
  exact h

/-- Concatenation of an `n`-qubit Pauli string and an `l`-qubit Pauli string. -/
def pauliConcat {n l : ℕ} (P : PauliString n) (Q : PauliString l) : PauliString (n + l) :=
  Fin.append P Q

/-- Equivalence `PauliString (n + l) ≃ PauliString n × PauliString l`. -/
noncomputable def pauliAddEquiv (n l : ℕ) :
    PauliString (n + l) ≃ PauliString n × PauliString l :=
  (Equiv.arrowCongr finSumFinEquiv (Equiv.refl SinglePauli)).symm.trans
    (Equiv.sumArrowEquivProdArrow (Fin n) (Fin l) SinglePauli)

@[simp] theorem pauliAddEquiv_symm_apply {n l : ℕ} (P : PauliString n) (Q : PauliString l) :
    (pauliAddEquiv n l).symm (P, Q) = pauliConcat P Q := by
  ext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
    simp [pauliAddEquiv, pauliConcat, Fin.append_left, Fin.append_right]

theorem pauliConcat_degree {n l : ℕ} (P : PauliString n) (Q : PauliString l) :
    (pauliConcat P Q).degree = P.degree + Q.degree := by
  rw [PauliString.degree_eq_card_supp, PauliString.degree_eq_card_supp,
    PauliString.degree_eq_card_supp]
  have hdisj : Disjoint (P.supp.map (Fin.castAddEmb l)) (Q.supp.map (Fin.natAddEmb n)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply] at hk1 hk2
    obtain ⟨a, _, ha⟩ := hk1
    obtain ⟨b, _, hb⟩ := hk2
    have hval := congrArg Fin.val (ha.trans hb.symm)
    simp at hval
    omega
  have hcardP : P.supp.card = (P.supp.map (Fin.castAddEmb l)).card := (Finset.card_map _).symm
  have hcardQ : Q.supp.card = (Q.supp.map (Fin.natAddEmb n)).card := (Finset.card_map _).symm
  rw [hcardP, hcardQ, ← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext k
  refine Fin.addCases (fun a => ?_) (fun b => ?_) k
  · simp only [PauliString.mem_supp_iff, pauliConcat, Fin.append_left, Finset.mem_union,
      Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.castAdd_inj, exists_eq_right]
    exact ⟨Or.inl, fun h => h.elim id fun ⟨x, _, hxa⟩ => by
      have hval := congrArg Fin.val hxa; simp at hval; omega⟩
  · simp only [PauliString.mem_supp_iff, pauliConcat, Fin.append_right, Finset.mem_union,
      Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.natAdd_inj, exists_eq_right]
    exact ⟨Or.inr, fun h => h.elim (fun ⟨x, _, hxb⟩ => by
      have hval := congrArg Fin.val hxb; simp at hval; omega) id⟩

/-- Tensor product `A ⊗ B` of an `n`-qubit matrix and an `l`-qubit matrix as an `(n + l)`-qubit
matrix. -/
noncomputable def qubitKron {n l : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B : Matrix (Fin l → Bool) (Fin l → Bool) ℂ) :
    Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ :=
  (A ⊗ₖ B).submatrix (finAddEquiv n l) (finAddEquiv n l)

@[simp] theorem qubitKron_apply {n l : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B : Matrix (Fin l → Bool) (Fin l → Bool) ℂ)
    (z w : Fin (n + l) → Bool) :
    qubitKron A B z w =
      A (finAddEquiv n l z).1 (finAddEquiv n l w).1 *
        B (finAddEquiv n l z).2 (finAddEquiv n l w).2 := by rfl

theorem qubitKron_mul {n l : ℕ}
    (A₁ A₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B₁ B₂ : Matrix (Fin l → Bool) (Fin l → Bool) ℂ) :
    qubitKron A₁ B₁ * qubitKron A₂ B₂ = qubitKron (A₁ * A₂) (B₁ * B₂) := by
  simp only [qubitKron, submatrix_mul_equiv, ← mul_kronecker_mul]

theorem qubitKron_one {n l : ℕ} :
    qubitKron (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
      (1 : Matrix (Fin l → Bool) (Fin l → Bool) ℂ) = 1 := by
  simp [qubitKron, submatrix_one_equiv]

theorem qubitKron_conjTranspose {n l : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B : Matrix (Fin l → Bool) (Fin l → Bool) ℂ) :
    (qubitKron A B)ᴴ = qubitKron Aᴴ Bᴴ := by
  ext z w
  simp [qubitKron_apply, Matrix.conjTranspose_apply]

theorem qubitKron_transpose {n l : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B : Matrix (Fin l → Bool) (Fin l → Bool) ℂ) :
    (qubitKron A B)ᵀ = qubitKron Aᵀ Bᵀ := by
  ext z w
  simp [qubitKron_apply]

theorem qubitKron_add_left {n l : ℕ}
    (A₁ A₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B : Matrix (Fin l → Bool) (Fin l → Bool) ℂ) :
    qubitKron (A₁ + A₂) B = qubitKron A₁ B + qubitKron A₂ B := by
  ext z w
  simp [qubitKron_apply, add_mul]

theorem qubitKron_smul_left {n l : ℕ} (c : ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B : Matrix (Fin l → Bool) (Fin l → Bool) ℂ) :
    qubitKron (c • A) B = c • qubitKron A B := by
  ext z w
  simp [qubitKron_apply, mul_assoc]

theorem qubitKron_smul_right {n l : ℕ} (c : ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B : Matrix (Fin l → Bool) (Fin l → Bool) ℂ) :
    qubitKron A (c • B) = c • qubitKron A B := by
  ext z w
  simp [qubitKron_apply]
  ring

theorem qubitKron_sum_right {n l : ℕ} {ι : Type*} (s : Finset ι)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B : ι → Matrix (Fin l → Bool) (Fin l → Bool) ℂ) :
    qubitKron A (∑ i ∈ s, B i) = ∑ i ∈ s, qubitKron A (B i) := by
  ext z w
  simp [qubitKron_apply, Finset.mul_sum]

private theorem trace_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℂ) (e : κ ≃ ι) :
    (A.submatrix e e).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun x => A x x)

theorem trace_qubitKron {n l : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B : Matrix (Fin l → Bool) (Fin l → Bool) ℂ) :
    (qubitKron A B).trace = A.trace * B.trace := by
  rw [qubitKron, trace_submatrix_equiv, Matrix.trace_kronecker]

theorem frobeniusNormSq_qubitKron {n l : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B : Matrix (Fin l → Bool) (Fin l → Bool) ℂ) :
    frobeniusNormSq (qubitKron A B) = frobeniusNormSq A * frobeniusNormSq B := by
  rw [qubitKron, frobeniusNormSq_submatrix_equiv, frobeniusNormSq_kronecker]

theorem qubitKron_pauliString {n l : ℕ} (P : PauliString n) (Q : PauliString l) :
    qubitKron P.toMatrix Q.toMatrix = (pauliConcat P Q).toMatrix := by
  ext z w
  simp only [qubitKron_apply, PauliString.toMatrix_apply, pauliConcat]
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => by simp [Fin.append_left]
  · refine Finset.prod_congr rfl fun j _ => by simp [Fin.append_right]

theorem pauliCoeff_qubitKron {n l : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B : Matrix (Fin l → Bool) (Fin l → Bool) ℂ)
    (P : PauliString n) (Q : PauliString l) :
    pauliCoeff (qubitKron A B) (pauliConcat P Q) = pauliCoeff A P * pauliCoeff B Q := by
  rw [pauliCoeff_eq_trace, pauliCoeff_eq_trace, pauliCoeff_eq_trace,
    ← qubitKron_pauliString, qubitKron_mul, trace_qubitKron, pow_add, mul_inv]
  ring

theorem qubitKron_mem_unitaryGroup {n l : ℕ}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {B : Matrix (Fin l → Bool) (Fin l → Bool) ℂ}
    (hA : A ∈ unitaryGroup (Fin n → Bool) ℂ) (hB : B ∈ unitaryGroup (Fin l → Bool) ℂ) :
    qubitKron A B ∈ unitaryGroup (Fin (n + l) → Bool) ℂ :=
  submatrix_equiv_mem_unitary.mpr (kronecker_mem_unitary hA hB)

/-- Partial trace over the first `n` qubits of an `(n + l)`-qubit operator, returning an
`l`-qubit operator. -/
noncomputable def partialTraceIn (n l : ℕ)
    (M : Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ) :
    Matrix (Fin l → Bool) (Fin l → Bool) ℂ :=
  Cslib.Quantum.partialTraceLeft (M.submatrix (finAddEquiv n l).symm (finAddEquiv n l).symm)

/-- Partial trace over the last `l` qubits of an `(n + l)`-qubit operator, returning an
`n`-qubit operator. -/
noncomputable def partialTraceOut (n l : ℕ)
    (M : Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Cslib.Quantum.partialTraceRight (M.submatrix (finAddEquiv n l).symm (finAddEquiv n l).symm)

theorem partialTraceIn_apply {n l : ℕ}
    (M : Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ) (y y' : Fin l → Bool) :
    partialTraceIn n l M y y' =
      ∑ x : Fin n → Bool, M ((finAddEquiv n l).symm (x, y)) ((finAddEquiv n l).symm (x, y')) := by
  simp [partialTraceIn, Cslib.Quantum.partialTraceLeft_apply]

theorem partialTraceOut_apply {n l : ℕ}
    (M : Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ) (x x' : Fin n → Bool) :
    partialTraceOut n l M x x' =
      ∑ y : Fin l → Bool, M ((finAddEquiv n l).symm (x, y)) ((finAddEquiv n l).symm (x', y)) := by
  simp [partialTraceOut, Cslib.Quantum.partialTraceRight_apply]

theorem partialTraceIn_qubitKron {n l : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B : Matrix (Fin l → Bool) (Fin l → Bool) ℂ) :
    partialTraceIn n l (qubitKron A B) = A.trace • B := by
  have h : (qubitKron A B).submatrix (finAddEquiv n l).symm (finAddEquiv n l).symm = A ⊗ₖ B := by
    ext p q; simp [qubitKron]
  rw [partialTraceIn, h, Cslib.Quantum.partialTraceLeft_kronecker]

theorem partialTraceOut_qubitKron {n l : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B : Matrix (Fin l → Bool) (Fin l → Bool) ℂ) :
    partialTraceOut n l (qubitKron A B) = B.trace • A := by
  have h : (qubitKron A B).submatrix (finAddEquiv n l).symm (finAddEquiv n l).symm = A ⊗ₖ B := by
    ext p q; simp [qubitKron]
  rw [partialTraceOut, h, Cslib.Quantum.partialTraceRight_kronecker]

theorem trace_partialTraceIn {n l : ℕ}
    (M : Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ) :
    (partialTraceIn n l M).trace = M.trace := by
  rw [partialTraceIn, Cslib.Quantum.trace_partialTraceLeft, trace_submatrix_equiv]

theorem trace_partialTraceOut {n l : ℕ}
    (M : Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ) :
    (partialTraceOut n l M).trace = M.trace := by
  rw [partialTraceOut, Cslib.Quantum.trace_partialTraceRight, trace_submatrix_equiv]

theorem partialTraceIn_add {n l : ℕ}
    (A B : Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ) :
    partialTraceIn n l (A + B) = partialTraceIn n l A + partialTraceIn n l B := by
  ext y y'; simp [partialTraceIn_apply, Finset.sum_add_distrib]

theorem partialTraceOut_add {n l : ℕ}
    (A B : Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ) :
    partialTraceOut n l (A + B) = partialTraceOut n l A + partialTraceOut n l B := by
  ext x x'; simp [partialTraceOut_apply, Finset.sum_add_distrib]

theorem partialTraceIn_smul {n l : ℕ} (c : ℂ)
    (A : Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ) :
    partialTraceIn n l (c • A) = c • partialTraceIn n l A := by
  ext y y'; simp [partialTraceIn_apply, Finset.mul_sum]

theorem partialTraceOut_smul {n l : ℕ} (c : ℂ)
    (A : Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ) :
    partialTraceOut n l (c • A) = c • partialTraceOut n l A := by
  ext x x'; simp [partialTraceOut_apply, Finset.mul_sum]

theorem partialTraceIn_sum {n l : ℕ} {α : Type*} (s : Finset α)
    (f : α → Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ) :
    partialTraceIn n l (∑ a ∈ s, f a) = ∑ a ∈ s, partialTraceIn n l (f a) := by
  ext y y'; simp only [partialTraceIn_apply, Matrix.sum_apply]; exact Finset.sum_comm

theorem partialTraceOut_sum {n l : ℕ} {α : Type*} (s : Finset α)
    (f : α → Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ) :
    partialTraceOut n l (∑ a ∈ s, f a) = ∑ a ∈ s, partialTraceOut n l (f a) := by
  ext x x'; simp only [partialTraceOut_apply, Matrix.sum_apply]; exact Finset.sum_comm

theorem posSemidef_partialTraceIn {n l : ℕ}
    {M : Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ} (hM : M.PosSemidef) :
    (partialTraceIn n l M).PosSemidef :=
  Cslib.Quantum.posSemidef_partialTraceLeft (hM.submatrix _)

theorem posSemidef_partialTraceOut {n l : ℕ}
    {M : Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ} (hM : M.PosSemidef) :
    (partialTraceOut n l M).PosSemidef :=
  Cslib.Quantum.posSemidef_partialTraceRight (hM.submatrix _)

/-- Every PSD complex matrix factors as `Xᴴ * X`. -/
private theorem posSemidef_exists_conjTranspose_mul_self {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : ∃ X : Matrix ι ι ℂ, A = Xᴴ * X := by
  classical
  open scoped MatrixOrder in
  obtain ⟨X, hX, -, hXX⟩ :=
    CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts hA.isHermitian
      (QuasispectrumRestricts.nnreal_of_nonneg hA.nonneg)
  exact ⟨X, hXX.symm.trans (by rw [← star_eq_conjTranspose, hX.star_eq])⟩

/-- The trace of a single-entry matrix `Matrix.single i j c` is `c` if `i = j` and `0` otherwise. -/
theorem trace_single_eq {α : Type*} [Fintype α] [DecidableEq α] (i j : α) (c : ℂ) :
    (Matrix.single i j c).trace = if i = j then c else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
  simp [eq_comm]

/-- The trace of a product of two PSD matrices is a nonnegative real number. -/
theorem trace_mul_nonneg_of_posSemidef {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (0 : ℂ) ≤ (A * B).trace := by
  obtain ⟨X, rfl⟩ := posSemidef_exists_conjTranspose_mul_self hA
  obtain ⟨Y, rfl⟩ := posSemidef_exists_conjTranspose_mul_self hB
  have hcyc : (Xᴴ * X * (Yᴴ * Y)).trace = ((X * Yᴴ)ᴴ * (X * Yᴴ)).trace := by
    calc (Xᴴ * X * (Yᴴ * Y)).trace
        = ((Xᴴ * (X * Yᴴ)) * Y).trace := by simp only [Matrix.mul_assoc]
      _ = (Y * (Xᴴ * (X * Yᴴ))).trace := Matrix.trace_mul_comm _ _
      _ = ((X * Yᴴ)ᴴ * (X * Yᴴ)).trace := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hcyc, ← hsInner_eq_trace, hsInner_self_eq_frobeniusNormSq]
  exact_mod_cast frobeniusNormSq_nonneg (X * Yᴴ)

/-! ### Quantum channels and Choi representation (Section 2.2) -/

/-- The **Choi representation** `(I_n ⊗ E)(|EPR_n⟩⟨EPR_n|)` of any linear map
`E : M_{2^n} →ₗ[ℂ] M_{2^l}`, as an `(n + l)`-qubit matrix. -/
noncomputable def choiRepOf {n l : ℕ}
    (E : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin l → Bool) (Fin l → Bool) ℂ) :
    Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ :=
  Matrix.submatrix
    (Matrix.of fun p q : (Fin n → Bool) × (Fin l → Bool) =>
      E (Matrix.single p.1 q.1 1) p.2 q.2)
    (finAddEquiv n l) (finAddEquiv n l)

theorem choiRepOf_apply {n l : ℕ}
    (E : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin l → Bool) (Fin l → Bool) ℂ)
    (z w : Fin (n + l) → Bool) :
    choiRepOf E z w =
      E (Matrix.single (finAddEquiv n l z).1 (finAddEquiv n l w).1 1)
        (finAddEquiv n l z).2 (finAddEquiv n l w).2 := by rfl

/-- The linear map `(I_κ ⊗ E)` applied to a bipartite matrix on `κ × (Fin n → Bool)`. -/
def tensorIdApply {n l : ℕ} (κ : Type*)
    (E : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin l → Bool) (Fin l → Bool) ℂ)
    (ρ : Matrix (κ × (Fin n → Bool)) (κ × (Fin n → Bool)) ℂ) :
    Matrix (κ × (Fin l → Bool)) (κ × (Fin l → Bool)) ℂ :=
  fun p q => E (fun x y => ρ (p.1, x) (q.1, y)) p.2 q.2

@[simp] theorem tensorIdApply_apply {n l : ℕ} (κ : Type*)
    (E : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin l → Bool) (Fin l → Bool) ℂ)
    (ρ : Matrix (κ × (Fin n → Bool)) (κ × (Fin n → Bool)) ℂ)
    (p q : κ × (Fin l → Bool)) :
    tensorIdApply κ E ρ p q = E (fun x y => ρ (p.1, x) (q.1, y)) p.2 q.2 := by
  rfl

/-- A linear map `E : M_{2^n} → M_{2^l}` is **completely positive** if `I_κ ⊗ E` preserves
positive semidefiniteness for every finite ancilla type `κ`. -/
@[expose] def IsCompletelyPositive {n l : ℕ}
    (E : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin l → Bool) (Fin l → Bool) ℂ) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
    (ρ : Matrix (κ × (Fin n → Bool)) (κ × (Fin n → Bool)) ℂ),
    ρ.PosSemidef → (tensorIdApply κ E ρ).PosSemidef

/-- A **quantum channel** from `n` qubits to `l` qubits: a completely positive, trace-preserving
(CPTP) linear map `M_{2^n} →ₗ[ℂ] M_{2^l}`. -/
structure QuantumChannel (n l : ℕ) where
  /-- The underlying complex-linear map on matrices. -/
  toLinearMap : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
    Matrix (Fin l → Bool) (Fin l → Bool) ℂ
  /-- Complete positivity via positive semidefiniteness of the Choi matrix (Choi's theorem). -/
  choi_posSemidef : (choiRepOf toLinearMap).PosSemidef
  /-- Trace preservation: `Tr(E(ρ)) = Tr(ρ)` for all `ρ`. -/
  trace_preserving : ∀ ρ, (toLinearMap ρ).trace = ρ.trace

instance {n l : ℕ} :
    CoeFun (QuantumChannel n l)
      (fun _ => Matrix (Fin n → Bool) (Fin n → Bool) ℂ →
        Matrix (Fin l → Bool) (Fin l → Bool) ℂ) where
  coe E := E.toLinearMap

/-- **Definition 3 (`def:choi-rep`)**: the Choi representation `Φ_E ∈ M_{2^{n+l}}` of channel
`E`. -/
noncomputable def choiRep {n l : ℕ} (E : QuantumChannel n l) :
    Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ :=
  choiRepOf E.toLinearMap

theorem choiRep_apply {n l : ℕ} (E : QuantumChannel n l) (z w : Fin (n + l) → Bool) :
    choiRep E z w =
      E (Matrix.single (finAddEquiv n l z).1 (finAddEquiv n l w).1 1)
        (finAddEquiv n l z).2 (finAddEquiv n l w).2 := by
  rfl

/-- **Definition 3 (`def:choi-rep`)**: the normalized Choi state `ρ_E = Φ_E / 2^n`. -/
noncomputable def choiState {n l : ℕ} (E : QuantumChannel n l) :
    Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ :=
  ((2 : ℂ) ^ n)⁻¹ • choiRep E

theorem choiState_eq {n l : ℕ} (E : QuantumChannel n l) :
    choiState E = ((2 : ℂ) ^ n)⁻¹ • choiRep E := by
  rfl

/-- The unnormalized `n`-qubit EPR / Bell state `|EPR_n⟩⟨EPR_n|`. -/
def eprMatrix (n : ℕ) :
    Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
  Matrix.vecMulVec (fun p => if p.1 = p.2 then 1 else 0) (fun p => if p.1 = p.2 then 1 else 0)

theorem posSemidef_eprMatrix (n : ℕ) : (eprMatrix n).PosSemidef := by
  let v : (Fin n → Bool) × (Fin n → Bool) → ℂ := fun p => if p.1 = p.2 then 1 else 0
  have h : star v = v := by
    funext p; simp only [Pi.star_apply, v]; split_ifs <;> simp
  have hpsd := Matrix.posSemidef_vecMulVec_self_star v
  rw [h] at hpsd
  exact hpsd

/-- **Choi's theorem (forward)**: every completely positive map has a PSD Choi matrix. -/
theorem choiRepOf_posSemidef_of_isCompletelyPositive {n l : ℕ}
    {E : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin l → Bool) (Fin l → Bool) ℂ}
    (hCP : IsCompletelyPositive E) : (choiRepOf E).PosSemidef := by
  have h := hCP (Fin n → Bool) (eprMatrix n) (posSemidef_eprMatrix n)
  have heq : choiRepOf E = (tensorIdApply (Fin n → Bool) E (eprMatrix n)).submatrix
      (finAddEquiv n l) (finAddEquiv n l) := by
    ext z w
    simp only [choiRepOf_apply, Matrix.submatrix_apply, tensorIdApply]
    have hmat : Matrix.single (finAddEquiv n l z).1 (finAddEquiv n l w).1 (1 : ℂ) =
        fun x y => eprMatrix n ((finAddEquiv n l z).1, x) ((finAddEquiv n l w).1, y) := by
      ext x y
      simp only [eprMatrix, Matrix.vecMulVec_apply, Matrix.single_apply]
      by_cases h1 : (finAddEquiv n l z).1 = x <;>
        by_cases h2 : (finAddEquiv n l w).1 = y <;>
        simp [h1, h2]
    rw [hmat]
  rw [heq]
  exact h.submatrix _

/-- **Choi's theorem (converse)**: a linear map with PSD Choi matrix is completely positive. -/
theorem isCompletelyPositive_of_choiRepOf_posSemidef {n l : ℕ}
    {E : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin l → Bool) (Fin l → Bool) ℂ}
    (hPhi : (choiRepOf E).PosSemidef) : IsCompletelyPositive E := by
  intro κ _ _ ρ hρ
  let Φ' : Matrix ((Fin n → Bool) × (Fin l → Bool)) ((Fin n → Bool) × (Fin l → Bool)) ℂ :=
    fun p q => E (Matrix.single p.1 q.1 1) p.2 q.2
  have h1 : (choiRepOf E).submatrix (finAddEquiv n l).symm (finAddEquiv n l).symm = Φ' := by
    ext p q; simp [Φ', choiRepOf_apply]
  have hPhi' : Φ'.PosSemidef := h1 ▸ hPhi.submatrix _
  obtain ⟨A, hA⟩ := posSemidef_exists_conjTranspose_mul_self hρ
  obtain ⟨B, hB⟩ := posSemidef_exists_conjTranspose_mul_self hPhi'
  have hentry : ∀ p q : κ × (Fin l → Bool),
      tensorIdApply κ E ρ p q =
        ∑ r : κ × (Fin n → Bool), ∑ s : (Fin n → Bool) × (Fin l → Bool),
          star (∑ x : Fin n → Bool, A r (p.1, x) * B s (x, p.2)) *
            (∑ x' : Fin n → Bool, A r (q.1, x') * B s (x', q.2)) := by
    intro p q
    have hdecom : (fun x y => ρ (p.1, x) (q.1, y)) =
        ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ρ (p.1, x) (q.1, y) • Matrix.single x y 1 := by
      ext x y
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single x (fun c _ hc => Finset.sum_eq_zero fun d _ => by simp [hc])
        (by simp)]
      rw [Finset.sum_eq_single y (fun d _ hd => by simp [hd]) (by simp)]
      simp
    simp only [tensorIdApply]
    rw [hdecom, map_sum]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hB' (x y : Fin n → Bool) :
        E (Matrix.single x y 1) p.2 q.2 =
          ∑ s : (Fin n → Bool) × (Fin l → Bool), star (B s (x, p.2)) * B s (y, q.2) := by
      have := congrFun (congrFun hB (x, p.2)) (y, q.2)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
    have hA' (x y : Fin n → Bool) :
        ρ (p.1, x) (q.1, y) =
          ∑ r : κ × (Fin n → Bool), star (A r (p.1, x)) * A r (q.1, y) := by
      have := congrFun (congrFun hA (p.1, x)) (q.1, y)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
    simp_rw [hA', hB', Finset.sum_mul, Finset.mul_sum]
    have hswap4 : ∀ f : (Fin n → Bool) → (Fin n → Bool) → (κ × (Fin n → Bool)) →
        ((Fin n → Bool) × (Fin l → Bool)) → ℂ,
        (∑ x, ∑ y, ∑ r, ∑ s, f x y r s) = ∑ r, ∑ s, ∑ x, ∑ y, f x y r s := by
      intro f
      calc (∑ x, ∑ y, ∑ r, ∑ s, f x y r s)
          = ∑ x, ∑ r, ∑ y, ∑ s, f x y r s := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r, ∑ x, ∑ y, ∑ s, f x y r s := Finset.sum_comm
        _ = ∑ r, ∑ x, ∑ s, ∑ y, f x y r s :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r, ∑ s, ∑ x, ∑ y, f x y r s := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    calc ∑ x, ∑ y, ∑ r, ∑ s, star (A r (p.1, x)) * A r (q.1, y) *
            (star (B s (x, p.2)) * B s (y, q.2))
        = ∑ r, ∑ s, ∑ x, ∑ y, (star (A r (p.1, x)) * star (B s (x, p.2))) *
            (A r (q.1, y) * B s (y, q.2)) := by
          rw [hswap4]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      _ = _ := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
          simp only [star_sum, star_mul', Finset.sum_mul]
          rw [Finset.sum_comm]
  have hM : tensorIdApply κ E ρ =
      ∑ r : κ × (Fin n → Bool), ∑ s : (Fin n → Bool) × (Fin l → Bool),
        Matrix.vecMulVec (star fun p : κ × (Fin l → Bool) =>
            ∑ x : Fin n → Bool, A r (p.1, x) * B s (x, p.2))
          (fun q : κ × (Fin l → Bool) =>
            ∑ x' : Fin n → Bool, A r (q.1, x') * B s (x', q.2)) := by
    ext p q
    rw [hentry p q]
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  have hM' : tensorIdApply κ E ρ =
      ∑ r : κ × (Fin n → Bool), ∑ s : (Fin n → Bool) × (Fin l → Bool),
        Matrix.vecMulVec (fun p : κ × (Fin l → Bool) =>
            star (∑ x : Fin n → Bool, A r (p.1, x) * B s (x, p.2)))
          (star fun p : κ × (Fin l → Bool) =>
            star (∑ x : Fin n → Bool, A r (p.1, x) * B s (x, p.2))) := by
    rw [hM]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    ext p q
    simp [Matrix.vecMulVec_apply]
  rw [hM']
  exact Matrix.posSemidef_sum _ fun r _ =>
    Matrix.posSemidef_sum _ fun s _ => Matrix.posSemidef_vecMulVec_self_star _

/-- Helper to construct a `QuantumChannel` from `IsCompletelyPositive` and trace preservation. -/
def QuantumChannel.ofCPTP {n l : ℕ}
    (E : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin l → Bool) (Fin l → Bool) ℂ)
    (hCP : IsCompletelyPositive E)
    (hTP : ∀ ρ, (E ρ).trace = ρ.trace) : QuantumChannel n l :=
  ⟨E, choiRepOf_posSemidef_of_isCompletelyPositive hCP, hTP⟩

@[simp] theorem QuantumChannel.ofCPTP_toLinearMap {n l : ℕ}
    (E : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin l → Bool) (Fin l → Bool) ℂ)
    (hCP : IsCompletelyPositive E) (hTP : ∀ ρ, (E ρ).trace = ρ.trace) :
    (QuantumChannel.ofCPTP E hCP hTP).toLinearMap = E := by
  rfl

theorem QuantumChannel.ofCPTP_apply {n l : ℕ}
    (E : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin l → Bool) (Fin l → Bool) ℂ)
    (hCP : IsCompletelyPositive E) (hTP : ∀ ρ, (E ρ).trace = ρ.trace)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    QuantumChannel.ofCPTP E hCP hTP ρ = E ρ := by
  rfl

/-- Every `QuantumChannel` is completely positive. -/
theorem QuantumChannel.isCompletelyPositive {n l : ℕ} (E : QuantumChannel n l) :
    IsCompletelyPositive E.toLinearMap :=
  isCompletelyPositive_of_choiRepOf_posSemidef E.choi_posSemidef

/-- The partial trace of a Choi matrix over the output register is the identity `I_n`. -/
theorem partialTraceOut_choiRep {n l : ℕ} (E : QuantumChannel n l) :
    partialTraceOut n l (choiRep E) = 1 := by
  ext x x'
  simp only [partialTraceOut_apply, choiRep, choiRepOf_apply, Equiv.apply_symm_apply]
  have htr : ∑ y : Fin l → Bool, E (Matrix.single x x' 1) y y = (E (Matrix.single x x' 1)).trace :=
    rfl
  have hsingle :
      (Matrix.single x x' (1 : ℂ)).trace =
        (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) x x' := by
    rw [trace_single_eq, Matrix.one_apply]
  rw [htr, E.trace_preserving, hsingle]

/-- The trace of a Choi representation is `2^n`. -/
theorem trace_choiRep {n l : ℕ} (E : QuantumChannel n l) :
    (choiRep E).trace = (2 : ℂ) ^ n := by
  rw [← trace_partialTraceOut, partialTraceOut_choiRep, Matrix.trace_one, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]

/-- The normalized Choi state `ρ_E` is a density matrix (PSD with trace `1`). -/
theorem isDensityMatrix_choiState {n l : ℕ} (E : QuantumChannel n l) :
    Cslib.Quantum.IsDensityMatrix (choiState E) := by
  constructor
  · have hpos : (0 : ℂ) ≤ ((2 : ℂ) ^ n)⁻¹ := by
      have heq : ((2 : ℂ) ^ n)⁻¹ = ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by
        simp [Complex.ofReal_inv, Complex.ofReal_pow]
      rw [heq, Complex.le_def]
      simp only [Complex.zero_re, Complex.ofReal_re, Complex.zero_im, Complex.ofReal_im]
      exact ⟨by positivity, trivial⟩
    exact E.choi_posSemidef.smul hpos
  · rw [choiState, Matrix.trace_smul, smul_eq_mul, trace_choiRep,
      inv_mul_cancel₀ (pow_ne_zero n (by norm_num))]

/-- **Fact 4 (`fact:choirep-to-output`)**: for every `ρ ∈ M_{2^n}`,
`E(ρ) = Tr_in(Φ_E (ρᵀ ⊗ I_l))`. -/
theorem choiRep_to_output {n l : ℕ} (E : QuantumChannel n l)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    E ρ = partialTraceIn n l (choiRep E * qubitKron ρᵀ 1) := by
  ext y y'
  simp only [partialTraceIn_apply, Matrix.mul_apply, choiRep, choiRepOf_apply, qubitKron_apply,
    Matrix.transpose_apply, Matrix.one_apply, Equiv.apply_symm_apply]
  have hdecom : ρ = ∑ a : Fin n → Bool, ∑ b : Fin n → Bool, ρ a b • Matrix.single a b (1 : ℂ) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single a (fun c _ hc => Finset.sum_eq_zero fun d _ => by simp [hc]) (by simp)]
    rw [Finset.sum_eq_single b (fun d _ hd => by simp [hd]) (by simp)]
    simp
  conv_lhs => rw [hdecom]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← (finAddEquiv n l).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, mul_ite, mul_one, mul_zero]
  conv_rhs =>
    arg 2; ext a
    rw [Finset.sum_eq_single y' (fun b _ hb => by simp [hb]) (by simp)]
  simp only [↓reduceIte, mul_comm]

/-! ### Fact 5: Total Pauli weight bounds for quantum channels -/

/-- Bipartite PSD operator bound: for any PSD matrix `Φ` on `ι × κ`,
`Φ ⪯ |κ| • (Tr_κ(Φ) ⊗ I_κ)`. -/
theorem posSemidef_le_card_partialTraceRight_kron {ι κ : Type*} [Finite ι] [Fintype κ]
    [DecidableEq κ]
    {Φ : Matrix (ι × κ) (ι × κ) ℂ} (hΦ : Φ.PosSemidef) :
    ((Fintype.card κ : ℂ) • (Cslib.Quantum.partialTraceRight Φ ⊗ₖ (1 : Matrix κ κ ℂ)) -
      Φ).PosSemidef := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · have hpt : (Cslib.Quantum.partialTraceRight Φ).IsHermitian := by
      ext i i'
      simp only [Matrix.conjTranspose_apply, Cslib.Quantum.partialTraceRight_apply, star_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hΦ.isHermitian (i, k)) (i', k)
    have hkron : (Cslib.Quantum.partialTraceRight Φ ⊗ₖ (1 : Matrix κ κ ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hpt.eq, Matrix.conjTranspose_one]
    have hsm : ((Fintype.card κ : ℂ) •
        (Cslib.Quantum.partialTraceRight Φ ⊗ₖ (1 : Matrix κ κ ℂ))).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hkron.eq]
      simp
    exact hsm.sub hΦ.isHermitian
  · obtain ⟨B, rfl⟩ := posSemidef_exists_conjTranspose_mul_self hΦ
    set c := Fintype.card κ
    have hLHS : star v ⬝ᵥ ((Bᴴ * B) *ᵥ v) =
        ((∑ p : ι × κ, ‖(B *ᵥ v) p‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        dotProduct]
      simp only [Pi.star_apply, star_star, Complex.star_def, Complex.conj_mul']
      push_cast; rfl
    have hsplit (p : ι × κ) : (B *ᵥ v) p = ∑ k : κ, ∑ i : ι, B p (i, k) * v (i, k) := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]; exact Finset.sum_comm
    have hcs : (∑ p : ι × κ, ‖(B *ᵥ v) p‖ ^ 2 : ℝ) ≤
        (c : ℝ) * ∑ k : κ, ∑ p : ι × κ, ‖∑ i : ι, B p (i, k) * v (i, k)‖ ^ 2 := by
      have hswap : (∑ k : κ, ∑ p : ι × κ, ‖∑ i : ι, B p (i, k) * v (i, k)‖ ^ 2) =
          ∑ p : ι × κ, ∑ k : κ, ‖∑ i : ι, B p (i, k) * v (i, k)‖ ^ 2 := Finset.sum_comm
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [hsplit p]
      have h1 := norm_sum_le (Finset.univ : Finset κ) (fun k => ∑ i : ι, B p (i, k) * v (i, k))
      have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset κ))
        (f := fun k => ‖∑ i : ι, B p (i, k) * v (i, k)‖)
      have h3 : ‖∑ k : κ, ∑ i : ι, B p (i, k) * v (i, k)‖ ^ 2 ≤
          (∑ k : κ, ‖∑ i : ι, B p (i, k) * v (i, k)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      simpa [c, Finset.card_univ] using h3.trans h2
    have hRHS : star v ⬝ᵥ (((c : ℂ) • (Cslib.Quantum.partialTraceRight (Bᴴ * B) ⊗ₖ
        (1 : Matrix κ κ ℂ))) *ᵥ v) =
        (((c : ℝ) * ∑ k : κ, ∑ l : κ, ∑ p : ι × κ,
          ‖∑ i : ι, B p (i, l) * v (i, k)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.ofReal_mul,
        Complex.ofReal_natCast]
      congr 1
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Pi.star_apply, Cslib.Quantum.partialTraceRight_apply,
        Complex.ofReal_sum, Complex.ofReal_pow]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hkl : ∀ l : κ, ∀ p : ι × κ,
          (‖∑ i : ι, B p (i, l) * v (i, k)‖ ^ 2 : ℂ) =
            (∑ i : ι, star (v (i, k)) * star (B p (i, l))) *
              (∑ i' : ι, B p (i', l) * v (i', k)) := by
        intro l p
        have hnorm : (‖∑ i : ι, B p (i, l) * v (i, k)‖ ^ 2 : ℂ) =
            star (∑ i : ι, B p (i, l) * v (i, k)) * (∑ i' : ι, B p (i', l) * v (i', k)) := by
          rw [Complex.star_def, Complex.conj_mul']
        rw [hnorm, star_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by rw [star_mul', mul_comm]
      have hswap5 : ∀ g : ι → ι → κ → ι → κ → ℂ,
          (∑ i, ∑ i', ∑ l, ∑ p1, ∑ p2, g i i' l p1 p2) =
            ∑ l, ∑ p1, ∑ p2, ∑ i, ∑ i', g i i' l p1 p2 := by
        intro g
        calc (∑ i, ∑ i', ∑ l, ∑ p1, ∑ p2, g i i' l p1 p2)
            = ∑ i, ∑ l, ∑ i', ∑ p1, ∑ p2, g i i' l p1 p2 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ l, ∑ i, ∑ i', ∑ p1, ∑ p2, g i i' l p1 p2 := Finset.sum_comm
          _ = ∑ l, ∑ i, ∑ p1, ∑ i', ∑ p2, g i i' l p1 p2 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ l, ∑ p1, ∑ i, ∑ i', ∑ p2, g i i' l p1 p2 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ l, ∑ p1, ∑ i, ∑ p2, ∑ i', g i i' l p1 p2 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ l, ∑ p1, ∑ p2, ∑ i, ∑ i', g i i' l p1 p2 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      simp_rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, hkl,
        Finset.sum_mul, Finset.mul_sum]
      rw [← hswap5]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ =>
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun p1 _ =>
          Finset.sum_congr rfl fun p2 _ => by ring
    have hdiag : (∑ k : κ, ∑ p : ι × κ, ‖∑ i : ι, B p (i, k) * v (i, k)‖ ^ 2 : ℝ) ≤
        ∑ k : κ, ∑ l : κ, ∑ p : ι × κ, ‖∑ i : ι, B p (i, l) * v (i, k)‖ ^ 2 := by
      refine Finset.sum_le_sum fun k _ => ?_
      exact Finset.single_le_sum (f := fun l => ∑ p : ι × κ, ‖∑ i : ι, B p (i, l) * v (i, k)‖ ^ 2)
        (fun l _ => Finset.sum_nonneg fun p _ => sq_nonneg _) (Finset.mem_univ k)
    rw [Matrix.sub_mulVec, dotProduct_sub, hRHS, hLHS, sub_nonneg]
    exact_mod_cast hcs.trans (mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg c))

/-- **Fact 5 (`fact:weight-bounds`)**: for every `n`-to-`l`-qubit quantum channel `E`,
`1 / (2^l)^2 ≤ ∑ P, ‖pauliCoeff (choiRep E) P‖ ^ 2 ≤ 1`. -/
theorem choiRep_weight_bounds {n l : ℕ} (E : QuantumChannel n l) :
    ((2 : ℝ) ^ l)⁻¹ ^ 2 ≤ ∑ P : PauliString (n + l), ‖pauliCoeff (choiRep E) P‖ ^ 2 ∧
      ∑ P : PauliString (n + l), ‖pauliCoeff (choiRep E) P‖ ^ 2 ≤ 1 := by
  rw [← pauli_parseval]
  constructor
  · have htr : (choiRep E).trace = (2 : ℂ) ^ n := trace_choiRep E
    have hcs : ((2 : ℝ) ^ n) ^ 2 ≤ (2 : ℝ) ^ (n + l) * frobeniusNormSq (choiRep E) := by
      have hdiag : ((2 : ℝ) ^ n) ≤ ∑ z : Fin (n + l) → Bool, ‖choiRep E z z‖ := by
        have h1 : (2 : ℝ) ^ n = ‖(choiRep E).trace‖ := by
          rw [htr, norm_pow]; norm_num
        rw [h1, Matrix.trace]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => le_rfl)
      have hsq : ((2 : ℝ) ^ n) ^ 2 ≤ (∑ z : Fin (n + l) → Bool, ‖choiRep E z z‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdiag 2
      have hcs1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (n + l) → Bool)))
        (f := fun z => ‖choiRep E z z‖)
      have hcard : ((Finset.univ : Finset (Fin (n + l) → Bool)).card : ℝ) = (2 : ℝ) ^ (n + l) := by
        simp
      have hdiag_le : ∑ z : Fin (n + l) → Bool, ‖choiRep E z z‖ ^ 2 ≤
          frobeniusNormSq (choiRep E) := by
        rw [frobeniusNormSq_eq_sum]
        refine Finset.sum_le_sum fun z _ => ?_
        exact Finset.single_le_sum (f := fun w => ‖choiRep E z w‖ ^ 2) (fun w _ => sq_nonneg _)
          (Finset.mem_univ z)
      calc ((2 : ℝ) ^ n) ^ 2
          ≤ (2 : ℝ) ^ (n + l) * ∑ z : Fin (n + l) → Bool, ‖choiRep E z z‖ ^ 2 := by
            refine hsq.trans ?_
            rw [← hcard]
            exact hcs1
        _ ≤ (2 : ℝ) ^ (n + l) * frobeniusNormSq (choiRep E) := by gcongr
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + l) := by positivity
    have hpow : ((2 : ℝ) ^ l)⁻¹ ^ 2 = ((2 : ℝ) ^ n) ^ 2 / ((2 : ℝ) ^ (n + l)) ^ 2 := by
      rw [pow_add]; field_simp
    rw [hpow, inv_mul_eq_div, div_le_div_iff₀ (by positivity) hpos]
    nlinarith [hcs, hpos]
  · -- Upper bound: `Φ_E ⪯ 2^l • I` implies `Tr(Φ_E^2) ≤ 2^l Tr(Φ_E) = 2^{n + l}`.
    have hsub : ((2 : ℂ) ^ l • (1 : Matrix (Fin (n + l) → Bool) (Fin (n + l) → Bool) ℂ) -
        choiRep E).PosSemidef := by
      let Φ' := (choiRep E).submatrix (finAddEquiv n l).symm (finAddEquiv n l).symm
      have h1 := posSemidef_le_card_partialTraceRight_kron (ι := Fin n → Bool)
        (κ := Fin l → Bool) (E.choi_posSemidef.submatrix (finAddEquiv n l).symm)
      have hpt : Cslib.Quantum.partialTraceRight Φ' = 1 := partialTraceOut_choiRep E
      have hcard : (Fintype.card (Fin l → Bool) : ℂ) = (2 : ℂ) ^ l := by simp
      change ((Fintype.card (Fin l → Bool) : ℂ) •
        (Cslib.Quantum.partialTraceRight Φ' ⊗ₖ (1 : Matrix (Fin l → Bool) (Fin l → Bool) ℂ)) -
        Φ').PosSemidef at h1
      rw [hpt, hcard, one_kronecker_one] at h1
      have h2 := h1.submatrix (finAddEquiv n l)
      simpa [Φ', Matrix.submatrix_sub, Matrix.submatrix_smul, Matrix.submatrix_one_equiv] using h2
    have htr_nonneg : (0 : ℂ) ≤ (choiRep E * ((2 : ℂ) ^ l • 1 - choiRep E)).trace :=
      trace_mul_nonneg_of_posSemidef E.choi_posSemidef hsub
    have htr_eq : (choiRep E * ((2 : ℂ) ^ l • 1 - choiRep E)).trace =
        ((2 : ℝ) ^ (n + l) - frobeniusNormSq (choiRep E) : ℝ) := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
        smul_eq_mul, trace_choiRep]
      have hsq : (choiRep E * choiRep E).trace = (frobeniusNormSq (choiRep E) : ℂ) := by
        have hH : (choiRep E).IsHermitian := E.choi_posSemidef.isHermitian
        have : (choiRep E * choiRep E).trace = hsInner (choiRep E) (choiRep E) := by
          rw [hsInner_eq_trace, hH.eq]
        rw [this, hsInner_self_eq_frobeniusNormSq]
      rw [hsq, ← pow_add, add_comm l n]
      push_cast
      rfl
    rw [htr_eq] at htr_nonneg
    have hle : frobeniusNormSq (choiRep E) ≤ (2 : ℝ) ^ (n + l) := by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (n + l) - frobeniusNormSq (choiRep E) := by
        exact_mod_cast htr_nonneg
      linarith
    rw [inv_mul_le_one₀ (by positivity)]
    exact hle

/-! ### Single-output unitary channels and Fact 7 (`fact:choirep-altdef`) -/

/-- Auxiliary reindexing equivalence `(Fin (n + a - 1 + 1) → Bool) ≃ (Fin (n + a) → Bool)`
when `1 ≤ n + a`. -/
noncomputable def lastQubitSplitEquiv {n a : ℕ} (h : 1 ≤ n + a) :
    (Fin (n + a) → Bool) ≃ (Fin (n + a - 1) → Bool) × (Fin 1 → Bool) :=
  (Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl Bool)).trans (finAddEquiv (n + a - 1) 1)

@[simp] theorem lastQubitSplitEquiv_apply_fst {n a : ℕ} (h : 1 ≤ n + a)
    (z : Fin (n + a) → Bool) (i : Fin (n + a - 1)) :
    (lastQubitSplitEquiv h z).1 i =
      z (finCongr (by omega : n + a - 1 + 1 = n + a) (Fin.castAdd 1 i)) := by
  simp [lastQubitSplitEquiv]

@[simp] theorem lastQubitSplitEquiv_apply_snd {n a : ℕ} (h : 1 ≤ n + a)
    (z : Fin (n + a) → Bool) (j : Fin 1) :
    (lastQubitSplitEquiv h z).2 j =
      z (finCongr (by omega : n + a - 1 + 1 = n + a) (Fin.natAdd (n + a - 1) j)) := by
  simp [lastQubitSplitEquiv]

/-- **Definition 6 (`def:U-channel-with-ancilla`)**: the underlying linear map of the single-output
channel `E_{U, ψ}(ρ) = Tr_{out^c}(U (ρ ⊗ ψ) U†)` for an `(n + a)`-qubit unitary `U` and `a`-qubit
state `ψ` (with `1 ≤ n + a`). -/
noncomputable def unitaryChannelMap {n a : ℕ} (h : 1 ≤ n + a)
    (U : unitaryGroup (Fin (n + a) → Bool) ℂ)
    (ψ : Matrix (Fin a → Bool) (Fin a → Bool) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ where
  toFun ρ :=
    let e := (lastQubitSplitEquiv h).symm
    let M : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ :=
      (U : Matrix _ _ ℂ) * qubitKron ρ ψ * (U : Matrix _ _ ℂ)ᴴ
    Cslib.Quantum.partialTraceLeft (M.submatrix e e)
  map_add' ρ₁ ρ₂ := by
    ext u v
    simp only [Matrix.add_apply, Cslib.Quantum.partialTraceLeft_apply, Matrix.submatrix_apply,
      Matrix.mul_apply, qubitKron_apply, add_mul, mul_add, Finset.sum_mul,
      Finset.sum_add_distrib]
  map_smul' c ρ := by
    ext u v
    simp only [Matrix.smul_apply, smul_eq_mul, Cslib.Quantum.partialTraceLeft_apply,
      Matrix.submatrix_apply, Matrix.mul_apply, qubitKron_apply, RingHom.id_apply,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => by ring

/-- **Definition 6 (`def:U-channel-with-ancilla`)**: the single-output quantum channel `E_{U, ψ}`
mapping `n` qubits to `1` qubit when `ψ` is an `a`-qubit density matrix and `1 ≤ n + a`. -/
noncomputable def unitaryChannel {n a : ℕ} (h : 1 ≤ n + a)
    (U : unitaryGroup (Fin (n + a) → Bool) ℂ)
    {ψ : Matrix (Fin a → Bool) (Fin a → Bool) ℂ} (hψ : Cslib.Quantum.IsDensityMatrix ψ) :
    QuantumChannel n 1 :=
  QuantumChannel.ofCPTP (unitaryChannelMap h U ψ)
    (by
      intro κ _ _ ρ hρ
      let eIn : κ × (Fin (n + a) → Bool) ≃ (κ × (Fin n → Bool)) × (Fin a → Bool) :=
        (Equiv.prodCongr (Equiv.refl κ) (finAddEquiv n a)).trans (Equiv.prodAssoc _ _ _).symm
      let eOut : (Fin (n + a - 1) → Bool) × (κ × (Fin 1 → Bool)) ≃ κ × (Fin (n + a) → Bool) :=
        (Equiv.prodComm _ _).trans
          ((Equiv.prodAssoc _ _ _).trans
            (Equiv.prodCongr (Equiv.refl κ)
              ((Equiv.prodComm _ _).trans (lastQubitSplitEquiv h).symm)))
      have hρψ : ((ρ ⊗ₖ ψ).submatrix eIn eIn).PosSemidef :=
        (hρ.kronecker hψ.posSemidef).submatrix eIn
      let W : Matrix (κ × (Fin (n + a) → Bool)) (κ × (Fin (n + a) → Bool)) ℂ :=
        (1 : Matrix κ κ ℂ) ⊗ₖ (U : Matrix _ _ ℂ)
      have hconj : (W * ((ρ ⊗ₖ ψ).submatrix eIn eIn) * Wᴴ).PosSemidef :=
        hρψ.mul_mul_conjTranspose_same W
      have heq : tensorIdApply κ (unitaryChannelMap h U ψ) ρ =
          Cslib.Quantum.partialTraceLeft ((W * ((ρ ⊗ₖ ψ).submatrix eIn eIn) * Wᴴ).submatrix
            eOut eOut) := by
        ext p q
        simp only [tensorIdApply, unitaryChannelMap, LinearMap.coe_mk, AddHom.coe_mk,
          Cslib.Quantum.partialTraceLeft_apply, Matrix.submatrix_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, W, Matrix.kroneckerMap_apply, Matrix.one_apply, eOut, eIn,
          Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodAssoc_apply,
          Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
          Prod.swap_prod_mk]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single q.1 (fun k2 _ hk2 =>
          Finset.sum_eq_zero fun x2 _ => by simp [Ne.symm hk2]) (by simp)]
        refine Finset.sum_congr rfl fun x2 _ => ?_
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single p.1 (fun k1 _ hk1 =>
          Finset.sum_eq_zero fun x1 _ => by simp [Ne.symm hk1]) (by simp)]
        simp [qubitKron, Matrix.kroneckerMap]
      rw [heq]
      exact Cslib.Quantum.posSemidef_partialTraceLeft (hconj.submatrix eOut))
    (by
      intro ρ
      simp only [unitaryChannelMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Cslib.Quantum.trace_partialTraceLeft, trace_submatrix_equiv,
        Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      have hU : U.1ᴴ * U.1 = 1 := by
        simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.2
      change (U.1ᴴ * U.1 * qubitKron ρ ψ).trace = ρ.trace
      rw [hU, Matrix.one_mul, trace_qubitKron, hψ.trace_eq_one, mul_one])

/-- **Definition 6 (`def:U-aux-choirep`)**: Choi representation `Φ_{U, ψ}` of `E_{U, ψ}`. -/
noncomputable def unitaryChoiRep {n a : ℕ} (h : 1 ≤ n + a)
    (U : unitaryGroup (Fin (n + a) → Bool) ℂ)
    {ψ : Matrix (Fin a → Bool) (Fin a → Bool) ℂ} (hψ : Cslib.Quantum.IsDensityMatrix ψ) :
    Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ :=
  choiRep (unitaryChannel h U hψ)

theorem unitaryChannel_apply {n a : ℕ} (h : 1 ≤ n + a)
    (U : unitaryGroup (Fin (n + a) → Bool) ℂ)
    {ψ : Matrix (Fin a → Bool) (Fin a → Bool) ℂ} (hψ : Cslib.Quantum.IsDensityMatrix ψ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    unitaryChannel h U hψ ρ =
      Cslib.Quantum.partialTraceLeft
        (((U : Matrix _ _ ℂ) * qubitKron ρ ψ * (U : Matrix _ _ ℂ)ᴴ).submatrix
          (lastQubitSplitEquiv h).symm (lastQubitSplitEquiv h).symm) := by
  rfl

theorem unitaryChoiRep_eq_choiRep {n a : ℕ} (h : 1 ≤ n + a)
    (U : unitaryGroup (Fin (n + a) → Bool) ℂ)
    {ψ : Matrix (Fin a → Bool) (Fin a → Bool) ℂ} (hψ : Cslib.Quantum.IsDensityMatrix ψ) :
    unitaryChoiRep h U hψ = choiRep (unitaryChannel h U hψ) := by
  rfl

/-- The `0`-qubit density matrix `1` (used for the auxiliary-free case `a = 0`). -/
theorem isDensityMatrix_one_zero :
    Cslib.Quantum.IsDensityMatrix (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) := by
  refine ⟨Matrix.PosSemidef.one, ?_⟩
  simp [Matrix.trace_one]

/-- Auxiliary-free single-output unitary channel `E_U` (`a = 0`, `1 ≤ n`). -/
noncomputable def unitaryChannelNoAux {n : ℕ} (hn : 1 ≤ n)
    (U : unitaryGroup (Fin n → Bool) ℂ) : QuantumChannel n 1 :=
  unitaryChannel (n := n) (a := 0) (by omega) U isDensityMatrix_one_zero

theorem unitaryChannelNoAux_apply {n : ℕ} (hn : 1 ≤ n)
    (U : unitaryGroup (Fin n → Bool) ℂ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    unitaryChannelNoAux hn U ρ =
      unitaryChannel (n := n) (a := 0) (by omega) U isDensityMatrix_one_zero ρ := by
  rfl

/-- Auxiliary-free Choi representation `Φ_U` (`a = 0`, `1 ≤ n`). -/
noncomputable def unitaryChoiRepNoAux {n : ℕ} (hn : 1 ≤ n)
    (U : unitaryGroup (Fin n → Bool) ℂ) :
    Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ :=
  choiRep (unitaryChannelNoAux hn U)

/-- The unnormalized single-qubit EPR projector `|EPR_1⟩⟨EPR_1|` as a `2`-qubit matrix. -/
noncomputable def epr1Proj : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  fun x y => if x 0 = x 1 ∧ y 0 = y 1 then 1 else 0

@[simp] theorem epr1Proj_apply (x y : Fin 2 → Bool) :
    epr1Proj x y = if x 0 = x 1 ∧ y 0 = y 1 then 1 else 0 := by
  rfl

theorem epr1Proj_isHermitian : epr1Proj.IsHermitian := by
  ext x y
  simp [epr1Proj, Matrix.conjTranspose_apply, and_comm]

theorem epr1Proj_mul_self : epr1Proj * epr1Proj = (2 : ℂ) • epr1Proj := by
  ext x y
  simp only [Matrix.mul_apply, epr1Proj, Matrix.smul_apply, smul_eq_mul]
  by_cases hx : x 0 = x 1 <;> by_cases hy : y 0 = y 1
  · simp only [hx, hy, true_and, and_true, ↓reduceIte, mul_one, mul_ite, mul_zero]
    have hcard : #{z : Fin 2 → Bool | z 0 = z 1} = 2 := by decide
    have hsum : (∑ z : Fin 2 → Bool, if z 0 = z 1 then (1 : ℂ) else 0) =
        (#{z : Fin 2 → Bool | z 0 = z 1} : ℂ) := by
      rw [Finset.sum_boole]
    have hite : (∑ z : Fin 2 → Bool, if z 0 = z 1 then (if z 0 = z 1 then (1 : ℂ) else 0) else 0) =
        ∑ z : Fin 2 → Bool, if z 0 = z 1 then 1 else 0 :=
      Finset.sum_congr rfl fun z _ => by split_ifs <;> rfl
    rw [hite, hsum, hcard]
    norm_num
  · simp [hx, hy]
  · simp [hx, hy]
  · simp [hx, hy]

/-- The matrix `ρ₀ = I_{n-1} ⊗ |EPR_1⟩⟨EPR_1|` appearing in Fact 7 (`fact:choirep-altdef`). -/
noncomputable def rho0Matrix (n : ℕ) (hn : 1 ≤ n) :
    Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ :=
  (qubitKron (1 : Matrix (Fin (n - 1) → Bool) (Fin (n - 1) → Bool) ℂ) epr1Proj).submatrix
    (fun z => z ∘ finCongr (by omega : n - 1 + 2 = n + 1))
    (fun z => z ∘ finCongr (by omega : n - 1 + 2 = n + 1))

theorem rho0Matrix_apply (n : ℕ) (hn : 1 ≤ n) (z w : Fin (n + 1) → Bool) :
    rho0Matrix n hn z w =
      (qubitKron (1 : Matrix (Fin (n - 1) → Bool) (Fin (n - 1) → Bool) ℂ) epr1Proj)
        (z ∘ finCongr (by omega : n - 1 + 2 = n + 1))
        (w ∘ finCongr (by omega : n - 1 + 2 = n + 1)) := by
  rfl

theorem unitaryChoiRepNoAux_eq_choiRep {n : ℕ} (hn : 1 ≤ n)
    (U : unitaryGroup (Fin n → Bool) ℂ) :
    unitaryChoiRepNoAux hn U = choiRep (unitaryChannelNoAux hn U) := by
  rfl

/-- `½ ρ₀` is an orthogonal projector: Hermitian and idempotent. -/
theorem half_rho0Matrix_isProjector (n : ℕ) (hn : 1 ≤ n) :
    ((2 : ℂ)⁻¹ • rho0Matrix n hn).IsHermitian ∧
      ((2 : ℂ)⁻¹ • rho0Matrix n hn) * ((2 : ℂ)⁻¹ • rho0Matrix n hn) =
        (2 : ℂ)⁻¹ • rho0Matrix n hn := by
  have hH : (rho0Matrix n hn).IsHermitian := by
    rw [rho0Matrix, Matrix.IsHermitian, Matrix.conjTranspose_submatrix, qubitKron_conjTranspose,
      Matrix.conjTranspose_one, epr1Proj_isHermitian.eq]
  have hmul : rho0Matrix n hn * rho0Matrix n hn = (2 : ℂ) • rho0Matrix n hn := by
    let e : (Fin (n + 1) → Bool) ≃ (Fin (n - 1 + 2) → Bool) :=
      Equiv.arrowCongr (finCongr (by omega : n + 1 = n - 1 + 2)) (Equiv.refl Bool)
    have he : ∀ z : Fin (n + 1) → Bool, e z = z ∘ finCongr (by omega : n - 1 + 2 = n + 1) :=
      fun z => by
        ext i
        rfl
    change (qubitKron 1 epr1Proj).submatrix e e * (qubitKron 1 epr1Proj).submatrix e e = _
    rw [submatrix_mul_equiv, qubitKron_mul, Matrix.one_mul, epr1Proj_mul_self]
    ext z w
    simp only [rho0Matrix, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul,
      qubitKron_apply, he]
    ring
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hH.eq]; simp
  · rw [Matrix.smul_mul, Matrix.mul_smul, hmul, smul_smul, smul_smul]
    congr 1; norm_num

/-- **Fact 7 (`fact:choirep-altdef`)**: for `1 ≤ n` and unitary `U ∈ U_{2^n}`,
`Φ_U = (Uᵀ ⊗ I₁) (I_{n-1} ⊗ |EPR₁⟩⟨EPR₁|) (U* ⊗ I₁)`, where `U* = (Uᵀ)ᴴ`. -/
theorem unitaryChoiRep_altdef {n : ℕ} (hn : 1 ≤ n) (U : unitaryGroup (Fin n → Bool) ℂ) :
    unitaryChoiRepNoAux hn U =
      qubitKron (U : Matrix _ _ ℂ)ᵀ (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
        rho0Matrix n hn *
        qubitKron (U : Matrix _ _ ℂ)ᵀᴴ (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  ext z w
  simp only [unitaryChoiRepNoAux, unitaryChannelNoAux, choiRep, choiRepOf_apply, unitaryChannel,
    Matrix.submatrix_apply, Matrix.mul_apply, qubitKron_apply, Matrix.transpose_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply, rho0Matrix, epr1Proj]
  have hLHS :
      (unitaryChannelMap (n := n) (a := 0) (by omega) U 1
        (Matrix.single (finAddEquiv n 1 z).1 (finAddEquiv n 1 w).1 1))
        (finAddEquiv n 1 z).2 (finAddEquiv n 1 w).2 =
      ∑ u : Fin (n - 1) → Bool,
        (U : Matrix _ _ ℂ) ((lastQubitSplitEquiv (n := n) (a := 0) (by omega)).symm
          (u, (finAddEquiv n 1 z).2)) (finAddEquiv n 1 z).1 *
        star ((U : Matrix _ _ ℂ) ((lastQubitSplitEquiv (n := n) (a := 0) (by omega)).symm
          (u, (finAddEquiv n 1 w).2)) (finAddEquiv n 1 w).1) := by
    simp only [unitaryChannelMap, LinearMap.coe_mk, AddHom.coe_mk,
      Cslib.Quantum.partialTraceLeft_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      qubitKron_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    have he0 : ∀ x : Fin n → Bool, (finAddEquiv n 0 x).1 = x := fun x => by
      ext i
      rw [finAddEquiv_apply_fst]
      rfl
    have h10 : ∀ x y : Fin 0 → Bool, (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) x y = 1 :=
      fun x y => by rw [Matrix.one_apply, ite_eq_left (funext fun i => i.elim0)]
    simp_rw [he0, h10, mul_one, Matrix.single_apply]
    have hsum1 :
        ∑ a : Fin n → Bool,
          (∑ b : Fin n → Bool,
            (U : Matrix _ _ ℂ) ((lastQubitSplitEquiv (n := n) (a := 0) (by omega)).symm
              (u, (finAddEquiv n 1 z).2)) b *
            if (finAddEquiv n 1 z).1 = b ∧ (finAddEquiv n 1 w).1 = a then 1 else 0) *
          star ((U : Matrix _ _ ℂ) ((lastQubitSplitEquiv (n := n) (a := 0) (by omega)).symm
            (u, (finAddEquiv n 1 w).2)) a) =
        (U : Matrix _ _ ℂ) ((lastQubitSplitEquiv (n := n) (a := 0) (by omega)).symm
          (u, (finAddEquiv n 1 z).2)) (finAddEquiv n 1 z).1 *
        star ((U : Matrix _ _ ℂ) ((lastQubitSplitEquiv (n := n) (a := 0) (by omega)).symm
          (u, (finAddEquiv n 1 w).2)) (finAddEquiv n 1 w).1) := by
      rw [Finset.sum_eq_single (finAddEquiv n 1 w).1
        (fun a _ ha => by
          rw [Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha], zero_mul])
        (by simp)]
      rw [Finset.sum_eq_single (finAddEquiv n 1 z).1
        (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      simp
    exact hsum1
  change (unitaryChannelMap (n := n) (a := 0) (by omega) U 1
    (Matrix.single (finAddEquiv n 1 z).1 (finAddEquiv n 1 w).1 1))
    (finAddEquiv n 1 z).2 (finAddEquiv n 1 w).2 = _
  rw [hLHS]
  -- Simplify the RHS: `qubitKron Uᵀ 1 * rho0Matrix * qubitKron Uᵀᴴ 1`
  have hRHS :
      (∑ p : Fin (n + 1) → Bool,
        (∑ q : Fin (n + 1) → Bool,
          (U : Matrix _ _ ℂ) (finAddEquiv n 1 q).1 (finAddEquiv n 1 z).1 *
            (if (finAddEquiv n 1 z).2 = (finAddEquiv n 1 q).2 then 1 else 0) *
          ((if (finAddEquiv (n - 1) 2 (q ∘ finCongr (by omega))).1 =
                (finAddEquiv (n - 1) 2 (p ∘ finCongr (by omega))).1 then 1 else 0) *
            if (finAddEquiv (n - 1) 2 (q ∘ finCongr (by omega))).2 0 =
                (finAddEquiv (n - 1) 2 (q ∘ finCongr (by omega))).2 1 ∧
              (finAddEquiv (n - 1) 2 (p ∘ finCongr (by omega))).2 0 =
                (finAddEquiv (n - 1) 2 (p ∘ finCongr (by omega))).2 1 then 1 else 0)) *
        (star ((U : Matrix _ _ ℂ) (finAddEquiv n 1 p).1 (finAddEquiv n 1 w).1) *
          if (finAddEquiv n 1 p).2 = (finAddEquiv n 1 w).2 then 1 else 0)) =
      ∑ u : Fin (n - 1) → Bool,
        (U : Matrix _ _ ℂ) ((lastQubitSplitEquiv (n := n) (a := 0) (by omega)).symm
          (u, (finAddEquiv n 1 z).2)) (finAddEquiv n 1 z).1 *
        star ((U : Matrix _ _ ℂ) ((lastQubitSplitEquiv (n := n) (a := 0) (by omega)).symm
          (u, (finAddEquiv n 1 w).2)) (finAddEquiv n 1 w).1) := by
    -- Reindex `p` and `q` by `(u, c, b)` where `u : Fin (n - 1) → Bool, c b : Fin 1 → Bool`
    let g (u : Fin (n - 1) → Bool) (c : Fin 1 → Bool) : Fin (n + 1) → Bool :=
      (finAddEquiv n 1).symm
        ((lastQubitSplitEquiv (n := n) (a := 0) (by omega)).symm (u, c), c)
    -- Every nonzero term in `p` must have `p = g u (finAddEquiv n 1 w).2`, and `q = g u
    -- (finAddEquiv n 1 z).2`!
    have hsplit_p (p : Fin (n + 1) → Bool) :
        (finAddEquiv (n - 1) 2 (p ∘ finCongr (by omega))).2 0 =
          (finAddEquiv (n - 1) 2 (p ∘ finCongr (by omega))).2 1 ↔
        (finAddEquiv n 1 p).1 ((finCongr (by omega : n - 1 + 1 = n)) (Fin.natAdd (n - 1) 0)) =
          (finAddEquiv n 1 p).2 0 := by
      simp only [finAddEquiv_apply_snd, finAddEquiv_apply_fst, Function.comp_apply, finCongr_apply]
      have h1 : Fin.cast (by omega : n - 1 + 2 = n + 1) (Fin.natAdd (n - 1) 0) =
          Fin.castAdd 1 (Fin.cast (by omega : n - 1 + 1 = n) (Fin.natAdd (n - 1) 0)) := by
        apply Fin.ext; simp
      have h2 : Fin.cast (by omega : n - 1 + 2 = n + 1) (Fin.natAdd (n - 1) 1) =
          Fin.natAdd n 0 := by
        apply Fin.ext; simp; omega
      rw [h1, h2]
    -- Use `lastQubitSplitEquiv` on `(finAddEquiv n 1 p).1` and `(finAddEquiv n 1 q).1`:
    let efull : (Fin (n + 1) → Bool) ≃
        ((Fin (n - 1) → Bool) × (Fin 1 → Bool)) × (Fin 1 → Bool) :=
      (finAddEquiv n 1).trans
        (Equiv.prodCongr (lastQubitSplitEquiv (n := n) (a := 0) (by omega)) (Equiv.refl _))
    rw [← efull.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
    -- Collapse `b` to `(finAddEquiv n 1 w).2` and `c` to `b`
    have hproj1 (u : Fin (n - 1) → Bool) (c b : Fin 1 → Bool) :
        (finAddEquiv (n - 1) 2 (efull.symm ((u, c), b) ∘ finCongr (by omega))).1 = u := by
      ext i
      have hcast : finCongr (by omega : n - 1 + 2 = n + 1) (Fin.castAdd 2 i) =
          Fin.castAdd 1 (finCongr (by omega : n - 1 + 1 = n) (Fin.castAdd 1 i)) := by
        apply Fin.ext; simp
      simp only [efull, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
        Equiv.prodCongr_apply, Equiv.refl_symm, finAddEquiv_apply_fst, Function.comp_apply]
      rw [hcast, finAddEquiv_symm_castAdd]
      have := congrFun (congrArg Prod.fst
        ((lastQubitSplitEquiv (n := n) (a := 0) (by omega)).apply_symm_apply (u, c))) i
      simp [lastQubitSplitEquiv, Equiv.trans_apply, finAddEquiv_apply_fst] at this ⊢
    have hproj20 (u : Fin (n - 1) → Bool) (c b : Fin 1 → Bool) :
        (finAddEquiv (n - 1) 2 (efull.symm ((u, c), b) ∘ finCongr (by omega))).2 0 = c 0 := by
      simp only [efull, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
        Equiv.prodCongr_apply, Equiv.refl_symm, finAddEquiv_apply_snd, Function.comp_apply]
      have hcast : finCongr (by omega : n - 1 + 2 = n + 1) (Fin.natAdd (n - 1) 0) =
          Fin.castAdd 1 (finCongr (by omega : n - 1 + 1 = n) (Fin.natAdd (n - 1) 0)) := by
        apply Fin.ext; simp
      rw [hcast, finAddEquiv_symm_castAdd]
      have := congrFun (congrArg Prod.snd
        ((lastQubitSplitEquiv (n := n) (a := 0) (by omega)).apply_symm_apply (u, c))) 0
      simp [lastQubitSplitEquiv, Equiv.trans_apply, finAddEquiv_apply_snd] at this ⊢
    have hproj21 (u : Fin (n - 1) → Bool) (c b : Fin 1 → Bool) :
        (finAddEquiv (n - 1) 2 (efull.symm ((u, c), b) ∘ finCongr (by omega))).2 1 = b 0 := by
      simp only [efull, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
        Equiv.prodCongr_apply, Equiv.refl_symm, finAddEquiv_apply_snd, Function.comp_apply]
      have hcast : finCongr (by omega : n - 1 + 2 = n + 1) (Fin.natAdd (n - 1) 1) =
          Fin.natAdd n 0 := by
        apply Fin.ext; simp; omega
      rw [hcast, finAddEquiv_symm_natAdd]
      rfl
    have he1 (u : Fin (n - 1) → Bool) (c b : Fin 1 → Bool) :
        (finAddEquiv n 1 (efull.symm ((u, c), b))).1 =
          (lastQubitSplitEquiv (n := n) (a := 0) (by omega)).symm (u, c) := by
      simp [efull]
    have he2 (u : Fin (n - 1) → Bool) (c b : Fin 1 → Bool) :
        (finAddEquiv n 1 (efull.symm ((u, c), b))).2 = b := by
      simp [efull]
    simp_rw [he1, he2, hproj1, hproj20, hproj21]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single (finAddEquiv n 1 w).2
      (fun c _ hc => Finset.sum_eq_zero fun b _ => by
        by_cases hbw : b = (finAddEquiv n 1 w).2
        · subst hbw
          have hne : c 0 ≠ (finAddEquiv n 1 w).2 0 :=
            fun h0 => hc (funext fun i => by fin_cases i; exact h0)
          simp only [hne, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_mul]
        · simp [hbw])
      (by simp)]
    rw [Finset.sum_eq_single (finAddEquiv n 1 w).2
      (fun b _ hb => by simp [hb])
      (by simp)]
    rw [← efull.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [he1, he2, hproj1, hproj20, hproj21]
    rw [Finset.sum_eq_single u
      (fun u' _ hu' => Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun b' _ => by
        simp [hu'])
      (by simp)]
    rw [Finset.sum_eq_single (finAddEquiv n 1 z).2
      (fun c' _ hc' => Finset.sum_eq_zero fun b' _ => by
        by_cases hbz : (finAddEquiv n 1 z).2 = b'
        · subst hbz
          have hne : c' 0 ≠ (finAddEquiv n 1 z).2 0 :=
            fun h0 => hc' (funext fun i => by fin_cases i; exact h0)
          simp only [hne, false_and, ↓reduceIte, mul_zero]
        · simp [hbz])
      (by simp)]
    rw [Finset.sum_eq_single (finAddEquiv n 1 z).2
      (fun b' _ hb' => by simp [Ne.symm hb'])
      (by simp)]
    simp
  rw [hRHS]

end Papers.arxiv_2311_09631
