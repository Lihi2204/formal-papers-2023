module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Selvaraj, S. M. Udhaya Sankar, D.
   Dhinakaran, T. P. Anish, "Outsourced Analysis of Encrypted Graphs in the Cloud with Privacy
   Protection", arXiv:2304.10833, https://arxiv.org/abs/2304.10833, DOI:
   https://doi.org/10.14445/23488379/IJEEE-V10I1P105. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2304_10833.ASHE
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Sparse Encrypted Graph Matrices, Fictitious Zero-Edge Insertion, and Spectral Invariance

Formalizes the sparse graph encoding and fictitious zero-edge insertion properties from Section 1
(`paper.md:23-24`) and Section 3 (`paper.md:55`) of *Outsourced Analysis of Encrypted Graphs in
the Cloud with Privacy Protection* (`arXiv:2304.10833`):

* Sparse Paillier encryption of a graph matrix `A : Matrix m n (ZMod N)` supported on a stored
  index set `S : Finset (m × n)`.
* Sparse pseudo-homomorphic MVM and MMM operating strictly over stored row entries
  `sparseRowEntries S i`, reducing ciphertext evaluations from `card m * card n` to `S.card`.
* Fictitious edge insertion `insertFictitiousEdges F C Z` with encrypted `0` entries: exact
  invariance of the decrypted sparse matrix, sparse MVM, sparse MMM, eigenspaces / eigenvalues
  (`Module.End.eigenspace`, `Module.End.HasEigenvalue`), and `k`-step outsourced power iteration.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2304_10833.sparseRowEntries`: stored column indices for a row in a sparse
  matrix support `S : Finset (m × n)`.
* `Papers.arxiv_2304_10833.IsSparseEncryption`: validity predicate for a sparse Paillier
  encryption `(S, C)` of a plaintext matrix `A`.
* `Papers.arxiv_2304_10833.insertFictitiousEdges`: ciphertext matrix augmented with fictitious
  edge ciphertexts on `F`.
* `Papers.arxiv_2304_10833.sparsePaillierMulVecLeft`,
  `Papers.arxiv_2304_10833.sparsePaillierMatMulLeft`: sparse pseudo-homomorphic MVM and MMM.
* `Papers.arxiv_2304_10833.decryptSparseMatrix`: plaintext matrix recovered by decrypting
  stored entries of `(S, C)` and filling unstored entries with `0`.
* `Papers.arxiv_2304_10833.outsourcedPowerIter`: `k`-round interactive client-cloud outsourced
  matrix-vector power iteration.

## Main results

* `Papers.arxiv_2304_10833.isSparseEncryption_insertFictitiousEdges`,
  `sparse_storage_card_le_dense`, `sparse_storage_card_insertFictitiousEdges`: inserting
  encrypted-`0` fictitious edges preserves sparse encryption validity and accounts for exact
  sparse ciphertext storage counts.
* `Papers.arxiv_2304_10833.paillierDecrypt_sparseMulVecLeft`,
  `paillierDecrypt_sparseMulVecLeft_insertFictitiousEdges`: exactness and fictitious-edge
  invariance of sparse pseudo-homomorphic MVM.
* `Papers.arxiv_2304_10833.paillierDecrypt_sparseMatMulLeft`,
  `paillierDecrypt_sparseMatMulLeft_insertFictitiousEdges`: exactness and fictitious-edge
  invariance of sparse pseudo-homomorphic MMM.
* `Papers.arxiv_2304_10833.decryptSparseMatrix_insertFictitiousEdges`,
  `eigenspace_decryptSparseMatrix_insertFictitiousEdges`,
  `hasEigenvalue_decryptSparseMatrix_insertFictitiousEdges`: invariance of the decrypted graph
  matrix, its eigenspaces, and its eigenvalues under fictitious zero-edge insertion.
* `Papers.arxiv_2304_10833.outsourcedPowerIter_eq_pow_mulVec`: exact `A ^ k *ᵥ v₀` recovery
  across `k` rounds of outsourced sparse MVM.
-/

public section

namespace Papers.arxiv_2304_10833

open Cslib Cslib.Crypto
open scoped Matrix

/-! ### Sparse Matrix Support and Validity -/

/-- The finite set of column indices stored for row `i` in a sparse entry set
`S : Finset (m × n)`. -/
@[expose] def sparseRowEntries {m n : Type*} [DecidableEq m] [DecidableEq n]
    (S : Finset (m × n)) (i : m) : Finset n :=
  (S.filter fun e ↦ e.1 = i).image Prod.snd

/-- Membership characterization for `sparseRowEntries`. -/
@[simp] theorem mem_sparseRowEntries {m n : Type*} [DecidableEq m] [DecidableEq n]
    {S : Finset (m × n)} {i : m} {j : n} :
    j ∈ sparseRowEntries S i ↔ (i, j) ∈ S := by
  simp only [sparseRowEntries, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hab, rfl⟩, rfl⟩
    exact hab
  · intro hij
    exact ⟨i, j, ⟨hij, rfl⟩, rfl⟩

/-- `sparseRowEntries` distributes over union of entry sets. -/
@[simp] theorem sparseRowEntries_union {m n : Type*} [DecidableEq m] [DecidableEq n]
    (S F : Finset (m × n)) (i : m) :
    sparseRowEntries (S ∪ F) i = sparseRowEntries S i ∪ sparseRowEntries F i := by
  ext j
  simp only [mem_sparseRowEntries, Finset.mem_union]

/-- Disjoint sparse entry sets have disjoint row-slice column sets. -/
theorem disjoint_sparseRowEntries {m n : Type*} [DecidableEq m] [DecidableEq n]
    {S F : Finset (m × n)} (hSF : Disjoint S F) (i : m) :
    Disjoint (sparseRowEntries S i) (sparseRowEntries F i) := by
  rw [Finset.disjoint_left]
  intro j hjS hjF
  exact Finset.disjoint_left.mp hSF (mem_sparseRowEntries.mp hjS) (mem_sparseRowEntries.mp hjF)

/-- Validity predicate for a sparse Paillier encryption `(S, C)` of a plaintext matrix `A`:
all nonzero entries of `A` belong to `S`, and every entry `(i, j) ∈ S` stores a valid Paillier
ciphertext of `A i j`. -/
def IsSparseEncryption (N : ℕ) [NeZero N] {m n : Type*} (S : Finset (m × n))
    (C : Matrix m n (ZMod (N ^ 2))ˣ) (A : Matrix m n (ZMod N)) : Prop :=
  (∀ i j, A i j ≠ 0 → (i, j) ∈ S) ∧
    (∀ i j, (i, j) ∈ S → C i j ∈ (ProbComp.eval (paillierEncrypt N (A i j))).support)

/-- Equivalence unfolding `IsSparseEncryption` into its two defining conditions. -/
theorem isSparseEncryption_iff {N : ℕ} [NeZero N] {m n : Type*} {S : Finset (m × n)}
    {C : Matrix m n (ZMod (N ^ 2))ˣ} {A : Matrix m n (ZMod N)} :
    IsSparseEncryption N S C A ↔
      (∀ i j, A i j ≠ 0 → (i, j) ∈ S) ∧
        (∀ i j, (i, j) ∈ S → C i j ∈ (ProbComp.eval (paillierEncrypt N (A i j))).support) :=
  Iff.rfl

/-- Every nonzero entry of `A` is present in the sparse support `S`. -/
theorem IsSparseEncryption.mem_of_ne_zero {N : ℕ} [NeZero N] {m n : Type*}
    {S : Finset (m × n)} {C : Matrix m n (ZMod (N ^ 2))ˣ} {A : Matrix m n (ZMod N)}
    (h : IsSparseEncryption N S C A) {i : m} {j : n} (hne : A i j ≠ 0) :
    (i, j) ∈ S :=
  h.1 i j hne

/-- Any entry outside the sparse support `S` has plaintext value `0`. -/
theorem IsSparseEncryption.eq_zero_of_notMem {N : ℕ} [NeZero N] {m n : Type*}
    {S : Finset (m × n)} {C : Matrix m n (ZMod (N ^ 2))ˣ} {A : Matrix m n (ZMod N)}
    (h : IsSparseEncryption N S C A) {i : m} {j : n} (hnot : (i, j) ∉ S) :
    A i j = 0 := by
  by_contra hne
  exact hnot (h.mem_of_ne_zero hne)

/-- Every stored entry `(i, j) ∈ S` holds a valid Paillier ciphertext of `A i j`. -/
theorem IsSparseEncryption.cipher_mem_support {N : ℕ} [NeZero N] {m n : Type*}
    {S : Finset (m × n)} {C : Matrix m n (ZMod (N ^ 2))ˣ} {A : Matrix m n (ZMod N)}
    (h : IsSparseEncryption N S C A) {i : m} {j : n} (hij : (i, j) ∈ S) :
    C i j ∈ (ProbComp.eval (paillierEncrypt N (A i j))).support :=
  h.2 i j hij

/-! ### Fictitious Encrypted-Zero Edge Insertion -/

/-- Ciphertext matrix obtained by inserting fictitious edge ciphertexts `Z` at positions
`F : Finset (m × n)` while keeping existing ciphertexts `C` outside `F`
(Section 1, `paper.md:23-24`; Section 3, `paper.md:55`). -/
@[expose] def insertFictitiousEdges {N : ℕ} {m n : Type*} [DecidableEq m] [DecidableEq n]
    (F : Finset (m × n)) (C Z : Matrix m n (ZMod (N ^ 2))ˣ) : Matrix m n (ZMod (N ^ 2))ˣ :=
  fun i j ↦ if (i, j) ∈ F then Z i j else C i j

/-- Inserting fictitious edges encrypted as `0` on a set `F` disjoint from `S` preserves sparse
encryption validity for the exact same underlying plaintext matrix `A`
(Section 1, `paper.md:23-24`). -/
theorem isSparseEncryption_insertFictitiousEdges {N : ℕ} [NeZero N] {m n : Type*}
    [DecidableEq m] [DecidableEq n] {S F : Finset (m × n)}
    {C Z : Matrix m n (ZMod (N ^ 2))ˣ} {A : Matrix m n (ZMod N)}
    (hS : IsSparseEncryption N S C A) (hSF : Disjoint S F)
    (hZ : ∀ i j, (i, j) ∈ F → Z i j ∈ (ProbComp.eval (paillierEncrypt N 0)).support) :
    IsSparseEncryption N (S ∪ F) (insertFictitiousEdges F C Z) A := by
  refine ⟨fun i j hne ↦ Finset.mem_union_left F (hS.mem_of_ne_zero hne), fun i j hij ↦ ?_⟩
  rw [insertFictitiousEdges]
  by_cases hF : (i, j) ∈ F
  · simp only [hF, ↓reduceIte]
    have hnotS : (i, j) ∉ S := Finset.disjoint_right.mp hSF hF
    rw [hS.eq_zero_of_notMem hnotS]
    exact hZ i j hF
  · simp only [hF, ↓reduceIte]
    have hmemS : (i, j) ∈ S := (Finset.mem_union.mp hij).resolve_right hF
    exact hS.cipher_mem_support hmemS

/-- Sparse storage cardinality is bounded by dense matrix size `card m * card n`. -/
theorem sparse_storage_card_le_dense {m n : Type*} [Fintype m] [Fintype n]
    (S : Finset (m × n)) : S.card ≤ Fintype.card m * Fintype.card n := by
  simpa only [Fintype.card_prod] using S.card_le_univ

/-- Exact ciphertext count after inserting a disjoint set `F` of fictitious zero edges. -/
theorem sparse_storage_card_insertFictitiousEdges {m n : Type*} [DecidableEq m] [DecidableEq n]
    {S F : Finset (m × n)} (hSF : Disjoint S F) :
    (S ∪ F).card = S.card + F.card :=
  Finset.card_union_of_disjoint hSF

/-! ### Sparse Pseudo-Homomorphic MVM and MMM -/

/-- Sparse pseudo-homomorphic matrix-vector multiplication evaluating only over stored column
indices `sparseRowEntries S i` (Section 1, `paper.md:23-24`; Section 3.1, `paper.md:82`). -/
@[expose] def sparsePaillierMulVecLeft {N : ℕ} {m n : Type*} [DecidableEq m] [DecidableEq n]
    (S : Finset (m × n)) (C : Matrix m n (ZMod (N ^ 2))ˣ) (v : n → ℤ) :
    m → (ZMod (N ^ 2))ˣ :=
  fun i ↦ ∏ j ∈ sparseRowEntries S i, C i j ^ v j

/-- Support closure of `sparsePaillierMulVecLeft`: the sparse ciphertext product for row `i`
encrypts the exact full matrix-vector product entry `(A *ᵥ v) i`. -/
theorem sparsePaillierMulVecLeft_mem_support {N : ℕ} [NeZero N] {m n : Type*} [Fintype n]
    [DecidableEq m] [DecidableEq n] {S : Finset (m × n)} {C : Matrix m n (ZMod (N ^ 2))ˣ}
    {A : Matrix m n (ZMod N)} (hS : IsSparseEncryption N S C A) (v : n → ℤ) (i : m) :
    sparsePaillierMulVecLeft S C v i ∈
      (ProbComp.eval (paillierEncrypt N ((A *ᵥ fun j ↦ (v j : ZMod N)) i))).support := by
  have hsum : (A *ᵥ fun j ↦ (v j : ZMod N)) i =
      ∑ j ∈ sparseRowEntries S i, (v j : ZMod N) * A i j := by
    simp only [Matrix.mulVec, dotProduct]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_ |>.trans ?_
    · intro j _ hj
      have hnot : (i, j) ∉ S := fun h ↦ hj (mem_sparseRowEntries.mpr h)
      rw [hS.eq_zero_of_notMem hnot, mul_zero]
    · refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hsum, sparsePaillierMulVecLeft]
  exact paillier_prod_mem_support (sparseRowEntries S i) fun j hj ↦
    paillier_zpow_mem_support (hS.cipher_mem_support (mem_sparseRowEntries.mp hj)) (v j)

/-- Exactness of sparse pseudo-homomorphic MVM: decrypting `sparsePaillierMulVecLeft S C v`
recovers the full matrix-vector product `A *ᵥ v` in `m → ZMod N`. -/
theorem paillierDecrypt_sparseMulVecLeft {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    {m n : Type*} [Fintype n] [DecidableEq m] [DecidableEq n] {S : Finset (m × n)}
    {C : Matrix m n (ZMod (N ^ 2))ˣ} {A : Matrix m n (ZMod N)}
    (hS : IsSparseEncryption N S C A) (v : n → ℤ) :
    (fun i ↦ paillierDecrypt N N.totient (sparsePaillierMulVecLeft S C v i)) =
      A *ᵥ (fun j ↦ (v j : ZMod N)) := by
  funext i
  exact paillierDecrypt_of_mem_support hcop (sparsePaillierMulVecLeft_mem_support hS v i)

/-- Fictitious zero-edge insertion invariance for sparse MVM (Section 1, `paper.md:23-24`):
inserting encrypted-`0` fictitious edges on any disjoint set `F` has zero effect on the
decrypted matrix-vector product (even without assuming `Fintype n`). -/
theorem paillierDecrypt_sparseMulVecLeft_insertFictitiousEdges {N : ℕ} [NeZero N]
    (hcop : N.Coprime N.totient) {m n : Type*} [DecidableEq m] [DecidableEq n]
    {S F : Finset (m × n)} {C Z : Matrix m n (ZMod (N ^ 2))ˣ} {A : Matrix m n (ZMod N)}
    (hS : IsSparseEncryption N S C A) (hSF : Disjoint S F)
    (hZ : ∀ i j, (i, j) ∈ F → Z i j ∈ (ProbComp.eval (paillierEncrypt N 0)).support)
    (v : n → ℤ) :
    (fun i ↦ paillierDecrypt N N.totient
        (sparsePaillierMulVecLeft (S ∪ F) (insertFictitiousEdges F C Z) v i)) =
      (fun i ↦ paillierDecrypt N N.totient (sparsePaillierMulVecLeft S C v i)) := by
  funext i
  have hdisj := disjoint_sparseRowEntries hSF i
  have hsplit : sparsePaillierMulVecLeft (S ∪ F) (insertFictitiousEdges F C Z) v i =
      sparsePaillierMulVecLeft S C v i * ∏ j ∈ sparseRowEntries F i, Z i j ^ v j := by
    rw [sparsePaillierMulVecLeft, sparseRowEntries_union, Finset.prod_union hdisj,
      sparsePaillierMulVecLeft]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hnotF : (i, j) ∉ F := Finset.disjoint_left.mp hSF (mem_sparseRowEntries.mp hj)
      simp only [insertFictitiousEdges, hnotF, ↓reduceIte]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hmemF : (i, j) ∈ F := mem_sparseRowEntries.mp hj
      simp only [insertFictitiousEdges, hmemF, ↓reduceIte]
  have hSmem : sparsePaillierMulVecLeft S C v i ∈
      (ProbComp.eval (paillierEncrypt N
        (∑ j ∈ sparseRowEntries S i, (v j : ZMod N) * A i j))).support :=
    paillier_prod_mem_support (sparseRowEntries S i) fun j hj ↦
      paillier_zpow_mem_support (hS.cipher_mem_support (mem_sparseRowEntries.mp hj)) (v j)
  have hFmem : (∏ j ∈ sparseRowEntries F i, Z i j ^ v j) ∈
      (ProbComp.eval (paillierEncrypt N 0)).support := by
    have h0 : (∑ j ∈ sparseRowEntries F i, (v j : ZMod N) * (0 : ZMod N)) = 0 := by
      simp only [mul_zero, Finset.sum_const_zero]
    rw [← h0]
    exact paillier_prod_mem_support (sparseRowEntries F i) fun j hj ↦
      paillier_zpow_mem_support (hZ i j (mem_sparseRowEntries.mp hj)) (v j)
  rw [hsplit, paillierDecrypt_mul hcop hSmem hFmem, add_zero,
    paillierDecrypt_of_mem_support hcop hSmem]

/-- Sparse pseudo-homomorphic matrix-matrix multiplication evaluating only over stored entries
`sparseRowEntries S i`. -/
@[expose] def sparsePaillierMatMulLeft {N : ℕ} {m n p : Type*} [DecidableEq m] [DecidableEq n]
    (S : Finset (m × n)) (C : Matrix m n (ZMod (N ^ 2))ˣ) (B : Matrix n p ℤ) :
    Matrix m p (ZMod (N ^ 2))ˣ :=
  fun i k ↦ sparsePaillierMulVecLeft S C (fun j ↦ B j k) i

/-- Support closure of `sparsePaillierMatMulLeft`. -/
theorem sparsePaillierMatMulLeft_mem_support {N : ℕ} [NeZero N] {m n p : Type*} [Fintype n]
    [DecidableEq m] [DecidableEq n] {S : Finset (m × n)} {C : Matrix m n (ZMod (N ^ 2))ˣ}
    {A : Matrix m n (ZMod N)} (hS : IsSparseEncryption N S C A) (B : Matrix n p ℤ)
    (i : m) (k : p) :
    sparsePaillierMatMulLeft S C B i k ∈
      (ProbComp.eval (paillierEncrypt N ((A * B.map (Int.cast : ℤ → ZMod N)) i k))).support := by
  simpa only [sparsePaillierMatMulLeft, Matrix.mul_apply, Matrix.map_apply, Matrix.mulVec,
    dotProduct] using sparsePaillierMulVecLeft_mem_support hS (fun j ↦ B j k) i

/-- Exactness of sparse pseudo-homomorphic MMM. -/
theorem paillierDecrypt_sparseMatMulLeft {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    {m n p : Type*} [Fintype n] [DecidableEq m] [DecidableEq n] {S : Finset (m × n)}
    {C : Matrix m n (ZMod (N ^ 2))ˣ} {A : Matrix m n (ZMod N)}
    (hS : IsSparseEncryption N S C A) (B : Matrix n p ℤ) :
    (sparsePaillierMatMulLeft S C B).map (paillierDecrypt N N.totient) =
      A * B.map (Int.cast : ℤ → ZMod N) := by
  ext i k
  exact paillierDecrypt_of_mem_support hcop (sparsePaillierMatMulLeft_mem_support hS B i k)

/-- Fictitious zero-edge insertion invariance for sparse MMM (Section 1, `paper.md:23-24`). -/
theorem paillierDecrypt_sparseMatMulLeft_insertFictitiousEdges {N : ℕ} [NeZero N]
    (hcop : N.Coprime N.totient) {m n p : Type*} [DecidableEq m] [DecidableEq n]
    {S F : Finset (m × n)} {C Z : Matrix m n (ZMod (N ^ 2))ˣ} {A : Matrix m n (ZMod N)}
    (hS : IsSparseEncryption N S C A) (hSF : Disjoint S F)
    (hZ : ∀ i j, (i, j) ∈ F → Z i j ∈ (ProbComp.eval (paillierEncrypt N 0)).support)
    (B : Matrix n p ℤ) :
    (sparsePaillierMatMulLeft (S ∪ F) (insertFictitiousEdges F C Z) B).map
        (paillierDecrypt N N.totient) =
      (sparsePaillierMatMulLeft S C B).map (paillierDecrypt N N.totient) := by
  ext i k
  exact congrFun
    (paillierDecrypt_sparseMulVecLeft_insertFictitiousEdges hcop hS hSF hZ (fun j ↦ B j k)) i

/-! ### Decrypted Sparse Matrix, Eigenspace Invariance, and Outsourced Power Iteration -/

/-- Plaintext matrix recovered from a sparse cloud representation `(S, C)` by decrypting every
stored entry `(i, j) ∈ S` and assigning `0` to unstored entries. -/
@[expose] def decryptSparseMatrix (N : ℕ) {m n : Type*} [DecidableEq m] [DecidableEq n]
    (S : Finset (m × n)) (C : Matrix m n (ZMod (N ^ 2))ˣ) : Matrix m n (ZMod N) :=
  fun i j ↦ if (i, j) ∈ S then paillierDecrypt N N.totient (C i j) else 0

/-- Decrypting a valid sparse Paillier encryption `(S, C)` recovers the exact matrix `A`. -/
theorem decryptSparseMatrix_eq {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    {m n : Type*} [DecidableEq m] [DecidableEq n] {S : Finset (m × n)}
    {C : Matrix m n (ZMod (N ^ 2))ˣ} {A : Matrix m n (ZMod N)}
    (hS : IsSparseEncryption N S C A) :
    decryptSparseMatrix N S C = A := by
  ext i j
  rw [decryptSparseMatrix]
  by_cases hij : (i, j) ∈ S
  · simp only [hij, ↓reduceIte]
    exact paillierDecrypt_of_mem_support hcop (hS.cipher_mem_support hij)
  · simp only [hij, ↓reduceIte, hS.eq_zero_of_notMem hij]

/-- Fictitious zero-edge insertion leaves the decrypted graph matrix completely unchanged
(Section 1, `paper.md:23-24`). -/
theorem decryptSparseMatrix_insertFictitiousEdges {N : ℕ} [NeZero N]
    (hcop : N.Coprime N.totient) {m n : Type*} [DecidableEq m] [DecidableEq n]
    {S F : Finset (m × n)} {C Z : Matrix m n (ZMod (N ^ 2))ˣ} {A : Matrix m n (ZMod N)}
    (hS : IsSparseEncryption N S C A) (hSF : Disjoint S F)
    (hZ : ∀ i j, (i, j) ∈ F → Z i j ∈ (ProbComp.eval (paillierEncrypt N 0)).support) :
    decryptSparseMatrix N (S ∪ F) (insertFictitiousEdges F C Z) = decryptSparseMatrix N S C := by
  rw [decryptSparseMatrix_eq hcop (isSparseEncryption_insertFictitiousEdges hS hSF hZ),
    decryptSparseMatrix_eq hcop hS]

/-- Eigenspace invariance under fictitious zero-edge insertion: the linear endomorphism
`Matrix.toLin'` of the decrypted graph matrix has identical eigenspaces before and after inserting
encrypted-`0` fictitious edges (Section 1, `paper.md:23-24`). -/
theorem eigenspace_decryptSparseMatrix_insertFictitiousEdges {N : ℕ} [NeZero N]
    (hcop : N.Coprime N.totient) {n : Type*} [Fintype n] [DecidableEq n]
    {S F : Finset (n × n)} {C Z : Matrix n n (ZMod (N ^ 2))ˣ} {A : Matrix n n (ZMod N)}
    (hS : IsSparseEncryption N S C A) (hSF : Disjoint S F)
    (hZ : ∀ i j, (i, j) ∈ F → Z i j ∈ (ProbComp.eval (paillierEncrypt N 0)).support)
    (μ : ZMod N) :
    Module.End.eigenspace (Matrix.toLin' (decryptSparseMatrix N (S ∪ F)
        (insertFictitiousEdges F C Z))) μ =
      Module.End.eigenspace (Matrix.toLin' (decryptSparseMatrix N S C)) μ := by
  rw [decryptSparseMatrix_insertFictitiousEdges hcop hS hSF hZ]

/-- Eigenvalue invariance under fictitious zero-edge insertion (Section 1, `paper.md:23-24`). -/
theorem hasEigenvalue_decryptSparseMatrix_insertFictitiousEdges {N : ℕ} [NeZero N]
    (hcop : N.Coprime N.totient) {n : Type*} [Fintype n] [DecidableEq n]
    {S F : Finset (n × n)} {C Z : Matrix n n (ZMod (N ^ 2))ˣ} {A : Matrix n n (ZMod N)}
    (hS : IsSparseEncryption N S C A) (hSF : Disjoint S F)
    (hZ : ∀ i j, (i, j) ∈ F → Z i j ∈ (ProbComp.eval (paillierEncrypt N 0)).support)
    (μ : ZMod N) :
    Module.End.HasEigenvalue (Matrix.toLin' (decryptSparseMatrix N (S ∪ F)
        (insertFictitiousEdges F C Z))) μ ↔
      Module.End.HasEigenvalue (Matrix.toLin' (decryptSparseMatrix N S C)) μ := by
  rw [decryptSparseMatrix_insertFictitiousEdges hcop hS hSF hZ]

/-- Eigenvector action recovery: if `v : n → ℤ` casts to an eigenvector of `A` with eigenvalue
`μ`, then decrypting one outsourced sparse MVM step recovers `μ • v`. -/
theorem paillierDecrypt_sparseMulVecLeft_eigenvector {N : ℕ} [NeZero N]
    (hcop : N.Coprime N.totient) {n : Type*} [Fintype n] [DecidableEq n]
    {S : Finset (n × n)} {C : Matrix n n (ZMod (N ^ 2))ˣ} {A : Matrix n n (ZMod N)}
    (hS : IsSparseEncryption N S C A) {v : n → ℤ} {μ : ZMod N}
    (heig : A *ᵥ (fun j ↦ (v j : ZMod N)) = μ • (fun j ↦ (v j : ZMod N))) :
    (fun i ↦ paillierDecrypt N N.totient (sparsePaillierMulVecLeft S C v i)) =
      μ • (fun j ↦ (v j : ZMod N)) := by
  rw [paillierDecrypt_sparseMulVecLeft hcop hS v, heig]

/-- `k`-round interactive client-cloud outsourced power iteration: at each step the cloud executes
`sparsePaillierMulVecLeft S C` on the lifted integer vector and the client decrypts via
`paillierDecrypt`. -/
@[expose] def outsourcedPowerIter (N : ℕ) [NeZero N] {n : Type*} [DecidableEq n]
    (S : Finset (n × n)) (C : Matrix n n (ZMod (N ^ 2))ˣ) :
    ℕ → (n → ZMod N) → (n → ZMod N)
  | 0, v => v
  | k + 1, v =>
      let prev := outsourcedPowerIter N S C k v
      fun i ↦ paillierDecrypt N N.totient
        (sparsePaillierMulVecLeft S C (fun j ↦ ((prev j).val : ℤ)) i)

/-- Exactness of `k`-round outsourced sparse power iteration: `outsourcedPowerIter N S C k v`
equals `(A ^ k) *ᵥ v` in `n → ZMod N`. -/
theorem outsourcedPowerIter_eq_pow_mulVec {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    {n : Type*} [Fintype n] [DecidableEq n] {S : Finset (n × n)}
    {C : Matrix n n (ZMod (N ^ 2))ˣ} {A : Matrix n n (ZMod N)}
    (hS : IsSparseEncryption N S C A) (k : ℕ) (v : n → ZMod N) :
    outsourcedPowerIter N S C k v = (A ^ k) *ᵥ v := by
  induction k with
  | zero =>
    simp only [outsourcedPowerIter, pow_zero, Matrix.one_mulVec]
  | succ k ih =>
    have hcast : (fun j ↦ (((outsourcedPowerIter N S C k v j).val : ℤ) : ZMod N)) =
        outsourcedPowerIter N S C k v := by
      funext j
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
    calc
      outsourcedPowerIter N S C (k + 1) v
          = A *ᵥ (fun j ↦ (((outsourcedPowerIter N S C k v j).val : ℤ) : ZMod N)) :=
            paillierDecrypt_sparseMulVecLeft hcop hS _
      _ = A *ᵥ ((A ^ k) *ᵥ v) := by rw [hcast, ih]
      _ = (A * A ^ k) *ᵥ v := Matrix.mulVec_mulVec v A (A ^ k)
      _ = (A ^ (k + 1)) *ᵥ v := by rw [pow_succ']

/-- Fictitious zero-edge insertion invariance across all `k` rounds of outsourced sparse power
iteration (Section 1, `paper.md:23-24`). -/
theorem outsourcedPowerIter_insertFictitiousEdges {N : ℕ} [NeZero N]
    (hcop : N.Coprime N.totient) {n : Type*} [DecidableEq n]
    {S F : Finset (n × n)} {C Z : Matrix n n (ZMod (N ^ 2))ˣ} {A : Matrix n n (ZMod N)}
    (hS : IsSparseEncryption N S C A) (hSF : Disjoint S F)
    (hZ : ∀ i j, (i, j) ∈ F → Z i j ∈ (ProbComp.eval (paillierEncrypt N 0)).support)
    (k : ℕ) (v : n → ZMod N) :
    outsourcedPowerIter N (S ∪ F) (insertFictitiousEdges F C Z) k v =
      outsourcedPowerIter N S C k v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [outsourcedPowerIter, ih]
    exact paillierDecrypt_sparseMulVecLeft_insertFictitiousEdges hcop hS hSF hZ _

end Papers.arxiv_2304_10833
