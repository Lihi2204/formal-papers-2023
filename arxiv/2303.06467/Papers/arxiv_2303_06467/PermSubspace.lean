module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amrita Mandal, Bibhas Adhikari, "A
   characterization of orthogonal permutative matrices of order 4", arXiv:2303.06467v1,
   https://arxiv.org/abs/2303.06467v1, DOI: https://doi.org/10.1016/j.laa.2022.08.032. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06467.Defs
public import PaperLib.LinearAlgebra.Matrix.Permutative.Grover

/-!
# Hadamard Matrix, Permutation Basis, Direct-Sum Subspaces, and Block Sums of Order 4

Normalized `4 × 4` Hadamard matrix, the six-fold Hadamard-orthogonal partition of `S_4`, the
10-element permutation basis `ℬ = ⋃_{k=1}^5 ℬ_k` of `Matrix.permSpan (Fin 4) R`, explicit matrix
parametrizations and direct-sum decomposition `⨁_{k=1}^5 L_k = permSpan (Fin 4) R`, `(1, 3)` and
`(2, 2)` block direct sums, and the exceptional orthogonal classes of order `4` for Mandal and
Adhikari, *A characterization of orthogonal permutative matrices of order 4* (`arXiv:2303.06467`),
all proved under standard Lean axioms.

## Main declarations

- Normalized `4 × 4` Hadamard matrix:
  `hadamardFour`, `hadamardFour_def`, `hadamardFour_eq`, `hadamardFour_transpose`,
  `hadamardFour_mul_self`, `hadamardFour_mem_orthogonalGroup`.
- Six-fold Hadamard-orthogonal partition of `Equiv.Perm (Fin 4)`:
  `permPartitionSix`, `card_permPartitionSix`, `biUnion_permPartitionSix`,
  `pairwise_disjoint_finset_permPartitionSix`, `pairwise_disjoint_permPartitionSix`.
- Ten-element basis `ℬ` and direct-sum subspaces `L_1, …, L_5`:
  `permBasisSetB`, `permBasisB`, `permSubspaceL`, `mem_permSubspaceL_zero_iff`–
  `mem_permSubspaceL_four_iff`, `mem_permSubspaceL_zero_iff_eq_of`–
  `mem_permSubspaceL_four_iff_eq_of`, `linearIndependent_permBasisB`,
  `linearIndependent_permBasisSetB`, `mem_permSpan_fin_four_iff`, `span_permBasisB`,
  `iSup_permSubspaceL`, `iSupIndep_permSubspaceL`, `permSpanFourBasis`, `permSubspaceLBasis`,
  `finrank_permSpan_four`, `finrank_permSubspaceL`.
- Block direct sums and exceptional orthogonal classes:
  `blockOneThree`, `blockOneThree_def`, `blockOneThree_eq_of`, `blockTwoTwo`, `blockTwoTwo_def`,
  `blockTwoTwo_eq_of`, `opmClassC₁`, `opmClassC₁_def`, `opmClassC₂`, `opmClassC₂_def`,
  `opmClassCBar₁`, `opmClassCBar₁_def`, `opmClassCBar₂`, `opmClassCBar₂_def`,
  `conclusionMatrixM`, `conclusionMatrixM_def`, `conclusionMatrixM_eq_of`.

## Source correspondence

Corresponds to `main.tex`, Section 3 and Conclusion:
- `\label{hadamard}`: `hadamardFour`, `hadamardFour_transpose`, `hadamardFour_mul_self`,
  `hadamardFour_mem_orthogonalGroup`.
- `\label{lemma:6 Lsum}`: `permPartitionSix`, `biUnion_permPartitionSix`,
  `pairwise_disjoint_permPartitionSix`.
- Basis `ℬ` and direct-sum decomposition `\oplus_{k=1}^5 \mathsf{L}_k = \mathsf{L}` (L711–722):
  `permBasisSetB`, `permBasisB`, `permSubspaceL`, `linearIndependent_permBasisB`,
  `span_permBasisB`, `iSup_permSubspaceL`, `iSupIndep_permSubspaceL`, `finrank_permSpan_four`.
- `\label{theorem:L_i+L_j}`, `\label{theorem:L_i+L_j+L_k}`, Conclusion:
  `blockOneThree`, `blockTwoTwo`, `opmClassC₁`, `opmClassC₂`, `opmClassCBar₁`, `opmClassCBar₂`,
  `conclusionMatrixM`.
-/

public section

namespace Papers.arxiv_2303_06467

open Matrix

/-! ### 1. Normalized `4 × 4` Hadamard matrix -/

section HadamardFour

/-- Normalized `4 × 4` Hadamard matrix `H = 2⁻¹ • [[1, 1, 1, 1], …]`. -/
def hadamardFour (K : Type*) [DivisionRing K] : Matrix (Fin 4) (Fin 4) K :=
  (2 : K)⁻¹ • Matrix.of ![![1, 1, 1, 1], ![1, -1, 1, -1], ![1, 1, -1, -1], ![1, -1, -1, 1]]

theorem hadamardFour_def (K : Type*) [DivisionRing K] :
    hadamardFour K =
      (2 : K)⁻¹ •
        Matrix.of ![![1, 1, 1, 1], ![1, -1, 1, -1], ![1, 1, -1, -1], ![1, -1, -1, 1]] := by
  rfl

/-- Explicit `4 × 4` entry formula for `hadamardFour K`. -/
theorem hadamardFour_eq (K : Type*) [DivisionRing K] :
    hadamardFour K = Matrix.of
      ![![(2 : K)⁻¹, (2 : K)⁻¹, (2 : K)⁻¹, (2 : K)⁻¹],
        ![(2 : K)⁻¹, -(2 : K)⁻¹, (2 : K)⁻¹, -(2 : K)⁻¹],
        ![(2 : K)⁻¹, (2 : K)⁻¹, -(2 : K)⁻¹, -(2 : K)⁻¹],
        ![(2 : K)⁻¹, -(2 : K)⁻¹, -(2 : K)⁻¹, (2 : K)⁻¹]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hadamardFour]

/-- `hadamardFour` is symmetric. -/
@[simp]
theorem hadamardFour_transpose {K : Type*} [DivisionRing K] :
    (hadamardFour K)ᵀ = hadamardFour K := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hadamardFour]

/-- `hadamardFour` is involutive over any field of characteristic not `2`. -/
theorem hadamardFour_mul_self {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    hadamardFour K * hadamardFour K = 1 := by
  ext i j
  rw [hadamardFour, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.smul_apply,
    Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp <;>
    · field_simp [h2]; ring

/-- `hadamardFour` belongs to `Matrix.orthogonalGroup (Fin 4) K` whenever `(2 : K) ≠ 0`. -/
theorem hadamardFour_mem_orthogonalGroup {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    hadamardFour K ∈ Matrix.orthogonalGroup (Fin 4) K := by
  rw [mem_orthogonalGroup_iff, hadamardFour_transpose, hadamardFour_mul_self h2]

end HadamardFour

/-! ### 2. Six-fold Hadamard-orthogonal partition and five-subspace basis `ℬ` -/

section PermPartitionsAndSubspaces

private def toTuple4 (σ : Equiv.Perm (Fin 4)) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  (σ 0, σ 1, σ 2, σ 3)

private lemma toTuple4_injective : Function.Injective toTuple4 := by
  intro σ τ h
  simp only [toTuple4, Prod.mk.injEq] at h
  refine Equiv.ext fun i ↦ ?_
  fin_cases i <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2]

private lemma pairwise_insert_graph_disjoint (a : Equiv.Perm (Fin 4))
    (s : Set (Equiv.Perm (Fin 4))) :
    (insert a s).Pairwise (fun σ τ ↦ ∀ i : Fin 4, σ i ≠ τ i) ↔
      s.Pairwise (fun σ τ ↦ ∀ i : Fin 4, σ i ≠ τ i) ∧
        ∀ b ∈ s, a ≠ b → ∀ i : Fin 4, a i ≠ b i := by
  have : Std.Symm (fun (σ τ : Equiv.Perm (Fin 4)) ↦ ∀ i : Fin 4, σ i ≠ τ i) :=
    ⟨fun _ _ h i ↦ (h i).symm⟩
  exact Set.pairwise_insert_of_symm

private lemma pairwise_quad {a b c d : Equiv.Perm (Fin 4)}
    (h1 : ∀ i, a i ≠ b i) (h2 : ∀ i, a i ≠ c i) (h3 : ∀ i, a i ≠ d i)
    (h4 : ∀ i, b i ≠ c i) (h5 : ∀ i, b i ≠ d i) (h6 : ∀ i, c i ≠ d i) :
    (({a, b, c, d} : Finset (Equiv.Perm (Fin 4))) : Set (Equiv.Perm (Fin 4))).Pairwise
      fun σ τ ↦ ∀ i : Fin 4, σ i ≠ τ i := by
  simp only [Finset.coe_insert, Finset.coe_singleton, pairwise_insert_graph_disjoint,
    Set.pairwise_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq]
  tauto

private lemma pairwise_pair {a b : Equiv.Perm (Fin 4)} (h : ∀ i, a i ≠ b i) :
    (({a, b} : Finset (Equiv.Perm (Fin 4))) : Set (Equiv.Perm (Fin 4))).Pairwise
      fun σ τ ↦ ∀ i : Fin 4, σ i ≠ τ i := by
  simp only [Finset.coe_insert, Finset.coe_singleton, pairwise_insert_graph_disjoint,
    Set.pairwise_singleton, Set.mem_singleton_iff, forall_eq]
  exact ⟨trivial, fun _ ↦ h⟩

private lemma finset_eq_of_image_toTuple4_eq {s t : Finset (Equiv.Perm (Fin 4))}
    (h : s.image toTuple4 = t.image toTuple4) : s = t := by
  ext σ
  have hmem : toTuple4 σ ∈ s.image toTuple4 ↔ toTuple4 σ ∈ t.image toTuple4 := by rw [h]
  simpa [Finset.mem_image, toTuple4_injective.eq_iff] using hmem

private lemma notMem_of_toTuple4_notMem {σ : Equiv.Perm (Fin 4)}
    {s : Finset (Equiv.Perm (Fin 4))} (h : toTuple4 σ ∉ s.image toTuple4) : σ ∉ s :=
  fun hσ ↦ h (Finset.mem_image_of_mem toTuple4 hσ)

private def partitionTupleSix : Fin 6 → Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4)
  | 0 => {(0, 1, 2, 3), (1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0)}
  | 1 => {(0, 2, 1, 3), (1, 3, 2, 0), (2, 0, 3, 1), (3, 1, 0, 2)}
  | 2 => {(0, 3, 2, 1), (1, 2, 0, 3), (2, 1, 3, 0), (3, 0, 1, 2)}
  | 3 => {(0, 1, 3, 2), (1, 0, 2, 3), (2, 3, 1, 0), (3, 2, 0, 1)}
  | 4 => {(3, 1, 2, 0), (1, 3, 0, 2), (2, 0, 1, 3), (0, 2, 3, 1)}
  | 5 => {(2, 1, 0, 3), (1, 2, 3, 0), (3, 0, 2, 1), (0, 3, 1, 2)}

/-- Six-fold partition `S̃_1, …, S̃_6` of `Equiv.Perm (Fin 4)` into pairwise Hadamard-orthogonal
quadruples (`0, …, 5 ↦ S̃_1, …, S̃_6`). -/
def permPartitionSix : Fin 6 → Finset (Equiv.Perm (Fin 4))
  | 0 => {1, permFour12_34, permFour13_24, permFour14_23}
  | 1 => {permFour23, permFour124, permFour1342, permFour143}
  | 2 => {permFour24, permFour123, permFour134, permFour1432}
  | 3 => {permFour34, permFour12, permFour1324, permFour1423}
  | 4 => {permFour14, permFour1243, permFour132, permFour234}
  | 5 => {permFour13, permFour1234, permFour142, permFour243}

@[simp, grind =] theorem permPartitionSix_zero :
    permPartitionSix 0 = {1, permFour12_34, permFour13_24, permFour14_23} := by rfl
@[simp, grind =] theorem permPartitionSix_one :
    permPartitionSix 1 = {permFour23, permFour124, permFour1342, permFour143} := by rfl
@[simp, grind =] theorem permPartitionSix_two :
    permPartitionSix 2 = {permFour24, permFour123, permFour134, permFour1432} := by rfl
@[simp, grind =] theorem permPartitionSix_three :
    permPartitionSix 3 = {permFour34, permFour12, permFour1324, permFour1423} := by rfl
@[simp, grind =] theorem permPartitionSix_four :
    permPartitionSix 4 = {permFour14, permFour1243, permFour132, permFour234} := by rfl
@[simp, grind =] theorem permPartitionSix_five :
    permPartitionSix 5 = {permFour13, permFour1234, permFour142, permFour243} := by rfl

private lemma image_toTuple4_permPartitionSix (k : Fin 6) :
    (permPartitionSix k).image toTuple4 = partitionTupleSix k := by
  fin_cases k <;> simp [toTuple4, partitionTupleSix]

@[simp]
theorem card_permPartitionSix (k : Fin 6) : (permPartitionSix k).card = 4 := by
  rw [← Finset.card_image_of_injective _ toTuple4_injective, image_toTuple4_permPartitionSix]
  revert k
  decide

/-- The six quadruples `permPartitionSix k` are pairwise disjoint as finite sets. -/
theorem pairwise_disjoint_finset_permPartitionSix :
    Pairwise fun i j ↦ Disjoint (permPartitionSix i) (permPartitionSix j) := by
  have htuple : ∀ i j : Fin 6, i ≠ j → Disjoint (partitionTupleSix i) (partitionTupleSix j) := by
    decide
  intro i j hij
  exact (Finset.disjoint_image toTuple4_injective).mp <| by
    rw [image_toTuple4_permPartitionSix, image_toTuple4_permPartitionSix]
    exact htuple i j hij

/-- The six quadruples `permPartitionSix 0, …, permPartitionSix 5` cover `Equiv.Perm (Fin 4)`. -/
theorem biUnion_permPartitionSix :
    Finset.univ.biUnion permPartitionSix = (Finset.univ : Finset (Equiv.Perm (Fin 4))) := by
  apply Finset.eq_univ_of_card
  have hpd : ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint permPartitionSix :=
    fun _ _ _ _ hij ↦ pairwise_disjoint_finset_permPartitionSix hij
  rw [Finset.card_biUnion hpd, Fintype.card_perm]
  simp only [card_permPartitionSix, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  decide

/-- Each quadruple `permPartitionSix k` consists of permutations with pairwise disjoint graphs. -/
theorem pairwise_disjoint_permPartitionSix (k : Fin 6) :
    ((permPartitionSix k : Set (Equiv.Perm (Fin 4)))).Pairwise
      fun σ τ ↦ ∀ i : Fin 4, σ i ≠ τ i := by
  fin_cases k <;>
    refine pairwise_quad ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intro i <;> fin_cases i <;> simp

private def basisTupleFive : Fin 5 → Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4)
  | 0 => {(1, 0, 2, 3), (0, 1, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0)}
  | 1 => {(0, 3, 2, 1), (1, 0, 3, 2)}
  | 2 => {(1, 3, 2, 0), (0, 2, 3, 1)}
  | 3 => {(1, 2, 0, 3)}
  | 4 => {(0, 2, 1, 3)}

/-- Five pairwise Hadamard-orthogonal generating sets `ℬ_1, …, ℬ_5` (`0, …, 4 ↦ ℬ_1, …, ℬ_5`). -/
def permBasisSetB : Fin 5 → Finset (Equiv.Perm (Fin 4))
  | 0 => {permFour12, permFour34, permFour13_24, permFour14_23}
  | 1 => {permFour24, permFour12_34}
  | 2 => {permFour124, permFour234}
  | 3 => {permFour123}
  | 4 => {permFour23}

@[simp, grind =] theorem permBasisSetB_zero :
    permBasisSetB 0 = {permFour12, permFour34, permFour13_24, permFour14_23} := by rfl
@[simp, grind =] theorem permBasisSetB_one :
    permBasisSetB 1 = {permFour24, permFour12_34} := by rfl
@[simp, grind =] theorem permBasisSetB_two :
    permBasisSetB 2 = {permFour124, permFour234} := by rfl
@[simp, grind =] theorem permBasisSetB_three :
    permBasisSetB 3 = {permFour123} := by rfl
@[simp, grind =] theorem permBasisSetB_four :
    permBasisSetB 4 = {permFour23} := by rfl

private lemma image_toTuple4_permBasisSetB (k : Fin 5) :
    (permBasisSetB k).image toTuple4 = basisTupleFive k := by
  fin_cases k <;> simp [toTuple4, basisTupleFive]

private lemma card_permBasisSetB_eq_tuple (k : Fin 5) :
    (permBasisSetB k).card = (basisTupleFive k).card := by
  rw [← Finset.card_image_of_injective _ toTuple4_injective, image_toTuple4_permBasisSetB]

theorem card_permBasisSetB_zero : (permBasisSetB 0).card = 4 := by
  rw [card_permBasisSetB_eq_tuple]; decide

theorem card_permBasisSetB_one : (permBasisSetB 1).card = 2 := by
  rw [card_permBasisSetB_eq_tuple]; decide

theorem card_permBasisSetB_two : (permBasisSetB 2).card = 2 := by
  rw [card_permBasisSetB_eq_tuple]; decide

theorem card_permBasisSetB_three : (permBasisSetB 3).card = 1 := by rfl

theorem card_permBasisSetB_four : (permBasisSetB 4).card = 1 := by rfl

/-- The five generating sets `permBasisSetB k` are pairwise disjoint as finite sets. -/
theorem pairwise_disjoint_finset_permBasisSetB :
    Pairwise fun i j ↦ Disjoint (permBasisSetB i) (permBasisSetB j) := by
  have htuple : ∀ i j : Fin 5, i ≠ j → Disjoint (basisTupleFive i) (basisTupleFive j) := by
    decide
  intro i j hij
  exact (Finset.disjoint_image toTuple4_injective).mp <| by
    rw [image_toTuple4_permBasisSetB, image_toTuple4_permBasisSetB]
    exact htuple i j hij

/-- The 10-element permutation basis index set `ℬ = ⋃_{k=1}^5 ℬ_k`. -/
def permBasisB : Finset (Equiv.Perm (Fin 4)) :=
  Finset.univ.biUnion permBasisSetB

theorem permBasisB_def : permBasisB = Finset.univ.biUnion permBasisSetB := by rfl

/-- Explicit 10-element enumeration of `permBasisB`. -/
theorem permBasisB_eq :
    permBasisB = {permFour12, permFour34, permFour13_24, permFour14_23,
      permFour24, permFour12_34, permFour124, permFour234, permFour123, permFour23} := by
  apply finset_eq_of_image_toTuple4_eq
  have hlhs : permBasisB.image toTuple4 = Finset.univ.biUnion basisTupleFive := by
    rw [permBasisB_def, Finset.biUnion_image]
    exact Finset.biUnion_congr rfl fun k _ ↦ image_toTuple4_permBasisSetB k
  have hrhs : ({permFour12, permFour34, permFour13_24, permFour14_23,
      permFour24, permFour12_34, permFour124, permFour234, permFour123, permFour23} :
        Finset (Equiv.Perm (Fin 4))).image toTuple4 =
      {(1, 0, 2, 3), (0, 1, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0),
        (0, 3, 2, 1), (1, 0, 3, 2), (1, 3, 2, 0), (0, 2, 3, 1),
        (1, 2, 0, 3), (0, 2, 1, 3)} := by
    simp [toTuple4]
  rw [hlhs, hrhs]
  decide

@[simp]
theorem card_permBasisB : permBasisB.card = 10 := by
  rw [← Finset.card_image_of_injective _ toTuple4_injective, permBasisB_eq]
  simp [toTuple4]

theorem subset_permBasisB (k : Fin 5) : permBasisSetB k ⊆ permBasisB := by
  rw [permBasisB_def]
  exact Finset.subset_biUnion_of_mem permBasisSetB (Finset.mem_univ k)

/-- Expansion of any finite sum over the 10-element basis index set `permBasisB`. -/
theorem sum_permBasisB {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 4) → M) :
    ∑ σ ∈ permBasisB, f σ =
      f permFour12 + f permFour34 + f permFour13_24 + f permFour14_23 +
        f permFour24 + f permFour12_34 + f permFour124 + f permFour234 +
        f permFour123 + f permFour23 := by
  have h1 : permFour12 ∉ ({permFour34, permFour13_24, permFour14_23, permFour24, permFour12_34,
      permFour124, permFour234, permFour123, permFour23} : Finset (Equiv.Perm (Fin 4))) :=
    notMem_of_toTuple4_notMem (by simp [toTuple4])
  have h2 : permFour34 ∉ ({permFour13_24, permFour14_23, permFour24, permFour12_34,
      permFour124, permFour234, permFour123, permFour23} : Finset (Equiv.Perm (Fin 4))) :=
    notMem_of_toTuple4_notMem (by simp [toTuple4])
  have h3 : permFour13_24 ∉ ({permFour14_23, permFour24, permFour12_34,
      permFour124, permFour234, permFour123, permFour23} : Finset (Equiv.Perm (Fin 4))) :=
    notMem_of_toTuple4_notMem (by simp [toTuple4])
  have h4 : permFour14_23 ∉ ({permFour24, permFour12_34,
      permFour124, permFour234, permFour123, permFour23} : Finset (Equiv.Perm (Fin 4))) :=
    notMem_of_toTuple4_notMem (by simp [toTuple4])
  have h5 : permFour24 ∉ ({permFour12_34, permFour124, permFour234, permFour123,
      permFour23} : Finset (Equiv.Perm (Fin 4))) :=
    notMem_of_toTuple4_notMem (by simp [toTuple4])
  have h6 : permFour12_34 ∉ ({permFour124, permFour234, permFour123,
      permFour23} : Finset (Equiv.Perm (Fin 4))) :=
    notMem_of_toTuple4_notMem (by simp [toTuple4])
  have h7 : permFour124 ∉ ({permFour234, permFour123,
      permFour23} : Finset (Equiv.Perm (Fin 4))) :=
    notMem_of_toTuple4_notMem (by simp [toTuple4])
  have h8 : permFour234 ∉ ({permFour123, permFour23} : Finset (Equiv.Perm (Fin 4))) :=
    notMem_of_toTuple4_notMem (by simp [toTuple4])
  have h9 : permFour123 ∉ ({permFour23} : Finset (Equiv.Perm (Fin 4))) :=
    notMem_of_toTuple4_notMem (by simp [toTuple4])
  rw [permBasisB_eq, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_insert h6, Finset.sum_insert h7,
    Finset.sum_insert h8, Finset.sum_insert h9, Finset.sum_singleton]
  simp only [add_assoc]

/-- Each generating set `permBasisSetB k` has pairwise disjoint permutation graphs. -/
theorem pairwise_disjoint_permBasisSetB (k : Fin 5) :
    ((permBasisSetB k : Set (Equiv.Perm (Fin 4)))).Pairwise
      fun σ τ ↦ ∀ i : Fin 4, σ i ≠ τ i := by
  fin_cases k
  · refine pairwise_quad ?_ ?_ ?_ ?_ ?_ ?_ <;> intro i <;> fin_cases i <;> simp
  · refine pairwise_pair fun i ↦ ?_; fin_cases i <;> simp
  · refine pairwise_pair fun i ↦ ?_; fin_cases i <;> simp
  · simp
  · simp

/-- The five subspaces `L_1, …, L_5` (`0, …, 4`) spanned by the permutation matrices in
`permBasisSetB k`. -/
def permSubspaceL (R : Type*) [Semiring R] (k : Fin 5) :
    Submodule R (Matrix (Fin 4) (Fin 4) R) :=
  Submodule.span R
    ((fun σ : Equiv.Perm (Fin 4) ↦ σ.permMatrix R) '' (permBasisSetB k : Set (Equiv.Perm (Fin 4))))

theorem permSubspaceL_def (R : Type*) [Semiring R] (k : Fin 5) :
    permSubspaceL R k =
      Submodule.span R ((fun σ : Equiv.Perm (Fin 4) ↦ σ.permMatrix R) ''
        (permBasisSetB k : Set (Equiv.Perm (Fin 4)))) := by
  rfl

/-- Every subspace `permSubspaceL R k` is contained in `Matrix.permSpan (Fin 4) R`. -/
theorem permSubspaceL_le_permSpan (R : Type*) [Semiring R] (k : Fin 5) :
    permSubspaceL R k ≤ permSpan (Fin 4) R := by
  rw [permSubspaceL_def, Submodule.span_le]
  rintro _ ⟨σ, _, rfl⟩
  exact permMatrix_mem_permSpan σ

/-- Every matrix in `permSubspaceL R k` is permutative. -/
theorem isPermutative_of_mem_permSubspaceL {R : Type*} [Semiring R] {k : Fin 5}
    {A : Matrix (Fin 4) (Fin 4) R} (hA : A ∈ permSubspaceL R k) :
    A.IsPermutative := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim A 0]
    exact IsPermutative.zero
  · rw [permSubspaceL_def] at hA
    refine isPermutative_of_mem_span_pairwiseHadamardOrthogonal ?_ ?_ hA
    · rintro _ ⟨σ, _, rfl⟩; exact ⟨σ, rfl⟩
    · exact (isPairwiseHadamardOrthogonal_image_permMatrix_iff _).mpr
        (pairwise_disjoint_permBasisSetB k)

end PermPartitionsAndSubspaces

/-! ### 3. Parametric matrix characterizations, linear independence, and direct-sum structure -/

section BasisAndDirectSum

private lemma smul_permMatrix_apply {R : Type*} [Semiring R]
    (c : R) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    (c • σ.permMatrix R) i j = if σ i = j then c else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

/-- Explicit `4 × 4` matrix form of a linear combination in `L_1` (`permSubspaceL R 0`). -/
theorem permSubspaceL_zero_linComb_eq {R : Type*} [Semiring R] (a₁ a₂ a₃ a₄ : R) :
    a₁ • permFour12.permMatrix R + a₂ • permFour34.permMatrix R +
        a₃ • permFour13_24.permMatrix R + a₄ • permFour14_23.permMatrix R =
      Matrix.of ![![a₂, a₁, a₃, a₄], ![a₁, a₂, a₄, a₃],
        ![a₃, a₄, a₁, a₂], ![a₄, a₃, a₂, a₁]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit `4 × 4` matrix form of a linear combination in `L_2` (`permSubspaceL R 1`). -/
theorem permSubspaceL_one_linComb_eq {R : Type*} [Semiring R] (b₁ b₂ : R) :
    b₁ • permFour24.permMatrix R + b₂ • permFour12_34.permMatrix R =
      Matrix.of ![![b₁, b₂, 0, 0], ![b₂, 0, 0, b₁],
        ![0, 0, b₁, b₂], ![0, b₁, b₂, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit `4 × 4` matrix form of a linear combination in `L_3` (`permSubspaceL R 2`). -/
theorem permSubspaceL_two_linComb_eq {R : Type*} [Semiring R] (c₁ c₂ : R) :
    c₁ • permFour124.permMatrix R + c₂ • permFour234.permMatrix R =
      Matrix.of ![![c₂, c₁, 0, 0], ![0, 0, c₂, c₁],
        ![0, 0, c₁, c₂], ![c₁, c₂, 0, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit `4 × 4` matrix form of a scalar multiple in `L_4` (`permSubspaceL R 3`). -/
theorem permSubspaceL_three_linComb_eq {R : Type*} [Semiring R] (d : R) :
    d • permFour123.permMatrix R =
      Matrix.of ![![0, d, 0, 0], ![0, 0, d, 0], ![d, 0, 0, 0], ![0, 0, 0, d]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit `4 × 4` matrix form of a scalar multiple in `L_5` (`permSubspaceL R 4`). -/
theorem permSubspaceL_four_linComb_eq {R : Type*} [Semiring R] (e : R) :
    e • permFour23.permMatrix R =
      Matrix.of ![![e, 0, 0, 0], ![0, 0, e, 0], ![0, e, 0, 0], ![0, 0, 0, e]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Generator characterization of `permSubspaceL R 0` (`L_1`). -/
theorem mem_permSubspaceL_zero_iff {R : Type*} [Semiring R] {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ permSubspaceL R 0 ↔ ∃ a₁ a₂ a₃ a₄ : R,
      A = a₁ • permFour12.permMatrix R + a₂ • permFour34.permMatrix R +
        a₃ • permFour13_24.permMatrix R + a₄ • permFour14_23.permMatrix R := by
  rw [permSubspaceL_def, permBasisSetB_zero]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
    Submodule.mem_span_insert, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a₁, _, ⟨a₂, _, ⟨a₃, _, ⟨a₄, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨a₁, a₂, a₃, a₄, by simp [add_assoc]⟩
  · rintro ⟨a₁, a₂, a₃, a₄, rfl⟩
    exact ⟨a₁, _, ⟨a₂, _, ⟨a₃, _, ⟨a₄, rfl⟩, rfl⟩, rfl⟩, by simp [add_assoc]⟩

/-- Generator characterization of `permSubspaceL R 1` (`L_2`). -/
theorem mem_permSubspaceL_one_iff {R : Type*} [Semiring R] {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ permSubspaceL R 1 ↔ ∃ b₁ b₂ : R,
      A = b₁ • permFour24.permMatrix R + b₂ • permFour12_34.permMatrix R := by
  rw [permSubspaceL_def, permBasisSetB_one]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
    Submodule.mem_span_insert, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨b₁, _, ⟨b₂, rfl⟩, rfl⟩; exact ⟨b₁, b₂, rfl⟩
  · rintro ⟨b₁, b₂, rfl⟩; exact ⟨b₁, _, ⟨b₂, rfl⟩, rfl⟩

/-- Generator characterization of `permSubspaceL R 2` (`L_3`). -/
theorem mem_permSubspaceL_two_iff {R : Type*} [Semiring R] {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ permSubspaceL R 2 ↔ ∃ c₁ c₂ : R,
      A = c₁ • permFour124.permMatrix R + c₂ • permFour234.permMatrix R := by
  rw [permSubspaceL_def, permBasisSetB_two]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
    Submodule.mem_span_insert, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c₁, _, ⟨c₂, rfl⟩, rfl⟩; exact ⟨c₁, c₂, rfl⟩
  · rintro ⟨c₁, c₂, rfl⟩; exact ⟨c₁, _, ⟨c₂, rfl⟩, rfl⟩

/-- Generator characterization of `permSubspaceL R 3` (`L_4`). -/
theorem mem_permSubspaceL_three_iff {R : Type*} [Semiring R] {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ permSubspaceL R 3 ↔ ∃ d : R, A = d • permFour123.permMatrix R := by
  rw [permSubspaceL_def, permBasisSetB_three]
  simp only [Finset.coe_singleton, Set.image_singleton, Submodule.mem_span_singleton, eq_comm]

/-- Generator characterization of `permSubspaceL R 4` (`L_5`). -/
theorem mem_permSubspaceL_four_iff {R : Type*} [Semiring R] {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ permSubspaceL R 4 ↔ ∃ e : R, A = e • permFour23.permMatrix R := by
  rw [permSubspaceL_def, permBasisSetB_four]
  simp only [Finset.coe_singleton, Set.image_singleton, Submodule.mem_span_singleton, eq_comm]

/-- Explicit `4 × 4` matrix characterization of `permSubspaceL R 0` (`L_1`). -/
theorem mem_permSubspaceL_zero_iff_eq_of {R : Type*} [Semiring R]
    {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ permSubspaceL R 0 ↔ ∃ a₁ a₂ a₃ a₄ : R,
      A = Matrix.of ![![a₂, a₁, a₃, a₄], ![a₁, a₂, a₄, a₃],
        ![a₃, a₄, a₁, a₂], ![a₄, a₃, a₂, a₁]] := by
  simp_rw [mem_permSubspaceL_zero_iff, permSubspaceL_zero_linComb_eq]

/-- Explicit `4 × 4` matrix characterization of `permSubspaceL R 1` (`L_2`). -/
theorem mem_permSubspaceL_one_iff_eq_of {R : Type*} [Semiring R]
    {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ permSubspaceL R 1 ↔ ∃ b₁ b₂ : R,
      A = Matrix.of ![![b₁, b₂, 0, 0], ![b₂, 0, 0, b₁],
        ![0, 0, b₁, b₂], ![0, b₁, b₂, 0]] := by
  simp_rw [mem_permSubspaceL_one_iff, permSubspaceL_one_linComb_eq]

/-- Explicit `4 × 4` matrix characterization of `permSubspaceL R 2` (`L_3`). -/
theorem mem_permSubspaceL_two_iff_eq_of {R : Type*} [Semiring R]
    {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ permSubspaceL R 2 ↔ ∃ c₁ c₂ : R,
      A = Matrix.of ![![c₂, c₁, 0, 0], ![0, 0, c₂, c₁],
        ![0, 0, c₁, c₂], ![c₁, c₂, 0, 0]] := by
  simp_rw [mem_permSubspaceL_two_iff, permSubspaceL_two_linComb_eq]

/-- Explicit `4 × 4` matrix characterization of `permSubspaceL R 3` (`L_4`). -/
theorem mem_permSubspaceL_three_iff_eq_of {R : Type*} [Semiring R]
    {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ permSubspaceL R 3 ↔ ∃ d : R,
      A = Matrix.of ![![0, d, 0, 0], ![0, 0, d, 0], ![d, 0, 0, 0], ![0, 0, 0, d]] := by
  simp_rw [mem_permSubspaceL_three_iff, permSubspaceL_three_linComb_eq]

/-- Explicit `4 × 4` matrix characterization of `permSubspaceL R 4` (`L_5`). -/
theorem mem_permSubspaceL_four_iff_eq_of {R : Type*} [Semiring R]
    {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ permSubspaceL R 4 ↔ ∃ e : R,
      A = Matrix.of ![![e, 0, 0, 0], ![0, 0, e, 0], ![0, e, 0, 0], ![0, 0, 0, e]] := by
  simp_rw [mem_permSubspaceL_four_iff, permSubspaceL_four_linComb_eq]

/-- Triangular vanishing of coefficients in a `permBasisB`-linear combination equal to `0`. -/
theorem eq_zero_of_sum_permBasisB_smul_eq_zero {R : Type*} [Ring R]
    {c : Equiv.Perm (Fin 4) → R}
    (h : ∑ σ ∈ permBasisB, c σ • σ.permMatrix R = 0) :
    ∀ σ ∈ permBasisB, c σ = 0 := by
  have hentry : ∀ i j : Fin 4, (∑ σ ∈ permBasisB, c σ • σ.permMatrix R) i j = 0 :=
    fun i j ↦ by rw [h]; rfl
  have ha₃ : c permFour13_24 = 0 := by
    have h02 := hentry 0 2; rw [sum_permBasisB] at h02; simpa [smul_permMatrix_apply] using h02
  have ha₄ : c permFour14_23 = 0 := by
    have h03 := hentry 0 3; rw [sum_permBasisB] at h03; simpa [smul_permMatrix_apply] using h03
  have ha₂ : c permFour34 = 0 := by
    have h11 := hentry 1 1; rw [sum_permBasisB] at h11; simpa [smul_permMatrix_apply] using h11
  have hd : c permFour123 = 0 := by
    have h20 := hentry 2 0; rw [sum_permBasisB] at h20
    simpa [smul_permMatrix_apply, ha₃] using h20
  have he : c permFour23 = 0 := by
    have h21 := hentry 2 1; rw [sum_permBasisB] at h21
    simpa [smul_permMatrix_apply, ha₄] using h21
  have hc₁ : c permFour124 = 0 := by
    have h30 := hentry 3 0; rw [sum_permBasisB] at h30
    simpa [smul_permMatrix_apply, ha₄] using h30
  have hb₂ : c permFour12_34 = 0 := by
    have h32 := hentry 3 2; rw [sum_permBasisB] at h32
    simpa [smul_permMatrix_apply, ha₂] using h32
  have ha₁ : c permFour12 = 0 := by
    have h33 := hentry 3 3; rw [sum_permBasisB] at h33
    simpa [smul_permMatrix_apply, hd, he] using h33
  have hb₁ : c permFour24 = 0 := by
    have h13 := hentry 1 3; rw [sum_permBasisB] at h13
    simpa [smul_permMatrix_apply, ha₃, hc₁] using h13
  have hc₂ : c permFour234 = 0 := by
    have h23 := hentry 2 3; rw [sum_permBasisB] at h23
    simpa [smul_permMatrix_apply, ha₂, hb₂] using h23
  rw [permBasisB_eq]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro σ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [ha₁, ha₂, ha₃, ha₄, hb₁, hb₂, hc₁, hc₂, hd, he]

/-- The 10-element family `σ ↦ σ.permMatrix R` (`σ ∈ permBasisB`) is linearly independent over
any ring `R`. -/
theorem linearIndependent_permBasisB (R : Type*) [Ring R] :
    LinearIndependent R (fun σ : permBasisB ↦ σ.1.permMatrix R) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg ⟨σ, hσ⟩
  classical
  let c : Equiv.Perm (Fin 4) → R := fun τ ↦ if hτ : τ ∈ permBasisB then g ⟨τ, hτ⟩ else 0
  have hsum : ∑ τ ∈ permBasisB, c τ • τ.permMatrix R = 0 := by
    rw [← Finset.sum_attach permBasisB]
    have hattach : (∑ x ∈ permBasisB.attach, c x.1 • x.1.permMatrix R) =
        ∑ x : permBasisB, g x • x.1.permMatrix R := by
      rw [Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [c, x.2]
    exact hattach.trans hg
  have hc0 := eq_zero_of_sum_permBasisB_smul_eq_zero hsum σ hσ
  simpa [c, hσ] using hc0

/-- Each generating family `σ ↦ σ.permMatrix R` (`σ ∈ permBasisSetB k`) is linearly independent
over any ring `R`. -/
theorem linearIndependent_permBasisSetB (R : Type*) [Ring R] (k : Fin 5) :
    LinearIndependent R (fun σ : permBasisSetB k ↦ σ.1.permMatrix R) := by
  let incl : permBasisSetB k → permBasisB := fun σ ↦ ⟨σ.1, subset_permBasisB k σ.2⟩
  have hincl : Function.Injective incl := fun _ _ h ↦ Subtype.ext (congrArg (·.1) h)
  exact (linearIndependent_permBasisB R).comp incl hincl

/-- Explicit `4 × 4` matrix form of a 10-parameter linear combination over `permBasisB`. -/
theorem permBasisB_linComb_eq {R : Type*} [Semiring R]
    (a₁ a₂ a₃ a₄ b₁ b₂ c₁ c₂ d e : R) :
    a₁ • permFour12.permMatrix R + a₂ • permFour34.permMatrix R +
        a₃ • permFour13_24.permMatrix R + a₄ • permFour14_23.permMatrix R +
        b₁ • permFour24.permMatrix R + b₂ • permFour12_34.permMatrix R +
        c₁ • permFour124.permMatrix R + c₂ • permFour234.permMatrix R +
        d • permFour123.permMatrix R + e • permFour23.permMatrix R =
      Matrix.of
        ![![a₂ + b₁ + c₂ + e, a₁ + b₂ + c₁ + d, a₃, a₄],
          ![a₁ + b₂, a₂, a₄ + c₂ + d + e, a₃ + b₁ + c₁],
          ![a₃ + d, a₄ + e, a₁ + b₁ + c₁, a₂ + b₂ + c₂],
          ![a₄ + c₁, a₃ + b₁ + c₂, a₂ + b₂, a₁ + d + e]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [add_assoc]

/-- Explicit 10-element `permBasisB` decomposition of any `4 × 4` matrix over a ring `R` having a
common row and column sum `s`. -/
theorem eq_linComb_permBasisB_of_row_col_sum_eq {R : Type*} [Ring R]
    {M : Matrix (Fin 4) (Fin 4) R} {s : R}
    (hrow : ∀ i : Fin 4, ∑ j : Fin 4, M i j = s)
    (hcol : ∀ j : Fin 4, ∑ i : Fin 4, M i j = s) :
    M =
      (M 3 3 - (M 2 0 - M 0 2) - (M 2 1 - M 0 3)) • permFour12.permMatrix R +
        M 1 1 • permFour34.permMatrix R +
        M 0 2 • permFour13_24.permMatrix R +
        M 0 3 • permFour14_23.permMatrix R +
        (M 1 3 - M 0 2 - (M 3 0 - M 0 3)) • permFour24.permMatrix R +
        (M 3 2 - M 1 1) • permFour12_34.permMatrix R +
        (M 3 0 - M 0 3) • permFour124.permMatrix R +
        (M 2 3 - M 3 2) • permFour234.permMatrix R +
        (M 2 0 - M 0 2) • permFour123.permMatrix R +
        (M 2 1 - M 0 3) • permFour23.permMatrix R := by
  have r0 : M 0 0 + M 0 1 + M 0 2 + M 0 3 = s := by
    simpa [Fin.sum_univ_four, add_assoc] using hrow 0
  have r1 : M 1 0 + M 1 1 + M 1 2 + M 1 3 = s := by
    simpa [Fin.sum_univ_four, add_assoc] using hrow 1
  have r2 : M 2 0 + M 2 1 + M 2 2 + M 2 3 = s := by
    simpa [Fin.sum_univ_four, add_assoc] using hrow 2
  have r3 : M 3 0 + M 3 1 + M 3 2 + M 3 3 = s := by
    simpa [Fin.sum_univ_four, add_assoc] using hrow 3
  have c1 : M 0 1 + M 1 1 + M 2 1 + M 3 1 = s := by
    simpa [Fin.sum_univ_four, add_assoc] using hcol 1
  have c2 : M 0 2 + M 1 2 + M 2 2 + M 3 2 = s := by
    simpa [Fin.sum_univ_four, add_assoc] using hcol 2
  have hs : s = M 0 3 + M 1 3 + M 2 3 + M 3 3 := by
    simpa [Fin.sum_univ_four, add_assoc] using (hcol 3).symm
  have h31 : M 3 1 = s - M 3 0 - M 3 2 - M 3 3 := by rw [← r3]; abel
  have h22 : M 2 2 = s - M 2 0 - M 2 1 - M 2 3 := by rw [← r2]; abel
  have h12 : M 1 2 = s - M 0 2 - M 2 2 - M 3 2 := by rw [← c2]; abel
  have h10 : M 1 0 = s - M 1 1 - M 1 2 - M 1 3 := by rw [← r1]; abel
  have h01 : M 0 1 = s - M 1 1 - M 2 1 - M 3 1 := by rw [← c1]; abel
  have h00 : M 0 0 = s - M 0 1 - M 0 2 - M 0 3 := by rw [← r0]; abel
  rw [permBasisB_linComb_eq]
  have e00 : M 1 1 + (M 1 3 - M 0 2 - (M 3 0 - M 0 3)) + (M 2 3 - M 3 2) + (M 2 1 - M 0 3) =
      M 0 0 := by rw [h00, h01, h31, hs]; abel
  have e01 : M 3 3 - (M 2 0 - M 0 2) - (M 2 1 - M 0 3) + (M 3 2 - M 1 1) + (M 3 0 - M 0 3) +
      (M 2 0 - M 0 2) = M 0 1 := by rw [h01, h31, hs]; abel
  have e10 : M 3 3 - (M 2 0 - M 0 2) - (M 2 1 - M 0 3) + (M 3 2 - M 1 1) = M 1 0 := by
    rw [h10, h12, h22, hs]; abel
  have e12 : M 0 3 + (M 2 3 - M 3 2) + (M 2 0 - M 0 2) + (M 2 1 - M 0 3) = M 1 2 := by
    rw [h12, h22, hs]; abel
  have e13 : M 0 2 + (M 1 3 - M 0 2 - (M 3 0 - M 0 3)) + (M 3 0 - M 0 3) = M 1 3 := by abel
  have e20 : M 0 2 + (M 2 0 - M 0 2) = M 2 0 := by abel
  have e21 : M 0 3 + (M 2 1 - M 0 3) = M 2 1 := by abel
  have e22 : M 3 3 - (M 2 0 - M 0 2) - (M 2 1 - M 0 3) + (M 1 3 - M 0 2 - (M 3 0 - M 0 3)) +
      (M 3 0 - M 0 3) = M 2 2 := by rw [h22, hs]; abel
  have e23 : M 1 1 + (M 3 2 - M 1 1) + (M 2 3 - M 3 2) = M 2 3 := by abel
  have e30 : M 0 3 + (M 3 0 - M 0 3) = M 3 0 := by abel
  have e31 : M 0 2 + (M 1 3 - M 0 2 - (M 3 0 - M 0 3)) + (M 2 3 - M 3 2) = M 3 1 := by
    rw [h31, hs]; abel
  have e32 : M 1 1 + (M 3 2 - M 1 1) = M 3 2 := by abel
  have e33 : M 3 3 - (M 2 0 - M 0 2) - (M 2 1 - M 0 3) + (M 2 0 - M 0 2) + (M 2 1 - M 0 3) =
      M 3 3 := by abel
  rw [e00, e01, e10, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma mem_span_permBasisB_of_row_col_sum_eq {R : Type*} [Ring R]
    {M : Matrix (Fin 4) (Fin 4) R} {s : R}
    (hrow : ∀ i : Fin 4, ∑ j : Fin 4, M i j = s)
    (hcol : ∀ j : Fin 4, ∑ i : Fin 4, M i j = s) :
    M ∈ Submodule.span R ((fun σ : Equiv.Perm (Fin 4) ↦ σ.permMatrix R) ''
      (permBasisB : Set (Equiv.Perm (Fin 4)))) := by
  have hmem : ∀ σ ∈ permBasisB,
      σ.permMatrix R ∈ Submodule.span R
        ((fun τ : Equiv.Perm (Fin 4) ↦ τ.permMatrix R) ''
          (permBasisB : Set (Equiv.Perm (Fin 4)))) :=
    fun σ hσ ↦ Submodule.subset_span ⟨σ, hσ, rfl⟩
  have h1 : permFour12 ∈ permBasisB := by rw [permBasisB_eq]; simp
  have h2 : permFour34 ∈ permBasisB := by rw [permBasisB_eq]; simp
  have h3 : permFour13_24 ∈ permBasisB := by rw [permBasisB_eq]; simp
  have h4 : permFour14_23 ∈ permBasisB := by rw [permBasisB_eq]; simp
  have h5 : permFour24 ∈ permBasisB := by rw [permBasisB_eq]; simp
  have h6 : permFour12_34 ∈ permBasisB := by rw [permBasisB_eq]; simp
  have h7 : permFour124 ∈ permBasisB := by rw [permBasisB_eq]; simp
  have h8 : permFour234 ∈ permBasisB := by rw [permBasisB_eq]; simp
  have h9 : permFour123 ∈ permBasisB := by rw [permBasisB_eq]; simp
  have h10 : permFour23 ∈ permBasisB := by rw [permBasisB_eq]; simp
  rw [eq_linComb_permBasisB_of_row_col_sum_eq hrow hcol]
  refine add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem ?_ ?_)
    ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact Submodule.smul_mem _ _ (hmem _ h1)
  · exact Submodule.smul_mem _ _ (hmem _ h2)
  · exact Submodule.smul_mem _ _ (hmem _ h3)
  · exact Submodule.smul_mem _ _ (hmem _ h4)
  · exact Submodule.smul_mem _ _ (hmem _ h5)
  · exact Submodule.smul_mem _ _ (hmem _ h6)
  · exact Submodule.smul_mem _ _ (hmem _ h7)
  · exact Submodule.smul_mem _ _ (hmem _ h8)
  · exact Submodule.smul_mem _ _ (hmem _ h9)
  · exact Submodule.smul_mem _ _ (hmem _ h10)

/-- The 10 permutation matrices in `permBasisB` span `Matrix.permSpan (Fin 4) R` over any ring
`R`. -/
theorem span_permBasisB (R : Type*) [Ring R] :
    Submodule.span R ((fun σ : Equiv.Perm (Fin 4) ↦ σ.permMatrix R) ''
      (permBasisB : Set (Equiv.Perm (Fin 4)))) = permSpan (Fin 4) R := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨σ, _, rfl⟩
    exact permMatrix_mem_permSpan σ
  · intro M hM
    obtain ⟨s, hrow, hcol⟩ := exists_row_col_sum_eq_of_mem_permSpan hM
    exact mem_span_permBasisB_of_row_col_sum_eq hrow hcol

/-- Constant row-and-column sum characterization of `Matrix.permSpan (Fin 4) R` over any ring
`R`. -/
theorem mem_permSpan_fin_four_iff {R : Type*} [Ring R] {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ permSpan (Fin 4) R ↔
      ∃ s : R, (∀ i : Fin 4, ∑ j : Fin 4, A i j = s) ∧
        (∀ j : Fin 4, ∑ i : Fin 4, A i j = s) := by
  refine ⟨exists_row_col_sum_eq_of_mem_permSpan, fun ⟨s, hrow, hcol⟩ ↦ ?_⟩
  rw [← span_permBasisB R]
  exact mem_span_permBasisB_of_row_col_sum_eq hrow hcol

/-- The five subspaces `permSubspaceL R 0, …, permSubspaceL R 4` span `permSpan (Fin 4) R`. -/
theorem iSup_permSubspaceL (R : Type*) [Ring R] :
    (⨆ k : Fin 5, permSubspaceL R k) = permSpan (Fin 4) R := by
  have hunion : (⋃ k : Fin 5,
      (fun σ : Equiv.Perm (Fin 4) ↦ σ.permMatrix R) ''
        (permBasisSetB k : Set (Equiv.Perm (Fin 4)))) =
      (fun σ : Equiv.Perm (Fin 4) ↦ σ.permMatrix R) '' (permBasisB : Set (Equiv.Perm (Fin 4))) := by
    rw [← Set.image_iUnion]
    congr 1
    ext σ
    simp [permBasisB_def]
  simp_rw [permSubspaceL_def]
  rw [← Submodule.span_iUnion, hunion, span_permBasisB]

private lemma exists_sum_smul_of_mem_span_finset {R : Type*} [Semiring R]
    (S : Finset (Equiv.Perm (Fin 4))) {A : Matrix (Fin 4) (Fin 4) R}
    (hA : A ∈ Submodule.span R
      ((fun σ : Equiv.Perm (Fin 4) ↦ σ.permMatrix R) '' (S : Set (Equiv.Perm (Fin 4))))) :
    ∃ c : Equiv.Perm (Fin 4) → R, A = ∑ σ ∈ S, c σ • σ.permMatrix R := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
  · rintro _ ⟨σ, hσ, rfl⟩
    classical
    refine ⟨fun τ ↦ if τ = σ then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single σ]
    · simp
    · intro τ _ hne; simp [hne]
    · intro hmem; exact (hmem hσ).elim
  · exact ⟨0, by simp⟩
  · rintro x y _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨fun σ ↦ c₁ σ + c₂ σ, by simp [add_smul, Finset.sum_add_distrib]⟩
  · rintro r x _ ⟨c, rfl⟩
    exact ⟨fun σ ↦ r * c σ, by simp [mul_smul, Finset.smul_sum]⟩

/-- The five subspaces `permSubspaceL R 0, …, permSubspaceL R 4` are independent
(`L_1 ⊕ L_2 ⊕ L_3 ⊕ L_4 ⊕ L_5`). -/
theorem iSupIndep_permSubspaceL (R : Type*) [Ring R] :
    iSupIndep (permSubspaceL R) := by
  rw [iSupIndep_def]
  intro k
  rw [Submodule.disjoint_def]
  intro A hAk hAother
  classical
  have hother_le : (⨆ (j : Fin 5) (_ : j ≠ k), permSubspaceL R j) ≤
      Submodule.span R ((fun σ : Equiv.Perm (Fin 4) ↦ σ.permMatrix R) ''
        ((permBasisB \ permBasisSetB k : Finset (Equiv.Perm (Fin 4))) :
          Set (Equiv.Perm (Fin 4)))) := by
    refine iSup₂_le fun j hjk ↦ ?_
    rw [permSubspaceL_def]
    refine Submodule.span_mono (Set.image_mono fun σ hσ ↦ ?_)
    rw [Finset.coe_sdiff]
    exact ⟨subset_permBasisB j hσ,
      Finset.disjoint_left.mp (pairwise_disjoint_finset_permBasisSetB hjk) hσ⟩
  rw [permSubspaceL_def] at hAk
  obtain ⟨c₁, hA₁⟩ := exists_sum_smul_of_mem_span_finset (permBasisSetB k) hAk
  obtain ⟨c₂, hA₂⟩ := exists_sum_smul_of_mem_span_finset (permBasisB \ permBasisSetB k)
    (hother_le hAother)
  let c : Equiv.Perm (Fin 4) → R := fun σ ↦ if σ ∈ permBasisSetB k then c₁ σ else -c₂ σ
  have hsum : ∑ σ ∈ permBasisB, c σ • σ.permMatrix R = 0 := by
    have hsdiff : permBasisSetB k ∪ (permBasisB \ permBasisSetB k) = permBasisB :=
      Finset.union_sdiff_of_subset (subset_permBasisB k)
    rw [← hsdiff, Finset.sum_union Finset.disjoint_sdiff]
    have hs₁ : (∑ σ ∈ permBasisSetB k, c σ • σ.permMatrix R) = A := by
      rw [hA₁]; exact Finset.sum_congr rfl fun σ hσ ↦ by simp [c, hσ]
    have hs₂ : (∑ σ ∈ permBasisB \ permBasisSetB k, c σ • σ.permMatrix R) = -A := by
      rw [hA₂, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      have hnot : σ ∉ permBasisSetB k := (Finset.mem_sdiff.mp hσ).2
      simp [c, hnot]
    rw [hs₁, hs₂, add_neg_cancel]
  have hc0 := eq_zero_of_sum_permBasisB_smul_eq_zero hsum
  rw [hA₁]
  refine Finset.sum_eq_zero fun σ hσ ↦ ?_
  have hc₁0 : c₁ σ = 0 := by
    simpa [c, hσ] using hc0 σ (subset_permBasisB k hσ)
  simp [hc₁0]

private noncomputable def mkPermSubmoduleBasis {R : Type*} [Ring R]
    (S : Finset (Equiv.Perm (Fin 4)))
    (N : Submodule R (Matrix (Fin 4) (Fin 4) R))
    (hN : Submodule.span R ((fun σ : Equiv.Perm (Fin 4) ↦ σ.permMatrix R) ''
      (S : Set (Equiv.Perm (Fin 4)))) = N)
    (hli : LinearIndependent R (fun σ : S ↦ σ.1.permMatrix R)) :
    Module.Basis S R N := by
  have hv : ∀ σ : S, σ.1.permMatrix R ∈ N := fun σ ↦
    hN ▸ Submodule.subset_span ⟨σ.1, σ.2, rfl⟩
  refine Module.Basis.mk (hli.codRestrict N hv) ?_
  rintro ⟨x, hx⟩ -
  have hx' : x ∈ Submodule.span R ((fun σ : Equiv.Perm (Fin 4) ↦ σ.permMatrix R) ''
      (S : Set (Equiv.Perm (Fin 4)))) := hN.symm ▸ hx
  refine Submodule.span_induction (p := fun y hy ↦ (⟨y, hN ▸ hy⟩ : N) ∈
      Submodule.span R (Set.range (Set.codRestrict (fun σ : S ↦ σ.1.permMatrix R) N hv)))
      ?_ ?_ ?_ ?_ hx'
  · rintro _ ⟨σ, hσ, rfl⟩
    exact Submodule.subset_span ⟨⟨σ, hσ⟩, rfl⟩
  · exact zero_mem _
  · intro y₁ y₂ hy₁ hy₂ ih₁ ih₂
    exact add_mem ih₁ ih₂
  · intro r y hy ih
    exact Submodule.smul_mem _ r ih

/-- Canonical 10-element `R`-basis of `Matrix.permSpan (Fin 4) R` indexed by `permBasisB`. -/
noncomputable def permSpanFourBasis (R : Type*) [Ring R] :
    Module.Basis permBasisB R (permSpan (Fin 4) R) :=
  mkPermSubmoduleBasis permBasisB (permSpan (Fin 4) R) (span_permBasisB R)
    (linearIndependent_permBasisB R)

@[simp]
theorem coe_permSpanFourBasis_apply {R : Type*} [Ring R] (σ : permBasisB) :
    ((permSpanFourBasis R σ : permSpan (Fin 4) R) : Matrix (Fin 4) (Fin 4) R) =
      σ.1.permMatrix R := by
  simp [permSpanFourBasis, mkPermSubmoduleBasis]

/-- Canonical `R`-basis of `permSubspaceL R k` indexed by `permBasisSetB k`. -/
noncomputable def permSubspaceLBasis (R : Type*) [Ring R] (k : Fin 5) :
    Module.Basis (permBasisSetB k) R (permSubspaceL R k) :=
  mkPermSubmoduleBasis (permBasisSetB k) (permSubspaceL R k) (permSubspaceL_def R k).symm
    (linearIndependent_permBasisSetB R k)

@[simp]
theorem coe_permSubspaceLBasis_apply {R : Type*} [Ring R] (k : Fin 5) (σ : permBasisSetB k) :
    ((permSubspaceLBasis R k σ : permSubspaceL R k) : Matrix (Fin 4) (Fin 4) R) =
      σ.1.permMatrix R := by
  simp [permSubspaceLBasis, mkPermSubmoduleBasis]

/-- Over any division ring `K`, `Matrix.permSpan (Fin 4) K` has dimension `(4 - 1)^2 + 1 = 10`. -/
@[simp]
theorem finrank_permSpan_four (K : Type*) [DivisionRing K] :
    Module.finrank K (permSpan (Fin 4) K) = 10 := by
  rw [Module.finrank_eq_card_basis (permSpanFourBasis K), Fintype.card_coe, card_permBasisB]

/-- Dimension of each subspace `permSubspaceL K k` over a division ring `K`. -/
theorem finrank_permSubspaceL (K : Type*) [DivisionRing K] (k : Fin 5) :
    Module.finrank K (permSubspaceL K k) = (permBasisSetB k).card := by
  rw [Module.finrank_eq_card_basis (permSubspaceLBasis K k), Fintype.card_coe]

@[simp] theorem finrank_permSubspaceL_zero (K : Type*) [DivisionRing K] :
    Module.finrank K (permSubspaceL K 0) = 4 := by
  rw [finrank_permSubspaceL, card_permBasisSetB_zero]

@[simp] theorem finrank_permSubspaceL_one (K : Type*) [DivisionRing K] :
    Module.finrank K (permSubspaceL K 1) = 2 := by
  rw [finrank_permSubspaceL, card_permBasisSetB_one]

@[simp] theorem finrank_permSubspaceL_two (K : Type*) [DivisionRing K] :
    Module.finrank K (permSubspaceL K 2) = 2 := by
  rw [finrank_permSubspaceL, card_permBasisSetB_two]

@[simp] theorem finrank_permSubspaceL_three (K : Type*) [DivisionRing K] :
    Module.finrank K (permSubspaceL K 3) = 1 := by
  rw [finrank_permSubspaceL, card_permBasisSetB_three]

@[simp] theorem finrank_permSubspaceL_four (K : Type*) [DivisionRing K] :
    Module.finrank K (permSubspaceL K 4) = 1 := by
  rw [finrank_permSubspaceL, card_permBasisSetB_four]

end BasisAndDirectSum

/-! ### 4. `(1, 3)` and `(2, 2)` block direct sums -/

section BlockDirectSums

/-- Block direct sum `u ⊕ X : Matrix (Fin 4) (Fin 4) R` of a scalar `u : R` (`1 × 1` block) and
`X : Matrix (Fin 3) (Fin 3) R`, reindexed along `finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4`. -/
def blockOneThree {R : Type*} [Zero R] (u : R) (X : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) ↦ u) 0 0 X)

/-- Block direct sum `U ⊕ V : Matrix (Fin 4) (Fin 4) R` of two `2 × 2` blocks, reindexed along
`finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4`. -/
def blockTwoTwo {R : Type*} [Zero R] (U V : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks U 0 0 V)

theorem blockOneThree_def {R : Type*} [Zero R] (u : R) (X : Matrix (Fin 3) (Fin 3) R) :
    blockOneThree u X =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) ↦ u) 0 0 X) := by
  rfl

theorem blockTwoTwo_def {R : Type*} [Zero R] (U V : Matrix (Fin 2) (Fin 2) R) :
    blockTwoTwo U V =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks U 0 0 V) := by
  rfl

/-- Explicit `4 × 4` matrix formula for `blockOneThree u X`. -/
theorem blockOneThree_eq_of {R : Type*} [Zero R] (u : R) (X : Matrix (Fin 3) (Fin 3) R) :
    blockOneThree u X = Matrix.of
      ![![u, 0, 0, 0],
        ![0, X 0 0, X 0 1, X 0 2],
        ![0, X 1 0, X 1 1, X 1 2],
        ![0, X 2 0, X 2 1, X 2 2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockOneThree, finOneThree_symm_eq]

/-- Explicit `4 × 4` matrix formula for `blockTwoTwo U V`. -/
theorem blockTwoTwo_eq_of {R : Type*} [Zero R] (U V : Matrix (Fin 2) (Fin 2) R) :
    blockTwoTwo U V = Matrix.of
      ![![U 0 0, U 0 1, 0, 0],
        ![U 1 0, U 1 1, 0, 0],
        ![0, 0, V 0 0, V 0 1],
        ![0, 0, V 1 0, V 1 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockTwoTwo, finTwoTwo_symm_eq]

@[simp, grind =]
theorem blockOneThree_apply_zero_zero {R : Type*} [Zero R]
    (u : R) (X : Matrix (Fin 3) (Fin 3) R) :
    blockOneThree u X 0 0 = u := by
  simp [blockOneThree, finOneThree_symm_eq]

@[simp, grind =]
theorem blockOneThree_apply_zero_succ {R : Type*} [Zero R]
    (u : R) (X : Matrix (Fin 3) (Fin 3) R) (b : Fin 3) :
    blockOneThree u X 0 b.succ = 0 := by
  fin_cases b <;> simp [blockOneThree, finOneThree_symm_eq]

@[simp, grind =]
theorem blockOneThree_apply_succ_zero {R : Type*} [Zero R]
    (u : R) (X : Matrix (Fin 3) (Fin 3) R) (a : Fin 3) :
    blockOneThree u X a.succ 0 = 0 := by
  fin_cases a <;> simp [blockOneThree, finOneThree_symm_eq]

@[simp, grind =]
theorem blockOneThree_apply_succ_succ {R : Type*} [Zero R]
    (u : R) (X : Matrix (Fin 3) (Fin 3) R) (a b : Fin 3) :
    blockOneThree u X a.succ b.succ = X a b := by
  fin_cases a <;> fin_cases b <;> simp [blockOneThree, finOneThree_symm_eq]

@[simp]
theorem blockOneThree_transpose {R : Type*} [Zero R] (u : R) (X : Matrix (Fin 3) (Fin 3) R) :
    (blockOneThree u X)ᵀ = blockOneThree u Xᵀ := by
  rw [blockOneThree, reindex_apply, transpose_submatrix, fromBlocks_transpose, transpose_zero]
  rfl

@[simp]
theorem blockTwoTwo_transpose {R : Type*} [Zero R] (U V : Matrix (Fin 2) (Fin 2) R) :
    (blockTwoTwo U V)ᵀ = blockTwoTwo Uᵀ Vᵀ := by
  rw [blockTwoTwo, reindex_apply, transpose_submatrix, fromBlocks_transpose, transpose_zero]
  rfl

@[simp]
theorem blockOneThree_mul {R : Type*} [NonUnitalNonAssocSemiring R]
    (u v : R) (X Y : Matrix (Fin 3) (Fin 3) R) :
    blockOneThree u X * blockOneThree v Y = blockOneThree (u * v) (X * Y) := by
  have h1 : (Matrix.of fun (_ _ : Fin 1) ↦ u) * (Matrix.of fun (_ _ : Fin 1) ↦ v) =
      Matrix.of fun (_ _ : Fin 1) ↦ u * v := by ext a b; simp [Matrix.mul_apply]
  simp [blockOneThree, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, h1]

@[simp]
theorem blockTwoTwo_mul {R : Type*} [NonUnitalNonAssocSemiring R]
    (U₁ V₁ U₂ V₂ : Matrix (Fin 2) (Fin 2) R) :
    blockTwoTwo U₁ V₁ * blockTwoTwo U₂ V₂ = blockTwoTwo (U₁ * U₂) (V₁ * V₂) := by
  simp [blockTwoTwo, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]

@[simp]
theorem blockOneThree_one {R : Type*} [Zero R] [One R] :
    blockOneThree (1 : R) (1 : Matrix (Fin 3) (Fin 3) R) = 1 := by
  have h1 : (Matrix.of fun (_ _ : Fin 1) ↦ (1 : R)) = 1 := by
    ext a b; fin_cases a; fin_cases b; rfl
  simp [blockOneThree, h1, fromBlocks_one]

@[simp]
theorem blockTwoTwo_one {R : Type*} [Zero R] [One R] :
    blockTwoTwo (1 : Matrix (Fin 2) (Fin 2) R) (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  simp [blockTwoTwo, fromBlocks_one]

private lemma blockOneThree_eq_one_iff {R : Type*} [Zero R] [One R]
    {u : R} {X : Matrix (Fin 3) (Fin 3) R} :
    blockOneThree u X = 1 ↔ u = 1 ∧ X = 1 := by
  rw [← blockOneThree_one (R := R)]
  refine ⟨fun h ↦ ?_, fun ⟨hu, hX⟩ ↦ hu ▸ hX ▸ rfl⟩
  have hfb := (Matrix.reindex finSumFinEquiv finSumFinEquiv).injective h
  exact ⟨congrFun (congrFun hfb (Sum.inl 0)) (Sum.inl 0),
    Matrix.ext fun a b ↦ congrFun (congrFun hfb (Sum.inr a)) (Sum.inr b)⟩

private lemma blockTwoTwo_eq_one_iff {R : Type*} [Zero R] [One R]
    {U V : Matrix (Fin 2) (Fin 2) R} :
    blockTwoTwo U V = 1 ↔ U = 1 ∧ V = 1 := by
  rw [← blockTwoTwo_one (R := R)]
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hfb := (Matrix.reindex finSumFinEquiv finSumFinEquiv).injective h
  exact ⟨Matrix.ext fun a b ↦ congrFun (congrFun hfb (Sum.inl a)) (Sum.inl b),
    Matrix.ext fun a b ↦ congrFun (congrFun hfb (Sum.inr a)) (Sum.inr b)⟩

@[simp]
theorem blockOneThree_mem_orthogonalGroup_iff {R : Type*} [CommRing R]
    {u : R} {X : Matrix (Fin 3) (Fin 3) R} :
    blockOneThree u X ∈ Matrix.orthogonalGroup (Fin 4) R ↔
      u ^ 2 = 1 ∧ X ∈ Matrix.orthogonalGroup (Fin 3) R := by
  rw [mem_orthogonalGroup_iff, mem_orthogonalGroup_iff, blockOneThree_transpose,
    blockOneThree_mul, blockOneThree_eq_one_iff, sq]

@[simp]
theorem blockTwoTwo_mem_orthogonalGroup_iff {R : Type*} [CommRing R]
    {U V : Matrix (Fin 2) (Fin 2) R} :
    blockTwoTwo U V ∈ Matrix.orthogonalGroup (Fin 4) R ↔
      U ∈ Matrix.orthogonalGroup (Fin 2) R ∧ V ∈ Matrix.orthogonalGroup (Fin 2) R := by
  rw [mem_orthogonalGroup_iff, mem_orthogonalGroup_iff, mem_orthogonalGroup_iff,
    blockTwoTwo_transpose, blockTwoTwo_mul, blockTwoTwo_eq_one_iff]

@[simp]
theorem sum_row_blockOneThree_zero {R : Type*} [AddCommMonoid R]
    (u : R) (X : Matrix (Fin 3) (Fin 3) R) :
    ∑ j : Fin 4, blockOneThree u X 0 j = u := by
  simp [Fin.sum_univ_four, blockOneThree, finOneThree_symm_eq]

@[simp]
theorem sum_row_blockOneThree_succ {R : Type*} [AddCommMonoid R]
    (u : R) (X : Matrix (Fin 3) (Fin 3) R) (a : Fin 3) :
    ∑ j : Fin 4, blockOneThree u X a.succ j = ∑ b : Fin 3, X a b := by
  fin_cases a <;>
    simp [Fin.sum_univ_four, Fin.sum_univ_three, blockOneThree, finOneThree_symm_eq, add_assoc]

@[simp]
theorem sum_col_blockOneThree_zero {R : Type*} [AddCommMonoid R]
    (u : R) (X : Matrix (Fin 3) (Fin 3) R) :
    ∑ i : Fin 4, blockOneThree u X i 0 = u := by
  simp [Fin.sum_univ_four, blockOneThree, finOneThree_symm_eq]

@[simp]
theorem sum_col_blockOneThree_succ {R : Type*} [AddCommMonoid R]
    (u : R) (X : Matrix (Fin 3) (Fin 3) R) (b : Fin 3) :
    ∑ i : Fin 4, blockOneThree u X i b.succ = ∑ a : Fin 3, X a b := by
  fin_cases b <;>
    simp [Fin.sum_univ_four, Fin.sum_univ_three, blockOneThree, finOneThree_symm_eq, add_assoc]

/-- Row sum of `blockTwoTwo U V` along `finSumFinEquiv (Sum.inl a)`. -/
theorem sum_row_blockTwoTwo_inl {R : Type*} [AddCommMonoid R]
    (U V : Matrix (Fin 2) (Fin 2) R) (a : Fin 2) :
    ∑ j : Fin 4, blockTwoTwo U V (finSumFinEquiv (m := 2) (n := 2) (Sum.inl a)) j =
      ∑ b : Fin 2, U a b := by
  fin_cases a <;>
    simp [Fin.sum_univ_four, Fin.sum_univ_two, blockTwoTwo, finTwoTwo_symm_eq]

/-- Row sum of `blockTwoTwo U V` along `finSumFinEquiv (Sum.inr a)`. -/
theorem sum_row_blockTwoTwo_inr {R : Type*} [AddCommMonoid R]
    (U V : Matrix (Fin 2) (Fin 2) R) (a : Fin 2) :
    ∑ j : Fin 4, blockTwoTwo U V (finSumFinEquiv (m := 2) (n := 2) (Sum.inr a)) j =
      ∑ b : Fin 2, V a b := by
  fin_cases a <;>
    simp [Fin.sum_univ_four, Fin.sum_univ_two, blockTwoTwo, finTwoTwo_symm_eq]

/-- Column sum of `blockTwoTwo U V` along `finSumFinEquiv (Sum.inl b)`. -/
theorem sum_col_blockTwoTwo_inl {R : Type*} [AddCommMonoid R]
    (U V : Matrix (Fin 2) (Fin 2) R) (b : Fin 2) :
    ∑ i : Fin 4, blockTwoTwo U V i (finSumFinEquiv (m := 2) (n := 2) (Sum.inl b)) =
      ∑ a : Fin 2, U a b := by
  fin_cases b <;>
    simp [Fin.sum_univ_four, Fin.sum_univ_two, blockTwoTwo, finTwoTwo_symm_eq]

/-- Column sum of `blockTwoTwo U V` along `finSumFinEquiv (Sum.inr b)`. -/
theorem sum_col_blockTwoTwo_inr {R : Type*} [AddCommMonoid R]
    (U V : Matrix (Fin 2) (Fin 2) R) (b : Fin 2) :
    ∑ i : Fin 4, blockTwoTwo U V i (finSumFinEquiv (m := 2) (n := 2) (Sum.inr b)) =
      ∑ a : Fin 2, V a b := by
  fin_cases b <;>
    simp [Fin.sum_univ_four, Fin.sum_univ_two, blockTwoTwo, finTwoTwo_symm_eq]

end BlockDirectSums

/-! ### 5. Exceptional orthogonal classes in `L_1 ⊕ L_3 ⊕ L_4` and `L_1 ⊕ L_2 ⊕ L_5` -/

section ExceptionalClasses

/-- Exceptional `4 × 4` orthogonal class `𝒞_1` in `L_1 ⊕ L_3 ⊕ L_4` (row/column sum `1`). -/
noncomputable def opmClassC₁ : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {M | ∃ c₂ ∈ Set.Icc (-1 : ℝ) (1 / 3), ∃ a₄ : ℝ,
    (a₄ = -(1 / 2) * c₂ + 1 / 2 * Real.sqrt ((1 - 3 * c₂) * (1 + c₂)) ∨
      a₄ = -(1 / 2) * c₂ - 1 / 2 * Real.sqrt ((1 - 3 * c₂) * (1 + c₂))) ∧
    M = Matrix.of ![![-(1 / 2), 1 / 2, 1 / 2, 1 / 2], ![1 / 2, -a₄ - c₂, 1 / 2 + c₂, a₄],
      ![1 / 2, a₄, -a₄ - c₂, 1 / 2 + c₂], ![1 / 2, 1 / 2 + c₂, a₄, -a₄ - c₂]]}

/-- Exceptional `4 × 4` orthogonal class `𝒞_2` in `L_1 ⊕ L_3 ⊕ L_4` (row/column sum `-1`). -/
noncomputable def opmClassC₂ : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {M | ∃ c₂ ∈ Set.Icc (-(1 / 3) : ℝ) 1, ∃ a₄ : ℝ,
    (a₄ = -(1 / 2) * c₂ + 1 / 2 * Real.sqrt ((1 + 3 * c₂) * (1 - c₂)) ∨
      a₄ = -(1 / 2) * c₂ - 1 / 2 * Real.sqrt ((1 + 3 * c₂) * (1 - c₂))) ∧
    M = Matrix.of ![![1 / 2, -(1 / 2), -(1 / 2), -(1 / 2)],
      ![-(1 / 2), -a₄ - c₂, -(1 / 2) + c₂, a₄], ![-(1 / 2), a₄, -a₄ - c₂, -(1 / 2) + c₂],
      ![-(1 / 2), -(1 / 2) + c₂, a₄, -a₄ - c₂]]}

/-- Companion `3 × 3` OPM class `𝒞̄_1` arising from Hadamard conjugation of `𝒞_1`. -/
noncomputable def opmClassCBar₁ : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  {M | ∃ c₂ ∈ Set.Icc (-1 : ℝ) (1 / 3), ∃ a₄ : ℝ,
    (a₄ = -(1 / 2) * c₂ + 1 / 2 * Real.sqrt ((1 - 3 * c₂) * (1 + c₂)) ∨
      a₄ = -(1 / 2) * c₂ - 1 / 2 * Real.sqrt ((1 - 3 * c₂) * (1 + c₂))) ∧
    M = Matrix.of ![![-(1 / 2) - a₄ - c₂, -(1 / 2) + a₄, c₂],
      ![c₂, -(1 / 2) - a₄ - c₂, -(1 / 2) + a₄], ![-(1 / 2) + a₄, c₂, -(1 / 2) - a₄ - c₂]]}

/-- Companion `3 × 3` OPM class `𝒞̄_2` arising from Hadamard conjugation of `𝒞_2`. -/
noncomputable def opmClassCBar₂ : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  {M | ∃ c₂ ∈ Set.Icc (-(1 / 3) : ℝ) 1, ∃ a₄ : ℝ,
    (a₄ = -(1 / 2) * c₂ + 1 / 2 * Real.sqrt ((1 + 3 * c₂) * (1 - c₂)) ∨
      a₄ = -(1 / 2) * c₂ - 1 / 2 * Real.sqrt ((1 + 3 * c₂) * (1 - c₂))) ∧
    M = Matrix.of ![![1 / 2 - a₄ - c₂, 1 / 2 + a₄, c₂], ![c₂, 1 / 2 - a₄ - c₂, 1 / 2 + a₄],
      ![1 / 2 + a₄, c₂, 1 / 2 - a₄ - c₂]]}

theorem opmClassC₁_def : opmClassC₁ = {M | ∃ c₂ ∈ Set.Icc (-1 : ℝ) (1 / 3), ∃ a₄ : ℝ,
    (a₄ = -(1 / 2) * c₂ + 1 / 2 * Real.sqrt ((1 - 3 * c₂) * (1 + c₂)) ∨
      a₄ = -(1 / 2) * c₂ - 1 / 2 * Real.sqrt ((1 - 3 * c₂) * (1 + c₂))) ∧
    M = Matrix.of ![![-(1 / 2), 1 / 2, 1 / 2, 1 / 2], ![1 / 2, -a₄ - c₂, 1 / 2 + c₂, a₄],
      ![1 / 2, a₄, -a₄ - c₂, 1 / 2 + c₂], ![1 / 2, 1 / 2 + c₂, a₄, -a₄ - c₂]]} := by rfl
theorem opmClassC₂_def : opmClassC₂ = {M | ∃ c₂ ∈ Set.Icc (-(1 / 3) : ℝ) 1, ∃ a₄ : ℝ,
    (a₄ = -(1 / 2) * c₂ + 1 / 2 * Real.sqrt ((1 + 3 * c₂) * (1 - c₂)) ∨
      a₄ = -(1 / 2) * c₂ - 1 / 2 * Real.sqrt ((1 + 3 * c₂) * (1 - c₂))) ∧
    M = Matrix.of ![![1 / 2, -(1 / 2), -(1 / 2), -(1 / 2)],
      ![-(1 / 2), -a₄ - c₂, -(1 / 2) + c₂, a₄], ![-(1 / 2), a₄, -a₄ - c₂, -(1 / 2) + c₂],
      ![-(1 / 2), -(1 / 2) + c₂, a₄, -a₄ - c₂]]} := by rfl
theorem opmClassCBar₁_def : opmClassCBar₁ = {M | ∃ c₂ ∈ Set.Icc (-1 : ℝ) (1 / 3), ∃ a₄ : ℝ,
    (a₄ = -(1 / 2) * c₂ + 1 / 2 * Real.sqrt ((1 - 3 * c₂) * (1 + c₂)) ∨
      a₄ = -(1 / 2) * c₂ - 1 / 2 * Real.sqrt ((1 - 3 * c₂) * (1 + c₂))) ∧
    M = Matrix.of ![![-(1 / 2) - a₄ - c₂, -(1 / 2) + a₄, c₂],
      ![c₂, -(1 / 2) - a₄ - c₂, -(1 / 2) + a₄], ![-(1 / 2) + a₄, c₂, -(1 / 2) - a₄ - c₂]]} := by
  rfl
theorem opmClassCBar₂_def : opmClassCBar₂ = {M | ∃ c₂ ∈ Set.Icc (-(1 / 3) : ℝ) 1, ∃ a₄ : ℝ,
    (a₄ = -(1 / 2) * c₂ + 1 / 2 * Real.sqrt ((1 + 3 * c₂) * (1 - c₂)) ∨
      a₄ = -(1 / 2) * c₂ - 1 / 2 * Real.sqrt ((1 + 3 * c₂) * (1 - c₂))) ∧
    M = Matrix.of ![![1 / 2 - a₄ - c₂, 1 / 2 + a₄, c₂], ![c₂, 1 / 2 - a₄ - c₂, 1 / 2 + a₄],
      ![1 / 2 + a₄, c₂, 1 / 2 - a₄ - c₂]]} := by rfl

@[simp, grind =] theorem mem_opmClassC₁_iff {M : Matrix (Fin 4) (Fin 4) ℝ} :
    M ∈ opmClassC₁ ↔ ∃ c₂ ∈ Set.Icc (-1 : ℝ) (1 / 3), ∃ a₄ : ℝ,
      (a₄ = -(1 / 2) * c₂ + 1 / 2 * Real.sqrt ((1 - 3 * c₂) * (1 + c₂)) ∨
        a₄ = -(1 / 2) * c₂ - 1 / 2 * Real.sqrt ((1 - 3 * c₂) * (1 + c₂))) ∧
      M = Matrix.of ![![-(1 / 2), 1 / 2, 1 / 2, 1 / 2], ![1 / 2, -a₄ - c₂, 1 / 2 + c₂, a₄],
        ![1 / 2, a₄, -a₄ - c₂, 1 / 2 + c₂], ![1 / 2, 1 / 2 + c₂, a₄, -a₄ - c₂]] := by rfl
@[simp, grind =] theorem mem_opmClassC₂_iff {M : Matrix (Fin 4) (Fin 4) ℝ} :
    M ∈ opmClassC₂ ↔ ∃ c₂ ∈ Set.Icc (-(1 / 3) : ℝ) 1, ∃ a₄ : ℝ,
      (a₄ = -(1 / 2) * c₂ + 1 / 2 * Real.sqrt ((1 + 3 * c₂) * (1 - c₂)) ∨
        a₄ = -(1 / 2) * c₂ - 1 / 2 * Real.sqrt ((1 + 3 * c₂) * (1 - c₂))) ∧
      M = Matrix.of ![![1 / 2, -(1 / 2), -(1 / 2), -(1 / 2)],
        ![-(1 / 2), -a₄ - c₂, -(1 / 2) + c₂, a₄], ![-(1 / 2), a₄, -a₄ - c₂, -(1 / 2) + c₂],
        ![-(1 / 2), -(1 / 2) + c₂, a₄, -a₄ - c₂]] := by rfl
@[simp, grind =] theorem mem_opmClassCBar₁_iff {M : Matrix (Fin 3) (Fin 3) ℝ} :
    M ∈ opmClassCBar₁ ↔ ∃ c₂ ∈ Set.Icc (-1 : ℝ) (1 / 3), ∃ a₄ : ℝ,
      (a₄ = -(1 / 2) * c₂ + 1 / 2 * Real.sqrt ((1 - 3 * c₂) * (1 + c₂)) ∨
        a₄ = -(1 / 2) * c₂ - 1 / 2 * Real.sqrt ((1 - 3 * c₂) * (1 + c₂))) ∧
      M = Matrix.of ![![-(1 / 2) - a₄ - c₂, -(1 / 2) + a₄, c₂],
        ![c₂, -(1 / 2) - a₄ - c₂, -(1 / 2) + a₄],
        ![-(1 / 2) + a₄, c₂, -(1 / 2) - a₄ - c₂]] := by rfl
@[simp, grind =] theorem mem_opmClassCBar₂_iff {M : Matrix (Fin 3) (Fin 3) ℝ} :
    M ∈ opmClassCBar₂ ↔ ∃ c₂ ∈ Set.Icc (-(1 / 3) : ℝ) 1, ∃ a₄ : ℝ,
      (a₄ = -(1 / 2) * c₂ + 1 / 2 * Real.sqrt ((1 + 3 * c₂) * (1 - c₂)) ∨
        a₄ = -(1 / 2) * c₂ - 1 / 2 * Real.sqrt ((1 + 3 * c₂) * (1 - c₂))) ∧
      M = Matrix.of ![![1 / 2 - a₄ - c₂, 1 / 2 + a₄, c₂], ![c₂, 1 / 2 - a₄ - c₂, 1 / 2 + a₄],
        ![1 / 2 + a₄, c₂, 1 / 2 - a₄ - c₂]] := by rfl

/-- Symmetric `4 × 4` matrix `(11 : K)⁻¹ • [[10, -2, -1, 4], …]` in `L_1 ⊕ L_2 ⊕ L_5` that is
orthogonal over characteristic not `11` yet neither permutative nor permutation/Hadamard-equivalent
to a nontrivial block direct sum of OPMs. -/
def conclusionMatrixM (K : Type*) [DivisionRing K] : Matrix (Fin 4) (Fin 4) K :=
  (11 : K)⁻¹ • Matrix.of ![![10, -2, -1, 4], ![-2, 7, -2, 8], ![-1, -2, 10, 4], ![4, 8, 4, -5]]

theorem conclusionMatrixM_def (K : Type*) [DivisionRing K] :
    conclusionMatrixM K =
      (11 : K)⁻¹ •
        Matrix.of ![![10, -2, -1, 4], ![-2, 7, -2, 8], ![-1, -2, 10, 4], ![4, 8, 4, -5]] := by
  rfl

/-- Explicit `4 × 4` entry formula for `conclusionMatrixM K`. -/
theorem conclusionMatrixM_eq_of (K : Type*) [DivisionRing K] :
    conclusionMatrixM K = Matrix.of
      ![![(11 : K)⁻¹ * 10, (11 : K)⁻¹ * (-2), (11 : K)⁻¹ * (-1), (11 : K)⁻¹ * 4],
        ![(11 : K)⁻¹ * (-2), (11 : K)⁻¹ * 7, (11 : K)⁻¹ * (-2), (11 : K)⁻¹ * 8],
        ![(11 : K)⁻¹ * (-1), (11 : K)⁻¹ * (-2), (11 : K)⁻¹ * 10, (11 : K)⁻¹ * 4],
        ![(11 : K)⁻¹ * 4, (11 : K)⁻¹ * 8, (11 : K)⁻¹ * 4, (11 : K)⁻¹ * (-5)]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conclusionMatrixM]

end ExceptionalClasses

end Papers.arxiv_2303_06467
