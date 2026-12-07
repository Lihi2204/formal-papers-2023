module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoon Hong, Jing Yang, "Parametric
   "Non-nested" Discriminants for Multiplicities of Univariate Polynomials", arXiv:2301.00315
   (v3), https://arxiv.org/abs/2301.00315, DOI: https://doi.org/10.1007/s11425-023-2143-3.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Data.List.Lex
public import PaperLib.Combinatorics.Young.RowLens

/-!
# Multiplicity Vectors, Partitions, Conjugates, and Lexicographic Order

This module formalizes the combinatorial and polynomial root-multiplicity foundations for
parametric non-nested multiplicity discriminants of univariate polynomials in Lean with standard
axioms:

1. **Potential Multiplicity Vectors $\mathcal{M}(n)$**:
   `IsMultiplicityVector n μ` characterizes weakly decreasing lists of positive natural numbers
   summing to $n$. We construct the bijection `partitionEquivMultiplicityVector n` with Mathlib's
   `Nat.Partition n` via `partitionToList` and `listToPartition`, define the finite set
   `potentialMultiplicityVectors n`, and compute `potentialMultiplicityVectors 5` explicitly.
2. **Multiplicity Vector of a Polynomial $\mathrm{mult}(F)$**:
   `multiplicityVector F` collects the root multiplicities of a univariate polynomial $F$ sorted
   in weakly decreasing order. When $F$ splits, `multiplicityVector F` lies in
   `potentialMultiplicityVectors F.natDegree`, and `multiplicityVector F = μ` is characterized
   by the root factorization $F = a_n \prod_{i=1}^m (X - r_i)^{\mu_i}$ with distinct roots $r_i$
   and weakly decreasing positive exponents $\mu_i$. We also verify the degree-$5$ example
   $F = X^5 - 5X^4 + 7X^3 + X^2 - 8X + 4 = (X - 1)^2 (X + 1)^1 (X - 2)^2$ having
   $\mathrm{mult}(F) = (2, 2, 1)$.
3. **Conjugate Partition $\overline{\boldsymbol{\mu}}$**:
   `conjugateVec μ` maps $\boldsymbol{\mu} = (\mu_1, \dots, \mu_m)$ to
   $\overline{\boldsymbol{\mu}} = (\overline{\mu}_1, \dots, \overline{\mu}_s)$ where $s = \mu_1$
   and $\overline{\mu}_i = \#\{j : \mu_j \ge i\}$. We bridge `conjugateVec` to
   `YoungDiagram.transpose` and `Nat.Partition.conjugate`, prove that `conjugateVec` is an
   involution on `IsMultiplicityVector n`, establish the mutual conjugate counting identities and
   the index characterization `i + 1 ≤ μ[j] ↔ j < (conjugateVec μ)[i]`, and evaluate all seven
   conjugates for $n = 5$.
4. **Lexicographic Order $\prec_{\mathrm{lex}}$ on $\mathcal{M}(n)$**:
   `LexLT γ lam` (`List.Lex (· < ·) γ lam`) defines a strict total order on lists and on
   `potentialMultiplicityVectors n`. Because distinct multiplicity vectors of the same degree $n$
   have equal positive sums, neither can be a prefix of the other; thus `LexLT γ lam` is
   characterized by the first index $\ell$ where $\gamma$ and $\lambda$ differ, yielding the
   strict partial-sum inequality
   $\gamma_1 + \cdots + \gamma_\ell < \lambda_1 + \cdots + \lambda_\ell$.

## Main declarations

- `IsMultiplicityVector`, `partitionToList`, `listToPartition`,
  `partitionEquivMultiplicityVector`, `potentialMultiplicityVectors`,
  `potentialMultiplicityVectors_five`
- `multiplicityVector`, `isMultiplicityVector_multiplicityVector`,
  `multiplicityVector_C_mul_prod_X_sub_C_pow`, `exists_roots_of_multiplicityVector_eq`,
  `examplePoly2_2`, `multiplicityVector_examplePoly2_2`
- `conjugateVec`, `rowLens_transpose_ofRowLens`, `conjugateVec_partitionToList`,
  `isMultiplicityVector_conjugateVec`, `conjugateVec_conjugateVec`, `headI_conjugateVec`,
  `le_getElem_iff_lt_conjugateVec`, `mutual_conjugate_countP_left`,
  `mutual_conjugate_countP_right`
- `LexLT`, `lexLT_iff_exists_first_diff`, `sum_take_eq_of_forall_getElem_eq`,
  `sum_take_succ_lt_of_first_diff`, `exists_sum_take_lt_of_lexLT`

## Source correspondence

Source file: `SCM-2023-0009.tex`

- Definition 2.1 (Multiplicity vector): `multiplicityVector`,
  `isMultiplicityVector_multiplicityVector`, `natDegree_C_mul_prod_X_sub_C_pow`,
  `leadingCoeff_C_mul_prod_X_sub_C_pow`, `multiplicityVector_C_mul_prod_X_sub_C_pow`,
  `exists_roots_of_multiplicityVector_eq`.
- Example 2.2: `examplePoly2_2`, `examplePoly2_2_eq_prod`, `natDegree_examplePoly2_2`,
  `multiplicityVector_examplePoly2_2`.
- Definition 2.3 (Potential multiplicity vectors $\mathcal{M}(n)$): `IsMultiplicityVector`,
  `partitionToList`, `listToPartition`, `partitionEquivMultiplicityVector`,
  `potentialMultiplicityVectors`, `mem_potentialMultiplicityVectors_iff`.
- Example 2.4 ($\mathcal{M}(5)$): `isMultiplicityVector_five_iff`,
  `potentialMultiplicityVectors_five`, `card_potentialMultiplicityVectors_five`.
- Definition 3.4 (Conjugate $\overline{\boldsymbol{\mu}}$): `conjugateVec`,
  `length_conjugateVec`, `getElem_conjugateVec`, `getElem_conjugateVec_eq_card_filter`,
  `isMultiplicityVector_conjugateVec`.
- Section 4.2, Unnumbered Lemma (line 1070, $\overline{\overline{\gamma}} = \gamma$ and mutual
  conjugate counts): `conjugateVec_conjugateVec`, `mutual_conjugate_countP_left`,
  `mutual_conjugate_countP_right`, `le_getElem_iff_lt_conjugateVec`, `headI_conjugateVec`.
- Section 3 (Theorem 3.5) and Section 4.2 (Lemma 4.6 Step 6, lines 1747–1752, lexicographic order
  and partial-sum inequality): `LexLT`, `lexLT_iff_exists_first_diff`,
  `sum_take_eq_of_forall_getElem_eq`, `sum_take_succ_lt_of_first_diff`,
  `exists_sum_take_lt_of_lexLT`.
-/

@[expose] public section

open Polynomial

namespace Papers.arxiv_2301_00315

/-! ### Section 1: Potential Multiplicity Vectors $\mathcal{M}(n)$ -/

/-- A list $\boldsymbol{\mu} = (\mu_1, \dots, \mu_m)$ of natural numbers is a potential
multiplicity vector of degree $n$ (an element of $\mathcal{M}(n)$) if its entries are weakly
decreasing ($\mu_1 \ge \cdots \ge \mu_m$), strictly positive ($\mu_i > 0$), and sum to $n$. -/
def IsMultiplicityVector (n : ℕ) (μ : List ℕ) : Prop :=
  μ.Pairwise (· ≥ ·) ∧ (∀ x ∈ μ, 0 < x) ∧ μ.sum = n

/-- Unfolding characterization of `IsMultiplicityVector`. -/
@[grind =]
theorem isMultiplicityVector_iff (n : ℕ) (μ : List ℕ) :
    IsMultiplicityVector n μ ↔ μ.Pairwise (· ≥ ·) ∧ (∀ x ∈ μ, 0 < x) ∧ μ.sum = n :=
  Iff.rfl

/-- Decidability of `IsMultiplicityVector n μ`. -/
instance instDecidableIsMultiplicityVector (n : ℕ) (μ : List ℕ) :
    Decidable (IsMultiplicityVector n μ) := by
  unfold IsMultiplicityVector
  infer_instance

namespace IsMultiplicityVector

/-- A potential multiplicity vector is pairwise weakly decreasing. -/
theorem pairwise {n : ℕ} {μ : List ℕ} (h : IsMultiplicityVector n μ) :
    μ.Pairwise (· ≥ ·) :=
  h.1

/-- A potential multiplicity vector is sorted in weakly decreasing order (`List.SortedGE`). -/
theorem sortedGE {n : ℕ} {μ : List ℕ} (h : IsMultiplicityVector n μ) :
    μ.SortedGE :=
  h.1.sortedGE

/-- Every entry of a potential multiplicity vector is strictly positive. -/
theorem pos {n : ℕ} {μ : List ℕ} (h : IsMultiplicityVector n μ) {x : ℕ} (hx : x ∈ μ) :
    0 < x :=
  h.2.1 x hx

/-- The entries of a potential multiplicity vector in $\mathcal{M}(n)$ sum to $n$. -/
theorem sum_eq {n : ℕ} {μ : List ℕ} (h : IsMultiplicityVector n μ) :
    μ.sum = n :=
  h.2.2

/-- The only potential multiplicity vector of degree $0$ is the empty list. -/
@[simp]
theorem zero_iff {μ : List ℕ} :
    IsMultiplicityVector 0 μ ↔ μ = [] := by
  refine ⟨fun h => ?_, ?_⟩
  · rcases μ with _ | ⟨a, μ⟩
    · rfl
    · have ha : 0 < a := h.pos List.mem_cons_self
      have hsum := h.sum_eq
      simp only [List.sum_cons] at hsum
      omega
  · rintro rfl
    simp [IsMultiplicityVector]

/-- For $n > 0$, any $\boldsymbol{\mu} \in \mathcal{M}(n)$ is non-empty. -/
theorem ne_nil {n : ℕ} {μ : List ℕ} (h : IsMultiplicityVector n μ) (hn : 0 < n) :
    μ ≠ [] := by
  rintro rfl
  have := h.sum_eq
  simp only [List.sum_nil] at this
  omega

/-- For $n > 0$, any $\boldsymbol{\mu} \in \mathcal{M}(n)$ has positive length. -/
theorem length_pos {n : ℕ} {μ : List ℕ} (h : IsMultiplicityVector n μ) (hn : 0 < n) :
    0 < μ.length :=
  List.length_pos_iff.mpr (h.ne_nil hn)

/-- Every indexed entry $\mu_i$ of $\boldsymbol{\mu} \in \mathcal{M}(n)$ is strictly positive. -/
theorem getElem_pos {n : ℕ} {μ : List ℕ} (h : IsMultiplicityVector n μ)
    (i : ℕ) (hi : i < μ.length) :
    0 < μ[i] :=
  h.pos (List.getElem_mem hi)

/-- Entries of $\boldsymbol{\mu} \in \mathcal{M}(n)$ are weakly decreasing with respect to
the index: if $i \le j$, then $\mu_j \le \mu_i$. -/
theorem getElem_le_getElem {n : ℕ} {μ : List ℕ} (h : IsMultiplicityVector n μ)
    {i j : ℕ} (hij : i ≤ j) (hj : j < μ.length) :
    μ[j] ≤ μ[i]'(hij.trans_lt hj) :=
  h.sortedGE.getElem_ge_getElem_of_le hij

/-- The indexing map $i \mapsto \mu_i$ on `Fin μ.length` is antitone. -/
theorem antitone_getElem {n : ℕ} {μ : List ℕ} (h : IsMultiplicityVector n μ) :
    Antitone (fun i : Fin μ.length => μ[i.1]) :=
  fun i j hij => h.getElem_le_getElem (i := i.1) (j := j.1) hij j.2

/-- For $n > 0$, the head `μ.headI` of $\boldsymbol{\mu} \in \mathcal{M}(n)$ equals $\mu_0$. -/
theorem headI_eq_getElem_zero {n : ℕ} {μ : List ℕ} (h : IsMultiplicityVector n μ) (hn : 0 < n) :
    μ.headI = μ[0]'(h.length_pos hn) := by
  rcases μ with _ | ⟨a, μ⟩
  · exact absurd rfl (h.ne_nil hn)
  · rfl

/-- For $n > 0$, the first (maximal) entry `μ.headI` of $\boldsymbol{\mu} \in \mathcal{M}(n)$
is strictly positive. -/
theorem headI_pos {n : ℕ} {μ : List ℕ} (h : IsMultiplicityVector n μ) (hn : 0 < n) :
    0 < μ.headI := by
  rw [h.headI_eq_getElem_zero hn]
  exact h.getElem_pos 0 (h.length_pos hn)

/-- Every indexed entry $\mu_i$ of $\boldsymbol{\mu} \in \mathcal{M}(n)$ is bounded above by
`μ.headI` ($\mu_1 = \max_{1 \le i \le m} \mu_i$). -/
theorem getElem_le_headI {n : ℕ} {μ : List ℕ} (h : IsMultiplicityVector n μ)
    (i : ℕ) (hi : i < μ.length) :
    μ[i] ≤ μ.headI := by
  rcases μ with _ | ⟨a, μ⟩
  · simp at hi
  · simpa using h.getElem_le_getElem (Nat.zero_le i) hi

/-- Every member of $\boldsymbol{\mu} \in \mathcal{M}(n)$ is bounded above by `μ.headI`. -/
theorem le_headI {n : ℕ} {μ : List ℕ} (h : IsMultiplicityVector n μ) {x : ℕ} (hx : x ∈ μ) :
    x ≤ μ.headI := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact h.getElem_le_headI i hi

/-- The number of parts $m$ of $\boldsymbol{\mu} \in \mathcal{M}(n)$ satisfies $m \le n$. -/
theorem length_le {n : ℕ} {μ : List ℕ} (h : IsMultiplicityVector n μ) :
    μ.length ≤ n := by
  have h1 : ∀ x ∈ μ, 1 ≤ x := fun x hx => h.pos hx
  rw [← h.sum_eq]
  have hle : ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.length_cons, List.sum_cons]
      have ha : 1 ≤ a := hl a List.mem_cons_self
      have htl : l.length ≤ l.sum := ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
      omega
  exact hle h1

/-- The first entry `μ.headI` of $\boldsymbol{\mu} \in \mathcal{M}(n)$ satisfies
$\mu_1 \le n$. -/
theorem headI_le {n : ℕ} {μ : List ℕ} (h : IsMultiplicityVector n μ) :
    μ.headI ≤ n := by
  rcases μ with _ | ⟨a, μ⟩
  · simp
  · have hsum := h.sum_eq
    simp only [List.headI_cons, List.sum_cons] at hsum ⊢
    omega

end IsMultiplicityVector

/-- For $n > 0$, the single-part list `[n]` belongs to $\mathcal{M}(n)$. -/
theorem isMultiplicityVector_singleton {n : ℕ} (hn : 0 < n) :
    IsMultiplicityVector n [n] := by
  refine ⟨List.pairwise_singleton _ _, ?_, by simp⟩
  intro x hx
  simp only [List.mem_singleton] at hx
  omega

/-- The $n$-element list `[1, ..., 1]` of ones belongs to $\mathcal{M}(n)$. -/
theorem isMultiplicityVector_replicate_one (n : ℕ) :
    IsMultiplicityVector n (List.replicate n 1) := by
  refine ⟨List.pairwise_replicate.mpr (Or.inr (le_refl 1)), ?_, by simp⟩
  intro x hx
  rw [List.eq_of_mem_replicate hx]
  exact Nat.one_pos

/-- Convert a partition `p : Nat.Partition n` to its weakly decreasing list of parts. -/
def partitionToList {n : ℕ} (p : Nat.Partition n) : List ℕ :=
  p.parts.sort (· ≥ ·)

/-- The row lengths of `YoungDiagram.ofPartition p` coincide with `partitionToList p`. -/
theorem rowLens_ofPartition_eq_partitionToList {n : ℕ} (p : Nat.Partition n) :
    (YoungDiagram.ofPartition p).rowLens = partitionToList p :=
  YoungDiagram.rowLens_ofPartition_eq_sort_parts p

/-- Coercing `partitionToList p` back to a multiset recovers `p.parts`. -/
@[simp]
theorem coe_partitionToList {n : ℕ} (p : Nat.Partition n) :
    (partitionToList p : Multiset ℕ) = p.parts :=
  Multiset.sort_eq p.parts (· ≥ ·)

/-- For every partition `p : Nat.Partition n`, `partitionToList p` satisfies
`IsMultiplicityVector n`. -/
theorem isMultiplicityVector_partitionToList {n : ℕ} (p : Nat.Partition n) :
    IsMultiplicityVector n (partitionToList p) := by
  refine ⟨Multiset.pairwise_sort p.parts (· ≥ ·), ?_, ?_⟩
  · intro x hx
    rw [partitionToList, Multiset.mem_sort] at hx
    exact p.parts_pos hx
  · rw [← Multiset.sum_coe, coe_partitionToList, p.parts_sum]

/-- `partitionToList` is injective on `Nat.Partition n`. -/
theorem partitionToList_injective {n : ℕ} :
    Function.Injective (partitionToList (n := n)) := by
  intro p q h
  ext
  rw [← coe_partitionToList p, ← coe_partitionToList q, h]

/-- Convert a list `μ` satisfying `IsMultiplicityVector n μ` to a `Nat.Partition n`. -/
def listToPartition {n : ℕ} (μ : List ℕ) (hμ : IsMultiplicityVector n μ) : Nat.Partition n where
  parts := ↑μ
  parts_pos hx := hμ.pos (Multiset.mem_coe.mp hx)
  parts_sum := by simpa using hμ.sum_eq

/-- The underlying multiset of `listToPartition μ hμ` is `↑μ`. -/
@[simp]
theorem listToPartition_parts {n : ℕ} (μ : List ℕ) (hμ : IsMultiplicityVector n μ) :
    (listToPartition μ hμ).parts = ↑μ :=
  rfl

/-- Sorting a list that is already `Pairwise (· ≥ ·)` via `Multiset.sort (· ≥ ·)` returns the
original list. -/
theorem sort_coe_eq_self_of_pairwise {μ : List ℕ} (hμ : μ.Pairwise (· ≥ ·)) :
    (↑μ : Multiset ℕ).sort (· ≥ ·) = μ := by
  rw [Multiset.coe_sort]
  exact List.mergeSort_eq_self _ hμ

/-- `partitionToList` is a left inverse to `listToPartition`. -/
@[simp]
theorem partitionToList_listToPartition {n : ℕ} (μ : List ℕ) (hμ : IsMultiplicityVector n μ) :
    partitionToList (listToPartition μ hμ) = μ :=
  sort_coe_eq_self_of_pairwise hμ.pairwise

/-- `listToPartition` is a left inverse to `partitionToList`. -/
@[simp]
theorem listToPartition_partitionToList {n : ℕ} (p : Nat.Partition n) :
    listToPartition (partitionToList p) (isMultiplicityVector_partitionToList p) = p := by
  ext
  simp

/-- Equivalence between `Nat.Partition n` and the subtype of lists satisfying
`IsMultiplicityVector n`. -/
def partitionEquivMultiplicityVector (n : ℕ) :
    Nat.Partition n ≃ { μ : List ℕ // IsMultiplicityVector n μ } where
  toFun p := ⟨partitionToList p, isMultiplicityVector_partitionToList p⟩
  invFun μ := listToPartition μ.1 μ.2
  left_inv p := listToPartition_partitionToList p
  right_inv μ := Subtype.ext (partitionToList_listToPartition μ.1 μ.2)

@[simp]
theorem partitionEquivMultiplicityVector_apply {n : ℕ} (p : Nat.Partition n) :
    (partitionEquivMultiplicityVector n p).1 = partitionToList p :=
  rfl

@[simp]
theorem partitionEquivMultiplicityVector_symm_apply {n : ℕ}
    (μ : { μ : List ℕ // IsMultiplicityVector n μ }) :
    (partitionEquivMultiplicityVector n).symm μ = listToPartition μ.1 μ.2 :=
  rfl

/-- The finite set $\mathcal{M}(n)$ of all potential multiplicity vectors of degree $n$, defined
as the image of `Finset.univ : Finset (Nat.Partition n)` under `partitionToList`. -/
def potentialMultiplicityVectors (n : ℕ) : Finset (List ℕ) :=
  (Finset.univ : Finset (Nat.Partition n)).image partitionToList

/-- A list $\boldsymbol{\mu}$ belongs to $\mathcal{M}(n)$ if and only if it satisfies
`IsMultiplicityVector n μ`. -/
@[simp, grind =]
theorem mem_potentialMultiplicityVectors_iff {n : ℕ} {μ : List ℕ} :
    μ ∈ potentialMultiplicityVectors n ↔ IsMultiplicityVector n μ := by
  rw [potentialMultiplicityVectors, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, -, rfl⟩
    exact isMultiplicityVector_partitionToList p
  · intro hμ
    exact ⟨listToPartition μ hμ, Finset.mem_univ _, partitionToList_listToPartition μ hμ⟩

/-- The finite set $\mathcal{M}(n)$ of potential multiplicity vectors is nonempty for every $n$. -/
theorem potentialMultiplicityVectors_nonempty (n : ℕ) :
    (potentialMultiplicityVectors n).Nonempty :=
  ⟨List.replicate n 1,
    mem_potentialMultiplicityVectors_iff.mpr (isMultiplicityVector_replicate_one n)⟩

/-- For $n > 0$, `[n] ∈ potentialMultiplicityVectors n`. -/
theorem singleton_mem_potentialMultiplicityVectors {n : ℕ} (hn : 0 < n) :
    [n] ∈ potentialMultiplicityVectors n :=
  mem_potentialMultiplicityVectors_iff.mpr (isMultiplicityVector_singleton hn)

/-- For every $n$, `List.replicate n 1 ∈ potentialMultiplicityVectors n`. -/
theorem replicate_one_mem_potentialMultiplicityVectors (n : ℕ) :
    List.replicate n 1 ∈ potentialMultiplicityVectors n :=
  mem_potentialMultiplicityVectors_iff.mpr (isMultiplicityVector_replicate_one n)

/-- Exhaustive classification of the potential multiplicity vectors of degree $5$. -/
theorem isMultiplicityVector_five_iff (μ : List ℕ) :
    IsMultiplicityVector 5 μ ↔
      μ ∈ ({[1, 1, 1, 1, 1], [2, 1, 1, 1], [2, 2, 1], [3, 1, 1], [3, 2], [4, 1], [5]} :
        Finset (List ℕ)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hpw, hpos, hsum⟩ := h
    rcases μ with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, μ⟩⟩⟩⟩⟩⟩
    · simp at hsum
    · simp only [List.sum_cons, List.sum_nil] at hsum
      simp only [Finset.mem_insert, Finset.mem_singleton, List.cons.injEq, and_true]
      omega
    · have ha : 0 < a := hpos a (by simp)
      have hb : 0 < b := hpos b (by simp)
      have hab : a ≥ b := (List.pairwise_cons.mp hpw).1 b (by simp)
      simp only [List.sum_cons, List.sum_nil] at hsum
      simp only [Finset.mem_insert, Finset.mem_singleton, List.cons.injEq, and_true, reduceCtorEq,
        and_false, or_false]
      omega
    · have ha : 0 < a := hpos a (by simp)
      have hb : 0 < b := hpos b (by simp)
      have hc : 0 < c := hpos c (by simp)
      have hab : a ≥ b := (List.pairwise_cons.mp hpw).1 b (by simp)
      have hbc : b ≥ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 c (by simp)
      simp only [List.sum_cons, List.sum_nil] at hsum
      simp only [Finset.mem_insert, Finset.mem_singleton, List.cons.injEq, and_true, reduceCtorEq,
        and_false, or_false]
      omega
    · have ha : 0 < a := hpos a (by simp)
      have hb : 0 < b := hpos b (by simp)
      have hc : 0 < c := hpos c (by simp)
      have hd : 0 < d := hpos d (by simp)
      have hab : a ≥ b := (List.pairwise_cons.mp hpw).1 b (by simp)
      have hbc : b ≥ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 c (by simp)
      have hcd : c ≥ d :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).1 d
          (by simp)
      simp only [List.sum_cons, List.sum_nil] at hsum
      simp only [Finset.mem_insert, Finset.mem_singleton, List.cons.injEq, and_true, reduceCtorEq,
        and_false, or_false]
      omega
    · have ha : 0 < a := hpos a (by simp)
      have hb : 0 < b := hpos b (by simp)
      have hc : 0 < c := hpos c (by simp)
      have hd : 0 < d := hpos d (by simp)
      have he : 0 < e := hpos e (by simp)
      have hab : a ≥ b := (List.pairwise_cons.mp hpw).1 b (by simp)
      have hbc : b ≥ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 c (by simp)
      have hcd : c ≥ d :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).1 d
          (by simp)
      have hde : d ≥ e :=
        (List.pairwise_cons.mp
          (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).2).1 e
          (by simp)
      simp only [List.sum_cons, List.sum_nil] at hsum
      simp only [Finset.mem_insert, Finset.mem_singleton, List.cons.injEq, and_true, reduceCtorEq,
        and_false, or_false]
      omega
    · have ha : 0 < a := hpos a (by simp)
      have hb : 0 < b := hpos b (by simp)
      have hc : 0 < c := hpos c (by simp)
      have hd : 0 < d := hpos d (by simp)
      have he : 0 < e := hpos e (by simp)
      have hf : 0 < f := hpos f (by simp)
      simp only [List.sum_cons] at hsum
      omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Explicit evaluation of $\mathcal{M}(5)$:
$\mathcal{M}(5) = \{(1,1,1,1,1), (2,1,1,1), (2,2,1), (3,1,1), (3,2), (4,1), (5)\}$. -/
theorem potentialMultiplicityVectors_five :
    potentialMultiplicityVectors 5 =
      {[1, 1, 1, 1, 1], [2, 1, 1, 1], [2, 2, 1], [3, 1, 1], [3, 2], [4, 1], [5]} := by
  ext μ
  rw [mem_potentialMultiplicityVectors_iff, isMultiplicityVector_five_iff]

/-- The set $\mathcal{M}(5)$ of potential multiplicity vectors of degree $5$ has cardinality $7$. -/
theorem card_potentialMultiplicityVectors_five :
    (potentialMultiplicityVectors 5).card = 7 := by
  rw [potentialMultiplicityVectors_five]
  decide

/-! ### Section 2: Multiplicity Vector of a Polynomial $\mathrm{mult}(F)$ -/

/-- The multiplicity vector $\mathrm{mult}(F) = (\mu_1, \dots, \mu_m)$ of a polynomial $F \in K[X]$
over an integral domain $K$, defined by sorting the root multiplicities of the distinct roots of $F$
in weakly decreasing order $\mu_1 \ge \cdots \ge \mu_m > 0$. -/
noncomputable def multiplicityVector {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K]
    (F : K[X]) : List ℕ :=
  (F.roots.dedup.map (fun r => F.roots.count r)).sort (· ≥ ·)

/-- Unfolding lemma for `multiplicityVector`. -/
theorem multiplicityVector_def {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K] (F : K[X]) :
    multiplicityVector F = (F.roots.dedup.map (fun r => F.roots.count r)).sort (· ≥ ·) :=
  rfl

/-- As a multiset, `multiplicityVector F` consists of the root counts `F.roots.count r` over the
distinct roots `r ∈ F.roots.dedup`. -/
@[simp]
theorem coe_multiplicityVector {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K] (F : K[X]) :
    (multiplicityVector F : Multiset ℕ) = F.roots.dedup.map (fun r => F.roots.count r) :=
  Multiset.sort_eq _ (· ≥ ·)

/-- The multiplicity vector `multiplicityVector F` is pairwise weakly decreasing. -/
theorem pairwise_multiplicityVector {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K]
    (F : K[X]) :
    (multiplicityVector F).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ (· ≥ ·)

/-- Every entry of `multiplicityVector F` is strictly positive. -/
theorem pos_of_mem_multiplicityVector {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K]
    {F : K[X]} {x : ℕ} (hx : x ∈ multiplicityVector F) :
    0 < x := by
  rw [multiplicityVector, Multiset.mem_sort, Multiset.mem_map] at hx
  obtain ⟨r, hr, rfl⟩ := hx
  exact Multiset.count_pos.mpr (Multiset.mem_dedup.mp hr)

/-- The sum of the entries of `multiplicityVector F` equals the total number of roots of $F$
counted with multiplicity (`Multiset.card F.roots`). -/
@[simp]
theorem sum_multiplicityVector_eq_card_roots {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K]
    (F : K[X]) :
    (multiplicityVector F).sum = Multiset.card F.roots := by
  rw [← Multiset.sum_coe, coe_multiplicityVector]
  change ∑ r ∈ F.roots.toFinset, F.roots.count r = Multiset.card F.roots
  exact Multiset.toFinset_sum_count_eq F.roots

/-- The length of `multiplicityVector F` equals the number of distinct roots of $F$. -/
@[simp]
theorem length_multiplicityVector {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K]
    (F : K[X]) :
    (multiplicityVector F).length = F.roots.toFinset.card := by
  rw [multiplicityVector, Multiset.length_sort, Multiset.card_map]
  rfl

/-- For any polynomial $F \in K[X]$, `multiplicityVector F` is a valid multiplicity vector of
degree `Multiset.card F.roots`. -/
theorem isMultiplicityVector_card_roots_multiplicityVector {K : Type*} [CommRing K] [IsDomain K]
    [DecidableEq K] (F : K[X]) :
    IsMultiplicityVector (Multiset.card F.roots) (multiplicityVector F) :=
  ⟨pairwise_multiplicityVector F, fun _ hx => pos_of_mem_multiplicityVector hx,
    sum_multiplicityVector_eq_card_roots F⟩

/-- If $F \in K[X]$ splits over $K$, the entries of `multiplicityVector F` sum to `F.natDegree`. -/
theorem sum_multiplicityVector_of_splits {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K]
    {F : K[X]} (hF : F.Splits) :
    (multiplicityVector F).sum = F.natDegree := by
  rw [sum_multiplicityVector_eq_card_roots, hF.natDegree_eq_card_roots]

/-- If $F \in K[X]$ splits over $K$, then `multiplicityVector F` satisfies
`IsMultiplicityVector F.natDegree`. -/
theorem isMultiplicityVector_multiplicityVector {K : Type*} [CommRing K] [IsDomain K]
    [DecidableEq K] {F : K[X]} (hF : F.Splits) :
    IsMultiplicityVector F.natDegree (multiplicityVector F) := by
  rw [hF.natDegree_eq_card_roots]
  exact isMultiplicityVector_card_roots_multiplicityVector F

/-- If $F \in K[X]$ splits over $K$, then $\mathrm{mult}(F) \in \mathcal{M}(\deg F)$. -/
theorem multiplicityVector_mem_potentialMultiplicityVectors {K : Type*} [CommRing K] [IsDomain K]
    [DecidableEq K] {F : K[X]} (hF : F.Splits) :
    multiplicityVector F ∈ potentialMultiplicityVectors F.natDegree :=
  mem_potentialMultiplicityVectors_iff.mpr (isMultiplicityVector_multiplicityVector hF)

/-- Over an algebraically closed field $K$ (such as $\mathbb{C}$), every polynomial $F \in K[X]$
has `IsMultiplicityVector F.natDegree (multiplicityVector F)`. -/
theorem isMultiplicityVector_multiplicityVector_of_isAlgClosed {K : Type*} [Field K]
    [IsAlgClosed K] [DecidableEq K] (F : K[X]) :
    IsMultiplicityVector F.natDegree (multiplicityVector F) :=
  isMultiplicityVector_multiplicityVector (IsAlgClosed.splits F)

/-- Over an algebraically closed field $K$ (such as $\mathbb{C}$), every polynomial $F \in K[X]$
satisfies $\mathrm{mult}(F) \in \mathcal{M}(\deg F)$. -/
theorem multiplicityVector_mem_potentialMultiplicityVectors_of_isAlgClosed {K : Type*} [Field K]
    [IsAlgClosed K] [DecidableEq K] (F : K[X]) :
    multiplicityVector F ∈ potentialMultiplicityVectors F.natDegree :=
  multiplicityVector_mem_potentialMultiplicityVectors (IsAlgClosed.splits F)

/-- A product of powers of linear factors $\prod_{i=1}^m (X - r_i)^{\mu_i}$ over an integral domain
is monic. -/
theorem monic_prod_X_sub_C_pow {K : Type*} [CommRing K] {m : ℕ} (r : Fin m → K) (μ : Fin m → ℕ) :
    (∏ i : Fin m, (X - C (r i)) ^ (μ i)).Monic :=
  monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C (r i)).pow (μ i)

/-- A product $a_n \prod_{i=1}^m (X - r_i)^{\mu_i}$ with $a_n \ne 0$ is nonzero. -/
theorem C_mul_prod_X_sub_C_pow_ne_zero {K : Type*} [CommRing K] [IsDomain K] {m : ℕ}
    {a_n : K} (han : a_n ≠ 0) (r : Fin m → K) (μ : Fin m → ℕ) :
    C a_n * (∏ i : Fin m, (X - C (r i)) ^ (μ i)) ≠ 0 :=
  mul_ne_zero (C_ne_zero.mpr han) (monic_prod_X_sub_C_pow r μ).ne_zero

/-- The degree of $a_n \prod_{i=1}^m (X - r_i)^{\mu_i}$ (with $a_n \ne 0$) equals
$\sum_{i=1}^m \mu_i$. -/
theorem natDegree_C_mul_prod_X_sub_C_pow {K : Type*} [CommRing K] [IsDomain K] {m : ℕ}
    {a_n : K} (han : a_n ≠ 0) (r : Fin m → K) (μ : Fin m → ℕ) :
    (C a_n * (∏ i : Fin m, (X - C (r i)) ^ (μ i))).natDegree = ∑ i : Fin m, μ i := by
  rw [natDegree_C_mul han, natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C (r i)).pow (μ i))]
  simp [natDegree_pow]

/-- The leading coefficient of $a_n \prod_{i=1}^m (X - r_i)^{\mu_i}$ equals $a_n$. -/
theorem leadingCoeff_C_mul_prod_X_sub_C_pow {K : Type*} [CommRing K] {m : ℕ}
    (a_n : K) (r : Fin m → K) (μ : Fin m → ℕ) :
    (C a_n * (∏ i : Fin m, (X - C (r i)) ^ (μ i))).leadingCoeff = a_n := by
  rw [leadingCoeff_mul_monic (monic_prod_X_sub_C_pow r μ), leadingCoeff_C]

/-- A factorized polynomial $a_n \prod_{i=1}^m (X - r_i)^{\mu_i}$ splits. -/
theorem splits_C_mul_prod_X_sub_C_pow {K : Type*} [CommRing K] {m : ℕ}
    (a_n : K) (r : Fin m → K) (μ : Fin m → ℕ) :
    (C a_n * (∏ i : Fin m, (X - C (r i)) ^ (μ i))).Splits :=
  (Splits.prod fun i _ => (Splits.X_sub_C (r i)).pow (μ i)).C_mul a_n

/-- The multiset of roots of $a_n \prod_{i=1}^m (X - r_i)^{\mu_i}$ (with $a_n \ne 0$) is the
disjoint union of $\mu_i$ copies of $r_i$ for $i \in \mathrm{Fin}\ m$. -/
theorem roots_C_mul_prod_X_sub_C_pow {K : Type*} [CommRing K] [IsDomain K] {m : ℕ}
    {a_n : K} (han : a_n ≠ 0) (r : Fin m → K) (μ : Fin m → ℕ) :
    (C a_n * (∏ i : Fin m, (X - C (r i)) ^ (μ i))).roots =
      (Finset.univ : Finset (Fin m)).val.bind (fun i => Multiset.replicate (μ i) (r i)) := by
  rw [roots_C_mul _ han, roots_prod _ _ (monic_prod_X_sub_C_pow r μ).ne_zero]
  refine Multiset.bind_congr fun i _ => ?_
  rw [roots_pow, roots_X_sub_C, Multiset.nsmul_singleton]

/-- When $r : \mathrm{Fin}\ m \to K$ is injective and $a_n \ne 0$, the multiplicity of $r_i$ in
the roots of $a_n \prod_{j=1}^m (X - r_j)^{\mu_j}$ is $\mu_i$. -/
theorem count_roots_C_mul_prod_X_sub_C_pow {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K]
    {m : ℕ} {a_n : K} (han : a_n ≠ 0) {r : Fin m → K} (hr : Function.Injective r)
    (μ : Fin m → ℕ) (i : Fin m) :
    (C a_n * (∏ j : Fin m, (X - C (r j)) ^ (μ j))).roots.count (r i) = μ i := by
  rw [roots_C_mul_prod_X_sub_C_pow han r μ, Multiset.count_bind]
  change ∑ j : Fin m, (Multiset.replicate (μ j) (r j)).count (r i) = μ i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Multiset.mem_replicate, hr.ne hji.symm]
  · simp

/-- When $r : \mathrm{Fin}\ m \to K$ is injective and $a_n \ne 0$, the `rootMultiplicity` of $r_i$
in $a_n \prod_{j=1}^m (X - r_j)^{\mu_j}$ is $\mu_i$. -/
theorem rootMultiplicity_C_mul_prod_X_sub_C_pow {K : Type*} [CommRing K] [IsDomain K]
    {m : ℕ} {a_n : K} (han : a_n ≠ 0) {r : Fin m → K} (hr : Function.Injective r)
    (μ : Fin m → ℕ) (i : Fin m) :
    (C a_n * (∏ j : Fin m, (X - C (r j)) ^ (μ j))).rootMultiplicity (r i) = μ i := by
  classical
  rw [← count_roots, count_roots_C_mul_prod_X_sub_C_pow han hr μ i]

/-- When $a_n \ne 0$, $r : \mathrm{Fin}\ m \to K$ is injective, and
$\mu : \mathrm{Fin}\ m \to \mathbb{N}$ has positive entries, the deduplicated roots of
$a_n \prod_{i=1}^m (X - r_i)^{\mu_i}$ are precisely the multiset image of `Finset.univ.val`
under $r$. -/
theorem dedup_roots_C_mul_prod_X_sub_C_pow {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K]
    {m : ℕ} {a_n : K} (han : a_n ≠ 0) {r : Fin m → K} (hr : Function.Injective r)
    {μ : Fin m → ℕ} (hμ_pos : ∀ i, 0 < μ i) :
    (C a_n * (∏ i : Fin m, (X - C (r i)) ^ (μ i))).roots.dedup =
      (Finset.univ : Finset (Fin m)).val.map r := by
  refine (Multiset.Nodup.ext (Multiset.nodup_dedup _)
    (Finset.univ.nodup.map hr)).mpr fun x => ?_
  rw [Multiset.mem_dedup, roots_C_mul_prod_X_sub_C_pow han r μ, Multiset.mem_bind,
    Multiset.mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, hx⟩
    rw [Multiset.mem_replicate] at hx
    exact ⟨i, hi, hx.2.symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, Multiset.mem_replicate.mpr ⟨(hμ_pos i).ne', rfl⟩⟩

private theorem univ_val_eq_coe_finRange (m : ℕ) :
    (Finset.univ : Finset (Fin m)).val = (List.finRange m : Multiset (Fin m)) :=
  (Multiset.Nodup.ext Finset.univ.nodup
    (Multiset.coe_nodup.mpr (List.nodup_finRange m))).mpr fun i => by simp

/-- If $F = a_n \prod_{i=1}^m (X - r_i)^{\mu_i}$ with $a_n \ne 0$, distinct roots $r_i$
(`Function.Injective r`), and weakly decreasing positive multiplicities
$\mu_1 \ge \cdots \ge \mu_m > 0$ (`Antitone μ` and `∀ i, 0 < μ i`), then
$\mathrm{mult}(F) = (\mu_1, \dots, \mu_m)$ (`List.ofFn μ`). -/
theorem multiplicityVector_C_mul_prod_X_sub_C_pow {K : Type*} [CommRing K] [IsDomain K]
    [DecidableEq K] {m : ℕ} {a_n : K} (han : a_n ≠ 0) {r : Fin m → K} (hr : Function.Injective r)
    {μ : Fin m → ℕ} (hμ_anti : Antitone μ) (hμ_pos : ∀ i, 0 < μ i) :
    multiplicityVector (C a_n * (∏ i : Fin m, (X - C (r i)) ^ (μ i))) = List.ofFn μ := by
  rw [multiplicityVector, dedup_roots_C_mul_prod_X_sub_C_pow han hr hμ_pos, Multiset.map_map]
  have hcongr :
      ((Finset.univ : Finset (Fin m)).val.map
        ((fun x => (C a_n * (∏ i : Fin m, (X - C (r i)) ^ (μ i))).roots.count x) ∘ r)) =
      (List.ofFn μ : Multiset ℕ) := by
    calc
      ((Finset.univ : Finset (Fin m)).val.map
          ((fun x => (C a_n * (∏ i : Fin m, (X - C (r i)) ^ (μ i))).roots.count x) ∘ r))
        = (Finset.univ : Finset (Fin m)).val.map μ :=
          Multiset.map_congr rfl fun i _ => count_roots_C_mul_prod_X_sub_C_pow han hr μ i
      _ = (List.finRange m : Multiset (Fin m)).map μ := by rw [univ_val_eq_coe_finRange]
      _ = (List.ofFn μ : Multiset ℕ) := by rw [List.ofFn_eq_map, Multiset.map_coe]
  rw [hcongr]
  exact sort_coe_eq_self_of_pairwise hμ_anti.sortedGE_ofFn.pairwise

/-- Variant of `multiplicityVector_C_mul_prod_X_sub_C_pow` taking an equality hypothesis
`hF : F = C a_n * ∏ i : Fin m, (X - C (r i)) ^ (μ i)`. -/
theorem multiplicityVector_eq_ofFn_of_eq_prod {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K]
    {F : K[X]} {m : ℕ} {a_n : K} (han : a_n ≠ 0) {r : Fin m → K} (hr : Function.Injective r)
    {μ : Fin m → ℕ} (hμ_anti : Antitone μ) (hμ_pos : ∀ i, 0 < μ i)
    (hF : F = C a_n * (∏ i : Fin m, (X - C (r i)) ^ (μ i))) :
    multiplicityVector F = List.ofFn μ := by
  subst hF
  exact multiplicityVector_C_mul_prod_X_sub_C_pow han hr hμ_anti hμ_pos

/-- Converse factorized-form theorem: if a nonzero splitting polynomial $F \in K[X]$ has
$\mathrm{mult}(F) = \boldsymbol{\mu}$, then there exist pairwise distinct roots
$r : \mathrm{Fin}\ \mu.\mathrm{length} \to K$ such that each $r_i$ has root multiplicity $\mu_i$
and $F = \mathrm{leadingCoeff}(F) \cdot \prod_{i=1}^m (X - r_i)^{\mu_i}$. -/
theorem exists_roots_of_multiplicityVector_eq {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K]
    {F : K[X]} (hF : F.Splits) (hF0 : F ≠ 0) {μ : List ℕ} (hμ : multiplicityVector F = μ) :
    ∃ r : Fin μ.length → K,
      Function.Injective r ∧
      (∀ i : Fin μ.length, F.rootMultiplicity (r i) = μ[i.1]) ∧
      F = C F.leadingCoeff * ∏ i : Fin μ.length, (X - C (r i)) ^ (μ[i.1]) := by
  let leR : K → K → Bool := fun a b => decide (F.roots.count b ≤ F.roots.count a)
  let L : List K := F.roots.dedup.toList.mergeSort leR
  have hL_perm : L.Perm F.roots.dedup.toList := List.mergeSort_perm _ _
  have hL_coe : (L : Multiset K) = F.roots.dedup := by
    rw [Multiset.coe_eq_coe.mpr hL_perm, Multiset.coe_toList]
  have hL_nodup : L.Nodup :=
    hL_perm.nodup_iff.mpr
      (Multiset.coe_nodup.mp (by rw [Multiset.coe_toList]; exact Multiset.nodup_dedup _))
  have hL_pw : (L.map (fun x => F.roots.count x)).Pairwise (· ≥ ·) := by
    have htrans : ∀ a b c : K, leR a b = true → leR b c = true → leR a c = true := by
      intro a b c hab hbc
      simp only [leR, decide_eq_true_eq] at hab hbc ⊢
      exact le_trans hbc hab
    have htotal : ∀ a b : K, (leR a b || leR b a) = true := by
      intro a b
      simp only [leR, Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _
    have hpw := List.pairwise_mergeSort htrans htotal F.roots.dedup.toList
    rw [List.pairwise_map]
    exact hpw.imp (fun h => by simpa [leR] using h)
  have hL_map : L.map (fun x => F.roots.count x) = μ := by
    rw [← hμ, multiplicityVector, ← hL_coe, Multiset.map_coe]
    exact (sort_coe_eq_self_of_pairwise hL_pw).symm
  have hL_len : L.length = μ.length := by
    have := congrArg List.length hL_map
    simpa using this
  let r : Fin μ.length → K := fun i => L[i.1]'(by rw [hL_len]; exact i.2)
  have hr_inj : Function.Injective r := by
    intro i j hij
    have hget_inj := List.nodup_iff_injective_getElem.mp hL_nodup
    have hij' :
        (⟨i.1, by rw [hL_len]; exact i.2⟩ : Fin L.length) =
        (⟨j.1, by rw [hL_len]; exact j.2⟩ : Fin L.length) :=
      hget_inj hij
    ext
    exact Fin.mk.injEq _ _ _ _ ▸ hij'
  have hr_count : ∀ i : Fin μ.length, F.roots.count (r i) = μ[i.1] := by
    intro i
    have hget := congrArg (fun l : List ℕ => l[i.1]?) hL_map
    simp only [List.getElem?_map,
      List.getElem?_eq_getElem (by rw [hL_len]; exact i.2),
      List.getElem?_eq_getElem i.2, Option.map_some, Option.some.injEq] at hget
    exact hget
  refine ⟨r, hr_inj, ?_, ?_⟩
  · intro i
    rw [← count_roots, hr_count i]
  · have han : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hF0
    let G : K[X] := C F.leadingCoeff * ∏ i : Fin μ.length, (X - C (r i)) ^ (μ[i.1])
    have hG_splits : G.Splits := splits_C_mul_prod_X_sub_C_pow _ _ _
    have hG_lc : G.leadingCoeff = F.leadingCoeff := leadingCoeff_C_mul_prod_X_sub_C_pow _ _ _
    have hroots : F.roots = G.roots := by
      ext x
      by_cases hx : x ∈ L
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        let ik : Fin μ.length := ⟨k, hL_len ▸ hk⟩
        change F.roots.count (r ik) = G.roots.count (r ik)
        rw [hr_count ik, count_roots_C_mul_prod_X_sub_C_pow han hr_inj _ ik]
      · have hx_not_roots : x ∉ F.roots := by
          intro hmem
          apply hx
          rw [← Multiset.mem_coe, hL_coe, Multiset.mem_dedup]
          exact hmem
        have hx_not_G : x ∉ G.roots := by
          rw [roots_C_mul_prod_X_sub_C_pow han r (fun i => μ[i.1]), Multiset.mem_bind]
          rintro ⟨i, -, hrep⟩
          rw [Multiset.mem_replicate] at hrep
          apply hx
          rw [hrep.2]
          exact List.getElem_mem _
        rw [Multiset.count_eq_zero.mpr hx_not_roots, Multiset.count_eq_zero.mpr hx_not_G]
    calc
      F = C F.leadingCoeff * (F.roots.map (X - C ·)).prod := hF.eq_prod_roots
      _ = C G.leadingCoeff * (G.roots.map (X - C ·)).prod := by rw [hG_lc, hroots]
      _ = G := hG_splits.eq_prod_roots.symm

/-- The degree-$5$ example polynomial
$F(X) = X^5 - 5X^4 + 7X^3 + X^2 - 8X + 4 \in \mathbb{C}[X]$. -/
noncomputable def examplePoly2_2 : ℂ[X] :=
  X ^ 5 - 5 * X ^ 4 + 7 * X ^ 3 + X ^ 2 - 8 * X + 4

/-- Unfolding lemma for `examplePoly2_2`. -/
theorem examplePoly2_2_def :
    examplePoly2_2 = X ^ 5 - 5 * X ^ 4 + 7 * X ^ 3 + X ^ 2 - 8 * X + 4 :=
  rfl

/-- Factorization of `examplePoly2_2`:
$X^5 - 5X^4 + 7X^3 + X^2 - 8X + 4 = (X - 1)^2 (X + 1)^1 (X - 2)^2$. -/
theorem examplePoly2_2_eq_prod :
    examplePoly2_2 = (X - 1) ^ 2 * (X + 1) ^ 1 * (X - 2) ^ 2 := by
  rw [examplePoly2_2_def]
  ring

private theorem examplePoly2_2_eq_fin_prod :
    examplePoly2_2 =
      C (1 : ℂ) * ∏ i : Fin 3, (X - C (![(1 : ℂ), 2, -1] i)) ^ (![2, 2, 1] i) := by
  rw [examplePoly2_2_eq_prod, Fin.prod_univ_three]
  change (X - 1) ^ 2 * (X + 1) ^ 1 * (X - 2) ^ 2 =
    C (1 : ℂ) * ((X - C 1) ^ 2 * (X - C 2) ^ 2 * (X - C (-1)) ^ 1)
  simp only [map_one, map_ofNat, map_neg]
  ring

private theorem injective_examplePoly2_2_roots :
    Function.Injective (![(1 : ℂ), 2, -1] : Fin 3 → ℂ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | ( revert hij; norm_num )

/-- The degree of `examplePoly2_2` is $5$. -/
@[simp]
theorem natDegree_examplePoly2_2 :
    examplePoly2_2.natDegree = 5 := by
  rw [examplePoly2_2_eq_fin_prod, natDegree_C_mul_prod_X_sub_C_pow one_ne_zero]
  decide

/-- The multiplicity vector of $F = X^5 - 5X^4 + 7X^3 + X^2 - 8X + 4$ is $(2, 2, 1)$. -/
theorem multiplicityVector_examplePoly2_2 :
    multiplicityVector examplePoly2_2 = [2, 2, 1] := by
  rw [examplePoly2_2_eq_fin_prod,
    multiplicityVector_C_mul_prod_X_sub_C_pow one_ne_zero injective_examplePoly2_2_roots
      (Fin.antitone_iff_succ_le.mpr (by decide)) (by decide)]
  decide

/-! ### Section 3: Conjugate Partition $\overline{\boldsymbol{\mu}}$ -/

/-- The conjugate $\overline{\boldsymbol{\mu}} = (\overline{\mu}_1, \dots, \overline{\mu}_s)$ of a
multiplicity vector $\boldsymbol{\mu} = (\mu_1, \dots, \mu_m)$, where $s = \mu_1$ (`μ.headI`) and
$\overline{\mu}_i = \#\{j : \mu_j \ge i\}$ for $i = 1, \dots, s$ (0-indexed as
`μ.countP (fun x => i + 1 ≤ x)` for $i < \mu.\mathrm{headI}$). -/
def conjugateVec (μ : List ℕ) : List ℕ :=
  (List.range μ.headI).map (fun i => μ.countP (fun x => i + 1 ≤ x))

/-- Unfolding lemma for `conjugateVec`. -/
theorem conjugateVec_def (μ : List ℕ) :
    conjugateVec μ = (List.range μ.headI).map (fun i => μ.countP (fun x => i + 1 ≤ x)) :=
  rfl

/-- The conjugate of the empty list is the empty list. -/
@[simp]
theorem conjugateVec_nil :
    conjugateVec [] = [] :=
  rfl

/-- The length $s$ of $\overline{\boldsymbol{\mu}}$ equals $\mu_1$ (`μ.headI`). -/
@[simp]
theorem length_conjugateVec (μ : List ℕ) :
    (conjugateVec μ).length = μ.headI := by
  simp [conjugateVec]

/-- The $i$-th entry (0-indexed) of $\overline{\boldsymbol{\mu}}$ is the number of entries of
$\boldsymbol{\mu}$ that are at least $i + 1$. -/
@[simp]
theorem getElem_conjugateVec (μ : List ℕ) (i : ℕ) (hi : i < (conjugateVec μ).length) :
    (conjugateVec μ)[i] = μ.countP (fun x => i + 1 ≤ x) := by
  simp [conjugateVec]

/-- Variant of `getElem_conjugateVec` indexed directly by `hi : i < μ.headI`. -/
theorem getElem_conjugateVec' (μ : List ℕ) (i : ℕ) (hi : i < μ.headI) :
    (conjugateVec μ)[i]'(by simpa using hi) = μ.countP (fun x => i + 1 ≤ x) := by
  simp [conjugateVec]

/-- For any list `μ : List α` and boolean predicate `p : α → Bool`, `μ.countP p` equals the
cardinality of `{j : Fin μ.length | p μ[j]}`. -/
theorem countP_eq_card_filter_fin {α : Type*} (μ : List α) (p : α → Bool) :
    μ.countP p = ((Finset.univ : Finset (Fin μ.length)).filter (fun j => p μ[j.1])).card := by
  induction μ with
  | nil => simp
  | cons a μ ih =>
    rw [List.countP_cons, ih]
    change ((Finset.univ : Finset (Fin μ.length)).filter (fun j => p μ[j.1] = true)).card +
        (if p a = true then 1 else 0) =
      ((Finset.univ : Finset (Fin (μ.length + 1))).filter
        (fun j => p (a :: μ)[j.1] = true)).card
    rw [Fin.card_filter_univ_succ']
    by_cases ha : p a <;> simp [ha, Nat.add_comm]

/-- The $i$-th entry of $\overline{\boldsymbol{\mu}}$ equals the cardinality of the index set
$\#\{j \in \mathrm{Fin}\ m : \mu_j \ge i + 1\}$. -/
theorem getElem_conjugateVec_eq_card_filter (μ : List ℕ) (i : ℕ)
    (hi : i < (conjugateVec μ).length) :
    (conjugateVec μ)[i] =
      ((Finset.univ : Finset (Fin μ.length)).filter (fun j => i + 1 ≤ μ[j.1])).card := by
  rw [getElem_conjugateVec, countP_eq_card_filter_fin]
  simp

/-- For any sorted list `μ` (`μ.SortedGE`), the indexing map `i ↦ μ[i]` on `Fin μ.length` is
antitone. -/
theorem antitone_getElem_of_sortedGE {μ : List ℕ} (hμ : μ.SortedGE) :
    Antitone (fun i : Fin μ.length => μ[i.1]) := by
  intro i j hij
  have hij' : (i : ℕ) ≤ (j : ℕ) := hij
  exact hμ.getElem_ge_getElem_of_le hij'

/-- For any sorted list `μ` (`μ.SortedGE`), `YoungDiagram.ofRowLens μ hμ` agrees with
`YoungDiagram.ofRowLensFin (fun i : Fin μ.length => μ[i])`. -/
theorem ofRowLens_eq_ofRowLensFin {μ : List ℕ} (hμ : μ.SortedGE) :
    YoungDiagram.ofRowLens μ hμ =
      YoungDiagram.ofRowLensFin (fun i : Fin μ.length => μ[i.1])
        (antitone_getElem_of_sortedGE hμ) := by
  refine YoungDiagram.rowLen_injective (funext fun i => ?_)
  by_cases hi : i < μ.length
  · rw [YoungDiagram.rowLen_ofRowLens ⟨i, hi⟩,
      YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩]
    rfl
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.le_of_not_lt hi)]
    by_contra hne
    have hmem : (i, 0) ∈ YoungDiagram.ofRowLens μ hμ :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
    rw [YoungDiagram.mem_ofRowLens] at hmem
    exact hi hmem.1

/-- For any sorted list `μ` (`μ.SortedGE`), the $i$-th column length of
`YoungDiagram.ofRowLens μ hμ` equals `μ.countP (fun x => i + 1 ≤ x)`. -/
theorem colLen_ofRowLens {μ : List ℕ} (hμ : μ.SortedGE) (i : ℕ) :
    (YoungDiagram.ofRowLens μ hμ).colLen i = μ.countP (fun x => i + 1 ≤ x) := by
  rw [ofRowLens_eq_ofRowLensFin hμ, YoungDiagram.colLen_ofRowLensFin, countP_eq_card_filter_fin]
  congr 1

/-- For any sorted list `μ` (`μ.SortedGE`), the 0-th row length of `YoungDiagram.ofRowLens μ hμ`
equals `μ.headI`. -/
theorem rowLen_zero_ofRowLens {μ : List ℕ} (hμ : μ.SortedGE) :
    (YoungDiagram.ofRowLens μ hμ).rowLen 0 = μ.headI := by
  rcases μ with _ | ⟨a, μ⟩
  · rw [ofRowLens_eq_ofRowLensFin hμ,
      YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (le_refl 0)]
    rfl
  · exact YoungDiagram.rowLen_ofRowLens (hw := hμ) ⟨0, Nat.succ_pos _⟩

/-- The row lengths of the transposed Young diagram `(YoungDiagram.ofRowLens μ hμ).transpose`
are precisely `conjugateVec μ`. -/
theorem rowLens_transpose_ofRowLens {μ : List ℕ} (hμ : μ.SortedGE) :
    (YoungDiagram.ofRowLens μ hμ).transpose.rowLens = conjugateVec μ := by
  rw [YoungDiagram.rowLens, YoungDiagram.colLen_transpose, rowLen_zero_ofRowLens hμ, conjugateVec]
  refine List.map_congr_left fun i _ => ?_
  rw [YoungDiagram.rowLen_transpose, colLen_ofRowLens hμ]

/-- Compatibility of `conjugateVec` with `Nat.Partition.conjugate`: for every partition
`p : Nat.Partition n`, `conjugateVec (partitionToList p) = partitionToList p.conjugate`. -/
theorem conjugateVec_partitionToList {n : ℕ} (p : Nat.Partition n) :
    conjugateVec (partitionToList p) = partitionToList p.conjugate := by
  have h1 : YoungDiagram.ofPartition p =
      YoungDiagram.ofRowLens (partitionToList p)
        (isMultiplicityVector_partitionToList p).sortedGE := rfl
  rw [← rowLens_transpose_ofRowLens (isMultiplicityVector_partitionToList p).sortedGE, ← h1]
  simp only [Nat.Partition.conjugate, partitionToList, YoungDiagram.toPartition]
  exact (YoungDiagram.sort_coe_rowLens _).symm

/-- If $\boldsymbol{\mu} \in \mathcal{M}(n)$, then its conjugate
$\overline{\boldsymbol{\mu}}$ also belongs to $\mathcal{M}(n)$. -/
theorem isMultiplicityVector_conjugateVec {n : ℕ} {μ : List ℕ} (hμ : IsMultiplicityVector n μ) :
    IsMultiplicityVector n (conjugateVec μ) := by
  rw [← partitionToList_listToPartition μ hμ, conjugateVec_partitionToList]
  exact isMultiplicityVector_partitionToList _

/-- If $\boldsymbol{\mu} \in \mathcal{M}(n)$, then
`conjugateVec μ ∈ potentialMultiplicityVectors n`. -/
theorem conjugateVec_mem_potentialMultiplicityVectors {n : ℕ} {μ : List ℕ}
    (hμ : μ ∈ potentialMultiplicityVectors n) :
    conjugateVec μ ∈ potentialMultiplicityVectors n :=
  mem_potentialMultiplicityVectors_iff.mpr
    (isMultiplicityVector_conjugateVec (mem_potentialMultiplicityVectors_iff.mp hμ))

/-- Conjugation is an involution on $\mathcal{M}(n)$: for any
$\boldsymbol{\gamma} \in \mathcal{M}(n)$,
$\overline{\overline{\boldsymbol{\gamma}}} = \boldsymbol{\gamma}$. -/
theorem conjugateVec_conjugateVec {n : ℕ} {γ : List ℕ} (hγ : IsMultiplicityVector n γ) :
    conjugateVec (conjugateVec γ) = γ := by
  calc
    conjugateVec (conjugateVec γ)
      = conjugateVec (conjugateVec (partitionToList (listToPartition γ hγ))) := by
        rw [partitionToList_listToPartition]
    _ = partitionToList (listToPartition γ hγ).conjugate.conjugate := by
        rw [conjugateVec_partitionToList, conjugateVec_partitionToList]
    _ = γ := by
        rw [Nat.Partition.conjugate_conjugate, partitionToList_listToPartition]

/-- For $\boldsymbol{\mu} \in \mathcal{M}(n)$, the first entry $\gamma_1$ of
$\boldsymbol{\gamma} = \overline{\boldsymbol{\mu}}$ equals the number of parts $m$ of
$\boldsymbol{\mu}$ (`(conjugateVec μ).headI = μ.length`). -/
theorem headI_conjugateVec {n : ℕ} {μ : List ℕ} (hμ : IsMultiplicityVector n μ) :
    (conjugateVec μ).headI = μ.length := by
  rw [← length_conjugateVec (conjugateVec μ), conjugateVec_conjugateVec hμ]

/-- Index characterization of the conjugate partition: for $\boldsymbol{\mu} \in \mathcal{M}(n)$,
$i < \mu_1$, and $j < m$, the condition $\mu_j \ge i + 1$ holds if and only if
$j < \overline{\mu}_i$. -/
theorem le_getElem_iff_lt_conjugateVec {n : ℕ} {μ : List ℕ} (hμ : IsMultiplicityVector n μ)
    {i j : ℕ} (hi : i < (conjugateVec μ).length) (hj : j < μ.length) :
    i + 1 ≤ μ[j] ↔ j < (conjugateVec μ)[i] := by
  let D := YoungDiagram.ofRowLens μ hμ.sortedGE
  have hrow : D.rowLen j = μ[j] := YoungDiagram.rowLen_ofRowLens ⟨j, hj⟩
  have hcol : D.colLen i = (conjugateVec μ)[i] := by
    rw [getElem_conjugateVec, colLen_ofRowLens hμ.sortedGE]
  rw [Nat.succ_le_iff, ← hrow, ← hcol, ← YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.mem_iff_lt_colLen]

/-- Mutual conjugate counting identity (first direction): if $\boldsymbol{\gamma}$ is the conjugate
of $\boldsymbol{\mu}$, then $\#\{j : \mu_j \ge i + 1\} = \gamma_i$. -/
theorem mutual_conjugate_countP_left {μ γ : List ℕ}
    (hγ : γ = conjugateVec μ) (i : ℕ) (hi : i < γ.length) :
    μ.countP (fun x => i + 1 ≤ x) = γ[i] := by
  subst hγ
  exact (getElem_conjugateVec μ i hi).symm

/-- Mutual conjugate counting identity (second direction): if $\boldsymbol{\gamma}$ and
$\boldsymbol{\mu}$ in $\mathcal{M}(n)$ are conjugates, then
$\#\{i : \gamma_i \ge j + 1\} = \mu_j$. -/
theorem mutual_conjugate_countP_right {n : ℕ} {μ γ : List ℕ} (hμ : IsMultiplicityVector n μ)
    (hγ : γ = conjugateVec μ) (j : ℕ) (hj : j < μ.length) :
    γ.countP (fun x => j + 1 ≤ x) = μ[j] := by
  have hμ' : μ = conjugateVec γ := by
    rw [hγ, conjugateVec_conjugateVec hμ]
  exact mutual_conjugate_countP_left hμ' j hj

/-- The conjugate of the all-ones partition $(1, \dots, 1)$ of $n > 0$ is $(n)$. -/
theorem conjugateVec_replicate_one {n : ℕ} (hn : 0 < n) :
    conjugateVec (List.replicate n 1) = [n] := by
  rcases n with _ | n
  · omega
  · simp [conjugateVec, List.replicate_succ, List.countP_replicate]

/-- The conjugate of the single-part partition $(n)$ of $n > 0$ is $(1, \dots, 1)$. -/
theorem conjugateVec_singleton {n : ℕ} (hn : 0 < n) :
    conjugateVec [n] = List.replicate n 1 := by
  rw [← conjugateVec_replicate_one hn,
    conjugateVec_conjugateVec (isMultiplicityVector_replicate_one n)]

/-- Concrete conjugate evaluation for $n = 5$: $\overline{(1, 1, 1, 1, 1)} = (5)$. -/
@[simp]
theorem conjugateVec_five_11111 :
    conjugateVec [1, 1, 1, 1, 1] = [5] := by
  decide

/-- Concrete conjugate evaluation for $n = 5$: $\overline{(2, 1, 1, 1)} = (4, 1)$. -/
@[simp]
theorem conjugateVec_five_2111 :
    conjugateVec [2, 1, 1, 1] = [4, 1] := by
  decide

/-- Concrete conjugate evaluation for $n = 5$: $\overline{(2, 2, 1)} = (3, 2)$. -/
@[simp]
theorem conjugateVec_five_221 :
    conjugateVec [2, 2, 1] = [3, 2] := by
  decide

/-- Concrete conjugate evaluation for $n = 5$: $\overline{(3, 1, 1)} = (3, 1, 1)$. -/
@[simp]
theorem conjugateVec_five_311 :
    conjugateVec [3, 1, 1] = [3, 1, 1] := by
  decide

/-- Concrete conjugate evaluation for $n = 5$: $\overline{(3, 2)} = (2, 2, 1)$. -/
@[simp]
theorem conjugateVec_five_32 :
    conjugateVec [3, 2] = [2, 2, 1] := by
  decide

/-- Concrete conjugate evaluation for $n = 5$: $\overline{(4, 1)} = (2, 1, 1, 1)$. -/
@[simp]
theorem conjugateVec_five_41 :
    conjugateVec [4, 1] = [2, 1, 1, 1] := by
  decide

/-- Concrete conjugate evaluation for $n = 5$: $\overline{(5)} = (1, 1, 1, 1, 1)$. -/
@[simp]
theorem conjugateVec_five_5 :
    conjugateVec [5] = [1, 1, 1, 1, 1] := by
  decide

/-! ### Section 4: Lexicographic Order $\prec_{\mathrm{lex}}$ on $\mathcal{M}(n)$ -/

/-- The strict lexicographic order $\boldsymbol{\gamma} \prec_{\mathrm{lex}} \boldsymbol{\lambda}$
on multiplicity vectors (`List.Lex (· < ·) γ lam`). -/
def LexLT (γ lam : List ℕ) : Prop :=
  List.Lex (· < ·) γ lam

/-- Unfolding lemma for `LexLT`. -/
@[simp, grind =]
theorem lexLT_iff (γ lam : List ℕ) :
    LexLT γ lam ↔ List.Lex (· < ·) γ lam :=
  Iff.rfl

/-- `LexLT γ lam` coincides with `<` from the `LinearOrder (List ℕ)` instance. -/
theorem lexLT_iff_lt (γ lam : List ℕ) :
    LexLT γ lam ↔ γ < lam :=
  (List.lt_iff_lex_lt γ lam).symm

/-- Decidability of `LexLT γ lam`. -/
instance instDecidableRelLexLT : DecidableRel LexLT :=
  fun γ lam => inferInstanceAs (Decidable (List.Lex (· < ·) γ lam))

/-- `LexLT` is irreflexive. -/
theorem lexLT_irrefl (γ : List ℕ) :
    ¬ LexLT γ γ := by
  rw [lexLT_iff_lt]
  exact lt_irrefl γ

/-- `LexLT` is asymmetric. -/
theorem lexLT_asymm {γ lam : List ℕ} (h : LexLT γ lam) :
    ¬ LexLT lam γ := by
  rw [lexLT_iff_lt] at h ⊢
  exact lt_asymm h

/-- `LexLT` is transitive. -/
theorem lexLT_trans {γ₁ γ₂ γ₃ : List ℕ} (h₁₂ : LexLT γ₁ γ₂) (h₂₃ : LexLT γ₂ γ₃) :
    LexLT γ₁ γ₃ := by
  rw [lexLT_iff_lt] at h₁₂ h₂₃ ⊢
  exact lt_trans h₁₂ h₂₃

/-- `LexLT` is trichotomous on `List ℕ`. -/
theorem lexLT_trichotomous (γ lam : List ℕ) :
    LexLT γ lam ∨ γ = lam ∨ LexLT lam γ := by
  rw [lexLT_iff_lt, lexLT_iff_lt]
  exact lt_trichotomy γ lam

/-- If two lists of positive natural numbers have the same sum, neither can be a strict prefix of
the other. -/
private theorem lex_exists_first_diff_of_pos_of_sum_eq :
    ∀ {γ lam : List ℕ},
      (∀ x ∈ γ, 0 < x) →
      (∀ x ∈ lam, 0 < x) →
      γ.sum = lam.sum →
      List.Lex (· < ·) γ lam →
      ∃ ℓ : ℕ, ∃ (hℓγ : ℓ < γ.length) (hℓlam : ℓ < lam.length),
        (∀ j (hj : j < ℓ), γ[j]'(hj.trans hℓγ) = lam[j]'(hj.trans hℓlam)) ∧
        γ[ℓ]'hℓγ < lam[ℓ]'hℓlam
  | _, b :: lam, _, hlam_pos, hsum, List.Lex.nil => by
    have hb : 0 < b := hlam_pos b List.mem_cons_self
    simp only [List.sum_nil, List.sum_cons] at hsum
    omega
  | a :: γ, b :: lam, _, _, _, List.Lex.rel hab =>
    ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, fun j hj => by omega, hab⟩
  | a :: γ, _ :: lam, hγ_pos, hlam_pos, hsum, List.Lex.cons hlex => by
    simp only [List.sum_cons, Nat.add_left_cancel_iff] at hsum
    obtain ⟨ℓ, hℓγ, hℓlam, heq, hlt⟩ :=
      lex_exists_first_diff_of_pos_of_sum_eq
        (fun x hx => hγ_pos x (List.mem_cons_of_mem a hx))
        (fun x hx => hlam_pos x (List.mem_cons_of_mem a hx))
        hsum hlex
    refine ⟨ℓ + 1, Nat.succ_lt_succ hℓγ, Nat.succ_lt_succ hℓlam, ?_, hlt⟩
    intro j hj
    rcases j with _ | j
    · rfl
    · exact heq j (Nat.lt_of_succ_lt_succ hj)

/-- Conversely, if $\boldsymbol{\gamma}$ and $\boldsymbol{\lambda}$ agree on all indices $j < \ell$
and satisfy $\gamma_\ell < \lambda_\ell$, then
$\boldsymbol{\gamma} \prec_{\mathrm{lex}} \boldsymbol{\lambda}$. -/
theorem lexLT_of_first_diff :
    ∀ {γ lam : List ℕ} {ℓ : ℕ} (hℓγ : ℓ < γ.length) (hℓlam : ℓ < lam.length),
      (∀ j (hj : j < ℓ), γ[j]'(hj.trans hℓγ) = lam[j]'(hj.trans hℓlam)) →
      γ[ℓ]'hℓγ < lam[ℓ]'hℓlam →
      LexLT γ lam
  | a :: γ, b :: lam, 0, _, _, _, hlt => List.Lex.rel hlt
  | a :: γ, b :: lam, ℓ + 1, hℓγ, hℓlam, heq, hlt => by
    have hab : a = b := heq 0 (Nat.zero_lt_succ ℓ)
    subst hab
    exact List.Lex.cons
      (lexLT_of_first_diff (Nat.lt_of_succ_lt_succ hℓγ) (Nat.lt_of_succ_lt_succ hℓlam)
        (fun j hj => heq (j + 1) (Nat.succ_lt_succ hj)) hlt)

/-- First-difference characterization of the lexicographic order on $\mathcal{M}(n)$: for
$\boldsymbol{\gamma}, \boldsymbol{\lambda} \in \mathcal{M}(n)$,
$\boldsymbol{\gamma} \prec_{\mathrm{lex}} \boldsymbol{\lambda}$ holds if and only if there exists
an index $\ell$ such that $\gamma_j = \lambda_j$ for all $j < \ell$ and
$\gamma_\ell < \lambda_\ell$. -/
theorem lexLT_iff_exists_first_diff {n : ℕ} {γ lam : List ℕ}
    (hγ : IsMultiplicityVector n γ) (hlam : IsMultiplicityVector n lam) :
    LexLT γ lam ↔
      ∃ ℓ : ℕ, ∃ (hℓγ : ℓ < γ.length) (hℓlam : ℓ < lam.length),
        (∀ j (hj : j < ℓ), γ[j]'(hj.trans hℓγ) = lam[j]'(hj.trans hℓlam)) ∧
        γ[ℓ]'hℓγ < lam[ℓ]'hℓlam := by
  refine ⟨fun hlex =>
    lex_exists_first_diff_of_pos_of_sum_eq (fun _ hx => hγ.pos hx) (fun _ hx => hlam.pos hx)
      (hγ.sum_eq.trans hlam.sum_eq.symm) hlex, ?_⟩
  rintro ⟨ℓ, hℓγ, hℓlam, heq, hlt⟩
  exact lexLT_of_first_diff hℓγ hℓlam heq hlt

/-- If two lists agree on their first $\ell$ entries, their prefixes of length $\ell$ are equal. -/
theorem take_eq_of_forall_getElem_eq {α : Type*} {γ lam : List α} {ℓ : ℕ}
    (hℓγ : ℓ ≤ γ.length) (hℓlam : ℓ ≤ lam.length)
    (h : ∀ j (hj : j < ℓ), γ[j]'(hj.trans_le hℓγ) = lam[j]'(hj.trans_le hℓlam)) :
    γ.take ℓ = lam.take ℓ := by
  refine List.ext_getElem ?_ fun j hj₁ hj₂ => ?_
  · rw [List.length_take_of_le hℓγ, List.length_take_of_le hℓlam]
  · rw [List.getElem_take, List.getElem_take]
    have hj : j < ℓ := by simpa [List.length_take_of_le hℓγ] using hj₁
    exact h j hj

/-- If two lists of natural numbers agree on their first $\ell$ entries, their partial sums up to
$\ell$ are equal. -/
theorem sum_take_eq_of_forall_getElem_eq {γ lam : List ℕ} {ℓ : ℕ}
    (hℓγ : ℓ ≤ γ.length) (hℓlam : ℓ ≤ lam.length)
    (h : ∀ j (hj : j < ℓ), γ[j]'(hj.trans_le hℓγ) = lam[j]'(hj.trans_le hℓlam)) :
    (γ.take ℓ).sum = (lam.take ℓ).sum := by
  rw [take_eq_of_forall_getElem_eq hℓγ hℓlam h]

/-- If $\gamma_j = \lambda_j$ for all $j < \ell$ and $\gamma_\ell < \lambda_\ell$, then the
partial sum of the first $\ell + 1$ entries satisfies
$\gamma_1 + \cdots + \gamma_{\ell+1} < \lambda_1 + \cdots + \lambda_{\ell+1}$. -/
theorem sum_take_succ_lt_of_first_diff {γ lam : List ℕ} {ℓ : ℕ}
    (hℓγ : ℓ < γ.length) (hℓlam : ℓ < lam.length)
    (h_eq : ∀ j (hj : j < ℓ), γ[j]'(hj.trans hℓγ) = lam[j]'(hj.trans hℓlam))
    (h_lt : γ[ℓ]'hℓγ < lam[ℓ]'hℓlam) :
    (γ.take (ℓ + 1)).sum < (lam.take (ℓ + 1)).sum := by
  rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem hℓγ,
    List.getElem?_eq_getElem hℓlam, Option.toList_some, Option.toList_some,
    List.sum_append, List.sum_append, List.sum_singleton, List.sum_singleton,
    sum_take_eq_of_forall_getElem_eq hℓγ.le hℓlam.le h_eq]
  exact Nat.add_lt_add_left h_lt _

/-- Combined lexicographic partial-sum lemma: if
$\boldsymbol{\gamma}, \boldsymbol{\lambda} \in \mathcal{M}(n)$ satisfy
$\boldsymbol{\gamma} \prec_{\mathrm{lex}} \boldsymbol{\lambda}$, then there exists an index $\ell$
with $\ell < \gamma.\mathrm{length}$ and $\ell < \lambda.\mathrm{length}$ such that
$\gamma_j = \lambda_j$ for all $j < \ell$, $\gamma_\ell < \lambda_\ell$,
$(\gamma.\mathrm{take}\ \ell).\mathrm{sum} = (\lambda.\mathrm{take}\ \ell).\mathrm{sum}$, and
$(\gamma.\mathrm{take}\ (\ell + 1)).\mathrm{sum} <
  (\lambda.\mathrm{take}\ (\ell + 1)).\mathrm{sum}$. -/
theorem exists_sum_take_lt_of_lexLT {n : ℕ} {γ lam : List ℕ}
    (hγ : IsMultiplicityVector n γ) (hlam : IsMultiplicityVector n lam)
    (hlex : LexLT γ lam) :
    ∃ ℓ : ℕ, ∃ (hℓγ : ℓ < γ.length) (hℓlam : ℓ < lam.length),
      (∀ j (hj : j < ℓ), γ[j]'(hj.trans hℓγ) = lam[j]'(hj.trans hℓlam)) ∧
      γ[ℓ]'hℓγ < lam[ℓ]'hℓlam ∧
      (γ.take ℓ).sum = (lam.take ℓ).sum ∧
      (γ.take (ℓ + 1)).sum < (lam.take (ℓ + 1)).sum := by
  obtain ⟨ℓ, hℓγ, hℓlam, heq, hlt⟩ := (lexLT_iff_exists_first_diff hγ hlam).mp hlex
  exact ⟨ℓ, hℓγ, hℓlam, heq, hlt,
    sum_take_eq_of_forall_getElem_eq hℓγ.le hℓlam.le heq,
    sum_take_succ_lt_of_first_diff hℓγ hℓlam heq hlt⟩

end Papers.arxiv_2301_00315

