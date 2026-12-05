module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Owusu Adu, Daniel Keliher, "Optimal
   transport for some symmetric, multidimensional integer partitions", arXiv:2310.10474,
   https://arxiv.org/abs/2310.10474. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10474.Defs
public import PaperLib.Combinatorics.Young.SelfConjugate
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram

import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Combinatorics.Enumerative.Partition.Small

/-!
# One-Dimensional Integer Partitions and Rectangular-Box Errata

This module formalizes the one-dimensional partition definitions, counts, and canonical Young
diagram correspondence of Section 2 (`\label{sec:partitions}`), together with the formal
counterexamples to the literal rectangular-box wording of Definition 2.2 (`\label{def:multipart}`),
for Daniel Owusu Adu and Daniel Keliher, *"Optimal transport for some symmetric, multidimensional
integer partitions"* (`arXiv:2310.10474`).

## Main declarations

1. **One-dimensional integer partitions and canonical equivalence**:
   - `oneDimPartitionCount`, `oneDimPartitionCount_def`, `oneDimPartitions_four`,
     `oneDimPartitionCount_four`.
   - `oneDimPartitionEquivMultiDimPartition`, `multiDimPartitionCount`,
     `multiDimPartitionCount_def`, `multiDimPartitionCount_one`,
     `equiv_swap_of_ne_one_fin_two`, `oneDimPartitionEquivMultiDimPartition_swap01`,
     `isSelfSymmetric_swap01_iff_isSelfConjugate`.
2. **Rectangular-box predicate and formal source discrepancies**:
   - `IsFullBoxArray`, `isFullBoxArray_def`, `isFullBoxArray_iff`, `erratum_defMultipart_zero`,
     `erratum_defMultipart_twoByTwo_sum_ge_four`, `erratum_defMultipart_twoByTwo_not_four`.
   - `example21Left`, `cells_example21Left`, `example21Right`, `cells_example21Right`,
     `erratum_defMultipart_example21Left_not_fullBox`,
     `erratum_defMultipart_not_closed_under_symm`.

## Source correspondence

- Section 2, Definition 2.1: `oneDimPartitionCount`, `oneDimPartitions_four`,
  `oneDimPartitionCount_four`.
- Section 2, Definition 2.2 (`\label{def:multipart}`): `multiDimPartitionCount`, `IsFullBoxArray`,
  and `erratum_defMultipart_*`.
- Section 2, Equation `\eqref{eq:2partex}` & Figure 2 (`\label{fig:young}`):
  `example21Left`, `example21Right`.
- Section 2, Definition 2.4 (`\label{def:selfsym}`, 1D specialization):
  `equiv_swap_of_ne_one_fin_two`, `oneDimPartitionEquivMultiDimPartition_swap01`,
  `isSelfSymmetric_swap01_iff_isSelfConjugate`.

## Design notes

- Definition 2.2 (`\label{def:multipart}`) defines an $m$-dimensional partition of $n$ as a full
  $k_1 \times \dots \times k_m$ rectangular array with $1 \le k_j \le n$ and all entries $\ge 1$.
  This excludes non-rectangular staircase arrays such as the paper's own first example in
  `\eqref{eq:2partex}` (`erratum_defMultipart_twoByTwo_not_four`,
  `erratum_defMultipart_example21Left_not_fullBox`), excludes $n = 0$ when $m > 0$
  (`erratum_defMultipart_zero`), and fails closure under coordinate permutation symmetry
  (`erratum_defMultipart_not_closed_under_symm`).
-/

@[expose] public section

namespace Papers.arxiv_2310_10474

/-! ### 1. One-dimensional integer partitions and canonical equivalence -/

/-- The number $p(n) = \#\mathcal{P}(n)$ of $1$-dimensional integer partitions of $n$. -/
def oneDimPartitionCount (n : ℕ) : ℕ :=
  Fintype.card (Nat.Partition n)

/-- Definitional equation for `oneDimPartitionCount`. -/
theorem oneDimPartitionCount_def (n : ℕ) :
    oneDimPartitionCount n = Fintype.card (Nat.Partition n) :=
  rfl

/-- Explicit classification of the five $1$-dimensional partitions of $4$:
$(4)$, $(3, 1)$, $(2, 2)$, $(2, 1, 1)$, and $(1, 1, 1, 1)$. -/
theorem oneDimPartitions_four (μ : Nat.Partition 4) :
    μ.parts = ({4} : Multiset ℕ) ∨ μ.parts = ({3, 1} : Multiset ℕ) ∨
      μ.parts = ({2, 2} : Multiset ℕ) ∨ μ.parts = ({2, 1, 1} : Multiset ℕ) ∨
      μ.parts = ({1, 1, 1, 1} : Multiset ℕ) := by
  have hsort := Nat.Partition.sort_parts_four μ
  have hcoe : (μ.parts.sort (· ≥ ·) : Multiset ℕ) = μ.parts :=
    Multiset.sort_eq μ.parts (· ≥ ·)
  rcases hsort with h | h | h | h | h <;> rw [h] at hcoe
  · exact .inl hcoe.symm
  · exact .inr (.inl hcoe.symm)
  · exact .inr (.inr (.inl hcoe.symm))
  · exact .inr (.inr (.inr (.inl hcoe.symm)))
  · exact .inr (.inr (.inr (.inr hcoe.symm)))

/-- The number of $1$-dimensional partitions of $4$ is $p(4) = 5$. -/
theorem oneDimPartitionCount_four : oneDimPartitionCount 4 = 5 := by
  rw [oneDimPartitionCount_def, Fintype.card]
  let p₁ : Nat.Partition 4 := ⟨{4}, by decide, rfl⟩
  let p₂ : Nat.Partition 4 := ⟨{3, 1}, by decide, rfl⟩
  let p₃ : Nat.Partition 4 := ⟨{2, 2}, by decide, rfl⟩
  let p₄ : Nat.Partition 4 := ⟨{2, 1, 1}, by decide, rfl⟩
  let p₅ : Nat.Partition 4 := ⟨{1, 1, 1, 1}, by decide, rfl⟩
  have huniv : (Finset.univ : Finset (Nat.Partition 4)) = {p₁, p₂, p₃, p₄, p₅} := by
    ext μ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Nat.Partition.ext_iff]
    exact oneDimPartitions_four μ
  rw [huniv, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]
    exact fun h ↦ absurd (congrArg Nat.Partition.parts h) (by decide)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ absurd (congrArg Nat.Partition.parts h) (by decide),
      fun h ↦ absurd (congrArg Nat.Partition.parts h) (by decide)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ absurd (congrArg Nat.Partition.parts h) (by decide),
      fun h ↦ absurd (congrArg Nat.Partition.parts h) (by decide),
      fun h ↦ absurd (congrArg Nat.Partition.parts h) (by decide)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ absurd (congrArg Nat.Partition.parts h) (by decide),
      fun h ↦ absurd (congrArg Nat.Partition.parts h) (by decide),
      fun h ↦ absurd (congrArg Nat.Partition.parts h) (by decide),
      fun h ↦ absurd (congrArg Nat.Partition.parts h) (by decide)⟩

/-- Canonical equivalence between Mathlib `Nat.Partition n` and `MultiDimPartition 1 n` via
`YoungDiagram.equivPartition` and `MultidimYoungDiagram.orderIsoYoungDiagram`. -/
def oneDimPartitionEquivMultiDimPartition (n : ℕ) :
    Nat.Partition n ≃ MultiDimPartition 1 n where
  toFun p :=
    ⟨MultidimYoungDiagram.orderIsoYoungDiagram.symm (YoungDiagram.ofPartition p), by
      rw [MultidimYoungDiagram.volume_orderIsoYoungDiagram_symm, YoungDiagram.card_ofPartition]⟩
  invFun π :=
    YoungDiagram.equivPartition
      ⟨MultidimYoungDiagram.orderIsoYoungDiagram π.diagram, by
        rw [MultidimYoungDiagram.card_orderIsoYoungDiagram, π.volume_eq]⟩
  left_inv p := by
    change YoungDiagram.equivPartition
      ⟨MultidimYoungDiagram.orderIsoYoungDiagram
        (MultidimYoungDiagram.orderIsoYoungDiagram.symm (YoungDiagram.ofPartition p)), _⟩ = p
    simp_rw [MultidimYoungDiagram.orderIsoYoungDiagram.apply_symm_apply]
    exact YoungDiagram.toPartition_ofPartition
  right_inv π := by
    apply MultiDimPartition.ext
    change MultidimYoungDiagram.orderIsoYoungDiagram.symm
      (YoungDiagram.ofPartition (YoungDiagram.equivPartition
        ⟨MultidimYoungDiagram.orderIsoYoungDiagram π.diagram, _⟩)) = π.diagram
    have hcard : (MultidimYoungDiagram.orderIsoYoungDiagram π.diagram).card = n := by
      rw [MultidimYoungDiagram.card_orderIsoYoungDiagram, π.volume_eq]
    have hto : YoungDiagram.equivPartition
        ⟨MultidimYoungDiagram.orderIsoYoungDiagram π.diagram, hcard⟩ =
        (MultidimYoungDiagram.orderIsoYoungDiagram π.diagram).toPartition hcard := rfl
    rw [hto, YoungDiagram.ofPartition_toPartition,
      MultidimYoungDiagram.orderIsoYoungDiagram.symm_apply_apply]

/-- Diagram formula for `oneDimPartitionEquivMultiDimPartition`. -/
@[simp]
theorem oneDimPartitionEquivMultiDimPartition_apply_diagram (n : ℕ) (p : Nat.Partition n) :
    (oneDimPartitionEquivMultiDimPartition n p).diagram =
      MultidimYoungDiagram.orderIsoYoungDiagram.symm (YoungDiagram.ofPartition p) :=
  rfl

/-- The number $p_m(n) = \#\mathcal{P}_m(n)$ of $m$-dimensional integer partitions of $n$. -/
def multiDimPartitionCount (m n : ℕ) : ℕ :=
  Fintype.card (MultiDimPartition m n)

/-- Definitional equation for `multiDimPartitionCount`. -/
theorem multiDimPartitionCount_def (m n : ℕ) :
    multiDimPartitionCount m n = Fintype.card (MultiDimPartition m n) :=
  rfl

/-- For $m = 1$, $p_1(n)$ agrees with the $1$-dimensional partition count $p(n)$. -/
theorem multiDimPartitionCount_one (n : ℕ) :
    multiDimPartitionCount 1 n = oneDimPartitionCount n :=
  Fintype.card_congr (oneDimPartitionEquivMultiDimPartition n).symm

/-- Every non-identity permutation in $S_2$ is the transposition `Equiv.swap 0 1`. -/
theorem equiv_swap_of_ne_one_fin_two {τ : Equiv.Perm (Fin 2)} (hτ : τ ≠ 1) :
    τ = Equiv.swap 0 1 := by
  have hne : τ 0 ≠ 0 := by
    intro h0
    apply hτ
    ext i
    fin_cases i
    · simpa using h0
    · have h1 := τ.injective.ne (by decide : (1 : Fin 2) ≠ 0)
      rw [h0] at h1
      have hfin : τ 1 = 0 ∨ τ 1 = 1 := by omega
      exact congrArg Fin.val (hfin.resolve_left h1)
  have h01 : τ 0 = 1 := by
    have hfin : τ 0 = 0 ∨ τ 0 = 1 := by omega
    exact hfin.resolve_left hne
  have h10 : τ 1 = 0 := by
    have hneq := τ.injective.ne (by decide : (1 : Fin 2) ≠ 0)
    rw [h01] at hneq
    have hfin : τ 1 = 0 ∨ τ 1 = 1 := by omega
    exact hfin.resolve_right hneq
  ext i
  fin_cases i <;> simp [h01, h10]

private lemma orderIsoYoungDiagram_symmPartition_swap01 {n : ℕ} (π : MultiDimPartition 1 n) :
    MultidimYoungDiagram.orderIsoYoungDiagram (symmPartition (Equiv.swap 0 1) π).diagram =
      (MultidimYoungDiagram.orderIsoYoungDiagram π.diagram).transpose := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, MultidimYoungDiagram.mem_orderIsoYoungDiagram,
    YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
    MultidimYoungDiagram.mem_orderIsoYoungDiagram, MultiDimPartition.mem_diagram,
    mem_symmPartition_iff, ← MultiDimPartition.mem_diagram]
  have hfun : (fun k : Fin 2 ↦ ![i, j] (Equiv.swap 0 1 k)) = ![j, i] := by
    ext k
    fin_cases k <;> rfl
  rw [hfun]
  rfl

/-- Swapping coordinates in `MultiDimPartition 1 n` corresponds to partition conjugation under
`oneDimPartitionEquivMultiDimPartition`. -/
theorem oneDimPartitionEquivMultiDimPartition_swap01 (n : ℕ) (p : Nat.Partition n) :
    symmPartition (Equiv.swap 0 1) (oneDimPartitionEquivMultiDimPartition n p) =
      oneDimPartitionEquivMultiDimPartition n p.conjugate := by
  apply MultiDimPartition.ext
  apply MultidimYoungDiagram.orderIsoYoungDiagram.injective
  rw [orderIsoYoungDiagram_symmPartition_swap01]
  change (MultidimYoungDiagram.orderIsoYoungDiagram
      (MultidimYoungDiagram.orderIsoYoungDiagram.symm (YoungDiagram.ofPartition p))).transpose =
    MultidimYoungDiagram.orderIsoYoungDiagram
      (MultidimYoungDiagram.orderIsoYoungDiagram.symm (YoungDiagram.ofPartition p.conjugate))
  simp_rw [MultidimYoungDiagram.orderIsoYoungDiagram.apply_symm_apply]
  exact (YoungDiagram.ofPartition_conjugate p).symm

/-- A $1$-dimensional partition $\pi \in \mathcal{P}_1(n)$ is `(Equiv.swap 0 1)`-self-symmetric if
and only if its `YoungDiagram` is self-conjugate (`YoungDiagram.IsSelfConjugate`). -/
theorem isSelfSymmetric_swap01_iff_isSelfConjugate {n : ℕ} (π : MultiDimPartition 1 n) :
    IsSelfSymmetric (Equiv.swap 0 1) π ↔
      (MultidimYoungDiagram.orderIsoYoungDiagram π.diagram).IsSelfConjugate := by
  rw [isSelfSymmetric_def, YoungDiagram.isSelfConjugate_iff,
    ← orderIsoYoungDiagram_symmPartition_swap01, eq_comm]
  constructor
  · intro h
    exact congrArg (fun ρ : MultiDimPartition 1 n ↦
      MultidimYoungDiagram.orderIsoYoungDiagram ρ.diagram) h
  · intro h
    exact MultiDimPartition.ext (MultidimYoungDiagram.orderIsoYoungDiagram.injective h)

/-! ### 2. Rectangular-box partition predicate and formal source discrepancies -/

/-- Literal $0$-based formalization of the rectangular-box partition predicate: `k : Fin m → ℕ`
satisfies `1 ≤ k j ≤ n`, and `a : (Fin m → ℕ) → ℕ` is coordinatewise non-increasing on
`{i | ∀ j, i j < k j}`, bounded below by `1` on that box, and sums to `n` over the box. -/
def IsFullBoxArray (m n : ℕ) (k : Fin m → ℕ) (a : (Fin m → ℕ) → ℕ) : Prop :=
  (∀ j : Fin m, 1 ≤ k j ∧ k j ≤ n) ∧
    (∀ i i' : Fin m → ℕ, (∀ j, i j < k j) → (∀ j, i' j < k j) → i ≤ i' → a i' ≤ a i) ∧
    (∀ i : Fin m → ℕ, (∀ j, i j < k j) → 1 ≤ a i) ∧
    ∑ i ∈ Fintype.piFinset (fun j : Fin m ↦ Finset.range (k j)), a i = n

/-- Definitional equation for `IsFullBoxArray`. -/
theorem isFullBoxArray_def (m n : ℕ) (k : Fin m → ℕ) (a : (Fin m → ℕ) → ℕ) :
    IsFullBoxArray m n k a =
      ((∀ j : Fin m, 1 ≤ k j ∧ k j ≤ n) ∧
        (∀ i i' : Fin m → ℕ, (∀ j, i j < k j) → (∀ j, i' j < k j) → i ≤ i' → a i' ≤ a i) ∧
        (∀ i : Fin m → ℕ, (∀ j, i j < k j) → 1 ≤ a i) ∧
        ∑ i ∈ Fintype.piFinset (fun j : Fin m ↦ Finset.range (k j)), a i = n) :=
  rfl

/-- Characterization of `IsFullBoxArray`. -/
@[simp]
theorem isFullBoxArray_iff (m n : ℕ) (k : Fin m → ℕ) (a : (Fin m → ℕ) → ℕ) :
    IsFullBoxArray m n k a ↔
      (∀ j : Fin m, 1 ≤ k j ∧ k j ≤ n) ∧
        (∀ i i' : Fin m → ℕ, (∀ j, i j < k j) → (∀ j, i' j < k j) → i ≤ i' → a i' ≤ a i) ∧
        (∀ i : Fin m → ℕ, (∀ j, i j < k j) → 1 ≤ a i) ∧
        ∑ i ∈ Fintype.piFinset (fun j : Fin m ↦ Finset.range (k j)), a i = n :=
  Iff.rfl

/-- Erratum witness for `n = 0`: when `m > 0`, no array satisfies `IsFullBoxArray m 0 k a` because
`1 ≤ k 0 ≤ 0` is impossible. -/
theorem erratum_defMultipart_zero (m : ℕ) (hm : 0 < m) :
    ¬ ∃ k a, IsFullBoxArray m 0 k a := by
  rintro ⟨k, a, hk, _, _, _⟩
  have h0 := hk ⟨0, hm⟩
  omega

private lemma piFinset_fin2_one_one {k : Fin 2 → ℕ} (hk0 : k 0 = 1) (hk1 : k 1 = 1) :
    Fintype.piFinset (fun j : Fin 2 ↦ Finset.range (k j)) = {![0, 0]} := by
  ext i
  simp only [Fintype.mem_piFinset, Finset.mem_range, Fin.forall_fin_two, hk0, hk1,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hi0, hi1⟩; funext j; fin_cases j <;> simp <;> omega
  · rintro rfl; simp

private lemma piFinset_fin2_one_two {k : Fin 2 → ℕ} (hk0 : k 0 = 1) (hk1 : k 1 = 2) :
    Fintype.piFinset (fun j : Fin 2 ↦ Finset.range (k j)) = {![0, 0], ![0, 1]} := by
  ext i
  simp only [Fintype.mem_piFinset, Finset.mem_range, Fin.forall_fin_two, hk0, hk1,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hi0, hi1⟩
    rcases (by omega : i 1 = 0 ∨ i 1 = 1) with hi1' | hi1'
    · left; funext j; fin_cases j <;> simp <;> omega
    · right; funext j; fin_cases j <;> simp <;> omega
  · rintro (rfl | rfl) <;> simp

private lemma piFinset_fin2_two_one {k : Fin 2 → ℕ} (hk0 : k 0 = 2) (hk1 : k 1 = 1) :
    Fintype.piFinset (fun j : Fin 2 ↦ Finset.range (k j)) = {![0, 0], ![1, 0]} := by
  ext i
  simp only [Fintype.mem_piFinset, Finset.mem_range, Fin.forall_fin_two, hk0, hk1,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hi0, hi1⟩
    rcases (by omega : i 0 = 0 ∨ i 0 = 1) with hi0' | hi0'
    · left; funext j; fin_cases j <;> simp <;> omega
    · right; funext j; fin_cases j <;> simp <;> omega
  · rintro (rfl | rfl) <;> simp

private lemma piFinset_fin2_two_two {k : Fin 2 → ℕ} (hk0 : k 0 = 2) (hk1 : k 1 = 2) :
    Fintype.piFinset (fun j : Fin 2 ↦ Finset.range (k j)) =
      {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by
  ext i
  simp only [Fintype.mem_piFinset, Finset.mem_range, Fin.forall_fin_two, hk0, hk1,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hi0, hi1⟩
    rcases (by omega : i 0 = 0 ∨ i 0 = 1) with hi0' | hi0' <;>
      rcases (by omega : i 1 = 0 ∨ i 1 = 1) with hi1' | hi1'
    · left; funext j; fin_cases j <;> simp <;> omega
    · right; left; funext j; fin_cases j <;> simp <;> omega
    · right; right; left; funext j; fin_cases j <;> simp <;> omega
    · right; right; right; funext j; fin_cases j <;> simp <;> omega
  · rintro (rfl | rfl | rfl | rfl) <;> simp

private lemma sum_twoByTwo_box {k : Fin 2 → ℕ} (hk0 : k 0 = 2) (hk1 : k 1 = 2)
    (a : (Fin 2 → ℕ) → ℕ) :
    ∑ i ∈ Fintype.piFinset (fun j : Fin 2 ↦ Finset.range (k j)), a i =
      a ![0, 0] + a ![0, 1] + a ![1, 0] + a ![1, 1] := by
  have h01 : (![0, 0] : Fin 2 → ℕ) ≠ ![0, 1] := by decide
  have h02 : (![0, 0] : Fin 2 → ℕ) ≠ ![1, 0] := by decide
  have h03 : (![0, 0] : Fin 2 → ℕ) ≠ ![1, 1] := by decide
  have h12 : (![0, 1] : Fin 2 → ℕ) ≠ ![1, 0] := by decide
  have h13 : (![0, 1] : Fin 2 → ℕ) ≠ ![1, 1] := by decide
  have h23 : (![1, 0] : Fin 2 → ℕ) ≠ ![1, 1] := by decide
  rw [piFinset_fin2_two_two hk0 hk1, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_singleton]
  · ring
  · simp [h23]
  · simp [h12, h13]
  · simp [h01, h02, h03]

/-- Any $2 \times 2$ grid with all entries at least $1$ has total sum at least $4$. -/
theorem erratum_defMultipart_twoByTwo_sum_ge_four (k : Fin 2 → ℕ)
    (hk0 : k 0 = 2) (hk1 : k 1 = 2) (a : (Fin 2 → ℕ) → ℕ)
    (hpos : ∀ i : Fin 2 → ℕ, (∀ j, i j < k j) → 1 ≤ a i) :
    4 ≤ ∑ i ∈ Fintype.piFinset (fun j : Fin 2 ↦ Finset.range (k j)), a i := by
  rw [sum_twoByTwo_box hk0 hk1]
  have h00 : 1 ≤ a ![0, 0] := hpos ![0, 0] fun j ↦ by fin_cases j <;> simp [hk0, hk1]
  have h01 : 1 ≤ a ![0, 1] := hpos ![0, 1] fun j ↦ by fin_cases j <;> simp [hk0, hk1]
  have h10 : 1 ≤ a ![1, 0] := hpos ![1, 0] fun j ↦ by fin_cases j <;> simp [hk0, hk1]
  have h11 : 1 ≤ a ![1, 1] := hpos ![1, 1] fun j ↦ by fin_cases j <;> simp [hk0, hk1]
  omega

/-- Erratum witness for a $2 \times 2$ box with $a(0, 0) \ge 2$: a full $2 \times 2$ grid with
positive entries and $a(0, 0) \ge 2$ has sum $\ge 5 > 4$, so no such array satisfies
`IsFullBoxArray 2 4 k a`. -/
theorem erratum_defMultipart_twoByTwo_not_four (k : Fin 2 → ℕ)
    (hk0 : k 0 = 2) (hk1 : k 1 = 2) :
    ¬ ∃ a : (Fin 2 → ℕ) → ℕ, IsFullBoxArray 2 4 k a ∧ 2 ≤ a ![0, 0] := by
  rintro ⟨a, ⟨_, _, hpos, hsum⟩, ha00⟩
  rw [sum_twoByTwo_box hk0 hk1] at hsum
  have h01 : 1 ≤ a ![0, 1] := hpos ![0, 1] fun j ↦ by fin_cases j <;> simp [hk0, hk1]
  have h10 : 1 ≤ a ![1, 0] := hpos ![1, 0] fun j ↦ by fin_cases j <;> simp [hk0, hk1]
  have h11 : 1 ≤ a ![1, 1] := hpos ![1, 1] fun j ↦ by fin_cases j <;> simp [hk0, hk1]
  omega

/-- A $2$-dimensional staircase partition of $4$ having heights $a(0,0) = 2$, $a(0,1) = 1$, and
$a(1,0) = 1$. -/
def example21Left : MultiDimPartition 2 4 :=
  ofProdFinset3 {(0, 0, 0), (0, 1, 0), (1, 0, 0), (0, 0, 1)} (by decide) (by decide)

private lemma eq_fin3_vec_iff (c : Fin 3 → ℕ) (x y z : ℕ) :
    c = ![x, y, z] ↔ c 0 = x ∧ c 1 = y ∧ c 2 = z := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩; ext i; fin_cases i <;> simp [h0, h1, h2]

/-- The cell set of `example21Left`. -/
@[simp]
theorem cells_example21Left :
    example21Left.diagram.cells = {![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![0, 0, 1]} := by
  ext c
  rw [MultiDimPartition.mem_cells, example21Left, mem_ofProdFinset3]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, ← eq_fin3_vec_iff]

/-- A $2$-dimensional staircase partition of $9$ having heights $a(0,0) = 3$, $a(0,1) = 1$,
$a(0,2) = 1$, $a(1,0) = 2$, $a(1,1) = 1$, and $a(2,0) = 1$. -/
def example21Right : MultiDimPartition 2 9 :=
  ofProdFinset3 {(0, 0, 0), (0, 1, 0), (0, 2, 0), (1, 0, 0), (1, 1, 0), (2, 0, 0),
    (1, 0, 1), (0, 0, 1), (0, 0, 2)} (by decide) (by decide)

/-- The cell set of `example21Right`. -/
@[simp]
theorem cells_example21Right :
    example21Right.diagram.cells =
      {![0, 0, 0], ![0, 1, 0], ![0, 2, 0], ![1, 0, 0], ![1, 1, 0], ![2, 0, 0],
        ![1, 0, 1], ![0, 0, 1], ![0, 0, 2]} := by
  ext c
  rw [MultiDimPartition.mem_cells, example21Right, mem_ofProdFinset3]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, ← eq_fin3_vec_iff]

private lemma not_isFullBoxArray_of_sparse_two {n : ℕ} (a : (Fin 2 → ℕ) → ℕ)
    (h11 : a ![1, 1] = 0) (h02 : a ![0, 2] = 0) (h20 : a ![2, 0] = 0)
    (hn1 : a ![0, 0] ≠ n)
    (hn0 : a ![0, 0] + a ![0, 1] ≠ n)
    (hn2 : a ![0, 0] + a ![1, 0] ≠ n) :
    ∀ k : Fin 2 → ℕ, ¬ IsFullBoxArray 2 n k a := by
  rintro k ⟨hk, _, hpos, hsum⟩
  obtain ⟨hk0_pos, hk0_le⟩ := hk 0
  obtain ⟨hk1_pos, hk1_le⟩ := hk 1
  by_cases h0 : k 0 = 1
  · have hlt2 : ¬ 2 < k 1 := fun h ↦ by
      have hge := hpos ![0, 2] fun j ↦ by fin_cases j <;> simp [h0, h]
      simp [h02] at hge
    rcases (by omega : k 1 = 1 ∨ k 1 = 2) with h1 | h1
    · rw [piFinset_fin2_one_one h0 h1, Finset.sum_singleton] at hsum
      exact hn1 hsum
    · have hne : (![0, 0] : Fin 2 → ℕ) ≠ ![0, 1] := by decide
      rw [piFinset_fin2_one_two h0 h1, Finset.sum_insert (by simp [hne]),
        Finset.sum_singleton] at hsum
      exact hn0 hsum
  · have hlt1 : ¬ 1 < k 1 := fun h ↦ by
      have hge := hpos ![1, 1] fun j ↦ by fin_cases j <;> simp <;> omega
      simp [h11] at hge
    have h1 : k 1 = 1 := by omega
    have hlt0 : ¬ 2 < k 0 := fun h ↦ by
      have hge := hpos ![2, 0] fun j ↦ by fin_cases j <;> simp [h1, h]
      simp [h20] at hge
    have h0' : k 0 = 2 := by omega
    have hne : (![0, 0] : Fin 2 → ℕ) ≠ ![1, 0] := by decide
    rw [piFinset_fin2_two_one h0' h1, Finset.sum_insert (by simp [hne]),
      Finset.sum_singleton] at hsum
    exact hn2 hsum

private lemma array_val_ofProdFinset3_iff {n : ℕ} (S : Finset (ℕ × ℕ × ℕ))
    (hLower : ∀ p ∈ S, ∀ a ∈ Finset.range (p.1 + 1), ∀ b ∈ Finset.range (p.2.1 + 1),
      ∀ c ∈ Finset.range (p.2.2 + 1), (a, b, c) ∈ S)
    (hCard : S.card = n) (x : Fin 2 → ℕ) (α : ℕ) :
    α < (multiDimPartitionEquivArray 2 n (ofProdFinset3 S hLower hCard)).vals x ↔
      (x 0, x 1, α) ∈ S := by
  rw [← mem_iff_lt_multiDimPartitionEquivArray, mem_ofProdFinset3]
  rfl

/-- Erratum witness: the staircase partition `example21Left` of $4$ fails `IsFullBoxArray 2 4 k _`
for every `k : Fin 2 → ℕ`. -/
theorem erratum_defMultipart_example21Left_not_fullBox :
    ¬ ∃ k : Fin 2 → ℕ,
      IsFullBoxArray 2 4 k (multiDimPartitionEquivArray 2 4 example21Left).vals := by
  let a := (multiDimPartitionEquivArray 2 4 example21Left).vals
  have ha_iff : ∀ u v α : ℕ, α < a ![u, v] ↔
      (u, v, α) ∈ ({(0, 0, 0), (0, 1, 0), (1, 0, 0), (0, 0, 1)} :
        Finset (ℕ × ℕ × ℕ)) := fun u v α ↦ by
    dsimp only [a, example21Left]
    exact array_val_ofProdFinset3_iff _ _ _ ![u, v] α
  have ha00 : a ![0, 0] = 2 := by
    have h1 : 1 < a ![0, 0] := (ha_iff 0 0 1).mpr (by decide)
    have h2 : ¬ 2 < a ![0, 0] := fun h ↦ absurd ((ha_iff 0 0 2).mp h) (by decide)
    omega
  have ha01 : a ![0, 1] = 1 := by
    have h0 : 0 < a ![0, 1] := (ha_iff 0 1 0).mpr (by decide)
    have h1 : ¬ 1 < a ![0, 1] := fun h ↦ absurd ((ha_iff 0 1 1).mp h) (by decide)
    omega
  have ha10 : a ![1, 0] = 1 := by
    have h0 : 0 < a ![1, 0] := (ha_iff 1 0 0).mpr (by decide)
    have h1 : ¬ 1 < a ![1, 0] := fun h ↦ absurd ((ha_iff 1 0 1).mp h) (by decide)
    omega
  have ha11 : a ![1, 1] = 0 := by
    have h0 : ¬ 0 < a ![1, 1] := fun h ↦ absurd ((ha_iff 1 1 0).mp h) (by decide)
    omega
  have ha02 : a ![0, 2] = 0 := by
    have h0 : ¬ 0 < a ![0, 2] := fun h ↦ absurd ((ha_iff 0 2 0).mp h) (by decide)
    omega
  have ha20 : a ![2, 0] = 0 := by
    have h0 : ¬ 0 < a ![2, 0] := fun h ↦ absurd ((ha_iff 2 0 0).mp h) (by decide)
    omega
  rintro ⟨k, hk⟩
  exact not_isFullBoxArray_of_sparse_two a ha11 ha02 ha20
    (by omega) (by omega) (by omega) k hk

/-- Erratum witness: the $2 \times 1$ full-box partition of $3$ with $a(0,0) = 2, a(1,0) = 1$
satisfies `IsFullBoxArray 2 3 ![2, 1] _`, yet its `(1 2)`-symmetric image has entries
`a'(0,0) = 1, a'(1,0) = 1, a'(0,1) = 1, a'(1,1) = 0`, which fails `IsFullBoxArray 2 3 k a'` for
every `k : Fin 2 → ℕ`. -/
theorem erratum_defMultipart_not_closed_under_symm :
    ∃ π : MultiDimPartition 2 3,
      IsFullBoxArray 2 3 ![2, 1] (multiDimPartitionEquivArray 2 3 π).vals ∧
        let a' := (multiDimPartitionEquivArray 2 3
          (symmPartition (Equiv.swap (1 : Fin 3) 2) π)).vals
        a' ![0, 0] = 1 ∧ a' ![1, 0] = 1 ∧ a' ![0, 1] = 1 ∧ a' ![1, 1] = 0 ∧
          ∀ k : Fin 2 → ℕ, ¬ IsFullBoxArray 2 3 k a' := by
  let S : Finset (ℕ × ℕ × ℕ) := {(0, 0, 0), (0, 0, 1), (1, 0, 0)}
  let π : MultiDimPartition 2 3 := ofProdFinset3 S (by decide) (by decide)
  let S' : Finset (ℕ × ℕ × ℕ) := {(0, 0, 0), (0, 1, 0), (1, 0, 0)}
  let π' : MultiDimPartition 2 3 := ofProdFinset3 S' (by decide) (by decide)
  have hsymm : symmPartition (Equiv.swap (1 : Fin 3) 2) π = π' := by
    ext c
    rw [MultiDimPartition.mem_cells, MultiDimPartition.mem_cells]
    dsimp only [π, π']
    rw [mem_symmPartition_iff, mem_ofProdFinset3, mem_ofProdFinset3]
    have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := rfl
    have h1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := rfl
    have h2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := rfl
    rw [h0, h1, h2]
    simp only [S, S', Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    tauto
  have hπ_iff : ∀ u v α : ℕ, α < (multiDimPartitionEquivArray 2 3 π).vals ![u, v] ↔
      (u, v, α) ∈ S := fun u v α ↦ by
    dsimp only [π]
    exact array_val_ofProdFinset3_iff S _ _ ![u, v] α
  have ha00_val : (multiDimPartitionEquivArray 2 3 π).vals ![0, 0] = 2 := by
    have h1 : 1 < (multiDimPartitionEquivArray 2 3 π).vals ![0, 0] :=
      (hπ_iff 0 0 1).mpr (by decide)
    have h2 : ¬ 2 < (multiDimPartitionEquivArray 2 3 π).vals ![0, 0] :=
      fun h ↦ absurd ((hπ_iff 0 0 2).mp h) (by decide)
    omega
  have ha10_val : (multiDimPartitionEquivArray 2 3 π).vals ![1, 0] = 1 := by
    have h0 : 0 < (multiDimPartitionEquivArray 2 3 π).vals ![1, 0] :=
      (hπ_iff 1 0 0).mpr (by decide)
    have h1 : ¬ 1 < (multiDimPartitionEquivArray 2 3 π).vals ![1, 0] :=
      fun h ↦ absurd ((hπ_iff 1 0 1).mp h) (by decide)
    omega
  refine ⟨π, ?_, ?_⟩
  · refine ⟨fun j ↦ by fin_cases j <;> decide, ?_, ?_, ?_⟩
    · intro i i' hi hi' hle
      have hi_cases : i = ![0, 0] ∨ i = ![1, 0] := by
        have h0 := hi 0; have h1 := hi 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        rcases (by omega : i 0 = 0 ∨ i 0 = 1) with h0' | h0' <;>
          [left; right] <;> funext j <;> fin_cases j <;> simp <;> omega
      have hi'_cases : i' = ![0, 0] ∨ i' = ![1, 0] := by
        have h0 := hi' 0; have h1 := hi' 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        rcases (by omega : i' 0 = 0 ∨ i' 0 = 1) with h0' | h0' <;>
          [left; right] <;> funext j <;> fin_cases j <;> simp <;> omega
      rcases hi_cases with rfl | rfl <;> rcases hi'_cases with rfl | rfl
      · exact le_rfl
      · rw [ha00_val, ha10_val]; decide
      · exact absurd (hle 0) (by decide)
      · exact le_rfl
    · intro i hi
      have h0 := hi 0; have h1 := hi 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      rcases (by omega : i 0 = 0 ∨ i 0 = 1) with h0' | h0'
      · have heq : i = ![0, 0] := funext fun j ↦ by fin_cases j <;> simp <;> omega
        rw [heq, ha00_val]
        decide
      · have heq : i = ![1, 0] := funext fun j ↦ by fin_cases j <;> simp <;> omega
        rw [heq, ha10_val]
    · have hk0 : (![2, 1] : Fin 2 → ℕ) 0 = 2 := rfl
      have hk1 : (![2, 1] : Fin 2 → ℕ) 1 = 1 := rfl
      have hne : (![0, 0] : Fin 2 → ℕ) ≠ ![1, 0] := by decide
      rw [piFinset_fin2_two_one hk0 hk1, Finset.sum_insert (by simp [hne]), Finset.sum_singleton,
        ha00_val, ha10_val]
  · dsimp only
    rw [hsymm]
    let a' := (multiDimPartitionEquivArray 2 3 π').vals
    have hπ'_iff : ∀ u v α : ℕ, α < a' ![u, v] ↔ (u, v, α) ∈ S' := fun u v α ↦ by
      dsimp only [a', π']
      exact array_val_ofProdFinset3_iff S' _ _ ![u, v] α
    have h00 : a' ![0, 0] = 1 := by
      have hp : 0 < a' ![0, 0] := (hπ'_iff 0 0 0).mpr (by decide)
      have hn : ¬ 1 < a' ![0, 0] := fun h ↦ absurd ((hπ'_iff 0 0 1).mp h) (by decide)
      omega
    have h10 : a' ![1, 0] = 1 := by
      have hp : 0 < a' ![1, 0] := (hπ'_iff 1 0 0).mpr (by decide)
      have hn : ¬ 1 < a' ![1, 0] := fun h ↦ absurd ((hπ'_iff 1 0 1).mp h) (by decide)
      omega
    have h01 : a' ![0, 1] = 1 := by
      have hp : 0 < a' ![0, 1] := (hπ'_iff 0 1 0).mpr (by decide)
      have hn : ¬ 1 < a' ![0, 1] := fun h ↦ absurd ((hπ'_iff 0 1 1).mp h) (by decide)
      omega
    have h11 : a' ![1, 1] = 0 := by
      have hn : ¬ 0 < a' ![1, 1] := fun h ↦ absurd ((hπ'_iff 1 1 0).mp h) (by decide)
      omega
    have h02 : a' ![0, 2] = 0 := by
      have hn : ¬ 0 < a' ![0, 2] := fun h ↦ absurd ((hπ'_iff 0 2 0).mp h) (by decide)
      omega
    have h20 : a' ![2, 0] = 0 := by
      have hn : ¬ 0 < a' ![2, 0] := fun h ↦ absurd ((hπ'_iff 2 0 0).mp h) (by decide)
      omega
    refine ⟨h00, h10, h01, h11, not_isFullBoxArray_of_sparse_two a' h11 h02 h20
      (by omega) (by omega) (by omega)⟩

end Papers.arxiv_2310_10474
