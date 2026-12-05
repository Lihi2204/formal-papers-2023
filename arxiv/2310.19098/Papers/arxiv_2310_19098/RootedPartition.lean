module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruce E. Sagan, "Rooted partitions and
   number-theoretic functions", arXiv:2310.19098v1, https://arxiv.org/abs/2310.19098v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import PaperLib.Combinatorics.Partition.PartMultiplicity
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Rooted Partitions, Direct Sums, and Introductory Bridges

This module formalizes the number-theoretic notations and rooted-partition machinery introduced in
Section 1 of Bruce E. Sagan, *"Rooted partitions and number-theoretic functions"*
(`arXiv:2310.19098v1`, `main.tex`).

## Main declarations

- **Number-theoretic notations (`Nat`, `ArithmeticFunction`)**:
  - `Nat.phiFinset`, `Nat.mem_phiFinset`, `Nat.card_phiFinset_of_pos`: the coprime residue finset
    $\Phi(n) = \{k \in [n] \mid \gcd(k, n) = 1\}$ and the bridge $\#\Phi(n) = \phi(n)$ for
    $1 \le n$.
  - `ArithmeticFunction.moebius_eq_ite_primeFactors_card`: characterization of the Möbius function
    $\mu(n)$ in terms of squarefreeness and the number $\delta(n) = \#\mathrm{primeFactors}(n)$ of
    distinct prime divisors (`\eqref{MuEq}`).
- **Rooted partitions (`Nat.RootedPartition`)**:
  - `Nat.RootedPartition`: canonical structure representing a partition $\lambda \vdash n$ with one
    part $\hat{k}$ singled out among the copies of $k$ ordered from left to right.
  - `Nat.RootedPartition.equivSigmaFinCount`, `Nat.RootedPartition.equivSortedPartPos`,
    `Nat.RootedPartition.getElem_sort_equivSortedPartPos`: finite sigma and sorted-sequence
    bijections, together with the induced `Fintype` instance.
  - `Nat.RootedPartition.cast`, `Nat.RootedPartition.rootPos`, `Nat.RootedPartition.tailCount`,
    `Nat.RootedPartition.ext_parts`: size-equality transport, `1`-indexed root position, right-tail
    copy count, and multiset-level extensionality.
- **Direct sums and canonical factorizations (`Nat.RootedPartition`)**:
  - `Nat.RootedPartition.prepend`, `Nat.RootedPartition.append`: non-commutative direct sum
    operations $\mu \oplus \nu$ combining an unrooted partition and a rooted partition.
  - `Nat.RootedPartition.replicateFirst`, `Nat.RootedPartition.tailComplement`,
    `Nat.RootedPartition.prepend_tailComplement_replicateFirst`,
    `Nat.RootedPartition.tailComplement_prepend_replicateFirst_parts`: uniform first-rooted blocks
    $(\hat{k}, k, \dots, k)$ and canonical factorization $\lambda = \mu \oplus (\hat{k}, k^{m-1})$.
  - `Nat.RootedPartition.ofOnesAtPos`, `Nat.RootedPartition.ofOnesAtPos_upperPartition_two`:
    constructor and canonical decomposition for partitions rooted at `1`.
- **Rooted partition finsets, cardinalities, and worked examples (`Nat.RootedPartition`)**:
  - `Nat.RootedPartition.rootedAt`, `Nat.RootedPartition.restrictedRootedAt`,
    `Nat.RootedPartition.card_restrictedRootedAt`, `Nat.RootedPartition.card_rootedAt`: the finite
    sets $\mathcal{S}_k(n)$ and $\mathcal{S}_k^{\ge r}(n)$ and the identity
    $\#\mathcal{S}_k^{\ge r}(n) = S_k^{\ge r}(n)$ for all parameters.
  - `Nat.RootedPartition.card_rootedAt_two_examplePartition13`,
    `Nat.RootedPartition.directSum_not_comm_example26`: worked examples from Section 1.

## Source correspondence

- `main.tex`, Section 1 (`Introduction`):
  - Coprime set $\Phi(n)$ and $\phi(n) = \#\Phi(n)$ (lines 606–614): `Nat.phiFinset`,
    `Nat.card_phiFinset_of_pos`.
  - Möbius formula `\eqref{MuEq}` (lines 615–623):
    `ArithmeticFunction.moebius_eq_ite_primeFactors_card`.
  - Partition example $p(4) = 5$, $S_1(4) = 7$ (lines 630–637) and Fine–Stanley identity
    `\eqref{fg}` (lines 641–655): established upstream by `Nat.Partition.card_partition_four`,
    `Nat.Partition.partCountSum_one_four`, and
    `Nat.Partition.sum_partCount_eq_sum_frequentDistinctCount` (re-exported via
    `PaperLib.Combinatorics.Partition.PartMultiplicity`).
  - Rooted partitions, $\mathcal{S}_k(n)$, $\mathcal{S}_k^{\ge r}(n)$, and
    $\#\mathcal{S}_k^{\ge r}(n) = S_k^{\ge r}(n)$ (lines 678–694): `Nat.RootedPartition`,
    `Nat.RootedPartition.equivSortedPartPos`, `Nat.RootedPartition.rootedAt`,
    `Nat.RootedPartition.restrictedRootedAt`, `Nat.RootedPartition.card_restrictedRootedAt`,
    `Nat.RootedPartition.card_rootedAt`, `Nat.RootedPartition.card_rootedAt_two_examplePartition13`.
  - Direct sum $\oplus$ and non-commutativity example (lines 695–705):
    `Nat.RootedPartition.prepend`, `Nat.RootedPartition.append`,
    `Nat.RootedPartition.replicateFirst`, `Nat.RootedPartition.tailComplement`,
    `Nat.RootedPartition.ofOnesAtPos`, `Nat.RootedPartition.directSum_not_comm_example26`.

-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2310_19098

/-! ### Section 1: Number-Theoretic Notations -/

/-- The subset $\Phi(n) = \{k \in \{1, \dots, n\} \mid \gcd(k, n) = 1\}$ of positive integers at
most `n` that are coprime to `n`. -/
def phiFinset (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter (Nat.Coprime · n)

/-- Definitional unfolding of `phiFinset`. -/
theorem phiFinset_def (n : ℕ) : phiFinset n = (Finset.Icc 1 n).filter (Nat.Coprime · n) := rfl

@[simp, grind =] theorem mem_phiFinset {n k : ℕ} :
    k ∈ phiFinset n ↔ 1 ≤ k ∧ k ≤ n ∧ k.Coprime n := by
  simp [phiFinset_def, and_assoc]

@[simp] theorem phiFinset_zero : phiFinset 0 = ∅ := by
  ext k; simp only [mem_phiFinset, Finset.notMem_empty, iff_false, not_and]; omega

@[simp] theorem phiFinset_one : phiFinset 1 = {1} := by
  ext k
  simp only [mem_phiFinset, Nat.coprime_one_right_eq_true, and_true, Finset.mem_singleton]
  omega

/-- For `1 ≤ n`, the cardinality of `phiFinset n` equals Euler's totient `n.totient`. -/
@[simp] theorem card_phiFinset_of_pos {n : ℕ} (hn : 1 ≤ n) : #(phiFinset n) = n.totient := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · have hset : phiFinset n = (Finset.range n).filter n.Coprime := by
      ext k
      simp only [mem_phiFinset, Finset.mem_filter, Finset.mem_range, Nat.coprime_comm (m := n)]
      refine ⟨fun ⟨_, hkn, hcop⟩ ↦ ⟨?_, hcop⟩, fun ⟨hkn, hcop⟩ ↦ ?_⟩
      · rcases eq_or_lt_of_le hkn with rfl | hlt
        · have hgcd := hcop.gcd_eq_one; rw [Nat.gcd_self] at hgcd; omega
        · exact hlt
      · rcases eq_zero_or_pos k with rfl | hkpos
        · have hgcd := hcop.gcd_eq_one; rw [Nat.gcd_zero_right] at hgcd; omega
        · exact ⟨hkpos, hkn.le, hcop⟩
    rw [hset, Nat.totient_eq_card_coprime]

/-- Formula for the Möbius function $\mu(n)$ in terms of squarefreeness and the number
`n.primeFactors.card` of distinct prime divisors of `n`. -/
theorem moebius_eq_ite_primeFactors_card (n : ℕ) :
    ArithmeticFunction.moebius n =
      if Squarefree n then (-1 : ℤ) ^ n.primeFactors.card else 0 := by
  by_cases h : Squarefree n
  · rw [ite_eq_left h, ArithmeticFunction.moebius_apply_of_squarefree h,
      ← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
      (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree h.ne_zero).mpr h]
  · rw [ite_eq_right h, ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]

/-! ### Section 2: Canonical Rooted Partition Carrier -/

/-- A rooted integer partition of `n` ($\lambda \vdash n$ with one part $\hat{k}$ singled out),
represented by its underlying unrooted partition `base : n.Partition`, the root part value
`root : ℕ`, and the `0`-based index `rootIdx` counting copies of `root` strictly preceding
$\hat{k}$ from left to right. -/
@[ext]
structure RootedPartition (n : ℕ) where
  /-- The underlying unrooted integer partition of `n`. -/
  base : n.Partition
  /-- The value `k` of the singled-out part `k̂`. -/
  root : ℕ
  /-- The number of parts equal to `root` strictly preceding `k̂` from left to right. -/
  rootIdx : ℕ
  /-- `rootIdx` is strictly bounded by the multiplicity of `root` in `base`. -/
  rootIdx_lt : rootIdx < base.parts.count root
deriving DecidableEq

namespace RootedPartition

/-- Two rooted partitions of `n` are equal when their `base.parts`, `root`, and `rootIdx` agree. -/
theorem ext_parts {n : ℕ} {μ₁ μ₂ : RootedPartition n} (hparts : μ₁.base.parts = μ₂.base.parts)
    (hroot : μ₁.root = μ₂.root) (hidx : μ₁.rootIdx = μ₂.rootIdx) : μ₁ = μ₂ :=
  RootedPartition.ext (Nat.Partition.ext hparts) hroot hidx

/-- The root part has positive multiplicity in the underlying partition. -/
theorem count_root_pos {n : ℕ} (μ : RootedPartition n) : 0 < μ.base.parts.count μ.root :=
  (Nat.zero_le _).trans_lt μ.rootIdx_lt

/-- The root part occurs in `μ.base.parts`. -/
theorem root_mem_parts {n : ℕ} (μ : RootedPartition n) : μ.root ∈ μ.base.parts :=
  Multiset.count_pos.mp μ.count_root_pos

/-- Every root part of a rooted partition is strictly positive. -/
theorem root_pos {n : ℕ} (μ : RootedPartition n) : 0 < μ.root :=
  μ.base.parts_pos μ.root_mem_parts

/-- Every root part of a rooted partition is at least `1`. -/
theorem one_le_root {n : ℕ} (μ : RootedPartition n) : 1 ≤ μ.root := μ.root_pos

/-- The root part of a rooted partition of `n` is at most `n`. -/
theorem root_le {n : ℕ} (μ : RootedPartition n) : μ.root ≤ n :=
  μ.base.le_of_mem_parts μ.root_mem_parts

/-- Any integer admitting a rooted partition is strictly positive. -/
theorem pos_of_rootedPartition {n : ℕ} (μ : RootedPartition n) : 0 < n :=
  μ.root_pos.trans_le μ.root_le

/-- The empty partition of `0` has no parts, so `RootedPartition 0` is empty. -/
instance : IsEmpty (RootedPartition 0) :=
  ⟨fun μ ↦ (Nat.lt_irrefl 0) μ.pos_of_rootedPartition⟩

/-! #### Equivalences and `Fintype` -/

/-- Equivalence between `RootedPartition n` and dependent triples `(p, k, i)` consisting of an
unrooted partition `p : n.Partition`, a distinct part `k ∈ p.parts.toFinset`, and an occurrence
index `i : Fin (p.parts.count k.1)`. -/
def equivSigmaFinCount (n : ℕ) :
    RootedPartition n ≃ Σ p : n.Partition, Σ k : p.parts.toFinset, Fin (p.parts.count k.1) where
  toFun μ :=
    ⟨μ.base, ⟨μ.root, Multiset.mem_toFinset.mpr μ.root_mem_parts⟩, ⟨μ.rootIdx, μ.rootIdx_lt⟩⟩
  invFun s := { base := s.1, root := s.2.1.1, rootIdx := s.2.2.1, rootIdx_lt := s.2.2.2 }
  left_inv _ := by apply RootedPartition.ext <;> rfl
  right_inv := fun ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

@[simp] theorem equivSigmaFinCount_apply_fst {n : ℕ} (μ : RootedPartition n) :
    (equivSigmaFinCount n μ).1 = μ.base := rfl

@[simp] theorem equivSigmaFinCount_apply_snd_fst_coe {n : ℕ} (μ : RootedPartition n) :
    ((equivSigmaFinCount n μ).2.1 : ℕ) = μ.root := rfl

@[simp] theorem equivSigmaFinCount_apply_snd_snd_val {n : ℕ} (μ : RootedPartition n) :
    (equivSigmaFinCount n μ).2.2.1 = μ.rootIdx := rfl

@[simp] theorem equivSigmaFinCount_symm_base {n : ℕ}
    (s : Σ p : n.Partition, Σ k : p.parts.toFinset, Fin (p.parts.count k.1)) :
    ((equivSigmaFinCount n).symm s).base = s.1 := rfl

@[simp] theorem equivSigmaFinCount_symm_root {n : ℕ}
    (s : Σ p : n.Partition, Σ k : p.parts.toFinset, Fin (p.parts.count k.1)) :
    ((equivSigmaFinCount n).symm s).root = s.2.1.1 := rfl

@[simp] theorem equivSigmaFinCount_symm_rootIdx {n : ℕ}
    (s : Σ p : n.Partition, Σ k : p.parts.toFinset, Fin (p.parts.count k.1)) :
    ((equivSigmaFinCount n).symm s).rootIdx = s.2.2.1 := rfl

/-- Finite enumeration of rooted partitions of `n` via `equivSigmaFinCount`. -/
instance (n : ℕ) : Fintype (RootedPartition n) :=
  Fintype.ofEquiv _ (equivSigmaFinCount n).symm

private lemma length_filter_gt_add_count_le (l : List ℕ) (k : ℕ) :
    (l.filter (· > k)).length + l.count k ≤ l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.filter_cons]
    split_ifs with hgt
    · have hne : a ≠ k := by simp only [gt_iff_lt, decide_eq_true_eq] at hgt; omega
      rw [List.length_cons, List.length_cons, List.count_cons_of_ne hne]; omega
    · rw [List.length_cons, List.count_cons]; split_ifs <;> omega

private lemma filter_gt_eq_nil_of_forall_le {l : List ℕ} {k : ℕ} (h : ∀ x ∈ l, x ≤ k) :
    l.filter (· > k) = [] :=
  List.filter_eq_nil_iff.mpr fun x hx ↦ by
    have hxk := h x hx; simp only [gt_iff_lt, decide_eq_true_eq]; omega

private lemma antitone_getElem_and_take_count :
    ∀ {l : List ℕ} (_hl : l.Pairwise (· ≥ ·)) {k idx : ℕ} (_hidx : idx < l.count k),
      let j := (l.filter (· > k)).length + idx
      have hj : j < l.length :=
        (Nat.add_lt_add_left _hidx _).trans_le (length_filter_gt_add_count_le l k)
      l[j] = k ∧ (l.take j).count k = idx
  | [], _, _, _, hidx => by simp at hidx
  | a :: tl, hl, k, idx, hidx => by
    rw [List.pairwise_cons] at hl
    rcases lt_trichotomy k a with hgt | rfl | hlt
    · have hne : a ≠ k := Nat.ne_of_gt hgt
      have hidx' : idx < tl.count k := by simpa [List.count_cons_of_ne hne] using hidx
      obtain ⟨hget, htake⟩ := antitone_getElem_and_take_count hl.2 hidx'
      have hflt : ((a :: tl).filter (· > k)).length + idx =
          ((tl.filter (· > k)).length + idx) + 1 := by
        rw [List.filter_cons, ite_eq_left (decide_eq_true hgt), List.length_cons]; omega
      refine ⟨by simp only [hflt, List.getElem_cons_succ]; exact hget, ?_⟩
      rw [hflt, List.take_succ_cons, List.count_cons_of_ne hne]; exact htake
    · have hfnil : (k :: tl).filter (· > k) = [] :=
        filter_gt_eq_nil_of_forall_le fun x hx ↦
          (List.mem_cons.mp hx).elim (fun h ↦ h.le) (hl.1 x)
      have hfnil_tl : tl.filter (· > k) = [] := filter_gt_eq_nil_of_forall_le (hl.1 · ·)
      cases idx with
      | zero =>
        simp only [hfnil, List.length_nil, add_zero, List.getElem_cons_zero, List.take_zero,
          List.count_nil, and_self]
      | succ idx' =>
        have hidx' : idx' < tl.count k := by rw [List.count_cons_self] at hidx; omega
        obtain ⟨hget, htake⟩ := antitone_getElem_and_take_count hl.2 hidx'
        simp only [hfnil_tl, List.length_nil, zero_add] at hget htake
        refine ⟨by simp only [hfnil, List.length_nil, zero_add, List.getElem_cons_succ]; exact hget,
          ?_⟩
        simp only [hfnil, List.length_nil, zero_add, List.take_succ_cons, List.count_cons_self]
        omega
    · have hzero : (a :: tl).count k = 0 :=
        List.count_eq_zero.mpr fun hmem ↦ by
          rcases List.mem_cons.mp hmem with rfl | hxtl
          · omega
          · have := hl.1 k hxtl; omega
      omega

private lemma antitone_take_count_lt_and_pos :
    ∀ {l : List ℕ} (_hl : l.Pairwise (· ≥ ·)) {j : ℕ} (hj : j < l.length),
      (l.take j).count l[j] < l.count l[j] ∧
        (l.filter (· > l[j])).length + (l.take j).count l[j] = j
  | [], _, _, hj => by simp at hj
  | a :: tl, hl, 0, _ => by
    rw [List.pairwise_cons] at hl
    have hfnil : (a :: tl).filter (· > a) = [] :=
      filter_gt_eq_nil_of_forall_le fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ h.le) (hl.1 x)
    simp [hfnil]
  | a :: tl, hl, j + 1, hj => by
    rw [List.pairwise_cons] at hl
    have hj' : j < tl.length := Nat.lt_of_succ_lt_succ hj
    obtain ⟨hlt, heq⟩ := antitone_take_count_lt_and_pos hl.2 hj'
    have hle : tl[j] ≤ a := hl.1 tl[j] (List.getElem_mem hj')
    simp only [List.getElem_cons_succ, List.take_succ_cons]
    rcases eq_or_lt_of_le hle with rfl | hgt
    · have hfnil : (tl[j] :: tl).filter (· > tl[j]) = tl.filter (· > tl[j]) := by simp
      simp only [List.count_cons_self, hfnil]; omega
    · have hne : a ≠ tl[j] := Nat.ne_of_gt hgt
      have hflt : ((a :: tl).filter (· > tl[j])).length = (tl.filter (· > tl[j])).length + 1 := by
        rw [List.filter_cons, ite_eq_left (decide_eq_true hgt), List.length_cons]
      rw [List.count_cons_of_ne hne, List.count_cons_of_ne hne, hflt]; omega

/-- Bijection between `RootedPartition n` and pairs `(p, i)` consisting of an unrooted partition
`p : n.Partition` and an index `i : Fin (p.parts.sort (· ≥ ·)).length` singling out one entry of
its weakly decreasing sequence of parts. -/
def equivSortedPartPos (n : ℕ) :
    RootedPartition n ≃ Σ p : n.Partition, Fin (p.parts.sort (· ≥ ·)).length where
  toFun μ :=
    ⟨μ.base, ⟨((μ.base.parts.sort (· ≥ ·)).filter (· > μ.root)).length + μ.rootIdx, by
      have hcnt : μ.rootIdx < (μ.base.parts.sort (· ≥ ·)).count μ.root := by
        rw [← Multiset.coe_count, Multiset.sort_eq]; exact μ.rootIdx_lt
      exact (Nat.add_lt_add_left hcnt _).trans_le
        (length_filter_gt_add_count_le (μ.base.parts.sort (· ≥ ·)) μ.root)⟩⟩
  invFun s :=
    let l := s.1.parts.sort (· ≥ ·)
    { base := s.1
      root := l[s.2.1]
      rootIdx := (l.take s.2.1).count l[s.2.1]
      rootIdx_lt := by
        exact ((antitone_take_count_lt_and_pos
          (Multiset.pairwise_sort s.1.parts (· ≥ ·)) s.2.2).1).trans_eq
          (by rw [← Multiset.coe_count, Multiset.sort_eq]) }
  left_inv μ := by
    have hcnt : μ.rootIdx < (μ.base.parts.sort (· ≥ ·)).count μ.root := by
      rw [← Multiset.coe_count, Multiset.sort_eq]; exact μ.rootIdx_lt
    obtain ⟨hget, htake⟩ := antitone_getElem_and_take_count
      (Multiset.pairwise_sort μ.base.parts (· ≥ ·)) hcnt
    exact RootedPartition.ext rfl hget (by dsimp only; rw [hget]; exact htake)
  right_inv := by
    rintro ⟨p, ⟨j, hj⟩⟩
    exact Sigma.ext rfl <| heq_of_eq <| Fin.ext <|
      (antitone_take_count_lt_and_pos (Multiset.pairwise_sort p.parts (· ≥ ·)) hj).2

@[simp] theorem equivSortedPartPos_apply_fst {n : ℕ} (μ : RootedPartition n) :
    (equivSortedPartPos n μ).1 = μ.base := rfl

/-- Explicit formula for the `0`-based sorted index produced by `equivSortedPartPos`. -/
theorem equivSortedPartPos_apply_snd_val {n : ℕ} (μ : RootedPartition n) :
    (equivSortedPartPos n μ).2.1 =
      ((μ.base.parts.sort (· ≥ ·)).filter (· > μ.root)).length + μ.rootIdx := rfl

/-- Indexing the sorted parts `μ.base.parts.sort (· ≥ ·)` at `(equivSortedPartPos n μ).2.1`
recovers `μ.root`. -/
@[simp] theorem getElem_sort_equivSortedPartPos {n : ℕ} (μ : RootedPartition n) :
    (μ.base.parts.sort (· ≥ ·))[(equivSortedPartPos n μ).2.1] = μ.root := by
  have hcnt : μ.rootIdx < (μ.base.parts.sort (· ≥ ·)).count μ.root := by
    rw [← Multiset.coe_count, Multiset.sort_eq]; exact μ.rootIdx_lt
  exact (antitone_getElem_and_take_count (Multiset.pairwise_sort μ.base.parts (· ≥ ·)) hcnt).1

@[simp] theorem equivSortedPartPos_symm_base {n : ℕ}
    (s : Σ p : n.Partition, Fin (p.parts.sort (· ≥ ·)).length) :
    ((equivSortedPartPos n).symm s).base = s.1 := rfl

@[simp] theorem equivSortedPartPos_symm_root {n : ℕ}
    (s : Σ p : n.Partition, Fin (p.parts.sort (· ≥ ·)).length) :
    ((equivSortedPartPos n).symm s).root = (s.1.parts.sort (· ≥ ·))[s.2.1] := rfl

@[simp] theorem equivSortedPartPos_symm_rootIdx {n : ℕ}
    (s : Σ p : n.Partition, Fin (p.parts.sort (· ≥ ·)).length) :
    ((equivSortedPartPos n).symm s).rootIdx =
      ((s.1.parts.sort (· ≥ ·)).take s.2.1).count (s.1.parts.sort (· ≥ ·))[s.2.1] := rfl

/-! #### Cast Transport -/

/-- Transport a rooted partition along an equality `m = n` of the integer being partitioned,
preserving `base.parts`, `root`, and `rootIdx`. -/
def cast {m n : ℕ} (h : m = n) (μ : RootedPartition m) : RootedPartition n where
  base := Equiv.cast (congrArg Nat.Partition h) μ.base
  root := μ.root
  rootIdx := μ.rootIdx
  rootIdx_lt := by rw [TauCeti.parts_equivCast h]; exact μ.rootIdx_lt

/-- `RootedPartition.cast` agrees with equality transport `h ▸ μ`. -/
theorem cast_def {m n : ℕ} (h : m = n) (μ : RootedPartition m) : μ.cast h = h ▸ μ := by
  subst h; rfl

@[simp] theorem cast_rfl {n : ℕ} (μ : RootedPartition n) : μ.cast rfl = μ := rfl

@[simp] theorem cast_cast {l m n : ℕ} (h₁ : l = m) (h₂ : m = n) (μ : RootedPartition l) :
    (μ.cast h₁).cast h₂ = μ.cast (h₁.trans h₂) := by subst h₁; subst h₂; rfl

@[simp] theorem cast_base_parts {m n : ℕ} (h : m = n) (μ : RootedPartition m) :
    (μ.cast h).base.parts = μ.base.parts := TauCeti.parts_equivCast h μ.base

@[simp] theorem cast_root {m n : ℕ} (h : m = n) (μ : RootedPartition m) :
    (μ.cast h).root = μ.root := rfl

@[simp] theorem cast_rootIdx {m n : ℕ} (h : m = n) (μ : RootedPartition m) :
    (μ.cast h).rootIdx = μ.rootIdx := rfl

/-- `RootedPartition.cast h` is injective for every `h : m = n`. -/
theorem cast_injective {m n : ℕ} (h : m = n) : Function.Injective (cast h) := by
  subst h; exact Function.injective_id

@[simp] theorem cast_inj {m n : ℕ} (h : m = n) {μ₁ μ₂ : RootedPartition m} :
    μ₁.cast h = μ₂.cast h ↔ μ₁ = μ₂ := (cast_injective h).eq_iff

/-- Adjoint equality characterization for `RootedPartition.cast`. -/
theorem cast_eq_iff {m n : ℕ} (h : m = n) {μ : RootedPartition m} {ν : RootedPartition n} :
    μ.cast h = ν ↔ μ = ν.cast h.symm := by subst h; rfl

/-! #### 1-Indexed Root Position `rootPos` and Right-Tail Count `tailCount` -/

/-- The `1`-indexed position of $\hat{k}$ among the copies of `μ.root` ordered from left to
right. -/
def rootPos {n : ℕ} (μ : RootedPartition n) : ℕ := μ.rootIdx + 1

/-- Definitional equality for `RootedPartition.rootPos`. -/
theorem rootPos_def {n : ℕ} (μ : RootedPartition n) : μ.rootPos = μ.rootIdx + 1 := rfl

@[simp] theorem cast_rootPos {m n : ℕ} (h : m = n) (μ : RootedPartition m) :
    (μ.cast h).rootPos = μ.rootPos := rfl

/-- `μ.rootPos` is strictly positive. -/
theorem rootPos_pos {n : ℕ} (μ : RootedPartition n) : 0 < μ.rootPos := Nat.succ_pos μ.rootIdx

/-- `μ.rootPos` is at least `1`. -/
theorem one_le_rootPos {n : ℕ} (μ : RootedPartition n) : 1 ≤ μ.rootPos := μ.rootPos_pos

/-- `μ.rootPos` is at most the multiplicity of `μ.root` in `μ.base`. -/
theorem rootPos_le_count {n : ℕ} (μ : RootedPartition n) :
    μ.rootPos ≤ μ.base.parts.count μ.root := μ.rootIdx_lt

@[simp] theorem rootPos_sub_one {n : ℕ} (μ : RootedPartition n) : μ.rootPos - 1 = μ.rootIdx :=
  Nat.add_sub_cancel μ.rootIdx 1

/-- Two rooted partitions with equal `base`, `root`, and `rootPos` are equal. -/
theorem ext_of_base_root_rootPos {n : ℕ} {μ₁ μ₂ : RootedPartition n}
    (hbase : μ₁.base = μ₂.base) (hroot : μ₁.root = μ₂.root)
    (hpos : μ₁.rootPos = μ₂.rootPos) : μ₁ = μ₂ :=
  RootedPartition.ext hbase hroot (Nat.succ.inj hpos)

/-- Two rooted partitions with equal `base.parts`, `root`, and `rootPos` are equal. -/
theorem ext_parts_rootPos {n : ℕ} {μ₁ μ₂ : RootedPartition n}
    (hparts : μ₁.base.parts = μ₂.base.parts) (hroot : μ₁.root = μ₂.root)
    (hpos : μ₁.rootPos = μ₂.rootPos) : μ₁ = μ₂ :=
  ext_of_base_root_rootPos (Nat.Partition.ext hparts) hroot hpos

/-- The number of copies of `μ.root` in `μ` occurring after and including $\hat{k}$. -/
def tailCount {n : ℕ} (μ : RootedPartition n) : ℕ :=
  μ.base.parts.count μ.root - μ.rootIdx

/-- Definitional equality for `RootedPartition.tailCount`. -/
theorem tailCount_def {n : ℕ} (μ : RootedPartition n) :
    μ.tailCount = μ.base.parts.count μ.root - μ.rootIdx := rfl

@[simp]
theorem cast_tailCount {m n : ℕ} (h : m = n) (μ : RootedPartition m) :
    (μ.cast h).tailCount = μ.tailCount := by
  simp [tailCount_def]

/-- `μ.tailCount` is strictly positive since it includes the rooted copy $\hat{k}$ itself. -/
theorem tailCount_pos {n : ℕ} (μ : RootedPartition n) : 0 < μ.tailCount :=
  Nat.sub_pos_of_lt μ.rootIdx_lt

/-- `μ.tailCount` is at least `1`. -/
theorem one_le_tailCount {n : ℕ} (μ : RootedPartition n) : 1 ≤ μ.tailCount := μ.tailCount_pos

/-- `μ.tailCount` does not exceed the total multiplicity of `μ.root` in `μ.base`. -/
theorem tailCount_le_count {n : ℕ} (μ : RootedPartition n) :
    μ.tailCount ≤ μ.base.parts.count μ.root := Nat.sub_le _ _

/-- The `rootIdx` copies strictly left of $\hat{k}$ and the `tailCount` copies weakly right of
$\hat{k}$ partition all occurrences of `μ.root` in `μ.base`. -/
theorem rootIdx_add_tailCount {n : ℕ} (μ : RootedPartition n) :
    μ.rootIdx + μ.tailCount = μ.base.parts.count μ.root :=
  Nat.add_sub_of_le μ.rootIdx_lt.le

/-- The sum `μ.tailCount * μ.root` of the copies of `μ.root` weakly right of $\hat{k}$ is at most
`n`. -/
theorem tailCount_mul_root_le {n : ℕ} (μ : RootedPartition n) : μ.tailCount * μ.root ≤ n := by
  have hrep : Multiset.replicate μ.tailCount μ.root ≤ μ.base.parts :=
    Multiset.le_count_iff_replicate_le.mp μ.tailCount_le_count
  have hsum := congrArg Multiset.sum (Multiset.sub_add_cancel hrep)
  rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, μ.base.parts_sum] at hsum
  omega

/-- Two rooted partitions with equal `base`, `root`, and `tailCount` are equal. -/
theorem ext_of_base_root_tailCount {n : ℕ} {μ₁ μ₂ : RootedPartition n}
    (hbase : μ₁.base = μ₂.base) (hroot : μ₁.root = μ₂.root)
    (htail : μ₁.tailCount = μ₂.tailCount) : μ₁ = μ₂ := by
  have hsum₁ := μ₁.rootIdx_add_tailCount
  have hsum₂ := μ₂.rootIdx_add_tailCount
  rw [hbase, hroot, htail] at hsum₁
  exact RootedPartition.ext hbase hroot (by omega)

/-- Two rooted partitions with equal `base.parts`, `root`, and `tailCount` are equal. -/
theorem ext_parts_tailCount {n : ℕ} {μ₁ μ₂ : RootedPartition n}
    (hparts : μ₁.base.parts = μ₂.base.parts) (hroot : μ₁.root = μ₂.root)
    (htail : μ₁.tailCount = μ₂.tailCount) : μ₁ = μ₂ :=
  ext_of_base_root_tailCount (Nat.Partition.ext hparts) hroot htail

/-! ### Section 3: Direct Sum Operations and Canonical Tail Factorization -/

/-- Direct sum $\mu \oplus \nu$ of an unrooted partition `μ : m.Partition` on the left and a rooted
partition `ν : RootedPartition n` on the right, placing all copies of `ν.root` from `μ` strictly to
the left of those in `ν`. -/
def prepend {m n : ℕ} (μ : m.Partition) (ν : RootedPartition n) : RootedPartition (m + n) where
  base := μ.add ν.base
  root := ν.root
  rootIdx := μ.parts.count ν.root + ν.rootIdx
  rootIdx_lt := by rw [Nat.Partition.count_add_parts]; exact Nat.add_lt_add_left ν.rootIdx_lt _

/-- Definitional constructor formula for `RootedPartition.prepend`. -/
theorem prepend_def {m n : ℕ} (μ : m.Partition) (ν : RootedPartition n) :
    prepend μ ν =
      { base := μ.add ν.base
        root := ν.root
        rootIdx := μ.parts.count ν.root + ν.rootIdx
        rootIdx_lt := by
          rw [Nat.Partition.count_add_parts]; exact Nat.add_lt_add_left ν.rootIdx_lt _ } := rfl

@[simp] theorem prepend_base {m n : ℕ} (μ : m.Partition) (ν : RootedPartition n) :
    (prepend μ ν).base = μ.add ν.base := rfl

@[simp] theorem prepend_root {m n : ℕ} (μ : m.Partition) (ν : RootedPartition n) :
    (prepend μ ν).root = ν.root := rfl

@[simp] theorem prepend_rootIdx {m n : ℕ} (μ : m.Partition) (ν : RootedPartition n) :
    (prepend μ ν).rootIdx = μ.parts.count ν.root + ν.rootIdx := rfl

@[simp] theorem prepend_tailCount {m n : ℕ} (μ : m.Partition) (ν : RootedPartition n) :
    (prepend μ ν).tailCount = ν.tailCount := by
  simp only [tailCount_def, prepend_base, prepend_root, prepend_rootIdx,
    Nat.Partition.count_add_parts]; omega

/-- Prepending `μ` shifts `rootPos` by `μ.parts.count ν.root`. -/
theorem prepend_rootPos {m n : ℕ} (μ : m.Partition) (ν : RootedPartition n) :
    (prepend μ ν).rootPos = μ.parts.count ν.root + ν.rootPos := by
  simp [rootPos_def, add_assoc]

/-- Part membership in `prepend μ ν` splits across `μ` and `ν`. -/
theorem mem_prepend_parts {m n : ℕ} {μ : m.Partition} {ν : RootedPartition n} {x : ℕ} :
    x ∈ (prepend μ ν).base.parts ↔ x ∈ μ.parts ∨ x ∈ ν.base.parts := by simp

/-- Direct sum $\mu \oplus \nu$ of a rooted partition `μ : RootedPartition m` on the left and an
unrooted partition `ν : n.Partition` on the right, placing all copies of `μ.root` from `ν` strictly
to the right of those in `μ`. -/
def append {m n : ℕ} (μ : RootedPartition m) (ν : n.Partition) : RootedPartition (m + n) where
  base := μ.base.add ν
  root := μ.root
  rootIdx := μ.rootIdx
  rootIdx_lt := by
    rw [Nat.Partition.count_add_parts]; exact μ.rootIdx_lt.trans_le (Nat.le_add_right _ _)

/-- Definitional constructor formula for `RootedPartition.append`. -/
theorem append_def {m n : ℕ} (μ : RootedPartition m) (ν : n.Partition) :
    append μ ν =
      { base := μ.base.add ν
        root := μ.root
        rootIdx := μ.rootIdx
        rootIdx_lt := by
          rw [Nat.Partition.count_add_parts]
          exact μ.rootIdx_lt.trans_le (Nat.le_add_right _ _) } := rfl

@[simp] theorem append_base {m n : ℕ} (μ : RootedPartition m) (ν : n.Partition) :
    (append μ ν).base = μ.base.add ν := rfl

@[simp] theorem append_root {m n : ℕ} (μ : RootedPartition m) (ν : n.Partition) :
    (append μ ν).root = μ.root := rfl

@[simp] theorem append_rootIdx {m n : ℕ} (μ : RootedPartition m) (ν : n.Partition) :
    (append μ ν).rootIdx = μ.rootIdx := rfl

@[simp] theorem append_rootPos {m n : ℕ} (μ : RootedPartition m) (ν : n.Partition) :
    (append μ ν).rootPos = μ.rootPos := rfl

/-- Appending an unrooted partition `ν` on the right increases `tailCount` by
`ν.parts.count μ.root`. -/
theorem append_tailCount {m n : ℕ} (μ : RootedPartition m) (ν : n.Partition) :
    (append μ ν).tailCount = μ.tailCount + ν.parts.count μ.root := by
  have hlt := μ.rootIdx_lt
  simp only [tailCount_def, append_base, append_root, append_rootIdx,
    Nat.Partition.count_add_parts]; omega

/-- Part membership in `append μ ν` splits across `μ` and `ν`. -/
theorem mem_append_parts {m n : ℕ} {μ : RootedPartition m} {ν : n.Partition} {x : ℕ} :
    x ∈ (append μ ν).base.parts ↔ x ∈ μ.base.parts ∨ x ∈ ν.parts := by simp

/-- Uniform rooted block $(\hat{k}, k, \dots, k)$ of `m` copies of `k` (`0 < m`, `0 < k`) with the
first copy singled out as the root. -/
def replicateFirst (m k : ℕ) (hm : 0 < m) (hk : 0 < k) : RootedPartition (m * k) where
  base := Nat.Partition.replicateParts m k
  root := k
  rootIdx := 0
  rootIdx_lt := by rw [Nat.Partition.count_replicateParts_self hk]; exact hm

/-- Definitional constructor formula for `RootedPartition.replicateFirst`. -/
theorem replicateFirst_def (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    replicateFirst m k hm hk =
      { base := Nat.Partition.replicateParts m k
        root := k
        rootIdx := 0
        rootIdx_lt := by rw [Nat.Partition.count_replicateParts_self hk]; exact hm } := rfl

@[simp] theorem replicateFirst_base (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    (replicateFirst m k hm hk).base = Nat.Partition.replicateParts m k := rfl

@[simp] theorem replicateFirst_root (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    (replicateFirst m k hm hk).root = k := rfl

@[simp] theorem replicateFirst_rootIdx (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    (replicateFirst m k hm hk).rootIdx = 0 := rfl

@[simp] theorem replicateFirst_rootPos (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    (replicateFirst m k hm hk).rootPos = 1 := rfl

@[simp] theorem replicateFirst_tailCount (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    (replicateFirst m k hm hk).tailCount = m := by
  simp [tailCount_def, Nat.Partition.count_replicateParts_self hk]

/-- Every part of `replicateFirst m k hm hk` is equal to `k`. -/
theorem mem_replicateFirst_parts {m k x : ℕ} (hm : 0 < m) (hk : 0 < k) :
    x ∈ (replicateFirst m k hm hk).base.parts ↔ x = k := by
  rw [replicateFirst_base, Nat.Partition.replicateParts_parts_of_pos hk, Multiset.mem_replicate]
  simp [hm.ne']

/-- Canonical unrooted complement $\mu \vdash n - m k$ obtained by removing the `m = μ.tailCount`
copies of `k = μ.root` after and including $\hat{k}$ from `μ : RootedPartition n`. -/
def tailComplement {n : ℕ} (μ : RootedPartition n) : (n - μ.tailCount * μ.root).Partition :=
  Nat.Partition.partitionWithCountGeEquiv μ.root_pos μ.tailCount_mul_root_le
    ⟨μ.base, μ.tailCount_le_count⟩

/-- Definitional equality for `RootedPartition.tailComplement`. -/
theorem tailComplement_def {n : ℕ} (μ : RootedPartition n) :
    μ.tailComplement =
      Nat.Partition.partitionWithCountGeEquiv μ.root_pos μ.tailCount_mul_root_le
        ⟨μ.base, μ.tailCount_le_count⟩ := rfl

@[simp] theorem tailComplement_parts {n : ℕ} (μ : RootedPartition n) :
    μ.tailComplement.parts = μ.base.parts - Multiset.replicate μ.tailCount μ.root := rfl

/-- Transporting `μ` along `h : m = n` preserves the parts of `tailComplement`. -/
theorem cast_tailComplement_parts {m n : ℕ} (h : m = n) (μ : RootedPartition m) :
    (μ.cast h).tailComplement.parts = μ.tailComplement.parts := by simp

/-- After removing the `μ.tailCount` right-tail copies of `μ.root`, exactly `μ.rootIdx` copies of
`μ.root` remain in `μ.tailComplement`. -/
theorem count_tailComplement_root {n : ℕ} (μ : RootedPartition n) :
    μ.tailComplement.parts.count μ.root = μ.rootIdx := by
  have hsum := μ.rootIdx_add_tailCount
  rw [tailComplement_parts, Multiset.count_sub, Multiset.count_replicate_self]; omega

/-- Removing the right-tail copies of `μ.root` leaves the multiplicity of every other part `x`
unchanged. -/
theorem count_tailComplement_of_ne {n : ℕ} (μ : RootedPartition n) {x : ℕ} (hx : x ≠ μ.root) :
    μ.tailComplement.parts.count x = μ.base.parts.count x := by
  rw [tailComplement_parts, Multiset.count_sub, Multiset.count_replicate, ite_eq_right hx.symm,
    Nat.sub_zero]

/-- Every part of `μ.tailComplement` occurs in `μ.base`. -/
theorem mem_of_mem_tailComplement {n : ℕ} {μ : RootedPartition n} {x : ℕ}
    (hx : x ∈ μ.tailComplement.parts) : x ∈ μ.base.parts :=
  Multiset.mem_of_le (Multiset.sub_le_self _ _) hx

/-- Lower part bounds on `μ.base` transfer to `μ.tailComplement`. -/
theorem forall_ge_mem_tailComplement {n r : ℕ} {μ : RootedPartition n}
    (h : ∀ x ∈ μ.base.parts, r ≤ x) : ∀ x ∈ μ.tailComplement.parts, r ≤ x :=
  fun x hx ↦ h x (mem_of_mem_tailComplement hx)

/-- Canonical right-tail factorization $\mu = \mu_{\mathrm{comp}} \oplus (\hat{k}, k^{m-1})$ for
every rooted partition `μ : RootedPartition n`. -/
theorem prepend_tailComplement_replicateFirst {n : ℕ} (μ : RootedPartition n) :
    (prepend μ.tailComplement
      (replicateFirst μ.tailCount μ.root μ.tailCount_pos μ.root_pos)).cast
        (Nat.sub_add_cancel μ.tailCount_mul_root_le) = μ := by
  refine ext_parts ?_ (by simp) ?_
  · rw [cast_base_parts, prepend_base, Nat.Partition.add_parts, tailComplement_parts,
      replicateFirst_base, Nat.Partition.replicateParts_parts_of_pos μ.root_pos]
    exact Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp μ.tailCount_le_count)
  · rw [cast_rootIdx, prepend_rootIdx, replicateFirst_root, replicateFirst_rootIdx,
      count_tailComplement_root, add_zero]

/-- Taking `tailComplement` of `prepend μ (replicateFirst m k hm hk)` recovers the parts of `μ`. -/
theorem tailComplement_prepend_replicateFirst_parts {mSum m k : ℕ} (μ : mSum.Partition)
    (hm : 0 < m) (hk : 0 < k) :
    (prepend μ (replicateFirst m k hm hk)).tailComplement.parts = μ.parts := by simp [hk]

/-- Construct a partition of `m + o` rooted at `1` by adjoining `o` ones to `μ : m.Partition` and
singling out the `1` at `1`-indexed position `p` (`1 ≤ p ≤ o`). -/
def ofOnesAtPos {m : ℕ} (μ : m.Partition) (o p : ℕ) (hp1 : 1 ≤ p) (hpo : p ≤ o) :
    RootedPartition (m + o) where
  base := μ.add (TauCeti.Nat.Partition.ones o)
  root := 1
  rootIdx := p - 1
  rootIdx_lt := by
    rw [Nat.Partition.count_add_parts, TauCeti.Nat.Partition.ones_parts,
      Multiset.count_replicate_self]; omega

/-- Definitional constructor formula for `RootedPartition.ofOnesAtPos`. -/
theorem ofOnesAtPos_def {m : ℕ} (μ : m.Partition) (o p : ℕ) (hp1 : 1 ≤ p) (hpo : p ≤ o) :
    ofOnesAtPos μ o p hp1 hpo =
      { base := μ.add (TauCeti.Nat.Partition.ones o)
        root := 1
        rootIdx := p - 1
        rootIdx_lt := by
          rw [Nat.Partition.count_add_parts, TauCeti.Nat.Partition.ones_parts,
            Multiset.count_replicate_self]; omega } := rfl

/-- Underlying partition of `ofOnesAtPos μ o p hp1 hpo`. -/
theorem ofOnesAtPos_base {m : ℕ} (μ : m.Partition) (o p : ℕ) (hp1 : 1 ≤ p) (hpo : p ≤ o) :
    (ofOnesAtPos μ o p hp1 hpo).base = μ.add (TauCeti.Nat.Partition.ones o) := rfl

@[simp] theorem ofOnesAtPos_base_parts {m : ℕ} (μ : m.Partition) (o p : ℕ)
    (hp1 : 1 ≤ p) (hpo : p ≤ o) :
    (ofOnesAtPos μ o p hp1 hpo).base.parts = μ.parts + Multiset.replicate o 1 := by
  rw [ofOnesAtPos_base, Nat.Partition.add_parts, TauCeti.Nat.Partition.ones_parts]

@[simp] theorem ofOnesAtPos_root {m : ℕ} (μ : m.Partition) (o p : ℕ) (hp1 : 1 ≤ p) (hpo : p ≤ o) :
    (ofOnesAtPos μ o p hp1 hpo).root = 1 := rfl

@[simp] theorem ofOnesAtPos_rootIdx {m : ℕ} (μ : m.Partition) (o p : ℕ)
    (hp1 : 1 ≤ p) (hpo : p ≤ o) : (ofOnesAtPos μ o p hp1 hpo).rootIdx = p - 1 := rfl

@[simp] theorem ofOnesAtPos_rootPos {m : ℕ} (μ : m.Partition) (o p : ℕ)
    (hp1 : 1 ≤ p) (hpo : p ≤ o) : (ofOnesAtPos μ o p hp1 hpo).rootPos = p := by
  rw [rootPos_def, ofOnesAtPos_rootIdx]; omega

/-- When all parts of `μ` are at least `2`, `ofOnesAtPos μ o p hp1 hpo` has exactly `o` ones. -/
theorem count_one_ofOnesAtPos {m : ℕ} {μ : m.Partition} (hμ : ∀ x ∈ μ.parts, 2 ≤ x)
    (o p : ℕ) (hp1 : 1 ≤ p) (hpo : p ≤ o) :
    (ofOnesAtPos μ o p hp1 hpo).base.parts.count 1 = o := by
  have hzero : μ.parts.count 1 = 0 :=
    Multiset.count_eq_zero.mpr fun hmem ↦ by have := hμ 1 hmem; omega
  rw [ofOnesAtPos_base_parts, Multiset.count_add, hzero, zero_add, Multiset.count_replicate_self]

/-- When all parts of `μ` are at least `2`, taking `upperPartition 2` of
`(ofOnesAtPos μ o p hp1 hpo).base` recovers `μ.parts`. -/
theorem upperPartition_two_ofOnesAtPos_parts {m : ℕ} {μ : m.Partition}
    (hμ : ∀ x ∈ μ.parts, 2 ≤ x) (o p : ℕ) (hp1 : 1 ≤ p) (hpo : p ≤ o) :
    ((ofOnesAtPos μ o p hp1 hpo).base.upperPartition 2).parts = μ.parts := by
  have hfilt_mu : μ.parts.filter (2 ≤ ·) = μ.parts := Multiset.filter_eq_self.mpr hμ
  have hfilt_ones : (Multiset.replicate o 1).filter (2 ≤ ·) = 0 :=
    Multiset.filter_eq_nil.mpr fun x hx ↦ by rw [Multiset.mem_replicate] at hx; omega
  rw [Nat.Partition.upperPartition_parts, ofOnesAtPos_base_parts, Multiset.filter_add,
    hfilt_mu, hfilt_ones, add_zero]

private lemma filter_lt_two_parts_eq_replicate_one {n : ℕ} (p : n.Partition) :
    p.parts.filter (· < 2) = Multiset.replicate (p.parts.count 1) 1 := by
  ext a
  rw [Multiset.count_filter, Multiset.count_replicate]
  by_cases ha : a = 1
  · subst ha; simp
  · rw [ite_eq_right (Ne.symm ha)]
    split_ifs with hlt
    · have ha0 : a = 0 := by omega
      subst ha0; exact p.count_parts_zero
    · rfl

/-- For any partition `p : n.Partition`, the sum of its parts at least `2` plus the multiplicity of
`1` equals `n`. -/
theorem sum_filter_two_le_add_count_one {n : ℕ} (p : n.Partition) :
    (p.parts.filter (2 ≤ ·)).sum + p.parts.count 1 = n := by
  have hsum := p.upper_add_lower_sum 2
  rwa [filter_lt_two_parts_eq_replicate_one, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum

/-- Any rooted partition `μ : RootedPartition n` rooted at `1` is canonically reconstructed by
applying `ofOnesAtPos` to `μ.base.upperPartition 2`, `μ.base.parts.count 1`, and `μ.rootPos`. -/
theorem ofOnesAtPos_upperPartition_two {n : ℕ} (μ : RootedPartition n) (hroot : μ.root = 1) :
    (ofOnesAtPos (μ.base.upperPartition 2) (μ.base.parts.count 1) μ.rootPos
      μ.one_le_rootPos (hroot ▸ μ.rootPos_le_count)).cast
        (sum_filter_two_le_add_count_one μ.base) = μ := by
  refine ext_parts ?_ (by simp [hroot]) (by simp)
  rw [cast_base_parts, ofOnesAtPos_base_parts, ← filter_lt_two_parts_eq_replicate_one,
    ← Nat.Partition.lowerPartition_parts, μ.base.upper_parts_add_lower_parts 2]

/-! ### Section 4: Finite Sets $\mathcal{S}_k(n)$, $\mathcal{S}_k^{\ge r}(n)$, Cardinalities, and
Worked Examples -/

/-- The finite set $\mathcal{S}_k(n)$ of rooted partitions of `n` whose root part is `k`. -/
def rootedAt (k n : ℕ) : Finset (RootedPartition n) := Finset.univ.filter fun μ ↦ μ.root = k

/-- Definitional equality for `RootedPartition.rootedAt`. -/
theorem rootedAt_def (k n : ℕ) : rootedAt k n = Finset.univ.filter fun μ ↦ μ.root = k := rfl

@[simp, grind =]
theorem mem_rootedAt {k n : ℕ} {μ : RootedPartition n} : μ ∈ rootedAt k n ↔ μ.root = k := by
  simp [rootedAt_def]

/-- The finite set $\mathcal{S}_k^{\ge r}(n)$ of rooted partitions of `n` rooted at `k` whose parts
are all at least `r`. -/
def restrictedRootedAt (r k n : ℕ) : Finset (RootedPartition n) :=
  Finset.univ.filter fun μ ↦ μ.root = k ∧ ∀ x ∈ μ.base.parts, r ≤ x

/-- Definitional equality for `RootedPartition.restrictedRootedAt`. -/
theorem restrictedRootedAt_def (r k n : ℕ) :
    restrictedRootedAt r k n =
      Finset.univ.filter fun μ ↦ μ.root = k ∧ ∀ x ∈ μ.base.parts, r ≤ x := rfl

@[simp, grind =]
theorem mem_restrictedRootedAt {r k n : ℕ} {μ : RootedPartition n} :
    μ ∈ restrictedRootedAt r k n ↔ μ.root = k ∧ ∀ x ∈ μ.base.parts, r ≤ x := by
  simp [restrictedRootedAt_def]

@[simp]
theorem restrictedRootedAt_one (k n : ℕ) : restrictedRootedAt 1 k n = rootedAt k n := by
  ext μ
  simp only [mem_restrictedRootedAt, mem_rootedAt, and_iff_left_iff_imp]
  exact fun _ _ hx ↦ μ.base.parts_pos hx

/-- Characterization of `restrictedRootedAt r k n` via `Nat.Partition.smallestPart`: a rooted
partition `μ` lies in `restrictedRootedAt r k n` if and only if `μ.root = k` and
`r ≤ μ.base.smallestPart`. -/
theorem mem_restrictedRootedAt_iff_smallestPart {r k n : ℕ} {μ : RootedPartition n} :
    μ ∈ restrictedRootedAt r k n ↔ μ.root = k ∧ r ≤ μ.base.smallestPart := by
  rw [mem_restrictedRootedAt]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ h _ (μ.base.smallestPart_mem_parts μ.pos_of_rootedPartition),
      fun h _ hx ↦ h.trans (μ.base.smallestPart_le_of_mem hx)⟩

@[simp] theorem rootedAt_zero_left (n : ℕ) : rootedAt 0 n = ∅ := by ext μ; simp [μ.root_pos.ne']

@[simp] theorem restrictedRootedAt_zero_left (r n : ℕ) : restrictedRootedAt r 0 n = ∅ := by
  ext μ; simp [μ.root_pos.ne']

@[simp] theorem rootedAt_of_gt {k n : ℕ} (h : n < k) : rootedAt k n = ∅ := by
  ext μ; simp only [mem_rootedAt, Finset.notMem_empty, iff_false]
  exact fun hk ↦ (not_le_of_gt h) (hk ▸ μ.root_le)

@[simp] theorem restrictedRootedAt_of_gt {r k n : ℕ} (h : n < k) :
    restrictedRootedAt r k n = ∅ := by
  ext μ; simp only [mem_restrictedRootedAt, Finset.notMem_empty, iff_false, not_and]
  exact fun hk _ ↦ absurd (hk ▸ μ.root_le) (not_le_of_gt h)

@[simp] theorem restrictedRootedAt_of_lt {r k : ℕ} (hk : k < r) (n : ℕ) :
    restrictedRootedAt r k n = ∅ := by
  ext μ; simp only [mem_restrictedRootedAt, Finset.notMem_empty, iff_false, not_and]
  rintro rfl hge; exact (not_le_of_gt hk) (hge μ.root μ.root_mem_parts)

/-- Distinct root values yield disjoint `rootedAt` sets. -/
theorem disjoint_rootedAt {k₁ k₂ n : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (rootedAt k₁ n) (rootedAt k₂ n) := by
  rw [Finset.disjoint_left]
  intro μ h₁ h₂
  rw [mem_rootedAt] at h₁ h₂
  exact hne (h₁.symm.trans h₂)

/-- Distinct root values yield disjoint `restrictedRootedAt` sets. -/
theorem disjoint_restrictedRootedAt {r k₁ k₂ n : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (restrictedRootedAt r k₁ n) (restrictedRootedAt r k₂ n) := by
  rw [Finset.disjoint_left]
  intro μ h₁ h₂
  rw [mem_restrictedRootedAt] at h₁ h₂
  exact hne (h₁.1.symm.trans h₂.1)

private def fibersAt {n : ℕ} (p : n.Partition) (k : ℕ) : Finset (RootedPartition n) :=
  (Finset.range (p.parts.count k)).attach.image fun i ↦
    { base := p, root := k, rootIdx := i.1, rootIdx_lt := Finset.mem_range.mp i.2 }

private lemma mem_fibersAt {n : ℕ} {p : n.Partition} {k : ℕ} {μ : RootedPartition n} :
    μ ∈ fibersAt p k ↔ μ.base = p ∧ μ.root = k := by
  simp only [fibersAt, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  refine ⟨fun ⟨_, _, h⟩ ↦ ⟨h ▸ rfl, h ▸ rfl⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact ⟨μ.rootIdx, Finset.mem_range.mpr μ.rootIdx_lt, by apply RootedPartition.ext <;> rfl⟩

private lemma card_fibersAt {n : ℕ} (p : n.Partition) (k : ℕ) :
    #(fibersAt p k) = p.parts.count k := by
  rw [fibersAt, Finset.card_image_of_injective _ fun _ _ h ↦ Subtype.ext (congrArg rootIdx h)]
  simp

/-- An unrooted partition `p : n.Partition` has exactly `p.parts.count k` ways to be rooted at
`k`. -/
@[simp]
theorem card_filter_rootedAt_base_eq {n : ℕ} (p : n.Partition) (k : ℕ) :
    #{μ ∈ rootedAt k n | μ.base = p} = p.parts.count k := by
  have hset : {μ ∈ rootedAt k n | μ.base = p} = fibersAt p k := by
    ext μ; simp [mem_fibersAt, and_comm]
  rw [hset, card_fibersAt]

/-- For all `r`, `k`, and `n`, the cardinality of $\mathcal{S}_k^{\ge r}(n)$ equals
`Nat.Partition.restrictedPartCountSum r k n` ($S_k^{\ge r}(n)$). -/
@[simp]
theorem card_restrictedRootedAt (r k n : ℕ) :
    #(restrictedRootedAt r k n) = Nat.Partition.restrictedPartCountSum r k n := by
  have hbi : restrictedRootedAt r k n =
      (Nat.Partition.restricted n (r ≤ ·)).biUnion (fun p ↦ fibersAt p k) := by
    ext μ
    simp only [mem_restrictedRootedAt, Finset.mem_biUnion, Nat.Partition.restricted,
      Finset.mem_filter, Finset.mem_univ, true_and, mem_fibersAt]
    exact ⟨fun ⟨hk, hge⟩ ↦ ⟨μ.base, hge, rfl, hk⟩, fun ⟨_, hge, rfl, hk⟩ ↦ ⟨hk, hge⟩⟩
  rw [hbi, Finset.card_biUnion, Nat.Partition.restrictedPartCountSum_def]
  · exact Finset.sum_congr rfl fun p _ ↦ card_fibersAt p k
  · intro p₁ _ p₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro μ h₁ h₂
    rw [mem_fibersAt] at h₁ h₂
    exact hne (h₁.1.symm.trans h₂.1)

/-- For all `k` and `n`, the cardinality of $\mathcal{S}_k(n)$ equals
`Nat.Partition.partCountSum k n` ($S_k(n)$). -/
@[simp]
theorem card_rootedAt (k n : ℕ) : #(rootedAt k n) = Nat.Partition.partCountSum k n := by
  rw [← restrictedRootedAt_one, card_restrictedRootedAt, Nat.Partition.restrictedPartCountSum_one]

/-! #### Worked Examples from Section 1 -/

private lemma coe_sort_ge_of_pairwise :
    ∀ {l : List ℕ}, l.Pairwise (· ≥ ·) → (l : Multiset ℕ).sort (· ≥ ·) = l
  | [], _ => Multiset.sort_zero (· ≥ ·)
  | a :: l, h => by
    rw [List.pairwise_cons] at h
    rw [← Multiset.cons_coe, Multiset.sort_cons a l (· ≥ ·) (by simpa using h.1),
      coe_sort_ge_of_pairwise h.2]

/-- The unrooted partition `(5, 2, 2, 2, 1, 1) ⊢ 13` with three copies of the part `2`. -/
def examplePartition13 : (13 : ℕ).Partition :=
  { parts := ↑[5, 2, 2, 2, 1, 1], parts_pos := by decide, parts_sum := by decide }

@[simp] theorem examplePartition13_parts :
    examplePartition13.parts = ([5, 2, 2, 2, 1, 1] : List ℕ) := rfl

/-- Sorted parts of `examplePartition13` are `[5, 2, 2, 2, 1, 1]`. -/
theorem sort_parts_examplePartition13 :
    examplePartition13.parts.sort (· ≥ ·) = [5, 2, 2, 2, 1, 1] :=
  coe_sort_ge_of_pairwise (l := [5, 2, 2, 2, 1, 1]) (by decide)

/-- There are exactly `3` ways to root `(5, 2, 2, 2, 1, 1) ⊢ 13` at `2`, corresponding to sorted
positions `1`, `2`, and `3` (`(5, 2̂, 2, 2, 1, 1)`, `(5, 2, 2̂, 2, 1, 1)`, and
`(5, 2, 2, 2̂, 1, 1)`). -/
theorem card_rootedAt_two_examplePartition13 :
    #{μ ∈ rootedAt 2 13 | μ.base = examplePartition13} = 3 ∧
      ∀ i : Fin 3,
        (equivSortedPartPos 13
          { base := examplePartition13, root := 2, rootIdx := i.1
            rootIdx_lt := by
              rw [examplePartition13_parts, Multiset.coe_count]
              have hcnt : ([5, 2, 2, 2, 1, 1] : List ℕ).count 2 = 3 := rfl
              have hi := i.2; omega }).2.1 = i.1 + 1 := by
  refine ⟨by rw [card_filter_rootedAt_base_eq, examplePartition13_parts]; decide, fun i ↦ ?_⟩
  rw [equivSortedPartPos_apply_snd_val, sort_parts_examplePartition13]
  have hlen : (([5, 2, 2, 2, 1, 1] : List ℕ).filter (· > 2)).length = 1 := rfl
  dsimp only; omega

/-- The unrooted partition `(5, 2, 2, 1) ⊢ 10` used to witness non-commutativity of the direct
sum of a rooted and an unrooted partition. -/
def exampleUnrooted10 : (10 : ℕ).Partition :=
  { parts := ↑[5, 2, 2, 1], parts_pos := by decide, parts_sum := by decide }

@[simp] theorem exampleUnrooted10_parts : exampleUnrooted10.parts = ([5, 2, 2, 1] : List ℕ) := rfl

/-- The rooted partition `(4, 4, 2, 2̂, 2, 1, 1) ⊢ 16` (`root = 2`, `rootIdx = 1`) used to witness
non-commutativity of the direct sum of a rooted and an unrooted partition. -/
def exampleRooted16 : RootedPartition 16 where
  base := { parts := ↑[4, 4, 2, 2, 2, 1, 1], parts_pos := by decide, parts_sum := by decide }
  root := 2
  rootIdx := 1
  rootIdx_lt := by decide

@[simp] theorem exampleRooted16_base_parts :
    exampleRooted16.base.parts = ([4, 4, 2, 2, 2, 1, 1] : List ℕ) := rfl

@[simp] theorem exampleRooted16_root : exampleRooted16.root = 2 := rfl

@[simp] theorem exampleRooted16_rootIdx : exampleRooted16.rootIdx = 1 := rfl

/-- Non-commutativity of the direct sum $\oplus$ on `(5, 2, 2, 1) ⊢ 10` and
`(4, 4, 2, 2̂, 2, 1, 1) ⊢ 16`: both orders have underlying sorted parts
`[5, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1]` in `RootedPartition 26`, but `prepend` places `2̂` at
`rootIdx = 3` (`(5, 4, 4, 2, 2, 2, 2̂, 2, 1, 1, 1)`) whereas `append` places `2̂` at `rootIdx = 1`
(`(5, 4, 4, 2, 2̂, 2, 2, 2, 1, 1, 1)`), so the two direct sums are distinct in
`RootedPartition 26`. -/
theorem directSum_not_comm_example26 :
    let lhs : RootedPartition 26 := prepend exampleUnrooted10 exampleRooted16
    let rhs : RootedPartition 26 := (append exampleRooted16 exampleUnrooted10).cast (by decide)
    lhs.base.parts.sort (· ≥ ·) = [5, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1] ∧
      rhs.base.parts.sort (· ≥ ·) = [5, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1] ∧
      lhs.rootIdx = 3 ∧ rhs.rootIdx = 1 ∧ lhs ≠ rhs := by
  dsimp only
  have hlhs_sort : (prepend exampleUnrooted10 exampleRooted16).base.parts.sort (· ≥ ·) =
      [5, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1] := by
    have hperm : (prepend exampleUnrooted10 exampleRooted16).base.parts =
        ([5, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1] : List ℕ) := by
      rw [prepend_base, Nat.Partition.add_parts, exampleUnrooted10_parts,
        exampleRooted16_base_parts]; decide
    rw [hperm]; exact coe_sort_ge_of_pairwise (by decide)
  have hrhs_sort :
      ((append exampleRooted16 exampleUnrooted10).cast (by decide : 16 + 10 = 26)).base.parts.sort
        (· ≥ ·) = [5, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1] := by
    have hperm : ((append exampleRooted16 exampleUnrooted10).cast
        (by decide : 16 + 10 = 26)).base.parts =
        ([5, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1] : List ℕ) := by
      rw [cast_base_parts, append_base, Nat.Partition.add_parts, exampleRooted16_base_parts,
        exampleUnrooted10_parts]; decide
    rw [hperm]; exact coe_sort_ge_of_pairwise (by decide)
  refine ⟨hlhs_sort, hrhs_sort, by simp, rfl, fun heq ↦ ?_⟩
  have hidx := congrArg rootIdx heq
  simp only [prepend_rootIdx, exampleRooted16_root, exampleUnrooted10_parts,
    exampleRooted16_rootIdx, cast_rootIdx, append_rootIdx] at hidx
  exact absurd hidx (by decide)

end RootedPartition

end Papers.arxiv_2310_19098
