module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Guillaume Van Dessel, François Glineur,
"Optimal inexactness schedules for Tunable Oracle based Methods", arXiv:2309.07787 (v1),
https://arxiv.org/abs/2309.07787v1. Original paper copyright (c) 2023 Guillaume Van Dessel,
François Glineur, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Dominance, Descending Rank, Cutoff Sets, and Separable Resource Allocation

This module formalizes the foundational dominance relations, descending-rank permutations,
cutoff index partitions, and separable nonlinear resource allocation definitions for tunable
oracle methods under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2309_07787.CoordLt`, `Papers.arxiv_2309_07787.FunDomGe`,
  `Papers.arxiv_2309_07787.FunDomGt`: coordinatewise strict vector dominance and pointwise
  weak/strict dominance on scalar sets.
* `Papers.arxiv_2309_07787.IsDescendingRank`, `Papers.arxiv_2309_07787.descendingRank`:
  descending-rank permutations sorting a finite real tuple in nonincreasing order, rank-counting
  identities, and uniqueness for injective tuples.
* `Papers.arxiv_2309_07787.upperCutoffSet`, `Papers.arxiv_2309_07787.transientSet`,
  `Papers.arxiv_2309_07787.lowerCutoffSet`: upper-cutoff ($\oplus$), transient ($\mathcal{T}$),
  and lower-cutoff ($\ominus$) index sets with disjointness, partition, and cardinality APIs.
* `Papers.arxiv_2309_07787.allocFeasibleSet`, `Papers.arxiv_2309_07787.IsOptimalAlloc`,
  `Papers.arxiv_2309_07787.marginalRatio`: feasible set, optimality predicate, and marginal
  derivative ratio for separable nonlinear resource allocation.

## Source correspondence

* Section 1.4 (`TOM.tex`, lines 156–173): vector and function dominance relations, descending
  rank, and $(j+1)$-th largest element remark (`arXiv:2309.07787v1`).
* Section 3.2.1 (`TOM.tex`, lines 353–415): separable nonlinear resource allocation and cutoff
  partition sets.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_07787

/-! ### 1. Vector and Function Dominance Relations -/

section Dominance

/-- Coordinatewise strict inequality $v \prec u$ (written $u \succ v$ in the source) on finite
real vectors: every entry satisfies $v_k < u_k$. -/
def CoordLt {n : ℕ} (v u : Fin n → ℝ) : Prop :=
  ∀ k, v k < u k

theorem coordLt_def {n : ℕ} (v u : Fin n → ℝ) :
    CoordLt v u = ∀ k, v k < u k := by
  rfl

@[simp, grind =]
theorem coordLt_iff {n : ℕ} {v u : Fin n → ℝ} :
    CoordLt v u ↔ ∀ k, v k < u k := by
  rfl

/-- Coordinatewise strict inequality implies coordinatewise non-strict inequality. -/
theorem CoordLt.le {n : ℕ} {v u : Fin n → ℝ} (h : CoordLt v u) : v ≤ u :=
  fun k ↦ (h k).le

/-- Coordinatewise strict positivity `CoordLt 0 v` yields entrywise positivity `0 < v k`. -/
theorem CoordLt.pos {n : ℕ} {v : Fin n → ℝ} (h : CoordLt 0 v) (k : Fin n) : 0 < v k :=
  h k

/-- Pointwise weak functional dominance $\mathcal{L} \succeq \mathcal{J}$ on a subset
$\Xi \subseteq \mathbb{R}$. -/
def FunDomGe (L J : ℝ → ℝ) (Ξ : Set ℝ) : Prop :=
  ∀ σ ∈ Ξ, J σ ≤ L σ

theorem funDomGe_def (L J : ℝ → ℝ) (Ξ : Set ℝ) :
    FunDomGe L J Ξ = ∀ σ ∈ Ξ, J σ ≤ L σ := by
  rfl

@[simp, grind =]
theorem funDomGe_iff {L J : ℝ → ℝ} {Ξ : Set ℝ} :
    FunDomGe L J Ξ ↔ ∀ σ ∈ Ξ, J σ ≤ L σ := by
  rfl

/-- Pointwise strict functional dominance $\mathcal{L} \succ \mathcal{J}$ on a subset
$\Xi \subseteq \mathbb{R}$. -/
def FunDomGt (L J : ℝ → ℝ) (Ξ : Set ℝ) : Prop :=
  ∀ σ ∈ Ξ, J σ < L σ

theorem funDomGt_def (L J : ℝ → ℝ) (Ξ : Set ℝ) :
    FunDomGt L J Ξ = ∀ σ ∈ Ξ, J σ < L σ := by
  rfl

@[simp, grind =]
theorem funDomGt_iff {L J : ℝ → ℝ} {Ξ : Set ℝ} :
    FunDomGt L J Ξ ↔ ∀ σ ∈ Ξ, J σ < L σ := by
  rfl

/-- Pointwise strict functional dominance implies pointwise weak functional dominance. -/
theorem FunDomGt.funDomGe {L J : ℝ → ℝ} {Ξ : Set ℝ} (h : FunDomGt L J Ξ) :
    FunDomGe L J Ξ :=
  fun σ hσ ↦ (h σ hσ).le

end Dominance

/-! ### 2. Descending Rank and Cutoff Partition Sets -/

section DescendingRank

/-- A permutation $\rho$ of $\mathrm{Fin}\, n$ is a descending-rank bijection for
$\nu \in \mathbb{R}^n$ if $j \mapsto \nu_{\rho^{-1}(j)}$ is antitone (nonincreasing). -/
def IsDescendingRank {n : ℕ} (ν : Fin n → ℝ) (ρ : Equiv.Perm (Fin n)) : Prop :=
  Antitone (fun j : Fin n ↦ ν (ρ.symm j))

theorem isDescendingRank_def {n : ℕ} (ν : Fin n → ℝ) (ρ : Equiv.Perm (Fin n)) :
    IsDescendingRank ν ρ = Antitone (fun j : Fin n ↦ ν (ρ.symm j)) := by
  rfl

@[simp, grind =]
theorem isDescendingRank_iff {n : ℕ} {ν : Fin n → ℝ} {ρ : Equiv.Perm (Fin n)} :
    IsDescendingRank ν ρ ↔ Antitone (fun j : Fin n ↦ ν (ρ.symm j)) := by
  rfl

/-- Canonical descending-rank permutation of $\nu \in \mathbb{R}^n$, defined as the inverse of
the stable descending sort `Tuple.sortDesc ν`. -/
noncomputable def descendingRank {n : ℕ} (ν : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  (Tuple.sortDesc ν).symm

theorem descendingRank_def {n : ℕ} (ν : Fin n → ℝ) :
    descendingRank ν = (Tuple.sortDesc ν).symm := by
  rfl

@[simp]
theorem descendingRank_symm {n : ℕ} (ν : Fin n → ℝ) :
    (descendingRank ν).symm = Tuple.sortDesc ν := by
  rfl

/-- The canonical `descendingRank ν` is a valid descending-rank permutation for `ν`. -/
theorem isDescendingRank_descendingRank {n : ℕ} (ν : Fin n → ℝ) :
    IsDescendingRank ν (descendingRank ν) := by
  intro i j hij
  exact Tuple.antitone_sortDesc ν hij

/-- Smaller or equal descending rank implies a larger or equal tuple entry. -/
theorem IsDescendingRank.ge_of_le {n : ℕ} {ν : Fin n → ℝ} {ρ : Equiv.Perm (Fin n)}
    (hρ : IsDescendingRank ν ρ) {k₁ k₂ : Fin n} (h : ρ k₁ ≤ ρ k₂) :
    ν k₂ ≤ ν k₁ := by
  simpa using hρ h

/-- Strictly smaller descending rank implies a larger or equal tuple entry. -/
theorem IsDescendingRank.ge_of_lt {n : ℕ} {ν : Fin n → ℝ} {ρ : Equiv.Perm (Fin n)}
    (hρ : IsDescendingRank ν ρ) {k₁ k₂ : Fin n} (h : ρ k₁ < ρ k₂) :
    ν k₂ ≤ ν k₁ :=
  hρ.ge_of_le h.le

/-- A strictly larger tuple entry forces a strictly smaller descending rank. -/
theorem IsDescendingRank.lt_of_gt {n : ℕ} {ν : Fin n → ℝ} {ρ : Equiv.Perm (Fin n)}
    (hρ : IsDescendingRank ν ρ) {k₁ k₂ : Fin n} (h : ν k₂ < ν k₁) :
    ρ k₁ < ρ k₂ := by
  by_contra! hle
  exact (hρ.ge_of_le hle).not_gt h

/-- When all entries of $\nu$ are distinct, descending rank strictly reverses strict entry
order. -/
theorem IsDescendingRank.lt_iff_gt_of_injective {n : ℕ} {ν : Fin n → ℝ} {ρ : Equiv.Perm (Fin n)}
    (hρ : IsDescendingRank ν ρ) (hinj : Function.Injective ν) {k₁ k₂ : Fin n} :
    ρ k₁ < ρ k₂ ↔ ν k₂ < ν k₁ := by
  refine ⟨fun h ↦ lt_of_le_of_ne (hρ.ge_of_lt h) fun heq ↦ ?_, hρ.lt_of_gt⟩
  exact h.ne (congrArg ρ (hinj heq.symm))

/-- When all entries of $\nu$ are distinct, the descending-rank permutation is unique and equals
`descendingRank ν`. -/
theorem IsDescendingRank.eq_descendingRank_of_injective {n : ℕ} {ν : Fin n → ℝ}
    {ρ : Equiv.Perm (Fin n)} (hρ : IsDescendingRank ν ρ) (hinj : Function.Injective ν) :
    ρ = descendingRank ν := by
  have hcomp : ν ∘ ρ.symm = ν ∘ Tuple.sortDesc ν :=
    Tuple.unique_antitone hρ (Tuple.antitone_sortDesc ν)
  have hsymm : ρ.symm = Tuple.sortDesc ν := Equiv.coe_inj.mp (hinj.comp_left hcomp)
  rw [descendingRank_def, ← hsymm, Equiv.symm_symm]

/-- For any permutation $\rho$ of $\mathrm{Fin}\, n$, the number of indices whose $\rho$-value is
strictly less than $\rho(k)$ equals $\rho(k)$. -/
theorem card_filter_lt_perm_eq {n : ℕ} (ρ : Equiv.Perm (Fin n)) (k : Fin n) :
    (Finset.univ.filter (fun i : Fin n ↦ ρ i < ρ k)).card = (ρ k : ℕ) := by
  rw [← Finset.card_map ρ.toEmbedding]
  have hset : (Finset.univ.filter (fun i : Fin n ↦ ρ i < ρ k)).map ρ.toEmbedding =
      Finset.Iio (ρ k) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply, Finset.mem_Iio]
    refine ⟨?_, fun hj ↦ ⟨ρ.symm j, by simpa using hj, by simp⟩⟩
    rintro ⟨i, hi, rfl⟩
    exact hi
  rw [hset, Fin.card_Iio]

/-- For any permutation $\rho$ of $\mathrm{Fin}\, n$, the number of indices whose $\rho$-value is
at most $\rho(k)$ equals $\rho(k) + 1$, formalizing that $\nu_k$ is the $(j+1)$-th largest entry
at rank $j = \rho(k)$. -/
theorem card_filter_le_perm_eq {n : ℕ} (ρ : Equiv.Perm (Fin n)) (k : Fin n) :
    (Finset.univ.filter (fun i : Fin n ↦ ρ i ≤ ρ k)).card = (ρ k : ℕ) + 1 := by
  rw [← Finset.card_map ρ.toEmbedding]
  have hset : (Finset.univ.filter (fun i : Fin n ↦ ρ i ≤ ρ k)).map ρ.toEmbedding =
      Finset.Iic (ρ k) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply, Finset.mem_Iic]
    refine ⟨?_, fun hj ↦ ⟨ρ.symm j, by simpa using hj, by simp⟩⟩
    rintro ⟨i, hi, rfl⟩
    exact hi
  rw [hset, Fin.card_Iic]

/-- Every index $i$ with rank at most $\rho(k)$ has entry $\nu_i \ge \nu_k$. -/
theorem IsDescendingRank.forall_ge_of_le_rank {n : ℕ} {ν : Fin n → ℝ} {ρ : Equiv.Perm (Fin n)}
    (hρ : IsDescendingRank ν ρ) (k : Fin n) :
    ∀ i : Fin n, ρ i ≤ ρ k → ν k ≤ ν i :=
  fun _ hi ↦ hρ.ge_of_le hi

/-- Every index $i$ with rank strictly greater than $\rho(k)$ has entry $\nu_i \le \nu_k$. -/
theorem IsDescendingRank.forall_le_of_gt_rank {n : ℕ} {ν : Fin n → ℝ} {ρ : Equiv.Perm (Fin n)}
    (hρ : IsDescendingRank ν ρ) (k : Fin n) :
    ∀ i : Fin n, ρ k < ρ i → ν i ≤ ν k :=
  fun _ hi ↦ hρ.ge_of_lt hi

end DescendingRank

section CutoffPartition

/-- Upper cutoff index set $\oplus = \{k \mid \rho(k) < N_\oplus\}$ collecting the $N_\oplus$
top-ranked iterations. -/
def upperCutoffSet {N : ℕ} (ρ : Equiv.Perm (Fin N)) (Nplus : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun k ↦ (ρ k : ℕ) < Nplus)

/-- Transient index set $\mathcal{T} = \{k \mid N_\oplus \le \rho(k) \text{ and }
\rho(k) + N_\ominus < N\}$ collecting iterations strictly between the two cutoffs. -/
def transientSet {N : ℕ} (ρ : Equiv.Perm (Fin N)) (Nplus Nminus : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun k ↦ Nplus ≤ (ρ k : ℕ) ∧ (ρ k : ℕ) + Nminus < N)

/-- Lower cutoff index set $\ominus = \{k \mid N \le \rho(k) + N_\ominus\}$ collecting the
$N_\ominus$ bottom-ranked iterations. -/
def lowerCutoffSet {N : ℕ} (ρ : Equiv.Perm (Fin N)) (Nminus : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun k ↦ N ≤ (ρ k : ℕ) + Nminus)

theorem upperCutoffSet_def {N : ℕ} (ρ : Equiv.Perm (Fin N)) (Nplus : ℕ) :
    upperCutoffSet ρ Nplus = Finset.univ.filter (fun k ↦ (ρ k : ℕ) < Nplus) := by
  rfl

theorem transientSet_def {N : ℕ} (ρ : Equiv.Perm (Fin N)) (Nplus Nminus : ℕ) :
    transientSet ρ Nplus Nminus =
      Finset.univ.filter (fun k ↦ Nplus ≤ (ρ k : ℕ) ∧ (ρ k : ℕ) + Nminus < N) := by
  rfl

theorem lowerCutoffSet_def {N : ℕ} (ρ : Equiv.Perm (Fin N)) (Nminus : ℕ) :
    lowerCutoffSet ρ Nminus = Finset.univ.filter (fun k ↦ N ≤ (ρ k : ℕ) + Nminus) := by
  rfl

@[simp, grind =]
theorem mem_upperCutoffSet_iff {N : ℕ} {ρ : Equiv.Perm (Fin N)} {Nplus : ℕ} {k : Fin N} :
    k ∈ upperCutoffSet ρ Nplus ↔ (ρ k : ℕ) < Nplus := by
  simp [upperCutoffSet]

@[simp, grind =]
theorem mem_transientSet_iff {N : ℕ} {ρ : Equiv.Perm (Fin N)} {Nplus Nminus : ℕ} {k : Fin N} :
    k ∈ transientSet ρ Nplus Nminus ↔ Nplus ≤ (ρ k : ℕ) ∧ (ρ k : ℕ) + Nminus < N := by
  simp [transientSet]

@[simp, grind =]
theorem mem_lowerCutoffSet_iff {N : ℕ} {ρ : Equiv.Perm (Fin N)} {Nminus : ℕ} {k : Fin N} :
    k ∈ lowerCutoffSet ρ Nminus ↔ N ≤ (ρ k : ℕ) + Nminus := by
  simp [lowerCutoffSet]

/-- Equivalent characterization of `transientSet` using `N - 1 - Nminus` when `0 < N` and
`Nminus < N`. -/
theorem mem_transientSet_iff_le_sub {N : ℕ} {ρ : Equiv.Perm (Fin N)} {Nplus Nminus : ℕ}
    (hN : 0 < N) (hNm : Nminus < N) {k : Fin N} :
    k ∈ transientSet ρ Nplus Nminus ↔ Nplus ≤ (ρ k : ℕ) ∧ (ρ k : ℕ) ≤ N - 1 - Nminus := by
  have hsub : N - 1 - Nminus + Nminus + 1 = N := by
    rw [Nat.sub_add_cancel (Nat.le_sub_one_of_lt hNm), Nat.sub_add_cancel (Nat.succ_le_of_lt hN)]
  rw [mem_transientSet_iff]
  omega

/-- Equivalent characterization of `lowerCutoffSet` using `N - 1 - Nminus` when `0 < N` and
`Nminus < N`. -/
theorem mem_lowerCutoffSet_iff_gt_sub {N : ℕ} {ρ : Equiv.Perm (Fin N)} {Nminus : ℕ}
    (hN : 0 < N) (hNm : Nminus < N) {k : Fin N} :
    k ∈ lowerCutoffSet ρ Nminus ↔ N - 1 - Nminus < (ρ k : ℕ) := by
  have hsub : N - 1 - Nminus + Nminus + 1 = N := by
    rw [Nat.sub_add_cancel (Nat.le_sub_one_of_lt hNm), Nat.sub_add_cancel (Nat.succ_le_of_lt hN)]
  rw [mem_lowerCutoffSet_iff]
  omega

/-- The upper cutoff set and the transient set are always disjoint. -/
theorem disjoint_upperCutoffSet_transientSet {N : ℕ} (ρ : Equiv.Perm (Fin N))
    (Nplus Nminus : ℕ) :
    Disjoint (upperCutoffSet ρ Nplus) (transientSet ρ Nplus Nminus) := by
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  rw [mem_upperCutoffSet_iff] at hk₁
  rw [mem_transientSet_iff] at hk₂
  omega

/-- When `Nplus + Nminus ≤ N`, the upper and lower cutoff sets are disjoint. -/
theorem disjoint_upperCutoffSet_lowerCutoffSet {N : ℕ} (ρ : Equiv.Perm (Fin N))
    {Nplus Nminus : ℕ} (h : Nplus + Nminus ≤ N) :
    Disjoint (upperCutoffSet ρ Nplus) (lowerCutoffSet ρ Nminus) := by
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  rw [mem_upperCutoffSet_iff] at hk₁
  rw [mem_lowerCutoffSet_iff] at hk₂
  omega

/-- The transient set and the lower cutoff set are always disjoint. -/
theorem disjoint_transientSet_lowerCutoffSet {N : ℕ} (ρ : Equiv.Perm (Fin N))
    (Nplus Nminus : ℕ) :
    Disjoint (transientSet ρ Nplus Nminus) (lowerCutoffSet ρ Nminus) := by
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  rw [mem_transientSet_iff] at hk₁
  rw [mem_lowerCutoffSet_iff] at hk₂
  omega

/-- The upper cutoff, transient, and lower cutoff sets cover all iterations `Finset.univ`. -/
theorem upperCutoffSet_union_transientSet_union_lowerCutoffSet {N : ℕ}
    (ρ : Equiv.Perm (Fin N)) (Nplus Nminus : ℕ) :
    upperCutoffSet ρ Nplus ∪ transientSet ρ Nplus Nminus ∪ lowerCutoffSet ρ Nminus =
      Finset.univ := by
  ext k
  simp only [Finset.mem_union, mem_upperCutoffSet_iff, mem_transientSet_iff,
    mem_lowerCutoffSet_iff, Finset.mem_univ, iff_true]
  omega

/-- Sum decomposition over `Fin N` across the disjoint cutoff partition
$\oplus \sqcup \mathcal{T} \sqcup \ominus$ when `Nplus + Nminus ≤ N`. -/
theorem sum_univ_eq_sum_cutoff_partition {N : ℕ} (ρ : Equiv.Perm (Fin N))
    {Nplus Nminus : ℕ} (h : Nplus + Nminus ≤ N) (f : Fin N → ℝ) :
    ∑ k : Fin N, f k =
      (∑ k ∈ upperCutoffSet ρ Nplus, f k) +
        (∑ k ∈ transientSet ρ Nplus Nminus, f k) +
        (∑ k ∈ lowerCutoffSet ρ Nminus, f k) := by
  rw [← upperCutoffSet_union_transientSet_union_lowerCutoffSet ρ Nplus Nminus]
  have hd₁ : Disjoint (upperCutoffSet ρ Nplus ∪ transientSet ρ Nplus Nminus)
      (lowerCutoffSet ρ Nminus) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_upperCutoffSet_lowerCutoffSet ρ h, disjoint_transientSet_lowerCutoffSet ρ _ _⟩
  rw [Finset.sum_union hd₁, Finset.sum_union (disjoint_upperCutoffSet_transientSet ρ _ _)]

@[simp]
theorem upperCutoffSet_zero {N : ℕ} (ρ : Equiv.Perm (Fin N)) :
    upperCutoffSet ρ 0 = ∅ := by
  ext k
  simp

@[simp]
theorem lowerCutoffSet_zero {N : ℕ} (ρ : Equiv.Perm (Fin N)) :
    lowerCutoffSet ρ 0 = ∅ := by
  ext k
  simp only [mem_lowerCutoffSet_iff, add_zero, Finset.notMem_empty, iff_false, not_le]
  exact (ρ k).isLt

@[simp]
theorem transientSet_zero_zero {N : ℕ} (ρ : Equiv.Perm (Fin N)) :
    transientSet ρ 0 0 = Finset.univ := by
  ext k
  simp [(ρ k).isLt]

/-- Cardinality of the upper cutoff set $\oplus$ equals `Nplus` whenever `Nplus ≤ N`. -/
theorem card_upperCutoffSet {N : ℕ} (ρ : Equiv.Perm (Fin N)) {Nplus : ℕ} (h : Nplus ≤ N) :
    (upperCutoffSet ρ Nplus).card = Nplus := by
  rw [← Finset.card_map ρ.toEmbedding]
  have hmap : ((upperCutoffSet ρ Nplus).map ρ.toEmbedding).map Fin.valEmbedding =
      Finset.range Nplus := by
    ext m
    simp only [Finset.mem_map, mem_upperCutoffSet_iff, Equiv.toEmbedding_apply,
      Fin.valEmbedding_apply, Finset.mem_range]
    refine ⟨?_, fun hm ↦ ?_⟩
    · rintro ⟨j, ⟨i, hi, rfl⟩, rfl⟩
      exact hi
    · refine ⟨⟨m, lt_of_lt_of_le hm h⟩, ⟨ρ.symm ⟨m, lt_of_lt_of_le hm h⟩, ?_, by simp⟩, rfl⟩
      simpa using hm
  rw [← Finset.card_map Fin.valEmbedding, hmap, Finset.card_range]

/-- Cardinality of the lower cutoff set $\ominus$ equals `Nminus` whenever `Nminus ≤ N`. -/
theorem card_lowerCutoffSet {N : ℕ} (ρ : Equiv.Perm (Fin N)) {Nminus : ℕ} (h : Nminus ≤ N) :
    (lowerCutoffSet ρ Nminus).card = Nminus := by
  rw [← Finset.card_map ρ.toEmbedding]
  have hmap : ((lowerCutoffSet ρ Nminus).map ρ.toEmbedding).map Fin.valEmbedding =
      Finset.Ico (N - Nminus) N := by
    ext m
    simp only [Finset.mem_map, mem_lowerCutoffSet_iff, Equiv.toEmbedding_apply,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    refine ⟨?_, fun hm ↦ ?_⟩
    · rintro ⟨j, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨by omega, (ρ i).isLt⟩
    · refine ⟨⟨m, hm.2⟩, ⟨ρ.symm ⟨m, hm.2⟩, ?_, by simp⟩, rfl⟩
      simp only [Equiv.apply_symm_apply]
      omega
  rw [← Finset.card_map Fin.valEmbedding, hmap, Nat.card_Ico]
  omega

/-- Cardinality of the transient set $\mathcal{T}$ equals `N - Nplus - Nminus` whenever
`Nplus + Nminus ≤ N`. -/
theorem card_transientSet {N : ℕ} (ρ : Equiv.Perm (Fin N)) {Nplus Nminus : ℕ}
    (h : Nplus + Nminus ≤ N) :
    (transientSet ρ Nplus Nminus).card = N - Nplus - Nminus := by
  have huniv : (Finset.univ : Finset (Fin N)).card = N := Finset.card_fin N
  rw [← upperCutoffSet_union_transientSet_union_lowerCutoffSet ρ Nplus Nminus] at huniv
  have hd₁ : Disjoint (upperCutoffSet ρ Nplus ∪ transientSet ρ Nplus Nminus)
      (lowerCutoffSet ρ Nminus) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_upperCutoffSet_lowerCutoffSet ρ h, disjoint_transientSet_lowerCutoffSet ρ _ _⟩
  rw [Finset.card_union_of_disjoint hd₁,
    Finset.card_union_of_disjoint (disjoint_upperCutoffSet_transientSet ρ _ _),
    card_upperCutoffSet ρ (by omega), card_lowerCutoffSet ρ (by omega)] at huniv
  omega

/-- When `Nplus + Nminus < N`, the transient index set $\mathcal{T}$ is nonempty. -/
theorem transientSet_nonempty {N : ℕ} (ρ : Equiv.Perm (Fin N)) {Nplus Nminus : ℕ}
    (h : Nplus + Nminus < N) :
    (transientSet ρ Nplus Nminus).Nonempty := by
  rw [← Finset.card_pos, card_transientSet ρ h.le]
  omega

end CutoffPartition

/-! ### 3. Separable Nonlinear Resource Allocation -/

section ResourceAllocation

/-- Feasible set for the separable nonlinear resource allocation problem: schedules
$\sigma \in [l, u]^N$ satisfying the equality budget constraint $\sum_k d_k(\sigma_k) = D$. -/
def allocFeasibleSet {N : ℕ} (d : Fin N → ℝ → ℝ) (l u D : ℝ) : Set (Fin N → ℝ) :=
  {σ | (∀ k, σ k ∈ Set.Icc l u) ∧ ∑ k, d k (σ k) = D}

theorem allocFeasibleSet_def {N : ℕ} (d : Fin N → ℝ → ℝ) (l u D : ℝ) :
    allocFeasibleSet d l u D = {σ | (∀ k, σ k ∈ Set.Icc l u) ∧ ∑ k, d k (σ k) = D} := by
  rfl

@[simp, grind =]
theorem mem_allocFeasibleSet_iff {N : ℕ} {d : Fin N → ℝ → ℝ} {l u D : ℝ} {σ : Fin N → ℝ} :
    σ ∈ allocFeasibleSet d l u D ↔ (∀ k, σ k ∈ Set.Icc l u) ∧ ∑ k, d k (σ k) = D := by
  rfl

/-- Global optimality of a schedule $\sigma^*$ for the separable nonlinear resource allocation
problem minimizing $\sum_k n_k(\sigma_k)$ over `allocFeasibleSet d l u D`. -/
def IsOptimalAlloc {N : ℕ} (n d : Fin N → ℝ → ℝ) (l u D : ℝ) (σStar : Fin N → ℝ) : Prop :=
  IsMinOn (fun σ ↦ ∑ k, n k (σ k)) (allocFeasibleSet d l u D) σStar

theorem isOptimalAlloc_def {N : ℕ} (n d : Fin N → ℝ → ℝ) (l u D : ℝ) (σStar : Fin N → ℝ) :
    IsOptimalAlloc n d l u D σStar =
      IsMinOn (fun σ ↦ ∑ k, n k (σ k)) (allocFeasibleSet d l u D) σStar := by
  rfl

@[simp, grind =]
theorem isOptimalAlloc_iff {N : ℕ} {n d : Fin N → ℝ → ℝ} {l u D : ℝ} {σStar : Fin N → ℝ} :
    IsOptimalAlloc n d l u D σStar ↔
      IsMinOn (fun σ ↦ ∑ k, n k (σ k)) (allocFeasibleSet d l u D) σStar := by
  rfl

/-- Marginal derivative ratio $\mathcal{I}_k(\sigma) = n_k'(\sigma) / d_k'(\sigma)$ evaluated
using within-set derivatives on $\Xi$. -/
noncomputable def marginalRatio (nk dk : ℝ → ℝ) (Ξ : Set ℝ) (σ : ℝ) : ℝ :=
  derivWithin nk Ξ σ / derivWithin dk Ξ σ

theorem marginalRatio_def (nk dk : ℝ → ℝ) (Ξ : Set ℝ) :
    marginalRatio nk dk Ξ = fun σ ↦ derivWithin nk Ξ σ / derivWithin dk Ξ σ := by
  rfl

@[simp, grind =]
theorem marginalRatio_apply (nk dk : ℝ → ℝ) (Ξ : Set ℝ) (σ : ℝ) :
    marginalRatio nk dk Ξ σ = derivWithin nk Ξ σ / derivWithin dk Ξ σ := by
  rfl

/-- On a non-degenerate closed interval $[l, u]$ ($l < u$), if $n_k$ and $d_k$ are differentiable
at $\sigma \in [l, u]$, the within-set marginal ratio coincides with `deriv nk σ / deriv dk σ`. -/
theorem marginalRatio_eq_deriv_div {nk dk : ℝ → ℝ} {l u σ : ℝ} (hl : l < u)
    (hσ : σ ∈ Set.Icc l u) (hnk : DifferentiableAt ℝ nk σ) (hdk : DifferentiableAt ℝ dk σ) :
    marginalRatio nk dk (Set.Icc l u) σ = deriv nk σ / deriv dk σ := by
  have hu : UniqueDiffWithinAt ℝ (Set.Icc l u) σ := uniqueDiffOn_Icc hl σ hσ
  rw [marginalRatio_apply, hnk.derivWithin hu, hdk.derivWithin hu]

end ResourceAllocation

end Papers.arxiv_2309_07787
