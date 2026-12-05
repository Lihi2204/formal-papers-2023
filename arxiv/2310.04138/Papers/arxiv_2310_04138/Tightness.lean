module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Candida Bowtell, Patrick Morris, Yanitsa
   Pehova, Katherine Staden, "Universality for transversal Hamilton cycles", arXiv:2310.04138,
   https://arxiv.org/abs/2310.04138, DOI: https://doi.org/10.1112/blms.13223. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PatternHamiltonian

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Tightness of the Asymptotic Dirac Threshold for Pattern Hamilton Cycles

This module formalizes the Gupta–Hamann–Parczyk–Sgueglia tightness construction from
*Universality for transversal Hamilton cycles* under standard Lean axioms, proving that the exact
Dirac minimum-degree threshold `δ(G) ≥ n / 2` does not suffice to guarantee every edge-color
pattern of a Hamilton cycle on any even number of vertices `n = 2 * k ≥ 4`:

1. **Construction on `Fin k ⊕ Fin k` (`tightnessGraphOne`, `tightnessGraphTwo`,
   `tightnessCollection`, `tightnessPattern`)**:
   - `tightnessGraphOne k` consists of two vertex-disjoint cliques `K_k` on `Sum.inl` and
     `Sum.inr` joined by the canonical perfect matching `Sum.inl i ~ Sum.inr i`.
   - `tightnessGraphTwo k` is the complete balanced bipartite graph `K_{k, k}` between `Sum.inl`
     and `Sum.inr`.
   - Both graphs are `k`-regular for `1 ≤ k` (`degree_tightnessGraphOne`,
     `degree_tightnessGraphTwo`), so `collectionMinDegree (tightnessCollection k) = k`
     (`collectionMinDegree_tightnessCollection`), matching half the vertex count `2 * k`.
2. **Absence of pattern Hamilton cycles for `tightnessPattern` (`2 ≤ k`)**:
   - `tightnessPattern` prescribes color `0` (`tightnessGraphOne k`) on the first two edges and
     color `1` (`tightnessGraphTwo k`) on the remaining `2 * k - 2` edges.
   - `not_exists_isPatternHamiltonCycle_tightnessCollection` proves via bipartition parity and
     uniqueness of cross-part matching neighbors in `tightnessGraphOne k` that no pattern Hamilton
     cycle exists for `(tightnessCollection k, tightnessPattern)` whenever `2 ≤ k`.
3. **Transported counterexamples on `Fin (2 * k)`**:
   - `tightness_counterexample_fin_even` transports the construction to `Fin (2 * k)` (`2 ≤ k`),
     establishing both `¬ ∃ c, IsPatternHamiltonCycle …` and the `Walk.IsHamiltonianCycle`
     negation via `SimpleGraph.exists_isPatternHamiltonCycle_iff_exists_walk`.
   - `tightness_ordered_counterexample_fin_even` replicates colors into an `n`-graph ordered
     collection `Fin (2 * k) → SimpleGraph (Fin (2 * k))` with `collectionMinDegree = k` admitting
     no canonical identity-pattern Hamilton cycle.

## Main declarations

- `Papers.arxiv_2310_04138.tightnessGraphOne`
- `Papers.arxiv_2310_04138.tightnessGraphTwo`
- `Papers.arxiv_2310_04138.tightnessCollection`
- `Papers.arxiv_2310_04138.tightnessPattern`
- `Papers.arxiv_2310_04138.degree_tightnessGraphOne`
- `Papers.arxiv_2310_04138.degree_tightnessGraphTwo`
- `Papers.arxiv_2310_04138.collectionMinDegree_tightnessCollection`
- `Papers.arxiv_2310_04138.not_exists_isPatternHamiltonCycle_tightnessCollection`
- `Papers.arxiv_2310_04138.tightnessFinCollection`
- `Papers.arxiv_2310_04138.tightness_counterexample_fin_even`
- `Papers.arxiv_2310_04138.tightness_ordered_counterexample_fin_even`

## Source correspondence

Corresponds to `colour_patterns_arxiv.tex`:

- Subsection 1.4 (`\label{sec:counterex}`, lines 273–280):
  `tightnessGraphOne`, `tightnessGraphTwo`, `tightnessCollection`, `tightnessPattern`,
  `collectionMinDegree_tightnessCollection`,
  `not_exists_isPatternHamiltonCycle_tightnessCollection`,
  `tightness_counterexample_fin_even`, `tightness_ordered_counterexample_fin_even`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_04138

open SimpleGraph Set

/-! ### 1. Gupta–Hamann–Parczyk–Sgueglia graph collection and pattern -/

/-- First graph `G₁` of the tightness construction on `Fin k ⊕ Fin k`: two disjoint cliques `K_k`
on `Sum.inl` and `Sum.inr` joined by the perfect matching `Sum.inl i ~ Sum.inr i`. -/
def tightnessGraphOne (k : ℕ) : SimpleGraph (Fin k ⊕ Fin k) where
  Adj
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inr i, Sum.inr j => i ≠ j
    | Sum.inl i, Sum.inr j => i = j
    | Sum.inr i, Sum.inl j => i = j
  symm := ⟨by rintro (i | i) (j | j) h <;> exact h.symm⟩
  loopless := ⟨by rintro (i | i) h <;> exact h rfl⟩

/-- Unapplied definition of `tightnessGraphOne`. -/
lemma tightnessGraphOne_def (k : ℕ) :
    tightnessGraphOne k =
      { Adj := fun u v : Fin k ⊕ Fin k ↦
          match u, v with
          | Sum.inl i, Sum.inl j => i ≠ j
          | Sum.inr i, Sum.inr j => i ≠ j
          | Sum.inl i, Sum.inr j => i = j
          | Sum.inr i, Sum.inl j => i = j
        symm := ⟨by rintro (i | i) (j | j) h <;> exact h.symm⟩
        loopless := ⟨by rintro (i | i) h <;> exact h rfl⟩ } := by rfl

/-- Left-clique adjacency in `tightnessGraphOne k`. -/
@[simp, grind =]
lemma tightnessGraphOne_adj_inl_inl (k : ℕ) (i j : Fin k) :
    (tightnessGraphOne k).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j := by rfl

/-- Right-clique adjacency in `tightnessGraphOne k`. -/
@[simp, grind =]
lemma tightnessGraphOne_adj_inr_inr (k : ℕ) (i j : Fin k) :
    (tightnessGraphOne k).Adj (Sum.inr i) (Sum.inr j) ↔ i ≠ j := by rfl

/-- Left-to-right matching adjacency in `tightnessGraphOne k`. -/
@[simp, grind =]
lemma tightnessGraphOne_adj_inl_inr (k : ℕ) (i j : Fin k) :
    (tightnessGraphOne k).Adj (Sum.inl i) (Sum.inr j) ↔ i = j := by rfl

/-- Right-to-left matching adjacency in `tightnessGraphOne k`. -/
@[simp, grind =]
lemma tightnessGraphOne_adj_inr_inl (k : ℕ) (i j : Fin k) :
    (tightnessGraphOne k).Adj (Sum.inr i) (Sum.inl j) ↔ i = j := by rfl

/-- Computable `DecidableRel` instance on `(tightnessGraphOne k).Adj`. -/
scoped instance instDecidableRelTightnessGraphOne (k : ℕ) :
    DecidableRel (tightnessGraphOne k).Adj
  | Sum.inl i, Sum.inl j => decidable_of_iff (i ≠ j) (tightnessGraphOne_adj_inl_inl k i j).symm
  | Sum.inr i, Sum.inr j => decidable_of_iff (i ≠ j) (tightnessGraphOne_adj_inr_inr k i j).symm
  | Sum.inl i, Sum.inr j => decidable_of_iff (i = j) (tightnessGraphOne_adj_inl_inr k i j).symm
  | Sum.inr i, Sum.inl j => decidable_of_iff (i = j) (tightnessGraphOne_adj_inr_inl k i j).symm

/-- Second graph `G₂` of the tightness construction on `Fin k ⊕ Fin k`: the complete balanced
bipartite graph `K_{k, k}` between `Sum.inl` and `Sum.inr`. -/
def tightnessGraphTwo (k : ℕ) : SimpleGraph (Fin k ⊕ Fin k) where
  Adj
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
  symm := ⟨by rintro (i | i) (j | j) h <;> exact h⟩
  loopless := ⟨by rintro (i | i) h <;> exact h⟩

/-- Unapplied definition of `tightnessGraphTwo`. -/
lemma tightnessGraphTwo_def (k : ℕ) :
    tightnessGraphTwo k =
      { Adj := fun u v : Fin k ⊕ Fin k ↦
          match u, v with
          | Sum.inl _, Sum.inl _ => False
          | Sum.inr _, Sum.inr _ => False
          | Sum.inl _, Sum.inr _ => True
          | Sum.inr _, Sum.inl _ => True
        symm := ⟨by rintro (i | i) (j | j) h <;> exact h⟩
        loopless := ⟨by rintro (i | i) h <;> exact h⟩ } := by rfl

/-- Left part `Sum.inl` is independent in `tightnessGraphTwo k`. -/
@[simp]
lemma tightnessGraphTwo_adj_inl_inl (k : ℕ) (i j : Fin k) :
    ¬ (tightnessGraphTwo k).Adj (Sum.inl i) (Sum.inl j) := by exact id

/-- Right part `Sum.inr` is independent in `tightnessGraphTwo k`. -/
@[simp]
lemma tightnessGraphTwo_adj_inr_inr (k : ℕ) (i j : Fin k) :
    ¬ (tightnessGraphTwo k).Adj (Sum.inr i) (Sum.inr j) := by exact id

/-- Every `Sum.inl i` and `Sum.inr j` are adjacent in `tightnessGraphTwo k`. -/
@[simp]
lemma tightnessGraphTwo_adj_inl_inr (k : ℕ) (i j : Fin k) :
    (tightnessGraphTwo k).Adj (Sum.inl i) (Sum.inr j) := by trivial

/-- Every `Sum.inr i` and `Sum.inl j` are adjacent in `tightnessGraphTwo k`. -/
@[simp]
lemma tightnessGraphTwo_adj_inr_inl (k : ℕ) (i j : Fin k) :
    (tightnessGraphTwo k).Adj (Sum.inr i) (Sum.inl j) := by trivial

/-- Computable `DecidableRel` instance on `(tightnessGraphTwo k).Adj`. -/
scoped instance instDecidableRelTightnessGraphTwo (k : ℕ) :
    DecidableRel (tightnessGraphTwo k).Adj
  | Sum.inl i, Sum.inl j => isFalse (tightnessGraphTwo_adj_inl_inl k i j)
  | Sum.inr i, Sum.inr j => isFalse (tightnessGraphTwo_adj_inr_inr k i j)
  | Sum.inl i, Sum.inr j => isTrue (tightnessGraphTwo_adj_inl_inr k i j)
  | Sum.inr i, Sum.inl j => isTrue (tightnessGraphTwo_adj_inr_inl k i j)

/-- Two-color graph collection `![tightnessGraphOne k, tightnessGraphTwo k]` on `Fin k ⊕ Fin k`. -/
def tightnessCollection (k : ℕ) : Fin 2 → SimpleGraph (Fin k ⊕ Fin k) :=
  ![tightnessGraphOne k, tightnessGraphTwo k]

/-- Unapplied definition of `tightnessCollection`. -/
lemma tightnessCollection_def (k : ℕ) :
    tightnessCollection k = ![tightnessGraphOne k, tightnessGraphTwo k] := by rfl

/-- Color `0` of `tightnessCollection k` is `tightnessGraphOne k`. -/
@[simp, grind =]
lemma tightnessCollection_zero (k : ℕ) :
    tightnessCollection k 0 = tightnessGraphOne k := by
  simp [tightnessCollection]

/-- Color `1` of `tightnessCollection k` is `tightnessGraphTwo k`. -/
@[simp, grind =]
lemma tightnessCollection_one (k : ℕ) :
    tightnessCollection k 1 = tightnessGraphTwo k := by
  simp [tightnessCollection]

/-- Computable `DecidableRel` instance on `(tightnessCollection k c).Adj`. -/
scoped instance instDecidableRelTightnessCollection (k : ℕ) (c : Fin 2) :
    DecidableRel (tightnessCollection k c).Adj :=
  if hc : c = 0 then
    hc ▸ tightnessCollection_zero k ▸ instDecidableRelTightnessGraphOne k
  else
    (show c = 1 by omega) ▸ tightnessCollection_one k ▸ instDecidableRelTightnessGraphTwo k

/-- Two-color edge pattern assigning color `0` to the first two edges (`i.val < 2`) and color `1`
to the remaining `n - 2` edges. -/
def tightnessPattern {n : ℕ} : Fin n → Fin 2 :=
  fun i ↦ if i.val < 2 then 0 else 1

/-- Unapplied definition of `tightnessPattern`. -/
lemma tightnessPattern_def {n : ℕ} :
    tightnessPattern (n := n) = fun i : Fin n ↦ if i.val < 2 then 0 else 1 := by rfl

/-- Evaluation of `tightnessPattern` at cyclic step `i`. -/
@[simp, grind =]
lemma tightnessPattern_apply {n : ℕ} (i : Fin n) :
    tightnessPattern i = if i.val < 2 then 0 else 1 := by rfl

/-! ### 2. Regularity and collection minimum degree `δ(G) = k = n / 2` -/

/-- For `1 ≤ k`, every vertex of `tightnessGraphOne k` has degree `k` (`k - 1` clique neighbors in
its own part and `1` matching neighbor in the opposite part). -/
theorem degree_tightnessGraphOne {k : ℕ} (hk : 1 ≤ k) (v : Fin k ⊕ Fin k) :
    (tightnessGraphOne k).degree v = k := by
  rw [← (tightnessGraphOne k).card_neighborFinset_eq_degree]
  rcases v with i | i
  · let S₁ : Finset (Fin k ⊕ Fin k) := (Finset.univ.erase i).map Function.Embedding.inl
    let S₂ : Finset (Fin k ⊕ Fin k) := {Sum.inr i}
    have hnbhd : (tightnessGraphOne k).neighborFinset (Sum.inl i) = S₁ ∪ S₂ := by
      ext w
      rcases w with j | j <;> simp [S₁, S₂, eq_comm]
    have hdisj : Disjoint S₁ S₂ := by simp [S₁, S₂]
    rw [hnbhd, Finset.card_union_of_disjoint hdisj]
    simp only [S₁, S₂, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
    omega
  · let S₁ : Finset (Fin k ⊕ Fin k) := (Finset.univ.erase i).map Function.Embedding.inr
    let S₂ : Finset (Fin k ⊕ Fin k) := {Sum.inl i}
    have hnbhd : (tightnessGraphOne k).neighborFinset (Sum.inr i) = S₁ ∪ S₂ := by
      ext w
      rcases w with j | j <;> simp [S₁, S₂, eq_comm]
    have hdisj : Disjoint S₁ S₂ := by simp [S₁, S₂]
    rw [hnbhd, Finset.card_union_of_disjoint hdisj]
    simp only [S₁, S₂, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
    omega

/-- Every vertex of `tightnessGraphTwo k` has degree `k`. -/
theorem degree_tightnessGraphTwo (k : ℕ) (v : Fin k ⊕ Fin k) :
    (tightnessGraphTwo k).degree v = k := by
  rw [← (tightnessGraphTwo k).card_neighborFinset_eq_degree]
  rcases v with i | i
  · have hnbhd : (tightnessGraphTwo k).neighborFinset (Sum.inl i) =
        Finset.univ.map Function.Embedding.inr := by
      ext w
      rcases w with j | j <;> simp
    rw [hnbhd, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · have hnbhd : (tightnessGraphTwo k).neighborFinset (Sum.inr i) =
        Finset.univ.map Function.Embedding.inl := by
      ext w
      rcases w with j | j <;> simp
    rw [hnbhd, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- For `1 ≤ k`, `(tightnessGraphOne k).minDegree = k`. -/
lemma minDegree_tightnessGraphOne {k : ℕ} (hk : 1 ≤ k) :
    (tightnessGraphOne k).minDegree = k := by
  have : Nonempty (Fin k ⊕ Fin k) := ⟨Sum.inl ⟨0, hk⟩⟩
  have hreg : (tightnessGraphOne k).IsRegularOfDegree k := degree_tightnessGraphOne hk
  exact hreg.minDegree_eq

/-- For `1 ≤ k`, `(tightnessGraphTwo k).minDegree = k`. -/
lemma minDegree_tightnessGraphTwo {k : ℕ} (hk : 1 ≤ k) :
    (tightnessGraphTwo k).minDegree = k := by
  have : Nonempty (Fin k ⊕ Fin k) := ⟨Sum.inl ⟨0, hk⟩⟩
  have hreg : (tightnessGraphTwo k).IsRegularOfDegree k := degree_tightnessGraphTwo k
  exact hreg.minDegree_eq

/-- For `1 ≤ k`, the collection minimum degree of `tightnessCollection k` equals `k` (exactly half
the vertex count `Fintype.card (Fin k ⊕ Fin k) = 2 * k`). -/
theorem collectionMinDegree_tightnessCollection {k : ℕ} (hk : 1 ≤ k) :
    collectionMinDegree (tightnessCollection k) = k := by
  apply le_antisymm
  · exact ((le_collectionMinDegree_iff (tightnessCollection k)).mp le_rfl 0).trans_eq
      (by simp only [tightnessCollection_zero, minDegree_tightnessGraphOne hk])
  · rw [le_collectionMinDegree_iff]
    intro c
    rcases (by fin_cases c <;> decide : c = 0 ∨ c = 1) with rfl | rfl
    · simp only [tightnessCollection_zero, minDegree_tightnessGraphOne hk, le_rfl]
    · simp only [tightnessCollection_one, minDegree_tightnessGraphTwo hk, le_rfl]

/-- Twice the collection minimum degree of `tightnessCollection k` equals the vertex count of
`Fin k ⊕ Fin k` whenever `1 ≤ k`. -/
lemma two_mul_collectionMinDegree_tightnessCollection {k : ℕ} (hk : 1 ≤ k) :
    2 * collectionMinDegree (tightnessCollection k) = Fintype.card (Fin k ⊕ Fin k) := by
  rw [collectionMinDegree_tightnessCollection hk, Fintype.card_sum, Fintype.card_fin, two_mul]

/-! ### 3. Impossibility of a `tightnessPattern` Hamilton cycle (`2 ≤ k`) -/

private def isRightPart {k : ℕ} : Fin k ⊕ Fin k → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true

@[simp]
private lemma isRightPart_inl {k : ℕ} (i : Fin k) :
    isRightPart (Sum.inl i : Fin k ⊕ Fin k) = false := rfl

@[simp]
private lemma isRightPart_inr {k : ℕ} (i : Fin k) :
    isRightPart (Sum.inr i : Fin k ⊕ Fin k) = true := rfl

private lemma isRightPart_of_adj_two {k : ℕ} {u v : Fin k ⊕ Fin k}
    (h : (tightnessGraphTwo k).Adj u v) : isRightPart v = !isRightPart u := by
  rcases u with i | i <;> rcases v with j | j <;> simp at h ⊢

private lemma isRightPart_eq_of_two_steps {k : ℕ} {u v w : Fin k ⊕ Fin k}
    (huv : (tightnessGraphTwo k).Adj u v) (hvw : (tightnessGraphTwo k).Adj v w) :
    isRightPart w = isRightPart u := by
  rw [isRightPart_of_adj_two hvw, isRightPart_of_adj_two huv, Bool.not_not]

private lemma card_filter_isRightPart (k : ℕ) (b : Bool) :
    (Finset.univ.filter (fun v : Fin k ⊕ Fin k ↦ isRightPart v = b)).card = k := by
  cases b
  · have hset : Finset.univ.filter (fun v : Fin k ⊕ Fin k ↦ isRightPart v = false) =
        Finset.univ.map Function.Embedding.inl := by
      ext w
      rcases w with i | i <;> simp
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · have hset : Finset.univ.filter (fun v : Fin k ⊕ Fin k ↦ isRightPart v = true) =
        Finset.univ.map Function.Embedding.inr := by
      ext w
      rcases w with i | i <;> simp
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma eq_of_tightnessGraphOne_adj_cross {k : ℕ} {u v w : Fin k ⊕ Fin k}
    (huw : (tightnessGraphOne k).Adj u w) (hvw : (tightnessGraphOne k).Adj v w)
    (hu_ne : isRightPart u ≠ isRightPart w) (hv_ne : isRightPart v ≠ isRightPart w) :
    u = v := by
  rcases w with iw | iw <;> rcases u with iu | iu <;> rcases v with iv | iv
  · exact absurd rfl hu_ne
  · exact absurd rfl hu_ne
  · exact absurd rfl hv_ne
  · rw [tightnessGraphOne_adj_inr_inl] at huw hvw
    rw [huw, hvw]
  · rw [tightnessGraphOne_adj_inl_inr] at huw hvw
    rw [huw, hvw]
  · exact absurd rfl hv_ne
  · exact absurd rfl hu_ne
  · exact absurd rfl hu_ne

private lemma fin_add_one_val_of_lt {n : ℕ} [NeZero n] (hn : 2 ≤ n) {i : Fin n}
    (hi : i.val + 1 < n) : (i + 1).val = i.val + 1 := by
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1]
  exact Nat.mod_eq_of_lt hi

private lemma fin_add_one_val_of_eq {n : ℕ} [NeZero n] (hn : 2 ≤ n) {i : Fin n}
    (hi : i.val + 1 = n) : (i + 1).val = 0 := by
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1, hi, Nat.mod_self]

/-- **Gupta–Hamann–Parczyk–Sgueglia tightness theorem (`2 ≤ k`)**: although
`collectionMinDegree (tightnessCollection k) = k = |V| / 2`, the graph collection
`tightnessCollection k` on `Fin k ⊕ Fin k` admits no pattern Hamilton cycle realizing
`tightnessPattern` (two consecutive edges in `G₁` followed by `2 * k - 2` edges in `G₂`). -/
theorem not_exists_isPatternHamiltonCycle_tightnessCollection {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ c : Fin (Fintype.card (Fin k ⊕ Fin k)) ≃ (Fin k ⊕ Fin k),
      IsPatternHamiltonCycle (tightnessCollection k) tightnessPattern c := by
  rintro ⟨c, hc⟩
  have hcard : Fintype.card (Fin k ⊕ Fin k) = 2 * k := by
    rw [Fintype.card_sum, Fintype.card_fin, two_mul]
  have hn2 : 2 ≤ Fintype.card (Fin k ⊕ Fin k) := by omega
  have : NeZero (Fintype.card (Fin k ⊕ Fin k)) := ⟨by omega⟩
  let e : Fin (2 * k) ≃ (Fin k ⊕ Fin k) := (finCongr hcard.symm).trans c
  have he_apply : ∀ (m : ℕ) (hm : m < 2 * k),
      e ⟨m, hm⟩ = c ⟨m, by omega⟩ := fun _ _ ↦ rfl
  have hadj01 : (tightnessGraphOne k).Adj (e ⟨0, by omega⟩) (e ⟨1, by omega⟩) := by
    have h := hc.adj ⟨0, by omega⟩
    have h1 : (⟨0, by omega⟩ : Fin (Fintype.card (Fin k ⊕ Fin k))) + 1 = ⟨1, by omega⟩ :=
      Fin.ext (fin_add_one_val_of_lt hn2 (by simp; omega))
    simpa only [tightnessPattern_apply, show (0 : ℕ) < 2 by omega, ↓reduceIte,
      tightnessCollection_zero, h1, he_apply] using h
  have hadj12 : (tightnessGraphOne k).Adj (e ⟨1, by omega⟩) (e ⟨2, by omega⟩) := by
    have h := hc.adj ⟨1, by omega⟩
    have h2 : (⟨1, by omega⟩ : Fin (Fintype.card (Fin k ⊕ Fin k))) + 1 = ⟨2, by omega⟩ :=
      Fin.ext (fin_add_one_val_of_lt hn2 (by simp; omega))
    simpa only [tightnessPattern_apply, show (1 : ℕ) < 2 by omega, ↓reduceIte,
      tightnessCollection_zero, h2, he_apply] using h
  have hadj_step : ∀ (m : ℕ) (hm2 : 2 ≤ m) (hmlt : m + 1 < 2 * k),
      (tightnessGraphTwo k).Adj (e ⟨m, by omega⟩) (e ⟨m + 1, hmlt⟩) := by
    intro m hm2 hmlt
    have h := hc.adj ⟨m, by omega⟩
    have hm1 : (⟨m, by omega⟩ : Fin (Fintype.card (Fin k ⊕ Fin k))) + 1 = ⟨m + 1, by omega⟩ :=
      Fin.ext (fin_add_one_val_of_lt hn2 (by simp; omega))
    have hnotlt : ¬ m < 2 := by omega
    simpa only [tightnessPattern_apply, hnotlt, ↓reduceIte, tightnessCollection_one, hm1,
      he_apply] using h
  have hadj_wrap : (tightnessGraphTwo k).Adj (e ⟨2 * k - 1, by omega⟩) (e ⟨0, by omega⟩) := by
    have h := hc.adj ⟨2 * k - 1, by omega⟩
    have h0 : (⟨2 * k - 1, by omega⟩ : Fin (Fintype.card (Fin k ⊕ Fin k))) + 1 = ⟨0, by omega⟩ :=
      Fin.ext (fin_add_one_val_of_eq hn2 (by simp; omega))
    have hnotlt : ¬ (2 * k - 1 < 2) := by omega
    simpa only [tightnessPattern_apply, hnotlt, ↓reduceIte, tightnessCollection_one, h0,
      he_apply] using h
  let b₀ : Bool := isRightPart (e ⟨2, by omega⟩)
  have heven_ge2 : ∀ (j : ℕ) (hj : 2 + 2 * j < 2 * k),
      isRightPart (e ⟨2 + 2 * j, hj⟩) = b₀ := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hstep1 := hadj_step (2 + 2 * j) (by omega) (by omega)
      have hstep2 := hadj_step (2 + 2 * j + 1) (by omega) (by omega)
      have heq_idx : (⟨2 + 2 * (j + 1), hj⟩ : Fin (2 * k)) = ⟨2 + 2 * j + 1 + 1, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [heq_idx, isRightPart_eq_of_two_steps hstep1 hstep2]
      exact ih (by omega)
  have h0_eq : isRightPart (e ⟨0, by omega⟩) = b₀ := by
    have hk2 : isRightPart (e ⟨2 + 2 * (k - 2), by omega⟩) = b₀ := heven_ge2 (k - 2) (by omega)
    have hidx : (⟨2 + 2 * (k - 2), by omega⟩ : Fin (2 * k)) = ⟨2 * k - 2, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hidx] at hk2
    have hpen := hadj_step (2 * k - 2) (by omega) (by omega)
    have hpen_idx : (⟨2 * k - 2 + 1, by omega⟩ : Fin (2 * k)) = ⟨2 * k - 1, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hpen_idx] at hpen
    rw [isRightPart_eq_of_two_steps hpen hadj_wrap, hk2]
  let evenIdx : Fin k ↪ Fin (2 * k) :=
    ⟨fun t ↦ ⟨2 * t.val, by omega⟩, fun t₁ t₂ h ↦ by
      have hval : 2 * t₁.val = 2 * t₂.val := congrArg Fin.val h
      exact Fin.ext (by omega)⟩
  have heven_all : ∀ t : Fin k, isRightPart (e (evenIdx t)) = b₀ := by
    intro t
    by_cases ht0 : t.val = 0
    · have heq0 : evenIdx t = ⟨0, by omega⟩ := Fin.ext (by change 2 * t.val = 0; omega)
      rw [heq0, h0_eq]
    · have hj : 2 + 2 * (t.val - 1) < 2 * k := by omega
      have heqj : evenIdx t = ⟨2 + 2 * (t.val - 1), hj⟩ :=
        Fin.ext (by change 2 * t.val = 2 + 2 * (t.val - 1); omega)
      rw [heqj, heven_ge2 (t.val - 1) hj]
  let S : Finset (Fin k ⊕ Fin k) := (Finset.univ.map evenIdx).map e.toEmbedding
  let P : Finset (Fin k ⊕ Fin k) := Finset.univ.filter (fun v ↦ isRightPart v = b₀)
  have hSP_sub : S ⊆ P := by
    intro v hv
    simp only [S, Finset.mem_map, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨idx, ⟨t, rfl⟩, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heven_all t⟩
  have hS_card : S.card = k := by
    simp only [S, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hSP_eq : S = P :=
    Finset.eq_of_subset_of_card_le hSP_sub (by rw [hS_card, card_filter_isRightPart k b₀])
  have h1_notMem : e ⟨1, by omega⟩ ∉ S := by
    simp only [S, Finset.mem_map, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
    rintro ⟨idx, ⟨t, ht⟩, he_eq⟩
    have hidx1 : idx = ⟨1, by omega⟩ := e.injective he_eq
    have hval : 2 * t.val = 1 := congrArg Fin.val (ht.trans hidx1)
    omega
  have h1_ne_b₀ : isRightPart (e ⟨1, by omega⟩) ≠ b₀ := by
    intro h1_eq
    exact h1_notMem (hSP_eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1_eq⟩)
  have he02 : e ⟨0, by omega⟩ = e ⟨2, by omega⟩ :=
    eq_of_tightnessGraphOne_adj_cross hadj01 hadj12.symm
      (fun h ↦ h1_ne_b₀ (h.symm.trans h0_eq))
      (fun h ↦ h1_ne_b₀ h.symm)
  have h02_idx : (⟨0, by omega⟩ : Fin (2 * k)) = ⟨2, by omega⟩ := e.injective he02
  have h02_val : (0 : ℕ) = 2 := congrArg Fin.val h02_idx
  omega

/-! ### 4. Transported tightness counterexamples on `Fin (2 * k)` -/

/-- Canonical bijection `Fin (2 * k) ≃ Fin k ⊕ Fin k` splitting `{0, …, 2 * k - 1}` into two
halves of size `k`. -/
def tightnessVertexEquiv (k : ℕ) : Fin (2 * k) ≃ (Fin k ⊕ Fin k) :=
  (finCongr (two_mul k)).trans finSumFinEquiv.symm

/-- Transported two-color tightness graph collection on `Fin (2 * k)`, obtained by pulling back
`tightnessCollection k` along `tightnessVertexEquiv k`. -/
def tightnessFinCollection (k : ℕ) : Fin 2 → SimpleGraph (Fin (2 * k)) :=
  fun c ↦ (tightnessCollection k c).comap (tightnessVertexEquiv k)

/-- Adjacency characterization for `tightnessFinCollection`. -/
@[simp, grind =]
lemma tightnessFinCollection_adj (k : ℕ) (c : Fin 2) (u v : Fin (2 * k)) :
    (tightnessFinCollection k c).Adj u v ↔
      (tightnessCollection k c).Adj (tightnessVertexEquiv k u) (tightnessVertexEquiv k v) := by
  rfl

/-- Computable `DecidableRel` instance on `(tightnessFinCollection k c).Adj`. -/
scoped instance instDecidableRelTightnessFinCollection (k : ℕ) (c : Fin 2) :
    DecidableRel (tightnessFinCollection k c).Adj :=
  fun u v ↦ decidable_of_iff _ (tightnessFinCollection_adj k c u v).symm

private lemma minDegree_tightnessFinCollection {k : ℕ} (hk : 1 ≤ k) (c : Fin 2) :
    (tightnessFinCollection k c).minDegree = k := by
  have hmin : (tightnessFinCollection k c).minDegree = (tightnessCollection k c).minDegree :=
    (SimpleGraph.Iso.comap (tightnessVertexEquiv k) (tightnessCollection k c)).minDegree_eq
  rw [hmin]
  rcases (by fin_cases c <;> decide : c = 0 ∨ c = 1) with rfl | rfl
  · simp only [tightnessCollection_zero, minDegree_tightnessGraphOne hk]
  · simp only [tightnessCollection_one, minDegree_tightnessGraphTwo hk]

/-- For `1 ≤ k`, `collectionMinDegree (tightnessFinCollection k) = k`. -/
theorem collectionMinDegree_tightnessFinCollection {k : ℕ} (hk : 1 ≤ k) :
    collectionMinDegree (tightnessFinCollection k) = k := by
  apply le_antisymm
  · exact ((le_collectionMinDegree_iff (tightnessFinCollection k)).mp le_rfl 0).trans_eq
      (minDegree_tightnessFinCollection hk 0)
  · rw [le_collectionMinDegree_iff]
    exact fun c ↦ (minDegree_tightnessFinCollection hk c).ge

/-- For `2 ≤ k`, `tightnessFinCollection k` on `Fin (2 * k)` admits no pattern Hamilton cycle
realizing `tightnessPattern`. -/
theorem not_exists_isPatternHamiltonCycle_tightnessFinCollection {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ c : Fin (Fintype.card (Fin (2 * k))) ≃ Fin (2 * k),
      IsPatternHamiltonCycle (tightnessFinCollection k) tightnessPattern c := by
  rintro ⟨c, hc⟩
  have hcard : Fintype.card (Fin k ⊕ Fin k) = Fintype.card (Fin (2 * k)) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, two_mul]
  have hn_sum : 2 ≤ Fintype.card (Fin k ⊕ Fin k) := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  have hn_fin : 2 ≤ Fintype.card (Fin (2 * k)) := by
    rw [Fintype.card_fin]
    omega
  have : NeZero (Fintype.card (Fin k ⊕ Fin k)) := ⟨by omega⟩
  have : NeZero (Fintype.card (Fin (2 * k))) := ⟨by omega⟩
  let c' : Fin (Fintype.card (Fin k ⊕ Fin k)) ≃ (Fin k ⊕ Fin k) :=
    (finCongr hcard).trans (c.trans (tightnessVertexEquiv k))
  refine not_exists_isPatternHamiltonCycle_tightnessCollection hk ⟨c', ?_⟩
  rw [isPatternHamiltonCycle_iff]
  intro i
  let i' : Fin (Fintype.card (Fin (2 * k))) := finCongr hcard i
  have hpat : tightnessPattern i' = tightnessPattern i := rfl
  have hadd : finCongr hcard (i + 1) = i' + 1 := by
    apply Fin.ext
    change (i + 1).val = (i' + 1).val
    by_cases hi : i.val + 1 < Fintype.card (Fin k ⊕ Fin k)
    · rw [fin_add_one_val_of_lt hn_sum hi,
        fin_add_one_val_of_lt hn_fin (show i'.val + 1 < Fintype.card (Fin (2 * k)) by
          change i.val + 1 < _; omega)]
      rfl
    · have hi_eq : i.val + 1 = Fintype.card (Fin k ⊕ Fin k) := by omega
      rw [fin_add_one_val_of_eq hn_sum hi_eq,
        fin_add_one_val_of_eq hn_fin (show i'.val + 1 = Fintype.card (Fin (2 * k)) by
          change i.val + 1 = _; omega)]
  have hstep : (tightnessFinCollection k (tightnessPattern i')).Adj (c i') (c (i' + 1)) :=
    hc.adj i'
  rw [hpat, ← hadd, tightnessFinCollection_adj] at hstep
  exact hstep

/-- **Even-order tightness counterexample on `Fin (2 * k)` (`2 ≤ k`)**: there exists a two-color
graph collection `G : Fin 2 → SimpleGraph (Fin (2 * k))` with collection minimum degree `k`
(`2 * collectionMinDegree G = Fintype.card (Fin (2 * k))`) admitting neither a pattern Hamilton
cycle `IsPatternHamiltonCycle G tightnessPattern` nor a Mathlib `Walk.IsHamiltonianCycle` walk in
`⨆ j, G j` whose consecutive steps realize `tightnessPattern`. -/
theorem tightness_counterexample_fin_even {k : ℕ} (hk : 2 ≤ k) :
    ∃ (G : Fin 2 → SimpleGraph (Fin (2 * k))) (_ : ∀ c, DecidableRel (G c).Adj),
      collectionMinDegree G = k ∧
      2 * collectionMinDegree G = Fintype.card (Fin (2 * k)) ∧
      (¬ ∃ c : Fin (Fintype.card (Fin (2 * k))) ≃ Fin (2 * k),
        IsPatternHamiltonCycle G tightnessPattern c) ∧
      (¬ ∃ (u : Fin (2 * k)) (w : (⨆ j, G j).Walk u u),
        w.IsHamiltonianCycle ∧
          ∀ i : Fin (Fintype.card (Fin (2 * k))),
            (G (tightnessPattern i)).Adj (w.getVert i.val) (w.getVert (i.val + 1))) := by
  have hk1 : 1 ≤ k := by omega
  have hmin := collectionMinDegree_tightnessFinCollection hk1
  have hno := not_exists_isPatternHamiltonCycle_tightnessFinCollection hk
  have hn3 : 3 ≤ Fintype.card (Fin (2 * k)) := by
    rw [Fintype.card_fin]
    omega
  refine ⟨tightnessFinCollection k, instDecidableRelTightnessFinCollection k, hmin,
    by rw [hmin, Fintype.card_fin], hno, ?_⟩
  rwa [← exists_isPatternHamiltonCycle_iff_exists_walk (tightnessFinCollection k)
    tightnessPattern hn3]

/-- Ordered `2 * k`-graph tightness collection on `Fin (2 * k)` obtained by replicating
`tightnessFinCollection k` along `tightnessPattern`. -/
def tightnessOrderedFinCollection (k : ℕ) : Fin (2 * k) → SimpleGraph (Fin (2 * k)) :=
  fun i ↦ tightnessFinCollection k (tightnessPattern i)

/-- Adjacency characterization for `tightnessOrderedFinCollection`. -/
@[simp, grind =]
lemma tightnessOrderedFinCollection_adj (k : ℕ) (i u v : Fin (2 * k)) :
    (tightnessOrderedFinCollection k i).Adj u v ↔
      (tightnessFinCollection k (tightnessPattern i)).Adj u v := by
  rfl

/-- Computable `DecidableRel` instance on `(tightnessOrderedFinCollection k i).Adj`. -/
scoped instance instDecidableRelTightnessOrderedFinCollection (k : ℕ) (i : Fin (2 * k)) :
    DecidableRel (tightnessOrderedFinCollection k i).Adj :=
  fun u v ↦ decidable_of_iff _ (tightnessOrderedFinCollection_adj k i u v).symm

/-- **Ordered rainbow tightness counterexample on `Fin (2 * k)` (`2 ≤ k`)**: replicating
`tightnessFinCollection k` into an ordered `(2 * k)`-graph collection yields
`collectionMinDegree = k = |V| / 2` with no canonical identity-pattern Hamilton cycle. -/
theorem tightness_ordered_counterexample_fin_even {k : ℕ} (hk : 2 ≤ k) :
    collectionMinDegree (tightnessOrderedFinCollection k) = k ∧
    ¬ ∃ c : Fin (Fintype.card (Fin (2 * k))) ≃ Fin (2 * k),
      IsPatternHamiltonCycle (tightnessOrderedFinCollection k)
        (finCongr (Fintype.card_fin (2 * k))) c := by
  have hk1 : 1 ≤ k := by omega
  have : Nonempty (Fin (2 * k)) := ⟨⟨0, by omega⟩⟩
  have hmin_each : ∀ i : Fin (2 * k), (tightnessOrderedFinCollection k i).minDegree = k := fun i ↦
    minDegree_tightnessFinCollection hk1 (tightnessPattern i)
  refine ⟨le_antisymm
    (((le_collectionMinDegree_iff (tightnessOrderedFinCollection k)).mp le_rfl ⟨0, by omega⟩
      ).trans_eq (hmin_each ⟨0, by omega⟩))
    ((le_collectionMinDegree_iff (tightnessOrderedFinCollection k)).mpr
      fun i ↦ (hmin_each i).ge), ?_⟩
  rintro ⟨c, hc⟩
  refine not_exists_isPatternHamiltonCycle_tightnessFinCollection hk ⟨c, ?_⟩
  rw [isPatternHamiltonCycle_iff]
  intro i
  exact hc.adj i

end Papers.arxiv_2310_04138
