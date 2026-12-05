module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Benati, Justo Puerto, Antonio M.
   Rodríguez-Chía, Francisco Temprano, "A Mathematical Programming approach to Overlapping
   community detection by cluster's Shapley value", arXiv:2301.10580,
   https://arxiv.org/abs/2301.10580. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10580.Defs
public import Papers.arxiv_2301_10580.Formulations
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local Stability Exploration (LSE) Heuristic for Overlapping Community Detection

This module formalizes the Local Stability Exploration (LSE) local-search heuristic from Section 3
of Benati, Puerto, Rodríguez-Chía, and Temprano (`arXiv:2301.10580`), establishing exact
incremental objective-difference formulas for the Add, Remove, and Swap moves, a concrete
counterexample to the published Swap-delta typo together with the repaired exact Swap-delta
formula, and finite termination of strictly improving LSE search at a local optimum.

## Main declarations

- `Papers.arxiv_2301_10580.commIndices`, `Papers.arxiv_2301_10580.IsFeasibleCover`,
  `Papers.arxiv_2301_10580.coverObjective_eq_commIndices`:
  vertex community-membership index sets, feasible overlapping community covers, and the
  index-intersection form of the cover objective.
- `Papers.arxiv_2301_10580.addMove`, `Papers.arxiv_2301_10580.addDelta`,
  `Papers.arxiv_2301_10580.coverObjective_addMove_sub`:
  the Add move and its exact objective-difference identity.
- `Papers.arxiv_2301_10580.removeMove`, `Papers.arxiv_2301_10580.removeDelta`,
  `Papers.arxiv_2301_10580.coverObjective_removeMove_sub`:
  the Remove move and its exact objective-difference identity.
- `Papers.arxiv_2301_10580.swapMove`, `Papers.arxiv_2301_10580.swapDeltaSource`,
  `Papers.arxiv_2301_10580.swapDelta`, `Papers.arxiv_2301_10580.coverObjective_swapMove_sub`,
  `Papers.arxiv_2301_10580.swapDeltaSource_ne_true_diff`:
  the Swap move, both the literal source formula and the repaired formula, the exact objective
  difference identity for the repaired formula, and a 4-vertex feasible-to-feasible counterexample
  refuting the literal source formula.
- `Papers.arxiv_2301_10580.IsLSELocalOptimum`, `Papers.arxiv_2301_10580.IsLSEImprovingStep`,
  `Papers.arxiv_2301_10580.lseImprovingStep_wf`,
  `Papers.arxiv_2301_10580.exists_lseLocalOptimum_reachable`,
  `Papers.arxiv_2301_10580.exists_lseLocalOptimum_of_feasible`:
  LSE local optimality, well-foundedness of strictly improving feasible moves, and finite
  termination from any feasible starting cover.

## Source correspondence

Corresponds to Section 3 (`templateArxiv.tex`, Section 3 and Algorithm 1) of `arXiv:2301.10580`.
All results are proved under standard Lean axioms. In Algorithm 1 (line 20 of `templateArxiv.tex`),
the Swap-delta formula writes `W^*_{ij}` in the third and fourth sums where `W^*_{i'j}` is
required. `swapDeltaSource_ne_true_diff` exhibits a 4-vertex, 2-community (`p = 1`) symmetric
instance in which both the initial cover and the swapped cover are feasible and stable, the true
objective gain is `2`, and the literal formula evaluates to `0`. `coverObjective_swapMove_sub`
proves the exact identity for the repaired formula `swapDelta`; see
`Papers/arxiv_2301_10580/README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_2301_10580

open scoped BigOperators

public section

noncomputable section

/-! ### Community Membership Sets and Feasible Covers -/

/-- Index set of communities containing vertex `i` in a community family `S`. -/
def commIndices {V : Type*} [DecidableEq V] {nc : ℕ}
    (S : Fin nc → Finset V) (i : V) : Finset (Fin nc) :=
  Finset.univ.filter (fun k ↦ i ∈ S k)

theorem commIndices_def {V : Type*} [DecidableEq V] {nc : ℕ}
    (S : Fin nc → Finset V) (i : V) :
    commIndices S i = Finset.univ.filter (fun k ↦ i ∈ S k) := by
  rfl

@[simp]
theorem mem_commIndices {V : Type*} [DecidableEq V] {nc : ℕ}
    {S : Fin nc → Finset V} {i : V} {k : Fin nc} :
    k ∈ commIndices S i ↔ i ∈ S k := by
  simp [commIndices]

/-- Two vertices share a community if and only if their community-index sets intersect. -/
theorem inter_commIndices_nonempty_iff {V : Type*} [DecidableEq V] {nc : ℕ}
    {S : Fin nc → Finset V} {i j : V} :
    (commIndices S i ∩ commIndices S j).Nonempty ↔ ∃ k : Fin nc, i ∈ S k ∧ j ∈ S k := by
  simp [Finset.Nonempty]

/-- Two vertices share no community if and only if their community-index sets are disjoint. -/
theorem disjoint_commIndices_iff {V : Type*} [DecidableEq V] {nc : ℕ}
    {S : Fin nc → Finset V} {i j : V} :
    Disjoint (commIndices S i) (commIndices S j) ↔ ¬ ∃ k : Fin nc, i ∈ S k ∧ j ∈ S k := by
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty,
    inter_commIndices_nonempty_iff]

/-- A community family `S` is a feasible overlapping cover with maximum overlap `p` if every
vertex belongs to at least one community, no distinct community is contained in another, no vertex
belongs to more than `p` communities, and every community is a stable coalition. -/
structure IsFeasibleCover {V : Type*} [Fintype V] [DecidableEq V] {nc : ℕ}
    (W : V → V → ℝ) (p : ℕ) (S : Fin nc → Finset V) : Prop where
  cover : ∀ i : V, (commIndices S i).Nonempty
  no_inclusion : ∀ k r : Fin nc, k ≠ r → ¬ S k ⊆ S r
  max_overlap : ∀ i : V, (commIndices S i).card ≤ p
  stable : ∀ k : Fin nc, IsStableCoalition W (S k)

theorem isFeasibleCover_iff {V : Type*} [Fintype V] [DecidableEq V] {nc : ℕ}
    {W : V → V → ℝ} {p : ℕ} {S : Fin nc → Finset V} :
    IsFeasibleCover W p S ↔
      (∀ i : V, (commIndices S i).Nonempty) ∧
      (∀ k r : Fin nc, k ≠ r → ¬ S k ⊆ S r) ∧
      (∀ i : V, (commIndices S i).card ≤ p) ∧
      (∀ k : Fin nc, IsStableCoalition W (S k)) := by
  constructor
  · intro h
    exact ⟨h.cover, h.no_inclusion, h.max_overlap, h.stable⟩
  · rintro ⟨hc, hni, hmo, hs⟩
    exact ⟨hc, hni, hmo, hs⟩

/-- The combinatorial cover objective rewritten in terms of nonempty community-index
intersections. -/
theorem coverObjective_eq_commIndices {V : Type*} [Fintype V] [LinearOrder V] {nc : ℕ}
    (W : V → V → ℝ) (S : Fin nc → Finset V) :
    coverObjective W S =
      ∑ i : V, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        if (commIndices S i ∩ commIndices S j).Nonempty then W i j else 0 := by
  rw [coverObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : (commIndices S i ∩ commIndices S j).Nonempty
  · have h' : ∃ k : Fin nc, i ∈ S k ∧ j ∈ S k := inter_commIndices_nonempty_iff.mp h
    simp [h, h']
  · have h' : ¬ ∃ k : Fin nc, i ∈ S k ∧ j ∈ S k := by
      rwa [← inter_commIndices_nonempty_iff]
    simp [h, h']

/-! ### Private Double-Sum Utilities for Objective Differences -/

private theorem two_mul_sum_lt_eq_sum_sum {V : Type*} [Fintype V] [LinearOrder V]
    (f : V → V → ℝ) (hsym : ∀ a b, f a b = f b a) (hdiag : ∀ a, f a a = 0) :
    2 * (∑ a : V, ∑ b ∈ Finset.univ.filter (fun b ↦ a < b), f a b) =
      ∑ a : V, ∑ b : V, f a b := by
  have hlt :
      ∑ a : V, ∑ b ∈ Finset.univ.filter (fun b ↦ a < b), f a b =
        ∑ a : V, ∑ b : V, if a < b then f a b else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_filter]
  have hgt :
      ∑ a : V, ∑ b : V, (if a < b then f a b else 0) =
        ∑ a : V, ∑ b : V, (if b < a then f a b else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hsym b a]
  have hsplit : ∀ a b : V,
      (if a < b then f a b else 0) + (if b < a then f a b else 0) = f a b := by
    intro a b
    rcases lt_trichotomy a b with hab | rfl | hba
    · simp [hab, not_lt_of_gt hab]
    · simp [hdiag a]
    · simp [hba, not_lt_of_gt hba]
  calc
    2 * (∑ a : V, ∑ b ∈ Finset.univ.filter (fun b ↦ a < b), f a b)
      = (∑ a : V, ∑ b : V, if a < b then f a b else 0) +
          (∑ a : V, ∑ b : V, if b < a then f a b else 0) := by
            rw [hlt, two_mul]
            congr 1
    _ = ∑ a : V, ∑ b : V, ((if a < b then f a b else 0) + (if b < a then f a b else 0)) := by
            simp_rw [← Finset.sum_add_distrib]
    _ = ∑ a : V, ∑ b : V, f a b := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hsplit a b

private def pairDelta {V : Type*} [DecidableEq V] {nc : ℕ}
    (W : V → V → ℝ) (S S' : Fin nc → Finset V) (a b : V) : ℝ :=
  if a = b then 0
  else
    (if (commIndices S' a ∩ commIndices S' b).Nonempty then W a b else 0) -
      (if (commIndices S a ∩ commIndices S b).Nonempty then W a b else 0)

private theorem pairDelta_symm {V : Type*} [DecidableEq V] {nc : ℕ}
    {W : V → V → ℝ} (hW : ∀ a b, W a b = W b a) (S S' : Fin nc → Finset V) (a b : V) :
    pairDelta W S S' a b = pairDelta W S S' b a := by
  unfold pairDelta
  by_cases hab : a = b
  · subst hab
    simp
  · have hba : b ≠ a := Ne.symm hab
    simp only [hab, hba, ↓reduceIte, Finset.inter_comm, hW a b]

private theorem two_mul_coverObjective_sub {V : Type*} [Fintype V] [LinearOrder V] {nc : ℕ}
    {W : V → V → ℝ} (hW : ∀ a b, W a b = W b a) (S S' : Fin nc → Finset V) :
    2 * (coverObjective W S' - coverObjective W S) =
      ∑ a : V, ∑ b : V, pairDelta W S S' a b := by
  have hsub :
      coverObjective W S' - coverObjective W S =
        ∑ a : V, ∑ b ∈ Finset.univ.filter (fun b ↦ a < b), pairDelta W S S' a b := by
    rw [coverObjective_eq_commIndices, coverObjective_eq_commIndices, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hab : a ≠ b := ne_of_lt (Finset.mem_filter.mp hb).2
    simp [pairDelta, hab]
  rw [hsub]
  exact two_mul_sum_lt_eq_sum_sum (pairDelta W S S') (pairDelta_symm hW S S')
    (fun a ↦ by simp [pairDelta])

private theorem coverObjective_sub_of_single_vertex {V : Type*} [Fintype V] [LinearOrder V]
    {nc : ℕ} {W : V → V → ℝ} (hW : ∀ a b, W a b = W b a)
    (S S' : Fin nc → Finset V) (i : V)
    (hne : ∀ x, x ≠ i → commIndices S' x = commIndices S x) :
    coverObjective W S' - coverObjective W S = ∑ b : V, pairDelta W S S' i b := by
  have h2 := two_mul_coverObjective_sub hW S S'
  have hzero : ∀ a b : V, a ≠ i → b ≠ i → pairDelta W S S' a b = 0 := by
    intro a b ha hb
    unfold pairDelta
    rw [hne a ha, hne b hb]
    simp
  have hrow : ∀ a : V, a ≠ i → ∑ b : V, pairDelta W S S' a b = pairDelta W S S' a i := by
    intro a ha
    rw [Finset.sum_eq_single i]
    · intro b _ hb
      exact hzero a b ha hb
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hsum :
      ∑ a : V, ∑ b : V, pairDelta W S S' a b = 2 * ∑ b : V, pairDelta W S S' i b := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have htail :
        ∑ a ∈ Finset.univ.erase i, ∑ b : V, pairDelta W S S' a b =
          ∑ a ∈ Finset.univ.erase i, pairDelta W S S' i a := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [hrow a (Finset.ne_of_mem_erase ha), pairDelta_symm hW]
    rw [htail]
    have hdiag : pairDelta W S S' i i = 0 := by simp [pairDelta]
    have hadd := Finset.add_sum_erase Finset.univ
      (fun b ↦ pairDelta W S S' i b) (Finset.mem_univ i)
    rw [hdiag, zero_add] at hadd
    rw [hadd, two_mul]
  linarith

private theorem erase_eq_empty_iff_of_nonempty {α : Type*} [DecidableEq α]
    {A : Finset α} {k : α} (hA : A.Nonempty) :
    A.erase k = ∅ ↔ k ∈ A ∧ A.card = 1 := by
  constructor
  · intro he
    have hsub : A ⊆ {k} := by
      intro x hx
      by_contra hxk
      have hmem : x ∈ A.erase k := Finset.mem_erase.mpr ⟨by simpa using hxk, hx⟩
      rw [he] at hmem
      exact Finset.notMem_empty x hmem
    rcases hA with ⟨x, hx⟩
    have hxk : x = k := Finset.mem_singleton.mp (hsub hx)
    have hEq : A = {k} := Finset.Subset.antisymm hsub (by simpa [hxk] using hx)
    simp [hEq]
  · rintro ⟨hk, hcard⟩
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
    have hkx : k = x := by rw [hx] at hk; exact Finset.mem_singleton.mp hk
    simp [hx, hkx]

/-! ### Add Move and Objective Difference Formula -/

/-- The Add move inserting vertex `i` into community `k`. -/
def addMove {V : Type*} [DecidableEq V] {nc : ℕ}
    (S : Fin nc → Finset V) (i : V) (k : Fin nc) : Fin nc → Finset V :=
  Function.update S k (insert i (S k))

theorem addMove_def {V : Type*} [DecidableEq V] {nc : ℕ}
    (S : Fin nc → Finset V) (i : V) (k : Fin nc) :
    addMove S i k = Function.update S k (insert i (S k)) := by
  rfl

/-- Incremental objective change formula for adding vertex `i` to community `k`. -/
def addDelta {V : Type*} [DecidableEq V] {nc : ℕ}
    (W : V → V → ℝ) (S : Fin nc → Finset V) (i : V) (k : Fin nc) : ℝ :=
  ∑ j ∈ (S k).filter (fun j ↦ Disjoint (commIndices S i) (commIndices S j)), W i j

theorem addDelta_def {V : Type*} [DecidableEq V] {nc : ℕ}
    (W : V → V → ℝ) (S : Fin nc → Finset V) (i : V) (k : Fin nc) :
    addDelta W S i k =
      ∑ j ∈ (S k).filter (fun j ↦ Disjoint (commIndices S i) (commIndices S j)), W i j := by
  rfl

private theorem commIndices_addMove_self {V : Type*} [DecidableEq V] {nc : ℕ}
    (S : Fin nc → Finset V) (i : V) (k : Fin nc) :
    commIndices (addMove S i k) i = insert k (commIndices S i) := by
  ext r; by_cases hr : r = k <;> simp [addMove, hr]

private theorem commIndices_addMove_of_ne {V : Type*} [DecidableEq V] {nc : ℕ}
    (S : Fin nc → Finset V) (i : V) (k : Fin nc) {x : V} (hx : x ≠ i) :
    commIndices (addMove S i k) x = commIndices S x := by
  ext r; by_cases hr : r = k <;> simp [addMove, hr, hx]

private theorem pairDelta_addMove_self {V : Type*} [DecidableEq V] {nc : ℕ}
    (W : V → V → ℝ) (S : Fin nc → Finset V) {i : V} {k : Fin nc} (hi : i ∉ S k) (b : V) :
    pairDelta W S (addMove S i k) i b =
      if b ∈ (S k).filter (fun j ↦ Disjoint (commIndices S i) (commIndices S j))
      then W i b else 0 := by
  by_cases hbi : i = b
  · subst hbi; simp [pairDelta, hi]
  · have hne : b ≠ i := Ne.symm hbi
    have hinter :
        (commIndices (addMove S i k) i ∩ commIndices (addMove S i k) b).Nonempty ↔
          (b ∈ S k ∨ (commIndices S i ∩ commIndices S b).Nonempty) := by
      rw [commIndices_addMove_self, commIndices_addMove_of_ne S i k hne]
      constructor
      · rintro ⟨r, hr⟩
        rw [Finset.mem_inter, Finset.mem_insert] at hr
        rcases hr.1 with rfl | hri
        · exact Or.inl (mem_commIndices.mp hr.2)
        · exact Or.inr ⟨r, Finset.mem_inter.mpr ⟨hri, hr.2⟩⟩
      · rintro (hb | ⟨r, hr⟩)
        · exact ⟨k, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, mem_commIndices.mpr hb⟩⟩
        · rw [Finset.mem_inter] at hr
          exact ⟨r, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hr.1, hr.2⟩⟩
    unfold pairDelta
    simp only [hbi, ↓reduceIte, hinter, Finset.mem_filter]
    by_cases hdisj : Disjoint (commIndices S i) (commIndices S b)
    · have hnot : ¬ (commIndices S i ∩ commIndices S b).Nonempty := by
        rwa [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty]
      by_cases hb : b ∈ S k <;> simp [hdisj, hnot, hb]
    · have hne' : (commIndices S i ∩ commIndices S b).Nonempty := by
        rwa [Finset.nonempty_iff_ne_empty, ne_eq, ← Finset.disjoint_iff_inter_eq_empty]
      simp [hdisj, hne']

/-- Exact objective change under an Add move inserting `i ∉ S k` into community `k`. -/
theorem coverObjective_addMove_sub {V : Type*} [Fintype V] [LinearOrder V] {nc : ℕ}
    {W : V → V → ℝ} (hW : ∀ a b, W a b = W b a) (S : Fin nc → Finset V)
    {i : V} {k : Fin nc} (hi : i ∉ S k) :
    coverObjective W (addMove S i k) - coverObjective W S = addDelta W S i k := by
  rw [coverObjective_sub_of_single_vertex hW S (addMove S i k) i
    (fun x hx ↦ commIndices_addMove_of_ne S i k hx)]
  simp_rw [pairDelta_addMove_self W S hi]
  rw [← Finset.sum_filter, addDelta_def]
  congr 1; ext j; simp

/-! ### Remove Move and Objective Difference Formula -/

/-- The Remove move deleting vertex `i` from community `k`. -/
def removeMove {V : Type*} [DecidableEq V] {nc : ℕ}
    (S : Fin nc → Finset V) (i : V) (k : Fin nc) : Fin nc → Finset V :=
  Function.update S k ((S k).erase i)

theorem removeMove_def {V : Type*} [DecidableEq V] {nc : ℕ}
    (S : Fin nc → Finset V) (i : V) (k : Fin nc) :
    removeMove S i k = Function.update S k ((S k).erase i) := by
  rfl

/-- Incremental objective change formula for removing vertex `i` from community `k`. -/
def removeDelta {V : Type*} [DecidableEq V] {nc : ℕ}
    (W : V → V → ℝ) (S : Fin nc → Finset V) (i : V) (k : Fin nc) : ℝ :=
  - ∑ j ∈ ((S k).erase i).filter (fun j ↦ (commIndices S i ∩ commIndices S j).card = 1), W i j

theorem removeDelta_def {V : Type*} [DecidableEq V] {nc : ℕ}
    (W : V → V → ℝ) (S : Fin nc → Finset V) (i : V) (k : Fin nc) :
    removeDelta W S i k =
      - ∑ j ∈ ((S k).erase i).filter (fun j ↦ (commIndices S i ∩ commIndices S j).card = 1),
        W i j := by
  rfl

private theorem commIndices_removeMove_self {V : Type*} [DecidableEq V] {nc : ℕ}
    (S : Fin nc → Finset V) (i : V) (k : Fin nc) :
    commIndices (removeMove S i k) i = (commIndices S i).erase k := by
  ext r; by_cases hr : r = k <;> simp [removeMove, hr]

private theorem commIndices_removeMove_of_ne {V : Type*} [DecidableEq V] {nc : ℕ}
    (S : Fin nc → Finset V) (i : V) (k : Fin nc) {x : V} (hx : x ≠ i) :
    commIndices (removeMove S i k) x = commIndices S x := by
  ext r; by_cases hr : r = k <;> simp [removeMove, hr, hx]

private theorem pairDelta_removeMove_self {V : Type*} [DecidableEq V] {nc : ℕ}
    (W : V → V → ℝ) (S : Fin nc → Finset V) {i : V} {k : Fin nc} (hi : i ∈ S k) (b : V) :
    pairDelta W S (removeMove S i k) i b =
      if b ∈ ((S k).erase i).filter (fun j ↦ (commIndices S i ∩ commIndices S j).card = 1)
      then - W i b else 0 := by
  by_cases hbi : i = b
  · subst hbi; simp [pairDelta]
  · have hne : b ≠ i := Ne.symm hbi
    have hinter_eq :
        commIndices (removeMove S i k) i ∩ commIndices (removeMove S i k) b =
          (commIndices S i ∩ commIndices S b).erase k := by
      rw [commIndices_removeMove_self, commIndices_removeMove_of_ne S i k hne]
      ext r; simp
    unfold pairDelta
    simp only [hbi, ↓reduceIte, hinter_eq, Finset.mem_filter, Finset.mem_erase]
    by_cases hA : (commIndices S i ∩ commIndices S b).Nonempty
    · by_cases hAe : ((commIndices S i ∩ commIndices S b).erase k).Nonempty
      · have hnot : ¬ (k ∈ commIndices S i ∩ commIndices S b ∧
            (commIndices S i ∩ commIndices S b).card = 1) := by
          rw [← erase_eq_empty_iff_of_nonempty hA]
          exact Finset.nonempty_iff_ne_empty.mp hAe
        have hcond : ¬ ((b ≠ i ∧ b ∈ S k) ∧ (commIndices S i ∩ commIndices S b).card = 1) := by
          rintro ⟨⟨_, hb⟩, hcard⟩
          exact hnot
            ⟨Finset.mem_inter.mpr ⟨mem_commIndices.mpr hi, mem_commIndices.mpr hb⟩, hcard⟩
        simp [hA, hAe, hcond]
      · have ⟨hkA, hcard⟩ :=
          (erase_eq_empty_iff_of_nonempty hA).mp (Finset.not_nonempty_iff_eq_empty.mp hAe)
        have hb : b ∈ S k := mem_commIndices.mp (Finset.mem_inter.mp hkA).2
        simp [hA, hAe, hne, hb, hcard]
    · have hAe : ¬ ((commIndices S i ∩ commIndices S b).erase k).Nonempty := by
        intro ⟨r, hr⟩; exact hA ⟨r, (Finset.mem_erase.mp hr).2⟩
      have hcard0 : (commIndices S i ∩ commIndices S b).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hA)
      simp [hA, hAe, hcard0]

/-- Exact objective change under a Remove move deleting `i ∈ S k` from community `k`. -/
theorem coverObjective_removeMove_sub {V : Type*} [Fintype V] [LinearOrder V] {nc : ℕ}
    {W : V → V → ℝ} (hW : ∀ a b, W a b = W b a) (S : Fin nc → Finset V)
    {i : V} {k : Fin nc} (hi : i ∈ S k) :
    coverObjective W (removeMove S i k) - coverObjective W S = removeDelta W S i k := by
  rw [coverObjective_sub_of_single_vertex hW S (removeMove S i k) i
    (fun x hx ↦ commIndices_removeMove_of_ne S i k hx)]
  simp_rw [pairDelta_removeMove_self W S hi]
  rw [← Finset.sum_filter, Finset.sum_neg_distrib, removeDelta_def]
  congr 2; ext j; simp

/-! ### Swap Move, Literal Source Formula, Repaired Formula, and Counterexample -/

/-- The Swap move exchanging vertex `i` in community `k` with vertex `i'` in community `k'`. -/
def swapMove {V : Type*} [DecidableEq V] {nc : ℕ}
    (S : Fin nc → Finset V) (i : V) (k : Fin nc) (i' : V) (k' : Fin nc) : Fin nc → Finset V :=
  Function.update
    (Function.update S k (insert i' ((S k).erase i)))
    k' (insert i ((S k').erase i'))

theorem swapMove_def {V : Type*} [DecidableEq V] {nc : ℕ}
    (S : Fin nc → Finset V) (i : V) (k : Fin nc) (i' : V) (k' : Fin nc) :
    swapMove S i k i' k' =
      Function.update
        (Function.update S k (insert i' ((S k).erase i)))
        k' (insert i ((S k').erase i')) := by
  rfl

/-- Literal transcription of the compiled Swap-delta formula from the source algorithm, which uses
`W i j` in all four sums (including the two sums indexed by `i'`). -/
def swapDeltaSource {V : Type*} [DecidableEq V] {nc : ℕ}
    (W : V → V → ℝ) (S : Fin nc → Finset V)
    (i : V) (k : Fin nc) (i' : V) (k' : Fin nc) : ℝ :=
  (∑ j ∈ ((S k').erase i').filter (fun j ↦ Disjoint (commIndices S i) (commIndices S j)), W i j) -
  (∑ j ∈ (S k \ insert i (S k')).filter
    (fun j ↦ (commIndices S i ∩ commIndices S j).card = 1), W i j) +
  (∑ j ∈ ((S k).erase i).filter (fun j ↦ Disjoint (commIndices S i') (commIndices S j)), W i j) -
  (∑ j ∈ (S k' \ insert i' (S k)).filter
    (fun j ↦ (commIndices S i' ∩ commIndices S j).card = 1), W i j)

theorem swapDeltaSource_def {V : Type*} [DecidableEq V] {nc : ℕ}
    (W : V → V → ℝ) (S : Fin nc → Finset V)
    (i : V) (k : Fin nc) (i' : V) (k' : Fin nc) :
    swapDeltaSource W S i k i' k' =
      (∑ j ∈ ((S k').erase i').filter
        (fun j ↦ Disjoint (commIndices S i) (commIndices S j)), W i j) -
      (∑ j ∈ (S k \ insert i (S k')).filter
        (fun j ↦ (commIndices S i ∩ commIndices S j).card = 1), W i j) +
      (∑ j ∈ ((S k).erase i).filter
        (fun j ↦ Disjoint (commIndices S i') (commIndices S j)), W i j) -
      (∑ j ∈ (S k' \ insert i' (S k)).filter
        (fun j ↦ (commIndices S i' ∩ commIndices S j).card = 1), W i j) := by
  rfl

/-- Repaired exact incremental objective change formula for swapping vertex `i` in community `k`
with vertex `i'` in community `k'`, replacing `W i j` by `W i' j` in the last two sums. -/
def swapDelta {V : Type*} [DecidableEq V] {nc : ℕ}
    (W : V → V → ℝ) (S : Fin nc → Finset V)
    (i : V) (k : Fin nc) (i' : V) (k' : Fin nc) : ℝ :=
  (∑ j ∈ ((S k').erase i').filter (fun j ↦ Disjoint (commIndices S i) (commIndices S j)), W i j) -
  (∑ j ∈ (S k \ insert i (S k')).filter
    (fun j ↦ (commIndices S i ∩ commIndices S j).card = 1), W i j) +
  (∑ j ∈ ((S k).erase i).filter (fun j ↦ Disjoint (commIndices S i') (commIndices S j)), W i' j) -
  (∑ j ∈ (S k' \ insert i' (S k)).filter
    (fun j ↦ (commIndices S i' ∩ commIndices S j).card = 1), W i' j)

theorem swapDelta_def {V : Type*} [DecidableEq V] {nc : ℕ}
    (W : V → V → ℝ) (S : Fin nc → Finset V)
    (i : V) (k : Fin nc) (i' : V) (k' : Fin nc) :
    swapDelta W S i k i' k' =
      (∑ j ∈ ((S k').erase i').filter
        (fun j ↦ Disjoint (commIndices S i) (commIndices S j)), W i j) -
      (∑ j ∈ (S k \ insert i (S k')).filter
        (fun j ↦ (commIndices S i ∩ commIndices S j).card = 1), W i j) +
      (∑ j ∈ ((S k).erase i).filter
        (fun j ↦ Disjoint (commIndices S i') (commIndices S j)), W i' j) -
      (∑ j ∈ (S k' \ insert i' (S k)).filter
        (fun j ↦ (commIndices S i' ∩ commIndices S j).card = 1), W i' j) := by
  rfl

private theorem commIndices_swapMove_of_ne {V : Type*} [DecidableEq V] {nc : ℕ}
    (S : Fin nc → Finset V) {i i' : V} {k k' : Fin nc} (hk : k ≠ k')
    {x : V} (hx : x ≠ i) (hx' : x ≠ i') :
    commIndices (swapMove S i k i' k') x = commIndices S x := by
  ext r
  by_cases hr' : r = k'
  · subst hr'; simp [swapMove, hx, hx']
  · by_cases hr : r = k
    · subst hr; simp [swapMove, hk, hx, hx']
    · simp [swapMove, hr, hr']

private theorem commIndices_swapMove_left {V : Type*} [DecidableEq V] {nc : ℕ}
    (S : Fin nc → Finset V) {i i' : V} {k k' : Fin nc} (hk : k ≠ k') (hii' : i ≠ i') :
    commIndices (swapMove S i k i' k') i = insert k' ((commIndices S i).erase k) := by
  ext r
  by_cases hr' : r = k'
  · subst hr'; simp [swapMove]
  · by_cases hr : r = k
    · subst hr; simp [swapMove, hk, hii']
    · simp [swapMove, hr, hr']

private theorem commIndices_swapMove_right {V : Type*} [DecidableEq V] {nc : ℕ}
    (S : Fin nc → Finset V) {i i' : V} {k k' : Fin nc} (hk : k ≠ k') (hii' : i ≠ i') :
    commIndices (swapMove S i k i' k') i' = insert k ((commIndices S i').erase k') := by
  ext r
  by_cases hr' : r = k'
  · subst hr'; simp [swapMove, Ne.symm hii', Ne.symm hk]
  · by_cases hr : r = k
    · subst hr; simp [swapMove, hk]
    · simp [swapMove, hr, hr']

private theorem commIndices_swapMove_inter_pair {V : Type*} [DecidableEq V] {nc : ℕ}
    (S : Fin nc → Finset V) {i i' : V} {k k' : Fin nc} (hk : k ≠ k')
    (hi_not : i ∉ S k') (hi'_not : i' ∉ S k) (hii' : i ≠ i') :
    commIndices (swapMove S i k i' k') i ∩ commIndices (swapMove S i k i' k') i' =
      commIndices S i ∩ commIndices S i' := by
  rw [commIndices_swapMove_left S hk hii', commIndices_swapMove_right S hk hii']
  ext r
  by_cases hr : r = k
  · subst hr; simp [hk, hi'_not]
  · by_cases hr' : r = k'
    · subst hr'; simp [Ne.symm hk, hi_not]
    · simp [hr, hr']

private theorem swap_row_pointwise {V : Type*} [DecidableEq V] {nc : ℕ}
    (W : V → V → ℝ) (S S' : Fin nc → Finset V)
    {i i' : V} {k k' : Fin nc}
    (hi : i ∈ S k) (hi_not : i ∉ S k') (hi'_not : i' ∉ S k)
    (h_inter_pair : commIndices S' i ∩ commIndices S' i' = commIndices S i ∩ commIndices S i')
    (h_ci : commIndices S' i = insert k' ((commIndices S i).erase k))
    (h_cj : ∀ b, b ≠ i → b ≠ i' → commIndices S' b = commIndices S b) (b : V) :
    pairDelta W S S' i b =
      (if b ∈ ((S k').erase i').filter
        (fun j ↦ Disjoint (commIndices S i) (commIndices S j)) then W i b else 0) -
      (if b ∈ (S k \ insert i (S k')).filter
        (fun j ↦ (commIndices S i ∩ commIndices S j).card = 1) then W i b else 0) := by
  by_cases hbi : i = b
  · subst hbi; simp [pairDelta, hi_not]
  · by_cases hbi' : b = i'
    · subst hbi'; simp [pairDelta, hbi, h_inter_pair, hi'_not]
    · have hne : b ≠ i := Ne.symm hbi
      have hinter :
          (commIndices S' i ∩ commIndices S' b).Nonempty ↔
            (b ∈ S k' ∨ ((commIndices S i ∩ commIndices S b).erase k).Nonempty) := by
        rw [h_ci, h_cj b hne hbi']
        constructor
        · rintro ⟨r, hr⟩
          rw [Finset.mem_inter, Finset.mem_insert] at hr
          rcases hr.1 with rfl | hri
          · exact Or.inl (mem_commIndices.mp hr.2)
          · rw [Finset.mem_erase] at hri
            exact Or.inr ⟨r, Finset.mem_erase.mpr ⟨hri.1, Finset.mem_inter.mpr ⟨hri.2, hr.2⟩⟩⟩
        · rintro (hb | ⟨r, hr⟩)
          · exact ⟨k', Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, mem_commIndices.mpr hb⟩⟩
          · rw [Finset.mem_erase, Finset.mem_inter] at hr
            exact ⟨r, Finset.mem_inter.mpr
              ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hr.1, hr.2.1⟩), hr.2.2⟩⟩
      unfold pairDelta
      simp only [hbi, ↓reduceIte, hinter, Finset.mem_filter, Finset.mem_erase,
        Finset.mem_sdiff, Finset.mem_insert]
      by_cases hA : (commIndices S i ∩ commIndices S b).Nonempty
      · have hnotdisj : ¬ Disjoint (commIndices S i) (commIndices S b) := by
          rw [Finset.disjoint_iff_inter_eq_empty]
          exact Finset.nonempty_iff_ne_empty.mp hA
        by_cases hbk' : b ∈ S k'
        · simp [hA, hnotdisj, hbk']
        · by_cases hAe : ((commIndices S i ∩ commIndices S b).erase k).Nonempty
          · have hnot : ¬ (k ∈ commIndices S i ∩ commIndices S b ∧
                (commIndices S i ∩ commIndices S b).card = 1) := by
              rw [← erase_eq_empty_iff_of_nonempty hA]
              exact Finset.nonempty_iff_ne_empty.mp hAe
            have hcond : ¬ ((b ∈ S k ∧ ¬ (b = i ∨ b ∈ S k')) ∧
                (commIndices S i ∩ commIndices S b).card = 1) := by
              rintro ⟨⟨hbk, _⟩, hcard⟩
              exact hnot ⟨Finset.mem_inter.mpr ⟨mem_commIndices.mpr hi, mem_commIndices.mpr hbk⟩,
                hcard⟩
            simp only [hcond, ↓reduceIte, sub_zero]
            simp only [hAe, or_true, hA, hbk', and_false, false_and, ↓reduceIte, sub_self]
          · have ⟨hkA, hcard⟩ :=
              (erase_eq_empty_iff_of_nonempty hA).mp (Finset.not_nonempty_iff_eq_empty.mp hAe)
            have hbk : b ∈ S k := mem_commIndices.mp (Finset.mem_inter.mp hkA).2
            simp [hA, hnotdisj, hbk', hAe, hbk, hne, hcard]
      · have hdisj : Disjoint (commIndices S i) (commIndices S b) :=
          Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hA)
        have hAe : ¬ ((commIndices S i ∩ commIndices S b).erase k).Nonempty := by
          intro ⟨r, hr⟩; exact hA ⟨r, (Finset.mem_erase.mp hr).2⟩
        have hcard0 : (commIndices S i ∩ commIndices S b).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hA)
        by_cases hbk' : b ∈ S k' <;> simp [hA, hdisj, hAe, hcard0, hbk', hbi']

/-- Exact objective change under a Swap move exchanging `i ∈ S k \ S k'` with `i' ∈ S k' \ S k`
between distinct communities `k ≠ k'`, proved for the repaired formula `swapDelta`. -/
theorem coverObjective_swapMove_sub {V : Type*} [Fintype V] [LinearOrder V] {nc : ℕ}
    {W : V → V → ℝ} (hW : ∀ a b, W a b = W b a) (S : Fin nc → Finset V)
    {i i' : V} {k k' : Fin nc} (hk : k ≠ k')
    (hi : i ∈ S k) (hi_not : i ∉ S k') (hi' : i' ∈ S k') (hi'_not : i' ∉ S k) :
    coverObjective W (swapMove S i k i' k') - coverObjective W S =
      swapDelta W S i k i' k' := by
  have hii' : i ≠ i' := fun h ↦ hi'_not (h ▸ hi)
  let S' := swapMove S i k i' k'
  have h2 := two_mul_coverObjective_sub hW S S'
  have hpair : commIndices S' i ∩ commIndices S' i' = commIndices S i ∩ commIndices S i' :=
    commIndices_swapMove_inter_pair S hk hi_not hi'_not hii'
  have hzero : ∀ a b : V, a ≠ i → a ≠ i' → b ≠ i → b ≠ i' → pairDelta W S S' a b = 0 := by
    intro a b ha ha' hb hb'
    unfold pairDelta
    rw [commIndices_swapMove_of_ne S hk ha ha', commIndices_swapMove_of_ne S hk hb hb']
    simp
  have hpd_ii' : pairDelta W S S' i i' = 0 := by simp [pairDelta, hpair]
  have hpd_i'i : pairDelta W S S' i' i = 0 := by rw [pairDelta_symm hW, hpd_ii']
  have hpd_ii : pairDelta W S S' i i = 0 := by simp [pairDelta]
  have hpd_i'i' : pairDelta W S S' i' i' = 0 := by simp [pairDelta]
  have hi'_mem : i' ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨Ne.symm hii', Finset.mem_univ _⟩
  have hsum :
      ∑ a : V, ∑ b : V, pairDelta W S S' a b =
        2 * (∑ b : V, pairDelta W S S' i b + ∑ b : V, pairDelta W S S' i' b) := by
    have hrow : ∀ a : V, a ≠ i → a ≠ i' →
        ∑ b : V, pairDelta W S S' a b = pairDelta W S S' a i + pairDelta W S S' a i' := by
      intro a ha ha'
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ hi'_mem]
      have hrest : ∑ b ∈ (Finset.univ.erase i).erase i', pairDelta W S S' a b = 0 :=
        Finset.sum_eq_zero fun b hb ↦ hzero a b ha ha'
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)) (Finset.ne_of_mem_erase hb)
      rw [hrest, add_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ hi'_mem]
    have htail :
        ∑ a ∈ (Finset.univ.erase i).erase i', ∑ b : V, pairDelta W S S' a b =
          (∑ a ∈ (Finset.univ.erase i).erase i', pairDelta W S S' i a) +
            (∑ a ∈ (Finset.univ.erase i).erase i', pairDelta W S S' i' a) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha0 : a ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)
      rw [hrow a ha0 (Finset.ne_of_mem_erase ha),
        pairDelta_symm hW S S' a i, pairDelta_symm hW S S' a i']
    have hcol_i :
        ∑ a ∈ (Finset.univ.erase i).erase i', pairDelta W S S' i a =
          ∑ b : V, pairDelta W S S' i b := by
      rw [← Finset.add_sum_erase Finset.univ (fun b ↦ pairDelta W S S' i b) (Finset.mem_univ i),
        hpd_ii, zero_add,
        ← Finset.add_sum_erase (Finset.univ.erase i) (fun b ↦ pairDelta W S S' i b) hi'_mem,
        hpd_ii', zero_add]
    have hcol_i' :
        ∑ a ∈ (Finset.univ.erase i).erase i', pairDelta W S S' i' a =
          ∑ b : V, pairDelta W S S' i' b := by
      rw [← Finset.add_sum_erase Finset.univ (fun b ↦ pairDelta W S S' i' b) (Finset.mem_univ i),
        hpd_i'i, zero_add,
        ← Finset.add_sum_erase (Finset.univ.erase i) (fun b ↦ pairDelta W S S' i' b) hi'_mem,
        hpd_i'i', zero_add]
    rw [htail, hcol_i, hcol_i']; ring
  have hrow_i :
      ∑ b : V, pairDelta W S S' i b =
        (∑ j ∈ ((S k').erase i').filter
          (fun j ↦ Disjoint (commIndices S i) (commIndices S j)), W i j) -
        (∑ j ∈ (S k \ insert i (S k')).filter
          (fun j ↦ (commIndices S i ∩ commIndices S j).card = 1), W i j) := by
    simp_rw [swap_row_pointwise W S S' hi hi_not hi'_not hpair
      (commIndices_swapMove_left S hk hii')
      (fun b hb hb' ↦ commIndices_swapMove_of_ne S hk hb hb'),
      Finset.sum_sub_distrib, ← Finset.sum_filter]
    congr 2 <;> (ext j; simp)
  have hrow_i' :
      ∑ b : V, pairDelta W S S' i' b =
        (∑ j ∈ ((S k).erase i).filter
          (fun j ↦ Disjoint (commIndices S i') (commIndices S j)), W i' j) -
        (∑ j ∈ (S k' \ insert i' (S k)).filter
          (fun j ↦ (commIndices S i' ∩ commIndices S j).card = 1), W i' j) := by
    have hpair' : commIndices S' i' ∩ commIndices S' i = commIndices S i' ∩ commIndices S i := by
      simpa only [Finset.inter_comm] using hpair
    simp_rw [swap_row_pointwise W S S' hi' hi'_not hi_not hpair'
      (commIndices_swapMove_right S hk hii')
      (fun b hb' hb ↦ commIndices_swapMove_of_ne S hk hb hb'),
      Finset.sum_sub_distrib, ← Finset.sum_filter]
    congr 2 <;> (ext j; simp)
  rw [swapDelta_def]
  linarith

private def swapErratumW : Fin 4 → Fin 4 → ℝ
  | 0, 2 | 2, 0 => 3
  | 0, 3 | 3, 0 => 4
  | 1, 2 | 2, 1 => 4
  | 1, 3 | 3, 1 => 3
  | 0, 1 | 1, 0 => -2
  | 2, 3 | 3, 2 => -2
  | _, _ => 0

private def swapErratumS : Fin 2 → Finset (Fin 4)
  | 0 => {0, 2}
  | 1 => {1, 3}

private def swapErratumS' : Fin 2 → Finset (Fin 4)
  | 0 => {1, 2}
  | 1 => {0, 3}

/-- Explicit 4-vertex, 2-community (`p = 1`) counterexample demonstrating that the literal
compiled Swap-delta formula `swapDeltaSource` disagrees with the true objective gain of a
feasible-to-feasible Swap move, whereas the repaired formula `swapDelta` matches the true
gain `2`. -/
theorem swapDeltaSource_ne_true_diff :
    ∃ (W : Fin 4 → Fin 4 → ℝ) (S : Fin 2 → Finset (Fin 4)),
      (∀ a b, W a b = W b a) ∧
      (∀ a, W a a = 0) ∧
      IsFeasibleCover W 1 S ∧
      IsFeasibleCover W 1 (swapMove S 0 0 1 1) ∧
      coverObjective W (swapMove S 0 0 1 1) - coverObjective W S = 2 ∧
      swapDeltaSource W S 0 0 1 1 = 0 ∧
      swapDelta W S 0 0 1 1 = 2 ∧
      swapDeltaSource W S 0 0 1 1 ≠
        coverObjective W (swapMove S 0 0 1 1) - coverObjective W S := by
  have hswap_eq : swapMove swapErratumS 0 0 1 1 = swapErratumS' := by
    funext k; fin_cases k <;> decide
  have h1 :
      ((swapErratumS 1).erase 1).filter
        (fun j ↦ Disjoint (commIndices swapErratumS 0) (commIndices swapErratumS j)) = {3} := by
    decide
  have h2 :
      (swapErratumS 0 \ insert 0 (swapErratumS 1)).filter
        (fun j ↦ (commIndices swapErratumS 0 ∩ commIndices swapErratumS j).card = 1) = {2} := by
    decide
  have h3 :
      ((swapErratumS 0).erase 0).filter
        (fun j ↦ Disjoint (commIndices swapErratumS 1) (commIndices swapErratumS j)) = {2} := by
    decide
  have h4 :
      (swapErratumS 1 \ insert 1 (swapErratumS 0)).filter
        (fun j ↦ (commIndices swapErratumS 1 ∩ commIndices swapErratumS j).card = 1) = {3} := by
    decide
  have hsrc : swapDeltaSource swapErratumW swapErratumS 0 0 1 1 = 0 := by
    rw [swapDeltaSource_def, h1, h2, h3, h4]
    simp [swapErratumW]
  have hrep : swapDelta swapErratumW swapErratumS 0 0 1 1 = 2 := by
    rw [swapDelta_def, h1, h2, h3, h4]
    simp [swapErratumW]
    norm_num
  have hdiff :
      coverObjective swapErratumW (swapMove swapErratumS 0 0 1 1) -
        coverObjective swapErratumW swapErratumS = 2 := by
    rw [hswap_eq, coverObjective_def, coverObjective_def]
    simp only [Finset.sum_filter, Fin.sum_univ_four, Fin.exists_fin_two, swapErratumS,
      swapErratumS', swapErratumW]
    norm_num
  refine ⟨swapErratumW, swapErratumS, ?_, ?_, ?_, ?_, hdiff, hsrc, hrep, ?_⟩
  · intro a b; fin_cases a <;> fin_cases b <;> rfl
  · intro a; fin_cases a <;> rfl
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
    · intro k r hkr
      fin_cases k <;> fin_cases r <;> first | exact absurd rfl hkr | decide
    · intro i; fin_cases i <;> decide
    · intro k
      rw [isStableCoalition_iff]
      fin_cases k <;> intro i hi <;> fin_cases i
      all_goals
        first
        | exact absurd hi (by decide)
        | (rw [wgcShapleyPayoff_def, wgcShapleyPayoff_def]
           simp [swapErratumS, swapErratumW, Fin.sum_univ_four]
           norm_num)
  · rw [hswap_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
    · intro k r hkr
      fin_cases k <;> fin_cases r <;> first | exact absurd rfl hkr | decide
    · intro i; fin_cases i <;> decide
    · intro k
      rw [isStableCoalition_iff]
      fin_cases k <;> intro i hi <;> fin_cases i
      all_goals
        first
        | exact absurd hi (by decide)
        | (rw [wgcShapleyPayoff_def, wgcShapleyPayoff_def]
           simp [swapErratumS', swapErratumW, Fin.sum_univ_four]
           norm_num)
  · rw [hdiff, hsrc]
    norm_num

/-! ### LSE Local Optimality and Finite Termination -/

/-- A feasible overlapping community cover `S` is a Local Stability Exploration (LSE) local
optimum if no feasible Add, Remove, or Swap move yields a strictly positive objective gain. -/
structure IsLSELocalOptimum {V : Type*} [Fintype V] [LinearOrder V] {nc : ℕ}
    (W : V → V → ℝ) (p : ℕ) (S : Fin nc → Finset V) : Prop where
  feasible : IsFeasibleCover W p S
  no_add_improve : ∀ (i : V) (k : Fin nc), i ∉ S k →
    IsFeasibleCover W p (addMove S i k) →
    ¬ 0 < coverObjective W (addMove S i k) - coverObjective W S
  no_remove_improve : ∀ (i : V) (k : Fin nc), i ∈ S k →
    IsFeasibleCover W p (removeMove S i k) →
    ¬ 0 < coverObjective W (removeMove S i k) - coverObjective W S
  no_swap_improve : ∀ (i : V) (k : Fin nc) (i' : V) (k' : Fin nc),
    k ≠ k' → i ∈ S k \ S k' → i' ∈ S k' \ S k →
    IsFeasibleCover W p (swapMove S i k i' k') →
    ¬ 0 < coverObjective W (swapMove S i k i' k') - coverObjective W S

theorem isLSELocalOptimum_iff {V : Type*} [Fintype V] [LinearOrder V] {nc : ℕ}
    {W : V → V → ℝ} {p : ℕ} {S : Fin nc → Finset V} :
    IsLSELocalOptimum W p S ↔
      IsFeasibleCover W p S ∧
      (∀ (i : V) (k : Fin nc), i ∉ S k → IsFeasibleCover W p (addMove S i k) →
        ¬ 0 < coverObjective W (addMove S i k) - coverObjective W S) ∧
      (∀ (i : V) (k : Fin nc), i ∈ S k → IsFeasibleCover W p (removeMove S i k) →
        ¬ 0 < coverObjective W (removeMove S i k) - coverObjective W S) ∧
      (∀ (i : V) (k : Fin nc) (i' : V) (k' : Fin nc),
        k ≠ k' → i ∈ S k \ S k' → i' ∈ S k' \ S k →
        IsFeasibleCover W p (swapMove S i k i' k') →
        ¬ 0 < coverObjective W (swapMove S i k i' k') - coverObjective W S) := by
  constructor
  · intro h
    exact ⟨h.feasible, h.no_add_improve, h.no_remove_improve, h.no_swap_improve⟩
  · rintro ⟨hf, ha, hr, hs⟩
    exact ⟨hf, ha, hr, hs⟩

/-- A single strictly improving feasible LSE transition from `S` to `S'` via an Add, Remove, or
Swap move. -/
def IsLSEImprovingStep {V : Type*} [Fintype V] [LinearOrder V] {nc : ℕ}
    (W : V → V → ℝ) (p : ℕ) (S S' : Fin nc → Finset V) : Prop :=
  IsFeasibleCover W p S' ∧
  0 < coverObjective W S' - coverObjective W S ∧
  ((∃ (i : V) (k : Fin nc), i ∉ S k ∧ S' = addMove S i k) ∨
   (∃ (i : V) (k : Fin nc), i ∈ S k ∧ S' = removeMove S i k) ∨
   (∃ (i : V) (k : Fin nc) (i' : V) (k' : Fin nc),
     k ≠ k' ∧ i ∈ S k \ S k' ∧ i' ∈ S k' \ S k ∧ S' = swapMove S i k i' k'))

theorem isLSEImprovingStep_iff {V : Type*} [Fintype V] [LinearOrder V] {nc : ℕ}
    {W : V → V → ℝ} {p : ℕ} {S S' : Fin nc → Finset V} :
    IsLSEImprovingStep W p S S' ↔
      IsFeasibleCover W p S' ∧
      0 < coverObjective W S' - coverObjective W S ∧
      ((∃ (i : V) (k : Fin nc), i ∉ S k ∧ S' = addMove S i k) ∨
       (∃ (i : V) (k : Fin nc), i ∈ S k ∧ S' = removeMove S i k) ∨
       (∃ (i : V) (k : Fin nc) (i' : V) (k' : Fin nc),
         k ≠ k' ∧ i ∈ S k \ S k' ∧ i' ∈ S k' \ S k ∧ S' = swapMove S i k i' k')) := by
  rfl

/-- A feasible cover is an LSE local optimum if and only if no strictly improving feasible LSE
step exists from it. -/
theorem isLSELocalOptimum_iff_not_exists_improvingStep {V : Type*} [Fintype V] [LinearOrder V]
    {nc : ℕ} {W : V → V → ℝ} {p : ℕ} {S : Fin nc → Finset V} :
    IsLSELocalOptimum W p S ↔
      IsFeasibleCover W p S ∧ ¬ ∃ S', IsLSEImprovingStep W p S S' := by
  rw [isLSELocalOptimum_iff]
  constructor
  · rintro ⟨hf, ha, hr, hs⟩
    refine ⟨hf, ?_⟩
    rintro ⟨S', hS'f, hgain, hmove⟩
    rcases hmove with ⟨i, k, hi, rfl⟩ | ⟨i, k, hi, rfl⟩ | ⟨i, k, i', k', hk, hi, hi', rfl⟩
    · exact ha i k hi hS'f hgain
    · exact hr i k hi hS'f hgain
    · exact hs i k i' k' hk hi hi' hS'f hgain
  · rintro ⟨hf, hno⟩
    refine ⟨hf, ?_, ?_, ?_⟩
    · intro i k hi hf' hgain
      exact hno ⟨addMove S i k, hf', hgain, Or.inl ⟨i, k, hi, rfl⟩⟩
    · intro i k hi hf' hgain
      exact hno ⟨removeMove S i k, hf', hgain, Or.inr (Or.inl ⟨i, k, hi, rfl⟩)⟩
    · intro i k i' k' hk hi hi' hf' hgain
      exact hno ⟨swapMove S i k i' k', hf', hgain,
        Or.inr (Or.inr ⟨i, k, i', k', hk, hi, hi', rfl⟩)⟩

private def betterCoverCount {V : Type*} [Fintype V] [LinearOrder V] {nc : ℕ}
    (W : V → V → ℝ) (p : ℕ) (S : Fin nc → Finset V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun T : Fin nc → Finset V ↦
    IsFeasibleCover W p T ∧ coverObjective W S < coverObjective W T)).card

private theorem betterCoverCount_lt_of_improvingStep {V : Type*} [Fintype V] [LinearOrder V]
    {nc : ℕ} {W : V → V → ℝ} {p : ℕ} {S S' : Fin nc → Finset V}
    (hstep : IsLSEImprovingStep W p S S') :
    betterCoverCount W p S' < betterCoverCount W p S := by
  classical
  rcases hstep with ⟨hS'f, hgain, _⟩
  have hlt : coverObjective W S < coverObjective W S' := sub_pos.mp hgain
  unfold betterCoverCount
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨S', ?_, ?_⟩
    · simp [hS'f, hlt]
    · simp
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    exact ⟨hT.1, lt_trans hlt hT.2⟩

/-- Strictly improving feasible LSE moves are well-founded (no infinite improving sequence can
exist on a finite vertex set). -/
theorem lseImprovingStep_wf {V : Type*} [Fintype V] [LinearOrder V] {nc : ℕ}
    (W : V → V → ℝ) (p : ℕ) :
    WellFounded (fun S' S : Fin nc → Finset V ↦ IsLSEImprovingStep W p S S') := by
  refine Subrelation.wf (r := InvImage (· < ·) (betterCoverCount W p)) ?_
    (InvImage.wf (betterCoverCount W p) wellFounded_lt)
  intro S' S h
  exact betterCoverCount_lt_of_improvingStep h

/-- Starting from any feasible cover `S₀`, iterating strictly improving feasible LSE moves reaches
an LSE local optimum in finitely many steps with nondecreasing objective value. -/
theorem exists_lseLocalOptimum_reachable {V : Type*} [Fintype V] [LinearOrder V] {nc : ℕ}
    (W : V → V → ℝ) (p : ℕ) {S₀ : Fin nc → Finset V} (hS₀ : IsFeasibleCover W p S₀) :
    ∃ (n : ℕ) (seq : Fin (n + 1) → Fin nc → Finset V),
      seq 0 = S₀ ∧
      (∀ t : Fin n, IsLSEImprovingStep W p (seq t.castSucc) (seq t.succ)) ∧
      IsLSELocalOptimum W p (seq (Fin.last n)) ∧
      coverObjective W S₀ ≤ coverObjective W (seq (Fin.last n)) := by
  have hmain : ∀ m : ℕ, ∀ S : Fin nc → Finset V,
      betterCoverCount W p S = m → IsFeasibleCover W p S →
      ∃ (n : ℕ) (seq : Fin (n + 1) → Fin nc → Finset V),
        seq 0 = S ∧
        (∀ t : Fin n, IsLSEImprovingStep W p (seq t.castSucc) (seq t.succ)) ∧
        IsLSELocalOptimum W p (seq (Fin.last n)) ∧
        coverObjective W S ≤ coverObjective W (seq (Fin.last n)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro S hm hSf
      by_cases hex : ∃ S', IsLSEImprovingStep W p S S'
      · rcases hex with ⟨S', hstep⟩
        have hlt : betterCoverCount W p S' < m := by
          rw [← hm]
          exact betterCoverCount_lt_of_improvingStep hstep
        obtain ⟨n, seq, h0, hsteps, hopt, hle⟩ := ih (betterCoverCount W p S') hlt S' rfl hstep.1
        refine ⟨n + 1, Fin.cons S seq, rfl, ?_, ?_, ?_⟩
        · intro t
          refine Fin.cases ?_ ?_ t
          · simpa [h0] using hstep
          · intro t'
            simpa using hsteps t'
        · simpa using hopt
        · have hgain : coverObjective W S ≤ coverObjective W S' :=
            le_of_lt (sub_pos.mp hstep.2.1)
          simpa using le_trans hgain hle
      · refine ⟨0, fun _ ↦ S, rfl, fun t ↦ Fin.elim0 t, ?_, le_rfl⟩
        exact isLSELocalOptimum_iff_not_exists_improvingStep.mpr ⟨hSf, hex⟩
  exact hmain (betterCoverCount W p S₀) S₀ rfl hS₀

/-- Finite termination of Local Stability Exploration: starting from any feasible cover `S₀`,
there exists an LSE local optimum `S` with `coverObjective W S₀ ≤ coverObjective W S`. -/
theorem exists_lseLocalOptimum_of_feasible {V : Type*} [Fintype V] [LinearOrder V] {nc : ℕ}
    (W : V → V → ℝ) (p : ℕ) {S₀ : Fin nc → Finset V} (hS₀ : IsFeasibleCover W p S₀) :
    ∃ S : Fin nc → Finset V,
      IsLSELocalOptimum W p S ∧ coverObjective W S₀ ≤ coverObjective W S := by
  obtain ⟨n, seq, _, _, hopt, hle⟩ := exists_lseLocalOptimum_reachable W p hS₀
  exact ⟨seq (Fin.last n), hopt, hle⟩

end

end

end Papers.arxiv_2301_10580
