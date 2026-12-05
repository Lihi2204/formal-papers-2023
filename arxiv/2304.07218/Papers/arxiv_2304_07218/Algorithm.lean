module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Supreeth Mysore Venkatesh, Antonio
   Macaluso, Matthias Klusch, "QuACS: Variational Quantum Algorithm for Coalition Structure
   Generation in Induced Subgraph Games", arXiv:2304.07218, https://arxiv.org/abs/2304.07218.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07218.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# The QuACS Algorithm, Split Trees, and Anytime / Termination Invariants

This module formalizes Algorithm 1 (`alg:cap`, `main.tex:219–238`), the termination condition
Eq. `(2)` (`main.tex:205–208`), the anytime partition invariant (Section 5, `main.tex:357`), and
the superadditive best case (`main.tex:200, 304`) of Venkatesh, Macaluso, and Klusch
(`arXiv:2304.07218`).

## Main definitions

* `Papers.arxiv_2304_07218.SplitOracle` and `IsExactMinCutOracle`: candidate bipartition oracle
  (modeling either QAOA in $\mathrm{QuACS}_q$ or exact classical min-cut in $\mathrm{QuACS}_c$).
* `Papers.arxiv_2304_07218.SplitTree`: binary split tree recording a top-down recursive
  execution of QuACS, together with `root`, `leaves`, `queriedCoalitions`, and `IsValid`.
* `Papers.arxiv_2304_07218.quacsTree` and `quacsCoalitionStructure`: well-founded recursive
  specification of QuACS producing a `CoalitionStructure A`.
* `Papers.arxiv_2304_07218.QuacsState`, `quacsInit`, and `quacsStep`: literal iterative
  worklist formalization of Algorithm 1 (`main.tex:219–238`).

## Main results

* `Papers.arxiv_2304_07218.quacsTree_isValid`: every QuACS execution yields a valid binary split
  tree partitioning its root coalition into pairwise disjoint nonempty leaves.
* `Papers.arxiv_2304_07218.quacsTree_welfare_ge_root`: social welfare never decreases from the
  initial grand coalition.
* `Papers.arxiv_2304_07218.quacsTree_termination_eq2`: with an exact min-cut oracle, every
  coalition `S` in the returned coalition structure satisfies Eq. `(2)`:
  `v(S) > v(C) + v(S \ C)` for every proper bipartition `C` of `S` (`main.tex:206`).
* `Papers.arxiv_2304_07218.QuacsState.step_isValid` and `QuacsState.step_welfare_mono`: anytime
  valid-partition and welfare-monotonicity invariants of Algorithm 1 (`main.tex:249, 357`).
* `Papers.arxiv_2304_07218.QuacsState.iterate_step_terminates_eq_quacsTree`: iterative
  Algorithm 1 terminates with the exact same coalition structure as `quacsTree`.
* `Papers.arxiv_2304_07218.quacsTree_of_pos_cuts` and
  `Papers.arxiv_2304_07218.quacsCoalitionStructure_optimal_of_hasNonnegEdges`: best-case
  single-step termination and global optimality on superadditive ISGs (`main.tex:200, 304`).
-/

public section

namespace Papers.arxiv_2304_07218

open Cslib.GameTheory Cslib.WeightedCut

/-! ### Split Oracles -/

/-- A **bipartition oracle** proposes, for any coalition `S`, a candidate subset `C ⊆ S`
(decoded from the QAOA measurement bitstring in $\mathrm{QuACS}_q$ or from an exact min-cut
solver in $\mathrm{QuACS}_c$; `main.tex:226–228, 320`). -/
abbrev SplitOracle (A : Type*) := Finset A → Finset A

/-- An oracle is an **exact min-cut (optimal bipartition) oracle** for `G` if on every coalition
`S` of size at least `2` it returns a minimum cut (equivalently, an optimal bipartition) of `S`. -/
def IsExactMinCutOracle {A : Type*} [DecidableEq A] (G : InducedSubgraphGame A)
    (oracle : SplitOracle A) : Prop :=
  ∀ S : Finset A, 2 ≤ S.card → G.IsMinCut S (oracle S)

theorem isExactMinCutOracle_iff {A : Type*} [DecidableEq A] {G : InducedSubgraphGame A}
    {oracle : SplitOracle A} :
    IsExactMinCutOracle G oracle ↔ ∀ S : Finset A, 2 ≤ S.card → G.IsMinCut S (oracle S) :=
  Iff.rfl

theorem IsExactMinCutOracle.isMinCut {A : Type*} [DecidableEq A] {G : InducedSubgraphGame A}
    {oracle : SplitOracle A} (h : IsExactMinCutOracle G oracle) {S : Finset A}
    (hS : 2 ≤ S.card) : G.IsMinCut S (oracle S) :=
  h S hS

/-- Every induced subgraph game admits an exact min-cut oracle. -/
theorem exists_isExactMinCutOracle {A : Type*} [DecidableEq A] (G : InducedSubgraphGame A) :
    ∃ oracle : SplitOracle A, IsExactMinCutOracle G oracle := by
  classical
  refine ⟨fun S => if h : 2 ≤ S.card then (G.exists_isMinCut h).choose else ∅, fun S hS => ?_⟩
  simp only [hS, ↓reduceDIte]
  exact (G.exists_isMinCut hS).choose_spec

/-! ### Binary Split Trees -/

/-- A **binary split tree** recording the top-down recursive bipartitions performed by QuACS
(`main.tex:198–236`). -/
inductive SplitTree (A : Type*)
  /-- A coalition not split further (either size `1` or rejected by the split test). -/
  | leaf (S : Finset A) : SplitTree A
  /-- A coalition `S` split into two subtrees for `C` and `S \ C`. -/
  | split (S : Finset A) (left right : SplitTree A) : SplitTree A

namespace SplitTree

variable {A : Type*}

/-- The coalition at the root of a split tree. -/
def root : SplitTree A → Finset A
  | .leaf S => S
  | .split S _ _ => S

@[simp]
theorem root_leaf (S : Finset A) : (leaf S).root = S := by rfl

@[simp]
theorem root_split (S : Finset A) (l r : SplitTree A) : (split S l r).root = S := by rfl

/-- The finite set of leaf coalitions produced by a split tree. -/
def leaves [DecidableEq A] : SplitTree A → Finset (Finset A)
  | .leaf S => {S}
  | .split _ l r => l.leaves ∪ r.leaves

@[simp]
theorem leaves_leaf [DecidableEq A] (S : Finset A) : (leaf S).leaves = {S} := by rfl

@[simp]
theorem leaves_split [DecidableEq A] (S : Finset A) (l r : SplitTree A) :
    (split S l r).leaves = l.leaves ∪ r.leaves := by rfl

/-- Exact list of coalitions of size `≥ 2` on which the min-cut / QAOA subroutine is invoked
during the execution recorded by the tree. -/
def queriedCoalitions : SplitTree A → List (Finset A)
  | .leaf S => if 2 ≤ S.card then [S] else []
  | .split S l r => S :: (l.queriedCoalitions ++ r.queriedCoalitions)

@[simp]
theorem queriedCoalitions_leaf (S : Finset A) :
    (leaf S).queriedCoalitions = if 2 ≤ S.card then [S] else [] := by rfl

@[simp]
theorem queriedCoalitions_split (S : Finset A) (l r : SplitTree A) :
    (split S l r).queriedCoalitions = S :: (l.queriedCoalitions ++ r.queriedCoalitions) := by rfl

/-- Structural validity of a binary split tree: every leaf is nonempty, and every internal split
partitions its root `S` into two nonempty disjoint child roots `l.root` and `r.root`. -/
def IsValid [DecidableEq A] : SplitTree A → Prop
  | .leaf S => S.Nonempty
  | .split S l r =>
      l.IsValid ∧ r.IsValid ∧ Disjoint l.root r.root ∧ l.root ∪ r.root = S

theorem isValid_leaf_iff [DecidableEq A] {S : Finset A} :
    (leaf S).IsValid ↔ S.Nonempty :=
  Iff.rfl

theorem isValid_split_iff [DecidableEq A] {S : Finset A} {l r : SplitTree A} :
    (split S l r).IsValid ↔
      l.IsValid ∧ r.IsValid ∧ Disjoint l.root r.root ∧ l.root ∪ r.root = S :=
  Iff.rfl

theorem IsValid.root_nonempty [DecidableEq A] {t : SplitTree A} (ht : t.IsValid) :
    t.root.Nonempty := by
  cases t with
  | leaf S => exact ht
  | split S l r =>
    rcases ht with ⟨hl, _, _, hunion⟩
    rw [← hunion]
    exact hl.root_nonempty.mono Finset.subset_union_left

theorem IsValid.mem_leaves_nonempty [DecidableEq A] {t : SplitTree A} (ht : t.IsValid)
    {C : Finset A} (hC : C ∈ t.leaves) : C.Nonempty := by
  induction t with
  | leaf S =>
    simp only [leaves_leaf, Finset.mem_singleton] at hC
    exact hC ▸ ht
  | split S l r ihl ihr =>
    rcases ht with ⟨hl, hr, _, _⟩
    simp only [leaves_split, Finset.mem_union] at hC
    rcases hC with h | h
    · exact ihl hl h
    · exact ihr hr h

theorem IsValid.biUnion_leaves [DecidableEq A] {t : SplitTree A} (ht : t.IsValid) :
    t.leaves.biUnion id = t.root := by
  induction t with
  | leaf S => simp
  | split S l r ihl ihr =>
    rcases ht with ⟨hl, hr, _, hunion⟩
    ext a
    simp only [leaves_split, root_split, Finset.mem_biUnion, Finset.mem_union, id_eq]
    constructor
    · rintro ⟨C, hCl | hCr, ha⟩
      · have h1 : a ∈ l.root := by
          rw [← ihl hl]; exact Finset.mem_biUnion.2 ⟨C, hCl, ha⟩
        exact hunion ▸ Finset.mem_union_left _ h1
      · have h2 : a ∈ r.root := by
          rw [← ihr hr]; exact Finset.mem_biUnion.2 ⟨C, hCr, ha⟩
        exact hunion ▸ Finset.mem_union_right _ h2
    · intro ha
      rw [← hunion, Finset.mem_union] at ha
      rcases ha with hal | har
      · rw [← ihl hl, Finset.mem_biUnion] at hal
        obtain ⟨C, hC, haC⟩ := hal
        exact ⟨C, Or.inl hC, haC⟩
      · rw [← ihr hr, Finset.mem_biUnion] at har
        obtain ⟨C, hC, haC⟩ := har
        exact ⟨C, Or.inr hC, haC⟩

theorem IsValid.subset_root_of_mem_leaves [DecidableEq A] {t : SplitTree A} (ht : t.IsValid)
    {C : Finset A} (hC : C ∈ t.leaves) : C ⊆ t.root := by
  rw [← ht.biUnion_leaves]
  exact Finset.subset_biUnion_of_mem id hC

theorem IsValid.disjoint_leaves [DecidableEq A] {S : Finset A} {l r : SplitTree A}
    (ht : (split S l r).IsValid) : Disjoint l.leaves r.leaves := by
  rcases ht with ⟨hl, hr, hdisj, _⟩
  rw [Finset.disjoint_left]
  intro C hCl hCr
  have hne : C.Nonempty := hl.mem_leaves_nonempty hCl
  obtain ⟨a, ha⟩ := hne
  have hal : a ∈ l.root := hl.subset_root_of_mem_leaves hCl ha
  have har : a ∈ r.root := hr.subset_root_of_mem_leaves hCr ha
  exact Finset.disjoint_left.1 hdisj hal har

theorem IsValid.pairwiseDisjoint_leaves [DecidableEq A] {t : SplitTree A} (ht : t.IsValid) :
    (t.leaves : Set (Finset A)).PairwiseDisjoint id := by
  induction t with
  | leaf S =>
    simp
  | split S l r ihl ihr =>
    rcases ht with ⟨hl, hr, hdisj, _⟩
    intro C₁ hC₁ C₂ hC₂ hne
    simp only [Finset.mem_coe, leaves_split, Finset.mem_union] at hC₁ hC₂
    rcases hC₁ with h1 | h1 <;> rcases hC₂ with h2 | h2
    · exact ihl hl h1 h2 hne
    · exact hdisj.mono (hl.subset_root_of_mem_leaves h1) (hr.subset_root_of_mem_leaves h2)
    · exact hdisj.symm.mono (hr.subset_root_of_mem_leaves h1) (hl.subset_root_of_mem_leaves h2)
    · exact ihr hr h1 h2 hne

theorem IsValid.mem_queried_subset_root [DecidableEq A] {t : SplitTree A} (ht : t.IsValid)
    {Q : Finset A} (hQ : Q ∈ t.queriedCoalitions) : Q ⊆ t.root := by
  induction t with
  | leaf S =>
    simp only [queriedCoalitions_leaf] at hQ
    split_ifs at hQ
    · simp only [List.mem_singleton] at hQ
      exact hQ ▸ Finset.Subset.rfl
    · simp at hQ
  | split S l r ihl ihr =>
    rcases ht with ⟨hl, hr, _, hunion⟩
    simp only [queriedCoalitions_split, List.mem_cons, List.mem_append] at hQ
    rcases hQ with rfl | hQl | hQr
    · exact Finset.Subset.rfl
    · exact (ihl hl hQl).trans (hunion ▸ Finset.subset_union_left)
    · exact (ihr hr hQr).trans (hunion ▸ Finset.subset_union_right)

theorem IsValid.mem_queried_card_ge_two [DecidableEq A] {t : SplitTree A} (ht : t.IsValid)
    {Q : Finset A} (hQ : Q ∈ t.queriedCoalitions) : 2 ≤ Q.card := by
  induction t with
  | leaf S =>
    simp only [queriedCoalitions_leaf] at hQ
    split_ifs at hQ with h
    · simp only [List.mem_singleton] at hQ
      exact hQ ▸ h
    · simp at hQ
  | split S l r ihl ihr =>
    rcases ht with ⟨hl, hr, hdisj, hunion⟩
    simp only [queriedCoalitions_split, List.mem_cons, List.mem_append] at hQ
    rcases hQ with rfl | hQl | hQr
    · have hlpos : 1 ≤ l.root.card := Finset.card_pos.2 hl.root_nonempty
      have hrpos : 1 ≤ r.root.card := Finset.card_pos.2 hr.root_nonempty
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
      omega
    · exact ihl hl hQl
    · exact ihr hr hQr

/-- Every valid split tree whose root is `Finset.univ` induces a canonical `CoalitionStructure A`
(`Finpartition Finset.univ`). -/
def toCoalitionStructure {A : Type*} [Fintype A] [DecidableEq A]
    (t : SplitTree A) (ht : t.IsValid) (hroot : t.root = Finset.univ) :
    CoalitionStructure A where
  parts := t.leaves
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.2 ht.pairwiseDisjoint_leaves
  sup_parts := by
    ext a
    rw [Finset.mem_sup, ← hroot, ← ht.biUnion_leaves, Finset.mem_biUnion]
  bot_notMem := fun h => (ht.mem_leaves_nonempty h).ne_empty rfl

@[simp]
theorem toCoalitionStructure_parts {A : Type*} [Fintype A] [DecidableEq A]
    (t : SplitTree A) (ht : t.IsValid) (hroot : t.root = Finset.univ) :
    (t.toCoalitionStructure ht hroot).parts = t.leaves := by
  rfl

end SplitTree

/-! ### Recursive Formalization of QuACS (`quacsTree`) -/

/-- Classical Boolean decision for whether QuACS accepts splitting coalition `S` into
`(C, S \ C)` (`main.tex:229`). -/
private noncomputable def decideShouldSplit {A : Type*} [DecidableEq A]
    (G : InducedSubgraphGame A) (S C : Finset A) : Bool :=
  @decide (InducedSubgraphGame.IsProperSplit S C ∧
    G.coalitionValue S ≤ G.coalitionValue C + G.coalitionValue (S \ C))
    (Classical.propDecidable _)

private theorem decideShouldSplit_eq_true {A : Type*} [DecidableEq A]
    (G : InducedSubgraphGame A) (S C : Finset A) :
    decideShouldSplit G S C = true ↔
      InducedSubgraphGame.IsProperSplit S C ∧
        G.coalitionValue S ≤ G.coalitionValue C + G.coalitionValue (S \ C) :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Recursive top-down execution tree of QuACS (`main.tex:198–238`, Algorithm 1) on a starting
coalition `S` with split oracle `oracle`. At each coalition `S` with `|S| ≥ 2`, if `C = oracle S`
is a proper bipartition satisfying `v(C) + v(S \ C) ≥ v(S)` (`main.tex:229`), `S` is split into
`C` and `S \ C`; otherwise `S` becomes a leaf of `CS*`. -/
noncomputable def quacsTree {A : Type*} [DecidableEq A] (G : InducedSubgraphGame A)
    (oracle : SplitOracle A) (S : Finset A) : SplitTree A :=
  if 2 ≤ S.card then
    if _hsplit : decideShouldSplit G S (oracle S) = true then
      .split S (quacsTree G oracle (oracle S)) (quacsTree G oracle (S \ oracle S))
    else
      .leaf S
  else
    .leaf S
termination_by S.card
decreasing_by
  · exact Finset.card_lt_card
      ((decideShouldSplit_eq_true G S (oracle S)).1 _hsplit).1.ssubset
  · exact Finset.card_lt_card
      (InducedSubgraphGame.isProperSplit_sdiff
        ((decideShouldSplit_eq_true G S (oracle S)).1 _hsplit).1).ssubset

@[simp]
theorem quacsTree_root {A : Type*} [DecidableEq A] (G : InducedSubgraphGame A)
    (oracle : SplitOracle A) (S : Finset A) :
    (quacsTree G oracle S).root = S := by
  unfold quacsTree
  split_ifs <;> rfl

theorem quacsTree_of_card_lt_two {A : Type*} [DecidableEq A] (G : InducedSubgraphGame A)
    (oracle : SplitOracle A) {S : Finset A} (h : S.card < 2) :
    quacsTree G oracle S = .leaf S := by
  unfold quacsTree
  have hnot : ¬(2 ≤ S.card) := by omega
  simp [hnot]

theorem quacsTree_root_mem_queried {A : Type*} [DecidableEq A] (G : InducedSubgraphGame A)
    (oracle : SplitOracle A) {S : Finset A} (h : 2 ≤ S.card) :
    S ∈ (quacsTree G oracle S).queriedCoalitions := by
  rw [quacsTree]
  simp only [h, ↓reduceIte]
  split_ifs
  · exact List.mem_cons_self
  · simp [h]

theorem quacsTree_split_eq {A : Type*} [DecidableEq A] (G : InducedSubgraphGame A)
    (oracle : SplitOracle A) {S : Finset A}
    (hprop : InducedSubgraphGame.IsProperSplit S (oracle S))
    (hval : G.coalitionValue S ≤
      G.coalitionValue (oracle S) + G.coalitionValue (S \ oracle S)) :
    quacsTree G oracle S =
      .split S (quacsTree G oracle (oracle S)) (quacsTree G oracle (S \ oracle S)) := by
  have hcard : 2 ≤ S.card := InducedSubgraphGame.exists_isProperSplit_iff.1 ⟨oracle S, hprop⟩
  have hsplit : decideShouldSplit G S (oracle S) = true :=
    (decideShouldSplit_eq_true G S (oracle S)).2 ⟨hprop, hval⟩
  rw [quacsTree]
  simp only [hcard, hsplit, ↓reduceIte, ↓reduceDIte]

theorem quacsTree_leaf_eq {A : Type*} [DecidableEq A] (G : InducedSubgraphGame A)
    (oracle : SplitOracle A) {S : Finset A}
    (hfail : ¬(InducedSubgraphGame.IsProperSplit S (oracle S) ∧
      G.coalitionValue S ≤
        G.coalitionValue (oracle S) + G.coalitionValue (S \ oracle S))) :
    quacsTree G oracle S = .leaf S := by
  have hnot : ¬(decideShouldSplit G S (oracle S) = true) := fun h =>
    hfail ((decideShouldSplit_eq_true G S (oracle S)).1 h)
  rw [quacsTree]
  by_cases h1 : 2 ≤ S.card
  · simp [h1, hnot]
  · simp [h1]

/-- Every QuACS execution on a nonempty coalition `S` produces a structurally valid split tree. -/
theorem quacsTree_isValid {A : Type*} [DecidableEq A] (G : InducedSubgraphGame A)
    (oracle : SplitOracle A) {S : Finset A} (hS : S.Nonempty) :
    (quacsTree G oracle S).IsValid := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    unfold quacsTree
    split_ifs with hcard hsplit
    · rcases (decideShouldSplit_eq_true G S (oracle S)).1 hsplit with ⟨hp, _⟩
      have hC_ne : (oracle S).Nonempty := hp.nonempty
      have hSC_ne : (S \ oracle S).Nonempty :=
        (InducedSubgraphGame.isProperSplit_sdiff hp).nonempty
      have hC_lt : (oracle S).card < k := hn ▸ Finset.card_lt_card hp.ssubset
      have hSC_lt : (S \ oracle S).card < k :=
        hn ▸ Finset.card_lt_card (InducedSubgraphGame.isProperSplit_sdiff hp).ssubset
      refine ⟨ih _ hC_lt hC_ne rfl, ih _ hSC_lt hSC_ne rfl, ?_, ?_⟩
      · rw [quacsTree_root, quacsTree_root]
        exact disjoint_sdiff_self_right
      · rw [quacsTree_root, quacsTree_root]
        exact Finset.union_sdiff_of_subset hp.subset
    · exact hS
    · exact hS

/-- Coalition structure `CS*` returned by QuACS on a nonempty finite agent set `A`. -/
noncomputable def quacsCoalitionStructure {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (G : InducedSubgraphGame A) (oracle : SplitOracle A) : CoalitionStructure A :=
  (quacsTree G oracle Finset.univ).toCoalitionStructure
    (quacsTree_isValid G oracle Finset.univ_nonempty)
    (quacsTree_root G oracle Finset.univ)

@[simp]
theorem quacsCoalitionStructure_parts {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (G : InducedSubgraphGame A) (oracle : SplitOracle A) :
    (quacsCoalitionStructure G oracle).parts = (quacsTree G oracle Finset.univ).leaves := by
  rfl

/-- **Welfare monotonicity**: the total value of the leaves produced by `quacsTree G oracle S` is
always at least `v(S)` (`main.tex:249`). -/
theorem quacsTree_welfare_ge_root {A : Type*} [DecidableEq A] (G : InducedSubgraphGame A)
    (oracle : SplitOracle A) {S : Finset A} (hS : S.Nonempty) :
    G.coalitionValue S ≤ ∑ C ∈ (quacsTree G oracle S).leaves, G.coalitionValue C := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    by_cases hcond :
        InducedSubgraphGame.IsProperSplit S (oracle S) ∧
          G.coalitionValue S ≤
            G.coalitionValue (oracle S) + G.coalitionValue (S \ oracle S)
    · rcases hcond with ⟨hp, hval⟩
      rw [quacsTree_split_eq G oracle hp hval, SplitTree.leaves_split]
      have hvalid := quacsTree_isValid G oracle hS
      rw [quacsTree_split_eq G oracle hp hval] at hvalid
      rw [Finset.sum_union hvalid.disjoint_leaves]
      have h1 := ih (oracle S).card (hn ▸ Finset.card_lt_card hp.ssubset) hp.nonempty rfl
      have h2 := ih (S \ oracle S).card
        (hn ▸ Finset.card_lt_card (InducedSubgraphGame.isProperSplit_sdiff hp).ssubset)
        (InducedSubgraphGame.isProperSplit_sdiff hp).nonempty rfl
      linarith
    · rw [quacsTree_leaf_eq G oracle hcond, SplitTree.leaves_leaf, Finset.sum_singleton]

theorem socialWelfare_quacsCoalitionStructure_ge_grand {A : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] (G : InducedSubgraphGame A) (oracle : SplitOracle A) :
    G.coalitionValue Finset.univ ≤
      socialWelfare G.toCooperativeGame (quacsCoalitionStructure G oracle) := by
  rw [socialWelfare_eq, quacsCoalitionStructure_parts]
  exact quacsTree_welfare_ge_root G oracle Finset.univ_nonempty

/-- **Termination condition (Eq. (2), `main.tex:206`)**: when QuACS uses an exact min-cut
(optimal bipartition) oracle, every coalition `S` in the returned coalition structure `CS*`
satisfies `v(S) > v(C) + v(S \ C)` for every proper bipartition `(C, S \ C)` of `S`. -/
theorem quacsTree_termination_eq2 {A : Type*} [DecidableEq A] (G : InducedSubgraphGame A)
    {oracle : SplitOracle A} (horacle : IsExactMinCutOracle G oracle)
    {S₀ : Finset A} {S : Finset A} (hS : S ∈ (quacsTree G oracle S₀).leaves) :
    ∀ C : Finset A, InducedSubgraphGame.IsProperSplit S C →
      G.coalitionValue C + G.coalitionValue (S \ C) < G.coalitionValue S := by
  induction hn : S₀.card using Nat.strong_induction_on generalizing S₀ with
  | ind k ih =>
    by_cases hcond :
        InducedSubgraphGame.IsProperSplit S₀ (oracle S₀) ∧
          G.coalitionValue S₀ ≤
            G.coalitionValue (oracle S₀) + G.coalitionValue (S₀ \ oracle S₀)
    · rcases hcond with ⟨hp, hval⟩
      rw [quacsTree_split_eq G oracle hp hval, SplitTree.leaves_split, Finset.mem_union] at hS
      rcases hS with h1 | h2
      · exact ih (oracle S₀).card (hn ▸ Finset.card_lt_card hp.ssubset) h1 rfl
      · exact ih (S₀ \ oracle S₀).card
          (hn ▸ Finset.card_lt_card (InducedSubgraphGame.isProperSplit_sdiff hp).ssubset) h2 rfl
    · rw [quacsTree_leaf_eq G oracle hcond, SplitTree.leaves_leaf, Finset.mem_singleton] at hS
      subst hS
      intro C hC
      have hcard : 2 ≤ S.card := InducedSubgraphGame.exists_isProperSplit_iff.1 ⟨C, hC⟩
      have hopt : G.IsOptimalSplit S (oracle S) :=
        (G.isOptimalSplit_iff_isMinCut S (oracle S)).2 (horacle.isMinCut hcard)
      have hstrict :
          G.coalitionValue (oracle S) + G.coalitionValue (S \ oracle S) <
            G.coalitionValue S := by
        by_contra hge
        push Not at hge
        exact hcond ⟨hopt.isProperSplit, hge⟩
      exact lt_of_le_of_lt (hopt.le hC) hstrict

/-- **Multi-way local optimality at termination**: with an exact min-cut oracle, no coalition `S`
in the returned coalition structure `CS*` can be further subdivided into *any* number of parts
(`Finpartition S`) to strictly improve its value. -/
theorem quacsTree_leaves_locally_optimal {A : Type*} [DecidableEq A] (G : InducedSubgraphGame A)
    {oracle : SplitOracle A} (horacle : IsExactMinCutOracle G oracle)
    {S₀ S : Finset A} (hS : S ∈ (quacsTree G oracle S₀).leaves) (P : Finpartition S) :
    ∑ C ∈ P.parts, G.coalitionValue C ≤ G.coalitionValue S := by
  have hcut_nonneg : ∀ C ∈ P.parts, 0 ≤ G.splitCutWeight S C := by
    intro C hC
    have hCS : C ⊆ S := P.le hC
    by_cases heq : C = S
    · subst heq; simp [InducedSubgraphGame.splitCutWeight_self]
    · have hprop : InducedSubgraphGame.IsProperSplit S C :=
        InducedSubgraphGame.isProperSplit_iff.2
          ⟨P.nonempty_of_mem_parts hC, Finset.ssubset_iff_subset_ne.2 ⟨hCS, heq⟩⟩
      have hlt := quacsTree_termination_eq2 G horacle hS C hprop
      have hneg := (G.val_split_eq_sub_splitCutWeight hCS) ▸ hlt
      linarith
  have hgap :
      G.coalitionValue S - ∑ C ∈ P.parts, G.coalitionValue C =
        (1 / 2 : ℝ) * ∑ C ∈ P.parts, G.splitCutWeight S C := by
    have hsum_part : ∀ (f : A → ℝ), ∑ i ∈ S, f i = ∑ C ∈ P.parts, ∑ i ∈ C, f i := fun f => by
      have hbi := Finset.sum_biUnion (s := P.parts) (t := id) (f := f)
        P.supIndep.pairwiseDisjoint
      rw [P.biUnion_parts] at hbi
      exact hbi
    have hdiag : ∑ i ∈ S, G.weight i i = ∑ C ∈ P.parts, ∑ i ∈ C, G.weight i i :=
      hsum_part (fun i => G.weight i i)
    have hpair :
        ∑ i ∈ S, ∑ j ∈ S, G.weight i j =
          (∑ C ∈ P.parts, ∑ i ∈ C, ∑ j ∈ C, G.weight i j) +
            ∑ C ∈ P.parts, G.splitCutWeight S C := by
      calc
        ∑ i ∈ S, ∑ j ∈ S, G.weight i j
            = ∑ C ∈ P.parts, ∑ i ∈ C, ∑ j ∈ S, G.weight i j :=
              hsum_part (fun i => ∑ j ∈ S, G.weight i j)
        _ = ∑ C ∈ P.parts,
              ((∑ i ∈ C, ∑ j ∈ C, G.weight i j) + G.splitCutWeight S C) := by
              refine Finset.sum_congr rfl fun C hC => ?_
              rw [InducedSubgraphGame.splitCutWeight_eq, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_union disjoint_sdiff_self_right,
                Finset.union_sdiff_of_subset (P.le hC)]
        _ = (∑ C ∈ P.parts, ∑ i ∈ C, ∑ j ∈ C, G.weight i j) +
              ∑ C ∈ P.parts, G.splitCutWeight S C := Finset.sum_add_distrib
    have hsw :
        ∑ C ∈ P.parts, G.coalitionValue C =
          (1 / 2 : ℝ) * ((∑ C ∈ P.parts, ∑ i ∈ C, ∑ j ∈ C, G.weight i j) +
            ∑ C ∈ P.parts, ∑ i ∈ C, G.weight i i) := by
      simp only [InducedSubgraphGame.coalitionValue_eq, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [InducedSubgraphGame.coalitionValue_eq, hdiag, hpair, hsw]
    ring
  have hsum_nonneg : 0 ≤ ∑ C ∈ P.parts, G.splitCutWeight S C :=
    Finset.sum_nonneg hcut_nonneg
  linarith

/-! ### Best-Case and Superadditive Optimality (`main.tex:200, 304`) -/

/-- **Best case (`main.tex:200, 304`)**: when every proper bipartition of `Finset.univ` has
strictly positive cut weight, QuACS terminates at the root without splitting, returning the grand
coalition (which is globally optimal) after at most `1` oracle query. -/
theorem quacsTree_of_pos_cuts {A : Type*} [Fintype A] [DecidableEq A]
    (G : InducedSubgraphGame A) (oracle : SplitOracle A)
    (hpos : ∀ C : Finset A, IsNonTrivialCut C → 0 < cutWeight G.weight C) :
    quacsTree G oracle Finset.univ = .leaf Finset.univ := by
  refine quacsTree_leaf_eq G oracle ?_
  rintro ⟨hprop, hval⟩
  have hnt : IsNonTrivialCut (oracle Finset.univ) :=
    (InducedSubgraphGame.isProperSplit_univ_iff_isNonTrivialCut _).1 hprop
  have hcut : 0 < cutWeight G.weight (oracle Finset.univ) := hpos (oracle Finset.univ) hnt
  have hle := (G.val_le_val_split_iff_splitCutWeight_nonpos (Finset.subset_univ _)).1 hval
  rw [G.splitCutWeight_univ] at hle
  linarith

/-- On any superadditive ISG (`HasNonnegEdges`, i.e., `w_{ij} ≥ 0` for all `i ≠ j`), QuACS always
returns a globally optimal coalition structure achieving `v(Finset.univ)` (`main.tex:200`). -/
theorem quacsCoalitionStructure_optimal_of_hasNonnegEdges {A : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] {G : InducedSubgraphGame A} (hG : G.HasNonnegEdges)
    (oracle : SplitOracle A) :
    IsOptimalCoalitionStructure G.toCooperativeGame (quacsCoalitionStructure G oracle) := by
  have hopt := G.isOptimal_grandCoalition_of_hasNonnegEdges hG
  have hge := socialWelfare_quacsCoalitionStructure_ge_grand G oracle
  have hle := hopt.le (quacsCoalitionStructure G oracle)
  rw [socialWelfare_grandCoalition] at hle
  rw [isOptimalCoalitionStructure_iff]
  intro cs'
  have hle' := hopt.le cs'
  rw [socialWelfare_grandCoalition] at hle'
  linarith

/-! ### Iterative Worklist Formalization of Algorithm 1 (`main.tex:219–238`) -/

/-- Execution state of Algorithm 1 (`main.tex:219–238`): `explored` holds coalitions whose splits
have already been checked and rejected (or singletons), while `unexplored` holds coalitions still
queued for exploration. -/
@[ext]
structure QuacsState (A : Type*) where
  /-- Coalitions already explored and retained in `CS*`. -/
  explored : Finset (Finset A)
  /-- Coalitions in `CS*` awaiting exploration. -/
  unexplored : List (Finset A)

namespace QuacsState

variable {A : Type*}

/-- Initial state of Algorithm 1 (`main.tex:223`): `CS* ← {A}` with the grand coalition
unexplored. -/
def init (A : Type*) [Fintype A] : QuacsState A :=
  ⟨∅, [Finset.univ]⟩

/-- All coalitions currently in `CS*` (`explored ∪ unexplored`). -/
def currentParts [DecidableEq A] (st : QuacsState A) : Finset (Finset A) :=
  st.explored ∪ st.unexplored.toFinset

/-- Validity invariant of a `QuacsState`: `unexplored` has no duplicates and is disjoint from
`explored`, every coalition in `currentParts` is nonempty, and `currentParts` is a complete
partition of `Finset.univ`. -/
def IsValid [Fintype A] [DecidableEq A] (st : QuacsState A) : Prop :=
  st.unexplored.Nodup ∧
    Disjoint st.explored st.unexplored.toFinset ∧
    (∀ C ∈ st.currentParts, C.Nonempty) ∧
    (st.currentParts : Set (Finset A)).PairwiseDisjoint id ∧
    st.currentParts.biUnion id = Finset.univ

/-- Any valid intermediate state of Algorithm 1 yields a valid `CoalitionStructure A`
(anytime property, `main.tex:357`). -/
def toCoalitionStructure [Fintype A] [DecidableEq A]
    (st : QuacsState A) (hst : st.IsValid) : CoalitionStructure A where
  parts := st.currentParts
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.2 hst.2.2.2.1
  sup_parts := by
    ext a
    rw [Finset.mem_sup, ← hst.2.2.2.2, Finset.mem_biUnion]
  bot_notMem := fun h => (hst.2.2.1 ∅ h).ne_empty rfl

@[simp]
theorem toCoalitionStructure_parts [Fintype A] [DecidableEq A]
    (st : QuacsState A) (hst : st.IsValid) :
    (st.toCoalitionStructure hst).parts = st.currentParts := by
  rfl

theorem init_isValid [Fintype A] [DecidableEq A] [Nonempty A] :
    (init A).IsValid := by
  refine ⟨List.nodup_singleton _, Finset.disjoint_empty_left _, ?_, ?_, ?_⟩
  · intro C hC
    simp only [init, currentParts, Finset.empty_union, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq, Finset.mem_singleton] at hC
    exact hC ▸ Finset.univ_nonempty
  · simp [init, currentParts]
  · simp [init, currentParts]

/-- One iteration of the `for` loop in Algorithm 1 (`main.tex:224–235`). -/
noncomputable def step [DecidableEq A] (G : InducedSubgraphGame A) (oracle : SplitOracle A)
    (st : QuacsState A) : QuacsState A :=
  match st.unexplored with
  | [] => st
  | S :: rest =>
      let C := oracle S
      if decideShouldSplit G S C = true then
        ⟨st.explored, C :: (S \ C) :: rest⟩
      else
        ⟨insert S st.explored, rest⟩

/-- **Anytime valid-partition invariant (`main.tex:357`)**: every single step of Algorithm 1
preserves the complete set-partition invariant on `Finset.univ`. -/
theorem step_isValid [Fintype A] [DecidableEq A] (G : InducedSubgraphGame A)
    (oracle : SplitOracle A) {st : QuacsState A} (hst : st.IsValid) :
    (st.step G oracle).IsValid := by
  rcases st with ⟨exp, unexp⟩
  rcases hst with ⟨hnodup, hdisj, hne, hpw, hbi⟩
  cases unexp with
  | nil =>
    exact ⟨hnodup, hdisj, hne, hpw, hbi⟩
  | cons S rest =>
    dsimp only [step]
    have hnodup' : S ∉ rest ∧ rest.Nodup := List.nodup_cons.1 hnodup
    have hS_not_exp : S ∉ exp := fun hmem => Finset.disjoint_left.1 hdisj hmem (by simp)
    have hS_curr : S ∈ (QuacsState.mk exp (S :: rest)).currentParts := by simp [currentParts]
    have hdisj_rest_exp : Disjoint exp rest.toFinset := by
      rw [Finset.disjoint_left]
      intro X hXe hXr
      exact Finset.disjoint_left.1 hdisj hXe (by simp [List.mem_toFinset.1 hXr])
    have hS_disj_other : ∀ X ∈ exp ∪ rest.toFinset, Disjoint S X := by
      intro X hX
      have hXcurr : X ∈ (QuacsState.mk exp (S :: rest)).currentParts := by
        simp only [Finset.mem_union, List.mem_toFinset] at hX
        simp only [currentParts, Finset.mem_union, List.mem_toFinset, List.mem_cons]
        rcases hX with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      have hneSX : S ≠ X := by
        rintro rfl
        simp only [Finset.mem_union, List.mem_toFinset] at hX
        rcases hX with h | h
        · exact hS_not_exp h
        · exact hnodup'.1 h
      exact hpw hS_curr hXcurr hneSX
    split_ifs with hsplit
    · rcases (decideShouldSplit_eq_true G S (oracle S)).1 hsplit with ⟨hp, _⟩
      set C := oracle S
      have hC_ne : C.Nonempty := hp.nonempty
      have hSC_ne : (S \ C).Nonempty := (InducedSubgraphGame.isProperSplit_sdiff hp).nonempty
      have hC_sub : C ⊆ S := hp.subset
      have hSC_sub : S \ C ⊆ S := Finset.sdiff_subset
      have hC_disj_SC : Disjoint C (S \ C) := disjoint_sdiff_self_right
      have hC_ne_SC : C ≠ S \ C := by
        intro heq
        obtain ⟨a, ha⟩ := hC_ne
        exact Finset.disjoint_left.1 hC_disj_SC ha (heq ▸ ha)
      have hC_not_other : ∀ X ∈ exp ∪ rest.toFinset, C ≠ X := by
        intro X hX heq
        obtain ⟨a, ha⟩ := hC_ne
        exact Finset.disjoint_left.1 (hS_disj_other X hX) (hC_sub ha) (heq ▸ ha)
      have hSC_not_other : ∀ X ∈ exp ∪ rest.toFinset, S \ C ≠ X := by
        intro X hX heq
        obtain ⟨a, ha⟩ := hSC_ne
        exact Finset.disjoint_left.1 (hS_disj_other X hX) (hSC_sub ha) (heq ▸ ha)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, hnodup'.2⟩⟩
        · simp only [List.mem_cons, not_or]
          exact ⟨hC_ne_SC, fun hr =>
            hC_not_other C (Finset.mem_union_right _ (List.mem_toFinset.2 hr)) rfl⟩
        · intro hr
          exact hSC_not_other (S \ C) (Finset.mem_union_right _ (List.mem_toFinset.2 hr)) rfl
      · rw [Finset.disjoint_left]
        intro X hXe hXu
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hXu
        rcases hXu with rfl | rfl | hr
        · exact hC_not_other C (Finset.mem_union_left _ hXe) rfl
        · exact hSC_not_other (S \ C) (Finset.mem_union_left _ hXe) rfl
        · exact Finset.disjoint_left.1 hdisj_rest_exp hXe (List.mem_toFinset.2 hr)
      · intro X hX
        simp only [currentParts, List.toFinset_cons, Finset.mem_union, Finset.mem_insert,
          List.mem_toFinset] at hX
        rcases hX with hXe | rfl | rfl | hXr
        · exact hne X (by simp [currentParts, hXe])
        · exact hC_ne
        · exact hSC_ne
        · exact hne X (by simp [currentParts, hXr])
      · intro X hX Y hY hneXY
        simp only [Finset.mem_coe, currentParts, List.toFinset_cons, Finset.mem_union,
          Finset.mem_insert, List.mem_toFinset] at hX hY
        have toOther : ∀ Z, Z ∈ exp ∨ Z ∈ rest → Z ∈ exp ∪ rest.toFinset := by
          intro Z hZ
          rcases hZ with h | h
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ (List.mem_toFinset.2 h)
        have toCurr : ∀ Z, Z ∈ exp ∨ Z ∈ rest →
            Z ∈ (QuacsState.mk exp (S :: rest)).currentParts := by
          intro Z hZ
          simp only [currentParts, Finset.mem_union, List.mem_toFinset, List.mem_cons]
          rcases hZ with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        rcases hX with hXe | rfl | rfl | hXr <;> rcases hY with hYe | rfl | rfl | hYr
        · exact hpw (toCurr X (Or.inl hXe)) (toCurr Y (Or.inl hYe)) hneXY
        · exact (hS_disj_other X (toOther X (Or.inl hXe))).symm.mono_right hC_sub
        · exact (hS_disj_other X (toOther X (Or.inl hXe))).symm.mono_right hSC_sub
        · exact hpw (toCurr X (Or.inl hXe)) (toCurr Y (Or.inr hYr)) hneXY
        · exact (hS_disj_other Y (toOther Y (Or.inl hYe))).mono_left hC_sub
        · exact absurd rfl hneXY
        · exact hC_disj_SC
        · exact (hS_disj_other Y (toOther Y (Or.inr hYr))).mono_left hC_sub
        · exact (hS_disj_other Y (toOther Y (Or.inl hYe))).mono_left hSC_sub
        · exact hC_disj_SC.symm
        · exact absurd rfl hneXY
        · exact (hS_disj_other Y (toOther Y (Or.inr hYr))).mono_left hSC_sub
        · exact hpw (toCurr X (Or.inr hXr)) (toCurr Y (Or.inl hYe)) hneXY
        · exact (hS_disj_other X (toOther X (Or.inr hXr))).symm.mono_right hC_sub
        · exact (hS_disj_other X (toOther X (Or.inr hXr))).symm.mono_right hSC_sub
        · exact hpw (toCurr X (Or.inr hXr)) (toCurr Y (Or.inr hYr)) hneXY
      · ext a
        simp only [Finset.mem_univ, iff_true, currentParts, List.toFinset_cons, Finset.mem_biUnion,
          Finset.mem_union, Finset.mem_insert, List.mem_toFinset, id_eq]
        have ha : a ∈ (QuacsState.mk exp (S :: rest)).currentParts.biUnion id := by
          rw [hbi]; exact Finset.mem_univ a
        simp only [currentParts, List.toFinset_cons, Finset.mem_biUnion, Finset.mem_union,
          Finset.mem_insert, List.mem_toFinset, id_eq] at ha
        rcases ha with ⟨X, hXe | hXS | hXr, haX⟩
        · exact ⟨X, Or.inl hXe, haX⟩
        · rw [hXS] at haX
          by_cases haC : a ∈ C
          · exact ⟨C, Or.inr (Or.inl rfl), haC⟩
          · exact ⟨S \ C, Or.inr (Or.inr (Or.inl rfl)), Finset.mem_sdiff.2 ⟨haX, haC⟩⟩
        · exact ⟨X, Or.inr (Or.inr (Or.inr hXr)), haX⟩
    · have hcurr_eq :
          (insert S exp) ∪ rest.toFinset = (QuacsState.mk exp (S :: rest)).currentParts := by
        ext X
        simp only [currentParts, Finset.mem_union, Finset.mem_insert, List.toFinset_cons,
          List.mem_toFinset]
        tauto
      refine ⟨hnodup'.2, ?_, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro X hX hXr
        simp only [Finset.mem_insert] at hX
        rcases hX with rfl | hXe
        · exact hnodup'.1 (List.mem_toFinset.1 hXr)
        · exact Finset.disjoint_left.1 hdisj_rest_exp hXe hXr
      · intro X hX; exact hne X (hcurr_eq ▸ hX)
      · dsimp only [currentParts]; rw [hcurr_eq]; exact hpw
      · dsimp only [currentParts]; rw [hcurr_eq]; exact hbi

/-- **Anytime welfare monotonicity (`main.tex:249`)**: every single step of Algorithm 1 preserves
or increases the social welfare of the current coalition structure `CS*`. -/
theorem step_welfare_mono [Fintype A] [DecidableEq A] (G : InducedSubgraphGame A)
    (oracle : SplitOracle A) {st : QuacsState A} (hst : st.IsValid) :
    socialWelfare G.toCooperativeGame (st.toCoalitionStructure hst) ≤
      socialWelfare G.toCooperativeGame
        ((st.step G oracle).toCoalitionStructure (st.step_isValid G oracle hst)) := by
  have hvalid' := st.step_isValid G oracle hst
  rw [socialWelfare_eq, socialWelfare_eq, toCoalitionStructure_parts, toCoalitionStructure_parts]
  rcases st with ⟨exp, unexp⟩
  rcases hst with ⟨hnodup, hdisj, hne, hpw, _⟩
  cases unexp with
  | nil =>
    rfl
  | cons S rest =>
    dsimp only [step]
    have hnodup' : S ∉ rest ∧ rest.Nodup := List.nodup_cons.1 hnodup
    have hS_not_exp : S ∉ exp := fun hmem => Finset.disjoint_left.1 hdisj hmem (by simp)
    have hS_not_ur : S ∉ exp ∪ rest.toFinset := by
      simp [hS_not_exp, hnodup'.1]
    have hlhs :
        ∑ X ∈ (QuacsState.mk exp (S :: rest)).currentParts, G.coalitionValue X =
          G.coalitionValue S + ∑ X ∈ exp ∪ rest.toFinset, G.coalitionValue X := by
      have heq : (QuacsState.mk exp (S :: rest)).currentParts = insert S (exp ∪ rest.toFinset) := by
        ext X
        simp only [currentParts, Finset.mem_union, Finset.mem_insert, List.toFinset_cons,
          List.mem_toFinset]
        tauto
      rw [heq, Finset.sum_insert hS_not_ur]
    split_ifs with hsplit
    · rcases (decideShouldSplit_eq_true G S (oracle S)).1 hsplit with ⟨hp, hval⟩
      have hvalid_split :
          (QuacsState.mk exp (oracle S :: (S \ oracle S) :: rest)).IsValid := by
        dsimp only [step] at hvalid'
        simp only [hsplit, ↓reduceIte] at hvalid'
        exact hvalid'
      set C := oracle S
      have hnodup_new := hvalid_split.1
      have hdisj_new := hvalid_split.2.1
      have hC_ne_SC : C ≠ S \ C := fun h =>
        (List.nodup_cons.1 hnodup_new).1 (h ▸ List.mem_cons_self)
      have hC_not_rest : C ∉ rest := fun hr =>
        (List.nodup_cons.1 hnodup_new).1 (List.mem_cons_of_mem _ hr)
      have hSC_not_rest : S \ C ∉ rest :=
        (List.nodup_cons.1 (List.nodup_cons.1 hnodup_new).2).1
      have hC_not_exp : C ∉ exp := fun he =>
        Finset.disjoint_left.1 hdisj_new he (by simp)
      have hSC_not_exp : S \ C ∉ exp := fun he =>
        Finset.disjoint_left.1 hdisj_new he (by simp)
      have hC_not_ur : C ∉ insert (S \ C) (exp ∪ rest.toFinset) := by
        simp [hC_ne_SC, hC_not_exp, hC_not_rest]
      have hSC_not_ur : S \ C ∉ exp ∪ rest.toFinset := by
        simp [hSC_not_exp, hSC_not_rest]
      have hrhs :
          ∑ X ∈ (QuacsState.mk exp (C :: (S \ C) :: rest)).currentParts,
              G.coalitionValue X =
            G.coalitionValue C + G.coalitionValue (S \ C) +
              ∑ X ∈ exp ∪ rest.toFinset, G.coalitionValue X := by
        have heq :
            (QuacsState.mk exp (C :: (S \ C) :: rest)).currentParts =
              insert C (insert (S \ C) (exp ∪ rest.toFinset)) := by
          ext X
          simp only [currentParts, List.toFinset_cons, Finset.mem_union, Finset.mem_insert,
            List.mem_toFinset]
          tauto
        rw [heq, Finset.sum_insert hC_not_ur, Finset.sum_insert hSC_not_ur, add_assoc]
      change ∑ X ∈ (QuacsState.mk exp (S :: rest)).currentParts, G.coalitionValue X ≤
        ∑ X ∈ (QuacsState.mk exp (C :: (S \ C) :: rest)).currentParts, G.coalitionValue X
      rw [hlhs, hrhs]
      linarith
    · have hcurr_eq :
          (QuacsState.mk (insert S exp) rest).currentParts =
            (QuacsState.mk exp (S :: rest)).currentParts := by
        ext X
        simp only [currentParts, Finset.mem_union, Finset.mem_insert, List.toFinset_cons,
          List.mem_toFinset]
        tauto
      change ∑ X ∈ (QuacsState.mk exp (S :: rest)).currentParts, G.coalitionValue X ≤
        ∑ X ∈ (QuacsState.mk (insert S exp) rest).currentParts, G.coalitionValue X
      rw [hcurr_eq]

/-- Termination measure for iterative Algorithm 1: `∑_{S ∈ unexplored} (2 * |S| - 1)` strictly
decreases at every non-halted step. -/
def stepMeasure (st : QuacsState A) : ℕ :=
  (st.unexplored.map fun S => 2 * S.card - 1).sum

theorem stepMeasure_step_lt [DecidableEq A] (G : InducedSubgraphGame A) (oracle : SplitOracle A)
    {st : QuacsState A} {S : Finset A} {rest : List (Finset A)}
    (hun : st.unexplored = S :: rest) (hS : S.Nonempty) :
    (st.step G oracle).stepMeasure < st.stepMeasure := by
  simp only [step, hun, stepMeasure]
  split_ifs with hsplit
  · rcases (decideShouldSplit_eq_true G S (oracle S)).1 hsplit with ⟨hp, _⟩
    have hC_pos : 1 ≤ (oracle S).card := Finset.card_pos.2 hp.nonempty
    have hSC_pos : 1 ≤ (S \ oracle S).card :=
      Finset.card_pos.2 (InducedSubgraphGame.isProperSplit_sdiff hp).nonempty
    have hadd : (oracle S).card + (S \ oracle S).card = S.card := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset hp.subset]
    simp only [List.map_cons, List.sum_cons]
    omega
  · have hS_pos : 1 ≤ S.card := Finset.card_pos.2 hS
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Leaf set invariant linking iterative `QuacsState` to recursive `quacsTree`. -/
noncomputable def targetLeaves [DecidableEq A] (G : InducedSubgraphGame A) (oracle : SplitOracle A)
    (st : QuacsState A) : Finset (Finset A) :=
  st.explored ∪ st.unexplored.foldr (fun S acc => (quacsTree G oracle S).leaves ∪ acc) ∅

theorem targetLeaves_step [DecidableEq A] (G : InducedSubgraphGame A) (oracle : SplitOracle A)
    (st : QuacsState A) :
    (st.step G oracle).targetLeaves G oracle = st.targetLeaves G oracle := by
  cases hun : st.unexplored with
  | nil => simp [step, hun]
  | cons S rest =>
    simp only [step, hun, targetLeaves, List.foldr_cons]
    split_ifs with hsplit
    · rcases (decideShouldSplit_eq_true G S (oracle S)).1 hsplit with ⟨hp, hval⟩
      rw [quacsTree_split_eq G oracle hp hval, SplitTree.leaves_split]
      ext X
      simp only [List.foldr_cons, Finset.mem_union]
      tauto
    · have hcond :
          ¬(InducedSubgraphGame.IsProperSplit S (oracle S) ∧
            G.coalitionValue S ≤
              G.coalitionValue (oracle S) + G.coalitionValue (S \ oracle S)) := fun h =>
        hsplit ((decideShouldSplit_eq_true G S (oracle S)).2 h)
      rw [quacsTree_leaf_eq G oracle hcond, SplitTree.leaves_leaf]
      ext X
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto

/-- **Exact equivalence and termination of iterative Algorithm 1**: starting from `init A`
(`CS* ← {A}`), iterating `step` `2 * |A| - 1` times halts with `unexplored = []` and produces the
exact same coalition structure as `quacsCoalitionStructure G oracle`. -/
theorem iterate_step_terminates_eq_quacsTree [Fintype A] [DecidableEq A] [Nonempty A]
    (G : InducedSubgraphGame A) (oracle : SplitOracle A) :
    let final := (step G oracle)^[2 * Fintype.card A - 1] (init A)
    final.unexplored = [] ∧
      final.explored = (quacsTree G oracle Finset.univ).leaves := by
  have hinv :
      ∀ k : ℕ,
        ((step G oracle)^[k] (init A)).IsValid ∧
          ((step G oracle)^[k] (init A)).targetLeaves G oracle =
            (quacsTree G oracle Finset.univ).leaves ∧
          ((step G oracle)^[k] (init A)).stepMeasure ≤ (init A).stepMeasure - k := by
    intro k
    induction k with
    | zero =>
      refine ⟨init_isValid, ?_, by simp⟩
      simp [targetLeaves, init]
    | succ m ih =>
      rcases ih with ⟨hval, htarg, hmeas⟩
      rw [Function.iterate_succ_apply']
      refine ⟨step_isValid G oracle hval, (targetLeaves_step G oracle _).trans htarg, ?_⟩
      set st := (step G oracle)^[m] (init A)
      cases hun : st.unexplored with
      | nil =>
        simp [step, hun, stepMeasure]
      | cons S rest =>
        have hSne : S.Nonempty := hval.2.2.1 S (by simp [currentParts, hun])
        have hlt := stepMeasure_step_lt G oracle hun hSne
        omega
  have hfinal := hinv (2 * Fintype.card A - 1)
  have hinit_meas : (init A).stepMeasure = 2 * Fintype.card A - 1 := by
    simp [init, stepMeasure]
  have hmeas0 : ((step G oracle)^[2 * Fintype.card A - 1] (init A)).stepMeasure = 0 := by
    have := hfinal.2.2
    rw [hinit_meas] at this
    omega
  have hun_nil : ((step G oracle)^[2 * Fintype.card A - 1] (init A)).unexplored = [] := by
    cases hun : ((step G oracle)^[2 * Fintype.card A - 1] (init A)).unexplored with
    | nil => rfl
    | cons S rest =>
      have hSne : S.Nonempty := hfinal.1.2.2.1 S (by simp [currentParts, hun])
      have hpos : 1 ≤ S.card := Finset.card_pos.2 hSne
      simp only [stepMeasure, hun, List.map_cons, List.sum_cons] at hmeas0
      omega
  have hexp :
      ((step G oracle)^[2 * Fintype.card A - 1] (init A)).explored =
        (quacsTree G oracle Finset.univ).leaves := by
    have ht := hfinal.2.1
    simp only [targetLeaves, hun_nil, List.foldr_nil, Finset.union_empty] at ht
    exact ht
  exact ⟨hun_nil, hexp⟩

end QuacsState

end Papers.arxiv_2304_07218
