module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alitzel López Sánchez, Manuel Lafond,
   "Predicting Horizontal Gene Transfers with Perfect Transfer Networks", arXiv:2312.02962 (v1),
   https://arxiv.org/abs/2312.02962. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02962.TreeCompletion

/-!
# Formal Counterexamples and Discrepancy Witnesses (`arXiv:2312.02962v1`)

Formalizes concrete counterexamples and discrepancy witnesses for source edge cases documented in
`Papers/arxiv_2312_02962/README.md` (`## Formalization Notes`):

1. **Algorithm 2 unguarded reuse branch (`preprint_ptn.tex`, lines 627–641)**:
   - `Papers.arxiv_2312_02962.reuseCounterexampleTree`,
     `Papers.arxiv_2312_02962.reuseCounterexamplePostChar0Net`: 4-leaf binary tree on `Fin 7`
     over two characters (`Fin 2`) and the intermediate tree-based network after character `0` is
     processed via `G ▲ (3, 5)`.
   - `Papers.arxiv_2312_02962.reuseCounterexample_unguarded_else_violates_noLoss` and
     `Papers.arxiv_2312_02962.reuseCounterexample_postChar0Net_not_isPTN`: proofs that the
     unguarded `Else` branch breaks `IsNoLoss` on support edge `(.inr false, .inl 3)` and produces
     a network that is not a PTN.
2. **Theorem 8 missing-square step-bound step (`preprint_ptn.tex`, line 762)**:
   - `Papers.arxiv_2312_02962.theorem8_line762_missing_square_discrepancy`: proves that
     `k * (k * s + (2 * s - 1)) ^ 2` is not `O(k ^ 2 * s + k * s ^ 2)` (`∀ M, ∃ k ≥ 1, ∃ s ≥ 1`
     exceeding `M * (k ^ 2 * s + k * s ^ 2)`).
3. **Lemma 11 non-empty taxon/character necessity and bound comparison (`preprint_ptn.tex`,
   lines 873, 900)**:
   - `Papers.arxiv_2312_02962.ptn_reconstruction_necessary_conditions`,
     `Papers.arxiv_2312_02962.not_exists_ptn_of_empty_taxa`,
     `Papers.arxiv_2312_02962.not_exists_ptn_of_singleton_empty_taxon`, and
     `Papers.arxiv_2312_02962.lemma11_bound_strict_lt_of_two_le`.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2312_02962

section Algorithm2ReuseCounterexample

/-- Four-leaf rooted binary tree `T` on `Fin 7` with root `0`, internal children `1` (parent of
leaves `3, 4`) and `2` (parent of leaves `5, 6`). -/
def reuseCounterexampleTree : Digraph (Fin 7) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
    (u = 1 ∧ (v = 3 ∨ v = 4)) ∨
    (u = 2 ∧ (v = 5 ∨ v = 6))

private instance instDecidableRelReuseCounterexampleTree :
    DecidableRel reuseCounterexampleTree.Adj := fun u v ↦ by
  dsimp only [reuseCounterexampleTree]
  infer_instance

private instance instDecidableRelReuseCounterexampleTreeRev :
    DecidableRel reuseCounterexampleTree.reverse.Adj := fun u v ↦ by
  rw [Digraph.reverse_adj]
  exact instDecidableRelReuseCounterexampleTree v u

/-- Leaf character assignment on `Fin 2 = {0, 1}`: `3 ↦ {0}`, `4 ↦ {1}`, `5 ↦ {0, 1}`,
`6 ↦ ∅`. -/
def reuseCounterexampleLeafChars (v : Fin 7) : Finset (Fin 2) :=
  if v.1 = 3 then {0} else if v.1 = 4 then {1} else if v.1 = 5 then {0, 1} else ∅

/-- Fitch pre-labeling `λ` for `reuseCounterexampleTree` and `reuseCounterexampleLeafChars`
(`∅` on internal nodes `0, 1, 2` and matching `reuseCounterexampleLeafChars` on leaves
`3, 4, 5, 6`). -/
def reuseCounterexamplePreLabel : CharLabeling (Fin 7) (Fin 2) := reuseCounterexampleLeafChars

/-- Time-consistent map `τ` on `reuseCounterexampleTree` assigning `0` to all leaves and distinct
positive times `3, 2, 1` to internal vertices `0, 1, 2`. -/
def reuseCounterexampleTimeMap (v : Fin 7) : ℝ :=
  if v.1 = 0 then 3 else if v.1 = 1 then 2 else if v.1 = 2 then 1 else 0

private def rcRank (v : Fin 7) : ℕ :=
  if v.1 = 0 then 0 else if v.1 = 1 ∨ v.1 = 2 then 1 else 2

private def rcParent (v : Fin 7) : Fin 7 :=
  if v.1 = 1 ∨ v.1 = 2 then 0
  else if v.1 = 3 ∨ v.1 = 4 then 1
  else if v.1 = 5 ∨ v.1 = 6 then 2
  else 0

private lemma reuseCounterexampleTree_inDegree_eq (v : Fin 7) :
    reuseCounterexampleTree.inDegree v = if v = 0 then 0 else 1 := by
  rw [Digraph.inDegree_eq_card_filter]
  revert v
  decide

private lemma reuseCounterexampleTree_outDegree_eq (v : Fin 7) :
    reuseCounterexampleTree.outDegree v = if v.1 < 3 then 2 else 0 := by
  rw [Digraph.outDegree_eq_card_filter]
  revert v
  decide

/-- `reuseCounterexampleTree` is a rooted binary tree (`IsBinaryTree`). -/
theorem reuseCounterexampleTree_isBinaryTree : IsBinaryTree reuseCounterexampleTree := by
  have hadj : ∀ u v : Fin 7,
      reuseCounterexampleTree.reverse.Adj u v ↔ u ≠ 0 ∧ rcParent u = v := by
    decide
  have hrank : ∀ u : Fin 7, u ≠ 0 → rcRank (rcParent u) < rcRank u := by
    decide
  have hrev2 : reuseCounterexampleTree.reverse.reverse.IsRootedTree :=
    Digraph.isRootedTree_reverse_of_parentMap reuseCounterexampleTree.reverse 0 rcParent rcRank
      hadj hrank
  have hrev : reuseCounterexampleTree.IsRootedTree := by
    simpa using hrev2
  refine ⟨⟨hrev.isAcyclic, Or.inr ⟨?_, ?_⟩⟩, hrev.isOrientedTree.2.2⟩
  · refine ⟨0, ?_, ?_⟩
    · dsimp only
      rw [reuseCounterexampleTree_inDegree_eq, reuseCounterexampleTree_outDegree_eq]
      decide
    · intro y hy
      rw [reuseCounterexampleTree_inDegree_eq, reuseCounterexampleTree_outDegree_eq] at hy
      revert y hy
      decide
  · intro v
    rw [reuseCounterexampleTree_inDegree_eq, reuseCounterexampleTree_outDegree_eq]
    revert v
    decide

/-- `reuseCounterexamplePreLabel` is a no-loss labeling on `reuseCounterexampleTree`. -/
theorem reuseCounterexamplePreLabel_isNoLoss :
    IsNoLoss reuseCounterexampleTree reuseCounterexamplePreLabel := by
  rw [isNoLoss_def]
  decide

/-- Initial tree-based network `G₀` on `Fin 7` with support `reuseCounterexampleTree` and no
transfer edges. -/
def reuseCounterexampleInitNet : TreeBasedNetwork (Fin 7) where
  support := reuseCounterexampleTree
  transfer := ⊥
  disjoint_edges := disjoint_bot_right
  isBinaryNetwork_digraph := by
    simpa [sup_bot_eq] using reuseCounterexampleTree_isBinaryTree.1
  no_subdivision_digraph := by
    rw [sup_bot_eq, hasNoSubdivisionNodes_iff]
    intro v
    rw [reuseCounterexampleTree_inDegree_eq, reuseCounterexampleTree_outDegree_eq]
    revert v
    decide
  isRootedTree_support := reuseCounterexampleTree_isBinaryTree.isRootedTree
  leaves_eq := by
    simp

/-- `reuseCounterexampleTimeMap` is a time-consistent map on `reuseCounterexampleInitNet`. -/
theorem reuseCounterexampleTimeMap_isTimeConsistent :
    IsTimeConsistentMap reuseCounterexampleInitNet reuseCounterexampleTimeMap := by
  refine ⟨?_, fun _ _ h ↦ h.elim⟩
  intro u v huv
  dsimp only [reuseCounterexampleInitNet, reuseCounterexampleTree] at huv
  rcases huv with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · dsimp [reuseCounterexampleTimeMap]
    norm_num
  · dsimp [reuseCounterexampleTimeMap]
    norm_num
  · dsimp [reuseCounterexampleTimeMap]
    norm_num
  · dsimp [reuseCounterexampleTimeMap]
    norm_num
  · dsimp [reuseCounterexampleTimeMap]
    norm_num
  · dsimp [reuseCounterexampleTimeMap]
    norm_num

/-- Network `G₁` on `Fin 7 ⊕ Bool` obtained after Algorithm 2 processes character `0` by
applying `G₀ ▲ (3, 5)` (subdividing `(1, 3)` with `.inr false` and `(2, 5)` with `.inr true`,
and inserting the transfer edge `(.inr false, .inr true)`). -/
def reuseCounterexamplePostChar0Net : TreeBasedNetwork (Fin 7 ⊕ Bool) :=
  subdivideNetwork reuseCounterexampleInitNet reuseCounterexampleTimeMap
    reuseCounterexampleTimeMap_isTimeConsistent
    (w' := 1) (w := 3) (a' := 2) (a := 5)
    (by simp [reuseCounterexampleInitNet, reuseCounterexampleTree])
    (by simp [reuseCounterexampleInitNet, reuseCounterexampleTree])
    (by decide)
    (by
      dsimp [reuseCounterexampleTimeMap]
      norm_num)
    (by
      dsimp [reuseCounterexampleTimeMap]
      norm_num)
    (by
      dsimp [reuseCounterexampleTimeMap]
      norm_num)

/-- Labeling `l₁` after processing character `0`. -/
def reuseCounterexamplePostChar0Label : CharLabeling (Fin 7 ⊕ Bool) (Fin 2)
  | .inl x => reuseCounterexamplePreLabel x
  | .inr _ => {0}

/-- Extended leaf character assignment on `Fin 7 ⊕ Bool`. -/
def reuseCounterexampleExtLeafChars : Fin 7 ⊕ Bool → Finset (Fin 2)
  | .inl x => reuseCounterexampleLeafChars x
  | .inr _ => ∅

/-- Labeling `l₂` produced by the unguarded `Else` reuse branch of Algorithm 2 (lines 627–641 of
`preprint_ptn.tex`) when processing character `1`: for `b₁ = .inl 4` (parent `b'₁ = .inl 1`)
and `b₂ = .inl 5` (parent `b'₂ = .inr true`), the descendant `w = .inr false` of `b'₁` has
transfer edge `(.inr false, .inr true)`, so character `1` is added to `l₁(.inr false)` and
`l₁(.inr true)`. -/
def reuseCounterexampleUnguardedElseLabel : CharLabeling (Fin 7 ⊕ Bool) (Fin 2)
  | .inl x => reuseCounterexamplePreLabel x
  | .inr _ => {0, 1}

/-- The reuse guard of Algorithm 2 (lines 627–628) is satisfied for character `1` in
`reuseCounterexamplePostChar0Net`: `b₁ = .inl 4` has support parent `b'₁ = .inl 1`, `b₂ = .inl 5`
has support parent `b'₂ = .inr true`, `w = .inr false` is a child (hence descendant) of `b'₁` in
`reuseCounterexamplePostChar0Net.support`, and `(.inr false, .inr true)` is a transfer edge.
However, the resulting labeling `reuseCounterexampleUnguardedElseLabel` violates `IsNoLoss` on the
support edge `(.inr false, .inl 3)` and therefore fails to explain
`reuseCounterexampleExtLeafChars`. -/
theorem reuseCounterexample_unguarded_else_violates_noLoss :
    reuseCounterexamplePostChar0Net.support.Adj (.inl 1) (.inr false) ∧
    reuseCounterexamplePostChar0Net.support.Adj (.inr true) (.inl 5) ∧
    reuseCounterexamplePostChar0Net.transfer.Adj (.inr false) (.inr true) ∧
    reuseCounterexamplePostChar0Net.support.Adj (.inr false) (.inl 3) ∧
    ¬ IsNoLoss reuseCounterexamplePostChar0Net.support reuseCounterexampleUnguardedElseLabel ∧
    ¬ Explains reuseCounterexamplePostChar0Net reuseCounterexampleExtLeafChars
        reuseCounterexampleUnguardedElseLabel := by
  have hno :
      ¬ IsNoLoss reuseCounterexamplePostChar0Net.support reuseCounterexampleUnguardedElseLabel := by
    intro hnoloss
    have hadj3 : reuseCounterexamplePostChar0Net.support.Adj (.inr false) (.inl 3) := rfl
    have hsub := hnoloss hadj3
    have hmem : (1 : Fin 2) ∈ reuseCounterexampleUnguardedElseLabel (.inr false) := by
      simp [reuseCounterexampleUnguardedElseLabel]
    have hmem3 := hsub hmem
    dsimp [reuseCounterexampleUnguardedElseLabel, reuseCounterexamplePreLabel,
      reuseCounterexampleLeafChars] at hmem3
    simp at hmem3
  refine ⟨rfl, rfl, trivial, rfl, hno, ?_⟩
  intro hexp
  exact hno hexp.2.1

private lemma reuseCounterexamplePostChar0Net_adj_iff (p q : Fin 7 ⊕ Bool) :
    reuseCounterexamplePostChar0Net.digraph.Adj p q ↔
      match p, q with
      | .inl x, .inl y =>
        reuseCounterexampleTree.Adj x y ∧ ¬ (x = 1 ∧ y = 3) ∧ ¬ (x = 2 ∧ y = 5)
      | .inl x, .inr false => x = 1
      | .inr false, .inl y => y = 3
      | .inl x, .inr true => x = 2
      | .inr true, .inl y => y = 5
      | .inr false, .inr true => True
      | _, _ => False := by
  cases p with
  | inl x =>
    cases q with
    | inl y =>
      simp only [reuseCounterexamplePostChar0Net, TreeBasedNetwork.digraph_adj,
        subdivideNetwork_support, subdivideNetwork_transfer, subdivideSupport_def,
        subdivideTransferGraph_def, reuseCounterexampleInitNet, Digraph.bot_adj, or_false]
    | inr b =>
      cases b with
      | false =>
        simp only [reuseCounterexamplePostChar0Net, TreeBasedNetwork.digraph_adj,
          subdivideNetwork_support, subdivideNetwork_transfer, subdivideSupport_def,
          subdivideTransferGraph_def, or_false]
      | true =>
        simp only [reuseCounterexamplePostChar0Net, TreeBasedNetwork.digraph_adj,
          subdivideNetwork_support, subdivideNetwork_transfer, subdivideSupport_def,
          subdivideTransferGraph_def, or_false]
  | inr b =>
    cases b with
    | false =>
      cases q with
      | inl y =>
        simp only [reuseCounterexamplePostChar0Net, TreeBasedNetwork.digraph_adj,
          subdivideNetwork_support, subdivideNetwork_transfer, subdivideSupport_def,
          subdivideTransferGraph_def, or_false]
      | inr c =>
        cases c with
        | false =>
          simp [reuseCounterexamplePostChar0Net,
            subdivideNetwork_support, subdivideNetwork_transfer, subdivideSupport_def,
            subdivideTransferGraph_def]
        | true =>
          simp [reuseCounterexamplePostChar0Net,
            subdivideNetwork_support, subdivideNetwork_transfer, subdivideSupport_def,
            subdivideTransferGraph_def]
    | true =>
      cases q with
      | inl y =>
        simp only [reuseCounterexamplePostChar0Net, TreeBasedNetwork.digraph_adj,
          subdivideNetwork_support, subdivideNetwork_transfer, subdivideSupport_def,
          subdivideTransferGraph_def, or_false]
      | inr c =>
        cases c with
        | false =>
          simp [reuseCounterexamplePostChar0Net,
            subdivideNetwork_support, subdivideNetwork_transfer, subdivideSupport_def,
            subdivideTransferGraph_def]
        | true =>
          simp [reuseCounterexamplePostChar0Net,
            subdivideNetwork_support, subdivideNetwork_transfer, subdivideSupport_def,
            subdivideTransferGraph_def]

private lemma reuseCounterexamplePostChar0Net_inl_mem_leaves {x : Fin 7} (hx : 3 ≤ x.1) :
    (.inl x : Fin 7 ⊕ Bool) ∈ networkLeaves reuseCounterexamplePostChar0Net.digraph := by
  have h13 : reuseCounterexampleInitNet.support.Adj 1 3 := by
    simp [reuseCounterexampleInitNet, reuseCounterexampleTree]
  have h25 : reuseCounterexampleInitNet.support.Adj 2 5 := by
    simp [reuseCounterexampleInitNet, reuseCounterexampleTree]
  have hne12 : ¬ ((1 : Fin 7) = 2 ∧ (3 : Fin 7) = 5) := by
    decide
  rw [← reuseCounterexamplePostChar0Net.leaves_eq, reuseCounterexamplePostChar0Net,
    subdivideNetwork_support]
  have hcard : Fintype.card (Fin 7 ⊕ Bool) ≠ 1 := by
    decide
  rw [mem_networkLeaves_iff_of_card_ne_one hcard,
    subdivideSupport_inDegree_inl reuseCounterexampleInitNet h13 h25 hne12,
    subdivideSupport_outDegree_inl reuseCounterexampleInitNet h13 h25 hne12]
  change reuseCounterexampleTree.inDegree x = 1 ∧ reuseCounterexampleTree.outDegree x = 0
  rw [reuseCounterexampleTree_inDegree_eq, reuseCounterexampleTree_outDegree_eq]
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0] at hx
    simp at hx
  have hnot_lt : ¬ x.1 < 3 := by
    omega
  simp [hx0, hnot_lt]

/-- Furthermore, no labeling at all can explain `reuseCounterexampleExtLeafChars` on
`reuseCounterexamplePostChar0Net`: character `1` is present at leaves `.inl 4` and `.inl 5`,
absent at leaves `.inl 3` and `.inl 6`, and no vertex outside `F₁` reaches both `.inl 4` and
`.inl 5` in `reuseCounterexamplePostChar0Net - F₁`. -/
theorem reuseCounterexample_postChar0Net_not_isPTN :
    ¬ IsPTN reuseCounterexamplePostChar0Net reuseCounterexampleExtLeafChars := by
  rintro ⟨l, hl⟩
  have hleaf3 := reuseCounterexamplePostChar0Net_inl_mem_leaves (x := 3) (by decide)
  have hleaf4 := reuseCounterexamplePostChar0Net_inl_mem_leaves (x := 4) (by decide)
  have hleaf5 := reuseCounterexamplePostChar0Net_inl_mem_leaves (x := 5) (by decide)
  have hleaf6 := reuseCounterexamplePostChar0Net_inl_mem_leaves (x := 6) (by decide)
  have h1_not_3 : (1 : Fin 2) ∉ l (.inl 3) := by
    rw [hl.1 _ hleaf3]
    decide
  have h1_not_6 : (1 : Fin 2) ∉ l (.inl 6) := by
    rw [hl.1 _ hleaf6]
    decide
  have h1_mem_4 : (1 : Fin 2) ∈ l (.inl 4) := by
    rw [hl.1 _ hleaf4]
    decide
  have h1_mem_5 : (1 : Fin 2) ∈ l (.inl 5) := by
    rw [hl.1 _ hleaf5]
    decide
  have h1_not_f : (1 : Fin 2) ∉ l (.inr false) :=
    not_mem_of_ancestor_of_not_mem hl h1_not_3
      (ReflTransGen.single
        (show reuseCounterexamplePostChar0Net.support.Adj (.inr false) (.inl 3) from rfl))
  have h1_not_1 : (1 : Fin 2) ∉ l (.inl 1) :=
    not_mem_of_ancestor_of_not_mem hl h1_not_f
      (ReflTransGen.single
        (show reuseCounterexamplePostChar0Net.support.Adj (.inl 1) (.inr false) from rfl))
  obtain ⟨r, ⟨hr_mem, hr_reach⟩, _⟩ := hl.2.2 1
  have h4_reach := hr_reach (.inl 4) h1_mem_4
  have h5_reach := hr_reach (.inl 5) h1_mem_5
  have hr_eq_4 : r = .inl 4 := by
    have hgen : ∀ p q : charVerts l 1,
        ReflTransGen (reuseCounterexamplePostChar0Net.digraph.induce (charVerts l 1)).Adj p q →
        q.1 = .inl 4 → p.1 = .inl 4 := by
      intro p q hpq
      induction hpq with
      | refl => exact id
      | @tail a b _ hab _ =>
        intro hb
        rw [Digraph.induce_adj, reuseCounterexamplePostChar0Net_adj_iff] at hab
        obtain ⟨xa, hxa⟩ := a
        obtain ⟨xb, _⟩ := b
        dsimp at hb
        subst hb
        cases xa with
        | inl y =>
          have hy1 : y = 1 := by
            have hadj_y4 := hab.1
            dsimp only [reuseCounterexampleInitNet, reuseCounterexampleTree] at hadj_y4
            rcases hadj_y4 with ⟨_, h4 | h4⟩ | ⟨hy, _⟩ | ⟨_, h4 | h4⟩
            · exact absurd h4 (by decide)
            · exact absurd h4 (by decide)
            · exact hy
            · exact absurd h4 (by decide)
            · exact absurd h4 (by decide)
          subst hy1
          exact (h1_not_1 hxa).elim
        | inr b =>
          cases b with
          | false => simp at hab
          | true => simp at hab
    exact hgen ⟨r, hr_mem⟩ ⟨.inl 4, h1_mem_4⟩ h4_reach rfl
  subst hr_eq_4
  have hgen5 : ∀ p q : charVerts l 1,
      ReflTransGen (reuseCounterexamplePostChar0Net.digraph.induce (charVerts l 1)).Adj p q →
      p.1 = .inl 4 → q.1 = .inl 4 := by
    intro p q hpq
    induction hpq with
    | refl => exact id
    | @tail a b _ hab ih =>
      intro ha
      have ha4 := ih ha
      rw [Digraph.induce_adj, reuseCounterexamplePostChar0Net_adj_iff] at hab
      obtain ⟨xa, _⟩ := a
      obtain ⟨xb, _⟩ := b
      dsimp at ha4
      subst ha4
      cases xb with
      | inl y =>
        exfalso
        have hadj_4y := hab.1
        dsimp only [reuseCounterexampleInitNet, reuseCounterexampleTree] at hadj_4y
        rcases hadj_4y with ⟨h4, _⟩ | ⟨h4, _⟩ | ⟨h4, _⟩
        · exact absurd h4 (by decide)
        · exact absurd h4 (by decide)
        · exact absurd h4 (by decide)
      | inr b =>
        cases b with
        | false => simp at hab
        | true => simp at hab
  have h45 := hgen5 ⟨.inl 4, h1_mem_4⟩ ⟨.inl 5, h1_mem_5⟩ h5_reach rfl
  simp at h45

end Algorithm2ReuseCounterexample

section ComplexityAndReconstructionDiscrepancies

/-- Discrepancy witness for `preprint_ptn.tex` line 762 (`\label{thm:greedyalg-is-ok}` proof):
substituting `n = k * s + (2 * s - 1)` into `k * n ^ 2` yields a cubic-in-`k`, quadratic-in-`s`
quantity that dominates `M * (k ^ 2 * s + k * s ^ 2)` for every constant `M : ℕ` (witnessed at
`k = 2 * M + 2`, `s = 2 * M + 2`). -/
theorem theorem8_line762_missing_square_discrepancy (M : ℕ) :
    ∃ k s : ℕ, 1 ≤ k ∧ 1 ≤ s ∧
      M * (k ^ 2 * s + k * s ^ 2) < k * (k * s + (2 * s - 1)) ^ 2 := by
  refine ⟨2 * M + 2, 2 * M + 2, by omega, by omega, ?_⟩
  set m := 2 * M + 2
  have hm_ge : 2 ≤ m := by
    omega
  have hsub : m * m ≤ m * m + (2 * m - 1) := Nat.le_add_right _ _
  have hsq : (m * m) ^ 2 ≤ (m * m + (2 * m - 1)) ^ 2 := Nat.pow_le_pow_left hsub 2
  have hstrict : M * (m ^ 2 * m + m * m ^ 2) < m * (m * m) ^ 2 := by
    have hlhs : M * (m ^ 2 * m + m * m ^ 2) = (2 * M) * m ^ 3 := by
      ring
    have hrhs : m * (m * m) ^ 2 = m ^ 2 * m ^ 3 := by
      ring
    rw [hlhs, hrhs]
    have hm3_pos : 0 < m ^ 3 := by
      positivity
    have hlt_coeff : 2 * M < m ^ 2 := by
      dsimp [m]
      nlinarith
    exact Nat.mul_lt_mul_of_pos_right hlt_coeff hm3_pos
  exact lt_of_lt_of_le hstrict (Nat.mul_le_mul_left m hsq)

/-- Necessary conditions for a set of taxa `S ⊆ 2^𝒞` on `k` characters to admit any explaining
tree-based network `(G, l)` whose leaf labels belong to `S`: `S` must be non-empty, and every
character `c : Fin k` must appear in at least one taxon `s ∈ S` (by single-origin non-emptiness
`HasUniqueOrigin` and no-loss propagation `IsNoLoss` along `G.support` to a leaf). -/
theorem ptn_reconstruction_necessary_conditions {V : Type*} [Fintype V] {k : ℕ}
    (G : TreeBasedNetwork V) (S : Finset (Finset (Fin k)))
    (leafChars : V → Finset (Fin k)) (l : CharLabeling V (Fin k))
    (hexp : Explains G leafChars l)
    (hS_map : ∀ u ∈ networkLeaves G.digraph, leafChars u ∈ S) :
    S.Nonempty ∧ ∀ c : Fin k, ∃ s ∈ S, c ∈ s := by
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw_leaf, _⟩ :=
      exists_leaf_reachable_support G (networkRoot G.isBinaryNetwork_digraph)
    exact ⟨leafChars w, hS_map w hw_leaf⟩
  · intro c
    obtain ⟨r, ⟨hr_mem, _⟩, _⟩ := hexp.2.2 c
    obtain ⟨w, hw_leaf, hrw⟩ := exists_leaf_reachable_support G r
    have hcw : c ∈ l w := hexp.2.1.subset_of_reflTransGen hrw hr_mem
    rw [hexp.1 w hw_leaf] at hcw
    exact ⟨leafChars w, hS_map w hw_leaf, hcw⟩

/-- No finite tree-based network can map its leaves into the empty taxon set `S = ∅`. -/
theorem not_exists_ptn_of_empty_taxa (k : ℕ) :
    ¬ ∃ (n : ℕ) (G : TreeBasedNetwork (Fin n)) (leafChars : Fin n → Finset (Fin k))
        (l : CharLabeling (Fin n) (Fin k)),
        Explains G leafChars l ∧
        ∀ u ∈ networkLeaves G.digraph, leafChars u ∈ (∅ : Finset (Finset (Fin k))) := by
  rintro ⟨n, G, leafChars, l, hexp, hmap⟩
  obtain ⟨⟨s, hs⟩, _⟩ := ptn_reconstruction_necessary_conditions G ∅ leafChars l hexp hmap
  exact Finset.notMem_empty s hs

/-- On `k = 1` character, the non-empty taxon set `S = {∅}` (where character `0` is absent from
every taxon in `S`) admits no explaining PTN under Definition 1 (`HasUniqueOrigin` requires a
vertex in `V_0(l)`, which propagates by `IsNoLoss` to at least one leaf). -/
theorem not_exists_ptn_of_singleton_empty_taxon :
    ¬ ∃ (n : ℕ) (G : TreeBasedNetwork (Fin n)) (leafChars : Fin n → Finset (Fin 1))
        (l : CharLabeling (Fin n) (Fin 1)),
        Explains G leafChars l ∧
        ∀ u ∈ networkLeaves G.digraph, leafChars u ∈ ({∅} : Finset (Finset (Fin 1))) := by
  rintro ⟨n, G, leafChars, l, hexp, hmap⟩
  obtain ⟨_, hchar⟩ := ptn_reconstruction_necessary_conditions G {∅} leafChars l hexp hmap
  obtain ⟨s, hs, h0s⟩ := hchar 0
  rw [Finset.mem_singleton] at hs
  rw [hs] at h0s
  exact Finset.notMem_empty 0 h0s

/-- For every `k ≥ 2`, the transfer bound `2 ^ k - k - 1` proved in line 900 of `preprint_ptn.tex`
is strictly smaller than the `2 ^ k - (k - 1)` expression printed in the statement of Lemma 11
(line 873), and `2 ^ k - k - 1 ≤ 2 ^ k - (k - 1)` holds for all `k : ℕ`. -/
theorem lemma11_bound_strict_lt_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    2 ^ k - k - 1 < 2 ^ k - (k - 1) := by
  have hk_lt : k + 1 ≤ 2 ^ k := by
    induction k with
    | zero => omega
    | succ m ih =>
      rcases lt_or_ge m 2 with hm2 | hm2
      · interval_cases m
        · omega
        · norm_num
      · have ihm := ih hm2
        rw [Nat.pow_succ]
        omega
  omega

end ComplexityAndReconstructionDiscrepancies

end Papers.arxiv_2312_02962
