module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Lopuhaä-Zwakenberg, Mariëlle
   Stoelinga, "Cost-damage analysis of attack trees", arXiv:2304.05812 (v1),
   https://arxiv.org/abs/2304.05812. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_05812.DTrip

import Mathlib.Tactic.NormNum

/-!
# Bottom-Up Cost-Damage Analysis for Deterministic Treelike Attack Trees

Formalizes the bottom-up Pareto-front algorithm of Lopuhaä-Zwakenberg and Stoelinga
(*Cost-damage analysis of attack trees*, `arXiv:2304.05812v1`, Section 6.1–6.2 and Appendix E):

- **Sub-attack tree evaluation (`CdAttackTree.evalSubtreeTriple`)**: extended attribute triples
  `EA_v(x) = (ĉ_v(x), d̂_v(x), S(x, v)) ∈ DTrip`, additive tree-decomposition Equations (4)–(5)
  (`totalCost_subtree_eq_add`, `totalDamage_subtree_eq_add`), gate combination identities
  (`range_evalSubtreeTriple_bas`, `range_evalSubtreeTriple_or`, `range_evalSubtreeTriple_and`), and
  root projection (`toAttrPair_image_range_evalSubtreeTriple_root`).
- **Bottom-up Pareto front (`CdAttackTree.incompleteDetPF`)**: recursive definition `C_U^D(v)` along
  `AttackTree.wellFounded_revTransGen`, together with the characterization
  `paretoMin_incompleteDetPF_eq`, exact internal-node and positive-cost equality
  (`incompleteDetPF_eq_minU_of_ne_bas`, `incompleteDetPF_eq_minU_of_pos_cost`), and correctness for
  DgC (`dgc_eq_sup_incompleteDetPF`), CDPF
  (`cdpf_eq_paretoMin_proj_incompleteDetPF`), and CgD
  (`cgd_eq_inf_incompleteDetPF`).
- **Factory tree walkthrough (Section 6.1)**: explicit
  bottom-up verification on `factoryCD` for `U = ∞` and `U = 2`.

## Main declarations

- `Papers.arxiv_2304_05812.CdAttackTree.evalSubtreeTriple`,
  `Papers.arxiv_2304_05812.CdAttackTree.incompleteDetPF`
  - `Papers.arxiv_2304_05812.CdAttackTree.paretoMin_incompleteDetPF_eq`,
    `Papers.arxiv_2304_05812.CdAttackTree.dgc_eq_sup_incompleteDetPF`,
    `Papers.arxiv_2304_05812.CdAttackTree.cdpf_eq_paretoMin_proj_incompleteDetPF`,
    `Papers.arxiv_2304_05812.CdAttackTree.cgd_eq_inf_incompleteDetPF`,
    `Papers.arxiv_2304_05812.incompleteDetPF_bas_ne_minU_zero_cost`
- `Papers.arxiv_2304_05812.factoryAT_isTreelike`, `Papers.arxiv_2304_05812.factoryAT_isBinary`,
  `Papers.arxiv_2304_05812.factoryCD_incompleteDetPF_dr`,
  `Papers.arxiv_2304_05812.factoryCD_incompleteDetPF_ps`,
  `Papers.arxiv_2304_05812.factoryCD_dgc_two_via_incompleteDetPF`

## Source correspondence

- `camready_heavy.tex` (`arXiv:2304.05812v1`, Section 6.1–6.2, Appendix E):
  - Eqs. (4)–(5) (L527–528): `CdAttackTree.totalCost_subtree_eq_add`,
    `CdAttackTree.totalDamage_subtree_eq_add`
  - Section 6.1 (`C_U^D` definition, L574–584): `CdAttackTree.incompleteDetPF`,
    `incompleteDetPF_bas`, `incompleteDetPF_or`, `incompleteDetPF_and`
  - Lemma 2 & Theorem 10 (deterministic case, L1356–1401, L1437–1458):
    `CdAttackTree.range_evalSubtreeTriple_{bas,or,and}`,
    `CdAttackTree.paretoMin_incompleteDetPF_eq`,
    `CdAttackTree.incompleteDetPF_eq_minU_of_ne_bas`,
    `CdAttackTree.incompleteDetPF_eq_minU_of_pos_cost`
  - Theorem 3 (L586–589): `CdAttackTree.dgc_eq_sup_incompleteDetPF`
  - Theorem 4 (L591–593): `CdAttackTree.cdpf_eq_paretoMin_proj_incompleteDetPF`
  - Example 3, Section 6.1 diagram (L547–566, L595–619):
    `factoryCD_combAndSet_dr`, `factoryCD_dr_lt`, `factoryCD_incompleteDetPF_{pb,fd,ca,dr,ps}`,
    `factoryCD_cdpf_via_incompleteDetPF`, `factoryCD_incompleteDetPF_two_ps`,
    `factoryCD_dgc_two_via_incompleteDetPF`

## Formalization Notes

At a basic attack step `v` with `C.cost v = 0` and `(0 : WithTop NNReal) ≤ U`, the literal
recursive formula for `C_U^D(v)` retains both `⟨0, 0, false⟩` and `⟨0, d(v), true⟩` even though
`⟨0, d(v), true⟩ < ⟨0, 0, false⟩` in `DTrip` when `0 < d(v)` (witnessed on a binary treelike
1-node cd-AT by `incompleteDetPF_bas_ne_minU_zero_cost`); consequently `incompleteDetPF C U v`
agrees with `minU U (Set.range (evalSubtreeTriple v))` up to `paretoMin` at BAS leaves
(`paretoMin_incompleteDetPF_eq`), and matches identically at all internal nodes
(`incompleteDetPF_eq_minU_of_ne_bas`) and whenever all BAS costs are positive
(`incompleteDetPF_eq_minU_of_pos_cost`). Both Theorem 3 and Theorem 4 hold unconditionally.
-/

public section

namespace Papers.arxiv_2304_05812

open Finset Function Relation

namespace AttackTree

section TreeHelpers
variable {V : Type*}

private lemma adj_subtree_iff {T : AttackTree V} {v : V} {a b : T.subtreeNodes v} :
    (T.subtree v).graph.Adj a b ↔ T.graph.Adj a.1 b.1 :=
  Digraph.induce_adj

private lemma pair_eq_or_swap {v₁ v₂ w₁ w₂ : V} (hne : v₁ ≠ v₂)
    (h1 : ∀ w : V, (w = w₁ ∨ w = w₂) ↔ (w = v₁ ∨ w = v₂)) :
    (w₁ = v₁ ∧ w₂ = v₂) ∨ (w₁ = v₂ ∧ w₂ = v₁) := by
  have hw1 := (h1 w₁).mp (.inl rfl)
  have hw2 := (h1 w₂).mp (.inr rfl)
  have hv1 := (h1 v₁).mpr (.inl rfl)
  have hv2 := (h1 v₂).mpr (.inr rfl)
  rcases hw1 with rfl | rfl
  · rcases hw2 with rfl | rfl
    · exact False.elim (hv2.elim (fun h ↦ hne h.symm) (fun h ↦ hne h.symm))
    · exact .inl ⟨rfl, rfl⟩
  · rcases hw2 with rfl | rfl
    · exact .inr ⟨rfl, rfl⟩
    · exact False.elim (hv1.elim hne hne)

/-- Children adjacency witnesses from a two-element child characterization. -/
lemma adj_of_forall_two_children {T : AttackTree V} {v v₁ v₂ : V}
    (hch : ∀ w : V, T.graph.Adj v w ↔ w = v₁ ∨ w = v₂) :
    T.graph.Adj v v₁ ∧ T.graph.Adj v v₂ :=
  ⟨(hch v₁).mpr (.inl rfl), (hch v₂).mpr (.inr rfl)⟩

/-- Descendant-set decomposition at a node `v` with exactly two children `v₁, v₂`. -/
lemma subtreeNodes_eq_of_forall_two_children {T : AttackTree V} {v v₁ v₂ : V}
    (hch : ∀ w : V, T.graph.Adj v w ↔ w = v₁ ∨ w = v₂) :
    T.subtreeNodes v = insert v (T.subtreeNodes v₁ ∪ T.subtreeNodes v₂) := by
  have ⟨hv₁, hv₂⟩ := adj_of_forall_two_children hch
  ext w
  simp only [mem_subtreeNodes_iff, Set.mem_insert_iff, Set.mem_union]
  refine ⟨fun hvw ↦ ?_, ?_⟩
  · rcases hvw.cases_head with rfl | ⟨u, hvu, huw⟩
    · exact .inl rfl
    · rcases (hch u).mp hvu with rfl | rfl <;> simp [huw]
  · rintro (rfl | h | h); exacts [.refl, .head hv₁ h, .head hv₂ h]

/-- Reachability equivalence between `T.subtree a` and `T` on vertices in `T.subtreeNodes a`. -/
lemma reflTransGen_induce_subtree_iff {T : AttackTree V}
    {a u w : V} (hu : u ∈ T.subtreeNodes a) (hw : w ∈ T.subtreeNodes a) :
    ReflTransGen (T.subtree a).graph.Adj ⟨u, hu⟩ ⟨w, hw⟩ ↔ ReflTransGen T.graph.Adj u w := by
  constructor
  · suffices ∀ {x' y' : T.subtreeNodes a},
        ReflTransGen (T.subtree a).graph.Adj x' y' → ReflTransGen T.graph.Adj x'.1 y'.1 from
      this
    intro x' y' h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail (adj_subtree_iff.mp hbc)
  · intro h; induction h with
    | refl => exact .refl
    | @tail b c hub hbc ih => exact (ih (hu.trans hub)).tail (adj_subtree_iff.mpr hbc)

/-- Adjacency-level witness of two distinct children at an internal node of a binary AT. -/
lemma exists_two_children_adj [Fintype V] {T : AttackTree V} (hbin : T.IsBinary) {v : V}
    (hv : T.nodeType v ≠ .bas) :
    ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ ∀ w : V, T.graph.Adj v w ↔ w = v₁ ∨ w = v₂ := by
  classical
  obtain ⟨v₁, v₂, hne, hch⟩ := T.exists_two_children_of_isBinary hbin hv
  exact ⟨v₁, v₂, hne, fun w ↦ by
    rw [← mem_children_iff, hch, Finset.mem_insert, Finset.mem_singleton]⟩

/-- Canonical bijection between the BASs of `T.subtree v` and the disjoint union of the BASs of
`T.subtree v₁` and `T.subtree v₂` at an internal node `v` with distinct children `v₁, v₂` in a
treelike attack tree. -/
noncomputable def subtreeBasEquiv {T : AttackTree V} (htree : T.IsTreelike) {v v₁ v₂ : V}
    (hv_ne : T.nodeType v ≠ .bas) (hne : v₁ ≠ v₂)
    (hch : ∀ w : V, T.graph.Adj v w ↔ w = v₁ ∨ w = v₂) :
    (T.subtree v).Bas ≃ (T.subtree v₁).Bas ⊕ (T.subtree v₂).Bas := by
  classical
  have ⟨hv₁, hv₂⟩ := adj_of_forall_two_children hch
  have ⟨hdisj, _, _⟩ := T.disjoint_subtreeNodes_of_isTreelike htree hv₁ hv₂ hne
  have hsub := subtreeNodes_eq_of_forall_two_children hch
  have hsplit :
      ∀ b : (T.subtree v).Bas, b.1.1 ∈ T.subtreeNodes v₁ ∨ b.1.1 ∈ T.subtreeNodes v₂ := by
    intro b
    have hb : b.1.1 ∈ insert v (T.subtreeNodes v₁ ∪ T.subtreeNodes v₂) := hsub ▸ b.1.2
    rw [Set.mem_insert_iff, Set.mem_union] at hb
    exact hb.elim (fun heq ↦ absurd (heq ▸ b.2) hv_ne) id
  refine
    { toFun := fun b ↦
        if h1 : b.1.1 ∈ T.subtreeNodes v₁ then .inl ⟨⟨b.1.1, h1⟩, b.2⟩
        else .inr ⟨⟨b.1.1, (hsplit b).resolve_left h1⟩, b.2⟩
      invFun := fun
        | .inl b₁ => ⟨⟨b₁.1.1, (ReflTransGen.single hv₁).trans b₁.1.2⟩, b₁.2⟩
        | .inr b₂ => ⟨⟨b₂.1.1, (ReflTransGen.single hv₂).trans b₂.1.2⟩, b₂.2⟩
      left_inv := fun b ↦ by
        dsimp only
        split_ifs with h1 <;> rfl
      right_inv := fun
        | .inl b₁ => by
          dsimp only
          rw [dite_eq_left b₁.1.2]
        | .inr b₂ => by
          dsimp only
          rw [dite_eq_right (Set.disjoint_right.mp hdisj b₂.1.2)] }

/-- Canonical decomposition of attacks on `T.subtree v` into pairs of attacks on `T.subtree v₁`
and `T.subtree v₂` at an internal node `v` with distinct children `v₁, v₂` in a treelike AT. -/
noncomputable def subtreeAttackEquiv {T : AttackTree V} (htree : T.IsTreelike) {v v₁ v₂ : V}
    (hv_ne : T.nodeType v ≠ .bas) (hne : v₁ ≠ v₂)
    (hch : ∀ w : V, T.graph.Adj v w ↔ w = v₁ ∨ w = v₂) :
    (T.subtree v).Attack ≃ (T.subtree v₁).Attack × (T.subtree v₂).Attack where
  toFun x :=
    (fun b₁ ↦ x ⟨⟨b₁.1.1,
        (ReflTransGen.single (adj_of_forall_two_children hch).1).trans b₁.1.2⟩, b₁.2⟩,
     fun b₂ ↦ x ⟨⟨b₂.1.1,
        (ReflTransGen.single (adj_of_forall_two_children hch).2).trans b₂.1.2⟩, b₂.2⟩)
  invFun p b := match subtreeBasEquiv htree hv_ne hne hch b with
    | .inl b₁ => p.1 b₁ | .inr b₂ => p.2 b₂
  left_inv x := by
    ext b
    dsimp only
    rcases h : subtreeBasEquiv htree hv_ne hne hch b with b₁ | b₂
    · exact congrArg x ((subtreeBasEquiv htree hv_ne hne hch).symm_apply_eq.mpr h.symm)
    · exact congrArg x ((subtreeBasEquiv htree hv_ne hne hch).symm_apply_eq.mpr h.symm)
  right_inv p := by
    ext1 <;> ext b <;> dsimp only
    · have h : subtreeBasEquiv htree hv_ne hne hch
          ((subtreeBasEquiv htree hv_ne hne hch).symm (.inl b)) = .inl b :=
        (subtreeBasEquiv htree hv_ne hne hch).apply_symm_apply (.inl b)
      exact congrArg (fun s ↦ match s with | .inl b₁ => p.1 b₁ | .inr b₂ => p.2 b₂) h
    · have h : subtreeBasEquiv htree hv_ne hne hch
          ((subtreeBasEquiv htree hv_ne hne hch).symm (.inr b)) = .inr b :=
        (subtreeBasEquiv htree hv_ne hne hch).apply_symm_apply (.inr b)
      exact congrArg (fun s ↦ match s with | .inl b₁ => p.1 b₁ | .inr b₂ => p.2 b₂) h

private def rootAttackEquiv (T : AttackTree V) : T.Attack ≃ (T.subtree T.root).Attack where
  toFun x b := x ⟨b.1.1, b.2⟩
  invFun x b := x ⟨⟨b.1, T.reachable_from_root b.1⟩, b.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end TreeHelpers

section SubtreeStructureHelpers
variable {V : Type*} [Finite V]

private lemma structureFun_subtree_trans {T : AttackTree V} {v a : V} (ha : T.graph.Adj v a)
    (x : (T.subtree v).Attack) (w : T.subtreeNodes a) :
    (T.subtree a).structureFun
        (fun b ↦ x ⟨⟨b.1.1, (ReflTransGen.single ha).trans b.1.2⟩, b.2⟩) w =
      (T.subtree v).structureFun x ⟨w.1, (ReflTransGen.single ha).trans w.2⟩ := by
  rcases w with ⟨w, hw⟩
  induction w using (wellFounded_revTransGen T).induction with
  | h w ih =>
    cases hwt : T.nodeType w with
    | bas =>
      rw [structureFun_bas _ (show (T.subtree a).nodeType ⟨w, hw⟩ = .bas from hwt),
        structureFun_bas _
          (show (T.subtree v).nodeType ⟨w, (ReflTransGen.single ha).trans hw⟩ = .bas from hwt)]
    | or =>
      apply Bool.eq_iff_iff.mpr
      rw [structureFun_or_eq_true _ (show (T.subtree a).nodeType ⟨w, hw⟩ = .or from hwt),
        structureFun_or_eq_true _
          (show (T.subtree v).nodeType ⟨w, (ReflTransGen.single ha).trans hw⟩ = .or from hwt)]
      simp only [adj_subtree_iff, Subtype.exists]
      refine ⟨fun ⟨u, hua, hwu, h⟩ ↦ ⟨u, (ReflTransGen.single ha).trans hua, hwu,
          (ih u (TransGen.single hwu) hua).symm ▸ h⟩,
        fun ⟨u, _, hwu, h⟩ ↦ ⟨u, hw.tail hwu, hwu,
          (ih u (TransGen.single hwu) (hw.tail hwu)).symm ▸ h⟩⟩
    | and =>
      apply Bool.eq_iff_iff.mpr
      rw [structureFun_and_eq_true _ (show (T.subtree a).nodeType ⟨w, hw⟩ = .and from hwt),
        structureFun_and_eq_true _
          (show (T.subtree v).nodeType ⟨w, (ReflTransGen.single ha).trans hw⟩ = .and from hwt)]
      simp only [adj_subtree_iff, Subtype.forall]
      refine ⟨fun hall u _ hwu ↦
          (ih u (TransGen.single hwu) (hw.tail hwu)).symm ▸ hall u (hw.tail hwu) hwu,
        fun hall u hua hwu ↦
          (ih u (TransGen.single hwu) hua).symm ▸ hall u ((ReflTransGen.single ha).trans hua) hwu⟩

private lemma structureFun_subtree_gate (T : AttackTree V) {v v₁ v₂ : V}
    (hch : ∀ w : V, T.graph.Adj v w ↔ w = v₁ ∨ w = v₂) (x : (T.subtree v).Attack) :
    (T.nodeType v = .or →
      (T.subtree v).structureFun x (T.subtree v).root =
        ((T.subtree v).structureFun x
            ⟨v₁, ReflTransGen.single (adj_of_forall_two_children hch).1⟩ ||
         (T.subtree v).structureFun x
            ⟨v₂, ReflTransGen.single (adj_of_forall_two_children hch).2⟩)) ∧
    (T.nodeType v = .and →
      (T.subtree v).structureFun x (T.subtree v).root =
        ((T.subtree v).structureFun x
            ⟨v₁, ReflTransGen.single (adj_of_forall_two_children hch).1⟩ &&
         (T.subtree v).structureFun x
            ⟨v₂, ReflTransGen.single (adj_of_forall_two_children hch).2⟩)) := by
  have ⟨hv₁, hv₂⟩ := adj_of_forall_two_children hch
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · apply Bool.eq_iff_iff.mpr
    rw [structureFun_or_eq_true x (show (T.subtree v).nodeType (T.subtree v).root = .or
      from hv), Bool.or_eq_true]
    simp only [adj_subtree_iff, Subtype.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, _, hvw, hwt⟩
      rcases (hch w).mp hvw with rfl | rfl
      exacts [.inl hwt, .inr hwt]
    · rintro (h1 | h2)
      exacts [⟨v₁, ReflTransGen.single hv₁, hv₁, h1⟩, ⟨v₂, ReflTransGen.single hv₂, hv₂, h2⟩]
  · apply Bool.eq_iff_iff.mpr
    rw [structureFun_and_eq_true x (show (T.subtree v).nodeType (T.subtree v).root = .and
      from hv), Bool.and_eq_true]
    simp only [adj_subtree_iff, Subtype.forall]
    refine ⟨fun h ↦ ⟨h v₁ (ReflTransGen.single hv₁) hv₁, h v₂ (ReflTransGen.single hv₂) hv₂⟩, ?_⟩
    rintro ⟨h1, h2⟩ w _ hvw
    rcases (hch w).mp hvw with rfl | rfl <;> assumption

end SubtreeStructureHelpers

end AttackTree

namespace CdAttackTree

section SubtreeDecomp
variable {V : Type*}

private lemma subtree_totalCost_eq (C : CdAttackTree V) (v : V)
    [Fintype (C.tree.subtreeNodes v)] (x : (C.tree.subtree v).Attack) :
    (C.subtree v).totalCost x =
      ∑ b : (C.tree.subtree v).Bas,
        if x b then C.cost ⟨b.1.1, (show C.tree.nodeType b.1.1 = .bas from b.2)⟩ else 0 :=
  CdAttackTree.totalCost_def (C.subtree v) x

private lemma subtree_totalDamage_eq [Finite V] (C : CdAttackTree V) (v : V)
    [Fintype (C.tree.subtreeNodes v)] (x : (C.tree.subtree v).Attack) :
    (C.subtree v).totalDamage x =
      ∑ w : C.tree.subtreeNodes v,
        if (C.tree.subtree v).structureFun x w then C.damage w.1 else 0 :=
  CdAttackTree.totalDamage_def (C.subtree v) x

/-- Additive decomposition of total sub-AT cost across two distinct children in a treelike AT:
`ĉ_v(x) = ĉ_{v₁}(x₁) + ĉ_{v₂}(x₂)`. -/
theorem totalCost_subtree_eq_add (C : CdAttackTree V) (htree : C.tree.IsTreelike) {v v₁ v₂ : V}
    (hv_ne : C.tree.nodeType v ≠ .bas) (hne : v₁ ≠ v₂)
    (hch : ∀ w : V, C.tree.graph.Adj v w ↔ w = v₁ ∨ w = v₂)
    [Fintype (C.tree.subtreeNodes v)] [Fintype (C.tree.subtreeNodes v₁)]
    [Fintype (C.tree.subtreeNodes v₂)] (x : (C.tree.subtree v).Attack) :
    (C.subtree v).totalCost x =
      (C.subtree v₁).totalCost ((AttackTree.subtreeAttackEquiv htree hv_ne hne hch x).1) +
      (C.subtree v₂).totalCost ((AttackTree.subtreeAttackEquiv htree hv_ne hne hch x).2) := by
  classical
  let e := AttackTree.subtreeBasEquiv htree hv_ne hne hch
  rw [subtree_totalCost_eq, subtree_totalCost_eq, subtree_totalCost_eq]
  refine (Fintype.sum_equiv e _ (fun s ↦ match s with
    | .inl b₁ =>
      if (AttackTree.subtreeAttackEquiv htree hv_ne hne hch x).1 b₁ then
        C.cost ⟨b₁.1.1, (show C.tree.nodeType b₁.1.1 = .bas from b₁.2)⟩
      else 0
    | .inr b₂ =>
      if (AttackTree.subtreeAttackEquiv htree hv_ne hne hch x).2 b₂ then
        C.cost ⟨b₂.1.1, (show C.tree.nodeType b₂.1.1 = .bas from b₂.2)⟩
      else 0) (fun b ↦ ?_)).trans (Fintype.sum_sum_type _)
  rcases h : e b with b₁ | b₂
  · exact congrArg
      (fun b' : (C.tree.subtree v).Bas ↦
        if x b' then C.cost ⟨b'.1.1, (show C.tree.nodeType b'.1.1 = .bas from b'.2)⟩ else 0)
      (e.symm_apply_eq.mpr h.symm).symm
  · exact congrArg
      (fun b' : (C.tree.subtree v).Bas ↦
        if x b' then C.cost ⟨b'.1.1, (show C.tree.nodeType b'.1.1 = .bas from b'.2)⟩ else 0)
      (e.symm_apply_eq.mpr h.symm).symm

/-- Additive decomposition of total sub-AT damage across two distinct children in a treelike AT:
`d̂_v(x) = d̂_{v₁}(x₁) + d̂_{v₂}(x₂) + S(x, v) · d(v)`. -/
theorem totalDamage_subtree_eq_add [Finite V] (C : CdAttackTree V) (htree : C.tree.IsTreelike)
    {v v₁ v₂ : V} (hv_ne : C.tree.nodeType v ≠ .bas) (hne : v₁ ≠ v₂)
    (hch : ∀ w : V, C.tree.graph.Adj v w ↔ w = v₁ ∨ w = v₂)
    [Fintype (C.tree.subtreeNodes v)] [Fintype (C.tree.subtreeNodes v₁)]
    [Fintype (C.tree.subtreeNodes v₂)] (x : (C.tree.subtree v).Attack) :
    (C.subtree v).totalDamage x =
      (C.subtree v₁).totalDamage ((AttackTree.subtreeAttackEquiv htree hv_ne hne hch x).1) +
      (C.subtree v₂).totalDamage ((AttackTree.subtreeAttackEquiv htree hv_ne hne hch x).2) +
      (if (C.tree.subtree v).structureFun x (C.tree.subtree v).root then C.damage v else 0) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have ⟨hv₁, hv₂⟩ := AttackTree.adj_of_forall_two_children hch
  have ⟨hdisj, hnot1, hnot2⟩ := C.tree.disjoint_subtreeNodes_of_isTreelike htree hv₁ hv₂ hne
  have hsub := AttackTree.subtreeNodes_eq_of_forall_two_children hch
  let S : Finset V := Finset.univ.filter (· ∈ C.tree.subtreeNodes v)
  let S₁ : Finset V := Finset.univ.filter (· ∈ C.tree.subtreeNodes v₁)
  let S₂ : Finset V := Finset.univ.filter (· ∈ C.tree.subtreeNodes v₂)
  have hS_eq : S = insert v (S₁ ∪ S₂) := by
    ext w
    simp only [S, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_union]
    rw [hsub, Set.mem_insert_iff, Set.mem_union]
  have hv_not : v ∉ S₁ ∪ S₂ := by
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact not_or.mpr ⟨hnot1, hnot2⟩
  have hS₁₂ : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
    Set.disjoint_left.mp hdisj (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2
  have hsum_v : (C.subtree v).totalDamage x =
      ∑ w ∈ S, if hw : w ∈ C.tree.subtreeNodes v then
        if (C.tree.subtree v).structureFun x ⟨w, hw⟩ then C.damage w else 0
      else 0 := by
    rw [subtree_totalDamage_eq]
    refine Finset.sum_bij (fun w _ ↦ w.1) (fun w _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ⟨⟨w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩)
      (fun w _ ↦ by rw [dite_eq_left w.2])
  have hsum_child : ∀ {a : V} (ha : C.tree.graph.Adj v a) [Fintype (C.tree.subtreeNodes a)]
      (xa : (C.tree.subtree a).Attack),
      (∀ w : C.tree.subtreeNodes a, (C.tree.subtree a).structureFun xa w =
        (C.tree.subtree v).structureFun x ⟨w.1, (ReflTransGen.single ha).trans w.2⟩) →
      (C.subtree a).totalDamage xa =
        ∑ w ∈ Finset.univ.filter (· ∈ C.tree.subtreeNodes a),
          if hw : w ∈ C.tree.subtreeNodes v then
            if (C.tree.subtree v).structureFun x ⟨w, hw⟩ then C.damage w else 0
          else 0 := by
    intro a ha _ xa hxa
    rw [subtree_totalDamage_eq]
    refine Finset.sum_bij (fun w _ ↦ w.1) (fun w _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ⟨⟨w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩)
      fun w _ ↦ by
        have hwv : w.1 ∈ C.tree.subtreeNodes v := (ReflTransGen.single ha).trans w.2
        rw [dite_eq_left hwv, ← hxa w]
  have hsum_v₁ := hsum_child hv₁ (AttackTree.subtreeAttackEquiv htree hv_ne hne hch x).1
    (AttackTree.structureFun_subtree_trans hv₁ x)
  have hsum_v₂ := hsum_child hv₂ (AttackTree.subtreeAttackEquiv htree hv_ne hne hch x).2
    (AttackTree.structureFun_subtree_trans hv₂ x)
  rw [hsum_v, hS_eq, Finset.sum_insert hv_not, Finset.sum_union hS₁₂, ← hsum_v₁, ← hsum_v₂,
    dite_eq_left (C.tree.self_mem_subtreeNodes v), add_comm]
  rfl

end SubtreeDecomp

section BottomUpDeterministic
variable {V : Type*} [Fintype V]

/-- Extended attribute triple evaluation on the sub-AT `C.subtree v`:
`EA_v(x) = (ĉ_v(x), d̂_v(x), S(x, v)) ∈ DTrip`. -/
noncomputable def evalSubtreeTriple (C : CdAttackTree V) (v : V)
    (x : (C.tree.subtree v).Attack) : DTrip :=
  let _ : Fintype (C.tree.subtreeNodes v) := Fintype.ofFinite _
  ⟨(C.subtree v).totalCost x, (C.subtree v).totalDamage x,
    (C.tree.subtree v).structureFun x (C.tree.subtree v).root⟩

/-- Definitional unfolding of `CdAttackTree.evalSubtreeTriple`. -/
lemma evalSubtreeTriple_def (C : CdAttackTree V) (v : V) (x : (C.tree.subtree v).Attack) :
    C.evalSubtreeTriple v x =
      let _ : Fintype (C.tree.subtreeNodes v) := Fintype.ofFinite _
      ⟨(C.subtree v).totalCost x, (C.subtree v).totalDamage x,
        (C.tree.subtree v).structureFun x (C.tree.subtree v).root⟩ := by rfl

private lemma evalSubtreeTriple_cost (C : CdAttackTree V) (v : V)
    [inst : Fintype (C.tree.subtreeNodes v)] (x : (C.tree.subtree v).Attack) :
    (C.evalSubtreeTriple v x).cost = (C.subtree v).totalCost x := by
  have hinst : Fintype.ofFinite (C.tree.subtreeNodes v) = inst := Subsingleton.elim _ _
  exact congrArg (fun i ↦ @totalCost _ i (C.subtree v) x) hinst

private lemma evalSubtreeTriple_damage (C : CdAttackTree V) (v : V)
    [inst : Fintype (C.tree.subtreeNodes v)] (x : (C.tree.subtree v).Attack) :
    (C.evalSubtreeTriple v x).damage = (C.subtree v).totalDamage x := by
  have hinst : Fintype.ofFinite (C.tree.subtreeNodes v) = inst := Subsingleton.elim _ _
  exact congrArg (fun i ↦ @totalDamage _ i (C.subtree v) x) hinst

@[simp]
theorem evalSubtreeTriple_reached (C : CdAttackTree V) (v : V) (x : (C.tree.subtree v).Attack) :
    (C.evalSubtreeTriple v x).reached =
      (C.tree.subtree v).structureFun x (C.tree.subtree v).root := by rfl

/-- The range of `C.evalSubtreeTriple v` is finite. -/
theorem range_evalSubtreeTriple_finite (C : CdAttackTree V) (v : V) :
    (Set.range (C.evalSubtreeTriple v)).Finite := Set.finite_range (C.evalSubtreeTriple v)

/-- At a basic attack step `v`, `Set.range (C.evalSubtreeTriple v)` consists of `(0, 0, false)` and
`(c(v), d(v), true)`. -/
theorem range_evalSubtreeTriple_bas (C : CdAttackTree V) {v : V} (hv : C.tree.nodeType v = .bas) :
    Set.range (C.evalSubtreeTriple v) =
      {⟨0, 0, false⟩, ⟨C.cost ⟨v, hv⟩, C.damage v, true⟩} := by
  classical
  let _ : Fintype (C.tree.subtreeNodes v) := Fintype.ofFinite _
  have hsub : ∀ w ∈ C.tree.subtreeNodes v, w = v := fun w hw ↦
    ((C.tree.bas_iff_isSink v).mp hv).eq_of_reflTransGen hw
  let v0 : C.tree.subtreeNodes v := ⟨v, .refl⟩
  let b0 : (C.tree.subtree v).Bas := ⟨v0, hv⟩
  have hunivV : (Finset.univ : Finset (C.tree.subtreeNodes v)) = {v0} := by
    ext ⟨w, hw⟩; simp [v0, hsub w hw]
  have hunivB : (Finset.univ : Finset (C.tree.subtree v).Bas) = {b0} := by
    ext ⟨⟨w, hw⟩, _⟩; simp [b0, v0, hsub w hw]
  have heval : ∀ x : (C.tree.subtree v).Attack, C.evalSubtreeTriple v x =
      if x b0 then ⟨C.cost ⟨v, hv⟩, C.damage v, true⟩ else ⟨0, 0, false⟩ := by
    intro x
    have hsf : (C.tree.subtree v).structureFun x (C.tree.subtree v).root = x b0 := by
      rw [show (C.tree.subtree v).root = v0 from rfl,
        AttackTree.structureFun_bas x (show (C.tree.subtree v).nodeType v0 = .bas from hv)]
    have hcost : (C.subtree v).totalCost x = if x b0 then C.cost ⟨v, hv⟩ else 0 := by
      rw [subtree_totalCost_eq]; simp only [hunivB, Finset.sum_singleton]
      cases h : x b0 <;> simp [b0, v0]
    have hdmg : (C.subtree v).totalDamage x = if x b0 then C.damage v else 0 := by
      rw [subtree_totalDamage_eq]; simp only [hunivV, Finset.sum_singleton]
      change (if (C.tree.subtree v).structureFun x (C.tree.subtree v).root then
        C.damage v else 0) = _
      rw [hsf]
    apply DTrip.ext
    · rw [evalSubtreeTriple_cost, hcost]; cases x b0 <;> simp
    · rw [evalSubtreeTriple_damage, hdmg]; cases x b0 <;> simp
    · rw [evalSubtreeTriple_reached, hsf]; cases x b0 <;> simp
  ext t
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ by rw [← hx, heval]; cases x b0 <;> simp, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨fun _ ↦ false, by rw [heval]; simp⟩
  · exact ⟨fun _ ↦ true, by rw [heval]; simp⟩

private lemma evalSubtreeTriple_gate_eq (C : CdAttackTree V) (htree : C.tree.IsTreelike)
    {v v₁ v₂ : V} (hv_ne : C.tree.nodeType v ≠ .bas) (hne : v₁ ≠ v₂)
    (hch : ∀ w : V, C.tree.graph.Adj v w ↔ w = v₁ ∨ w = v₂)
    (x : (C.tree.subtree v).Attack) :
    (C.tree.nodeType v = .or → C.evalSubtreeTriple v x =
      DTrip.combOr (C.damage v)
        (C.evalSubtreeTriple v₁ (AttackTree.subtreeAttackEquiv htree hv_ne hne hch x).1)
        (C.evalSubtreeTriple v₂ (AttackTree.subtreeAttackEquiv htree hv_ne hne hch x).2)) ∧
    (C.tree.nodeType v = .and → C.evalSubtreeTriple v x =
      DTrip.combAnd (C.damage v)
        (C.evalSubtreeTriple v₁ (AttackTree.subtreeAttackEquiv htree hv_ne hne hch x).1)
        (C.evalSubtreeTriple v₂ (AttackTree.subtreeAttackEquiv htree hv_ne hne hch x).2)) := by
  let _ : Fintype (C.tree.subtreeNodes v) := Fintype.ofFinite _
  let _ : Fintype (C.tree.subtreeNodes v₁) := Fintype.ofFinite _
  let _ : Fintype (C.tree.subtreeNodes v₂) := Fintype.ofFinite _
  have ⟨hv₁, hv₂⟩ := AttackTree.adj_of_forall_two_children hch
  have hb1 : (C.tree.subtree v₁).structureFun
      (AttackTree.subtreeAttackEquiv htree hv_ne hne hch x).1 (C.tree.subtree v₁).root =
      (C.tree.subtree v).structureFun x ⟨v₁, ReflTransGen.single hv₁⟩ :=
    AttackTree.structureFun_subtree_trans hv₁ x ⟨v₁, .refl⟩
  have hb2 : (C.tree.subtree v₂).structureFun
      (AttackTree.subtreeAttackEquiv htree hv_ne hne hch x).2 (C.tree.subtree v₂).root =
      (C.tree.subtree v).structureFun x ⟨v₂, ReflTransGen.single hv₂⟩ :=
    AttackTree.structureFun_subtree_trans hv₂ x ⟨v₂, .refl⟩
  have hgate := AttackTree.structureFun_subtree_gate C.tree hch x
  have hcost := totalCost_subtree_eq_add C htree hv_ne hne hch x
  have hdmg := totalDamage_subtree_eq_add C htree hv_ne hne hch x
  refine ⟨fun hor ↦ ?_, fun hand ↦ ?_⟩
  · have hreached : (C.tree.subtree v).structureFun x (C.tree.subtree v).root =
        ((C.evalSubtreeTriple v₁
            (AttackTree.subtreeAttackEquiv htree hv_ne hne hch x).1).reached ||
         (C.evalSubtreeTriple v₂
            (AttackTree.subtreeAttackEquiv htree hv_ne hne hch x).2).reached) := by
      rw [evalSubtreeTriple_reached, evalSubtreeTriple_reached, hb1, hb2]; exact hgate.1 hor
    apply DTrip.ext
    · rw [evalSubtreeTriple_cost, DTrip.combOr_cost, evalSubtreeTriple_cost, evalSubtreeTriple_cost]
      exact hcost
    · rw [evalSubtreeTriple_damage, DTrip.combOr_damage, evalSubtreeTriple_damage,
        evalSubtreeTriple_damage, ← hreached]
      exact hdmg
    · rw [DTrip.combOr_reached]
      exact hreached
  · have hreached : (C.tree.subtree v).structureFun x (C.tree.subtree v).root =
        ((C.evalSubtreeTriple v₁
            (AttackTree.subtreeAttackEquiv htree hv_ne hne hch x).1).reached &&
         (C.evalSubtreeTriple v₂
            (AttackTree.subtreeAttackEquiv htree hv_ne hne hch x).2).reached) := by
      rw [evalSubtreeTriple_reached, evalSubtreeTriple_reached, hb1, hb2]; exact hgate.2 hand
    apply DTrip.ext
    · rw [evalSubtreeTriple_cost, DTrip.combAnd_cost, evalSubtreeTriple_cost,
        evalSubtreeTriple_cost]
      exact hcost
    · rw [evalSubtreeTriple_damage, DTrip.combAnd_damage, evalSubtreeTriple_damage,
        evalSubtreeTriple_damage, ← hreached]
      exact hdmg
    · rw [DTrip.combAnd_reached]
      exact hreached

/-- Gate decomposition of `EA_v(A_v)` at an `OR`-gate:
`EA_v(A_v) = EA_{v₁}(A_{v₁}) ▽_{d(v)} EA_{v₂}(A_{v₂})`. -/
theorem range_evalSubtreeTriple_or (C : CdAttackTree V) (htree : C.tree.IsTreelike)
    {v v₁ v₂ : V} (hv : C.tree.nodeType v = .or) (hne : v₁ ≠ v₂)
    (hch : ∀ w : V, C.tree.graph.Adj v w ↔ w = v₁ ∨ w = v₂) :
    Set.range (C.evalSubtreeTriple v) =
      DTrip.combOrSet (C.damage v) (Set.range (C.evalSubtreeTriple v₁))
        (Set.range (C.evalSubtreeTriple v₂)) := by
  have hv_ne : C.tree.nodeType v ≠ .bas := by rw [hv]; decide
  let eqv := AttackTree.subtreeAttackEquiv htree hv_ne hne hch
  ext t
  simp only [Set.mem_range, DTrip.mem_combOrSet_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨(eqv x).1, rfl⟩, _, ⟨(eqv x).2, rfl⟩,
      ((evalSubtreeTriple_gate_eq C htree hv_ne hne hch x).1 hv).symm⟩
  · rintro ⟨_, ⟨x₁, rfl⟩, _, ⟨x₂, rfl⟩, rfl⟩
    exact ⟨eqv.symm (x₁, x₂), by
      rw [(evalSubtreeTriple_gate_eq C htree hv_ne hne hch (eqv.symm (x₁, x₂))).1 hv]
      simp [eqv]⟩

/-- Gate decomposition of `EA_v(A_v)` at an `AND`-gate:
`EA_v(A_v) = EA_{v₁}(A_{v₁}) △_{d(v)} EA_{v₂}(A_{v₂})`. -/
theorem range_evalSubtreeTriple_and (C : CdAttackTree V) (htree : C.tree.IsTreelike)
    {v v₁ v₂ : V} (hv : C.tree.nodeType v = .and) (hne : v₁ ≠ v₂)
    (hch : ∀ w : V, C.tree.graph.Adj v w ↔ w = v₁ ∨ w = v₂) :
    Set.range (C.evalSubtreeTriple v) =
      DTrip.combAndSet (C.damage v) (Set.range (C.evalSubtreeTriple v₁))
        (Set.range (C.evalSubtreeTriple v₂)) := by
  have hv_ne : C.tree.nodeType v ≠ .bas := by rw [hv]; decide
  let eqv := AttackTree.subtreeAttackEquiv htree hv_ne hne hch
  ext t
  simp only [Set.mem_range, DTrip.mem_combAndSet_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨(eqv x).1, rfl⟩, _, ⟨(eqv x).2, rfl⟩,
      ((evalSubtreeTriple_gate_eq C htree hv_ne hne hch x).2 hv).symm⟩
  · rintro ⟨_, ⟨x₁, rfl⟩, _, ⟨x₂, rfl⟩, rfl⟩
    exact ⟨eqv.symm (x₁, x₂), by
      rw [(evalSubtreeTriple_gate_eq C htree hv_ne hne hch (eqv.symm (x₁, x₂))).2 hv]
      simp [eqv]⟩

private lemma evalSubtreeTriple_root_toAttrPair (C : CdAttackTree V) (x : C.tree.Attack) :
    (C.evalSubtreeTriple C.tree.root (AttackTree.rootAttackEquiv C.tree x)).toAttrPair =
      C.evalAttr x := by
  classical
  let _ : Fintype (C.tree.subtreeNodes C.tree.root) := Fintype.ofFinite _
  let eV : V ≃ C.tree.subtreeNodes C.tree.root :=
    ⟨fun w ↦ ⟨w, C.tree.reachable_from_root w⟩, fun w ↦ w.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eB : C.tree.Bas ≃ (C.tree.subtree C.tree.root).Bas :=
    ⟨fun b ↦ ⟨⟨b.1, C.tree.reachable_from_root b.1⟩, b.2⟩, fun b ↦ ⟨b.1.1, b.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hcost :
      (C.subtree C.tree.root).totalCost (AttackTree.rootAttackEquiv C.tree x) = C.totalCost x := by
    rw [subtree_totalCost_eq, totalCost_def]
    exact (Fintype.sum_equiv eB _ _ fun _ ↦ rfl).symm
  have hdmg : (C.subtree C.tree.root).totalDamage (AttackTree.rootAttackEquiv C.tree x) =
      C.totalDamage x := by
    rw [subtree_totalDamage_eq, totalDamage_def]
    refine (Fintype.sum_equiv eV _ _ fun w ↦ ?_).symm
    have hsf := AttackTree.structureFun_subtree_eq C.tree.root x (eV w)
    exact congrArg (fun b : Bool ↦ if b then C.damage w else 0) hsf.symm
  apply AttrPair.ext
  · rw [DTrip.toAttrPair_cost, evalSubtreeTriple_cost, evalAttr_cost, hcost]
  · rw [DTrip.toAttrPair_damage, evalSubtreeTriple_damage, evalAttr_damage, hdmg]

/-- At the root `R_T`, projecting `EA_{R_T}(A_{R_T})` onto `AttrPair` recovers `evalAttr(A)`. -/
theorem toAttrPair_image_range_evalSubtreeTriple_root (C : CdAttackTree V) :
    DTrip.toAttrPair '' Set.range (C.evalSubtreeTriple C.tree.root) = Set.range C.evalAttr := by
  ext p
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨x', rfl⟩, rfl⟩
    refine ⟨(AttackTree.rootAttackEquiv C.tree).symm x', ?_⟩
    have h := evalSubtreeTriple_root_toAttrPair C ((AttackTree.rootAttackEquiv C.tree).symm x')
    rw [(AttackTree.rootAttackEquiv C.tree).apply_symm_apply x'] at h
    exact h.symm
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨AttackTree.rootAttackEquiv C.tree x, rfl⟩, evalSubtreeTriple_root_toAttrPair C x⟩

end BottomUpDeterministic

section IncompleteDetPF
variable {V : Type*}

/-- Auxiliary well-founded recursion for `CdAttackTree.incompleteDetPF`. -/
noncomputable def incompleteDetPFAux [Finite V] (C : CdAttackTree V) (U : WithTop NNReal) :
    V → Set DTrip := by
  classical
  exact (C.tree.wellFounded_revTransGen).fix fun v rec ↦
    if h : C.tree.nodeType v = .bas then
      if (C.cost ⟨v, h⟩ : WithTop NNReal) ≤ U then
        {⟨0, 0, false⟩, ⟨C.cost ⟨v, h⟩, C.damage v, true⟩}
      else
        {⟨0, 0, false⟩}
    else if hpair : ∃ p : V × V, p.1 ≠ p.2 ∧ ∀ w : V, C.tree.graph.Adj v w ↔ w = p.1 ∨ w = p.2
    then
      let p := Classical.choose hpair
      have hp : p.1 ≠ p.2 ∧ ∀ w : V, C.tree.graph.Adj v w ↔ w = p.1 ∨ w = p.2 :=
        Classical.choose_spec hpair
      have h1 : TransGen C.tree.graph.Adj v p.1 := TransGen.single ((hp.2 p.1).mpr (.inl rfl))
      have h2 : TransGen C.tree.graph.Adj v p.2 := TransGen.single ((hp.2 p.2).mpr (.inr rfl))
      match C.tree.nodeType v with
      | .bas => ∅
      | .or => DTrip.minU U (DTrip.combOrSet (C.damage v) (rec p.1 h1) (rec p.2 h2))
      | .and => DTrip.minU U (DTrip.combAndSet (C.damage v) (rec p.1 h1) (rec p.2 h2))
    else ∅

/-- Bottom-up incomplete deterministic Pareto front `C_U^D(v) ⊆ DTrip` for a binary treelike cd-AT
and cost budget `U ∈ [0, ∞]`. -/
noncomputable def incompleteDetPF [Finite V] (C : CdAttackTree V) (U : WithTop NNReal) (v : V) :
    Set DTrip :=
  incompleteDetPFAux C U v

/-- Definitional unfolding of `CdAttackTree.incompleteDetPF`. -/
lemma incompleteDetPF_def [Finite V] (C : CdAttackTree V) (U : WithTop NNReal) (v : V) :
    C.incompleteDetPF U v = incompleteDetPFAux C U v := by rfl

/-- Base case of `incompleteDetPF` at a basic attack step `v`. -/
theorem incompleteDetPF_bas [Finite V] (C : CdAttackTree V) (U : WithTop NNReal) {v : V}
    (hv : C.tree.nodeType v = .bas) :
    C.incompleteDetPF U v =
      if (C.cost ⟨v, hv⟩ : WithTop NNReal) ≤ U then
        {⟨0, 0, false⟩, ⟨C.cost ⟨v, hv⟩, C.damage v, true⟩}
      else {⟨0, 0, false⟩} := by
  rw [C.incompleteDetPF_def, incompleteDetPFAux, WellFounded.fix_eq, dite_eq_left hv]

private lemma incompleteDetPF_gate_adj [Finite V] (C : CdAttackTree V) (U : WithTop NNReal)
    {v v₁ v₂ : V} (hv_ne : C.tree.nodeType v ≠ .bas) (hne : v₁ ≠ v₂)
    (hch : ∀ w : V, C.tree.graph.Adj v w ↔ w = v₁ ∨ w = v₂) :
    (C.tree.nodeType v = .or → C.incompleteDetPF U v =
      DTrip.minU U (DTrip.combOrSet (C.damage v)
        (C.incompleteDetPF U v₁) (C.incompleteDetPF U v₂))) ∧
    (C.tree.nodeType v = .and → C.incompleteDetPF U v =
      DTrip.minU U (DTrip.combAndSet (C.damage v)
        (C.incompleteDetPF U v₁) (C.incompleteDetPF U v₂))) := by
  have hpair : ∃ p : V × V, p.1 ≠ p.2 ∧ ∀ w : V, C.tree.graph.Adj v w ↔ w = p.1 ∨ w = p.2 :=
    ⟨(v₁, v₂), hne, hch⟩
  have hfix : C.incompleteDetPF U v =
      match C.tree.nodeType v with
      | .bas => ∅
      | .or => DTrip.minU U (DTrip.combOrSet (C.damage v)
          (C.incompleteDetPF U (Classical.choose hpair).1)
          (C.incompleteDetPF U (Classical.choose hpair).2))
      | .and => DTrip.minU U (DTrip.combAndSet (C.damage v)
          (C.incompleteDetPF U (Classical.choose hpair).1)
          (C.incompleteDetPF U (Classical.choose hpair).2)) := by
    rw [incompleteDetPF_def, incompleteDetPFAux, WellFounded.fix_eq, dite_eq_right hv_ne,
      dite_eq_left hpair]
    rfl
  have heq := AttackTree.pair_eq_or_swap hne
    fun w ↦ ((Classical.choose_spec hpair).2 w).symm.trans (hch w)
  refine ⟨fun hor ↦ ?_, fun hand ↦ ?_⟩
  · rw [hfix, hor]
    rcases heq with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · rw [hp1, hp2]
    · rw [hp1, hp2, DTrip.combOrSet_comm]
  · rw [hfix, hand]
    rcases heq with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · rw [hp1, hp2]
    · rw [hp1, hp2, DTrip.combAndSet_comm]

/-- Adjacency-form recursion for `incompleteDetPF` at a binary `OR`-gate `v`. -/
lemma incompleteDetPF_or_adj [Finite V] (C : CdAttackTree V) (U : WithTop NNReal)
    {v v₁ v₂ : V} (hv : C.tree.nodeType v = .or) (hne : v₁ ≠ v₂)
    (hch : ∀ w : V, C.tree.graph.Adj v w ↔ w = v₁ ∨ w = v₂) :
    C.incompleteDetPF U v =
      DTrip.minU U (DTrip.combOrSet (C.damage v)
        (C.incompleteDetPF U v₁) (C.incompleteDetPF U v₂)) :=
  (incompleteDetPF_gate_adj C U (by rw [hv]; decide) hne hch).1 hv

/-- Adjacency-form recursion for `incompleteDetPF` at a binary `AND`-gate `v`. -/
lemma incompleteDetPF_and_adj [Finite V] (C : CdAttackTree V) (U : WithTop NNReal)
    {v v₁ v₂ : V} (hv : C.tree.nodeType v = .and) (hne : v₁ ≠ v₂)
    (hch : ∀ w : V, C.tree.graph.Adj v w ↔ w = v₁ ∨ w = v₂) :
    C.incompleteDetPF U v =
      DTrip.minU U (DTrip.combAndSet (C.damage v)
        (C.incompleteDetPF U v₁) (C.incompleteDetPF U v₂)) :=
  (incompleteDetPF_gate_adj C U (by rw [hv]; decide) hne hch).2 hv

/-- Recursion equation for `incompleteDetPF` at a binary `OR`-gate `v`. -/
theorem incompleteDetPF_or [Fintype V] (C : CdAttackTree V) (U : WithTop NNReal) [DecidableEq V]
    {v v₁ v₂ : V} (hv : C.tree.nodeType v = .or) (hne : v₁ ≠ v₂)
    (hch : C.tree.children v = {v₁, v₂}) :
    C.incompleteDetPF U v =
      DTrip.minU U (DTrip.combOrSet (C.damage v)
        (C.incompleteDetPF U v₁) (C.incompleteDetPF U v₂)) :=
  incompleteDetPF_or_adj C U hv hne fun w ↦ by
    rw [← AttackTree.mem_children_iff, hch, Finset.mem_insert, Finset.mem_singleton]

/-- Recursion equation for `incompleteDetPF` at a binary `AND`-gate `v`. -/
theorem incompleteDetPF_and [Fintype V] (C : CdAttackTree V) (U : WithTop NNReal) [DecidableEq V]
    {v v₁ v₂ : V} (hv : C.tree.nodeType v = .and) (hne : v₁ ≠ v₂)
    (hch : C.tree.children v = {v₁, v₂}) :
    C.incompleteDetPF U v =
      DTrip.minU U (DTrip.combAndSet (C.damage v)
        (C.incompleteDetPF U v₁) (C.incompleteDetPF U v₂)) :=
  incompleteDetPF_and_adj C U hv hne fun w ↦ by
    rw [← AttackTree.mem_children_iff, hch, Finset.mem_insert, Finset.mem_singleton]

/-- `C.incompleteDetPF U v` is always a finite set of triples. -/
theorem incompleteDetPF_finite [Finite V] (C : CdAttackTree V) (U : WithTop NNReal) (v : V) :
    (C.incompleteDetPF U v).Finite := by
  induction v using (C.tree.wellFounded_revTransGen).induction with
  | h v ih =>
    by_cases hv : C.tree.nodeType v = .bas
    · rw [incompleteDetPF_bas C U hv]; split_ifs <;> simp
    · by_cases hpair : ∃ p : V × V, p.1 ≠ p.2 ∧
          ∀ w : V, C.tree.graph.Adj v w ↔ w = p.1 ∨ w = p.2
      · rcases hpair with ⟨⟨v₁, v₂⟩, hne, hch⟩
        have hf₁ := ih v₁ (TransGen.single ((hch v₁).mpr (.inl rfl)))
        have hf₂ := ih v₂ (TransGen.single ((hch v₂).mpr (.inr rfl)))
        cases hvt : C.tree.nodeType v
        · exact absurd hvt hv
        · rw [incompleteDetPF_or_adj C U hvt hne hch]
          exact DTrip.minU_finite (DTrip.combOrSet_finite hf₁ hf₂)
        · rw [incompleteDetPF_and_adj C U hvt hne hch]
          exact DTrip.minU_finite (DTrip.combAndSet_finite hf₁ hf₂)
      · rw [incompleteDetPF_def, incompleteDetPFAux, WellFounded.fix_eq, dite_eq_right hv,
          dite_eq_right hpair]
        exact Set.finite_empty

end IncompleteDetPF

section MainTheorems
variable {V : Type*} [Fintype V]

/-- At every node `v`, `C.incompleteDetPF U v` is contained in the budget-filtered sub-AT triples
`H_U(EA_v(A_v))`. -/
theorem incompleteDetPF_subset_filterBudget (C : CdAttackTree V) (htree : C.tree.IsTreelike)
    (hbin : C.tree.IsBinary) (U : WithTop NNReal) (v : V) :
    C.incompleteDetPF U v ⊆ DTrip.filterBudget U (Set.range (C.evalSubtreeTriple v)) := by
  induction v using (C.tree.wellFounded_revTransGen).induction with
  | h v ih =>
    cases hv : C.tree.nodeType v with
    | bas =>
      rw [incompleteDetPF_bas C U hv, DTrip.filterBudget_def, range_evalSubtreeTriple_bas C hv]
      split_ifs with hcU
      · rintro t (rfl | rfl)
        exacts [⟨.inl rfl, bot_le⟩, ⟨.inr rfl, hcU⟩]
      · rintro t ht
        rw [Set.mem_singleton_iff] at ht; subst ht
        exact ⟨.inl rfl, bot_le⟩
    | or =>
      obtain ⟨v₁, v₂, hne, hch⟩ := AttackTree.exists_two_children_adj hbin (by rw [hv]; decide)
      rw [incompleteDetPF_or_adj C U hv hne hch, range_evalSubtreeTriple_or C htree hv hne hch]
      intro t ht
      have ht' := DTrip.minU_subset_filterBudget _ _ ht
      rw [DTrip.mem_filterBudget_iff, DTrip.mem_combOrSet_iff] at ht' ⊢
      rcases ht' with ⟨⟨t₁, ht₁, t₂, ht₂, rfl⟩, hcU⟩
      exact ⟨⟨t₁, (DTrip.mem_filterBudget_iff.mp
          (ih v₁ (TransGen.single ((hch v₁).mpr (.inl rfl))) ht₁)).1,
        t₂, (DTrip.mem_filterBudget_iff.mp
          (ih v₂ (TransGen.single ((hch v₂).mpr (.inr rfl))) ht₂)).1, rfl⟩, hcU⟩
    | and =>
      obtain ⟨v₁, v₂, hne, hch⟩ := AttackTree.exists_two_children_adj hbin (by rw [hv]; decide)
      rw [incompleteDetPF_and_adj C U hv hne hch, range_evalSubtreeTriple_and C htree hv hne hch]
      intro t ht
      have ht' := DTrip.minU_subset_filterBudget _ _ ht
      rw [DTrip.mem_filterBudget_iff, DTrip.mem_combAndSet_iff] at ht' ⊢
      rcases ht' with ⟨⟨t₁, ht₁, t₂, ht₂, rfl⟩, hcU⟩
      exact ⟨⟨t₁, (DTrip.mem_filterBudget_iff.mp
          (ih v₁ (TransGen.single ((hch v₁).mpr (.inl rfl))) ht₁)).1,
        t₂, (DTrip.mem_filterBudget_iff.mp
          (ih v₂ (TransGen.single ((hch v₂).mpr (.inr rfl))) ht₂)).1, rfl⟩, hcU⟩

private lemma minU_incompleteDetPF_self (C : CdAttackTree V) (htree : C.tree.IsTreelike)
    (hbin : C.tree.IsBinary) (U : WithTop NNReal) (v : V) :
    DTrip.minU U (C.incompleteDetPF U v) = paretoMin (C.incompleteDetPF U v) := by
  rw [DTrip.minU_def]
  congr 1
  ext t
  rw [DTrip.mem_filterBudget_iff]
  exact ⟨fun ht ↦ ht.1, fun ht ↦ ⟨ht, (DTrip.mem_filterBudget_iff.mp
    (C.incompleteDetPF_subset_filterBudget htree hbin U v ht)).2⟩⟩

/-- Up to outer Pareto minimization, `incompleteDetPF` recovers `m_U(EA_v(A_v))` at every node `v`
unconditionally (even when some BAS has cost `0`): `umin (C_U^D(v)) = m_U(EA_v(A_v))`. -/
theorem paretoMin_incompleteDetPF_eq (C : CdAttackTree V) (htree : C.tree.IsTreelike)
    (hbin : C.tree.IsBinary) (U : WithTop NNReal) (v : V) :
    paretoMin (C.incompleteDetPF U v) = DTrip.minU U (Set.range (C.evalSubtreeTriple v)) := by
  induction v using (C.tree.wellFounded_revTransGen).induction with
  | h v ih =>
    cases hv : C.tree.nodeType v with
    | bas =>
      rw [incompleteDetPF_bas C U hv, DTrip.minU_def, DTrip.filterBudget_def,
        range_evalSubtreeTriple_bas C hv]
      split_ifs with hcU
      · congr 1; ext t
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun h ↦ ⟨h, by rcases h with rfl | rfl <;> [exact bot_le; exact hcU]⟩,
          fun ⟨h, _⟩ ↦ h⟩
      · congr 1; ext t
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun h ↦ ⟨.inl h, h ▸ bot_le⟩, ?_⟩
        rintro ⟨rfl | rfl, hle⟩
        · rfl
        · exact absurd hle hcU
    | or =>
      obtain ⟨v₁, v₂, hne, hch⟩ := AttackTree.exists_two_children_adj hbin (by rw [hv]; decide)
      have ih₁ := ih v₁ (TransGen.single ((hch v₁).mpr (.inl rfl)))
      have ih₂ := ih v₂ (TransGen.single ((hch v₂).mpr (.inr rfl)))
      rw [incompleteDetPF_or_adj C U hv hne hch, DTrip.minU_def, paretoMin_paretoMin,
        ← DTrip.minU_def, range_evalSubtreeTriple_or C htree hv hne hch,
        ← DTrip.minU_combOrSet_minU U (C.damage v)
          (C.range_evalSubtreeTriple_finite v₁) (C.range_evalSubtreeTriple_finite v₂),
        ← ih₁, ← ih₂, ← minU_incompleteDetPF_self C htree hbin,
        ← minU_incompleteDetPF_self C htree hbin,
        DTrip.minU_combOrSet_minU U (C.damage v)
          (C.incompleteDetPF_finite U v₁) (C.incompleteDetPF_finite U v₂)]
    | and =>
      obtain ⟨v₁, v₂, hne, hch⟩ := AttackTree.exists_two_children_adj hbin (by rw [hv]; decide)
      have ih₁ := ih v₁ (TransGen.single ((hch v₁).mpr (.inl rfl)))
      have ih₂ := ih v₂ (TransGen.single ((hch v₂).mpr (.inr rfl)))
      rw [incompleteDetPF_and_adj C U hv hne hch, DTrip.minU_def, paretoMin_paretoMin,
        ← DTrip.minU_def, range_evalSubtreeTriple_and C htree hv hne hch,
        ← DTrip.minU_combAndSet_minU U (C.damage v)
          (C.range_evalSubtreeTriple_finite v₁) (C.range_evalSubtreeTriple_finite v₂),
        ← ih₁, ← ih₂, ← minU_incompleteDetPF_self C htree hbin,
        ← minU_incompleteDetPF_self C htree hbin,
        DTrip.minU_combAndSet_minU U (C.damage v)
          (C.incompleteDetPF_finite U v₁) (C.incompleteDetPF_finite U v₂)]

/-- At every internal (non-BAS) node `v`, `incompleteDetPF` equals `minU U (EA_v(A_v))`
unconditionally (even when BASs have zero cost). -/
theorem incompleteDetPF_eq_minU_of_ne_bas (C : CdAttackTree V) (htree : C.tree.IsTreelike)
    (hbin : C.tree.IsBinary) (U : WithTop NNReal) {v : V} (hv : C.tree.nodeType v ≠ .bas) :
    C.incompleteDetPF U v = DTrip.minU U (Set.range (C.evalSubtreeTriple v)) := by
  have hpareto : paretoMin (C.incompleteDetPF U v) = C.incompleteDetPF U v := by
    obtain ⟨v₁, v₂, hne, hch⟩ := AttackTree.exists_two_children_adj hbin hv
    cases hvt : C.tree.nodeType v with
    | bas => exact absurd hvt hv
    | or => rw [incompleteDetPF_or_adj C U hvt hne hch, DTrip.minU_def, paretoMin_paretoMin]
    | and => rw [incompleteDetPF_and_adj C U hvt hne hch, DTrip.minU_def, paretoMin_paretoMin]
  rw [← hpareto]
  exact C.paretoMin_incompleteDetPF_eq htree hbin U v

/-- When every BAS has strictly positive cost, `incompleteDetPF` equals `minU U (EA_v(A_v))` at
every node `v` (including BAS leaves). -/
theorem incompleteDetPF_eq_minU_of_pos_cost (C : CdAttackTree V) (htree : C.tree.IsTreelike)
    (hbin : C.tree.IsBinary) (hpos : ∀ b : C.tree.Bas, 0 < C.cost b)
    (U : WithTop NNReal) (v : V) :
    C.incompleteDetPF U v = DTrip.minU U (Set.range (C.evalSubtreeTriple v)) := by
  by_cases hv : C.tree.nodeType v = .bas
  · rw [← C.paretoMin_incompleteDetPF_eq htree hbin U v]
    refine Set.Subset.antisymm ?_ (paretoMin_subset _)
    rw [incompleteDetPF_bas C U hv]
    split_ifs with hcU
    · have hcpos : 0 < C.cost ⟨v, hv⟩ := hpos ⟨v, hv⟩
      rintro t ht
      rw [mem_paretoMin_iff]
      refine ⟨ht, fun s hs hlt ↦ ?_⟩
      rcases ht with rfl | rfl <;> rcases hs with rfl | rfl
      · exact lt_irrefl _ hlt
      · exact absurd ((DTrip.le_iff _ _).mp hlt.le).1 hcpos.not_ge
      · have hb : true ≤ false := ((DTrip.le_iff _ _).mp hlt.le).2.2
        exact absurd hb (by decide)
      · exact lt_irrefl _ hlt
    · rintro t rfl
      rw [mem_paretoMin_iff]
      refine ⟨rfl, fun s hs hlt ↦ ?_⟩
      rw [Set.mem_singleton_iff] at hs
      subst hs
      exact lt_irrefl _ hlt
  · exact C.incompleteDetPF_eq_minU_of_ne_bas htree hbin U hv

/-- For a binary treelike cd-AT, `DgC` under budget `U` equals
`max {d | ∃ c b, ⟨c, d, b⟩ ∈ C_U^D(R_T)}`. -/
theorem dgc_eq_sup_incompleteDetPF (C : CdAttackTree V) (htree : C.tree.IsTreelike)
    (hbin : C.tree.IsBinary) (U : NNReal) :
    C.dgc U = sSup {d : NNReal |
      ∃ c : NNReal, ∃ b : Bool,
        ⟨c, d, b⟩ ∈ C.incompleteDetPF (U : WithTop NNReal) C.tree.root} := by
  let U' : WithTop NNReal := U
  let S₁ : Set NNReal := {d : NNReal | ∃ x : C.tree.Attack, C.totalCost x ≤ U ∧ C.totalDamage x = d}
  let S₂ : Set NNReal :=
    {d : NNReal | ∃ c : NNReal, ∃ b : Bool, ⟨c, d, b⟩ ∈ C.incompleteDetPF U' C.tree.root}
  have hfin₂ : S₂.Finite := ((C.incompleteDetPF_finite U' C.tree.root).image DTrip.damage).subset
    fun _ ⟨c, b, hc⟩ ↦ ⟨⟨c, _, b⟩, hc, rfl⟩
  have hfin₁ : S₁.Finite := (Set.finite_range C.totalDamage).subset fun _ ⟨x, _, hx⟩ ↦ ⟨x, hx⟩
  have hsub_fb := C.incompleteDetPF_subset_filterBudget htree hbin U' C.tree.root
  have hmin_eq := C.paretoMin_incompleteDetPF_eq htree hbin U' C.tree.root
  have hne₂ : S₂.Nonempty := by
    have ht0_cost :
        (C.evalSubtreeTriple C.tree.root
          (AttackTree.rootAttackEquiv C.tree (fun _ ↦ false))).cost = 0 := by
      have hc := congrArg AttrPair.cost (evalSubtreeTriple_root_toAttrPair C (fun _ ↦ false))
      simpa using hc
    obtain ⟨t, htmin, _⟩ := exists_mem_paretoMin_le
      (X := DTrip.filterBudget U' (Set.range (C.evalSubtreeTriple C.tree.root)))
      (DTrip.filterBudget_finite (C.range_evalSubtreeTriple_finite C.tree.root))
      (DTrip.mem_filterBudget_iff.mpr ⟨⟨_, rfl⟩, by rw [ht0_cost]; exact bot_le⟩)
    rw [← DTrip.minU_def, ← hmin_eq] at htmin
    exact ⟨t.damage, t.cost, t.reached, paretoMin_subset _ htmin⟩
  rw [dgc_def]
  refine le_antisymm (csSup_le ⟨0, fun _ ↦ false, by simp, C.totalDamage_bot⟩ ?_)
    (csSup_le hne₂ ?_)
  · rintro d ⟨x, hxU, rfl⟩
    let t := C.evalSubtreeTriple C.tree.root (AttackTree.rootAttackEquiv C.tree x)
    have ht_pair := evalSubtreeTriple_root_toAttrPair C x
    have ht_cost : t.cost = C.totalCost x := by
      simpa [DTrip.toAttrPair_cost, CdAttackTree.evalAttr_cost] using congrArg AttrPair.cost ht_pair
    have ht_dmg : t.damage = C.totalDamage x := by
      simpa [DTrip.toAttrPair_damage, CdAttackTree.evalAttr_damage] using
        congrArg AttrPair.damage ht_pair
    obtain ⟨t', ht'min, ht'le⟩ := exists_mem_paretoMin_le
      (X := DTrip.filterBudget U' (Set.range (C.evalSubtreeTriple C.tree.root)))
      (DTrip.filterBudget_finite (C.range_evalSubtreeTriple_finite C.tree.root))
      (DTrip.mem_filterBudget_iff.mpr ⟨⟨_, rfl⟩, by rw [ht_cost]; exact WithTop.coe_le_coe.mpr hxU⟩)
    rw [← DTrip.minU_def, ← hmin_eq] at ht'min
    have hd_le : C.totalDamage x ≤ t'.damage := ht_dmg ▸ ((DTrip.le_iff t' t).mp ht'le).2.1
    exact hd_le.trans (le_csSup hfin₂.bddAbove ⟨t'.cost, t'.reached, paretoMin_subset _ ht'min⟩)
  · rintro d ⟨c, b, hmem⟩
    rcases DTrip.mem_filterBudget_iff.mp (hsub_fb hmem) with ⟨⟨x', hx'⟩, hcU⟩
    let x := (AttackTree.rootAttackEquiv C.tree).symm x'
    have hpair := evalSubtreeTriple_root_toAttrPair C x
    rw [(AttackTree.rootAttackEquiv C.tree).apply_symm_apply x', hx'] at hpair
    refine le_csSup hfin₁.bddAbove ⟨x, ?_, ?_⟩
    · have hc := congrArg AttrPair.cost hpair
      rw [DTrip.toAttrPair_cost, CdAttackTree.evalAttr_cost] at hc
      exact hc.symm.trans_le (WithTop.coe_le_coe.mp hcU)
    · have hd := congrArg AttrPair.damage hpair
      rw [DTrip.toAttrPair_damage, CdAttackTree.evalAttr_damage] at hd
      exact hd.symm

/-- For a binary treelike cd-AT, `CDPF` equals `umin (π (C_∞^D(R_T)))`. -/
theorem cdpf_eq_paretoMin_proj_incompleteDetPF (C : CdAttackTree V) (htree : C.tree.IsTreelike)
    (hbin : C.tree.IsBinary) :
    C.cdpf = paretoMin (DTrip.toAttrPair '' C.incompleteDetPF ⊤ C.tree.root) := by
  rw [cdpf_def, ← C.toAttrPair_image_range_evalSubtreeTriple_root,
    ← DTrip.paretoMin_toAttrPair_image_paretoMin (C.range_evalSubtreeTriple_finite C.tree.root),
    ← DTrip.paretoMin_toAttrPair_image_paretoMin (C.incompleteDetPF_finite ⊤ C.tree.root),
    C.paretoMin_incompleteDetPF_eq htree hbin ⊤ C.tree.root, DTrip.minU_top]

/-- Bottom-up CgD characterization: for a binary treelike cd-AT, `CgD` under damage threshold `L`
equals `inf {c | ∃ d ≥ L, ⟨c, d⟩ ∈ umin (π (C_∞^D(R_T)))}`. -/
theorem cgd_eq_inf_incompleteDetPF (C : CdAttackTree V) (htree : C.tree.IsTreelike)
    (hbin : C.tree.IsBinary) (L : NNReal) :
    C.cgd L = sInf ((fun c : NNReal ↦ (c : WithTop NNReal)) ''
      {c : NNReal | ∃ d, L ≤ d ∧
        AttrPair.mk c d ∈ paretoMin (DTrip.toAttrPair '' C.incompleteDetPF ⊤ C.tree.root)}) := by
  rw [C.cgd_eq_inf_cdpf L, C.cdpf_eq_paretoMin_proj_incompleteDetPF htree hbin]

end MainTheorems

end CdAttackTree

section ZeroCostCounterexample

/-- Single-node basic-attack-step attack tree on `Unit`. -/
def unitBasAT : AttackTree Unit where
  graph := ⟨fun _ _ ↦ False⟩
  root := ()
  nodeType _ := .bas
  acyclic _ h := by
    induction h with
    | single hab => exact hab
    | tail _ hbc _ => exact hbc
  reachable_from_root := fun () ↦ .refl
  bas_iff_isSink _ := ⟨fun _ _ h ↦ h, fun _ ↦ rfl⟩

/-- Single-node cd-AT on `Unit` with `cost = 0` and `damage = 1`, witnessing the BAS zero-cost
discrepancy in the literal recursive formula for `C_U^D(v)`. -/
def zeroCostBasCD : CdAttackTree Unit where
  tree := unitBasAT
  cost _ := 0
  damage _ := 1

/-- Counterexample witnessing the BAS zero-cost discrepancy in `incompleteDetPF`: on the binary
treelike 1-node cd-AT `zeroCostBasCD` (`cost = 0`, `damage = 1`), at budget `U = 0`
`incompleteDetPF 0 ()` retains both `⟨0, 0, false⟩` and `⟨0, 1, true⟩`, whereas
`DTrip.minU 0 (Set.range (evalSubtreeTriple ()))` equals `{⟨0, 1, true⟩}`. -/
theorem incompleteDetPF_bas_ne_minU_zero_cost :
    zeroCostBasCD.tree.IsTreelike ∧
    zeroCostBasCD.tree.IsBinary ∧
    zeroCostBasCD.incompleteDetPF 0 () = {⟨0, 0, false⟩, ⟨0, 1, true⟩} ∧
    DTrip.minU 0 (Set.range (zeroCostBasCD.evalSubtreeTriple ())) = {⟨0, 1, true⟩} ∧
    zeroCostBasCD.incompleteDetPF 0 () ≠
      DTrip.minU 0 (Set.range (zeroCostBasCD.evalSubtreeTriple ())) := by
  have htree : zeroCostBasCD.tree.IsTreelike :=
    ⟨unitBasAT.acyclic, fun _ _ _ h _ ↦ False.elim h⟩
  have hbin : zeroCostBasCD.tree.IsBinary := fun () ↦
    .inl (Finset.card_eq_zero.mpr (AttackTree.children_eq_empty_iff.mpr rfl))
  have hinc : zeroCostBasCD.incompleteDetPF 0 () = {⟨0, 0, false⟩, ⟨0, 1, true⟩} :=
    (CdAttackTree.incompleteDetPF_bas zeroCostBasCD 0 (v := ()) rfl).trans
      (ite_eq_left (bot_le : (0 : WithTop NNReal) ≤ 0))
  have hmin : DTrip.minU 0 (Set.range (zeroCostBasCD.evalSubtreeTriple ())) = {⟨0, 1, true⟩} := by
    rw [← zeroCostBasCD.paretoMin_incompleteDetPF_eq htree hbin 0 (), hinc]
    ext ⟨c, d, b⟩
    rw [mem_paretoMin_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, DTrip.lt_iff]
    constructor
    · rintro ⟨h | h, hmin'⟩ <;> obtain ⟨rfl, rfl, rfl⟩ := DTrip.mk.inj h
      · exact absurd (hmin' (.inr rfl)) (by norm_num)
      · rfl
    · rintro h
      obtain ⟨rfl, rfl, rfl⟩ := DTrip.mk.inj h
      exact ⟨.inr rfl, by rintro s (rfl | rfl) <;> norm_num⟩
  refine ⟨htree, hbin, hinc, hmin, ?_⟩
  rw [hinc, hmin]
  intro heq
  have hmem : (⟨0, 0, false⟩ : DTrip) ∈ ({⟨0, 1, true⟩} : Set DTrip) :=
    heq ▸ Set.mem_insert _ _
  simp at hmem

end ZeroCostCounterexample

section FactoryTreeExamples

open CdAttackTree

/-- `factoryAT` is treelike. -/
theorem factoryAT_isTreelike : factoryAT.IsTreelike := by
  refine ⟨factoryAT.acyclic, fun u₁ u₂ v h₁ h₂ ↦ ?_⟩
  change factoryAdj u₁ v at h₁
  change factoryAdj u₂ v at h₂
  cases u₁ <;> cases u₂ <;> cases v <;> simp [factoryAdj] at h₁ h₂ ⊢

private lemma factory_children_ps' : factoryAT.children .ps = {.ca, .dr} := by
  ext v; simp only [AttackTree.mem_children_iff, Finset.mem_insert, Finset.mem_singleton]
  change factoryAdj .ps v ↔ v = .ca ∨ v = .dr; cases v <;> simp [factoryAdj]

private lemma factory_children_dr' : factoryAT.children .dr = {.pb, .fd} := by
  ext v; simp only [AttackTree.mem_children_iff, Finset.mem_insert, Finset.mem_singleton]
  change factoryAdj .dr v ↔ v = .pb ∨ v = .fd; cases v <;> simp [factoryAdj]

/-- `factoryAT` is binary. -/
theorem factoryAT_isBinary : factoryAT.IsBinary := by
  intro v; cases v
  · right; rw [factory_children_ps', Finset.card_pair (by decide)]
  · left; exact Finset.card_eq_zero.mpr (AttackTree.children_eq_empty_iff.mpr rfl)
  · right; rw [factory_children_dr', Finset.card_pair (by decide)]
  · left; exact Finset.card_eq_zero.mpr (AttackTree.children_eq_empty_iff.mpr rfl)
  · left; exact Finset.card_eq_zero.mpr (AttackTree.children_eq_empty_iff.mpr rfl)

/-- Bottom-up `C_∞^D(pb)` on `factoryCD`. -/
theorem factoryCD_incompleteDetPF_pb :
    factoryCD.incompleteDetPF ⊤ .pb = {⟨0, 0, false⟩, ⟨3, 0, true⟩} := by
  rw [CdAttackTree.incompleteDetPF_bas factoryCD ⊤ (v := .pb) rfl, ite_eq_left le_top]; rfl

/-- Bottom-up `C_∞^D(fd)` on `factoryCD`. -/
theorem factoryCD_incompleteDetPF_fd :
    factoryCD.incompleteDetPF ⊤ .fd = {⟨0, 0, false⟩, ⟨2, 10, true⟩} := by
  rw [CdAttackTree.incompleteDetPF_bas factoryCD ⊤ (v := .fd) rfl, ite_eq_left le_top]; rfl

/-- Bottom-up `C_∞^D(ca)` on `factoryCD`. -/
theorem factoryCD_incompleteDetPF_ca :
    factoryCD.incompleteDetPF ⊤ .ca = {⟨0, 0, false⟩, ⟨1, 0, true⟩} := by
  rw [CdAttackTree.incompleteDetPF_bas factoryCD ⊤ (v := .ca) rfl, ite_eq_left le_top]; rfl

/-- Unpruned combined set at `dr` on `factoryCD`: `{(0,0,0), (3,0,0), (2,10,0), (5,110,1)}`. -/
theorem factoryCD_combAndSet_dr :
    DTrip.combAndSet (factoryCD.damage .dr)
        (factoryCD.incompleteDetPF ⊤ .pb) (factoryCD.incompleteDetPF ⊤ .fd) =
      {⟨0, 0, false⟩, ⟨3, 0, false⟩, ⟨2, 10, false⟩, ⟨5, 110, true⟩} := by
  rw [factoryCD_incompleteDetPF_pb, factoryCD_incompleteDetPF_fd]
  change DTrip.combAndSet 100 {⟨0, 0, false⟩, ⟨3, 0, true⟩} {⟨0, 0, false⟩, ⟨2, 10, true⟩} = _
  ext t; simp only [DTrip.mem_combAndSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t₁, rfl | rfl, t₂, rfl | rfl, rfl⟩ <;> norm_num [DTrip.combAnd_def]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨_, .inl rfl, _, .inl rfl, by simp [DTrip.combAnd_def]⟩
    · exact ⟨_, .inr rfl, _, .inl rfl, by simp [DTrip.combAnd_def]⟩
    · exact ⟨_, .inl rfl, _, .inr rfl, by simp [DTrip.combAnd_def]⟩
    · exact ⟨_, .inr rfl, _, .inr rfl, by simp [DTrip.combAnd_def]; norm_num⟩

/-- Strict dominance `(0, 0, false) < (3, 0, false)` in `DTrip`. -/
theorem factoryCD_dr_lt : (⟨0, 0, false⟩ : DTrip) < ⟨3, 0, false⟩ := by rw [DTrip.lt_iff]; norm_num

/-- Bottom-up `C_∞^D(dr) = {(0,0,0), (2,10,0), (5,110,1)}` on `factoryCD`. -/
theorem factoryCD_incompleteDetPF_dr :
    factoryCD.incompleteDetPF ⊤ .dr = {⟨0, 0, false⟩, ⟨2, 10, false⟩, ⟨5, 110, true⟩} := by
  rw [CdAttackTree.incompleteDetPF_and factoryCD ⊤ (v := .dr) rfl (by decide) factory_children_dr',
    factoryCD_combAndSet_dr, DTrip.minU_top]
  ext ⟨c, d, b⟩; rw [mem_paretoMin_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, DTrip.lt_iff]
  constructor
  · rintro ⟨h | h | h | h, hmin⟩ <;> obtain ⟨rfl, rfl, rfl⟩ := DTrip.mk.inj h
    · exact .inl rfl
    · exact absurd (hmin (.inl rfl)) (by norm_num)
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · rintro (h | h | h) <;> obtain ⟨rfl, rfl, rfl⟩ := DTrip.mk.inj h
    · exact ⟨.inl rfl, by rintro y (rfl | rfl | rfl | rfl) <;> norm_num⟩
    · exact ⟨.inr (.inr (.inl rfl)), by rintro y (rfl | rfl | rfl | rfl) <;> norm_num⟩
    · exact ⟨.inr (.inr (.inr rfl)), by rintro y (rfl | rfl | rfl | rfl) <;> norm_num⟩

/-- Bottom-up `C_∞^D(ps) = {(0,0,0), (1,200,1), (3,210,1), (5,310,1)}` on `factoryCD`. -/
theorem factoryCD_incompleteDetPF_ps :
    factoryCD.incompleteDetPF ⊤ .ps =
      {⟨0, 0, false⟩, ⟨1, 200, true⟩, ⟨3, 210, true⟩, ⟨5, 310, true⟩} := by
  rw [CdAttackTree.incompleteDetPF_or factoryCD ⊤ (v := .ps) rfl (by decide) factory_children_ps',
    factoryCD_incompleteDetPF_ca, factoryCD_incompleteDetPF_dr, DTrip.minU_top]
  have hcomb : DTrip.combOrSet (factoryCD.damage .ps)
      {⟨0, 0, false⟩, ⟨1, 0, true⟩} {⟨0, 0, false⟩, ⟨2, 10, false⟩, ⟨5, 110, true⟩} =
      {⟨0, 0, false⟩, ⟨2, 10, false⟩, ⟨5, 310, true⟩,
       ⟨1, 200, true⟩, ⟨3, 210, true⟩, ⟨6, 310, true⟩} := by
    change DTrip.combOrSet 200 _ _ = _
    ext t; simp only [DTrip.mem_combOrSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t₁, rfl | rfl, t₂, rfl | rfl | rfl, rfl⟩ <;> norm_num [DTrip.combOr_def]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨_, .inl rfl, _, .inl rfl, by simp [DTrip.combOr_def]⟩
      · exact ⟨_, .inl rfl, _, .inr (.inl rfl), by simp [DTrip.combOr_def]⟩
      · exact ⟨_, .inl rfl, _, .inr (.inr rfl), by simp [DTrip.combOr_def]; norm_num⟩
      · exact ⟨_, .inr rfl, _, .inl rfl, by simp [DTrip.combOr_def]⟩
      · exact ⟨_, .inr rfl, _, .inr (.inl rfl), by simp [DTrip.combOr_def]; norm_num⟩
      · exact ⟨_, .inr rfl, _, .inr (.inr rfl), by simp [DTrip.combOr_def]; norm_num⟩
  rw [hcomb]; ext ⟨c, d, b⟩; rw [mem_paretoMin_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, DTrip.lt_iff]
  constructor
  · rintro ⟨h | h | h | h | h | h, hmin⟩ <;> obtain ⟨rfl, rfl, rfl⟩ := DTrip.mk.inj h
    · exact .inl rfl
    · exact absurd (hmin (.inr (.inr (.inr (.inl rfl))))) (by norm_num)
    · exact .inr (.inr (.inr rfl))
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact absurd (hmin (.inr (.inr (.inl rfl)))) (by norm_num)
  · rintro (h | h | h | h) <;> obtain ⟨rfl, rfl, rfl⟩ := DTrip.mk.inj h
    · exact ⟨.inl rfl, by rintro y (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num⟩
    · exact ⟨.inr (.inr (.inr (.inl rfl))),
        by rintro y (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inl rfl)))),
        by rintro y (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num⟩
    · exact ⟨.inr (.inr (.inl rfl)),
        by rintro y (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num⟩

/-- Projection of `factoryCD.incompleteDetPF ⊤ .ps` recovers `PF(factoryCD)`. -/
theorem factoryCD_cdpf_via_incompleteDetPF :
    paretoMin (DTrip.toAttrPair '' factoryCD.incompleteDetPF ⊤ .ps) =
      {⟨0, 0⟩, ⟨1, 200⟩, ⟨3, 210⟩, ⟨5, 310⟩} := by
  change paretoMin (DTrip.toAttrPair '' factoryCD.incompleteDetPF ⊤ factoryCD.tree.root) = _
  rw [← factoryCD.cdpf_eq_paretoMin_proj_incompleteDetPF factoryAT_isTreelike factoryAT_isBinary]
  exact factory_cdpf

/-- Under cost budget `U = 2`, `factoryCD.incompleteDetPF 2 .ps = {(0,0,0), (1,200,1)}`. -/
theorem factoryCD_incompleteDetPF_two_ps :
    factoryCD.incompleteDetPF (2 : NNReal) .ps = {⟨0, 0, false⟩, ⟨1, 200, true⟩} := by
  have hpb : factoryCD.incompleteDetPF (2 : NNReal) .pb = {⟨0, 0, false⟩} := by
    rw [CdAttackTree.incompleteDetPF_bas factoryCD (2 : NNReal) (v := .pb) rfl, ite_eq_right]
    dsimp [factoryCD]; norm_num
  have hfd : factoryCD.incompleteDetPF (2 : NNReal) .fd = {⟨0, 0, false⟩, ⟨2, 10, true⟩} := by
    rw [CdAttackTree.incompleteDetPF_bas factoryCD (2 : NNReal) (v := .fd) rfl, ite_eq_left]
    · rfl
    · dsimp [factoryCD]; norm_num
  have hca : factoryCD.incompleteDetPF (2 : NNReal) .ca = {⟨0, 0, false⟩, ⟨1, 0, true⟩} := by
    rw [CdAttackTree.incompleteDetPF_bas factoryCD (2 : NNReal) (v := .ca) rfl, ite_eq_left]
    · rfl
    · dsimp [factoryCD]; norm_num
  have hdr : factoryCD.incompleteDetPF (2 : NNReal) .dr = {⟨0, 0, false⟩, ⟨2, 10, false⟩} := by
    rw [CdAttackTree.incompleteDetPF_and factoryCD (2 : NNReal) (v := .dr) rfl (by decide)
      factory_children_dr', hpb, hfd]
    have hcomb : DTrip.combAndSet (factoryCD.damage .dr) {⟨0, 0, false⟩}
        {⟨0, 0, false⟩, ⟨2, 10, true⟩} = {⟨0, 0, false⟩, ⟨2, 10, false⟩} := by
      change DTrip.combAndSet 100 _ _ = _
      ext t; simp only [DTrip.mem_combAndSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t₁, rfl, t₂, rfl | rfl, rfl⟩ <;> simp [DTrip.combAnd_def]
      · rintro (rfl | rfl)
        · exact ⟨_, rfl, _, .inl rfl, by simp [DTrip.combAnd_def]⟩
        · exact ⟨_, rfl, _, .inr rfl, by simp [DTrip.combAnd_def]⟩
    rw [hcomb]; ext ⟨c, d, b⟩; rw [DTrip.mem_minU_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, DTrip.lt_iff]
    constructor
    · rintro ⟨⟨h | h, _⟩, _⟩ <;> obtain ⟨rfl, rfl, rfl⟩ := DTrip.mk.inj h <;> simp
    · rintro (h | h) <;> obtain ⟨rfl, rfl, rfl⟩ := DTrip.mk.inj h
      · exact ⟨⟨.inl rfl, by norm_num⟩, by rintro s (rfl | rfl) _ <;> norm_num⟩
      · exact ⟨⟨.inr rfl, by norm_num⟩, by rintro s (rfl | rfl) _ <;> norm_num⟩
  rw [CdAttackTree.incompleteDetPF_or factoryCD (2 : NNReal) (v := .ps) rfl (by decide)
    factory_children_ps', hca, hdr]
  have hcomb : DTrip.combOrSet (factoryCD.damage .ps) {⟨0, 0, false⟩, ⟨1, 0, true⟩}
      {⟨0, 0, false⟩, ⟨2, 10, false⟩} =
      {⟨0, 0, false⟩, ⟨2, 10, false⟩, ⟨1, 200, true⟩, ⟨3, 210, true⟩} := by
    change DTrip.combOrSet 200 _ _ = _
    ext t; simp only [DTrip.mem_combOrSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t₁, rfl | rfl, t₂, rfl | rfl, rfl⟩ <;> norm_num [DTrip.combOr_def]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨_, .inl rfl, _, .inl rfl, by simp [DTrip.combOr_def]⟩
      · exact ⟨_, .inl rfl, _, .inr rfl, by simp [DTrip.combOr_def]⟩
      · exact ⟨_, .inr rfl, _, .inl rfl, by simp [DTrip.combOr_def]⟩
      · exact ⟨_, .inr rfl, _, .inr rfl, by simp [DTrip.combOr_def]; norm_num⟩
  rw [hcomb]; ext ⟨c, d, b⟩; rw [DTrip.mem_minU_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, DTrip.lt_iff]
  constructor
  · rintro ⟨⟨h | h | h | h, hcU⟩, hmin⟩ <;> obtain ⟨rfl, rfl, rfl⟩ := DTrip.mk.inj h
    · exact .inl rfl
    · exact absurd (hmin (.inr (.inr (.inl rfl))) (by norm_num)) (by norm_num)
    · exact .inr rfl
    · norm_num at hcU
  · rintro (h | h) <;> obtain ⟨rfl, rfl, rfl⟩ := DTrip.mk.inj h
    · refine ⟨⟨.inl rfl, by norm_num⟩, ?_⟩
      rintro s (rfl | rfl | rfl | rfl) hsU
      · norm_num
      · norm_num
      · norm_num
      · norm_num at hsU
    · refine ⟨⟨.inr (.inr (.inl rfl)), by norm_num⟩, ?_⟩
      rintro s (rfl | rfl | rfl | rfl) hsU
      · norm_num
      · norm_num
      · norm_num
      · norm_num at hsU

/-- Verification of `factoryCD.dgc 2 = 200` via `dgc_eq_sup_incompleteDetPF`. -/
theorem factoryCD_dgc_two_via_incompleteDetPF : factoryCD.dgc 2 = 200 := by
  rw [factoryCD.dgc_eq_sup_incompleteDetPF factoryAT_isTreelike factoryAT_isBinary 2]
  change sSup {d : NNReal | ∃ c : NNReal, ∃ b : Bool,
    ⟨c, d, b⟩ ∈ factoryCD.incompleteDetPF (2 : NNReal) .ps} = 200
  rw [factoryCD_incompleteDetPF_two_ps]
  have hset : {d : NNReal | ∃ c : NNReal, ∃ b : Bool,
      (⟨c, d, b⟩ : DTrip) ∈ ({⟨0, 0, false⟩, ⟨1, 200, true⟩} : Set DTrip)} = {0, 200} := by
    ext d; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, DTrip.mk.injEq]
    constructor
    · rintro ⟨c, b, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ <;> simp
    · rintro (rfl | rfl) <;> [exact ⟨0, false, .inl ⟨rfl, rfl, rfl⟩⟩;
        exact ⟨1, true, .inr ⟨rfl, rfl, rfl⟩⟩]
  rw [hset]
  exact le_antisymm (csSup_le ⟨0, .inl rfl⟩ (by rintro d (rfl | rfl) <;> norm_num))
    (le_csSup (Set.Finite.bddAbove (by simp)) (.inr rfl))

end FactoryTreeExamples

end Papers.arxiv_2304_05812
