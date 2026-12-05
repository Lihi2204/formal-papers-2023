module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eben Blaisdell, Max I. Kanovich, Stepan L.
   Kuznetsov, Elaine Pimentel, Andre Scedrov, "Explorations in Subexponential non-associative
   non-commutative Linear Logic (extended version)", arXiv:2307.03059 (v1),
   https://arxiv.org/abs/2307.03059v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03059.Polarization
public import Papers.arxiv_2307_03059.CutElimination

/-!
# Completeness, Conservativity, and Cut Elimination for the Classical Embedding

Cut-free and full completeness, embedding faithfulness, and induced intuitionistic cut elimination
for the negative-antecedent / positive-succedent translation
$\Gamma \Rightarrow C \mapsto \Rightarrow (\widehat{\Gamma}^\perp, \widehat{C})$ from the
intuitionistic structured sequent systems $\mathsf{acLL}^+_\Sigma$ (over arbitrary subexponential
signatures, including associativity axioms $\mathsf{A1}$ and $\mathsf{A2}$) and
$\mathsf{acLL}_\Sigma$ (when no subexponential label licenses $\mathsf{A1}$ or $\mathsf{A2}$, in
particular when $f(i) \subseteq \{\mathsf{C}, \mathsf{W}, \mathsf{E}\}$ for all $i$) into
$\mathsf{CacLL}_\Sigma$, together with full-$\mathsf{CacLL}_\Sigma$ counter and polarization
invariants, from Section 3 and Appendices D and E of Eben Blaisdell, Max I. Kanovich, Stepan L.
Kuznetsov, Elaine Pimentel, and Andre Scedrov, *"Explorations in Subexponential non-associative
non-commutative Linear Logic (extended version)"* (`arXiv:2307.03059v1`). Proven under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2307_03059.acllPlus_completeness_cutFree`,
  `Papers.arxiv_2307_03059.acllPlus_completeness`,
  `Papers.arxiv_2307_03059.acllPlus_of_cacll`: cut-free and full completeness of the classical
  embedding for $\mathsf{acLL}^+_\Sigma$ over every `SDML` signature `sig` (including `.A1` and
  `.A2`).
- `Papers.arxiv_2307_03059.acllPlusCutFree_embedding_iff`,
  `Papers.arxiv_2307_03059.acllPlus_embedding_iff`,
  `Papers.arxiv_2307_03059.acllPlus_cut_elimination`: cut-free and full faithfulness equivalences
  and cut elimination for $\mathsf{acLL}^+_\Sigma$.
- `Papers.arxiv_2307_03059.acll_completeness_cutFree_of_no_assoc`,
  `Papers.arxiv_2307_03059.acll_completeness_of_no_assoc`,
  `Papers.arxiv_2307_03059.acll_completeness_cutFree`,
  `Papers.arxiv_2307_03059.acll_completeness`,
  `Papers.arxiv_2307_03059.acll_of_cacll`: cut-free and full completeness for
  $\mathsf{acLL}_\Sigma$ without associativity.
- `Papers.arxiv_2307_03059.acllCutFree_embedding_iff`,
  `Papers.arxiv_2307_03059.acll_embedding_iff`,
  `Papers.arxiv_2307_03059.acll_cut_elimination_of_subset_cwe`: faithfulness of the classical
  embedding and cut elimination for $\mathsf{acLL}_\Sigma$ when `sig.f i ⊆ {.C, .W, .E}`.
- `Papers.arxiv_2307_03059.ctrTree_le_leafCount_sub_one_of_cacll`,
  `Papers.arxiv_2307_03059.not_cacll_all_ntrans`,
  `Papers.arxiv_2307_03059.isIntPolarizable_of_cacll_of_topZeroFree`: counter and polarization
  theorems lifted from cut-free $\mathsf{CacLL}_\Sigma$ to full $\mathsf{CacLL}_\Sigma$ via cut
  elimination.

## Source correspondence

- Section 3, Theorem 3.1 (`classical-AMSLO23-arxiv.tex`, lines 689–692):
  `acllCutFree_embedding_iff`, `acll_embedding_iff`, `acll_cut_elimination_of_subset_cwe`.
- Section 3, Lemmas 3.3 & 3.4 (`classical-AMSLO23-arxiv.tex`, lines 1030–1045):
  `ctrTree_le_leafCount_sub_one_of_cacll`,
  `ctrTree_eq_leafCount_sub_one_of_cacll_of_topZeroFree`, `exists_trans_leaf_of_cacll`,
  `not_cacll_all_ntrans`, `not_cacll_ntransTree`, `not_cacll_mergeRight_ntrans`,
  `not_cacll_mergeLeft_ntrans`, `isIntPolarizable_of_cacll_of_topZeroFree`.
- Section 3, Lemma 3.5 (`classical-AMSLO23-arxiv.tex`, lines 1052–1054) & Appendix D (`app:comp`,
  `appendices.tex`, lines 772–1039): `acll_completeness_cutFree`,
  `acll_completeness_cutFree_of_no_assoc`, `acll_completeness`,
  `acll_completeness_of_no_assoc`, `acll_of_cacll`.
- Section 3.2, Theorem 3.2 (`classical-AMSLO23-arxiv.tex`, lines 1379–1383) & Appendix E
  (`app:ass`, `appendices.tex`, lines 1041–1129): `acllPlus_completeness_cutFree`,
  `acllPlus_completeness`, `acllPlus_of_cacll`, `acllPlusCutFree_embedding_iff`,
  `acllPlus_embedding_iff`, `acllPlus_cut_elimination`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_03059

/-! ### Reversed Designator and Two-Hole Context Decomposition Helpers -/

section ContextSplittingHelpers

variable {I At : Type*}

private theorem designateRev_eq_rev_designate {α : Type*} (c : Ctx α) :
    designateRev c = Struct.rev (designate c.rev) := by
  rw [designate_rev_eq, Struct.rev_rev]

private theorem ntransCtx_fill_equiv_translatedSequent (Θ₀ : Ctx (IntForm I At))
    (C : IntForm I At) :
    StructEquiv ((ntransCtx Θ₀).fill (.leaf C.trans))
      (translatedSequent (designateRev Θ₀) C) := by
  have hd := (designate_correct (ntransCtx Θ₀) (.leaf C.trans)).symm
  rwa [designate_ntransCtx, ← translatedSequent_def] at hd

private def designateRevRightCtx {α : Type*} (c : Ctx α) : Ctx α :=
  (designateRightCtxLeft .hole c.rev).rev

private theorem designateRevRightCtx_fill {α : Type*} (c : Ctx α) (Δ : BinTree α) :
    Struct.rev (some (designateRight Δ.rev c.rev)) =
      some ((designateRevRightCtx c).fill Δ) := by
  have h := Ctx.rev_fill (designateRightCtxLeft .hole c.rev) Δ.rev
  simp only [BinTree.rev_rev, designateRightCtxLeft_fill, Ctx.fill_hole] at h
  simp [designateRevRightCtx, h]

private theorem designateRev_right_leaf (B : IntForm I At) (c : Ctx (IntForm I At)) :
    designateRev (.right (.leaf B) c) =
      some ((designateRevRightCtx c).fill (.leaf B)) := by
  simpa [designateRev_eq_rev_designate, designate_left_eq] using
    designateRevRightCtx_fill c (.leaf B)

private theorem split_merge_ntransCtx_right {Δ₁ Δ₂ : Struct (ClassForm I At)}
    {c₀ : Ctx (IntForm I At)} {C : IntForm I At} (D : IntForm I At)
    (hm : Struct.merge Δ₁ Δ₂ = some ((ntransCtx c₀).fill (.leaf C.trans))) :
    (∃ (Δ_arg : Struct (IntForm I At)) (c₁ : Ctx (IntForm I At)),
        Δ₁ = ntransStruct Δ_arg ∧
          Δ₂ = some ((ntransCtx c₁).fill (.leaf C.trans)) ∧
          designateRev (.right (.leaf D) c₀) =
            some ((designateRevRightCtx c₁).fill (Struct.mergeRight Δ_arg (.leaf D)))) ∨
      (∃ (Δ_arg : Struct (IntForm I At)) (c₁ : Ctx (IntForm I At)),
        Δ₁ = some ((ntransCtx c₁).fill (.leaf C.trans)) ∧
          Δ₂ = ntransStruct Δ_arg ∧
          designateRev (.right (.leaf D) c₀) =
            some ((designateRevRightCtx c₁).fill (Struct.mergeLeft (.leaf D) Δ_arg))) := by
  cases Δ₁ with
  | none =>
    cases Δ₂ with
    | none => simp at hm
    | some t₂ =>
      simp only [Struct.merge_none_left, Option.some.injEq] at hm
      subst hm
      exact Or.inl ⟨none, c₀, by simp, rfl, by simpa using designateRev_right_leaf D c₀⟩
  | some t₁ =>
    cases Δ₂ with
    | none =>
      simp only [Struct.merge_none_right, Option.some.injEq] at hm
      subst hm
      exact Or.inr ⟨none, c₀, rfl, by simp, by simpa using designateRev_right_leaf D c₀⟩
    | some t₂ =>
      simp only [Struct.merge_some_some, Option.some.injEq] at hm
      cases c₀ with
      | hole => simp at hm
      | left c₁ r₁ =>
        simp only [ntransCtx_left, Ctx.fill_right, BinTree.node.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        refine Or.inl ⟨some r₁, c₁, by simp, rfl, ?_⟩
        simpa [designateRev_eq_rev_designate, designate_left_eq] using
          designateRevRightCtx_fill c₁ (.node r₁ (.leaf D))
      | right l₁ c₁ =>
        simp only [ntransCtx_right, Ctx.fill_left, BinTree.node.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        refine Or.inr ⟨some l₁, c₁, rfl, by simp, ?_⟩
        simpa [designateRev_eq_rev_designate, designate_left_eq] using
          designateRevRightCtx_fill c₁ (.node (.leaf D) l₁)

private theorem mergeRight_some_ntransCtx_equiv (c₁ : Ctx (IntForm I At))
    (B C : IntForm I At) :
    StructEquiv (Struct.mergeRight (some ((ntransCtx c₁).fill (.leaf C.trans))) (.leaf B.ntrans))
      (translatedSequent (some ((designateRevRightCtx c₁).fill (.leaf B))) C) := by
  have heq : Struct.mergeRight (some ((ntransCtx c₁).fill (.leaf C.trans))) (.leaf B.ntrans) =
      (ntransCtx (.right (.leaf B) c₁)).fill (.leaf C.trans) := by simp
  rw [heq, ← designateRev_right_leaf]
  exact ntransCtx_fill_equiv_translatedSequent (.right (.leaf B) c₁) C

private def ntransCtx2 : Ctx2 (IntForm I At) → Ctx2 (ClassForm I At)
  | .leftRight outer c₁ c₂ =>
    .rightLeft (ntransCtx outer) (ntransCtx c₂) (ntransCtx c₁)
  | .rightLeft outer c₂ c₁ =>
    .leftRight (ntransCtx outer) (ntransCtx c₁) (ntransCtx c₂)

private def compOuterCtx2 {α : Type*} (o : Ctx α) : Ctx2 α → Ctx2 α
  | .leftRight outer c₁ c₂ => .leftRight (o.comp outer) c₁ c₂
  | .rightLeft outer c₂ c₁ => .rightLeft (o.comp outer) c₂ c₁

private def designateRevCtx2 {α : Type*} (x : Ctx2 α) : Ctx α :=
  x.rev.designateCtx.rev

private theorem compOuterCtx2_fill1 {α : Type*} (o : Ctx α) (x : Ctx2 α) (t : BinTree α) :
    (compOuterCtx2 o x).fill1 t = o.comp (x.fill1 t) := by
  cases x <;> simp [compOuterCtx2, Ctx.comp_assoc]

private theorem ntransCtx2_compOuter_fill2 (o : Ctx (IntForm I At)) (x : Ctx2 (IntForm I At))
    (u : BinTree (ClassForm I At)) :
    (ntransCtx2 (compOuterCtx2 o x)).fill2 u =
      (ntransCtx o).comp ((ntransCtx2 x).fill2 u) := by
  cases x <;> simp [compOuterCtx2, ntransCtx2, Ctx.comp_assoc]

private theorem ntransCtx2_fill1 (x₀ : Ctx2 (IntForm I At)) (T₀ : BinTree (IntForm I At)) :
    (ntransCtx2 x₀).fill1 (ntransTree T₀) = ntransCtx (x₀.fill1 T₀) := by
  cases x₀ <;> simp [ntransCtx2]

private theorem ntransCtx2_fill1Struct (x₀ : Ctx2 (IntForm I At)) (s₀ : Struct (IntForm I At)) :
    (ntransCtx2 x₀).fill1Struct (ntransStruct s₀) = ntransCtx (x₀.fill1Struct s₀) := by
  cases x₀ with
  | leftRight outer c₁ c₂ =>
    simp only [ntransCtx2, Ctx2.fill1Struct_rightLeft, Ctx2.fill1Struct_leftRight,
      ntransCtx_fillStruct]
    cases c₁.fillStruct s₀ <;> simp
  | rightLeft outer c₂ c₁ =>
    simp only [ntransCtx2, Ctx2.fill1Struct_leftRight, Ctx2.fill1Struct_rightLeft,
      ntransCtx_fillStruct]
    cases c₁.fillStruct s₀ <;> simp

private theorem designateRev_fill1Struct {α : Type*} (x₀ : Ctx2 α) (s₀ : Struct α) :
    designateRev (x₀.fill1Struct s₀) = (designateRevCtx2 x₀).fillStruct s₀ := by
  have h1 : (x₀.fill1Struct s₀).rev = x₀.rev.fill1Struct (Struct.rev s₀) :=
    (Ctx2.rev_fill1Struct x₀ s₀).symm
  have h2 : Struct.rev (x₀.rev.designateCtx.fillStruct (Struct.rev s₀)) =
      (designateRevCtx2 x₀).fillStruct s₀ := by
    have h := Ctx.rev_fillStruct x₀.rev.designateCtx (Struct.rev s₀)
    rw [Struct.rev_rev] at h
    exact h.symm
  rw [designateRev_eq_rev_designate, h1, designate_fill1Struct, h2]

private theorem designateRev_fill1 {α : Type*} (x₀ : Ctx2 α) (T₀ : BinTree α) :
    designateRev (x₀.fill1 T₀) = some ((designateRevCtx2 x₀).fill T₀) := by
  rw [← Ctx2.fill1Struct_some, designateRev_fill1Struct, Ctx.fillStruct_some]

private theorem ctx2_replace_tree_equiv (x₀ : Ctx2 (IntForm I At)) (C : IntForm I At)
    (T₀' : BinTree (IntForm I At)) :
    StructEquiv (((ntransCtx2 x₀).fill2 (.leaf C.trans)).fill (ntransTree T₀'))
      (translatedSequent (some ((designateRevCtx2 x₀).fill T₀')) C) := by
  rw [← Ctx2.fill1_fill2, ntransCtx2_fill1, ← designateRev_fill1]
  exact ntransCtx_fill_equiv_translatedSequent (x₀.fill1 T₀') C

private theorem ctx2_erase_equiv (x₀ : Ctx2 (IntForm I At)) (C : IntForm I At)
    {Γ' : BinTree (ClassForm I At)}
    (hΘ : ((ntransCtx2 x₀).fill2 (.leaf C.trans)).fillStruct none = some Γ') :
    StructEquiv Γ' (translatedSequent ((designateRevCtx2 x₀).fillStruct none) C) := by
  rw [Ctx2.fillStruct_none_fill2, ← ntransStruct_none (I := I) (At := At),
    ntransCtx2_fill1Struct, Option.some.injEq] at hΘ
  subst hΘ
  rw [← designateRev_fill1Struct]
  exact ntransCtx_fill_equiv_translatedSequent (x₀.fill1Struct none) C

private theorem split_fill_ntransTree {Θ' : Ctx (ClassForm I At)}
    {T : BinTree (ClassForm I At)} {r₀ : BinTree (IntForm I At)}
    (h : Θ'.fill T = ntransTree r₀) :
    ∃ (c₁ : Ctx (IntForm I At)) (T₀ : BinTree (IntForm I At)),
      r₀ = c₁.fill T₀ ∧ Θ' = ntransCtx c₁ ∧ T = ntransTree T₀ := by
  induction Θ' generalizing r₀ with
  | hole =>
    exact ⟨.hole, r₀, by simp, by simp, by simpa using h⟩
  | left c r ih =>
    cases r₀ with
    | leaf A => simp at h
    | node a b =>
      simp only [Ctx.fill_left, ntransTree_node, BinTree.node.injEq] at h
      obtain ⟨hL, rfl⟩ := h
      obtain ⟨c₁, T₀, rfl, rfl, rfl⟩ := ih hL
      exact ⟨.right a c₁, T₀, by simp, by simp, rfl⟩
  | right l c ih =>
    cases r₀ with
    | leaf A => simp at h
    | node a b =>
      simp only [Ctx.fill_right, ntransTree_node, BinTree.node.injEq] at h
      obtain ⟨rfl, hR⟩ := h
      obtain ⟨c₁, T₀, rfl, rfl, rfl⟩ := ih hR
      exact ⟨.left c₁ b, T₀, by simp, by simp, rfl⟩

private theorem split_fill_ntransCtx {Θ : Ctx (ClassForm I At)}
    {T : BinTree (ClassForm I At)} {Θ₀ : Ctx (IntForm I At)} {C : IntForm I At}
    (h : Θ.fill T = (ntransCtx Θ₀).fill (.leaf C.trans)) :
    (∃ (Θ_out c_in : Ctx (IntForm I At)),
        T = (ntransCtx c_in).fill (.leaf C.trans) ∧
          Θ₀ = Θ_out.comp c_in ∧ Θ = ntransCtx Θ_out) ∨
      (∃ (x₀ : Ctx2 (IntForm I At)) (T₀ : BinTree (IntForm I At)),
        T = ntransTree T₀ ∧
          Θ₀ = x₀.fill1 T₀ ∧
          Θ = (ntransCtx2 x₀).fill2 (.leaf C.trans)) := by
  induction Θ₀ generalizing Θ with
  | hole =>
    cases Θ with
    | hole =>
      exact Or.inl ⟨.hole, .hole, by simpa using h, by simp, by simp⟩
    | left _ _ => simp at h
    | right _ _ => simp at h
  | left c₀ r₀ ih =>
    cases Θ with
    | hole =>
      exact Or.inl ⟨.hole, .left c₀ r₀, by simpa using h, by simp, by simp⟩
    | right l Θ' =>
      simp only [Ctx.fill_right, ntransCtx_left, BinTree.node.injEq] at h
      obtain ⟨rfl, hR⟩ := h
      rcases ih hR with ⟨Θ_out, c_in, hT, rfl, rfl⟩ | ⟨x₀, T₀, hT, rfl, rfl⟩
      · exact Or.inl ⟨.left Θ_out r₀, c_in, hT, by simp, by simp⟩
      · refine Or.inr ⟨compOuterCtx2 (.left .hole r₀) x₀, T₀, hT, ?_, ?_⟩
        · simp [compOuterCtx2_fill1]
        · simp [ntransCtx2_compOuter_fill2]
    | left Θ' r =>
      simp only [Ctx.fill_left, ntransCtx_left, Ctx.fill_right, BinTree.node.injEq] at h
      obtain ⟨hL, rfl⟩ := h
      obtain ⟨c₁, T₀, rfl, rfl, rfl⟩ := split_fill_ntransTree hL
      exact Or.inr ⟨.rightLeft .hole c₀ c₁, T₀, rfl, by simp, by simp [ntransCtx2]⟩
  | right l₀ c₀ ih =>
    cases Θ with
    | hole =>
      exact Or.inl ⟨.hole, .right l₀ c₀, by simpa using h, by simp, by simp⟩
    | left Θ' r =>
      simp only [Ctx.fill_left, ntransCtx_right, BinTree.node.injEq] at h
      obtain ⟨hL, rfl⟩ := h
      rcases ih hL with ⟨Θ_out, c_in, hT, rfl, rfl⟩ | ⟨x₀, T₀, hT, rfl, rfl⟩
      · exact Or.inl ⟨.right l₀ Θ_out, c_in, hT, by simp, by simp⟩
      · refine Or.inr ⟨compOuterCtx2 (.right l₀ .hole) x₀, T₀, hT, ?_, ?_⟩
        · simp [compOuterCtx2_fill1]
        · simp [ntransCtx2_compOuter_fill2]
    | right l Θ' =>
      simp only [Ctx.fill_right, ntransCtx_right, Ctx.fill_left, BinTree.node.injEq] at h
      obtain ⟨rfl, hR⟩ := h
      obtain ⟨c₁, T₀, rfl, rfl, rfl⟩ := split_fill_ntransTree hR
      exact Or.inr ⟨.leftRight .hole c₁ c₀, T₀, rfl, by simp, by simp [ntransCtx2]⟩

private theorem ntransCtx_fill_eq_leaf {c : Ctx (IntForm I At)} {X Y : ClassForm I At}
    (h : (ntransCtx c).fill (.leaf X) = .leaf Y) :
    c = .hole ∧ X = Y := by
  cases c with
  | hole => exact ⟨rfl, by simpa using h⟩
  | left _ _ => simp at h
  | right _ _ => simp at h

private theorem ntransTree_eq_leaf {T₀ : BinTree (IntForm I At)} {X : ClassForm I At}
    (h : .leaf X = ntransTree T₀) :
    ∃ D : IntForm I At, T₀ = .leaf D ∧ X = D.ntrans := by
  cases T₀ with
  | leaf D =>
    simp only [ntransTree_leaf, BinTree.leaf.injEq] at h
    exact ⟨D, rfl, h⟩
  | node _ _ => simp at h

private theorem split_fill_leaf_ntransCtx {Θ : Ctx (ClassForm I At)}
    {X : ClassForm I At} {Θ₀ : Ctx (IntForm I At)} {C : IntForm I At}
    (h : Θ.fill (.leaf X) = (ntransCtx Θ₀).fill (.leaf C.trans)) :
    (X = C.trans ∧ Θ = ntransCtx Θ₀) ∨
      (∃ (x₀ : Ctx2 (IntForm I At)) (D : IntForm I At),
        X = D.ntrans ∧
          Θ₀ = x₀.fill1 (.leaf D) ∧
          Θ = (ntransCtx2 x₀).fill2 (.leaf C.trans)) := by
  rcases split_fill_ntransCtx h with ⟨Θ_out, c_in, hT, rfl, rfl⟩ | ⟨x₀, T₀, hT, rfl, rfl⟩
  · obtain ⟨rfl, hEq⟩ := ntransCtx_fill_eq_leaf hT.symm
    exact Or.inl ⟨hEq.symm, by simp⟩
  · obtain ⟨D, rfl, rfl⟩ := ntransTree_eq_leaf hT
    exact Or.inr ⟨x₀, D, rfl, rfl, rfl⟩

private theorem mem_leaves_ntransCtx_fill_leaf (c : Ctx (IntForm I At)) (X : ClassForm I At) :
    X ∈ ((ntransCtx c).fill (.leaf X)).leaves := by
  induction c <;> simp [*]

private theorem mem_or_ntrans_of_mem_ntransCtx_fill {c : Ctx (IntForm I At)} {C : IntForm I At}
    {X : ClassForm I At} (hX : X ∈ ((ntransCtx c).fill (.leaf C.trans)).leaves) :
    X = C.trans ∨ IsNtransLeaf X := by
  induction c with
  | hole =>
    simp only [ntransCtx_hole, Ctx.fill_hole, BinTree.leaves_leaf, List.mem_singleton] at hX
    exact Or.inl hX
  | left c₀ r₀ ih =>
    simp only [ntransCtx_left, Ctx.fill_right, BinTree.leaves_node, List.mem_append,
      leaves_ntransTree, List.mem_map] at hX
    rcases hX with ⟨A, _, rfl⟩ | hX
    · exact Or.inr (isNtransLeaf_ntrans A)
    · exact ih hX
  | right l₀ c₀ ih =>
    simp only [ntransCtx_right, Ctx.fill_left, BinTree.leaves_node, List.mem_append,
      leaves_ntransTree, List.mem_map] at hX
    rcases hX with hX | ⟨A, _, rfl⟩
    · exact ih hX
    · exact Or.inr (isNtransLeaf_ntrans A)

end ContextSplittingHelpers

/-! ### Per-Rule Case Lemmas for Cut-Free Completeness -/

section RuleCaseHelpers

variable {I At : Type*} [Preorder I] {sig : SDML I} {n : ℕ}

private theorem not_mem_leaves_of_allQuestAx {ax : SubexpAxiom} {Δ : BinTree (ClassForm I At)}
    (hax : AllQuestAx sig ax Δ) (C : IntForm I At) :
    C.trans ∉ Δ.leaves := by
  intro hmem
  obtain ⟨k, F, hEq, _⟩ := (AllQuestAx.iff_forall_mem_leaves Δ).mp hax C.trans hmem
  exact not_isTransLeaf_quest k F ((isTransLeaf_iff _).mpr ⟨C, hEq.symm⟩)

private theorem completeness_case_init {A : ClassForm I At} {Θ₀ : Ctx (IntForm I At)}
    {Γ : Struct (IntForm I At)} {C : IntForm I At}
    (hS₀ : .node (.leaf A) (.leaf A.neg) = (ntransCtx Θ₀).fill (.leaf C.trans))
    (hΓ : designateRev Θ₀ = Γ) :
    AcLLPlusCutFree sig Γ C := by
  cases Θ₀ with
  | hole => simp at hS₀
  | left c₀ r₀ =>
    simp only [ntransCtx_left, Ctx.fill_right, BinTree.node.injEq] at hS₀
    obtain ⟨hL, hR⟩ := hS₀
    obtain ⟨D, rfl, hD⟩ := ntransTree_eq_leaf hL
    obtain ⟨rfl, hC⟩ := ntransCtx_fill_eq_leaf hR.symm
    have hCD : C = D := by
      rw [hD, IntForm.neg_ntrans, IntForm.trans_inj] at hC
      exact hC
    subst hCD hΓ
    simpa using AcLLPlusCutFree.init (sig := sig) C
  | right l₀ c₀ =>
    simp only [ntransCtx_right, Ctx.fill_left, BinTree.node.injEq] at hS₀
    obtain ⟨hL, hR⟩ := hS₀
    obtain ⟨rfl, hC⟩ := ntransCtx_fill_eq_leaf hL.symm
    subst hC
    rw [IntForm.neg_trans] at hR
    obtain ⟨D, rfl, hD⟩ := ntransTree_eq_leaf hR
    have hCD : C = D := IntForm.ntrans_inj.mp hD
    subst hCD hΓ
    simpa [designateRev_eq_rev_designate, designate_left_eq] using
      AcLLPlusCutFree.init (sig := sig) C

private theorem completeness_case_one {Θ₀ : Ctx (IntForm I At)}
    {Γ : Struct (IntForm I At)} {C : IntForm I At}
    (hS₀ : (.leaf .one : BinTree (ClassForm I At)) = (ntransCtx Θ₀).fill (.leaf C.trans))
    (hΓ : designateRev Θ₀ = Γ) :
    AcLLPlusCutFree sig Γ C := by
  obtain ⟨rfl, hC⟩ := ntransCtx_fill_eq_leaf hS₀.symm
  rw [← IntForm.trans_one (I := I) (At := At)] at hC
  have hCone : C = .one := IntForm.trans_inj.mp hC
  subst hCone hΓ
  simpa using AcLLPlusCutFree.oneR (sig := sig)

private theorem completeness_case_top {Θ : Ctx (ClassForm I At)} {Θ₀ : Ctx (IntForm I At)}
    {Γ : Struct (IntForm I At)} {C : IntForm I At}
    (hS₀ : Θ.fill (.leaf .top) = (ntransCtx Θ₀).fill (.leaf C.trans)) :
    AcLLPlusCutFree sig Γ C := by
  rcases split_fill_leaf_ntransCtx hS₀ with ⟨hC, _⟩ | ⟨_, D, hD, _, _⟩
  · rw [← IntForm.trans_top (I := I) (At := At)] at hC
    have hCtop : C = .top := IntForm.trans_inj.mp hC.symm
    subst hCtop
    exact AcLLPlusCutFree.topR Γ
  · rw [← IntForm.trans_top (I := I) (At := At)] at hD
    exact False.elim (IntForm.trans_ne_ntrans .top D hD)

private theorem completeness_case_bot
    (ih : ∀ {Γ' : Struct (IntForm I At)} {C' : IntForm I At},
      CacLLDepth sig n (translatedSequent Γ' C') → AcLLPlusCutFree sig Γ' C')
    {Θ : Ctx (ClassForm I At)} {Γ' : BinTree (ClassForm I At)} {Θ₀ : Ctx (IntForm I At)}
    {Γ : Struct (IntForm I At)} {C : IntForm I At}
    (hS₀ : Θ.fill (.leaf .bot) = (ntransCtx Θ₀).fill (.leaf C.trans))
    (hΓ : designateRev Θ₀ = Γ)
    (hΘ : Θ.fillStruct none = some Γ')
    (hP : CacLLDepth sig n Γ') :
    AcLLPlusCutFree sig Γ C := by
  rcases split_fill_leaf_ntransCtx hS₀ with ⟨hC, _⟩ | ⟨x₀, D, hD, rfl, rfl⟩
  · rw [← IntForm.ntrans_one (I := I) (At := At)] at hC
    exact False.elim (IntForm.trans_ne_ntrans C .one hC.symm)
  · rw [← IntForm.ntrans_one (I := I) (At := At)] at hD
    have hDone : D = .one := IntForm.ntrans_inj.mp hD.symm
    subst hDone
    rw [designateRev_fill1] at hΓ
    subst hΓ
    exact AcLLPlusCutFree.oneL (designateRevCtx2 x₀) C
      (ih (hP.of_structEquiv (ctx2_erase_equiv x₀ C hΘ)))

omit [Preorder I] in
private theorem impRR_premise_structEquiv (Θ₀ : Ctx (IntForm I At)) (Γ : Struct (IntForm I At))
    (hdes : designate (ntransCtx Θ₀) = ntransStruct Γ) (A B : IntForm I At) :
    StructEquiv ((ntransCtx Θ₀).fill (.node (.leaf A.ntrans) (.leaf B.trans)))
      (translatedSequent (some (Struct.mergeLeft (.leaf A) Γ)) B) := by
  have hd := (designate_correct (ntransCtx Θ₀) (.node (.leaf A.ntrans) (.leaf B.trans))).symm
  rw [hdes] at hd
  rw [translatedSequent_some, ntransTree_mergeLeft, ntransTree_leaf]
  cases hs : ntransStruct Γ with
  | none =>
    rw [hs, Struct.mergeRight_none] at hd
    simpa using hd
  | some t =>
    rw [hs, Struct.mergeRight_some] at hd
    rw [Struct.mergeRight_some]
    exact hd.trans (.assoc1 t (.leaf A.ntrans) (.leaf B.trans))

omit [Preorder I] in
private theorem impLR_premise_structEquiv (Θ₀ : Ctx (IntForm I At)) (Γ : Struct (IntForm I At))
    (hdes : designate (ntransCtx Θ₀) = ntransStruct Γ) (A B : IntForm I At) :
    StructEquiv ((ntransCtx Θ₀).fill (.node (.leaf B.trans) (.leaf A.ntrans)))
      (translatedSequent (some (Struct.mergeRight Γ (.leaf A))) B) := by
  have hd := (designate_correct (ntransCtx Θ₀) (.node (.leaf B.trans) (.leaf A.ntrans))).symm
  rw [hdes] at hd
  rw [translatedSequent_some, ntransTree_mergeRight, ntransTree_leaf]
  cases hs : ntransStruct Γ with
  | none =>
    rw [hs, Struct.mergeRight_none] at hd
    rw [Struct.mergeLeft_none]
    exact hd.trans (.exch (.leaf A.ntrans) (.leaf B.trans))
  | some t =>
    rw [hs, Struct.mergeRight_some] at hd
    rw [Struct.mergeLeft_some]
    exact hd.trans ((StructEquiv.assoc1 t (.leaf B.trans) (.leaf A.ntrans)).trans
      ((StructEquiv.exch (.leaf A.ntrans) (.node t (.leaf B.trans))).trans
        (.assoc1 (.leaf A.ntrans) t (.leaf B.trans))))

private theorem completeness_case_parr
    (ih : ∀ {Γ' : Struct (IntForm I At)} {C' : IntForm I At},
      CacLLDepth sig n (translatedSequent Γ' C') → AcLLPlusCutFree sig Γ' C')
    {Θ : Ctx (ClassForm I At)} {F G : ClassForm I At} {Θ₀ : Ctx (IntForm I At)}
    {Γ : Struct (IntForm I At)} {C : IntForm I At}
    (hS₀ : Θ.fill (.leaf (.parr F G)) = (ntransCtx Θ₀).fill (.leaf C.trans))
    (hΓ : designateRev Θ₀ = Γ)
    (hdes : designate (ntransCtx Θ₀) = ntransStruct Γ)
    (hP : CacLLDepth sig n (Θ.fill (.node (.leaf F) (.leaf G)))) :
    AcLLPlusCutFree sig Γ C := by
  rcases split_fill_leaf_ntransCtx hS₀ with ⟨hC, rfl⟩ | ⟨x₀, D, hD, rfl, rfl⟩
  · cases C with
    | impR A B =>
      simp only [IntForm.trans_impR, ClassForm.parr.injEq] at hC
      rcases hC with ⟨rfl, rfl⟩
      exact AcLLPlusCutFree.impRR Γ A B
        (ih (hP.of_structEquiv (impRR_premise_structEquiv Θ₀ Γ hdes A B)))
    | impL B A =>
      simp only [IntForm.trans_impL, ClassForm.parr.injEq] at hC
      rcases hC with ⟨rfl, rfl⟩
      exact AcLLPlusCutFree.impLR Γ A B
        (ih (hP.of_structEquiv (impLR_premise_structEquiv Θ₀ Γ hdes A B)))
    | _ => simp at hC
  · cases D with
    | tensor B₁ B₂ =>
      simp only [IntForm.ntrans_tensor, ClassForm.parr.injEq] at hD
      rcases hD with ⟨rfl, rfl⟩
      rw [designateRev_fill1] at hΓ
      subst hΓ
      have hnt : BinTree.node (.leaf B₂.ntrans) (.leaf B₁.ntrans) =
          ntransTree (.node (.leaf B₁) (.leaf B₂)) := by simp
      rw [hnt] at hP
      exact AcLLPlusCutFree.tensorL (designateRevCtx2 x₀) B₁ B₂ C
        (ih (hP.of_structEquiv (ctx2_replace_tree_equiv x₀ C (.node (.leaf B₁) (.leaf B₂)))))
    | _ => simp at hD

private theorem completeness_case_tensor
    (ih : ∀ {Γ' : Struct (IntForm I At)} {C' : IntForm I At},
      CacLLDepth sig n (translatedSequent Γ' C') → AcLLPlusCutFree sig Γ' C')
    {Δ₁ Δ₂ : Struct (ClassForm I At)} {F G : ClassForm I At} {Θ₀ : Ctx (IntForm I At)}
    {Γ : Struct (IntForm I At)} {C : IntForm I At}
    (hS₀ : Struct.mergeRight (Struct.merge Δ₁ Δ₂) (.leaf (.tensor F G)) =
      (ntransCtx Θ₀).fill (.leaf C.trans))
    (hΓ : designateRev Θ₀ = Γ)
    (h₁ : CacLLDepth sig n (Struct.mergeRight Δ₁ (.leaf G)))
    (h₂ : CacLLDepth sig n (Struct.mergeRight Δ₂ (.leaf F))) :
    AcLLPlusCutFree sig Γ C := by
  have hPos : .tensor F G = C.trans → Struct.merge Δ₁ Δ₂ = ntransStruct Γ →
      AcLLPlusCutFree sig Γ C := by
    intro hC hm
    cases C with
    | tensor A B =>
      simp only [IntForm.trans_tensor, ClassForm.tensor.injEq] at hC
      rcases hC with ⟨rfl, rfl⟩
      have hNall : ∀ X ∈ Struct.leaves (Struct.merge Δ₁ Δ₂), IsNtransLeaf X := by
        rw [hm]
        intro X hX
        cases Γ with
        | none => simp at hX
        | some G₀ =>
          simp only [ntransStruct_some, Struct.leaves_some, leaves_ntransTree,
            List.mem_map] at hX
          rcases hX with ⟨Y, _, rfl⟩
          exact isNtransLeaf_ntrans Y
      obtain ⟨Γ_B, rfl⟩ := exists_ntransStruct_of_all_ntrans (S := Δ₁)
        (fun X hX => hNall X (by simp [hX]))
      obtain ⟨Γ_A, rfl⟩ := exists_ntransStruct_of_all_ntrans (S := Δ₂)
        (fun X hX => hNall X (by simp [hX]))
      rw [← ntransStruct_merge, ntransStruct_inj] at hm
      subst hm
      rw [← translatedSequent_def] at h₁ h₂
      exact AcLLPlusCutFree.tensorR Γ_A Γ_B A B (ih h₂) (ih h₁)
    | _ => simp at hC
  cases Θ₀ with
  | hole =>
    cases hm : Struct.merge Δ₁ Δ₂ with
    | none =>
      rw [hm, Struct.mergeRight_none, ntransCtx_hole, Ctx.fill_hole, BinTree.leaf.injEq] at hS₀
      rw [designateRev_hole] at hΓ
      subst hΓ
      exact hPos hS₀ (by simpa using hm)
    | some M =>
      rw [hm] at hS₀
      simp at hS₀
  | left c₀ r₀ =>
    cases hm : Struct.merge Δ₁ Δ₂ with
    | none =>
      rw [hm] at hS₀
      simp at hS₀
    | some M =>
      rw [hm, Struct.mergeRight_some, ntransCtx_left, Ctx.fill_right, BinTree.node.injEq] at hS₀
      obtain ⟨rfl, hR⟩ := hS₀
      obtain ⟨rfl, hC⟩ := ntransCtx_fill_eq_leaf hR.symm
      rw [designateRev_left_hole] at hΓ
      subst hΓ
      exact hPos hC.symm (by simpa using hm)
  | right l₀ c₀ =>
    cases hm : Struct.merge Δ₁ Δ₂ with
    | none =>
      rw [hm] at hS₀
      simp at hS₀
    | some M =>
      rw [hm, Struct.mergeRight_some, ntransCtx_right, Ctx.fill_left, BinTree.node.injEq] at hS₀
      obtain ⟨rfl, hR⟩ := hS₀
      obtain ⟨D, rfl, hD⟩ := ntransTree_eq_leaf hR
      rcases split_merge_ntransCtx_right D hm with
        ⟨Δ_arg, c₁, rfl, rfl, hrev⟩ | ⟨Δ_arg, c₁, rfl, rfl, hrev⟩
      · rw [hrev] at hΓ
        subst hΓ
        cases D with
        | impR A B =>
          simp only [IntForm.ntrans_impR, ClassForm.tensor.injEq] at hD
          rcases hD with ⟨rfl, rfl⟩
          rw [← translatedSequent_def] at h₁
          exact AcLLPlusCutFree.impRL (designateRevRightCtx c₁) Δ_arg A B C (ih h₁)
            (ih (h₂.of_structEquiv (mergeRight_some_ntransCtx_equiv c₁ B C)))
        | impL B A =>
          simp only [IntForm.ntrans_impL, ClassForm.tensor.injEq] at hD
          rcases hD with ⟨rfl, rfl⟩
          exact False.elim (not_cacllCutFree_mergeRight_ntrans sig Δ_arg B h₁.toCutFree)
        | _ => simp at hD
      · rw [hrev] at hΓ
        subst hΓ
        cases D with
        | impR A B =>
          simp only [IntForm.ntrans_impR, ClassForm.tensor.injEq] at hD
          rcases hD with ⟨rfl, rfl⟩
          exact False.elim (not_cacllCutFree_mergeRight_ntrans sig Δ_arg B h₂.toCutFree)
        | impL B A =>
          simp only [IntForm.ntrans_impL, ClassForm.tensor.injEq] at hD
          rcases hD with ⟨rfl, rfl⟩
          rw [← translatedSequent_def] at h₂
          exact AcLLPlusCutFree.impLL (designateRevRightCtx c₁) Δ_arg A B C (ih h₂)
            (ih (h₁.of_structEquiv (mergeRight_some_ntransCtx_equiv c₁ B C)))
        | _ => simp at hD

private theorem completeness_case_oplus1
    (ih : ∀ {Γ' : Struct (IntForm I At)} {C' : IntForm I At},
      CacLLDepth sig n (translatedSequent Γ' C') → AcLLPlusCutFree sig Γ' C')
    {Θ : Ctx (ClassForm I At)} {F₁ F₂ : ClassForm I At} {Θ₀ : Ctx (IntForm I At)}
    {Γ : Struct (IntForm I At)} {C : IntForm I At}
    (hS₀ : Θ.fill (.leaf (.oplus F₁ F₂)) = (ntransCtx Θ₀).fill (.leaf C.trans))
    (hΓ : designateRev Θ₀ = Γ)
    (hP : CacLLDepth sig n (Θ.fill (.leaf F₁))) :
    AcLLPlusCutFree sig Γ C := by
  rcases split_fill_leaf_ntransCtx hS₀ with ⟨hC, rfl⟩ | ⟨x₀, D, hD, rfl, rfl⟩
  · cases C with
    | oplus A₁ A₂ =>
      simp only [IntForm.trans_oplus, ClassForm.oplus.injEq] at hC
      rcases hC with ⟨rfl, rfl⟩
      subst hΓ
      exact AcLLPlusCutFree.oplusR1 _ A₁ A₂
        (ih (hP.of_structEquiv (ntransCtx_fill_equiv_translatedSequent Θ₀ A₁)))
    | _ => simp at hC
  · cases D with
    | amp A₁ A₂ =>
      simp only [IntForm.ntrans_amp, ClassForm.oplus.injEq] at hD
      rcases hD with ⟨rfl, rfl⟩
      rw [designateRev_fill1] at hΓ
      subst hΓ
      have hnt : BinTree.leaf A₁.ntrans = ntransTree (.leaf A₁) := by simp
      rw [hnt] at hP
      exact AcLLPlusCutFree.ampL1 (designateRevCtx2 x₀) A₁ A₂ C
        (ih (hP.of_structEquiv (ctx2_replace_tree_equiv x₀ C (.leaf A₁))))
    | _ => simp at hD

private theorem completeness_case_oplus2
    (ih : ∀ {Γ' : Struct (IntForm I At)} {C' : IntForm I At},
      CacLLDepth sig n (translatedSequent Γ' C') → AcLLPlusCutFree sig Γ' C')
    {Θ : Ctx (ClassForm I At)} {F₁ F₂ : ClassForm I At} {Θ₀ : Ctx (IntForm I At)}
    {Γ : Struct (IntForm I At)} {C : IntForm I At}
    (hS₀ : Θ.fill (.leaf (.oplus F₁ F₂)) = (ntransCtx Θ₀).fill (.leaf C.trans))
    (hΓ : designateRev Θ₀ = Γ)
    (hP : CacLLDepth sig n (Θ.fill (.leaf F₂))) :
    AcLLPlusCutFree sig Γ C := by
  rcases split_fill_leaf_ntransCtx hS₀ with ⟨hC, rfl⟩ | ⟨x₀, D, hD, rfl, rfl⟩
  · cases C with
    | oplus A₁ A₂ =>
      simp only [IntForm.trans_oplus, ClassForm.oplus.injEq] at hC
      rcases hC with ⟨rfl, rfl⟩
      subst hΓ
      exact AcLLPlusCutFree.oplusR2 _ A₁ A₂
        (ih (hP.of_structEquiv (ntransCtx_fill_equiv_translatedSequent Θ₀ A₂)))
    | _ => simp at hC
  · cases D with
    | amp A₁ A₂ =>
      simp only [IntForm.ntrans_amp, ClassForm.oplus.injEq] at hD
      rcases hD with ⟨rfl, rfl⟩
      rw [designateRev_fill1] at hΓ
      subst hΓ
      have hnt : BinTree.leaf A₂.ntrans = ntransTree (.leaf A₂) := by simp
      rw [hnt] at hP
      exact AcLLPlusCutFree.ampL2 (designateRevCtx2 x₀) A₁ A₂ C
        (ih (hP.of_structEquiv (ctx2_replace_tree_equiv x₀ C (.leaf A₂))))
    | _ => simp at hD

private theorem completeness_case_amp
    (ih : ∀ {Γ' : Struct (IntForm I At)} {C' : IntForm I At},
      CacLLDepth sig n (translatedSequent Γ' C') → AcLLPlusCutFree sig Γ' C')
    {Θ : Ctx (ClassForm I At)} {F₁ F₂ : ClassForm I At} {Θ₀ : Ctx (IntForm I At)}
    {Γ : Struct (IntForm I At)} {C : IntForm I At}
    (hS₀ : Θ.fill (.leaf (.amp F₁ F₂)) = (ntransCtx Θ₀).fill (.leaf C.trans))
    (hΓ : designateRev Θ₀ = Γ)
    (hP₁ : CacLLDepth sig n (Θ.fill (.leaf F₁)))
    (hP₂ : CacLLDepth sig n (Θ.fill (.leaf F₂))) :
    AcLLPlusCutFree sig Γ C := by
  rcases split_fill_leaf_ntransCtx hS₀ with ⟨hC, rfl⟩ | ⟨x₀, D, hD, rfl, rfl⟩
  · cases C with
    | amp A₁ A₂ =>
      simp only [IntForm.trans_amp, ClassForm.amp.injEq] at hC
      rcases hC with ⟨rfl, rfl⟩
      subst hΓ
      exact AcLLPlusCutFree.ampR _ A₁ A₂
        (ih (hP₁.of_structEquiv (ntransCtx_fill_equiv_translatedSequent Θ₀ A₁)))
        (ih (hP₂.of_structEquiv (ntransCtx_fill_equiv_translatedSequent Θ₀ A₂)))
    | _ => simp at hC
  · cases D with
    | oplus A₁ A₂ =>
      simp only [IntForm.ntrans_oplus, ClassForm.amp.injEq] at hD
      rcases hD with ⟨rfl, rfl⟩
      rw [designateRev_fill1] at hΓ
      subst hΓ
      have hnt₁ : BinTree.leaf A₁.ntrans = ntransTree (.leaf A₁) := by simp
      have hnt₂ : BinTree.leaf A₂.ntrans = ntransTree (.leaf A₂) := by simp
      rw [hnt₁] at hP₁
      rw [hnt₂] at hP₂
      exact AcLLPlusCutFree.oplusL (designateRevCtx2 x₀) A₁ A₂ C
        (ih (hP₁.of_structEquiv (ctx2_replace_tree_equiv x₀ C (.leaf A₁))))
        (ih (hP₂.of_structEquiv (ctx2_replace_tree_equiv x₀ C (.leaf A₂))))
    | _ => simp at hD

private theorem completeness_case_prom
    (ih : ∀ {Γ' : Struct (IntForm I At)} {C' : IntForm I At},
      CacLLDepth sig n (translatedSequent Γ' C') → AcLLPlusCutFree sig Γ' C')
    {Γ₀ Γ' : Struct (ClassForm I At)} {i : I} {F : ClassForm I At}
    {Θ₀ : Ctx (IntForm I At)} {Γ : Struct (IntForm I At)} {C : IntForm I At}
    (hS₀ : Struct.mergeRight Γ₀ (.leaf (.bang i F)) = (ntransCtx Θ₀).fill (.leaf C.trans))
    (hdes : designate (ntransCtx Θ₀) = ntransStruct Γ)
    (hup : upsetClassicalStruct sig i Γ₀ = some Γ')
    (hP : CacLLDepth sig n (Struct.mergeRight Γ' (.leaf F))) :
    AcLLPlusCutFree sig Γ C := by
  let c_cl : Ctx (ClassForm I At) := Option.elim Γ₀ .hole (fun t => .right t .hole)
  have hc_fill : c_cl.fill (.leaf (.bang i F)) = Struct.mergeRight Γ₀ (.leaf (.bang i F)) := by
    cases Γ₀ <;> simp [c_cl]
  have hc_des : designate c_cl = Γ₀ := by
    cases Γ₀ <;> simp [c_cl]
  rw [← hc_fill] at hS₀
  rcases split_fill_leaf_ntransCtx hS₀ with ⟨hC, hcEq⟩ | ⟨_, D, hD, _, _⟩
  · have hΓ₀ : Γ₀ = ntransStruct Γ := by
      rw [← hc_des, hcEq, hdes]
    subst hΓ₀
    cases C with
    | bang j A =>
      simp only [IntForm.trans_bang, ClassForm.bang.injEq] at hC
      rcases hC with ⟨rfl, rfl⟩
      rw [upsetClassicalStruct_ntransStruct, Option.map_eq_some_iff] at hup
      obtain ⟨Γ_int', hup_int, rfl⟩ := hup
      rw [← translatedSequent_def] at hP
      exact AcLLPlusCutFree.prom hup_int (ih hP)
    | _ => simp at hC
  · exact False.elim (not_isNtransLeaf_bang i F ((isNtransLeaf_iff _).mpr ⟨D, hD⟩))

private theorem completeness_case_der
    (ih : ∀ {Γ' : Struct (IntForm I At)} {C' : IntForm I At},
      CacLLDepth sig n (translatedSequent Γ' C') → AcLLPlusCutFree sig Γ' C')
    {Θ : Ctx (ClassForm I At)} {i : I} {F : ClassForm I At} {Θ₀ : Ctx (IntForm I At)}
    {Γ : Struct (IntForm I At)} {C : IntForm I At}
    (hS₀ : Θ.fill (.leaf (.quest i F)) = (ntransCtx Θ₀).fill (.leaf C.trans))
    (hΓ : designateRev Θ₀ = Γ)
    (hP : CacLLDepth sig n (Θ.fill (.leaf F))) :
    AcLLPlusCutFree sig Γ C := by
  rcases split_fill_leaf_ntransCtx hS₀ with ⟨hC, _⟩ | ⟨x₀, D, hD, rfl, rfl⟩
  · exact False.elim (not_isTransLeaf_quest i F ((isTransLeaf_iff _).mpr ⟨C, hC⟩))
  · cases D with
    | bang j A =>
      simp only [IntForm.ntrans_bang, ClassForm.quest.injEq] at hD
      rcases hD with ⟨rfl, rfl⟩
      rw [designateRev_fill1] at hΓ
      subst hΓ
      have hnt : BinTree.leaf A.ntrans = ntransTree (.leaf A) := by simp
      rw [hnt] at hP
      exact AcLLPlusCutFree.der (designateRevCtx2 x₀) i A C
        (ih (hP.of_structEquiv (ctx2_replace_tree_equiv x₀ C (.leaf A))))
    | _ => simp at hD

private theorem completeness_case_questW
    (ih : ∀ {Γ' : Struct (IntForm I At)} {C' : IntForm I At},
      CacLLDepth sig n (translatedSequent Γ' C') → AcLLPlusCutFree sig Γ' C')
    {Θ : Ctx (ClassForm I At)} {Δ Γ' : BinTree (ClassForm I At)} {Θ₀ : Ctx (IntForm I At)}
    {Γ : Struct (IntForm I At)} {C : IntForm I At}
    (hS₀ : Θ.fill Δ = (ntransCtx Θ₀).fill (.leaf C.trans))
    (hΓ : designateRev Θ₀ = Γ)
    (hax : AllQuestAx sig .W Δ)
    (hΘ : Θ.fillStruct none = some Γ')
    (hP : CacLLDepth sig n Γ') :
    AcLLPlusCutFree sig Γ C := by
  rcases split_fill_ntransCtx hS₀ with ⟨_, c_in, hT, _, _⟩ | ⟨x₀, Δ₀, rfl, rfl, rfl⟩
  · have hmem : C.trans ∈ Δ.leaves := by
      rw [hT]
      exact mem_leaves_ntransCtx_fill_leaf c_in C.trans
    exact False.elim (not_mem_leaves_of_allQuestAx hax C hmem)
  · rw [designateRev_fill1] at hΓ
    subst hΓ
    have hax₀ : AllBangAx sig .W Δ₀ := (AllQuestAx_ntransTree_iff sig .W Δ₀).mp hax
    exact AcLLPlusCutFree.bangW hax₀
      (ih (hP.of_structEquiv (ctx2_erase_equiv x₀ C hΘ)))

private theorem mem_leaves_plugKeep_of_hasKeep {α : Type*} {K : ContractCtx α}
    (hk : K.hasKeep = true) (Δ : BinTree α) {x : α} (hx : x ∈ Δ.leaves) :
    x ∈ Struct.leaves (K.plugKeep Δ) := by
  induction K with
  | keep => simpa using hx
  | drop => simp at hk
  | leaf _ => simp at hk
  | node l r ihl ihr =>
    simp only [ContractCtx.hasKeep_node, Bool.or_eq_true] at hk
    simp only [ContractCtx.plugKeep_node, Struct.leaves_merge, List.mem_append]
    exact hk.elim (fun hl => Or.inl (ihl hl)) (fun hr => Or.inr (ihr hr))

omit [Preorder I] in
private theorem exists_ntransContractCtx_of_plugKeep
    {K : ContractCtx (ClassForm I At)} {Δ : BinTree (ClassForm I At)}
    (hN : ∀ F ∈ Struct.leaves (K.plugKeep Δ), IsNtransLeaf F) :
    ∃ K₀ : ContractCtx (IntForm I At), K = K₀.rev.map IntForm.ntrans := by
  induction K with
  | keep => exact ⟨.keep, by simp⟩
  | drop => exact ⟨.drop, by simp⟩
  | leaf F =>
    obtain ⟨A, rfl⟩ := (isNtransLeaf_iff F).mp (hN F (by simp))
    exact ⟨.leaf A, by simp⟩
  | node l r ihl ihr =>
    simp only [ContractCtx.plugKeep_node, Struct.leaves_merge, List.mem_append] at hN
    obtain ⟨Kl, rfl⟩ := ihl (fun F hF => hN F (Or.inl hF))
    obtain ⟨Kr, rfl⟩ := ihr (fun F hF => hN F (Or.inr hF))
    exact ⟨.node Kr Kl, by simp⟩

private theorem completeness_case_questC
    (ih : ∀ {Γ' : Struct (IntForm I At)} {C' : IntForm I At},
      CacLLDepth sig n (translatedSequent Γ' C') → AcLLPlusCutFree sig Γ' C')
    {K : ContractCtx (ClassForm I At)} {Δ Γ' : BinTree (ClassForm I At)}
    {Θ₀ : Ctx (IntForm I At)} {Γ : Struct (IntForm I At)} {C : IntForm I At}
    (hS₀ : Γ' = (ntransCtx Θ₀).fill (.leaf C.trans))
    (hdes : designate (ntransCtx Θ₀) = ntransStruct Γ)
    (hkeep : K.hasKeep = true)
    (hax : AllQuestAx sig .C Δ)
    (hplug : K.plugKeep Δ = some Γ')
    (hP : CacLLDepth sig n (K.plugBothTree Δ)) :
    AcLLPlusCutFree sig Γ C := by
  subst hS₀
  have hnotmem : C.trans ∉ Δ.leaves := not_mem_leaves_of_allQuestAx hax C
  have hΔN : ∀ X ∈ Δ.leaves, IsNtransLeaf X := by
    intro X hX
    have hm : X ∈ ((ntransCtx Θ₀).fill (.leaf C.trans)).leaves := by
      have h1 := mem_leaves_plugKeep_of_hasKeep hkeep Δ hX
      simpa [hplug] using h1
    rcases mem_or_ntrans_of_mem_ntransCtx_fill hm with rfl | hN
    · exact False.elim (hnotmem hX)
    · exact hN
  obtain ⟨Δ₀, rfl⟩ := exists_ntransTree_of_all_ntrans hΔN
  have hax₀ : AllBangAx sig .C Δ₀ := (AllQuestAx_ntransTree_iff sig .C Δ₀).mp hax
  obtain ⟨S, hSk, hSpk, hSpb⟩ := ContractStarCtx.extract_of_not_mem hnotmem hplug
  rw [hkeep] at hSk
  obtain ⟨K_cl, hSdes, hKclKeep⟩ := ContractStarCtx.designate_hasKeep hSk
  have hpkEq : K_cl.plugKeep (ntransTree Δ₀) = ntransStruct Γ := by
    have hd := ContractStarCtx.designate_plugKeep S (ntransTree Δ₀)
    rw [hSpk, hdes, hSdes] at hd
    exact hd.symm
  obtain ⟨u, hu⟩ := ContractCtx.exists_plugKeep_of_hasKeep hKclKeep (ntransTree Δ₀)
  have hΓsome : ntransStruct Γ = some u := hpkEq.symm.trans hu
  cases Γ with
  | none => simp at hΓsome
  | some Γ₀ =>
    have hKclN : ∀ F ∈ Struct.leaves (K_cl.plugKeep (ntransTree Δ₀)), IsNtransLeaf F := by
      rw [hpkEq]
      intro F hF
      simp only [ntransStruct_some, Struct.leaves_some, leaves_ntransTree, List.mem_map] at hF
      rcases hF with ⟨A, _, rfl⟩
      exact isNtransLeaf_ntrans A
    obtain ⟨K₀, rfl⟩ := exists_ntransContractCtx_of_plugKeep hKclN
    have hK₀Keep : K₀.hasKeep = true := by simpa using hKclKeep
    have hK₀Plug : K₀.plugKeep Δ₀ = some Γ₀ := by
      rw [ntransTree_def, ContractCtx.plugKeep_map, ContractCtx.plugKeep_rev,
        ← ntransStruct_def, ntransStruct_inj] at hpkEq
      exact hpkEq
    have hPremEquiv : StructEquiv (K.plugBothTree (ntransTree Δ₀))
        (translatedSequent (some (K₀.plugBothTree Δ₀)) C) := by
      rw [← hSpb]
      have hd := (designate_correct (S.plugBoth (ntransTree Δ₀)) (.leaf C.trans)).symm
      have hpb := ContractStarCtx.designate_plugBoth S (ntransTree Δ₀)
      have hpbEq : (K₀.rev.map IntForm.ntrans).plugBothTree (ntransTree Δ₀) =
          ntransTree (K₀.plugBothTree Δ₀) := by
        rw [ntransTree_def Δ₀, ContractCtx.plugBothTree_map, ContractCtx.plugBothTree_rev,
          ← ntransTree_def]
      rw [hSdes, Option.map_some, hpbEq] at hpb
      rw [hpb, Struct.mergeRight_some, ← translatedSequent_some] at hd
      exact hd
    exact AcLLPlusCutFree.bangC hK₀Keep hax₀ hK₀Plug (ih (hP.of_structEquiv hPremEquiv))

private theorem split_top_quest_right {ax : SubexpAxiom} {L G : BinTree (ClassForm I At)}
    {Θ₀ : Ctx (IntForm I At)} {C : IntForm I At}
    (hax : AllQuestAx sig ax G)
    (hS₀ : .node L G = (ntransCtx Θ₀).fill (.leaf C.trans)) :
    ∃ (r₀ : BinTree (IntForm I At)) (c₀ : Ctx (IntForm I At)),
      Θ₀ = .right r₀ c₀ ∧ G = ntransTree r₀ ∧ AllBangAx sig ax r₀ ∧
        L = (ntransCtx c₀).fill (.leaf C.trans) := by
  cases Θ₀ with
  | hole => simp at hS₀
  | left c₀ r₀ =>
    simp only [ntransCtx_left, Ctx.fill_right, BinTree.node.injEq] at hS₀
    obtain ⟨_, hR⟩ := hS₀
    have hmem : C.trans ∈ G.leaves := by
      rw [hR]
      exact mem_leaves_ntransCtx_fill_leaf c₀ C.trans
    exact False.elim (not_mem_leaves_of_allQuestAx hax C hmem)
  | right r₀ c₀ =>
    simp only [ntransCtx_right, Ctx.fill_left, BinTree.node.injEq] at hS₀
    obtain ⟨hL, rfl⟩ := hS₀
    exact ⟨r₀, c₀, rfl, rfl, (AllQuestAx_ntransTree_iff sig ax r₀).mp hax, hL⟩

private theorem completeness_case_questE
    (ih : ∀ {Γ' : Struct (IntForm I At)} {C' : IntForm I At},
      CacLLDepth sig n (translatedSequent Γ' C') → AcLLPlusCutFree sig Γ' C')
    {Δ₁ Δ₂ G : BinTree (ClassForm I At)} {Θ₀ : Ctx (IntForm I At)}
    {Γ : Struct (IntForm I At)} {C : IntForm I At}
    (hS₀ : .node (.node Δ₁ Δ₂) G = (ntransCtx Θ₀).fill (.leaf C.trans))
    (hΓ : designateRev Θ₀ = Γ)
    (hax : AllQuestAx sig .E G)
    (hP : CacLLDepth sig n (.node (.node Δ₂ Δ₁) G)) :
    AcLLPlusCutFree sig Γ C := by
  obtain ⟨r₀, c₀, rfl, rfl, hax₀, hc₀⟩ := split_top_quest_right hax hS₀
  cases c₀ with
  | hole => simp at hc₀
  | right d₂ c₁ =>
    simp only [ntransCtx_right, Ctx.fill_left, BinTree.node.injEq] at hc₀
    rcases hc₀ with ⟨rfl, rfl⟩
    have hConcl : designateRev (.right r₀ (.right d₂ c₁)) =
        some ((designateRevRightCtx c₁).fill (.node r₀ d₂)) := by
      simpa [designateRev_eq_rev_designate, designate_left_eq] using
        designateRevRightCtx_fill c₁ (.node r₀ d₂)
    have hPrem : designateRev (.right r₀ (.left c₁ d₂)) =
        some ((designateRevRightCtx c₁).fill (.node d₂ r₀)) := by
      simpa [designateRev_eq_rev_designate, designate_left_eq] using
        designateRevRightCtx_fill c₁ (.node d₂ r₀)
    rw [hConcl] at hΓ
    subst hΓ
    have hP_eq : BinTree.node (.node (ntransTree d₂) ((ntransCtx c₁).fill (.leaf C.trans)))
        (ntransTree r₀) = (ntransCtx (.right r₀ (.left c₁ d₂))).fill (.leaf C.trans) := by simp
    rw [hP_eq] at hP
    have hEquiv := ntransCtx_fill_equiv_translatedSequent (.right r₀ (.left c₁ d₂)) C
    rw [hPrem] at hEquiv
    exact AcLLPlusCutFree.bangE1 hax₀ (ih (hP.of_structEquiv hEquiv))
  | left c₁ d₁ =>
    simp only [ntransCtx_left, Ctx.fill_right, BinTree.node.injEq] at hc₀
    rcases hc₀ with ⟨rfl, rfl⟩
    have hConcl : designateRev (.right r₀ (.left c₁ d₁)) =
        some ((designateRevRightCtx c₁).fill (.node d₁ r₀)) := by
      simpa [designateRev_eq_rev_designate, designate_left_eq] using
        designateRevRightCtx_fill c₁ (.node d₁ r₀)
    have hPrem : designateRev (.right r₀ (.right d₁ c₁)) =
        some ((designateRevRightCtx c₁).fill (.node r₀ d₁)) := by
      simpa [designateRev_eq_rev_designate, designate_left_eq] using
        designateRevRightCtx_fill c₁ (.node r₀ d₁)
    rw [hConcl] at hΓ
    subst hΓ
    have hP_eq : BinTree.node (.node ((ntransCtx c₁).fill (.leaf C.trans)) (ntransTree d₁))
        (ntransTree r₀) = (ntransCtx (.right r₀ (.right d₁ c₁))).fill (.leaf C.trans) := by simp
    rw [hP_eq] at hP
    have hEquiv := ntransCtx_fill_equiv_translatedSequent (.right r₀ (.right d₁ c₁)) C
    rw [hPrem] at hEquiv
    exact AcLLPlusCutFree.bangE2 hax₀ (ih (hP.of_structEquiv hEquiv))

private theorem completeness_case_questA1
    (ih : ∀ {Γ' : Struct (IntForm I At)} {C' : IntForm I At},
      CacLLDepth sig n (translatedSequent Γ' C') → AcLLPlusCutFree sig Γ' C')
    {Δ₁ Δ₂ Δ₃ G : BinTree (ClassForm I At)} {Θ₀ : Ctx (IntForm I At)}
    {Γ : Struct (IntForm I At)} {C : IntForm I At}
    (hS₀ : .node (.node Δ₁ (.node Δ₂ Δ₃)) G = (ntransCtx Θ₀).fill (.leaf C.trans))
    (hΓ : designateRev Θ₀ = Γ)
    (hax : AllQuestAx sig .A1 G)
    (hP : CacLLDepth sig n (.node (.node (.node Δ₁ Δ₂) Δ₃) G)) :
    AcLLPlusCutFree sig Γ C := by
  obtain ⟨r₀, c₀, rfl, rfl, hax₀, hc₀⟩ := split_top_quest_right hax hS₀
  cases c₀ with
  | hole => simp at hc₀
  | right d₂₃ c₁ =>
    simp only [ntransCtx_right, Ctx.fill_left, BinTree.node.injEq] at hc₀
    rcases hc₀ with ⟨rfl, hd₂₃⟩
    cases d₂₃ with
    | leaf _ => simp at hd₂₃
    | node d₃ d₂ =>
      simp only [ntransTree_node, BinTree.node.injEq] at hd₂₃
      rcases hd₂₃ with ⟨rfl, rfl⟩
      have hConcl : designateRev (.right r₀ (.right (.node d₃ d₂) c₁)) =
          some ((designateRevRightCtx c₁).fill (.node r₀ (.node d₃ d₂))) := by
        simpa [designateRev_eq_rev_designate, designate_left_eq] using
          designateRevRightCtx_fill c₁ (.node r₀ (.node d₃ d₂))
      have hPrem : designateRev (.right r₀ (.right d₃ (.right d₂ c₁))) =
          some ((designateRevRightCtx c₁).fill (.node (.node r₀ d₃) d₂)) := by
        simpa [designateRev_eq_rev_designate, designate_left_eq] using
          designateRevRightCtx_fill c₁ (.node (.node r₀ d₃) d₂)
      rw [hConcl] at hΓ
      subst hΓ
      have hP_eq : BinTree.node (.node (.node ((ntransCtx c₁).fill (.leaf C.trans))
          (ntransTree d₂)) (ntransTree d₃)) (ntransTree r₀) =
          (ntransCtx (.right r₀ (.right d₃ (.right d₂ c₁)))).fill (.leaf C.trans) := by simp
      rw [hP_eq] at hP
      have hEquiv :=
        ntransCtx_fill_equiv_translatedSequent (.right r₀ (.right d₃ (.right d₂ c₁))) C
      rw [hPrem] at hEquiv
      exact AcLLPlusCutFree.bangA1L hax₀ (ih (hP.of_structEquiv hEquiv))
  | left c₂₃ d₁ =>
    simp only [ntransCtx_left, Ctx.fill_right, BinTree.node.injEq] at hc₀
    rcases hc₀ with ⟨rfl, hc₂₃⟩
    cases c₂₃ with
    | hole => simp at hc₂₃
    | right d₃ c₂ =>
      simp only [ntransCtx_right, Ctx.fill_left, BinTree.node.injEq] at hc₂₃
      rcases hc₂₃ with ⟨rfl, rfl⟩
      have hConcl : designateRev (.right r₀ (.left (.right d₃ c₂) d₁)) =
          some ((designateRevRightCtx c₂).fill (.node (.node d₁ r₀) d₃)) := by
        simpa [designateRev_eq_rev_designate, designate_left_eq] using
          designateRevRightCtx_fill c₂ (.node (.node d₁ r₀) d₃)
      have hPrem : designateRev (.right r₀ (.right d₃ (.left c₂ d₁))) =
          some ((designateRevRightCtx c₂).fill (.node d₁ (.node r₀ d₃))) := by
        simpa [designateRev_eq_rev_designate, designate_left_eq] using
          designateRevRightCtx_fill c₂ (.node d₁ (.node r₀ d₃))
      rw [hConcl] at hΓ
      subst hΓ
      have hP_eq : BinTree.node (.node (.node (ntransTree d₁)
          ((ntransCtx c₂).fill (.leaf C.trans))) (ntransTree d₃)) (ntransTree r₀) =
          (ntransCtx (.right r₀ (.right d₃ (.left c₂ d₁)))).fill (.leaf C.trans) := by simp
      rw [hP_eq] at hP
      have hEquiv :=
        ntransCtx_fill_equiv_translatedSequent (.right r₀ (.right d₃ (.left c₂ d₁))) C
      rw [hPrem] at hEquiv
      exact AcLLPlusCutFree.bangA1M hax₀ (ih (hP.of_structEquiv hEquiv))
    | left c₃ d₂ =>
      simp only [ntransCtx_left, Ctx.fill_right, BinTree.node.injEq] at hc₂₃
      rcases hc₂₃ with ⟨rfl, rfl⟩
      have hConcl : designateRev (.right r₀ (.left (.left c₃ d₂) d₁)) =
          some ((designateRevRightCtx c₃).fill (.node d₂ (.node d₁ r₀))) := by
        simpa [designateRev_eq_rev_designate, designate_left_eq] using
          designateRevRightCtx_fill c₃ (.node d₂ (.node d₁ r₀))
      have hPrem : designateRev (.right r₀ (.left c₃ (.node d₂ d₁))) =
          some ((designateRevRightCtx c₃).fill (.node (.node d₂ d₁) r₀)) := by
        simpa [designateRev_eq_rev_designate, designate_left_eq] using
          designateRevRightCtx_fill c₃ (.node (.node d₂ d₁) r₀)
      rw [hConcl] at hΓ
      subst hΓ
      have hP_eq : BinTree.node (.node (.node (ntransTree d₁) (ntransTree d₂))
          ((ntransCtx c₃).fill (.leaf C.trans))) (ntransTree r₀) =
          (ntransCtx (.right r₀ (.left c₃ (.node d₂ d₁)))).fill (.leaf C.trans) := by simp
      rw [hP_eq] at hP
      have hEquiv :=
        ntransCtx_fill_equiv_translatedSequent (.right r₀ (.left c₃ (.node d₂ d₁))) C
      rw [hPrem] at hEquiv
      exact AcLLPlusCutFree.bangA1R hax₀ (ih (hP.of_structEquiv hEquiv))

private theorem completeness_case_questA2
    (ih : ∀ {Γ' : Struct (IntForm I At)} {C' : IntForm I At},
      CacLLDepth sig n (translatedSequent Γ' C') → AcLLPlusCutFree sig Γ' C')
    {Δ₁ Δ₂ Δ₃ G : BinTree (ClassForm I At)} {Θ₀ : Ctx (IntForm I At)}
    {Γ : Struct (IntForm I At)} {C : IntForm I At}
    (hS₀ : .node (.node (.node Δ₁ Δ₂) Δ₃) G = (ntransCtx Θ₀).fill (.leaf C.trans))
    (hΓ : designateRev Θ₀ = Γ)
    (hax : AllQuestAx sig .A2 G)
    (hP : CacLLDepth sig n (.node (.node Δ₁ (.node Δ₂ Δ₃)) G)) :
    AcLLPlusCutFree sig Γ C := by
  obtain ⟨r₀, c₀, rfl, rfl, hax₀, hc₀⟩ := split_top_quest_right hax hS₀
  cases c₀ with
  | hole => simp at hc₀
  | right d₃ c₁₂ =>
    simp only [ntransCtx_right, Ctx.fill_left, BinTree.node.injEq] at hc₀
    rcases hc₀ with ⟨hc₁₂, rfl⟩
    cases c₁₂ with
    | hole => simp at hc₁₂
    | right d₂ c₁ =>
      simp only [ntransCtx_right, Ctx.fill_left, BinTree.node.injEq] at hc₁₂
      rcases hc₁₂ with ⟨rfl, rfl⟩
      have hConcl : designateRev (.right r₀ (.right d₃ (.right d₂ c₁))) =
          some ((designateRevRightCtx c₁).fill (.node (.node r₀ d₃) d₂)) := by
        simpa [designateRev_eq_rev_designate, designate_left_eq] using
          designateRevRightCtx_fill c₁ (.node (.node r₀ d₃) d₂)
      have hPrem : designateRev (.right r₀ (.right (.node d₃ d₂) c₁)) =
          some ((designateRevRightCtx c₁).fill (.node r₀ (.node d₃ d₂))) := by
        simpa [designateRev_eq_rev_designate, designate_left_eq] using
          designateRevRightCtx_fill c₁ (.node r₀ (.node d₃ d₂))
      rw [hConcl] at hΓ
      subst hΓ
      have hP_eq : BinTree.node (.node ((ntransCtx c₁).fill (.leaf C.trans))
          (.node (ntransTree d₂) (ntransTree d₃))) (ntransTree r₀) =
          (ntransCtx (.right r₀ (.right (.node d₃ d₂) c₁))).fill (.leaf C.trans) := by simp
      rw [hP_eq] at hP
      have hEquiv :=
        ntransCtx_fill_equiv_translatedSequent (.right r₀ (.right (.node d₃ d₂) c₁)) C
      rw [hPrem] at hEquiv
      exact AcLLPlusCutFree.bangA2L hax₀ (ih (hP.of_structEquiv hEquiv))
    | left c₂ d₁ =>
      simp only [ntransCtx_left, Ctx.fill_right, BinTree.node.injEq] at hc₁₂
      rcases hc₁₂ with ⟨rfl, rfl⟩
      have hConcl : designateRev (.right r₀ (.right d₃ (.left c₂ d₁))) =
          some ((designateRevRightCtx c₂).fill (.node d₁ (.node r₀ d₃))) := by
        simpa [designateRev_eq_rev_designate, designate_left_eq] using
          designateRevRightCtx_fill c₂ (.node d₁ (.node r₀ d₃))
      have hPrem : designateRev (.right r₀ (.left (.right d₃ c₂) d₁)) =
          some ((designateRevRightCtx c₂).fill (.node (.node d₁ r₀) d₃)) := by
        simpa [designateRev_eq_rev_designate, designate_left_eq] using
          designateRevRightCtx_fill c₂ (.node (.node d₁ r₀) d₃)
      rw [hConcl] at hΓ
      subst hΓ
      have hP_eq : BinTree.node (.node (ntransTree d₁)
          (.node ((ntransCtx c₂).fill (.leaf C.trans)) (ntransTree d₃))) (ntransTree r₀) =
          (ntransCtx (.right r₀ (.left (.right d₃ c₂) d₁))).fill (.leaf C.trans) := by simp
      rw [hP_eq] at hP
      have hEquiv :=
        ntransCtx_fill_equiv_translatedSequent (.right r₀ (.left (.right d₃ c₂) d₁)) C
      rw [hPrem] at hEquiv
      exact AcLLPlusCutFree.bangA2M hax₀ (ih (hP.of_structEquiv hEquiv))
  | left c₃ d₁₂ =>
    simp only [ntransCtx_left, Ctx.fill_right, BinTree.node.injEq] at hc₀
    rcases hc₀ with ⟨hd₁₂, rfl⟩
    cases d₁₂ with
    | leaf _ => simp at hd₁₂
    | node d₂ d₁ =>
      simp only [ntransTree_node, BinTree.node.injEq] at hd₁₂
      rcases hd₁₂ with ⟨rfl, rfl⟩
      have hConcl : designateRev (.right r₀ (.left c₃ (.node d₂ d₁))) =
          some ((designateRevRightCtx c₃).fill (.node (.node d₂ d₁) r₀)) := by
        simpa [designateRev_eq_rev_designate, designate_left_eq] using
          designateRevRightCtx_fill c₃ (.node (.node d₂ d₁) r₀)
      have hPrem : designateRev (.right r₀ (.left (.left c₃ d₂) d₁)) =
          some ((designateRevRightCtx c₃).fill (.node d₂ (.node d₁ r₀))) := by
        simpa [designateRev_eq_rev_designate, designate_left_eq] using
          designateRevRightCtx_fill c₃ (.node d₂ (.node d₁ r₀))
      rw [hConcl] at hΓ
      subst hΓ
      have hP_eq : BinTree.node (.node (ntransTree d₁)
          (.node (ntransTree d₂) ((ntransCtx c₃).fill (.leaf C.trans)))) (ntransTree r₀) =
          (ntransCtx (.right r₀ (.left (.left c₃ d₂) d₁))).fill (.leaf C.trans) := by simp
      rw [hP_eq] at hP
      have hEquiv :=
        ntransCtx_fill_equiv_translatedSequent (.right r₀ (.left (.left c₃ d₂) d₁)) C
      rw [hPrem] at hEquiv
      exact AcLLPlusCutFree.bangA2R hax₀ (ih (hP.of_structEquiv hEquiv))

end RuleCaseHelpers

/-! ### Cut-Free Completeness and Embedding Faithfulness Theorems -/

section MainCompleteness

variable {I At : Type*} [Preorder I] {sig : SDML I}

private theorem acllPlus_completeness_depth (d : ℕ) :
    ∀ {Γ : Struct (IntForm I At)} {C : IntForm I At},
      CacLLDepth sig d (translatedSequent Γ C) → AcLLPlusCutFree sig Γ C := by
  induction d with
  | zero =>
    intro Γ C hd
    exact False.elim (CacLLDepth.zero _ hd)
  | succ n ih =>
    intro Γ C hd
    obtain ⟨S₀, hEq, hRule⟩ := (CacLLDepth.succ_iff n _).mp hd
    obtain ⟨Θ₀, hS₀, hΓ, hdes⟩ := exists_ntransCtx_of_structEquiv_translatedSequent hEq
    cases hRule with
    | init A => exact completeness_case_init hS₀ hΓ
    | one => exact completeness_case_one hS₀ hΓ
    | top Θ => exact completeness_case_top hS₀
    | bot hΘ hP => exact completeness_case_bot (@ih) hS₀ hΓ hΘ hP
    | parr Θ F G hP => exact completeness_case_parr (@ih) hS₀ hΓ hdes hP
    | tensor Δ₁ Δ₂ F G h₁ h₂ => exact completeness_case_tensor (@ih) hS₀ hΓ h₁ h₂
    | oplus1 Θ F₁ F₂ hP => exact completeness_case_oplus1 (@ih) hS₀ hΓ hP
    | oplus2 Θ F₁ F₂ hP => exact completeness_case_oplus2 (@ih) hS₀ hΓ hP
    | amp Θ F₁ F₂ hP₁ hP₂ => exact completeness_case_amp (@ih) hS₀ hΓ hP₁ hP₂
    | prom hup hP => exact completeness_case_prom (@ih) hS₀ hdes hup hP
    | der Θ i F hP => exact completeness_case_der (@ih) hS₀ hΓ hP
    | questA1 hax hP => exact completeness_case_questA1 (@ih) hS₀ hΓ hax hP
    | questA2 hax hP => exact completeness_case_questA2 (@ih) hS₀ hΓ hax hP
    | questE hax hP => exact completeness_case_questE (@ih) hS₀ hΓ hax hP
    | questW hax hΘ hP => exact completeness_case_questW (@ih) hS₀ hΓ hax hΘ hP
    | questC hkeep hax hplug hP => exact completeness_case_questC (@ih) hS₀ hdes hkeep hax hplug hP

/-- Cut-free completeness of the classical embedding for $\mathsf{acLL}^+_\Sigma$ over an
arbitrary `SDML` signature `sig` (including subexponentials licensing `.A1` and `.A2`): if the
translated sequent $\Rightarrow (\widehat{\Gamma}^\perp, \widehat{C})$ is cut-free provable in
$\mathsf{CacLL}_\Sigma$, then $\Gamma \Rightarrow C$ is cut-free provable in
$\mathsf{acLL}^+_\Sigma$. -/
theorem acllPlus_completeness_cutFree {Γ : Struct (IntForm I At)} {C : IntForm I At}
    (h : CacLLCutFree sig (translatedSequent Γ C)) :
    AcLLPlusCutFree sig Γ C := by
  obtain ⟨d, hd⟩ := cacllCutFree_iff_exists_depth.mp h
  exact acllPlus_completeness_depth d hd

/-- Cut-free embedding faithfulness equivalence for $\mathsf{acLL}^+_\Sigma$ over an arbitrary
`SDML` signature `sig`: an intuitionistic sequent $\Gamma \Rightarrow C$ is cut-free provable in
$\mathsf{acLL}^+_\Sigma$ if and only if $\Rightarrow (\widehat{\Gamma}^\perp, \widehat{C})$ is
cut-free provable in $\mathsf{CacLL}_\Sigma$. -/
theorem acllPlusCutFree_embedding_iff {Γ : Struct (IntForm I At)} {C : IntForm I At} :
    AcLLPlusCutFree sig Γ C ↔ CacLLCutFree sig (translatedSequent Γ C) :=
  ⟨acllPlusCutFree_soundness, acllPlus_completeness_cutFree⟩

/-- Cut-free completeness of the classical embedding for $\mathsf{acLL}_\Sigma$ when no
subexponential label licenses `.A1` or `.A2`: if $\Rightarrow (\widehat{\Gamma}^\perp, \widehat{A})$
is cut-free provable in $\mathsf{CacLL}_\Sigma$, then $\Gamma \Rightarrow A$ is cut-free provable
in $\mathsf{acLL}_\Sigma$. -/
theorem acll_completeness_cutFree_of_no_assoc
    (hno : ∀ i, SubexpAxiom.A1 ∉ sig.f i ∧ SubexpAxiom.A2 ∉ sig.f i)
    {Γ : Struct (IntForm I At)} {A : IntForm I At}
    (h : CacLLCutFree sig (translatedSequent Γ A)) :
    AcLLCutFree sig Γ A :=
  (acllPlusCutFree_iff_acllCutFree_of_no_assoc hno).mp (acllPlus_completeness_cutFree h)

/-- Cut-free embedding faithfulness equivalence for $\mathsf{acLL}_\Sigma$ when no subexponential
label licenses `.A1` or `.A2`. -/
theorem acllCutFree_embedding_iff_of_no_assoc
    (hno : ∀ i, SubexpAxiom.A1 ∉ sig.f i ∧ SubexpAxiom.A2 ∉ sig.f i)
    {Γ : Struct (IntForm I At)} {A : IntForm I At} :
    AcLLCutFree sig Γ A ↔ CacLLCutFree sig (translatedSequent Γ A) :=
  ⟨acllCutFree_soundness, acll_completeness_cutFree_of_no_assoc hno⟩

/-- Cut-free completeness of the classical embedding for $\mathsf{acLL}_\Sigma$ when every
subexponential label `i` satisfies `sig.f i ⊆ {.C, .W, .E}`: if
$\Rightarrow (\widehat{\Gamma}^\perp, \widehat{A})$ is cut-free provable in
$\mathsf{CacLL}_\Sigma$, then $\Gamma \Rightarrow A$ is cut-free provable in
$\mathsf{acLL}_\Sigma$. -/
theorem acll_completeness_cutFree (hsub : ∀ i, sig.f i ⊆ {.C, .W, .E})
    {Γ : Struct (IntForm I At)} {A : IntForm I At}
    (h : CacLLCutFree sig (translatedSequent Γ A)) :
    AcLLCutFree sig Γ A :=
  (acllPlusCutFree_iff_acllCutFree_of_subset_cwe hsub).mp (acllPlus_completeness_cutFree h)

/-- Cut-free embedding faithfulness equivalence for $\mathsf{acLL}_\Sigma$ when every
subexponential label `i` satisfies `sig.f i ⊆ {.C, .W, .E}`: an intuitionistic sequent
$\Gamma \Rightarrow A$ is cut-free provable in $\mathsf{acLL}_\Sigma$ if and only if
$\Rightarrow (\widehat{\Gamma}^\perp, \widehat{A})$ is cut-free provable in
$\mathsf{CacLL}_\Sigma$. -/
theorem acllCutFree_embedding_iff (hsub : ∀ i, sig.f i ⊆ {.C, .W, .E})
    {Γ : Struct (IntForm I At)} {A : IntForm I At} :
    AcLLCutFree sig Γ A ↔ CacLLCutFree sig (translatedSequent Γ A) :=
  ⟨acllCutFree_soundness, acll_completeness_cutFree hsub⟩

/-! ### Full-$\mathsf{CacLL}_\Sigma$ Completeness, Conservativity, and Induced Cut Elimination -/

/-- Full completeness of the classical embedding for $\mathsf{acLL}^+_\Sigma$ over an arbitrary
`SDML` signature `sig` (including `.A1` and `.A2`): if
$\Rightarrow (\widehat{\Gamma}^\perp, \widehat{C})$ is provable in full $\mathsf{CacLL}_\Sigma$
(with `cut`), then $\Gamma \Rightarrow C$ is cut-free provable in $\mathsf{acLL}^+_\Sigma$. -/
theorem acllPlus_completeness {Γ : Struct (IntForm I At)} {C : IntForm I At}
    (h : CacLL sig (translatedSequent Γ C)) :
    AcLLPlusCutFree sig Γ C :=
  acllPlus_completeness_cutFree h.toCutFree

/-- Full-system corollary of `acllPlus_completeness` landing in $\mathsf{acLL}^+_\Sigma$ with
`cut`. -/
theorem acllPlus_of_cacll {Γ : Struct (IntForm I At)} {C : IntForm I At}
    (h : CacLL sig (translatedSequent Γ C)) :
    AcLLPlus sig Γ C :=
  (acllPlus_completeness h).toAcLLPlus

/-- Faithfulness of the classical embedding for full $\mathsf{acLL}^+_\Sigma$ (with `cut`) into
full $\mathsf{CacLL}_\Sigma$ over every `SDML` signature `sig`. -/
theorem acllPlus_embedding_iff {Γ : Struct (IntForm I At)} {C : IntForm I At} :
    AcLLPlus sig Γ C ↔ CacLL sig (translatedSequent Γ C) :=
  ⟨acllPlus_soundness, acllPlus_of_cacll⟩

/-- Cut elimination for $\mathsf{acLL}^+_\Sigma$ over an arbitrary `SDML` signature `sig`, induced
by soundness into $\mathsf{CacLL}_\Sigma$, classical cut elimination, and cut-free completeness. -/
theorem acllPlus_cut_elimination {Γ : Struct (IntForm I At)} {C : IntForm I At} :
    AcLLPlus sig Γ C ↔ AcLLPlusCutFree sig Γ C :=
  ⟨fun h => acllPlus_completeness (acllPlus_soundness h), AcLLPlusCutFree.toAcLLPlus⟩

/-- Full completeness of the classical embedding for $\mathsf{acLL}_\Sigma$ when no subexponential
label licenses `.A1` or `.A2`: provability of $\Rightarrow (\widehat{\Gamma}^\perp, \widehat{A})$
in $\mathsf{CacLL}_\Sigma$ yields cut-free provability of $\Gamma \Rightarrow A$ in
$\mathsf{acLL}_\Sigma$. -/
theorem acll_completeness_of_no_assoc
    (hno : ∀ i, SubexpAxiom.A1 ∉ sig.f i ∧ SubexpAxiom.A2 ∉ sig.f i)
    {Γ : Struct (IntForm I At)} {A : IntForm I At}
    (h : CacLL sig (translatedSequent Γ A)) :
    AcLLCutFree sig Γ A :=
  acll_completeness_cutFree_of_no_assoc hno h.toCutFree

/-- Faithfulness of the classical embedding for full $\mathsf{acLL}_\Sigma$ into full
$\mathsf{CacLL}_\Sigma$ when no subexponential label licenses `.A1` or `.A2`. -/
theorem acll_embedding_iff_of_no_assoc
    (hno : ∀ i, SubexpAxiom.A1 ∉ sig.f i ∧ SubexpAxiom.A2 ∉ sig.f i)
    {Γ : Struct (IntForm I At)} {A : IntForm I At} :
    AcLL sig Γ A ↔ CacLL sig (translatedSequent Γ A) :=
  ⟨acll_soundness, fun h => (acll_completeness_of_no_assoc hno h).toAcLL⟩

/-- Cut elimination for $\mathsf{acLL}_\Sigma$ when no subexponential label licenses `.A1` or
`.A2`. -/
theorem acll_cut_elimination_of_no_assoc
    (hno : ∀ i, SubexpAxiom.A1 ∉ sig.f i ∧ SubexpAxiom.A2 ∉ sig.f i)
    {Γ : Struct (IntForm I At)} {A : IntForm I At} :
    AcLL sig Γ A ↔ AcLLCutFree sig Γ A :=
  ⟨fun h => acll_completeness_of_no_assoc hno (acll_soundness h), AcLLCutFree.toAcLL⟩

/-- Full completeness of the classical embedding for $\mathsf{acLL}_\Sigma$ when every
subexponential label `i` satisfies `sig.f i ⊆ {.C, .W, .E}`: provability of
$\Rightarrow (\widehat{\Gamma}^\perp, \widehat{A})$ in $\mathsf{CacLL}_\Sigma$ yields cut-free
provability of $\Gamma \Rightarrow A$ in $\mathsf{acLL}_\Sigma$. -/
theorem acll_completeness (hsub : ∀ i, sig.f i ⊆ {.C, .W, .E})
    {Γ : Struct (IntForm I At)} {A : IntForm I At}
    (h : CacLL sig (translatedSequent Γ A)) :
    AcLLCutFree sig Γ A :=
  acll_completeness_cutFree hsub h.toCutFree

/-- Full-system corollary of `acll_completeness` landing in $\mathsf{acLL}_\Sigma$ with `cut` when
`sig.f i ⊆ {.C, .W, .E}` for every label `i`. -/
theorem acll_of_cacll (hsub : ∀ i, sig.f i ⊆ {.C, .W, .E})
    {Γ : Struct (IntForm I At)} {A : IntForm I At}
    (h : CacLL sig (translatedSequent Γ A)) :
    AcLL sig Γ A :=
  (acll_completeness hsub h).toAcLL

/-- Faithfulness of the classical embedding for full $\mathsf{acLL}_\Sigma$ into full
$\mathsf{CacLL}_\Sigma$ when `sig.f i ⊆ {.C, .W, .E}` for every label `i`: an intuitionistic
sequent $\Gamma \Rightarrow A$ is provable in $\mathsf{acLL}_\Sigma$ if and only if
$\Rightarrow (\widehat{\Gamma}^\perp, \widehat{A})$ is provable in $\mathsf{CacLL}_\Sigma$. -/
theorem acll_embedding_iff (hsub : ∀ i, sig.f i ⊆ {.C, .W, .E})
    {Γ : Struct (IntForm I At)} {A : IntForm I At} :
    AcLL sig Γ A ↔ CacLL sig (translatedSequent Γ A) :=
  ⟨acll_soundness, acll_of_cacll hsub⟩

/-- Cut elimination for $\mathsf{acLL}_\Sigma$ when `sig.f i ⊆ {.C, .W, .E}` for every label
`i`. -/
theorem acll_cut_elimination_of_subset_cwe (hsub : ∀ i, sig.f i ⊆ {.C, .W, .E})
    {Γ : Struct (IntForm I At)} {A : IntForm I At} :
    AcLL sig Γ A ↔ AcLLCutFree sig Γ A :=
  ⟨fun h => acll_completeness hsub (acll_soundness h), AcLLCutFree.toAcLL⟩

end MainCompleteness

/-! ### Full-$\mathsf{CacLL}_\Sigma$ Counter and Polarization Corollaries -/

section FullCounterCorollaries

variable {I At : Type*} [Preorder I]

/-- Unconditional counter upper bound for full $\mathsf{CacLL}_\Sigma$ (including `cut`): for every
provable sequent `Γ` whose leaves are all translated intuitionistic formulas,
$\natural(\Gamma) \le |\Gamma| - 1$. -/
theorem ctrTree_le_leafCount_sub_one_of_cacll {sig : SDML I} {Γ : BinTree (ClassForm I At)}
    (h : CacLL sig Γ) (hAll : AllIntTranslated Γ) :
    ctrTree Γ ≤ (Γ.leafCount : ℤ) - 1 :=
  ctrTree_le_leafCount_sub_one h.toCutFree hAll

/-- Exact counter equality on $\top/\mathbf{0}$-free sequents provable in full
$\mathsf{CacLL}_\Sigma$ (including `cut`): $\natural(\Gamma) = |\Gamma| - 1$. -/
theorem ctrTree_eq_leafCount_sub_one_of_cacll_of_topZeroFree {sig : SDML I}
    {Γ : BinTree (ClassForm I At)} (h : CacLL sig Γ) (hAll : AllIntTranslated Γ)
    (hTF : ∀ F ∈ Γ.leaves, F.TopZeroFree) :
    ctrTree Γ = (Γ.leafCount : ℤ) - 1 :=
  ctrTree_eq_leafCount_sub_one_of_topZeroFree h.toCutFree hAll hTF

/-- Every sequent `Γ` provable in full $\mathsf{CacLL}_\Sigma$ (including `cut`) whose leaves are
all translated intuitionistic formulas contains at least one positively translated leaf
$\widehat{C}$. -/
theorem exists_trans_leaf_of_cacll {sig : SDML I} {Γ : BinTree (ClassForm I At)}
    (h : CacLL sig Γ) (hAll : AllIntTranslated Γ) :
    ∃ F ∈ Γ.leaves, IsTransLeaf F :=
  exists_trans_leaf_of_cacllCutFree h.toCutFree hAll

/-- No sequent whose leaves are all negatively translated ($\widehat{C}^\perp$) is provable in full
$\mathsf{CacLL}_\Sigma$ (including `cut`). -/
theorem not_cacll_all_ntrans (sig : SDML I) {Γ : BinTree (ClassForm I At)}
    (hN : ∀ F ∈ Γ.leaves, IsNtransLeaf F) :
    ¬ CacLL sig Γ :=
  fun h => not_cacllCutFree_all_ntrans sig hN h.toCutFree

/-- No negatively translated structure $\Rightarrow \widehat{\Delta}^\perp$ is provable in full
$\mathsf{CacLL}_\Sigma$ (including `cut`). -/
theorem not_cacll_ntransTree (sig : SDML I) (Δ : BinTree (IntForm I At)) :
    ¬ CacLL sig (ntransTree Δ) :=
  fun h => not_cacllCutFree_ntransTree sig Δ h.toCutFree

/-- No sequent of the form $\Rightarrow (\widehat{\Delta}^\perp, \widehat{B}^\perp)$ is provable in
full $\mathsf{CacLL}_\Sigma$ (including `cut`). -/
theorem not_cacll_mergeRight_ntrans (sig : SDML I)
    (Δ : Struct (IntForm I At)) (B : IntForm I At) :
    ¬ CacLL sig (Struct.mergeRight (ntransStruct Δ) (.leaf B.ntrans)) :=
  fun h => not_cacllCutFree_mergeRight_ntrans sig Δ B h.toCutFree

/-- Left-merged variant: no sequent of the form
$\Rightarrow (\widehat{B}^\perp, \widehat{\Delta}^\perp)$ is provable in full
$\mathsf{CacLL}_\Sigma$ (including `cut`). -/
theorem not_cacll_mergeLeft_ntrans (sig : SDML I)
    (B : IntForm I At) (Δ : Struct (IntForm I At)) :
    ¬ CacLL sig (Struct.mergeLeft (.leaf B.ntrans) (ntransStruct Δ)) :=
  fun h => not_cacllCutFree_mergeLeft_ntrans sig B Δ h.toCutFree

/-- Intuitionistic polarization on $\top/\mathbf{0}$-free sequents provable in full
$\mathsf{CacLL}_\Sigma$ (including `cut`): every provable sequent `Γ` whose leaves are translated
intuitionistic formulas containing neither $\top$ nor $\mathbf{0}$ is intuitionistically
polarizable. -/
theorem isIntPolarizable_of_cacll_of_topZeroFree {sig : SDML I} {Γ : BinTree (ClassForm I At)}
    (h : CacLL sig Γ) (hAll : AllIntTranslated Γ) (hTF : ∀ F ∈ Γ.leaves, F.TopZeroFree) :
    IsIntPolarizable Γ :=
  isIntPolarizable_of_cacllCutFree_of_topZeroFree h.toCutFree hAll hTF

end FullCounterCorollaries

end Papers.arxiv_2307_03059
