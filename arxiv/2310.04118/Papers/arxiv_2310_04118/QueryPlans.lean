module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Muñoz, Cristian Riveros, Stijn
   Vansummeren, "Enumeration and updates for conjunctive linear algebra queries through
   expressibility", arXiv:2310.04118, https://arxiv.org/abs/2310.04118, DOI:
   https://doi.org/10.46298/lmcs-22(1:1)2025. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04118.FirstOrder
public import Papers.arxiv_2310_04118.PrenexEq

/-!
# Generalized Join Trees and Query Plans

This file formalizes Section 4.1, Appendix A.1, and Appendix A.4.1 of arXiv:2310.04118:
- Binary generalized join trees (`GJTTree`) and sibling-closed connex subsets (`ConnexTree`,
  Definition `def:qp`).
- Formula associated to a query plan (`ConnexTree.formula`, `def:query-of-generalized-join-tree`),
  plan equivalence, and syntactic vs. semantic query plans (`def:query-plan-of-a-cq`).
- `allNodesCardLeTwo_of_binary` / `card_rootVars_le_two`
  (`lemma:binary-query-plan-two-variables-per-node`).
- `lemma_refined_query_plan` (`lemma:refined-query-plan`).
- `lemma_full_guarded_query_plan` (`lemma:full-guarded-query-plan`).
- `lemma_child_formula_projection` (`lemma:child-formula-projection`).
- `lemma_children_formulas_conjunction` (`lemma:children-formulas-conjunction`).
- `lemma_formula_of_query_plan_is_conjunction_of_frontier_induced_trees_formulas`
  (`lemma:formula-of-query-plan-is-conjunction-of-frontier-induced-trees-formulas`).
- `syntacticQP_eval_eq`: every syntactic query plan for a CQ `Q` defines a formula semantically
  equivalent to `Q.bodyFormula` over every commutative semiring `K`.
-/

namespace Papers.arxiv_2310_04118

public section

section Defs

variable {R C : Type*} {arity : R → ℕ}

/-- A binary node-labeled rooted tree underlying a Generalized Join Tree (`def:qp`).
Leaves are labeled by `CQAtom`s and interior nodes are labeled by finite sets of variables. -/
public inductive GJTTree {R : Type*} (arity : R → ℕ) (C : Type*) where
  | leaf (a : CQAtom arity C) : GJTTree arity C
  | unary (vs : Finset Var) (c : GJTTree arity C) : GJTTree arity C
  | binary (vs : Finset Var) (c₁ c₂ : GJTTree arity C) : GJTTree arity C

namespace GJTTree

/-- Variables labeling the root node of `t`. -/
@[expose] public def rootVars : GJTTree arity C → Finset Var
  | .leaf a => a.vars
  | .unary vs _ => vs
  | .binary vs _ _ => vs

/-- All variables occurring anywhere in `t` (union of all node labels). -/
@[expose] public def allVars : GJTTree arity C → Finset Var
  | .leaf a => a.vars
  | .unary vs c => vs ∪ c.allVars
  | .binary vs c₁ c₂ => vs ∪ c₁.allVars ∪ c₂.allVars

/-- Multiset (list) of atoms labeling the leaves of `t` in left-to-right order. -/
@[expose] public def atoms : GJTTree arity C → List (CQAtom arity C)
  | .leaf a => [a]
  | .unary _ c => c.atoms
  | .binary _ c₁ c₂ => c₁.atoms ++ c₂.atoms

/-- Every `GJTTree` has at least one leaf atom. -/
public theorem atoms_nonempty (t : GJTTree arity C) : t.atoms ≠ [] := by
  induction t with
  | leaf a => simp [atoms]
  | unary _ _ ih => exact ih
  | binary _ _ _ ih₁ _ =>
    simp only [atoms, ne_eq, List.append_eq_nil_iff, not_and]
    intro h; exact absurd h ih₁

/-- Root variables are contained in `allVars`. -/
public theorem rootVars_subset_allVars (t : GJTTree arity C) : t.rootVars ⊆ t.allVars := by
  cases t with
  | leaf _ => exact Finset.Subset.rfl
  | unary _ _ => exact Finset.subset_union_left
  | binary _ _ _ => exact Finset.subset_union_left.trans Finset.subset_union_left

/-- Guard property of a GJT: every interior node has at least one child `c` with
`var(n) ⊆ var(c)`. -/
@[expose] public def IsGuardValid : GJTTree arity C → Prop
  | .leaf _ => True
  | .unary vs c => vs ⊆ c.rootVars ∧ c.IsGuardValid
  | .binary vs c₁ c₂ => (vs ⊆ c₁.rootVars ∨ vs ⊆ c₂.rootVars) ∧ c₁.IsGuardValid ∧ c₂.IsGuardValid

/-- Guarded GJT property (`def:qp`): every child `c` of every interior node `n` satisfies
`var(n) ⊆ var(c)`. -/
@[expose] public def IsGuarded : GJTTree arity C → Prop
  | .leaf _ => True
  | .unary vs c => vs ⊆ c.rootVars ∧ c.IsGuarded
  | .binary vs c₁ c₂ => vs ⊆ c₁.rootVars ∧ vs ⊆ c₂.rootVars ∧ c₁.IsGuarded ∧ c₂.IsGuarded

/-- Every guarded GJT is guard-valid. -/
public theorem IsGuarded.isGuardValid {t : GJTTree arity C} (h : t.IsGuarded) : t.IsGuardValid := by
  induction t with
  | leaf _ => trivial
  | unary _ _ ih => exact ⟨h.1, ih h.2⟩
  | binary _ _ _ ih₁ ih₂ => exact ⟨Or.inl h.1, ih₁ h.2.2.1, ih₂ h.2.2.2⟩

/-- Running intersection / connectedness property (`def:qp`): for every variable `x`, the nodes of
`t` whose label contains `x` form a connected subtree. Equivalently, at every interior node `n`,
any variable in `n` and a child subtree is in that child's root, and any variable shared by two
sibling subtrees is in `n`. -/
@[expose] public def IsConnected : GJTTree arity C → Prop
  | .leaf _ => True
  | .unary vs c => (vs ∩ c.allVars ⊆ c.rootVars) ∧ c.IsConnected
  | .binary vs c₁ c₂ =>
    (vs ∩ c₁.allVars ⊆ c₁.rootVars) ∧
    (vs ∩ c₂.allVars ⊆ c₂.rootVars) ∧
    (c₁.allVars ∩ c₂.allVars ⊆ vs) ∧
    c₁.IsConnected ∧ c₂.IsConnected

/-- A valid binary GJT (`def:qp`). -/
@[expose] public def IsValid (t : GJTTree arity C) : Prop :=
  t.IsGuardValid ∧ t.IsConnected

/-- A valid guarded binary GJT (`def:qp`). -/
@[expose] public def IsValidGuarded (t : GJTTree arity C) : Prop :=
  t.IsGuarded ∧ t.IsConnected

public theorem IsValidGuarded.isValid {t : GJTTree arity C} (h : t.IsValidGuarded) : t.IsValid :=
  ⟨h.1.isGuardValid, h.2⟩

/-- All leaf atoms of `t` are over vocabulary `Voc`. -/
@[expose] public def OverVoc [DecidableEq R] [DecidableEq C] (Voc : Vocab arity C)
    (t : GJTTree arity C) : Prop :=
  ∀ a ∈ t.atoms, a.OverVoc Voc

/-- All leaf atoms of `t` have arity at most 2. -/
@[expose] public def IsBinary (t : GJTTree arity C) : Prop :=
  ∀ a ∈ t.atoms, a.IsBinary

/-- A guard-valid GJT has `allVars = atomsVars t.atoms` (every interior node variable is witnessed
by a leaf atom via a downward guard chain). -/
public theorem allVars_eq_atomsVars {t : GJTTree arity C} (hg : t.IsGuardValid) :
    t.allVars = atomsVars t.atoms := by
  induction t with
  | leaf a => simp [allVars, atoms, atomsVars_eq]
  | unary vs c ih =>
    simp only [allVars, atoms, ih hg.2]
    exact Finset.union_eq_right.mpr
      (hg.1.trans (c.rootVars_subset_allVars.trans (by rw [ih hg.2])))
  | binary vs c₁ c₂ ih₁ ih₂ =>
    simp only [allVars, atoms, atomsVars_append, ih₁ hg.2.1, ih₂ hg.2.2]
    have hsub : vs ⊆ atomsVars c₁.atoms ∪ atomsVars c₂.atoms := by
      rcases hg.1 with h1 | h2
      · exact (h1.trans (c₁.rootVars_subset_allVars.trans (by rw [ih₁ hg.2.1]))).trans
          Finset.subset_union_left
      · exact (h2.trans (c₂.rootVars_subset_allVars.trans (by rw [ih₂ hg.2.2]))).trans
          Finset.subset_union_right
    rw [Finset.union_assoc, Finset.union_eq_right.mpr hsub]

/-- Every node in a guard-valid GJT has a leaf atom containing all its root variables. -/
public theorem exists_leaf_subset {t : GJTTree arity C} (hg : t.IsGuardValid) :
    ∃ a ∈ t.atoms, t.rootVars ⊆ a.vars := by
  induction t with
  | leaf a => exact ⟨a, by simp [atoms], Finset.Subset.rfl⟩
  | unary vs c ih =>
    rcases ih hg.2 with ⟨a, ha, hsub⟩
    exact ⟨a, ha, hg.1.trans hsub⟩
  | binary vs c₁ c₂ ih₁ ih₂ =>
    rcases hg.1 with h1 | h2
    · rcases ih₁ hg.2.1 with ⟨a, ha, hsub⟩
      exact ⟨a, List.mem_append_left _ ha, h1.trans hsub⟩
    · rcases ih₂ hg.2.2 with ⟨a, ha, hsub⟩
      exact ⟨a, List.mem_append_right _ ha, h2.trans hsub⟩

/-- **Property (`lemma:binary-query-plan-two-variables-per-node` — node bound)**: Every node in a
binary guard-valid GJT contains at most two variables. -/
public theorem card_rootVars_le_two {t : GJTTree arity C} (hg : t.IsGuardValid)
    (hbin : t.IsBinary) : t.rootVars.card ≤ 2 := by
  rcases exists_leaf_subset hg with ⟨a, ha, hsub⟩
  have ha_card : a.vars.card ≤ 2 := by
    have hb := hbin a ha
    cases a with
    | le x _ => simp [CQAtom.vars_eq]
    | rel r args =>
      calc (Finset.univ.image args).card ≤ (Finset.univ : Finset (Fin (arity r))).card :=
            Finset.card_image_le
        _ = arity r := by simp
        _ ≤ 2 := hb
  exact (Finset.card_le_card hsub).trans ha_card

/-- Every node in `t` has at most 2 variables (recursive statement for all nodes of `t`). -/
@[expose] public def AllNodesCardLeTwo : GJTTree arity C → Prop
  | .leaf a => a.vars.card ≤ 2
  | .unary vs c => vs.card ≤ 2 ∧ c.AllNodesCardLeTwo
  | .binary vs c₁ c₂ => vs.card ≤ 2 ∧ c₁.AllNodesCardLeTwo ∧ c₂.AllNodesCardLeTwo

/-- **Lemma (`lemma:binary-query-plan-two-variables-per-node`)**: In a binary guard-valid GJT,
every node has at most 2 variables. -/
public theorem allNodesCardLeTwo_of_binary {t : GJTTree arity C} (hg : t.IsGuardValid)
    (hbin : t.IsBinary) : t.AllNodesCardLeTwo := by
  induction t with
  | leaf a => exact card_rootVars_le_two (t := .leaf a) hg hbin
  | unary vs c ih =>
    refine ⟨card_rootVars_le_two (t := .unary vs c) hg hbin, ih hg.2 hbin⟩
  | binary vs c₁ c₂ ih₁ ih₂ =>
    refine ⟨card_rootVars_le_two (t := .binary vs c₁ c₂) hg hbin,
      ih₁ hg.2.1 (fun a ha => hbin a (List.mem_append_left _ ha)),
      ih₂ hg.2.2 (fun a ha => hbin a (List.mem_append_right _ ha))⟩

/-- Renaming variables across a `GJTTree`. -/
@[expose] public def mapVars (f : Var → Var) : GJTTree arity C → GJTTree arity C
  | .leaf (.rel r args) => .leaf (.rel r (f ∘ args))
  | .leaf (.le x c) => .leaf (.le (f x) c)
  | .unary vs c => .unary (vs.image f) (c.mapVars f)
  | .binary vs c₁ c₂ => .binary (vs.image f) (c₁.mapVars f) (c₂.mapVars f)

/-- `rootVars` under `mapVars`. -/
public theorem mapVars_rootVars (f : Var → Var) (t : GJTTree arity C) :
    (t.mapVars f).rootVars = t.rootVars.image f := by
  cases t with
  | leaf a =>
    cases a with
    | rel r args => simp [mapVars, rootVars, CQAtom.vars_eq, Finset.image_image]
    | le x c => simp [mapVars, rootVars, CQAtom.vars_eq]
  | unary _ _ => rfl
  | binary _ _ _ => rfl

/-- `allVars` under `mapVars`. -/
public theorem mapVars_allVars (f : Var → Var) (t : GJTTree arity C) :
    (t.mapVars f).allVars = t.allVars.image f := by
  induction t with
  | leaf a =>
    cases a with
    | rel r args => simp [mapVars, allVars, CQAtom.vars_eq, Finset.image_image]
    | le x c => simp [mapVars, allVars, CQAtom.vars_eq]
  | unary vs c ih => simp [mapVars, allVars, ih, Finset.image_union]
  | binary vs c₁ c₂ ih₁ ih₂ => simp [mapVars, allVars, ih₁, ih₂, Finset.image_union]

/-- `mapVars` preserves guard validity. -/
public theorem mapVars_isGuardValid (f : Var → Var) {t : GJTTree arity C} (hg : t.IsGuardValid) :
    (t.mapVars f).IsGuardValid := by
  induction t with
  | leaf a => cases a <;> trivial
  | unary vs c ih =>
    exact ⟨by rw [mapVars_rootVars]; exact Finset.image_subset_image hg.1, ih hg.2⟩
  | binary vs c₁ c₂ ih₁ ih₂ =>
    refine ⟨?_, ih₁ hg.2.1, ih₂ hg.2.2⟩
    rcases hg.1 with h1 | h2
    · exact Or.inl (by rw [mapVars_rootVars]; exact Finset.image_subset_image h1)
    · exact Or.inr (by rw [mapVars_rootVars]; exact Finset.image_subset_image h2)

/-- `mapVars` preserves guardedness. -/
public theorem mapVars_isGuarded (f : Var → Var) {t : GJTTree arity C} (hg : t.IsGuarded) :
    (t.mapVars f).IsGuarded := by
  induction t with
  | leaf a => cases a <;> trivial
  | unary vs c ih =>
    exact ⟨by rw [mapVars_rootVars]; exact Finset.image_subset_image hg.1, ih hg.2⟩
  | binary vs c₁ c₂ ih₁ ih₂ =>
    exact ⟨by rw [mapVars_rootVars]; exact Finset.image_subset_image hg.1,
      by rw [mapVars_rootVars]; exact Finset.image_subset_image hg.2.1,
      ih₁ hg.2.2.1, ih₂ hg.2.2.2⟩

/-- Injective `mapVars` preserves connectedness. -/
public theorem mapVars_isConnected_of_injOn {f : Var → Var} {t : GJTTree arity C}
    (hc : t.IsConnected) (hinj : Set.InjOn f t.allVars) : (t.mapVars f).IsConnected := by
  induction t with
  | leaf a => cases a <;> trivial
  | unary vs c ih =>
    have hc_sub : (c.allVars : Set Var) ⊆ ((GJTTree.unary vs c).allVars : Set Var) := by
      intro x hx; exact Finset.mem_coe.mpr (Finset.mem_union_right _ hx)
    refine ⟨?_, ih hc.2 (hinj.mono hc_sub)⟩
    intro y hy
    rw [mapVars_allVars, Finset.mem_inter] at hy
    rcases Finset.mem_image.mp hy.1 with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hy.2 with ⟨x₂, hx₂, heq⟩
    have hx12 : x₁ = x₂ :=
      hinj (Finset.mem_union_left _ hx₁) (Finset.mem_union_right _ hx₂) heq.symm
    subst hx12
    rw [mapVars_rootVars]
    exact Finset.mem_image_of_mem f (hc.1 (Finset.mem_inter.mpr ⟨hx₁, hx₂⟩))
  | binary vs c₁ c₂ ih₁ ih₂ =>
    have h1_sub : (c₁.allVars : Set Var) ⊆ ((GJTTree.binary vs c₁ c₂).allVars : Set Var) := by
      intro x hx
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    have h2_sub : (c₂.allVars : Set Var) ⊆ ((GJTTree.binary vs c₁ c₂).allVars : Set Var) := by
      intro x hx
      exact Finset.mem_coe.mpr (Finset.mem_union_right _ hx)
    have hv_sub : (vs : Set Var) ⊆ ((GJTTree.binary vs c₁ c₂).allVars : Set Var) := by
      intro x hx
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
    refine ⟨?_, ?_, ?_, ih₁ hc.2.2.2.1 (hinj.mono h1_sub), ih₂ hc.2.2.2.2 (hinj.mono h2_sub)⟩
    · intro y hy
      rw [mapVars_allVars, Finset.mem_inter] at hy
      rcases Finset.mem_image.mp hy.1 with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp hy.2 with ⟨x₂, hx₂, heq⟩
      have hx12 : x₁ = x₂ := hinj (hv_sub hx₁) (h1_sub hx₂) heq.symm
      subst hx12; rw [mapVars_rootVars]
      exact Finset.mem_image_of_mem f (hc.1 (Finset.mem_inter.mpr ⟨hx₁, hx₂⟩))
    · intro y hy
      rw [mapVars_allVars, Finset.mem_inter] at hy
      rcases Finset.mem_image.mp hy.1 with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp hy.2 with ⟨x₂, hx₂, heq⟩
      have hx12 : x₁ = x₂ := hinj (hv_sub hx₁) (h2_sub hx₂) heq.symm
      subst hx12; rw [mapVars_rootVars]
      exact Finset.mem_image_of_mem f (hc.2.1 (Finset.mem_inter.mpr ⟨hx₁, hx₂⟩))
    · intro y hy
      rw [mapVars_allVars, mapVars_allVars, Finset.mem_inter] at hy
      rcases Finset.mem_image.mp hy.1 with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp hy.2 with ⟨x₂, hx₂, heq⟩
      have hx12 : x₁ = x₂ := hinj (h1_sub hx₁) (h2_sub hx₂) heq.symm
      subst hx12
      exact Finset.mem_image_of_mem f (hc.2.2.1 (Finset.mem_inter.mpr ⟨hx₁, hx₂⟩))

/-- `mapVars` preserves `OverVoc`. -/
public theorem mapVars_overVoc [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (f : Var → Var) {t : GJTTree arity C} (hov : t.OverVoc Voc) : (t.mapVars f).OverVoc Voc := by
  induction t with
  | leaf a =>
    cases a with
    | rel r args =>
      intro b hb; simp only [mapVars, atoms, List.mem_singleton] at hb; subst hb
      exact hov (.rel r args) (by simp [atoms])
    | le x c =>
      intro b hb; simp only [mapVars, atoms, List.mem_singleton] at hb; subst hb
      exact hov (.le x c) (by simp [atoms])
  | unary _ c ih => exact ih hov
  | binary _ c₁ c₂ ih₁ ih₂ =>
    intro b hb
    rcases List.mem_append.mp hb with h1 | h2
    · exact ih₁ (fun a ha => hov a (List.mem_append_left _ ha)) b h1
    · exact ih₂ (fun a ha => hov a (List.mem_append_right _ ha)) b h2

/-- `mapVars` preserves `IsBinary`. -/
public theorem mapVars_isBinary (f : Var → Var) {t : GJTTree arity C} (hbin : t.IsBinary) :
    (t.mapVars f).IsBinary := by
  induction t with
  | leaf a =>
    cases a with
    | rel r args =>
      intro b hb; simp only [mapVars, atoms, List.mem_singleton] at hb; subst hb
      exact hbin (.rel r args) (by simp [atoms])
    | le x c =>
      intro b hb; simp only [mapVars, atoms, List.mem_singleton] at hb; subst hb; trivial
  | unary _ c ih => exact ih hbin
  | binary _ c₁ c₂ ih₁ ih₂ =>
    intro b hb
    rcases List.mem_append.mp hb with h1 | h2
    · exact ih₁ (fun a ha => hbin a (List.mem_append_left _ ha)) b h1
    · exact ih₂ (fun a ha => hbin a (List.mem_append_right _ ha)) b h2

/-- Every guarded GJT has `rootVars ⊆ a.vars` for EVERY leaf atom `a ∈ t.atoms`. -/
public theorem IsGuarded.rootVars_subset_leaf {t : GJTTree arity C} (hg : t.IsGuarded) :
    ∀ a ∈ t.atoms, t.rootVars ⊆ a.vars := by
  induction t with
  | leaf a =>
    intro b hb; simp only [atoms, List.mem_singleton] at hb; subst hb; exact Finset.Subset.rfl
  | unary vs c ih =>
    intro a ha; exact hg.1.trans (ih hg.2 a ha)
  | binary vs c₁ c₂ ih₁ ih₂ =>
    intro a ha
    rcases List.mem_append.mp ha with h1 | h2
    · exact hg.1.trans (ih₁ hg.2.2.1 a h1)
    · exact hg.2.1.trans (ih₂ hg.2.2.2 a h2)

/-- Formula `φ[T, r]` associated to a rooted query plan `(T, {r})`. -/
@[expose] public noncomputable def rootFormula (t : GJTTree arity C) : FOFormula arity C :=
  FOFormula.exList (t.allVars \ t.rootVars).toList (CQ.atomsFormula t.atoms)

/-- Free variables of `t.rootFormula` equal `t.rootVars` when `t.IsGuardValid`. -/
public theorem rootFormula_freeVars {t : GJTTree arity C} (hg : t.IsGuardValid) :
    t.rootFormula.freeVars = t.rootVars := by
  rw [rootFormula, FOFormula.exList_freeVars, CQ.atomsFormula_freeVars t.atoms_nonempty,
    Finset.toList_toFinset]
  have hall : t.atoms.foldr (fun a s => a.vars ∪ s) ∅ = t.allVars := by
    rw [allVars_eq_atomsVars hg]; rfl
  rw [hall]
  exact Finset.sdiff_sdiff_eq_self t.rootVars_subset_allVars

/-- `t.rootFormula` is safe. -/
public theorem rootFormula_isSafe (t : GJTTree arity C) : t.rootFormula.IsSafe :=
  FOFormula.exList_isSafe (CQ.atomsFormula_isConj t.atoms).isSafe

/-- `t.rootFormula` is over `Voc` if `t.OverVoc Voc`. -/
public theorem rootFormula_overVoc [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    {t : GJTTree arity C} (hov : t.OverVoc Voc) : t.rootFormula.OverVoc Voc := by
  have h := CQ.atomsFormula_overVoc t.atoms_nonempty hov
  suffices ∀ ys : List Var, (FOFormula.exList ys (CQ.atomsFormula t.atoms)).OverVoc Voc from this _
  intro ys; induction ys with
  | nil => exact h
  | cons _ _ ih => exact ih

/-- `t.rootFormula` is binary if `t.IsBinary`. -/
public theorem rootFormula_isBinary {t : GJTTree arity C} (hbin : t.IsBinary) :
    t.rootFormula.IsBinary := by
  have hb : (CQ.atomsFormula t.atoms).IsBinary := by
    have : ∀ (as : List (CQAtom arity C)), as ≠ [] → (∀ a ∈ as, a.IsBinary) →
        (CQ.atomsFormula as).IsBinary := by
      intro as hne hall
      induction as with
      | nil => exact absurd rfl hne
      | cons a rest ih =>
        cases rest with
        | nil =>
          have ha := hall a (by simp)
          cases a <;> exact ha
        | cons b bs =>
          refine ⟨?_, ih (List.cons_ne_nil b bs)
            (fun x hx => hall x (List.mem_cons_of_mem _ hx))⟩
          have ha := hall a (by simp)
          cases a <;> exact ha
    exact this t.atoms t.atoms_nonempty hbin
  suffices ∀ ys : List Var, (FOFormula.exList ys (CQ.atomsFormula t.atoms)).IsBinary from this _
  intro ys; induction ys with
  | nil => exact hb
  | cons _ _ ih => exact ih

end GJTTree

/-- A Query Plan `(T, N)` (`def:qp`): a sibling-closed connex subset `N` of a binary GJT `T` is
equivalently a rooted binary tree of `N`-nodes whose leaves are the frontier nodes, each carrying
a `GJTTree` subtree `T_i`. -/
public inductive ConnexTree {R : Type*} (arity : R → ℕ) (C : Type*) where
  | frontier (t : GJTTree arity C) : ConnexTree arity C
  | unary (vs : Finset Var) (c : ConnexTree arity C) : ConnexTree arity C
  | binary (vs : Finset Var) (c₁ c₂ : ConnexTree arity C) : ConnexTree arity C

namespace ConnexTree

/-- Forget the connex boundary `N` to recover the underlying `GJTTree` `T`. -/
@[expose] public def toGJT : ConnexTree arity C → GJTTree arity C
  | .frontier t => t
  | .unary vs c => .unary vs c.toGJT
  | .binary vs c₁ c₂ => .binary vs c₁.toGJT c₂.toGJT

/-- Variables `var(N)` appearing in the connex subset `N`. -/
@[expose] public def connexVars : ConnexTree arity C → Finset Var
  | .frontier t => t.rootVars
  | .unary vs c => vs ∪ c.connexVars
  | .binary vs c₁ c₂ => vs ∪ c₁.connexVars ∪ c₂.connexVars

/-- List of frontier-induced subtrees `[T₁, ..., Tₗ]` rooted at the frontier `F` of `N`. -/
@[expose] public def frontierTrees : ConnexTree arity C → List (GJTTree arity C)
  | .frontier t => [t]
  | .unary _ c => c.frontierTrees
  | .binary _ c₁ c₂ => c₁.frontierTrees ++ c₂.frontierTrees

/-- Frontier trees list is always nonempty. -/
public theorem frontierTrees_nonempty (ct : ConnexTree arity C) : ct.frontierTrees ≠ [] := by
  induction ct with
  | frontier _ => simp [frontierTrees]
  | unary _ _ ih => exact ih
  | binary _ _ _ ih₁ _ =>
    simp only [frontierTrees, ne_eq, List.append_eq_nil_iff, not_and]
    intro h; exact absurd h ih₁

/-- `connexVars` is contained in `toGJT.allVars`. -/
public theorem connexVars_subset_allVars (ct : ConnexTree arity C) :
    ct.connexVars ⊆ ct.toGJT.allVars := by
  induction ct with
  | frontier t => exact t.rootVars_subset_allVars
  | unary vs c ih => exact Finset.union_subset_union_right ih
  | binary vs c₁ c₂ ih₁ ih₂ =>
    exact Finset.union_subset_union (Finset.union_subset_union_right ih₁) ih₂

/-- `toGJT.rootVars` is contained in `connexVars`. -/
public theorem rootVars_subset_connexVars (ct : ConnexTree arity C) :
    ct.toGJT.rootVars ⊆ ct.connexVars := by
  cases ct with
  | frontier _ => exact Finset.Subset.rfl
  | unary _ _ => exact Finset.subset_union_left
  | binary _ _ _ => exact Finset.subset_union_left.trans Finset.subset_union_left

/-- If `ct.toGJT.IsGuardValid`, then `connexVars` equals the union of `t.rootVars` over frontier
trees `t ∈ ct.frontierTrees`. -/
public theorem connexVars_eq_frontier_union {ct : ConnexTree arity C}
    (hg : ct.toGJT.IsGuardValid) :
    ct.connexVars = ct.frontierTrees.foldr (fun t s => t.rootVars ∪ s) ∅ := by
  induction ct with
  | frontier t => simp [connexVars, frontierTrees]
  | unary vs c ih =>
    have hc := ih hg.2
    simp only [connexVars, frontierTrees, hc]
    exact Finset.union_eq_right.mpr
      (hg.1.trans (c.rootVars_subset_connexVars.trans (by rw [hc])))
  | binary vs c₁ c₂ ih₁ ih₂ =>
    have h1 := ih₁ hg.2.1
    have h2 := ih₂ hg.2.2
    have hfold : ∀ (l₁ l₂ : List (GJTTree arity C)),
        (l₁ ++ l₂).foldr (fun t s => t.rootVars ∪ s) ∅ =
          l₁.foldr (fun t s => t.rootVars ∪ s) ∅ ∪ l₂.foldr (fun t s => t.rootVars ∪ s) ∅ := by
      intro l₁ l₂; induction l₁ with
      | nil => simp
      | cons a rest ih' => simp [ih', Finset.union_assoc]
    simp only [connexVars, frontierTrees, hfold, ← h1, ← h2]
    have hsub : vs ⊆ c₁.connexVars ∪ c₂.connexVars := by
      rcases hg.1 with hl | hr
      · exact (hl.trans c₁.rootVars_subset_connexVars).trans Finset.subset_union_left
      · exact (hr.trans c₂.rootVars_subset_connexVars).trans Finset.subset_union_right
    rw [Finset.union_assoc, Finset.union_eq_right.mpr hsub]

/-- Atoms of `ct.toGJT` equal the concatenation of atoms of its frontier trees. -/
public theorem atoms_eq_frontier_flatMap (ct : ConnexTree arity C) :
    ct.toGJT.atoms = ct.frontierTrees.flatMap GJTTree.atoms := by
  induction ct with
  | frontier t => simp [toGJT, frontierTrees]
  | unary _ c ih => exact ih
  | binary _ c₁ c₂ ih₁ ih₂ =>
    simp [toGJT, GJTTree.atoms, frontierTrees, List.flatMap_append, ih₁, ih₂]

/-- A valid query plan `(T, N)`. -/
@[expose] public def IsValid (ct : ConnexTree arity C) : Prop :=
  ct.toGJT.IsValid

/-- A valid guarded query plan `(T, N)`. -/
@[expose] public def IsValidGuarded (ct : ConnexTree arity C) : Prop :=
  ct.toGJT.IsValidGuarded

public theorem IsValidGuarded.isValid {ct : ConnexTree arity C} (h : ct.IsValidGuarded) :
    ct.IsValid := GJTTree.IsValidGuarded.isValid h

/-- Formula `φ[T, N]` associated to a query plan (`def:query-of-generalized-join-tree`). -/
@[expose] public noncomputable def formula (ct : ConnexTree arity C) : FOFormula arity C :=
  FOFormula.exList (ct.toGJT.allVars \ ct.connexVars).toList (CQ.atomsFormula ct.toGJT.atoms)

/-- Free variables of `ct.formula` equal `ct.connexVars` when `ct.toGJT.IsGuardValid`. -/
public theorem formula_freeVars {ct : ConnexTree arity C} (hg : ct.toGJT.IsGuardValid) :
    ct.formula.freeVars = ct.connexVars := by
  rw [formula, FOFormula.exList_freeVars, CQ.atomsFormula_freeVars ct.toGJT.atoms_nonempty,
    Finset.toList_toFinset]
  have hall : ct.toGJT.atoms.foldr (fun a s => a.vars ∪ s) ∅ = ct.toGJT.allVars := by
    rw [GJTTree.allVars_eq_atomsVars hg]; rfl
  rw [hall]
  exact Finset.sdiff_sdiff_eq_self ct.connexVars_subset_allVars

/-- `ct.formula` is safe. -/
public theorem formula_isSafe (ct : ConnexTree arity C) : ct.formula.IsSafe :=
  FOFormula.exList_isSafe (CQ.atomsFormula_isConj ct.toGJT.atoms).isSafe

/-- `ct.formula` is over `Voc` if `ct.toGJT.OverVoc Voc`. -/
public theorem formula_overVoc [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    {ct : ConnexTree arity C} (hov : ct.toGJT.OverVoc Voc) : ct.formula.OverVoc Voc := by
  have h := CQ.atomsFormula_overVoc ct.toGJT.atoms_nonempty hov
  suffices ∀ ys : List Var, (FOFormula.exList ys (CQ.atomsFormula ct.toGJT.atoms)).OverVoc Voc
    from this _
  intro ys; induction ys with
  | nil => exact h
  | cons _ _ ih => exact ih

/-- `ct.formula` is binary if `ct.toGJT.IsBinary`. -/
public theorem formula_isBinary {ct : ConnexTree arity C} (hbin : ct.toGJT.IsBinary) :
    ct.formula.IsBinary := by
  have hmat : (CQ.atomsFormula ct.toGJT.atoms).IsBinary := by
    have : ∀ (as : List (CQAtom arity C)), as ≠ [] → (∀ a ∈ as, a.IsBinary) →
        (CQ.atomsFormula as).IsBinary := by
      intro as hne hall
      induction as with
      | nil => exact absurd rfl hne
      | cons a rest ih =>
        cases rest with
        | nil => have ha := hall a (by simp); cases a <;> exact ha
        | cons b bs =>
          refine ⟨?_, ih (List.cons_ne_nil b bs)
            (fun x hx => hall x (List.mem_cons_of_mem _ hx))⟩
          have ha := hall a (by simp); cases a <;> exact ha
    exact this _ ct.toGJT.atoms_nonempty hbin
  suffices ∀ ys : List Var, (FOFormula.exList ys (CQ.atomsFormula ct.toGJT.atoms)).IsBinary
    from this _
  intro ys; induction ys with
  | nil => exact hmat
  | cons _ _ ih => exact ih

/-- For a frontier (rooted) query plan `(T, {r})`, `formula` equals `rootFormula`. -/
public theorem formula_frontier (t : GJTTree arity C) :
    (ConnexTree.frontier t).formula = t.rootFormula := rfl

/-- Two query plans are *equivalent* (`def:query-of-generalized-join-tree`) if they have the same
multiset of leaf atoms (`List.Perm`) and the same connex variables `var(N)`. -/
@[expose] public def PlanEquiv (ct₁ ct₂ : ConnexTree arity C) : Prop :=
  ct₁.toGJT.atoms.Perm ct₂.toGJT.atoms ∧ ct₁.connexVars = ct₂.connexVars

/-- A syntactic query plan for a CQ `Q`: a valid query plan whose leaf atoms are a permutation of
`Q.atoms` and whose connex variables equal `Q.freeVars`. -/
@[expose] public def IsSyntacticFor [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (ct : ConnexTree arity C) (Q : CQ arity C Voc) : Prop :=
  ct.IsValid ∧ ct.toGJT.atoms.Perm Q.atoms ∧ ct.connexVars = Q.freeVars

/-- A syntactic guarded query plan for a CQ `Q`. -/
@[expose] public def IsSyntacticGuardedFor [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (ct : ConnexTree arity C) (Q : CQ arity C Voc) : Prop :=
  ct.IsValidGuarded ∧ ct.toGJT.atoms.Perm Q.atoms ∧ ct.connexVars = Q.freeVars

/-- A semantic query plan for a CQ `Q` (`def:query-plan-of-a-cq`): a valid query plan over `Voc`
whose associated formula is semantically equivalent to `Q.bodyFormula` over every `CommSemiring K`.
-/
@[expose] public def IsSemanticFor [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (ct : ConnexTree arity C) (Q : CQ arity C Voc) : Prop :=
  ct.IsValid ∧ ct.toGJT.OverVoc Voc ∧
    ∀ (K : Type) [CommSemiring K], ct.formula.Equiv K Voc Q.bodyFormula

/-- Renaming variables across a `ConnexTree`. -/
@[expose] public def mapVars (f : Var → Var) : ConnexTree arity C → ConnexTree arity C
  | .frontier t => .frontier (t.mapVars f)
  | .unary vs c => .unary (vs.image f) (c.mapVars f)
  | .binary vs c₁ c₂ => .binary (vs.image f) (c₁.mapVars f) (c₂.mapVars f)

public theorem mapVars_toGJT (f : Var → Var) (ct : ConnexTree arity C) :
    (ct.mapVars f).toGJT = ct.toGJT.mapVars f := by
  induction ct with
  | frontier _ => rfl
  | unary _ _ ih => simp [mapVars, toGJT, GJTTree.mapVars, ih]
  | binary _ _ _ ih₁ ih₂ => simp [mapVars, toGJT, GJTTree.mapVars, ih₁, ih₂]

public theorem mapVars_connexVars (f : Var → Var) (ct : ConnexTree arity C) :
    (ct.mapVars f).connexVars = ct.connexVars.image f := by
  induction ct with
  | frontier t => exact t.mapVars_rootVars f
  | unary _ _ ih => simp [mapVars, connexVars, ih, Finset.image_union]
  | binary _ _ _ ih₁ ih₂ => simp [mapVars, connexVars, ih₁, ih₂, Finset.image_union]

end ConnexTree

/-- A CQ `Q` has a syntactic query plan. -/
@[expose] public def CQ.HasSyntacticQP [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (Q : CQ arity C Voc) : Prop :=
  ∃ ct : ConnexTree arity C, ct.IsSyntacticFor Q

/-- A CQ `Q` has a syntactic guarded query plan. -/
@[expose] public def CQ.HasSyntacticGuardedQP [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (Q : CQ arity C Voc) : Prop :=
  ∃ ct : ConnexTree arity C, ct.IsSyntacticGuardedFor Q

/-- A CQ `Q` has a semantic query plan (`def:query-plan-of-a-cq`). -/
@[expose] public def CQ.HasSemanticQP [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (Q : CQ arity C Voc) : Prop :=
  ∃ ct : ConnexTree arity C, ct.IsSemanticFor Q

end Defs

section RefinementAndFullGuarded

variable {R C : Type*} {arity : R → ℕ}

/-- A GJT is *refined* (`lemma:refined-query-plan`) if for every binary node `n` with children
`c₁, c₂`, `var(c₁) ⊆ var(n)` and `var(c₂) ⊆ var(n)`. -/
@[expose] public def GJTTree.IsRefined : GJTTree arity C → Prop
  | .leaf _ => True
  | .unary _ c => c.IsRefined
  | .binary vs c₁ c₂ => c₁.rootVars ⊆ vs ∧ c₂.rootVars ⊆ vs ∧ c₁.IsRefined ∧ c₂.IsRefined

/-- A GJT is *full-guarded* (`lemma:full-guarded-query-plan`) if for every binary node `n` with
children `c₁, c₂`, `var(c₁) = var(n)` and `var(c₂) = var(n)`. -/
@[expose] public def GJTTree.IsFullGuarded : GJTTree arity C → Prop
  | .leaf _ => True
  | .unary _ c => c.IsFullGuarded
  | .binary vs c₁ c₂ => c₁.rootVars = vs ∧ c₂.rootVars = vs ∧ c₁.IsFullGuarded ∧ c₂.IsFullGuarded

/-- Refinement transformation on `GJTTree` (`lemma:refined-query-plan`): inserts intermediate unary
nodes `n₁, n₂` below each binary node `n` labeled by `var(n) ∩ var(c_i)`. -/
@[expose] public def GJTTree.refine : GJTTree arity C → GJTTree arity C
  | .leaf a => .leaf a
  | .unary vs c => .unary vs c.refine
  | .binary vs c₁ c₂ =>
    .binary vs (.unary (vs ∩ c₁.rootVars) c₁.refine) (.unary (vs ∩ c₂.rootVars) c₂.refine)

/-- Refinement transformation on `ConnexTree` (`lemma:refined-query-plan`). -/
@[expose] public def ConnexTree.refine : ConnexTree arity C → ConnexTree arity C
  | .frontier t => .frontier t.refine
  | .unary vs c => .unary vs c.refine
  | .binary vs c₁ c₂ =>
    .binary vs
      (.unary (vs ∩ c₁.toGJT.rootVars) c₁.refine)
      (.unary (vs ∩ c₂.toGJT.rootVars) c₂.refine)

public theorem GJTTree.refine_rootVars (t : GJTTree arity C) : t.refine.rootVars = t.rootVars := by
  cases t <;> rfl

public theorem GJTTree.refine_atoms (t : GJTTree arity C) : t.refine.atoms = t.atoms := by
  induction t with
  | leaf _ => rfl
  | unary _ _ ih => exact ih
  | binary _ _ _ ih₁ ih₂ => simp [refine, atoms, ih₁, ih₂]

public theorem GJTTree.refine_allVars (t : GJTTree arity C) : t.refine.allVars = t.allVars := by
  induction t with
  | leaf _ => rfl
  | unary _ _ ih => simp [refine, allVars, ih]
  | binary vs c₁ c₂ ih₁ ih₂ =>
    simp only [refine, allVars, ih₁, ih₂]
    ext x; simp only [Finset.mem_union, Finset.mem_inter]
    tauto

public theorem GJTTree.refine_isRefined (t : GJTTree arity C) : t.refine.IsRefined := by
  induction t with
  | leaf _ => trivial
  | unary _ _ ih => exact ih
  | binary _ _ _ ih₁ ih₂ =>
    exact ⟨Finset.inter_subset_left, Finset.inter_subset_left, ih₁, ih₂⟩

public theorem GJTTree.refine_isGuardValid {t : GJTTree arity C} (hg : t.IsGuardValid) :
    t.refine.IsGuardValid := by
  induction t with
  | leaf _ => trivial
  | unary vs c ih => exact ⟨by rw [refine_rootVars]; exact hg.1, ih hg.2⟩
  | binary vs c₁ c₂ ih₁ ih₂ =>
    refine ⟨?_, ⟨by rw [refine_rootVars]; exact Finset.inter_subset_right, ih₁ hg.2.1⟩,
      ⟨by rw [refine_rootVars]; exact Finset.inter_subset_right, ih₂ hg.2.2⟩⟩
    rcases hg.1 with h1 | h2
    · exact Or.inl (Finset.subset_inter Finset.Subset.rfl h1)
    · exact Or.inr (Finset.subset_inter Finset.Subset.rfl h2)

public theorem GJTTree.refine_isConnected {t : GJTTree arity C} (hc : t.IsConnected) :
    t.refine.IsConnected := by
  induction t with
  | leaf _ => trivial
  | unary vs c ih =>
    refine ⟨?_, ih hc.2⟩
    rw [refine_allVars, refine_rootVars]; exact hc.1
  | binary vs c₁ c₂ ih₁ ih₂ =>
    refine ⟨?_, ?_, ?_, ⟨?_, ih₁ hc.2.2.2.1⟩, ⟨?_, ih₂ hc.2.2.2.2⟩⟩
    · intro x hx
      simp only [Finset.mem_inter, allVars, refine_allVars, Finset.mem_union] at hx
      rcases hx.2 with h | h
      · exact Finset.mem_inter.mpr h
      · exact Finset.mem_inter.mpr ⟨hx.1, hc.1 (Finset.mem_inter.mpr ⟨hx.1, h⟩)⟩
    · intro x hx
      simp only [Finset.mem_inter, allVars, refine_allVars, Finset.mem_union] at hx
      rcases hx.2 with h | h
      · exact Finset.mem_inter.mpr h
      · exact Finset.mem_inter.mpr ⟨hx.1, hc.2.1 (Finset.mem_inter.mpr ⟨hx.1, h⟩)⟩
    · intro x hx
      simp only [Finset.mem_inter, allVars, refine_allVars, Finset.mem_union] at hx
      rcases hx.1 with h1 | h1
      · exact h1.1
      · rcases hx.2 with h2 | h2
        · exact h2.1
        · exact hc.2.2.1 (Finset.mem_inter.mpr ⟨h1, h2⟩)
    · intro x hx
      rw [refine_rootVars]
      exact (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).2
    · intro x hx
      rw [refine_rootVars]
      exact (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).2

public theorem ConnexTree.refine_toGJT (ct : ConnexTree arity C) :
    ct.refine.toGJT = ct.toGJT.refine := by
  induction ct with
  | frontier _ => rfl
  | unary _ _ ih => simp [refine, toGJT, GJTTree.refine, ih]
  | binary _ _ _ ih₁ ih₂ => simp [refine, toGJT, GJTTree.refine, ih₁, ih₂]

public theorem ConnexTree.refine_connexVars (ct : ConnexTree arity C) :
    ct.refine.connexVars = ct.connexVars := by
  induction ct with
  | frontier t => exact t.refine_rootVars
  | unary _ _ ih => simp [refine, connexVars, ih]
  | binary vs c₁ c₂ ih₁ ih₂ =>
    simp only [refine, connexVars, ih₁, ih₂]
    ext x; simp only [Finset.mem_union, Finset.mem_inter]
    tauto

/-- **Lemma (`lemma:refined-query-plan`)**: For every valid query plan `(T, N)` there exists an
equivalent valid query plan `(T', N')` such that every binary node `n` with children `c₁, c₂`
satisfies `var(c₁) ⊆ var(n)` and `var(c₂) ⊆ var(n)` (hence `var(c₁) = var(n)` or
`var(c₂) = var(n)`). -/
public theorem lemma_refined_query_plan (ct : ConnexTree arity C) (hval : ct.IsValid) :
    ct.refine.IsValid ∧ ct.refine.toGJT.IsRefined ∧ ct.PlanEquiv ct.refine := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ConnexTree.IsValid, ConnexTree.refine_toGJT]
    exact ⟨ct.toGJT.refine_isGuardValid hval.1, ct.toGJT.refine_isConnected hval.2⟩
  · rw [ConnexTree.refine_toGJT]; exact ct.toGJT.refine_isRefined
  · rw [ConnexTree.refine_toGJT, GJTTree.refine_atoms]
  · exact ct.refine_connexVars.symm

/-- Full-guarded transformation on `GJTTree` (`lemma:full-guarded-query-plan`): inserts
intermediate unary nodes labeled by `var(n)` below each binary node `n`. -/
@[expose] public def GJTTree.fullGuarded : GJTTree arity C → GJTTree arity C
  | .leaf a => .leaf a
  | .unary vs c => .unary vs c.fullGuarded
  | .binary vs c₁ c₂ => .binary vs (.unary vs c₁.fullGuarded) (.unary vs c₂.fullGuarded)

/-- Full-guarded transformation on `ConnexTree` (`lemma:full-guarded-query-plan`). -/
@[expose] public def ConnexTree.fullGuarded : ConnexTree arity C → ConnexTree arity C
  | .frontier t => .frontier t.fullGuarded
  | .unary vs c => .unary vs c.fullGuarded
  | .binary vs c₁ c₂ => .binary vs (.unary vs c₁.fullGuarded) (.unary vs c₂.fullGuarded)

public theorem GJTTree.fullGuarded_rootVars (t : GJTTree arity C) :
    t.fullGuarded.rootVars = t.rootVars := by
  cases t <;> rfl

public theorem GJTTree.fullGuarded_atoms (t : GJTTree arity C) :
    t.fullGuarded.atoms = t.atoms := by
  induction t with
  | leaf _ => rfl
  | unary _ _ ih => exact ih
  | binary _ _ _ ih₁ ih₂ => simp [fullGuarded, atoms, ih₁, ih₂]

public theorem GJTTree.fullGuarded_allVars (t : GJTTree arity C) :
    t.fullGuarded.allVars = t.allVars := by
  induction t with
  | leaf _ => rfl
  | unary _ _ ih => simp [fullGuarded, allVars, ih]
  | binary vs c₁ c₂ ih₁ ih₂ =>
    simp only [fullGuarded, allVars, ih₁, ih₂]
    ext x; simp only [Finset.mem_union]; tauto

public theorem GJTTree.fullGuarded_isFullGuarded (t : GJTTree arity C) :
    t.fullGuarded.IsFullGuarded := by
  induction t with
  | leaf _ => trivial
  | unary _ _ ih => exact ih
  | binary _ _ _ ih₁ ih₂ => exact ⟨rfl, rfl, ih₁, ih₂⟩

public theorem GJTTree.fullGuarded_isGuarded {t : GJTTree arity C} (hg : t.IsGuarded) :
    t.fullGuarded.IsGuarded := by
  induction t with
  | leaf _ => trivial
  | unary vs c ih => exact ⟨by rw [fullGuarded_rootVars]; exact hg.1, ih hg.2⟩
  | binary vs c₁ c₂ ih₁ ih₂ =>
    exact ⟨Finset.Subset.rfl, Finset.Subset.rfl,
      ⟨by rw [fullGuarded_rootVars]; exact hg.1, ih₁ hg.2.2.1⟩,
      ⟨by rw [fullGuarded_rootVars]; exact hg.2.1, ih₂ hg.2.2.2⟩⟩

public theorem GJTTree.fullGuarded_isConnected {t : GJTTree arity C} (hg : t.IsGuarded)
    (hc : t.IsConnected) : t.fullGuarded.IsConnected := by
  induction t with
  | leaf _ => trivial
  | unary vs c ih =>
    refine ⟨?_, ih hg.2 hc.2⟩
    rw [fullGuarded_allVars, fullGuarded_rootVars]; exact hc.1
  | binary vs c₁ c₂ ih₁ ih₂ =>
    refine ⟨?_, ?_, ?_, ⟨?_, ih₁ hg.2.2.1 hc.2.2.2.1⟩, ⟨?_, ih₂ hg.2.2.2 hc.2.2.2.2⟩⟩
    · exact Finset.inter_subset_left
    · exact Finset.inter_subset_left
    · intro x hx
      simp only [Finset.mem_inter, allVars, fullGuarded_allVars, Finset.mem_union] at hx
      rcases hx.1 with h1 | h1
      · exact h1
      · rcases hx.2 with h2 | h2
        · exact h2
        · exact hc.2.2.1 (Finset.mem_inter.mpr ⟨h1, h2⟩)
    · rw [fullGuarded_allVars, fullGuarded_rootVars]; exact hc.1
    · rw [fullGuarded_allVars, fullGuarded_rootVars]; exact hc.2.1

public theorem ConnexTree.fullGuarded_toGJT (ct : ConnexTree arity C) :
    ct.fullGuarded.toGJT = ct.toGJT.fullGuarded := by
  induction ct with
  | frontier _ => rfl
  | unary _ _ ih => simp [fullGuarded, toGJT, GJTTree.fullGuarded, ih]
  | binary _ _ _ ih₁ ih₂ => simp [fullGuarded, toGJT, GJTTree.fullGuarded, ih₁, ih₂]

public theorem ConnexTree.fullGuarded_connexVars (ct : ConnexTree arity C) :
    ct.fullGuarded.connexVars = ct.connexVars := by
  induction ct with
  | frontier t => exact t.fullGuarded_rootVars
  | unary _ _ ih => simp [fullGuarded, connexVars, ih]
  | binary vs c₁ c₂ ih₁ ih₂ =>
    simp only [fullGuarded, connexVars, ih₁, ih₂]
    ext x; simp only [Finset.mem_union]; tauto

/-- **Lemma (`lemma:full-guarded-query-plan`)**: For every valid guarded query plan `(T, N)` there
exists an equivalent valid guarded query plan `(T', N')` such that for every binary node `n` with
children `c₁, c₂`, `var(n) = var(c₁) = var(c₂)`. -/
public theorem lemma_full_guarded_query_plan (ct : ConnexTree arity C) (hval : ct.IsValidGuarded) :
    ct.fullGuarded.IsValidGuarded ∧ ct.fullGuarded.toGJT.IsFullGuarded ∧
      ct.PlanEquiv ct.fullGuarded := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ConnexTree.IsValidGuarded, ConnexTree.fullGuarded_toGJT]
    exact ⟨ct.toGJT.fullGuarded_isGuarded hval.1, ct.toGJT.fullGuarded_isConnected hval.1 hval.2⟩
  · rw [ConnexTree.fullGuarded_toGJT]; exact ct.toGJT.fullGuarded_isFullGuarded
  · rw [ConnexTree.fullGuarded_toGJT, GJTTree.fullGuarded_atoms]
  · exact ct.fullGuarded_connexVars.symm

end RefinementAndFullGuarded

section Semantics

variable {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}

/-- Helper: `evalAtoms` is invariant under permutations of the atom list. -/
public theorem evalAtoms_perm {K : Type*} [CommSemiring K] (db : Database K Voc)
    {as₁ as₂ : List (CQAtom arity C)} (hp : as₁.Perm as₂) (ν : Var → ℕ+) :
    evalAtoms db as₁ ν = evalAtoms db as₂ ν := by
  simp only [evalAtoms_eq]
  exact (hp.map fun a => a.eval db ν).prod_eq

/-- Helper: `evalPrenex` with empty equalities is invariant under permutations of `as`. -/
public theorem evalPrenex_atoms_perm {K : Type*} [CommSemiring K] (db : Database K Voc)
    (b : List Var) {as₁ as₂ : List (CQAtom arity C)} (hp : as₁.Perm as₂) (ν : Var → ℕ+) :
    evalPrenex db b as₁ [] ν = evalPrenex db b as₂ [] ν := by
  induction b generalizing ν with
  | nil => simp only [evalPrenex_nil, evalAtoms_perm db hp]
  | cons y ys ih =>
    simp only [evalPrenex_cons]
    exact Finset.sum_congr rfl fun d _ => ih _

/-- Helper: `evalPrenex` splits an `append` of bound variables. -/
public theorem evalPrenex_bound_append {K : Type*} [CommSemiring K] (db : Database K Voc)
    (b₁ b₂ : List Var) (as : List (CQAtom arity C)) (ν : Var → ℕ+) :
    evalPrenex db (b₁ ++ b₂) as [] ν =
      match b₁ with
      | [] => evalPrenex db b₂ as [] ν
      | y :: ys =>
        ∑ d : Fin db.maxVal,
          evalPrenex db (ys ++ b₂) as [] (Function.update ν y (succPNat d.val)) := by
  cases b₁ with
  | nil => rfl
  | cons y ys => rfl

/-- Helper: `FOFormula.exList ys φ` evaluates to `evalPrenex` when `ys` has no duplicates and
is contained in `atomsVars as`. -/
public theorem eval_exList_atoms {K : Type*} [CommSemiring K] (db : Database K Voc)
    (ys : List Var) {as : List (CQAtom arity C)} (hne : as ≠ [])
    (hnodup : ys.Nodup) (hsub : ∀ y ∈ ys, y ∈ atomsVars as) (ν : Var → ℕ+) :
    (FOFormula.exList ys (CQ.atomsFormula as)).eval db ν = evalPrenex db ys as [] ν :=
  (evalPrenex_nil_eq_bodyFormula db ys hne hnodup hsub ν).symm

/-- Helper: `eval` of `FOFormula.exList ys φ` where `ys` has no duplicates and every `y ∈ ys`
is free in `φ` (and `φ` is safe) equals a nested finite sum over `Fin db.maxVal`. -/
public theorem eval_exList_eq_sum {K : Type*} [CommSemiring K] (db : Database K Voc)
    (ys : List Var) {φ : FOFormula arity C} (hsafe : φ.IsSafe)
    (hnodup : ys.Nodup) (hsub : ∀ y ∈ ys, y ∈ φ.freeVars) (ν : Var → ℕ+) :
    (FOFormula.exList ys φ).eval db ν =
      match ys with
      | [] => φ.eval db ν
      | y :: rest =>
        ∑ d : Fin db.maxVal,
          (FOFormula.exList rest φ).eval db (Function.update ν y (succPNat d.val)) := by
  cases ys with
  | nil => rfl
  | cons y rest =>
    have hy_not_rest : y ∉ rest := (List.nodup_cons.mp hnodup).1
    have hy_fv : y ∈ (FOFormula.exList rest φ).freeVars := by
      rw [FOFormula.exList_freeVars, Finset.mem_sdiff]
      exact ⟨hsub y (List.mem_cons_self ..), by simp [hy_not_rest]⟩
    exact FOFormula.eval_ex_eq_sum db (FOFormula.exList_isSafe hsafe) hy_fv ν

omit [DecidableEq R] [DecidableEq C] in
/-- Helper: `exList b₁ (exList b₂ φ) = exList (b₁ ++ b₂) φ`. -/
public theorem exList_append (b₁ b₂ : List Var) (φ : FOFormula arity C) :
    FOFormula.exList (b₁ ++ b₂) φ = FOFormula.exList b₁ (FOFormula.exList b₂ φ) := by
  induction b₁ with
  | nil => rfl
  | cons y ys ih => simp [ih]

/-- Helper: `eval` of `FOFormula.exList` depends only on the finset of bound variables (for any
safe formula `φ`), dropping bound variables not in `φ.freeVars` and ignoring duplicates. -/
public theorem eval_exList_eq_of_filter_perm {K : Type*} [CommSemiring K] (db : Database K Voc)
    {as : List (CQAtom arity C)} (hne : as ≠ []) (b : List Var) (ν : Var → ℕ+) :
    (FOFormula.exList b (CQ.atomsFormula as)).eval db ν =
      evalPrenex db (b.toFinset ∩ atomsVars as).toList as [] ν := by
  induction b generalizing ν with
  | nil =>
    have hempty : (([] : List Var).toFinset ∩ atomsVars as).toList = [] := by simp
    rw [hempty, FOFormula.exList_nil, evalPrenex_nil]
    simp only [evalEqs_eq, List.not_mem_nil, false_implies, implies_true, ↓reduceIte, mul_one]
    exact eval_atomsFormula_eq_evalAtoms db hne ν
  | cons y rest ih =>
    have hfv_rest : (FOFormula.exList rest (CQ.atomsFormula as)).freeVars =
        atomsVars as \ rest.toFinset := by
      rw [FOFormula.exList_freeVars, CQ.atomsFormula_freeVars hne]; rfl
    by_cases hy : y ∈ atomsVars as \ rest.toFinset
    · have hy_in : y ∈ atomsVars as := (Finset.mem_sdiff.mp hy).1
      have hy_not : y ∉ rest.toFinset := (Finset.mem_sdiff.mp hy).2
      have hsafe := FOFormula.exList_isSafe (ys := rest) (CQ.atomsFormula_isConj as).isSafe
      rw [FOFormula.exList_cons, FOFormula.eval_ex_eq_sum db hsafe (hfv_rest ▸ hy)]
      have hset : ((y :: rest).toFinset ∩ atomsVars as) =
          insert y (rest.toFinset ∩ atomsVars as) := by
        ext z; simp only [List.toFinset_cons, Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hz, ha⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hz, ha⟩
        · rintro (rfl | ⟨hz, ha⟩)
          · exact ⟨Or.inl rfl, hy_in⟩
          · exact ⟨Or.inr hz, ha⟩
      have hperm : ((y :: rest).toFinset ∩ atomsVars as).toList.Perm
          (y :: (rest.toFinset ∩ atomsVars as).toList) := by
        rw [hset]
        exact Finset.toList_insert (by simp [hy_not])
      rw [evalPrenex_perm db hperm]
      simp only [evalPrenex_cons]
      exact Finset.sum_congr rfl fun d _ => ih _
    · have hnotfv : y ∉ (FOFormula.exList rest (CQ.atomsFormula as)).freeVars := by
        rw [hfv_rest]; exact hy
      simp only [FOFormula.exList_cons,
        FOFormula.eval_ex, hnotfv,
        ↓reduceIte]
      rw [ih ν]
      have hset : ((y :: rest).toFinset ∩ atomsVars as) = (rest.toFinset ∩ atomsVars as) := by
        ext z; simp only [List.toFinset_cons, Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hz, ha⟩
          · have : z ∈ rest.toFinset := by
              by_contra hnr; exact hy (Finset.mem_sdiff.mpr ⟨ha, hnr⟩)
            exact ⟨this, ha⟩
          · exact ⟨hz, ha⟩
        · rintro ⟨hz, ha⟩; exact ⟨Or.inr hz, ha⟩
      rw [hset]

/-- **Plan Equivalence Implies Semantic Equivalence**: Two valid query plans with the same multiset
of atoms and the same `connexVars` define semantically equivalent formulas over every
`CommSemiring K`. -/
public theorem planEquiv_implies_formula_equiv {ct₁ ct₂ : ConnexTree arity C}
    (hg₁ : ct₁.toGJT.IsGuardValid) (hg₂ : ct₂.toGJT.IsGuardValid)
    (heq : ct₁.PlanEquiv ct₂) (K : Type*) [CommSemiring K] :
    ct₁.formula.Equiv K Voc ct₂.formula := by
  refine ⟨by rw [ct₁.formula_freeVars hg₁, ct₂.formula_freeVars hg₂, heq.2], fun db ν => ?_⟩
  have hatomsVars : atomsVars ct₁.toGJT.atoms = atomsVars ct₂.toGJT.atoms := by
    ext w; simp only [mem_atomsVars_iff]
    exact ⟨fun ⟨a, ha, hw⟩ => ⟨a, heq.1.subset ha, hw⟩,
      fun ⟨a, ha, hw⟩ => ⟨a, heq.1.symm.subset ha, hw⟩⟩
  have hall : ct₁.toGJT.allVars = ct₂.toGJT.allVars := by
    rw [GJTTree.allVars_eq_atomsVars hg₁, GJTTree.allVars_eq_atomsVars hg₂, hatomsVars]
  have h1 := eval_exList_atoms db (ct₁.toGJT.allVars \ ct₁.connexVars).toList
    ct₁.toGJT.atoms_nonempty (Finset.nodup_toList _)
    (fun y hy => by
      rw [← GJTTree.allVars_eq_atomsVars hg₁]
      exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)).1) ν
  have h2 := eval_exList_atoms db (ct₂.toGJT.allVars \ ct₂.connexVars).toList
    ct₂.toGJT.atoms_nonempty (Finset.nodup_toList _)
    (fun y hy => by
      rw [← GJTTree.allVars_eq_atomsVars hg₂]
      exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)).1) ν
  rw [ConnexTree.formula, ConnexTree.formula, h1, h2, hall, heq.2]
  exact evalPrenex_atoms_perm db _ heq.1 ν

/-- **Syntactic QP Implies Semantic Equivalence (`syntacticQP_eval_eq`)**: Every syntactic query
plan for a CQ `Q` defines a formula semantically equivalent to `Q.bodyFormula` over every
`CommSemiring K`. -/
public theorem syntacticQP_eval_eq {ct : ConnexTree arity C} {Q : CQ arity C Voc}
    (hsyn : ct.IsSyntacticFor Q) (K : Type*) [CommSemiring K] :
    ct.formula.Equiv K Voc Q.bodyFormula := by
  refine ⟨?_, fun db ν => ?_⟩
  · rw [ct.formula_freeVars hsyn.1.1, hsyn.2.2, CQ.bodyFormula_eq, FOFormula.exList_freeVars,
      CQ.atomsFormula_freeVars Q.atoms_nonempty, ← Q.headVars_eq_free]; rfl
  · have hatomsVars : atomsVars ct.toGJT.atoms = atomsVars Q.atoms := by
      ext w; simp only [mem_atomsVars_iff]
      exact ⟨fun ⟨a, ha, hw⟩ => ⟨a, hsyn.2.1.subset ha, hw⟩,
        fun ⟨a, ha, hw⟩ => ⟨a, hsyn.2.1.symm.subset ha, hw⟩⟩
    have h1 := eval_exList_atoms db (ct.toGJT.allVars \ ct.connexVars).toList
      ct.toGJT.atoms_nonempty (Finset.nodup_toList _)
      (fun y hy => by
        rw [← GJTTree.allVars_eq_atomsVars hsyn.1.1]
        exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)).1) ν
    rw [ConnexTree.formula, h1, CQ.bodyFormula_eq,
      eval_exList_eq_of_filter_perm db Q.atoms_nonempty]
    have hset : ct.toGJT.allVars \ ct.connexVars = Q.boundVars.toFinset ∩ atomsVars Q.atoms := by
      rw [GJTTree.allVars_eq_atomsVars hsyn.1.1, hatomsVars, hsyn.2.2]
      have hfv : Q.freeVars = atomsVars Q.atoms \ Q.boundVars.toFinset := Q.headVars_eq_free
      rw [hfv]
      ext w; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [hset]
    exact evalPrenex_atoms_perm db _ hsyn.2.1 ν

/-- **Lemma (`lemma:child-formula-projection`)**: If a valid rooted query plan `(T, r)` has a
single child `c` with subtree `T_c`, then `φ[T, r] ≡ ∃ (var(c) \ var(r)). φ[T_c, c]` over every
`CommSemiring K`. -/
public theorem lemma_child_formula_projection {vs : Finset Var} {c : GJTTree arity C}
    (hval : (GJTTree.unary vs c).IsValid) (K : Type*) [CommSemiring K] :
    (GJTTree.unary vs c).rootFormula.Equiv K Voc
      (FOFormula.exList (c.rootVars \ vs).toList c.rootFormula) := by
  have hvs_sub : vs ⊆ c.rootVars := hval.1.1
  refine ⟨?_, fun db ν => ?_⟩
  · rw [GJTTree.rootFormula_freeVars hval.1, FOFormula.exList_freeVars,
      GJTTree.rootFormula_freeVars hval.1.2, Finset.toList_toFinset]
    exact (Finset.sdiff_sdiff_eq_self hvs_sub).symm
  · have hc_sub : c.rootVars ⊆ c.allVars := c.rootVars_subset_allVars
    have hall : (GJTTree.unary vs c).allVars = c.allVars :=
      Finset.union_eq_right.mpr (hvs_sub.trans hc_sub)
    have hdisj : Disjoint (c.rootVars \ vs) (c.allVars \ c.rootVars) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
    have hunion : (c.rootVars \ vs) ∪ (c.allVars \ c.rootVars) = c.allVars \ vs := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, hnot⟩)
        · exact ⟨hc_sub h1, h2⟩
        · exact ⟨h1, fun h => hnot (hvs_sub h)⟩
      · rintro ⟨h1, h2⟩
        by_cases hx : x ∈ c.rootVars
        · exact Or.inl ⟨hx, h2⟩
        · exact Or.inr ⟨h1, hx⟩
    have hperm : ((c.rootVars \ vs).toList ++ (c.allVars \ c.rootVars).toList).Perm
        (c.allVars \ vs).toList := by
      refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr fun x => ?_
      · rw [List.nodup_append]
        exact ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun a ha b hb heq => by
          subst heq
          exact Finset.disjoint_left.mp hdisj
            (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb)⟩
      · rw [List.mem_append, Finset.mem_toList, Finset.mem_toList, Finset.mem_toList, ← hunion,
          Finset.mem_union]
    have hnodup_app : ((c.rootVars \ vs).toList ++ (c.allVars \ c.rootVars).toList).Nodup :=
      hperm.nodup_iff.mpr (Finset.nodup_toList _)
    have hsub_app : ∀ y ∈ (c.rootVars \ vs).toList ++ (c.allVars \ c.rootVars).toList,
        y ∈ atomsVars c.atoms := by
      intro y hy
      rw [← GJTTree.allVars_eq_atomsVars hval.1.2]
      exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp (hperm.subset hy))).1
    have hr_u : (GJTTree.unary vs c).rootVars = vs := rfl
    have ha_u : (GJTTree.unary vs c).atoms = c.atoms := rfl
    rw [GJTTree.rootFormula, GJTTree.rootFormula, ← exList_append, hr_u, ha_u, hall]
    rw [eval_exList_atoms db (c.allVars \ vs).toList c.atoms_nonempty (Finset.nodup_toList _)
        (fun y hy => by
          rw [← GJTTree.allVars_eq_atomsVars hval.1.2]
          exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)).1) ν,
      eval_exList_atoms db _ c.atoms_nonempty hnodup_app hsub_app ν]
    exact evalPrenex_perm db hperm.symm _ _ ν

/-- **Lemma (`lemma:children-formulas-conjunction`)**: If a valid rooted query plan `(T, r)` has
two children `c₁, c₂` with `var(c₁) ⊆ var(r)` and `var(c₂) ⊆ var(r)`, then
`φ[T, r] ≡ φ[T₁, r₁] ∧ φ[T₂, r₂]` over every `CommSemiring K`. -/
public theorem lemma_children_formulas_conjunction {vs : Finset Var} {c₁ c₂ : GJTTree arity C}
    (hval : (GJTTree.binary vs c₁ c₂).IsValid)
    (hsub₁ : c₁.rootVars ⊆ vs) (hsub₂ : c₂.rootVars ⊆ vs) (K : Type*) [CommSemiring K] :
    (GJTTree.binary vs c₁ c₂).rootFormula.Equiv K Voc
      (.and c₁.rootFormula c₂.rootFormula) := by
  have hg₁ := hval.1.2.1; have hg₂ := hval.1.2.2
  have hcon := hval.2
  refine ⟨?_, fun db ν => ?_⟩
  · rw [GJTTree.rootFormula_freeVars hval.1, FOFormula.freeVars_and,
      GJTTree.rootFormula_freeVars hg₁, GJTTree.rootFormula_freeVars hg₂]
    apply Finset.Subset.antisymm
    · rcases hval.1.1 with hl | hr
      · exact hl.trans Finset.subset_union_left
      · exact hr.trans Finset.subset_union_right
    · exact Finset.union_subset hsub₁ hsub₂
  · have heq₁ : c₁.allVars \ vs = c₁.allVars \ c₁.rootVars := by
      ext x; simp only [Finset.mem_sdiff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hc => h2 (hsub₁ hc)⟩,
        fun ⟨h1, h2⟩ => ⟨h1, fun hv => h2 (hcon.1 (Finset.mem_inter.mpr ⟨hv, h1⟩))⟩⟩
    have heq₂ : c₂.allVars \ vs = c₂.allVars \ c₂.rootVars := by
      ext x; simp only [Finset.mem_sdiff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hc => h2 (hsub₂ hc)⟩,
        fun ⟨h1, h2⟩ => ⟨h1, fun hv => h2 (hcon.2.1 (Finset.mem_inter.mpr ⟨hv, h1⟩))⟩⟩
    have hdisj₁₂ : Disjoint (c₁.allVars \ c₁.rootVars) (c₂.allVars \ c₂.rootVars) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have hxv : x ∈ vs := hcon.2.2.1
        (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp h1).1, (Finset.mem_sdiff.mp h2).1⟩)
      exact (Finset.mem_sdiff.mp h1).2
        (hcon.1 (Finset.mem_inter.mpr ⟨hxv, (Finset.mem_sdiff.mp h1).1⟩))
    have hunion : (c₁.allVars \ c₁.rootVars) ∪ (c₂.allVars \ c₂.rootVars) =
        (GJTTree.binary vs c₁ c₂).allVars \ vs := by
      rw [← heq₁, ← heq₂]
      ext x; simp only [GJTTree.allVars, Finset.mem_union, Finset.mem_sdiff]; tauto
    have hperm : ((c₁.allVars \ c₁.rootVars).toList ++ (c₂.allVars \ c₂.rootVars).toList).Perm
        ((GJTTree.binary vs c₁ c₂).allVars \ vs).toList := by
      refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr fun x => ?_
      · rw [List.nodup_append]
        exact ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun a ha b hb heq => by
          subst heq
          exact Finset.disjoint_left.mp hdisj₁₂
            (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb)⟩
      · rw [List.mem_append, Finset.mem_toList, Finset.mem_toList, Finset.mem_toList, ← hunion,
          Finset.mem_union]
    have hd1 : Disjoint (c₁.allVars \ c₁.rootVars).toList.toFinset (atomsVars c₂.atoms) := by
      rw [Finset.toList_toFinset, ← GJTTree.allVars_eq_atomsVars hg₂, Finset.disjoint_left]
      intro x h1 h2
      have hxv : x ∈ vs := hcon.2.2.1 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp h1).1, h2⟩)
      exact (Finset.mem_sdiff.mp h1).2
        (hcon.1 (Finset.mem_inter.mpr ⟨hxv, (Finset.mem_sdiff.mp h1).1⟩))
    have hd2 : Disjoint (c₂.allVars \ c₂.rootVars).toList.toFinset (atomsVars c₁.atoms) := by
      rw [Finset.toList_toFinset, ← GJTTree.allVars_eq_atomsVars hg₁, Finset.disjoint_left]
      intro x h2 h1
      have hxv : x ∈ vs := hcon.2.2.1 (Finset.mem_inter.mpr ⟨h1, (Finset.mem_sdiff.mp h2).1⟩)
      exact (Finset.mem_sdiff.mp h2).2
        (hcon.2.1 (Finset.mem_inter.mpr ⟨hxv, (Finset.mem_sdiff.mp h2).1⟩))
    have hr_b : (GJTTree.binary vs c₁ c₂).rootVars = vs := rfl
    rw [GJTTree.rootFormula, FOFormula.eval_and, GJTTree.rootFormula, GJTTree.rootFormula, hr_b]
    rw [eval_exList_atoms db ((GJTTree.binary vs c₁ c₂).allVars \ vs).toList
        (GJTTree.binary vs c₁ c₂).atoms_nonempty (Finset.nodup_toList _)
        (fun y hy => by
          rw [← GJTTree.allVars_eq_atomsVars hval.1]
          exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)).1) ν,
      eval_exList_atoms db (c₁.allVars \ c₁.rootVars).toList c₁.atoms_nonempty
        (Finset.nodup_toList _)
        (fun y hy => by
          rw [← GJTTree.allVars_eq_atomsVars hg₁]
          exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)).1) ν,
      eval_exList_atoms db (c₂.allVars \ c₂.rootVars).toList c₂.atoms_nonempty
        (Finset.nodup_toList _)
        (fun y hy => by
          rw [← GJTTree.allVars_eq_atomsVars hg₂]
          exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)).1) ν]
    rw [evalPrenex_perm db hperm.symm]
    have happ := evalPrenex_append db
      (c₁.allVars \ c₁.rootVars).toList (c₂.allVars \ c₂.rootVars).toList
      c₁.atoms c₂.atoms [] []
      (by simpa [eqsVars_eq] using hd1) (by simpa [eqsVars_eq] using hd2) ν
    simpa only [GJTTree.atoms, List.nil_append] using happ

/-- **Lemma (`lemma:formula-of-query-plan-is-conjunction-of-frontier-induced-trees-formulas`)**:
For every valid query plan `(T, N)` with frontier trees `F = [T₁, ..., Tₗ]`,
`φ[T, N] ≡ φ[T₁, r₁] ∧ ⋯ ∧ φ[Tₗ, rₗ]` over every `CommSemiring K`.
(Holds unconditionally for all valid query plans, without needing `φ[T, N]` to be binary.) -/
public theorem lemma_formula_of_query_plan_is_conjunction_of_frontier_induced_trees_formulas
    (ct : ConnexTree arity C) (hval : ct.IsValid) (K : Type*) [CommSemiring K] :
    ct.formula.Equiv K Voc (FOFormula.bigAnd (ct.frontierTrees.map GJTTree.rootFormula)) := by
  have hbigAnd_append : ∀ (l₁ l₂ : List (FOFormula arity C)), l₁ ≠ [] → l₂ ≠ [] →
      ∀ (db : Database K Voc) (ν : Var → ℕ+),
        (FOFormula.bigAnd (l₁ ++ l₂)).eval db ν =
          (FOFormula.bigAnd l₁).eval db ν * (FOFormula.bigAnd l₂).eval db ν := by
    intro l₁ l₂ h1 h2 db ν
    induction l₁ with
    | nil => exact absurd rfl h1
    | cons a rest ih =>
      cases rest with
      | nil =>
        cases l₂ with
        | nil => exact absurd rfl h2
        | cons b bs => simp
      | cons b bs =>
        have hstep : FOFormula.bigAnd ((a :: b :: bs) ++ l₂) =
            .and a (FOFormula.bigAnd ((b :: bs) ++ l₂)) := rfl
        rw [hstep, FOFormula.eval_and, FOFormula.bigAnd_cons_cons, FOFormula.eval_and,
          ih (List.cons_ne_nil b bs), mul_assoc]
  have hbigAnd_fv_append : ∀ (l₁ l₂ : List (FOFormula arity C)), l₁ ≠ [] → l₂ ≠ [] →
      (FOFormula.bigAnd (l₁ ++ l₂)).freeVars =
        (FOFormula.bigAnd l₁).freeVars ∪ (FOFormula.bigAnd l₂).freeVars := by
    intro l₁ l₂ h1 h2
    induction l₁ with
    | nil => exact absurd rfl h1
    | cons a rest ih =>
      cases rest with
      | nil =>
        cases l₂ with
        | nil => exact absurd rfl h2
        | cons b bs => simp
      | cons b bs =>
        have hstep : FOFormula.bigAnd ((a :: b :: bs) ++ l₂) =
            .and a (FOFormula.bigAnd ((b :: bs) ++ l₂)) := rfl
        rw [hstep, FOFormula.freeVars_and, FOFormula.bigAnd_cons_cons, FOFormula.freeVars_and,
          ih (List.cons_ne_nil b bs), Finset.union_assoc]
  induction ct with
  | frontier t => exact ⟨rfl, fun _ _ => rfl⟩
  | unary vs c ih =>
    have hc_val : c.IsValid := ⟨hval.1.2, hval.2.2⟩
    have hvs_sub : vs ⊆ c.toGJT.rootVars := hval.1.1
    have hall : (ConnexTree.unary vs c).toGJT.allVars = c.toGJT.allVars :=
      Finset.union_eq_right.mpr (hvs_sub.trans c.toGJT.rootVars_subset_allVars)
    have hcon : (ConnexTree.unary vs c).connexVars = c.connexVars :=
      Finset.union_eq_right.mpr (hvs_sub.trans c.rootVars_subset_connexVars)
    have heq_f : (ConnexTree.unary vs c).formula = c.formula := by
      rw [ConnexTree.formula, ConnexTree.formula, hall, hcon]; rfl
    rw [heq_f, ConnexTree.frontierTrees]
    exact ih hc_val
  | binary vs c₁ c₂ ih₁ ih₂ =>
    have hval₁ : c₁.IsValid := ⟨hval.1.2.1, hval.2.2.2.2.1⟩
    have hval₂ : c₂.IsValid := ⟨hval.1.2.2, hval.2.2.2.2.2⟩
    have hcon := hval.2
    have hih₁ := ih₁ hval₁
    have hih₂ := ih₂ hval₂
    refine ⟨?_, fun db ν => ?_⟩
    · rw [ConnexTree.frontierTrees, List.map_append,
        hbigAnd_fv_append _ _ (by simp [c₁.frontierTrees_nonempty])
          (by simp [c₂.frontierTrees_nonempty]),
        ← hih₁.1, ← hih₂.1,
        ConnexTree.formula_freeVars hval.1,
        ConnexTree.formula_freeVars hval₁.1,
        ConnexTree.formula_freeVars hval₂.1]
      have hsub : vs ⊆ c₁.connexVars ∪ c₂.connexVars := by
        rcases hval.1.1 with hl | hr
        · exact (hl.trans c₁.rootVars_subset_connexVars).trans Finset.subset_union_left
        · exact (hr.trans c₂.rootVars_subset_connexVars).trans Finset.subset_union_right
      simp only [ConnexTree.connexVars, Finset.union_assoc]
      exact Finset.union_eq_right.mpr hsub
    · have heq₁ : c₁.toGJT.allVars \ (ConnexTree.binary vs c₁ c₂).connexVars =
          c₁.toGJT.allVars \ c₁.connexVars := by
        ext x; simp only [ConnexTree.connexVars, Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h1, hnot⟩; exact ⟨h1, fun hc => hnot (Or.inl (Or.inr hc))⟩
        · rintro ⟨h1, hnot⟩
          refine ⟨h1, ?_⟩
          rintro ((hv | hc1) | hc2)
          · exact hnot (c₁.rootVars_subset_connexVars (hcon.1 (Finset.mem_inter.mpr ⟨hv, h1⟩)))
          · exact hnot hc1
          · have hv : x ∈ vs := hcon.2.2.1
              (Finset.mem_inter.mpr ⟨h1, c₂.connexVars_subset_allVars hc2⟩)
            exact hnot (c₁.rootVars_subset_connexVars (hcon.1 (Finset.mem_inter.mpr ⟨hv, h1⟩)))
      have heq₂ : c₂.toGJT.allVars \ (ConnexTree.binary vs c₁ c₂).connexVars =
          c₂.toGJT.allVars \ c₂.connexVars := by
        ext x; simp only [ConnexTree.connexVars, Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h2, hnot⟩; exact ⟨h2, fun hc => hnot (Or.inr hc)⟩
        · rintro ⟨h2, hnot⟩
          refine ⟨h2, ?_⟩
          rintro ((hv | hc1) | hc2)
          · exact hnot (c₂.rootVars_subset_connexVars (hcon.2.1 (Finset.mem_inter.mpr ⟨hv, h2⟩)))
          · have hv : x ∈ vs := hcon.2.2.1
              (Finset.mem_inter.mpr ⟨c₁.connexVars_subset_allVars hc1, h2⟩)
            exact hnot (c₂.rootVars_subset_connexVars (hcon.2.1 (Finset.mem_inter.mpr ⟨hv, h2⟩)))
          · exact hnot hc2
      have hdisj₁₂ : Disjoint (c₁.toGJT.allVars \ c₁.connexVars)
          (c₂.toGJT.allVars \ c₂.connexVars) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        have hv : x ∈ vs := hcon.2.2.1
          (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp h1).1, (Finset.mem_sdiff.mp h2).1⟩)
        exact (Finset.mem_sdiff.mp h1).2 (c₁.rootVars_subset_connexVars
          (hcon.1 (Finset.mem_inter.mpr ⟨hv, (Finset.mem_sdiff.mp h1).1⟩)))
      have hunion : (c₁.toGJT.allVars \ c₁.connexVars) ∪ (c₂.toGJT.allVars \ c₂.connexVars) =
          (ConnexTree.binary vs c₁ c₂).toGJT.allVars \
            (ConnexTree.binary vs c₁ c₂).connexVars := by
        rw [← heq₁, ← heq₂]
        ext x
        simp only [ConnexTree.toGJT, GJTTree.allVars, ConnexTree.connexVars,
          Finset.mem_union, Finset.mem_sdiff]
        tauto
      have hperm : ((c₁.toGJT.allVars \ c₁.connexVars).toList ++
          (c₂.toGJT.allVars \ c₂.connexVars).toList).Perm
          ((ConnexTree.binary vs c₁ c₂).toGJT.allVars \
            (ConnexTree.binary vs c₁ c₂).connexVars).toList := by
        refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr fun x => ?_
        · rw [List.nodup_append]
          exact ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun a ha b hb heq => by
            subst heq
            exact Finset.disjoint_left.mp hdisj₁₂
              (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb)⟩
        · rw [List.mem_append, Finset.mem_toList, Finset.mem_toList, Finset.mem_toList, ← hunion,
            Finset.mem_union]
      have hd1 : Disjoint (c₁.toGJT.allVars \ c₁.connexVars).toList.toFinset
          (atomsVars c₂.toGJT.atoms) := by
        rw [Finset.toList_toFinset, ← GJTTree.allVars_eq_atomsVars hval₂.1, Finset.disjoint_left]
        intro x h1 h2
        have hv : x ∈ vs := hcon.2.2.1 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp h1).1, h2⟩)
        exact (Finset.mem_sdiff.mp h1).2 (c₁.rootVars_subset_connexVars
          (hcon.1 (Finset.mem_inter.mpr ⟨hv, (Finset.mem_sdiff.mp h1).1⟩)))
      have hd2 : Disjoint (c₂.toGJT.allVars \ c₂.connexVars).toList.toFinset
          (atomsVars c₁.toGJT.atoms) := by
        rw [Finset.toList_toFinset, ← GJTTree.allVars_eq_atomsVars hval₁.1, Finset.disjoint_left]
        intro x h2 h1
        have hv : x ∈ vs := hcon.2.2.1 (Finset.mem_inter.mpr ⟨h1, (Finset.mem_sdiff.mp h2).1⟩)
        exact (Finset.mem_sdiff.mp h2).2 (c₂.rootVars_subset_connexVars
          (hcon.2.1 (Finset.mem_inter.mpr ⟨hv, (Finset.mem_sdiff.mp h2).1⟩)))
      rw [ConnexTree.frontierTrees, List.map_append,
        hbigAnd_append _ _ (by simp [c₁.frontierTrees_nonempty])
          (by simp [c₂.frontierTrees_nonempty]),
        ← hih₁.2 db ν, ← hih₂.2 db ν]
      rw [ConnexTree.formula, ConnexTree.formula, ConnexTree.formula]
      rw [eval_exList_atoms db
            ((ConnexTree.binary vs c₁ c₂).toGJT.allVars \
              (ConnexTree.binary vs c₁ c₂).connexVars).toList
            (ConnexTree.binary vs c₁ c₂).toGJT.atoms_nonempty
          (Finset.nodup_toList _)
          (fun y hy => by
            rw [← GJTTree.allVars_eq_atomsVars hval.1]
            exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)).1) ν,
        eval_exList_atoms db (c₁.toGJT.allVars \ c₁.connexVars).toList c₁.toGJT.atoms_nonempty
          (Finset.nodup_toList _)
          (fun y hy => by
            rw [← GJTTree.allVars_eq_atomsVars hval₁.1]
            exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)).1) ν,
        eval_exList_atoms db (c₂.toGJT.allVars \ c₂.connexVars).toList c₂.toGJT.atoms_nonempty
          (Finset.nodup_toList _)
          (fun y hy => by
            rw [← GJTTree.allVars_eq_atomsVars hval₂.1]
            exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)).1) ν]
      rw [evalPrenex_perm db hperm.symm]
      have happ := evalPrenex_append db
        (c₁.toGJT.allVars \ c₁.connexVars).toList (c₂.toGJT.allVars \ c₂.connexVars).toList
        c₁.toGJT.atoms c₂.toGJT.atoms [] []
        (by simpa [eqsVars_eq] using hd1) (by simpa [eqsVars_eq] using hd2) ν
      simpa only [ConnexTree.toGJT, GJTTree.atoms, List.nil_append] using happ

end Semantics

/-! ## Public Semantic API Lemmas -/

section QueryPlansAPI

variable {R C : Type*} {arity : R → ℕ}

@[simp] public theorem GJTTree.rootVars_leaf (a : CQAtom arity C) :
    (GJTTree.leaf a).rootVars = a.vars := rfl
@[simp] public theorem GJTTree.rootVars_unary (vs : Finset Var) (c : GJTTree arity C) :
    (GJTTree.unary vs c).rootVars = vs := rfl
@[simp] public theorem GJTTree.rootVars_binary (vs : Finset Var) (c₁ c₂ : GJTTree arity C) :
    (GJTTree.binary vs c₁ c₂).rootVars = vs := rfl

@[simp] public theorem GJTTree.allVars_leaf (a : CQAtom arity C) :
    (GJTTree.leaf a).allVars = a.vars := rfl
@[simp] public theorem GJTTree.allVars_unary (vs : Finset Var) (c : GJTTree arity C) :
    (GJTTree.unary vs c).allVars = vs ∪ c.allVars := rfl
@[simp] public theorem GJTTree.allVars_binary (vs : Finset Var) (c₁ c₂ : GJTTree arity C) :
    (GJTTree.binary vs c₁ c₂).allVars = vs ∪ c₁.allVars ∪ c₂.allVars := rfl

@[simp] public theorem GJTTree.atoms_leaf (a : CQAtom arity C) :
    (GJTTree.leaf a).atoms = [a] := rfl
@[simp] public theorem GJTTree.atoms_unary (vs : Finset Var) (c : GJTTree arity C) :
    (GJTTree.unary vs c).atoms = c.atoms := rfl
@[simp] public theorem GJTTree.atoms_binary (vs : Finset Var) (c₁ c₂ : GJTTree arity C) :
    (GJTTree.binary vs c₁ c₂).atoms = c₁.atoms ++ c₂.atoms := rfl

@[simp] public theorem GJTTree.mapVars_leaf_rel (f : Var → Var) (r : R)
    (args : Fin (arity r) → Var) :
    (GJTTree.leaf (CQAtom.rel r args) : GJTTree arity C).mapVars f = .leaf (.rel r (f ∘ args)) :=
  rfl
@[simp] public theorem GJTTree.mapVars_leaf_le (f : Var → Var) (x : Var) (c : ConstSym C) :
    (GJTTree.leaf (CQAtom.le x c) : GJTTree arity C).mapVars f = .leaf (.le (f x) c) := rfl
@[simp] public theorem GJTTree.mapVars_unary (f : Var → Var) (vs : Finset Var)
    (c : GJTTree arity C) :
    (GJTTree.unary vs c).mapVars f = .unary (vs.image f) (c.mapVars f) := rfl
@[simp] public theorem GJTTree.mapVars_binary (f : Var → Var) (vs : Finset Var)
    (c₁ c₂ : GJTTree arity C) :
    (GJTTree.binary vs c₁ c₂).mapVars f = .binary (vs.image f) (c₁.mapVars f) (c₂.mapVars f) := rfl

public theorem GJTTree.rootFormula_eq (t : GJTTree arity C) :
    t.rootFormula = FOFormula.exList (t.allVars \ t.rootVars).toList (CQ.atomsFormula t.atoms) :=
  rfl

@[simp] public theorem ConnexTree.toGJT_frontier (t : GJTTree arity C) :
    (ConnexTree.frontier t).toGJT = t := rfl
@[simp] public theorem ConnexTree.toGJT_unary (vs : Finset Var) (c : ConnexTree arity C) :
    (ConnexTree.unary vs c).toGJT = .unary vs c.toGJT := rfl
@[simp] public theorem ConnexTree.toGJT_binary (vs : Finset Var) (c₁ c₂ : ConnexTree arity C) :
    (ConnexTree.binary vs c₁ c₂).toGJT = .binary vs c₁.toGJT c₂.toGJT := rfl

@[simp] public theorem ConnexTree.connexVars_frontier (t : GJTTree arity C) :
    (ConnexTree.frontier t).connexVars = t.rootVars := rfl
@[simp] public theorem ConnexTree.connexVars_unary (vs : Finset Var) (c : ConnexTree arity C) :
    (ConnexTree.unary vs c).connexVars = vs ∪ c.connexVars := rfl
@[simp] public theorem ConnexTree.connexVars_binary (vs : Finset Var)
    (c₁ c₂ : ConnexTree arity C) :
    (ConnexTree.binary vs c₁ c₂).connexVars = vs ∪ c₁.connexVars ∪ c₂.connexVars := rfl

@[simp] public theorem ConnexTree.frontierTrees_frontier (t : GJTTree arity C) :
    (ConnexTree.frontier t).frontierTrees = [t] := rfl
@[simp] public theorem ConnexTree.frontierTrees_unary (vs : Finset Var) (c : ConnexTree arity C) :
    (ConnexTree.unary vs c).frontierTrees = c.frontierTrees := rfl
@[simp] public theorem ConnexTree.frontierTrees_binary (vs : Finset Var)
    (c₁ c₂ : ConnexTree arity C) :
    (ConnexTree.binary vs c₁ c₂).frontierTrees = c₁.frontierTrees ++ c₂.frontierTrees := rfl

public theorem ConnexTree.formula_eq (ct : ConnexTree arity C) :
    ct.formula =
      FOFormula.exList (ct.toGJT.allVars \ ct.connexVars).toList (CQ.atomsFormula ct.toGJT.atoms) :=
  rfl

end QueryPlansAPI

end

end Papers.arxiv_2310_04118
