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

public import Mathlib.Data.Option.NAry
public import Papers.arxiv_2307_03059.Syntax

/-!
# Contraction Contexts, Subexponential Upsets, and Three-Label Example

Multi-hole contraction contexts, all-question-marked leaf predicates $\quest^{\mathsf{Ax}}\Delta$,
partial subexponential upset operations $\Gamma^{\uparrow i}$, and the three-label signature
example from Section 2 of Blaisdell, Kanovich, Kuznetsov, Pimentel, and Scedrov
(`arXiv:2307.03059v1`). Proven under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2307_03059.ContractCtx`: multi-hole contraction contexts with `keep` and `drop`
  placeholders.
- `Papers.arxiv_2307_03059.AllQuestAx`, `Papers.arxiv_2307_03059.AllQuestAxStruct`:
  all-question-marked leaf predicates $\quest^{\mathsf{Ax}}\Delta$.
- `Papers.arxiv_2307_03059.upsetClassical`, `Papers.arxiv_2307_03059.upsetClassicalStruct`:
  partial upset operation $\Gamma^{\uparrow i}$ for promotion, with idempotence and preorder
  monotonicity.
- `Papers.arxiv_2307_03059.ExLabel`, `example_upsetClassical_with_W`,
  `example_upsetClassical_without_W`: concrete three-label signature and upset evaluation.

## Source correspondence

- Section 2 (Contraction contexts): `ContractCtx`, `ContractCtx.plugBoth`, `ContractCtx.plugKeep`.
- Section 2 (Subexponential upsets): `AllQuestAx`, `upsetClassical`,
  `AllQuestAx.of_mem_upsetClassical`, `upsetClassical_idem`, `upsetClassical_mono_le`.
- Section 2 (`ex:preceq`): `ExLabel`, `exSDMLWithW`, `exSDMLWithoutW`,
  `example_upsetClassical_with_W`, `example_upsetClassical_without_W`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_03059

/-! ### Multi-Hole Contraction Contexts -/

/-- Multi-hole contraction context $\Gamma\{\cdot_1\}\cdots\{\cdot_n\}$ with two placeholder
kinds: `keep` (occurrences retained in the conclusion of `(?C)`) and `drop` (contracted occurrences
erased in the conclusion of `(?C)`). -/
inductive ContractCtx (α : Type*) : Type _
  | keep : ContractCtx α
  | drop : ContractCtx α
  | leaf (a : α) : ContractCtx α
  | node (l r : ContractCtx α) : ContractCtx α
  deriving DecidableEq, Repr

namespace ContractCtx

variable {α β : Type*}

/-- Whether `K` contains at least one `keep` placeholder. -/
def hasKeep : ContractCtx α → Bool
  | keep => true
  | drop => false
  | leaf _ => false
  | node l r => l.hasKeep || r.hasKeep

@[simp] theorem hasKeep_keep : (keep : ContractCtx α).hasKeep = true := by rfl
@[simp] theorem hasKeep_drop : (drop : ContractCtx α).hasKeep = false := by rfl
@[simp] theorem hasKeep_leaf (a : α) : (leaf a).hasKeep = false := by rfl
@[simp] theorem hasKeep_node (l r : ContractCtx α) :
    (node l r).hasKeep = (l.hasKeep || r.hasKeep) := by rfl

/-- Plug `t` into both `keep` and `drop` placeholders (premise of contraction). -/
def plugBoth : ContractCtx α → BinTree α → Struct α
  | keep, t => some t
  | drop, t => some t
  | leaf a, _ => some (.leaf a)
  | node l r, t => Struct.merge (l.plugBoth t) (r.plugBoth t)

/-- Plug `t` into `keep` placeholders while erasing `drop` placeholders (conclusion of
contraction). -/
def plugKeep : ContractCtx α → BinTree α → Struct α
  | keep, t => some t
  | drop, _ => none
  | leaf a, _ => some (.leaf a)
  | node l r, t => Struct.merge (l.plugKeep t) (r.plugKeep t)

@[simp] theorem plugKeep_keep (t : BinTree α) : (keep : ContractCtx α).plugKeep t = some t := by rfl
@[simp] theorem plugKeep_drop (t : BinTree α) : (drop : ContractCtx α).plugKeep t = none := by rfl
@[simp] theorem plugKeep_leaf (a : α) (t : BinTree α) :
    (leaf a).plugKeep t = some (.leaf a) := by rfl
@[simp] theorem plugKeep_node (l r : ContractCtx α) (t : BinTree α) :
    (node l r).plugKeep t = Struct.merge (l.plugKeep t) (r.plugKeep t) := by rfl

/-- Non-empty tree produced by plugging `t` into both `keep` and `drop` placeholders. -/
def plugBothTree : ContractCtx α → BinTree α → BinTree α
  | keep, t => t
  | drop, t => t
  | leaf a, _ => .leaf a
  | node l r, t => .node (l.plugBothTree t) (r.plugBothTree t)

@[simp] theorem plugBothTree_keep (t : BinTree α) :
    (keep : ContractCtx α).plugBothTree t = t := by rfl
@[simp] theorem plugBothTree_drop (t : BinTree α) :
    (drop : ContractCtx α).plugBothTree t = t := by rfl
@[simp] theorem plugBothTree_leaf (a : α) (t : BinTree α) :
    (leaf a).plugBothTree t = .leaf a := by rfl
@[simp] theorem plugBothTree_node (l r : ContractCtx α) (t : BinTree α) :
    (node l r).plugBothTree t = .node (l.plugBothTree t) (r.plugBothTree t) := by rfl

/-- Whether `K` contains at least one `keep` placeholder or fixed `leaf` (i.e., `K.plugKeep t` is
non-empty). -/
@[expose] def hasNonDrop : ContractCtx α → Bool
  | keep => true
  | drop => false
  | leaf _ => true
  | node l r => l.hasNonDrop || r.hasNonDrop

@[simp] theorem hasNonDrop_keep : (keep : ContractCtx α).hasNonDrop = true := by rfl
@[simp] theorem hasNonDrop_drop : (drop : ContractCtx α).hasNonDrop = false := by rfl
@[simp] theorem hasNonDrop_leaf (a : α) : (leaf a).hasNonDrop = true := by rfl
@[simp] theorem hasNonDrop_node (l r : ContractCtx α) :
    (node l r).hasNonDrop = (l.hasNonDrop || r.hasNonDrop) := by rfl

theorem hasNonDrop_of_hasKeep {K : ContractCtx α} (h : K.hasKeep = true) :
    K.hasNonDrop = true := by
  induction K with
  | keep => rfl
  | drop => exact Bool.noConfusion h
  | leaf _ => rfl
  | node l r ihl ihr =>
    cases hl : l.hasKeep <;> cases hr : r.hasKeep <;> simp_all

/-- Non-empty tree produced by plugging `t` into `keep` placeholders, preserving `leaf` nodes,
and erasing `drop` placeholders, whenever `K.hasNonDrop = true`. -/
def plugKeepTree : (K : ContractCtx α) → BinTree α → K.hasNonDrop = true → BinTree α
  | keep, t, _ => t
  | drop, _, h => Bool.noConfusion h
  | leaf a, _, _ => .leaf a
  | node l r, t, h =>
    if hl : l.hasNonDrop = true then
      if hr : r.hasNonDrop = true then
        .node (l.plugKeepTree t hl) (r.plugKeepTree t hr)
      else
        l.plugKeepTree t hl
    else
      have hr : r.hasNonDrop = true := by
        cases hlk : l.hasNonDrop <;> cases hrk : r.hasNonDrop <;> simp_all
      r.plugKeepTree t hr

/-- Mirror reversal of a contraction context. -/
def rev : ContractCtx α → ContractCtx α
  | keep => keep
  | drop => drop
  | leaf a => leaf a
  | node l r => node r.rev l.rev

@[simp] theorem rev_keep : (keep : ContractCtx α).rev = keep := by rfl
@[simp] theorem rev_drop : (drop : ContractCtx α).rev = drop := by rfl
@[simp] theorem rev_leaf (a : α) : (leaf a).rev = leaf a := by rfl
@[simp] theorem rev_node (l r : ContractCtx α) : (node l r).rev = node r.rev l.rev := by rfl

/-- Map a function across all fixed leaves of a contraction context. -/
def map (f : α → β) : ContractCtx α → ContractCtx β
  | keep => keep
  | drop => drop
  | leaf a => leaf (f a)
  | node l r => node (l.map f) (r.map f)

@[simp] theorem map_keep (f : α → β) : (keep : ContractCtx α).map f = keep := by rfl
@[simp] theorem map_drop (f : α → β) : (drop : ContractCtx α).map f = drop := by rfl
@[simp] theorem map_leaf (f : α → β) (a : α) : (leaf a).map f = leaf (f a) := by rfl
@[simp] theorem map_node (f : α → β) (l r : ContractCtx α) :
    (node l r).map f = node (l.map f) (r.map f) := by rfl

@[simp] theorem plugBoth_eq (K : ContractCtx α) (t : BinTree α) :
    K.plugBoth t = some (K.plugBothTree t) := by
  induction K <;> simp [plugBoth, *]

theorem exists_plugBoth (K : ContractCtx α) (t : BinTree α) : ∃ u, K.plugBoth t = some u :=
  ⟨K.plugBothTree t, K.plugBoth_eq t⟩

theorem plugKeep_eq_none_of_not_hasNonDrop {K : ContractCtx α} (h : K.hasNonDrop = false)
    (t : BinTree α) : K.plugKeep t = none := by
  induction K with
  | keep => cases h
  | drop => rfl
  | leaf _ => cases h
  | node l r ihl ihr =>
    have hl : l.hasNonDrop = false := by cases hlk : l.hasNonDrop <;> simp_all
    have hr : r.hasNonDrop = false := by cases hrk : r.hasNonDrop <;> simp_all
    simp [ihl hl, ihr hr]

theorem plugKeep_eq_some {K : ContractCtx α} (t : BinTree α) (h : K.hasNonDrop = true) :
    K.plugKeep t = some (K.plugKeepTree t h) := by
  induction K with
  | keep => rfl
  | drop => exact Bool.noConfusion h
  | leaf _ => rfl
  | node l r ihl ihr =>
    by_cases hl : l.hasNonDrop = true
    · by_cases hr : r.hasNonDrop = true
      · simp [plugKeepTree, hl, hr, ihl hl, ihr hr]
      · have hrFalse : r.hasNonDrop = false := Bool.eq_false_iff.mpr hr
        simp [plugKeepTree, hl, hr, ihl hl, plugKeep_eq_none_of_not_hasNonDrop hrFalse]
    · have hlFalse : l.hasNonDrop = false := Bool.eq_false_iff.mpr hl
      have hr : r.hasNonDrop = true := by
        cases hlk : l.hasNonDrop <;> cases hrk : r.hasNonDrop <;> simp_all
      simp [plugKeepTree, hl, ihr hr, plugKeep_eq_none_of_not_hasNonDrop hlFalse]

theorem exists_plugKeep_of_hasKeep {K : ContractCtx α} (h : K.hasKeep = true) (t : BinTree α) :
    ∃ u, K.plugKeep t = some u :=
  ⟨K.plugKeepTree t (hasNonDrop_of_hasKeep h), plugKeep_eq_some t (hasNonDrop_of_hasKeep h)⟩

@[simp] theorem rev_rev (K : ContractCtx α) : K.rev.rev = K := by induction K <;> simp [*]
@[simp] theorem hasKeep_rev (K : ContractCtx α) : K.rev.hasKeep = K.hasKeep := by
  induction K <;> simp [Bool.or_comm, *]
@[simp] theorem hasNonDrop_rev (K : ContractCtx α) : K.rev.hasNonDrop = K.hasNonDrop := by
  induction K <;> simp [Bool.or_comm, *]
@[simp] theorem plugBothTree_rev (K : ContractCtx α) (t : BinTree α) :
    K.rev.plugBothTree t.rev = (K.plugBothTree t).rev := by
  induction K <;> simp [*]
theorem plugBoth_rev (K : ContractCtx α) (t : BinTree α) :
    K.rev.plugBoth t.rev = Struct.rev (K.plugBoth t) := by simp
@[simp] theorem plugKeep_rev (K : ContractCtx α) (t : BinTree α) :
    K.rev.plugKeep t.rev = Struct.rev (K.plugKeep t) := by
  induction K <;> simp [*]
theorem plugKeepTree_rev (K : ContractCtx α) (t : BinTree α) (h : K.hasNonDrop = true) :
    K.rev.plugKeepTree t.rev (by simpa using h) = (K.plugKeepTree t h).rev := by
  have h1 : some (K.rev.plugKeepTree t.rev (by simpa using h)) =
      some (K.plugKeepTree t h).rev := by
    calc
      some (K.rev.plugKeepTree t.rev (by simpa using h))
          = K.rev.plugKeep t.rev := (plugKeep_eq_some t.rev _).symm
      _ = Struct.rev (K.plugKeep t) := plugKeep_rev K t
      _ = some (K.plugKeepTree t h).rev := by rw [plugKeep_eq_some t h, Struct.rev_some]
  exact Option.some.inj h1
@[simp] theorem hasKeep_map (f : α → β) (K : ContractCtx α) : (K.map f).hasKeep = K.hasKeep := by
  induction K <;> simp [*]
@[simp] theorem hasNonDrop_map (f : α → β) (K : ContractCtx α) :
    (K.map f).hasNonDrop = K.hasNonDrop := by
  induction K <;> simp [*]
@[simp] theorem plugBothTree_map (f : α → β) (K : ContractCtx α) (t : BinTree α) :
    (K.map f).plugBothTree (t.map f) = (K.plugBothTree t).map f := by
  induction K <;> simp [*]
theorem plugBoth_map (f : α → β) (K : ContractCtx α) (t : BinTree α) :
    (K.map f).plugBoth (t.map f) = Struct.map f (K.plugBoth t) := by simp
@[simp] theorem plugKeep_map (f : α → β) (K : ContractCtx α) (t : BinTree α) :
    (K.map f).plugKeep (t.map f) = Struct.map f (K.plugKeep t) := by
  induction K <;> simp [*]

end ContractCtx

/-! ### All-Question-Marked Leaf Predicates and Subexponential Upsets -/

/-- Predicate `AllQuestAx sig ax Γ` (`?^{ax} Γ`), asserting that every leaf of `Γ` has the form
`?^k F` with `ax ∈ sig.f k`. -/
def AllQuestAx {I At : Type*} [Preorder I] (sig : SDML I) (ax : SubexpAxiom) :
    BinTree (ClassForm I At) → Prop
  | .leaf (.quest k _) => ax ∈ sig.f k
  | .leaf _ => False
  | .node l r => AllQuestAx sig ax l ∧ AllQuestAx sig ax r

/-- Extension of `AllQuestAx` to possibly empty structures `Struct (ClassForm I At)`. -/
def AllQuestAxStruct {I At : Type*} [Preorder I] (sig : SDML I) (ax : SubexpAxiom) :
    Struct (ClassForm I At) → Prop
  | none => True
  | some Γ => AllQuestAx sig ax Γ

namespace AllQuestAx

variable {I At : Type*} [Preorder I] {sig : SDML I} {ax : SubexpAxiom}

@[simp] theorem leaf_quest_iff (k : I) (F : ClassForm I At) :
    AllQuestAx sig ax (.leaf (.quest k F)) ↔ ax ∈ sig.f k := by rfl

theorem leaf_iff (G : ClassForm I At) :
    AllQuestAx sig ax (.leaf G) ↔ ∃ k F, G = .quest k F ∧ ax ∈ sig.f k := by
  cases G <;> simp [AllQuestAx]
@[simp] theorem node_iff (l r : BinTree (ClassForm I At)) :
    AllQuestAx sig ax (.node l r) ↔ AllQuestAx sig ax l ∧ AllQuestAx sig ax r := by rfl
theorem iff_forall_mem_leaves (Γ : BinTree (ClassForm I At)) :
    AllQuestAx sig ax Γ ↔ ∀ G ∈ Γ.leaves, ∃ k F, G = .quest k F ∧ ax ∈ sig.f k := by
  induction Γ with
  | leaf G => simp [leaf_iff]
  | node l r ihl ihr => simp [ihl, ihr, or_imp, forall_and]
@[simp] theorem rev_iff (Γ : BinTree (ClassForm I At)) :
    AllQuestAx sig ax Γ.rev ↔ AllQuestAx sig ax Γ := by
  induction Γ <;> simp [leaf_iff, and_comm, *]
theorem mono_sdml {sig₁ sig₂ : SDML I} (h : ∀ k, sig₁.f k ⊆ sig₂.f k)
    {Γ : BinTree (ClassForm I At)} (hΓ : AllQuestAx sig₁ ax Γ) : AllQuestAx sig₂ ax Γ := by
  rw [iff_forall_mem_leaves] at hΓ ⊢
  intro G hG
  obtain ⟨k, F, rfl, hax⟩ := hΓ G hG
  exact ⟨k, F, rfl, h k hax⟩
theorem mono_ax {ax₁ ax₂ : SubexpAxiom} (h : ∀ k, ax₁ ∈ sig.f k → ax₂ ∈ sig.f k)
    {Γ : BinTree (ClassForm I At)} (hΓ : AllQuestAx sig ax₁ Γ) : AllQuestAx sig ax₂ Γ := by
  rw [iff_forall_mem_leaves] at hΓ ⊢
  intro G hG
  obtain ⟨k, F, rfl, hax⟩ := hΓ G hG
  exact ⟨k, F, rfl, h k hax⟩

end AllQuestAx

namespace AllQuestAxStruct

variable {I At : Type*} [Preorder I] {sig : SDML I} {ax : SubexpAxiom}

@[simp] theorem none_iff : AllQuestAxStruct (At := At) sig ax none ↔ True := by rfl
@[simp] theorem some_iff (Γ : BinTree (ClassForm I At)) :
    AllQuestAxStruct sig ax (some Γ) ↔ AllQuestAx sig ax Γ := by rfl
@[simp] theorem merge_iff (s₁ s₂ : Struct (ClassForm I At)) :
    AllQuestAxStruct sig ax (Struct.merge s₁ s₂) ↔
      AllQuestAxStruct sig ax s₁ ∧ AllQuestAxStruct sig ax s₂ := by
  cases s₁ <;> cases s₂ <;> simp
@[simp] theorem rev_iff (s : Struct (ClassForm I At)) :
    AllQuestAxStruct sig ax (Struct.rev s) ↔ AllQuestAxStruct sig ax s := by
  cases s <;> simp
theorem iff_forall_mem_leaves (s : Struct (ClassForm I At)) :
    AllQuestAxStruct sig ax s ↔ ∀ G ∈ Struct.leaves s, ∃ k F, G = .quest k F ∧ ax ∈ sig.f k := by
  cases s with
  | none => simp
  | some Γ => simp [AllQuestAx.iff_forall_mem_leaves]
theorem mono_sdml {sig₁ sig₂ : SDML I} (h : ∀ k, sig₁.f k ⊆ sig₂.f k)
    {s : Struct (ClassForm I At)} (hs : AllQuestAxStruct sig₁ ax s) :
    AllQuestAxStruct sig₂ ax s := by
  cases s with
  | none => trivial
  | some Γ => exact AllQuestAx.mono_sdml h hs

end AllQuestAxStruct

/-- Partial upset operation `Γ^{↑i}` on non-empty structures:
keeps leaves `?^j F` with `i ≤ j`, erases leaves `?^k F` with `¬(i ≤ k)` and `W ∈ sig.f k` to
`none`, and returns `none` (undefined) otherwise. -/
noncomputable def upsetClassical {I At : Type*} [Preorder I] (sig : SDML I) (i : I) :
    BinTree (ClassForm I At) → Option (Struct (ClassForm I At))
  | .leaf (.quest k F) =>
    by
      classical
      exact if i ≤ k then some (some (.leaf (.quest k F)))
        else if SubexpAxiom.W ∈ sig.f k then some none
        else none
  | .leaf _ => none
  | .node l r => Option.map₂ Struct.merge (upsetClassical sig i l) (upsetClassical sig i r)

/-- Partial upset operation `Γ^{↑i}` extended to possibly empty structures
`Struct (ClassForm I At)`, returning `some none` on `none`. -/
noncomputable def upsetClassicalStruct {I At : Type*} [Preorder I] (sig : SDML I) (i : I) :
    Struct (ClassForm I At) → Option (Struct (ClassForm I At))
  | none => some none
  | some Γ => upsetClassical sig i Γ

section UpsetClassical

variable {I At : Type*} [Preorder I] {sig : SDML I} {i : I}

@[simp] theorem upsetClassical_node (l r : BinTree (ClassForm I At)) :
    upsetClassical sig i (.node l r) =
      Option.map₂ Struct.merge (upsetClassical sig i l) (upsetClassical sig i r) := by rfl

theorem upsetClassical_leaf_quest_of_le {k : I} (F : ClassForm I At) (hik : i ≤ k) :
    upsetClassical sig i (.leaf (.quest k F)) = some (some (.leaf (.quest k F))) := by
  classical
  simp [upsetClassical, hik]

theorem upsetClassical_leaf_quest_of_not_le_of_mem {k : I} (F : ClassForm I At)
    (hik : ¬ i ≤ k) (hW : SubexpAxiom.W ∈ sig.f k) :
    upsetClassical sig i (.leaf (.quest k F)) = some none := by
  classical
  simp [upsetClassical, hik, hW]

theorem upsetClassical_leaf_quest_of_not_le_of_not_mem {k : I} (F : ClassForm I At)
    (hik : ¬ i ≤ k) (hW : SubexpAxiom.W ∉ sig.f k) :
    upsetClassical sig i (.leaf (.quest k F)) = none := by
  classical
  simp [upsetClassical, hik, hW]

theorem upsetClassical_leaf_eq_some_iff (G : ClassForm I At) (s : Struct (ClassForm I At)) :
    upsetClassical sig i (.leaf G) = some s ↔
      ∃ k F, G = .quest k F ∧
        ((i ≤ k ∧ s = some (.leaf (.quest k F))) ∨
          (¬ i ≤ k ∧ SubexpAxiom.W ∈ sig.f k ∧ s = none)) := by
  classical
  cases G with
  | quest k F =>
    by_cases hik : i ≤ k
    · simp only [upsetClassical, hik, ↓reduceIte, Option.some.injEq]
      constructor
      · rintro h; exact ⟨k, F, rfl, Or.inl ⟨hik, h.symm⟩⟩
      · rintro ⟨k', F', hEq, ⟨_, rfl⟩ | ⟨hnik, _⟩⟩
        · cases hEq; rfl
        · cases hEq; exact absurd hik hnik
    · by_cases hW : SubexpAxiom.W ∈ sig.f k
      · simp only [upsetClassical, hik, ↓reduceIte, hW, Option.some.injEq]
        constructor
        · rintro h; exact ⟨k, F, rfl, Or.inr ⟨hik, hW, h.symm⟩⟩
        · rintro ⟨k', F', hEq, ⟨hik', _⟩ | ⟨_, _, rfl⟩⟩
          · cases hEq; exact absurd hik' hik
          · cases hEq; rfl
      · simp [upsetClassical, hik, hW]
  | _ => simp [upsetClassical]

private theorem upsetClassical_node_eq_some (l r : BinTree (ClassForm I At))
    (s : Struct (ClassForm I At)) :
    upsetClassical sig i (.node l r) = some s ↔
      ∃ s₁ s₂, upsetClassical sig i l = some s₁ ∧ upsetClassical sig i r = some s₂ ∧
        s = Struct.merge s₁ s₂ := by
  cases hl : upsetClassical sig i l <;> cases hr : upsetClassical sig i r <;>
    simp [upsetClassical, hl, hr, Option.map₂, eq_comm]

@[simp] theorem upsetClassicalStruct_none :
    upsetClassicalStruct (At := At) sig i none = some none := by rfl
@[simp] theorem upsetClassicalStruct_some (Γ : BinTree (ClassForm I At)) :
    upsetClassicalStruct sig i (some Γ) = upsetClassical sig i Γ := by rfl
@[simp] theorem upsetClassicalStruct_merge (s₁ s₂ : Struct (ClassForm I At)) :
    upsetClassicalStruct sig i (Struct.merge s₁ s₂) =
      Option.map₂ Struct.merge (upsetClassicalStruct sig i s₁) (upsetClassicalStruct sig i s₂) := by
  cases s₁ with
  | none => cases h₂ : upsetClassicalStruct sig i s₂ <;> simp [Option.map₂, h₂]
  | some t₁ =>
    cases s₂ with
    | none => cases h₁ : upsetClassical sig i t₁ <;> simp [Option.map₂, h₁]
    | some t₂ => simp
@[simp] theorem upsetClassical_rev (Γ : BinTree (ClassForm I At)) :
    upsetClassical sig i Γ.rev = (upsetClassical sig i Γ).map Struct.rev := by
  induction Γ with
  | leaf G =>
    classical
    simp only [BinTree.rev_leaf]
    cases G with
    | quest k F =>
      by_cases hik : i ≤ k <;> by_cases hW : SubexpAxiom.W ∈ sig.f k <;>
        simp [upsetClassical, hik, hW]
    | _ => simp [upsetClassical]
  | node l r ihl ihr =>
    simp only [BinTree.rev_node, upsetClassical_node, ihl, ihr]
    cases upsetClassical sig i l <;> cases upsetClassical sig i r <;> simp [Option.map₂]
@[simp] theorem upsetClassicalStruct_rev (s : Struct (ClassForm I At)) :
    upsetClassicalStruct sig i (Struct.rev s) = (upsetClassicalStruct sig i s).map Struct.rev := by
  cases s <;> simp

/-- Every leaf in `Γ'` when `upsetClassical sig i Γ = some Γ'` has the form `?^j F` with
`i ≤ j`. -/
theorem AllQuestAx.of_mem_upsetClassical {Γ : BinTree (ClassForm I At)}
    {Γ' : Struct (ClassForm I At)} (h : upsetClassical sig i Γ = some Γ')
    {G : ClassForm I At} (hG : G ∈ Struct.leaves Γ') :
    ∃ j F, G = .quest j F ∧ i ≤ j := by
  induction Γ generalizing Γ' with
  | leaf G₀ =>
    rw [upsetClassical_leaf_eq_some_iff] at h
    obtain ⟨k, F, rfl, ⟨hik, rfl⟩ | ⟨_, _, rfl⟩⟩ := h
    · simp only [Struct.leaves_some, BinTree.leaves_leaf, List.mem_singleton] at hG
      exact ⟨k, F, hG, hik⟩
    · simp at hG
  | node l r ihl ihr =>
    obtain ⟨s₁, s₂, hl, hr, rfl⟩ := (upsetClassical_node_eq_some l r Γ').mp h
    simp only [Struct.leaves_merge, List.mem_append] at hG
    rcases hG with hG | hG
    · exact ihl hl hG
    · exact ihr hr hG

/-- Every leaf in `Γ'` when `upsetClassical sig i Γ = some Γ'` has the form `?^j F` with
`i ≤ j` and `sig.f i ⊆ sig.f j`. -/
theorem AllQuestAx.subset_of_mem_upsetClassical {Γ : BinTree (ClassForm I At)}
    {Γ' : Struct (ClassForm I At)} (h : upsetClassical sig i Γ = some Γ')
    {G : ClassForm I At} (hG : G ∈ Struct.leaves Γ') :
    ∃ j F, G = .quest j F ∧ i ≤ j ∧ sig.f i ⊆ sig.f j := by
  obtain ⟨j, F, rfl, hij⟩ := AllQuestAx.of_mem_upsetClassical h hG
  exact ⟨j, F, rfl, hij, sig.mono hij⟩

/-- If `ax ∈ sig.f i` and `upsetClassical sig i Γ = some Γ'`, then `AllQuestAxStruct sig ax Γ'`. -/
theorem AllQuestAxStruct.of_upsetClassical {ax : SubexpAxiom} (hax : ax ∈ sig.f i)
    {Γ : BinTree (ClassForm I At)} {Γ' : Struct (ClassForm I At)}
    (h : upsetClassical sig i Γ = some Γ') :
    AllQuestAxStruct sig ax Γ' := by
  rw [AllQuestAxStruct.iff_forall_mem_leaves]
  intro G hG
  obtain ⟨j, F, rfl, hij⟩ := AllQuestAx.of_mem_upsetClassical h hG
  exact ⟨j, F, rfl, sig.mono hij hax⟩

/-- If `ax ∈ sig.f i` and `upsetClassical sig i Γ = some (some Γ')`, then
`AllQuestAx sig ax Γ'`. -/
theorem AllQuestAx.of_upsetClassical {ax : SubexpAxiom} (hax : ax ∈ sig.f i)
    {Γ Γ' : BinTree (ClassForm I At)} (h : upsetClassical sig i Γ = some (some Γ')) :
    AllQuestAx sig ax Γ' :=
  AllQuestAxStruct.of_upsetClassical hax h

theorem upsetClassical_of_forall_mem_leaves {Γ' : BinTree (ClassForm I At)}
    (h : ∀ G ∈ Γ'.leaves, ∃ j F, G = .quest j F ∧ i ≤ j) :
    upsetClassical sig i Γ' = some (some Γ') := by
  induction Γ' with
  | leaf G =>
    obtain ⟨j, F, rfl, hij⟩ := h G (by simp)
    exact upsetClassical_leaf_quest_of_le F hij
  | node l r ihl ihr =>
    have hl : upsetClassical sig i l = some (some l) := ihl (fun G hG => h G (by simp [hG]))
    have hr : upsetClassical sig i r = some (some r) := ihr (fun G hG => h G (by simp [hG]))
    simp [hl, hr]

/-- Idempotence of `upsetClassical`: if `Γ^{↑i} = Γ'` (non-empty), then `(Γ')^{↑i} = Γ'`. -/
theorem upsetClassical_idem {Γ Γ' : BinTree (ClassForm I At)}
    (h : upsetClassical sig i Γ = some (some Γ')) :
    upsetClassical sig i Γ' = some (some Γ') :=
  upsetClassical_of_forall_mem_leaves (fun _ hG =>
    AllQuestAx.of_mem_upsetClassical h (by simpa using hG))

/-- Idempotence of `upsetClassicalStruct`. -/
theorem upsetClassicalStruct_idem {s s' : Struct (ClassForm I At)}
    (h : upsetClassicalStruct sig i s = some s') :
    upsetClassicalStruct sig i s' = some s' := by
  cases s with
  | none => cases h; rfl
  | some Γ =>
    cases s' with
    | none => rfl
    | some Γ' => exact upsetClassical_idem h

/-- Preorder monotonicity of `upsetClassical`: if `j ≤ i` and `Γ^{↑i}` is defined (`some Γᵢ`),
then `Γ^{↑j}` is defined (`some Γⱼ`) and every leaf of `Γⱼ` not in `Γᵢ` has `.W ∈ sig.f k`. -/
theorem upsetClassical_mono_le {j : I} (hji : j ≤ i)
    {Γ : BinTree (ClassForm I At)} {Γᵢ : Struct (ClassForm I At)}
    (h : upsetClassical sig i Γ = some Γᵢ) :
    ∃ Γⱼ : Struct (ClassForm I At), upsetClassical sig j Γ = some Γⱼ ∧
      ∀ G ∈ Struct.leaves Γⱼ, G ∉ Struct.leaves Γᵢ →
        ∃ k F, G = .quest k F ∧ SubexpAxiom.W ∈ sig.f k := by
  induction Γ generalizing Γᵢ with
  | leaf G₀ =>
    rw [upsetClassical_leaf_eq_some_iff] at h
    obtain ⟨k, F, rfl, ⟨hik, rfl⟩ | ⟨_, hW, rfl⟩⟩ := h
    · refine ⟨some (.leaf (.quest k F)), upsetClassical_leaf_quest_of_le F (le_trans hji hik), ?_⟩
      intro G hG hnot
      exact absurd hG hnot
    · by_cases hjk : j ≤ k
      · refine ⟨some (.leaf (.quest k F)), upsetClassical_leaf_quest_of_le F hjk, ?_⟩
        intro G hG _
        simp only [Struct.leaves_some, BinTree.leaves_leaf, List.mem_singleton] at hG
        exact ⟨k, F, hG, hW⟩
      · refine ⟨none, upsetClassical_leaf_quest_of_not_le_of_mem F hjk hW, ?_⟩
        intro G hG _
        simp at hG
  | node l r ihl ihr =>
    obtain ⟨s₁, s₂, hl, hr, rfl⟩ := (upsetClassical_node_eq_some l r Γᵢ).mp h
    obtain ⟨t₁, hjl, hmem₁⟩ := ihl hl
    obtain ⟨t₂, hjr, hmem₂⟩ := ihr hr
    refine ⟨Struct.merge t₁ t₂, by simp [hjl, hjr], ?_⟩
    intro G hG hnot
    simp only [Struct.leaves_merge, List.mem_append, not_or] at hG hnot
    rcases hG with hG | hG
    · exact hmem₁ G hG hnot.1
    · exact hmem₂ G hG hnot.2

end UpsetClassical

/-! ### Three-Label Upset Evaluation -/

/-- Three-label signature carrier `ExLabel = {i, j, k}`, equipped with `i ≤ j` and `¬(i ≤ k)`. -/
inductive ExLabel : Type
  | i
  | j
  | k
  deriving DecidableEq, Repr

/-- Preorder relation on `ExLabel`: reflexive with `i ≤ j` and no other strict relations. -/
@[expose] def ExLabel.le : ExLabel → ExLabel → Prop
  | .i, .i => True
  | .i, .j => True
  | .j, .j => True
  | .k, .k => True
  | _, _ => False

instance : Preorder ExLabel where
  le := ExLabel.le
  le_refl a := by cases a <;> trivial
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> simp_all [ExLabel.le]

instance : DecidableRel (· ≤ · : ExLabel → ExLabel → Prop)
  | .i, .i => isTrue trivial
  | .i, .j => isTrue trivial
  | .j, .j => isTrue trivial
  | .k, .k => isTrue trivial
  | .i, .k => isFalse id
  | .j, .i => isFalse id
  | .j, .k => isFalse id
  | .k, .i => isFalse id
  | .k, .j => isFalse id

/-- Concrete `SDML` over `ExLabel` assigning `{W}` to `k` and `∅` to `i` and `j`. -/
def exSDMLWithW : SDML ExLabel where
  f
    | .k => {SubexpAxiom.W}
    | _ => ∅
  mono {a b} hab hx := by
    cases a <;> cases b <;> simp_all [LE.le, ExLabel.le]

/-- Concrete `SDML` over `ExLabel` assigning `∅` to all labels. -/
def exSDMLWithoutW : SDML ExLabel := SDML.const ExLabel ∅

theorem exSDMLWithW_mem_W : SubexpAxiom.W ∈ exSDMLWithW.f .k := by rfl
theorem exSDMLWithoutW_not_mem_W : SubexpAxiom.W ∉ exSDMLWithoutW.f .k := by
  simp [exSDMLWithoutW]

/-- For `Γ = (?^i A, (?^j B, ?^k C))` with `i ≤ j`
and `¬(i ≤ k)`, when `W ∈ sig.f k`, `Γ^{↑i} = (?^i A, ?^j B)`. -/
theorem example_upsetClassical_with_W {At : Type*} (sig : SDML ExLabel)
    (hW : SubexpAxiom.W ∈ sig.f .k) (A B C : ClassForm ExLabel At) :
    upsetClassical sig .i (.node (.leaf (.quest .i A))
      (.node (.leaf (.quest .j B)) (.leaf (.quest .k C)))) =
    some (some (.node (.leaf (.quest .i A)) (.leaf (.quest .j B)))) := by
  have hij : (ExLabel.i : ExLabel) ≤ .j := trivial
  have hnik : ¬ ((ExLabel.i : ExLabel) ≤ .k) := id
  simp [upsetClassical_leaf_quest_of_le, upsetClassical_leaf_quest_of_not_le_of_mem,
    hij, hnik, hW]

/-- For `Γ = (?^i A, (?^j B, ?^k C))` with `i ≤ j`
and `¬(i ≤ k)`, when `W ∉ sig.f k`, `Γ^{↑i}` is undefined (`none`). -/
theorem example_upsetClassical_without_W {At : Type*} (sig : SDML ExLabel)
    (hnW : SubexpAxiom.W ∉ sig.f .k) (A B C : ClassForm ExLabel At) :
    upsetClassical sig .i (.node (.leaf (.quest .i A))
      (.node (.leaf (.quest .j B)) (.leaf (.quest .k C)))) = none := by
  have hij : (ExLabel.i : ExLabel) ≤ .j := trivial
  have hnik : ¬ ((ExLabel.i : ExLabel) ≤ .k) := id
  simp [upsetClassical_leaf_quest_of_le, upsetClassical_leaf_quest_of_not_le_of_not_mem,
    hij, hnik, hnW]

end Papers.arxiv_2307_03059
